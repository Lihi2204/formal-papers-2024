module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh T. Doan, "Fast Nonlinear
   Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity",
   arXiv:2401.12764, https://arxiv.org/abs/2401.12764. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12764.Defs

/-!
# Fast Nonlinear Two-Time-Scale Stochastic Approximation: One-Step Residual Bounds

This module proves the deterministic and sample-path one-step bounds for the fast two-time-scale
stochastic approximation algorithm of Thinh T. Doan, `arXiv:2401.12764` (2024), together with the
step-size coefficient inequalities and pointwise one-step Lyapunov drift bounds on a general real
inner product space `E`. All results are proved under standard Lean axioms.

## Main declarations

- `norm_g_le`, `norm_f_le`, `norm_x_step_le`, `norm_y_step_le`, `norm_bounds_inequalities`:
  operator-estimate and single-step increment bounds.
- `deltaF_det_sq_bound`, `deltaF_sq_one_step_bound`, `deltaF_sq_one_step_orthog`:
  one-step squared-norm bounds for the fast operator residual `Δf`.
- `deltaG_det_sq_bound`, `deltaG_sq_one_step_bound`, `deltaG_sq_one_step_orthog`:
  one-step squared-norm bounds for the slow operator residual `Δg`.
- `xHat_sq_one_step_bound`: one-step squared-norm bound for the fast tracking error `x̂`.
- `yHat_sq_one_step_bound`: one-step squared-norm bound for the slow error `ŷ`.
- `stepSize_lyapunov_coeffs_nonneg`: verification of the step-size conditions and nonnegativity
  of the four Lyapunov damping coefficients `A₁, A₂, A₃, A₄`.
- `lyapunov_one_step_pointwise`, `lyapunov_one_step_pointwise_orthog`:
  pointwise one-step contraction bounds for the candidate Lyapunov function `V`.

## Source correspondence

- `lem:inequalities` (`prelim.tex:7-18`, `appendix.tex:10-20`): `norm_g_le`, `norm_f_le`,
  `norm_x_step_le`, `norm_y_step_le`, `norm_bounds_inequalities`.
- `lem:Delta-f` (`prelim.tex:43-54`, `appendix.tex:27-58`): `deltaF_det_sq_bound`,
  `deltaF_sq_one_step_bound`, `deltaF_sq_one_step_orthog`.
- `lem:Delta-g` (`prelim.tex:57-65`, `appendix.tex:61-89`): `deltaG_det_sq_bound`,
  `deltaG_sq_one_step_bound`, `deltaG_sq_one_step_orthog`.
- `lem:xhat` (`prelim.tex:108-119`, `appendix.tex:91-160`): `xHat_sq_one_step_bound`.
- `lem:yhat` (`prelim.tex:202-211`, `appendix.tex:164-200`): `yHat_sq_one_step_bound`.
- `thm:rate` (`prelim.tex:266-295`): `stepSize_lyapunov_coeffs_nonneg`,
  `lyapunov_one_step_pointwise`, `lyapunov_one_step_pointwise_orthog`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2401_12764

section ElementaryHelpers

private theorem two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_le_two_mul_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_add_three_le (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private theorem young_real {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    2 * a * b ≤ c * a ^ 2 + b ^ 2 / c := by
  have h : 0 ≤ (c * a - b) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have hEq : c * a ^ 2 + b ^ 2 / c - 2 * a * b = (c * a - b) ^ 2 / c := by
    field_simp [hc.ne']; ring
  linarith

end ElementaryHelpers

section NormBounds

variable {E : Type*} [NormedAddCommGroup E]

/-- Bound on the slow operator estimate `‖s.g‖` in terms of the estimation and tracking residuals
under Lipschitz continuity and `G (H yStar) yStar = 0`. -/
theorem norm_g_le {F G : E → E → E} {H : E → E} {yStar : E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0) (s : Iterate E) :
    ‖s.g‖ ≤ ‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖ := by
  have hdecomp :
      s.g = deltaG G s + (G s.x s.y - G (H s.y) s.y) + (G (H s.y) s.y - G (H yStar) yStar) := by
    rw [deltaG_apply, hG0, sub_zero]; abel
  rw [hdecomp]
  have h1 : ‖G s.x s.y - G (H s.y) s.y‖ ≤ L * ‖xHat H s‖ := by
    rw [xHat_apply]; exact hlip.G_lip_left s.x (H s.y) s.y
  have h2 : ‖G (H s.y) s.y - G (H yStar) yStar‖ ≤ L * (1 + L) * ‖yHat yStar s‖ := by
    rw [yHat_apply]; exact hlip.G_H_lip s.y yStar
  linarith [norm_add_le (deltaG G s + (G s.x s.y - G (H s.y) s.y))
      (G (H s.y) s.y - G (H yStar) yStar),
    norm_add_le (deltaG G s) (G s.x s.y - G (H s.y) s.y)]

/-- Bound on the fast operator estimate `‖s.f‖` in terms of `‖deltaF F s‖` and `‖xHat H s‖`
under Lipschitz continuity. -/
theorem norm_f_le {F G : E → E → E} {H : E → E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (s : Iterate E) :
    ‖s.f‖ ≤ ‖deltaF F s‖ + L * ‖xHat H s‖ := by
  have hdecomp : s.f = deltaF F s + (F s.x s.y - F (H s.y) s.y) := by
    rw [deltaF_apply, hlip.F_H_eq_zero s.y, sub_zero]; abel
  rw [hdecomp]
  have h1 : ‖F s.x s.y - F (H s.y) s.y‖ ≤ L * ‖xHat H s‖ := by
    rw [xHat_apply]; exact hlip.F_lip_left s.x (H s.y) s.y
  linarith [norm_add_le (deltaF F s) (F s.x s.y - F (H s.y) s.y)]

/-- Bound on the fast iterate one-step increment `‖x_{k+1} - x_k‖` for nonnegative step size
`alp`. -/
theorem norm_x_step_le [NormedSpace ℝ E] {F G : E → E → E} {H : E → E} {L alp : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (halp : 0 ≤ alp)
    (lam gam bet : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖(fastTSAStep F G lam gam alp bet ξ ψ s).x - s.x‖ ≤
      alp * (‖deltaF F s‖ + L * ‖xHat H s‖) := by
  rw [show (fastTSAStep F G lam gam alp bet ξ ψ s).x - s.x = -(alp • s.f) by
    rw [fastTSAStep_x]; abel, norm_neg, norm_smul, Real.norm_of_nonneg halp]
  exact mul_le_mul_of_nonneg_left (norm_f_le hlip s) halp

/-- Bound on the slow iterate one-step increment `‖y_{k+1} - y_k‖` for nonnegative step size
`bet`. -/
theorem norm_y_step_le [NormedSpace ℝ E] {F G : E → E → E} {H : E → E} {yStar : E} {L bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0) (hbet : 0 ≤ bet)
    (lam gam alp : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖(fastTSAStep F G lam gam alp bet ξ ψ s).y - s.y‖ ≤
      bet * (‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖) := by
  rw [show (fastTSAStep F G lam gam alp bet ξ ψ s).y - s.y = -(bet • s.g) by
    rw [fastTSAStep_y]; abel, norm_neg, norm_smul, Real.norm_of_nonneg hbet]
  exact mul_le_mul_of_nonneg_left (norm_g_le hlip hG0 s) hbet

/-- Combined estimate bounding `‖s.g‖`, `‖s.f‖`, `‖x_{k+1} - x_k‖`, and `‖y_{k+1} - y_k‖` in
terms of the four residuals. -/
theorem norm_bounds_inequalities [NormedSpace ℝ E] {F G : E → E → E} {H : E → E} {yStar : E}
    {L alp bet : ℝ} (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (halp : 0 ≤ alp) (hbet : 0 ≤ bet) (lam gam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖s.g‖ ≤ ‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖ ∧
      ‖s.f‖ ≤ ‖deltaF F s‖ + L * ‖xHat H s‖ ∧
      ‖(fastTSAStep F G lam gam alp bet ξ ψ s).x - s.x‖ ≤
        alp * (‖deltaF F s‖ + L * ‖xHat H s‖) ∧
      ‖(fastTSAStep F G lam gam alp bet ξ ψ s).y - s.y‖ ≤
        bet * (‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖) :=
  ⟨norm_g_le hlip hG0 s, norm_f_le hlip s,
    norm_x_step_le hlip halp lam gam bet ξ ψ s,
    norm_y_step_le hlip hG0 hbet lam gam alp ξ ψ s⟩

end NormBounds

section ResidualOneStepBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem op_diff_sq_bound {F G : E → E → E} {H : E → E} {yStar : E} {L alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hbet0 : 0 ≤ bet) (hba : bet ≤ alp) (s : Iterate E) {u : E}
    (hu : ‖u‖ ≤ L * (‖s.x - (s.x - alp • s.f)‖ + ‖s.y - (s.y - bet • s.g)‖)) :
    ‖u‖ ^ 2 ≤
      4 * L ^ 2 * alp ^ 2 * ‖deltaF F s‖ ^ 2 + 6 * L ^ 2 * bet ^ 2 * ‖deltaG G s‖ ^ 2
        + 10 * L ^ 4 * alp ^ 2 * ‖xHat H s‖ ^ 2
        + 6 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 * ‖yHat yStar s‖ ^ 2 := by
  have halp0 : 0 ≤ alp := le_trans hbet0 hba
  set a : ℝ := alp * (‖deltaF F s‖ + L * ‖xHat H s‖)
  set b : ℝ := bet * (‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖)
  have hx : ‖s.x - (s.x - alp • s.f)‖ ≤ a := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg halp0]
    exact mul_le_mul_of_nonneg_left (norm_f_le hlip s) halp0
  have hy : ‖s.y - (s.y - bet • s.g)‖ ≤ b := by
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hbet0]
    exact mul_le_mul_of_nonneg_left (norm_g_le hlip hG0 s) hbet0
  have hu' : ‖u‖ ≤ L * (a + b) :=
    le_trans hu (mul_le_mul_of_nonneg_left (add_le_add hx hy) hlip.L_nonneg)
  have hu_sq : ‖u‖ ^ 2 ≤ 2 * L ^ 2 * (a ^ 2 + b ^ 2) := by
    have h1 : ‖u‖ ^ 2 ≤ L ^ 2 * (a + b) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u) hu' 2
    linarith [mul_le_mul_of_nonneg_left (sq_add_le_two_mul_sq a b) (sq_nonneg L)]
  have ha_sq : a ^ 2 ≤ 2 * alp ^ 2 * (‖deltaF F s‖ ^ 2 + L ^ 2 * ‖xHat H s‖ ^ 2) := by
    linarith [mul_pow alp (‖deltaF F s‖ + L * ‖xHat H s‖) 2,
      mul_le_mul_of_nonneg_left
        (sq_add_le_two_mul_sq ‖deltaF F s‖ (L * ‖xHat H s‖)) (sq_nonneg alp),
      show 2 * (L * ‖xHat H s‖) ^ 2 = 2 * L ^ 2 * ‖xHat H s‖ ^ 2 by ring]
  have hb_sq : b ^ 2 ≤ 3 * bet ^ 2 *
      (‖deltaG G s‖ ^ 2 + L ^ 2 * ‖xHat H s‖ ^ 2 + L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2) := by
    linarith [mul_pow bet (‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖) 2,
      mul_le_mul_of_nonneg_left
        (sq_add_three_le ‖deltaG G s‖ (L * ‖xHat H s‖) (L * (1 + L) * ‖yHat yStar s‖))
        (sq_nonneg bet),
      show (L * ‖xHat H s‖) ^ 2 = L ^ 2 * ‖xHat H s‖ ^ 2 by ring,
      show (L * (1 + L) * ‖yHat yStar s‖) ^ 2 = L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 by ring]
  linarith [mul_le_mul_of_nonneg_left (add_le_add ha_sq hb_sq) (show 0 ≤ 2 * L ^ 2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbet0 hba 2)
      (show 0 ≤ 6 * L ^ 4 * ‖xHat H s‖ ^ 2 by positivity)]

private theorem op_avg_noisy_bound {F G : E → E → E} {H : E → E} {yStar : E} {L r alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp)
    (s : Iterate E) (d u w : E)
    (hu : ‖u‖ ≤ L * (‖s.x - (s.x - alp • s.f)‖ + ‖s.y - (s.y - bet • s.g)‖)) :
    ‖(1 - r) • d + u + r • w‖ ^ 2 ≤
      (1 - r) * ‖d‖ ^ 2 - r / 4 * ‖d‖ ^ 2 + 2 * r ^ 2 * ‖w‖ ^ 2 + 2 * (1 - r) * r * ⟪w, d⟫_ℝ
        + 8 * L ^ 2 * alp ^ 2 / r * ‖deltaF F s‖ ^ 2
        + 12 * L ^ 2 * bet ^ 2 / r * ‖deltaG G s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / r * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / r * ‖yHat yStar s‖ ^ 2 := by
  have h1r : 0 ≤ 1 - r := by linarith
  have hexp : ‖(1 - r) • d + u + r • w‖ ^ 2 =
      (1 - r) ^ 2 * ‖d‖ ^ 2 + 2 * (1 - r) * ⟪d, u⟫_ℝ
        + 2 * (1 - r) * r * ⟪w, d⟫_ℝ + ‖u + r • w‖ ^ 2 := by
    rw [add_assoc, norm_add_sq_real, norm_smul, Real.norm_of_nonneg h1r, mul_pow,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_comm d w]; ring
  have huw : ‖u + r • w‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * r ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr0.le, mul_pow, real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm u w) (show 0 ≤ 2 * r by linarith),
      two_mul_le_sq_add_sq ‖u‖ (r * ‖w‖), show (r * ‖w‖) ^ 2 = r ^ 2 * ‖w‖ ^ 2 by ring]
  have hyoung : 2 * (1 - r) * ⟪d, u⟫_ℝ ≤ r / 2 * ‖d‖ ^ 2 + (2 * (1 - r) ^ 2 / r) * ‖u‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm d u) (show 0 ≤ 2 * (1 - r) by linarith),
      young_real (half_pos hr0) ‖d‖ ((1 - r) * ‖u‖),
      show ((1 - r) * ‖u‖) ^ 2 / (r / 2) = 2 * (1 - r) ^ 2 / r * ‖u‖ ^ 2 by field_simp [hr0.ne'],
      show 2 * ‖d‖ * ((1 - r) * ‖u‖) = 2 * (1 - r) * (‖d‖ * ‖u‖) by ring]
  have hcoeff_u : 2 * (1 - r) ^ 2 / r + 2 ≤ 2 / r := by
    linarith [div_nonneg (show 0 ≤ 2 - (2 * (1 - r) ^ 2 + 2 * r) by nlinarith) hr0.le,
      show 2 / r - (2 * (1 - r) ^ 2 / r + 2) =
        (2 - (2 * (1 - r) ^ 2 + 2 * r)) / r by field_simp [hr0.ne']]
  linarith [mul_le_mul_of_nonneg_right
      (show (1 - r) ^ 2 + r / 2 ≤ (1 - r) - r / 4 by nlinarith) (sq_nonneg ‖d‖),
    mul_le_mul_of_nonneg_right hcoeff_u (sq_nonneg ‖u‖),
    mul_le_mul_of_nonneg_left (op_diff_sq_bound hlip hG0 hbet0 hba s hu)
      (show 0 ≤ 2 / r by positivity),
    show 2 / r * (4 * L ^ 2 * alp ^ 2 * ‖deltaF F s‖ ^ 2
        + 6 * L ^ 2 * bet ^ 2 * ‖deltaG G s‖ ^ 2 + 10 * L ^ 4 * alp ^ 2 * ‖xHat H s‖ ^ 2
        + 6 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 * ‖yHat yStar s‖ ^ 2) =
      8 * L ^ 2 * alp ^ 2 / r * ‖deltaF F s‖ ^ 2 + 12 * L ^ 2 * bet ^ 2 / r * ‖deltaG G s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / r * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / r * ‖yHat yStar s‖ ^ 2 by
      field_simp [hr0.ne']; ring]

/-- One-step squared-norm bound for the fast operator estimation residual `Δf`. -/
theorem deltaF_sq_one_step_bound {F G : E → E → E} {H : E → E} {yStar : E} {L lam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp)
    (gam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖deltaF F (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - lam) * ‖deltaF F s‖ ^ 2 + 2 * lam ^ 2 * ‖ξ‖ ^ 2
        - (1 / 4 - 8 * L ^ 2 * alp ^ 2 / lam ^ 2) * lam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / lam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam * ‖yHat yStar s‖ ^ 2
        + 2 * (1 - lam) * lam * ⟪ξ, deltaF F s⟫_ℝ
        + 12 * L ^ 2 * bet ^ 2 / lam * ‖deltaG G s‖ ^ 2 := by
  rw [deltaF_fastTSAStep]
  have h := op_avg_noisy_bound hlip hG0 hlam0 hlam hbet0 hba s (deltaF F s)
    (F s.x s.y - F (s.x - alp • s.f) (s.y - bet • s.g)) ξ
    (hlip.F_lip s.x (s.x - alp • s.f) s.y (s.y - bet • s.g))
  have hEq : (1 / 4 - 8 * L ^ 2 * alp ^ 2 / lam ^ 2) * lam * ‖deltaF F s‖ ^ 2 =
      lam / 4 * ‖deltaF F s‖ ^ 2 - 8 * L ^ 2 * alp ^ 2 / lam * ‖deltaF F s‖ ^ 2 := by
    field_simp [hlam0.ne']
  linarith

/-- Deterministic one-step squared-norm bound for the fast operator estimation residual before
adding the noise increment `lam • ξ`. -/
theorem deltaF_det_sq_bound {F G : E → E → E} {H : E → E} {yStar : E} {L lam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp) (s : Iterate E) :
    ‖(1 - lam) • deltaF F s + (F s.x s.y - F (s.x - alp • s.f) (s.y - bet • s.g))‖ ^ 2 ≤
      (1 - lam) * ‖deltaF F s‖ ^ 2
        - (1 / 4 - 8 * L ^ 2 * alp ^ 2 / lam ^ 2) * lam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / lam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam * ‖yHat yStar s‖ ^ 2
        + 12 * L ^ 2 * bet ^ 2 / lam * ‖deltaG G s‖ ^ 2 := by
  have h := deltaF_sq_one_step_bound hlip hG0 hlam0 hlam hbet0 hba 0 0 0 s
  rw [deltaF_fastTSAStep] at h
  simp only [smul_zero, add_zero, norm_zero, inner_zero_left, mul_zero, zero_pow two_ne_zero] at h
  exact h

/-- Orthogonal-decomposition one-step squared-norm bound for the fast operator estimation residual
`Δf`, retaining the full `Q_k`-measurable vector in the inner product with `ξ` and a unit noise
factor `lam ^ 2 * ‖ξ‖ ^ 2`. -/
theorem deltaF_sq_one_step_orthog {F G : E → E → E} {H : E → E} {yStar : E} {L lam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp)
    (gam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖deltaF F (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - lam) * ‖deltaF F s‖ ^ 2 + lam ^ 2 * ‖ξ‖ ^ 2
        - (1 / 4 - 8 * L ^ 2 * alp ^ 2 / lam ^ 2) * lam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / lam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam * ‖yHat yStar s‖ ^ 2
        + 2 * lam * ⟪(1 - lam) • deltaF F s +
            (F s.x s.y - F (s.x - alp • s.f) (s.y - bet • s.g)), ξ⟫_ℝ
        + 12 * L ^ 2 * bet ^ 2 / lam * ‖deltaG G s‖ ^ 2 := by
  rw [deltaF_fastTSAStep, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hlam0.le, mul_pow,
    real_inner_smul_right]
  linarith [deltaF_det_sq_bound hlip hG0 hlam0 hlam hbet0 hba s]

/-- One-step squared-norm bound for the slow operator estimation residual `Δg`. -/
theorem deltaG_sq_one_step_bound {F G : E → E → E} {H : E → E} {yStar : E} {L gam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hgam0 : 0 < gam) (hgam : gam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp)
    (lam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖deltaG G (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - gam) * ‖deltaG G s‖ ^ 2
        - (1 / 4 - 12 * L ^ 2 * bet ^ 2 / gam ^ 2) * gam * ‖deltaG G s‖ ^ 2
        + 2 * gam ^ 2 * ‖ψ‖ ^ 2 + 2 * (1 - gam) * gam * ⟪ψ, deltaG G s⟫_ℝ
        + 8 * L ^ 2 * alp ^ 2 / gam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / gam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / gam * ‖yHat yStar s‖ ^ 2 := by
  rw [deltaG_fastTSAStep]
  have h := op_avg_noisy_bound hlip hG0 hgam0 hgam hbet0 hba s (deltaG G s)
    (G s.x s.y - G (s.x - alp • s.f) (s.y - bet • s.g)) ψ
    (hlip.G_lip s.x (s.x - alp • s.f) s.y (s.y - bet • s.g))
  have hEq : (1 / 4 - 12 * L ^ 2 * bet ^ 2 / gam ^ 2) * gam * ‖deltaG G s‖ ^ 2 =
      gam / 4 * ‖deltaG G s‖ ^ 2 - 12 * L ^ 2 * bet ^ 2 / gam * ‖deltaG G s‖ ^ 2 := by
    field_simp [hgam0.ne']
  linarith

/-- Deterministic one-step squared-norm bound for the slow operator estimation residual before
adding the noise increment `gam • ψ`. -/
theorem deltaG_det_sq_bound {F G : E → E → E} {H : E → E} {yStar : E} {L gam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hgam0 : 0 < gam) (hgam : gam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp) (s : Iterate E) :
    ‖(1 - gam) • deltaG G s + (G s.x s.y - G (s.x - alp • s.f) (s.y - bet • s.g))‖ ^ 2 ≤
      (1 - gam) * ‖deltaG G s‖ ^ 2
        - (1 / 4 - 12 * L ^ 2 * bet ^ 2 / gam ^ 2) * gam * ‖deltaG G s‖ ^ 2
        + 8 * L ^ 2 * alp ^ 2 / gam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / gam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / gam * ‖yHat yStar s‖ ^ 2 := by
  have h := deltaG_sq_one_step_bound hlip hG0 hgam0 hgam hbet0 hba 0 0 0 s
  rw [deltaG_fastTSAStep] at h
  simp only [smul_zero, add_zero, norm_zero, inner_zero_left, mul_zero, zero_pow two_ne_zero] at h
  exact h

/-- Orthogonal-decomposition one-step squared-norm bound for the slow operator estimation residual
`Δg`, retaining the full `Q_k`-measurable vector in the inner product with `ψ` and a unit noise
factor `gam ^ 2 * ‖ψ‖ ^ 2`. -/
theorem deltaG_sq_one_step_orthog {F G : E → E → E} {H : E → E} {yStar : E} {L gam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hG0 : G (H yStar) yStar = 0)
    (hgam0 : 0 < gam) (hgam : gam ≤ 1 / 4) (hbet0 : 0 ≤ bet) (hba : bet ≤ alp)
    (lam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖deltaG G (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - gam) * ‖deltaG G s‖ ^ 2
        - (1 / 4 - 12 * L ^ 2 * bet ^ 2 / gam ^ 2) * gam * ‖deltaG G s‖ ^ 2
        + gam ^ 2 * ‖ψ‖ ^ 2
        + 2 * gam * ⟪(1 - gam) • deltaG G s +
            (G s.x s.y - G (s.x - alp • s.f) (s.y - bet • s.g)), ψ⟫_ℝ
        + 8 * L ^ 2 * alp ^ 2 / gam * ‖deltaF F s‖ ^ 2
        + 20 * L ^ 4 * alp ^ 2 / gam * ‖xHat H s‖ ^ 2
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / gam * ‖yHat yStar s‖ ^ 2 := by
  rw [deltaG_fastTSAStep, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hgam0.le, mul_pow,
    real_inner_smul_right]
  linarith [deltaG_det_sq_bound hlip hG0 hgam0 hgam hbet0 hba s]

/-- One-step squared-norm bound for the fast iterate tracking residual `x̂`. -/
theorem xHat_sq_one_step_bound {F G : E → E → E} {H : E → E} {yStar : E} {L μF μG alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    (hG0 : G (H yStar) yStar = 0)
    (hbet0 : 0 ≤ bet) (hba : bet ≤ alp) (halp : alp ≤ μF / L ^ 2)
    (lam gam : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖xHat H (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - μF * alp) * ‖xHat H s‖ ^ 2
        + L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 * ‖xHat H s‖ ^ 2
        - (μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG) * ‖xHat H s‖ ^ 2
        + μG * bet / 4 * ‖yHat yStar s‖ ^ 2
        + 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet * ‖yHat yStar s‖ ^ 2
        + (2 * alp / μF + 4 * alp ^ 2) * ‖deltaF F s‖ ^ 2
        + (bet + 4 * L ^ 2 * alp * bet) * ‖deltaG G s‖ ^ 2 := by
  by_cases hE : Nontrivial E
  · have hμGL : μG ≤ L := hsm.muG_le_lip hlip
    have halp0 : 0 ≤ alp := le_trans hbet0 hba
    have hL0 : 0 < L := hlip.L_pos
    have hμF0 : 0 < μF := hsm.muF_pos
    have hμG0 : 0 < μG := hsm.muG_pos
    set u : E := xHat H s - alp • F s.x s.y
    set v : E := H s.y - H (s.y - bet • s.g)
    set w : E := alp • deltaF F s
    have hdecomp : xHat H (fastTSAStep F G lam gam alp bet ξ ψ s) = u + v - w := by
      rw [xHat_apply, fastTSAStep_x, fastTSAStep_y]
      dsimp only [u, v, w]; rw [xHat_apply, deltaF_apply, smul_sub]; abel
    have hexp : ‖u + v - w‖ ^ 2 =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 + 2 * ⟪u, v⟫_ℝ - 2 * ⟪u, w⟫_ℝ - 2 * ⟪v, w⟫_ℝ := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left]; ring
    have hu_sq : ‖u‖ ^ 2 ≤ (1 - 2 * μF * alp + L ^ 2 * alp ^ 2) * ‖xHat H s‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg halp0, mul_pow]
      have hmono : μF * ‖xHat H s‖ ^ 2 ≤ ⟪xHat H s, F s.x s.y⟫_ℝ := by
        simpa [hlip.F_H_eq_zero s.y, xHat_apply] using hsm.F_mono s.x (H s.y) s.y
      have hF : ‖F s.x s.y‖ ≤ L * ‖xHat H s‖ := by
        simpa [hlip.F_H_eq_zero s.y, xHat_apply] using hlip.F_lip_left s.x (H s.y) s.y
      have hFsq : ‖F s.x s.y‖ ^ 2 ≤ L ^ 2 * ‖xHat H s‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hF 2
      linarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * alp by linarith),
        mul_le_mul_of_nonneg_left hFsq (sq_nonneg alp)]
    have hu_norm : ‖u‖ ≤ ‖xHat H s‖ := by
      have hL2a2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hL0)).mp halp) halp0
      have h1 : 1 - 2 * μF * alp + L ^ 2 * alp ^ 2 ≤ 1 := by linarith [mul_nonneg hμF0.le halp0]
      have hsq : ‖u‖ ^ 2 ≤ ‖xHat H s‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖xHat H s‖)]
      exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (xHat H s))).mp hsq
    set G_b : ℝ := ‖deltaG G s‖ + L * ‖xHat H s‖ + L * (1 + L) * ‖yHat yStar s‖
    have hv_norm : ‖v‖ ≤ L * bet * G_b := by
      have hH : ‖v‖ ≤ L * ‖s.y - (s.y - bet • s.g)‖ := hlip.H_lip s.y (s.y - bet • s.g)
      rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hbet0] at hH
      linarith [mul_le_mul_of_nonneg_left (norm_g_le hlip hG0 s) (mul_nonneg hL0.le hbet0)]
    have hv_sq : ‖v‖ ^ 2 ≤ 3 * L ^ 2 * bet ^ 2 *
        (‖deltaG G s‖ ^ 2 + L ^ 2 * ‖xHat H s‖ ^ 2 + L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2) := by
      have h1 : ‖v‖ ^ 2 ≤ (L * bet) ^ 2 * G_b ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
      linarith [mul_le_mul_of_nonneg_left
          (sq_add_three_le ‖deltaG G s‖ (L * ‖xHat H s‖) (L * (1 + L) * ‖yHat yStar s‖))
          (sq_nonneg (L * bet)),
        show (L * bet) ^ 2 * (3 * (‖deltaG G s‖ ^ 2 + (L * ‖xHat H s‖) ^ 2
            + (L * (1 + L) * ‖yHat yStar s‖) ^ 2)) =
          3 * L ^ 2 * bet ^ 2 * (‖deltaG G s‖ ^ 2 + L ^ 2 * ‖xHat H s‖ ^ 2
            + L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2) by ring]
    have hw_sq : ‖w‖ ^ 2 = alp ^ 2 * ‖deltaF F s‖ ^ 2 := by
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg halp0, mul_pow]
    have hA3 : -2 * ⟪u, w⟫_ℝ ≤
        μF * alp / 2 * ‖xHat H s‖ ^ 2 + 2 * alp / μF * ‖deltaF F s‖ ^ 2 := by
      have h1 : -2 * ⟪u, w⟫_ℝ ≤ alp * (2 * ‖xHat H s‖ * ‖deltaF F s‖) := by
        dsimp only [w]; rw [real_inner_smul_right]
        have hcs : -⟪u, deltaF F s⟫_ℝ ≤ ‖u‖ * ‖deltaF F s‖ := by
          simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-u) (deltaF F s)
        linarith [mul_le_mul_of_nonneg_left
          (le_trans hcs (mul_le_mul_of_nonneg_right hu_norm (norm_nonneg _)))
          (show 0 ≤ 2 * alp by linarith)]
      linarith [mul_le_mul_of_nonneg_left
          (young_real (half_pos hμF0) ‖xHat H s‖ ‖deltaF F s‖) halp0,
        show alp * (μF / 2 * ‖xHat H s‖ ^ 2 + ‖deltaF F s‖ ^ 2 / (μF / 2)) =
          μF * alp / 2 * ‖xHat H s‖ ^ 2 + 2 * alp / μF * ‖deltaF F s‖ ^ 2 by
          field_simp [hμF0.ne']]
    have hA4 : 2 * ⟪u, v⟫_ℝ ≤
        (3 * L ^ 2 * bet + 4 * L ^ 4 * (1 + L) ^ 2 * bet / μG) * ‖xHat H s‖ ^ 2
          + bet * ‖deltaG G s‖ ^ 2 + μG * bet / 4 * ‖yHat yStar s‖ ^ 2 := by
      have h1 : 2 * ⟪u, v⟫_ℝ ≤ bet * (2 * L * ‖xHat H s‖ * G_b) := by
        linarith [real_inner_le_norm u v,
          mul_le_mul hu_norm hv_norm (norm_nonneg v) (norm_nonneg (xHat H s))]
      have hy : 2 * (L ^ 2 * (1 + L) * ‖xHat H s‖) * ‖yHat yStar s‖ ≤
          4 * L ^ 4 * (1 + L) ^ 2 / μG * ‖xHat H s‖ ^ 2 + μG / 4 * ‖yHat yStar s‖ ^ 2 := by
        linarith [young_real (show 0 < μG / 4 by linarith) ‖yHat yStar s‖
            (L ^ 2 * (1 + L) * ‖xHat H s‖),
          show (L ^ 2 * (1 + L) * ‖xHat H s‖) ^ 2 / (μG / 4) =
            4 * L ^ 4 * (1 + L) ^ 2 / μG * ‖xHat H s‖ ^ 2 by field_simp [hμG0.ne']]
      have hsum : 2 * L * ‖xHat H s‖ * G_b ≤
          (3 * L ^ 2 + 4 * L ^ 4 * (1 + L) ^ 2 / μG) * ‖xHat H s‖ ^ 2
            + ‖deltaG G s‖ ^ 2 + μG / 4 * ‖yHat yStar s‖ ^ 2 := by
        dsimp only [G_b]
        linarith [two_mul_le_sq_add_sq (L * ‖xHat H s‖) ‖deltaG G s‖,
          show (L * ‖xHat H s‖) ^ 2 = L ^ 2 * ‖xHat H s‖ ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left hsum hbet0,
        show bet * ((3 * L ^ 2 + 4 * L ^ 4 * (1 + L) ^ 2 / μG) * ‖xHat H s‖ ^ 2
            + ‖deltaG G s‖ ^ 2 + μG / 4 * ‖yHat yStar s‖ ^ 2) =
          (3 * L ^ 2 * bet + 4 * L ^ 4 * (1 + L) ^ 2 * bet / μG) * ‖xHat H s‖ ^ 2
            + bet * ‖deltaG G s‖ ^ 2 + μG * bet / 4 * ‖yHat yStar s‖ ^ 2 by field_simp [hμG0.ne']]
    have hA5 : -2 * ⟪v, w⟫_ℝ ≤
        L ^ 4 * alp * bet * ‖xHat H s‖ ^ 2 + 3 * alp * bet * ‖deltaF F s‖ ^ 2
          + L ^ 2 * alp * bet * ‖deltaG G s‖ ^ 2
          + L ^ 4 * (1 + L) ^ 2 * alp * bet * ‖yHat yStar s‖ ^ 2 := by
      have h1 : -2 * ⟪v, w⟫_ℝ ≤ (alp * bet) * (2 * L * G_b * ‖deltaF F s‖) := by
        dsimp only [w]; rw [real_inner_smul_right]
        have hcs : -⟪v, deltaF F s⟫_ℝ ≤ ‖v‖ * ‖deltaF F s‖ := by
          simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-v) (deltaF F s)
        linarith [mul_le_mul_of_nonneg_left
          (le_trans hcs (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _)))
          (show 0 ≤ 2 * alp by linarith)]
      have hsum : 2 * L * G_b * ‖deltaF F s‖ ≤
          L ^ 4 * ‖xHat H s‖ ^ 2 + 3 * ‖deltaF F s‖ ^ 2
            + L ^ 2 * ‖deltaG G s‖ ^ 2 + L ^ 4 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 := by
        dsimp only [G_b]
        linarith [two_mul_le_sq_add_sq (L * ‖deltaG G s‖) ‖deltaF F s‖,
          two_mul_le_sq_add_sq (L ^ 2 * ‖xHat H s‖) ‖deltaF F s‖,
          two_mul_le_sq_add_sq (L ^ 2 * (1 + L) * ‖yHat yStar s‖) ‖deltaF F s‖,
          show (L * ‖deltaG G s‖) ^ 2 = L ^ 2 * ‖deltaG G s‖ ^ 2 by ring,
          show (L ^ 2 * ‖xHat H s‖) ^ 2 = L ^ 4 * ‖xHat H s‖ ^ 2 by ring,
          show (L ^ 2 * (1 + L) * ‖yHat yStar s‖) ^ 2 =
            L ^ 4 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 by ring]
      linarith [mul_le_mul_of_nonneg_left hsum (mul_nonneg halp0 hbet0)]
    have hba_ab : bet ^ 2 ≤ alp * bet := by linarith [mul_le_mul_of_nonneg_right hba hbet0, sq bet]
    have hab_a2 : alp * bet ≤ alp ^ 2 := by linarith [mul_le_mul_of_nonneg_left hba halp0, sq alp]
    have hba_a2 : bet ^ 2 ≤ alp ^ 2 := le_trans hba_ab hab_a2
    have hcoeff_x : 3 * L ^ 2 * bet + 4 * L ^ 4 * (1 + L) ^ 2 * bet / μG ≤
        4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG := by
      have h3L2 : 3 * L ^ 2 * bet ≤ 4 * L ^ 3 * bet / μG := (le_div_iff₀ hμG0).mpr (by
        linarith [mul_le_mul_of_nonneg_left hμGL (show 0 ≤ 3 * L ^ 2 * bet by positivity),
          show 0 ≤ L ^ 3 * bet by positivity])
      linarith [show 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG =
        4 * L ^ 3 * bet / μG + 4 * L ^ 4 * (1 + L) ^ 2 * bet / μG by field_simp [hμG0.ne']]
    rw [hdecomp, hexp]
    linarith [mul_le_mul_of_nonneg_right hcoeff_x (sq_nonneg ‖xHat H s‖),
      mul_le_mul_of_nonneg_right hba_a2 (show 0 ≤ 3 * L ^ 4 * ‖xHat H s‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hab_a2 (show 0 ≤ L ^ 4 * ‖xHat H s‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hba_ab
        (show 0 ≤ 3 * L ^ 4 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hab_a2 (show 0 ≤ 3 * ‖deltaF F s‖ ^ 2 by positivity),
      mul_le_mul_of_nonneg_right hba_ab (show 0 ≤ 3 * L ^ 2 * ‖deltaG G s‖ ^ 2 by positivity)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hz : ∀ v : E, ‖v‖ = 0 := fun v ↦ by rw [Subsingleton.elim v 0, norm_zero]
    simp only [hz]; norm_num

/-- One-step squared-norm bound for the slow iterate error `ŷ`. -/
theorem yHat_sq_one_step_bound {F G : E → E → E} {H : E → E} {yStar : E} {L μF μG bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    (hG0 : G (H yStar) yStar = 0)
    (hbet0 : 0 ≤ bet) (hbet : bet ≤ μG / (4 * L ^ 2 * (1 + L) ^ 2))
    (lam gam alp : ℝ) (ξ ψ : E) (s : Iterate E) :
    ‖yHat yStar (fastTSAStep F G lam gam alp bet ξ ψ s)‖ ^ 2 ≤
      (1 - μG * bet) * ‖yHat yStar s‖ ^ 2
        - μG * bet / 2 * ‖yHat yStar s‖ ^ 2
        + (8 * bet / μG + 2 * bet ^ 2) * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) := by
  have hL0 : 0 < L := hlip.L_pos
  have hμG0 : 0 < μG := hsm.muG_pos
  set u : E := yHat yStar s - bet • G (H s.y) s.y
  set v : E := bet • ((G (H s.y) s.y - G s.x s.y) - deltaG G s)
  have hdecomp : yHat yStar (fastTSAStep F G lam gam alp bet ξ ψ s) = u + v := by
    rw [yHat_apply, fastTSAStep_y]
    dsimp only [u, v]; rw [yHat_apply, deltaG_apply, smul_sub, smul_sub, smul_sub]; abel
  have hu_sq :
      ‖u‖ ^ 2 ≤ (1 - 2 * μG * bet + L ^ 2 * (1 + L) ^ 2 * bet ^ 2) * ‖yHat yStar s‖ ^ 2 := by
    dsimp only [u]
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hbet0, mul_pow]
    have hmono : μG * ‖yHat yStar s‖ ^ 2 ≤ ⟪yHat yStar s, G (H s.y) s.y⟫_ℝ := by
      rw [yHat_apply]; exact hsm.G_mono s.y
    have hG : ‖G (H s.y) s.y‖ ≤ L * (1 + L) * ‖yHat yStar s‖ := by
      simpa [hG0, yHat_apply] using hlip.G_H_lip s.y yStar
    have hGsq : ‖G (H s.y) s.y‖ ^ 2 ≤ L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) hG 2,
        show (L * (1 + L) * ‖yHat yStar s‖) ^ 2 = L ^ 2 * (1 + L) ^ 2 * ‖yHat yStar s‖ ^ 2 by ring]
    linarith [mul_le_mul_of_nonneg_left hmono (show 0 ≤ 2 * bet by linarith),
      mul_le_mul_of_nonneg_left hGsq (sq_nonneg bet)]
  have hL2b : L ^ 2 * (1 + L) ^ 2 * bet ^ 2 ≤ μG * bet / 4 := by
    have h1 := (le_div_iff₀ (show 0 < 4 * L ^ 2 * (1 + L) ^ 2 by positivity)).mp hbet
    linarith [mul_le_mul_of_nonneg_left h1 hbet0, sq bet]
  have hu_norm : ‖u‖ ≤ ‖yHat yStar s‖ := by
    have h1 : 1 - 2 * μG * bet + L ^ 2 * (1 + L) ^ 2 * bet ^ 2 ≤ 1 := by
      linarith [mul_nonneg hμG0.le hbet0]
    have hsq : ‖u‖ ^ 2 ≤ ‖yHat yStar s‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖yHat yStar s‖)]
    exact (sq_le_sq₀ (norm_nonneg u) (norm_nonneg (yHat yStar s))).mp hsq
  have hv_norm : ‖v‖ ≤ bet * (L * ‖xHat H s‖ + ‖deltaG G s‖) := by
    dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg hbet0]
    have hG : ‖G (H s.y) s.y - G s.x s.y‖ ≤ L * ‖xHat H s‖ := by
      simpa [norm_sub_rev, xHat_apply] using hlip.G_lip_left (H s.y) s.x s.y
    exact mul_le_mul_of_nonneg_left
      (by linarith [norm_sub_le (G (H s.y) s.y - G s.x s.y) (deltaG G s)]) hbet0
  have hv_sq : ‖v‖ ^ 2 ≤ 2 * bet ^ 2 * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) := by
    have h1 : ‖v‖ ^ 2 ≤ bet ^ 2 * (L * ‖xHat H s‖ + ‖deltaG G s‖) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
    linarith [mul_le_mul_of_nonneg_left
        (sq_add_le_two_mul_sq (L * ‖xHat H s‖) ‖deltaG G s‖) (sq_nonneg bet),
      show (L * ‖xHat H s‖) ^ 2 = L ^ 2 * ‖xHat H s‖ ^ 2 by ring]
  have hcross : 2 * ⟪u, v⟫_ℝ ≤
      μG * bet / 4 * ‖yHat yStar s‖ ^ 2
        + 8 * bet / μG * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) := by
    have h1 : 2 * ⟪u, v⟫_ℝ ≤ bet * (2 * ‖yHat yStar s‖ * (L * ‖xHat H s‖ + ‖deltaG G s‖)) := by
      linarith [real_inner_le_norm u v,
        mul_le_mul hu_norm hv_norm (norm_nonneg v) (norm_nonneg (yHat yStar s))]
    have hinner : 2 * ‖yHat yStar s‖ * (L * ‖xHat H s‖ + ‖deltaG G s‖) ≤
        μG / 4 * ‖yHat yStar s‖ ^ 2 + 8 / μG * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) := by
      linarith [young_real (show 0 < μG / 4 by linarith) ‖yHat yStar s‖
          (L * ‖xHat H s‖ + ‖deltaG G s‖),
        div_le_div_of_nonneg_right
          (sq_add_le_two_mul_sq (L * ‖xHat H s‖) ‖deltaG G s‖) (show 0 ≤ μG / 4 by linarith),
        show (2 * (L * ‖xHat H s‖) ^ 2 + 2 * ‖deltaG G s‖ ^ 2) / (μG / 4) =
          8 / μG * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) by field_simp [hμG0.ne']; ring]
    linarith [mul_le_mul_of_nonneg_left hinner hbet0,
      show bet * (μG / 4 * ‖yHat yStar s‖ ^ 2
          + 8 / μG * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2)) =
        μG * bet / 4 * ‖yHat yStar s‖ ^ 2
          + 8 * bet / μG * (L ^ 2 * ‖xHat H s‖ ^ 2 + ‖deltaG G s‖ ^ 2) by field_simp [hμG0.ne']]
  rw [hdecomp, norm_add_sq_real]
  linarith [mul_le_mul_of_nonneg_right hL2b (sq_nonneg ‖yHat yStar s‖)]

end ResidualOneStepBounds

section StepSizeAndLyapunov

private theorem stepSize_A1_nonneg {L μF μG lam alp : ℝ}
    (hL0 : 0 < L) (hμG0 : 0 < μG) (hμGF : μG ≤ μF) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4)
    (halp0 : 0 < alp) (hL_al : L * (alp / lam) ≤ 1 / 24)
    (hal2 : alp / lam ≤ μG / (144 * (1 + μG))) (hal_small : alp / lam ≤ 1 / 144) :
    0 ≤ lam / 4 - 8 * L ^ 2 * alp ^ 2 / lam - 8 * L ^ 2 * alp ^ 2 / lam
      - 2 * alp / μF - 4 * alp ^ 2 := by
  have hμF0 : 0 < μF := lt_of_lt_of_le hμG0 hμGF
  have ht1 : 16 * L ^ 2 * (alp / lam) ^ 2 ≤ 1 / 36 := by
    linarith [pow_le_pow_left₀ (by positivity) hL_al 2,
      show (L * (alp / lam)) ^ 2 = L ^ 2 * (alp / lam) ^ 2 by ring]
  have ht2 : 2 * (alp / lam) / μF ≤ 1 / 72 := by
    have h1 := le_trans hal2 (div_le_div_of_nonneg_right hμGF (show 0 ≤ 144 * (1 + μG) by linarith))
    have h2 : (alp / lam) / μF ≤ 1 / 144 := (div_le_iff₀ hμF0).mpr (le_trans h1
      (by rw [div_le_iff₀ (by positivity)]; nlinarith))
    linarith [show 2 * (alp / lam) / μF = 2 * ((alp / lam) / μF) by ring]
  have ht3 : 4 * lam * (alp / lam) ^ 2 ≤ 1 / 20736 := by
    linarith [mul_le_mul hlam (pow_le_pow_left₀ (by positivity) hal_small 2)
      (sq_nonneg _) (by norm_num)]
  calc 0 ≤ lam * (1 / 4 - 16 * L ^ 2 * (alp / lam) ^ 2 - 2 * (alp / lam) / μF
        - 4 * lam * (alp / lam) ^ 2) := mul_nonneg hlam0.le (by linarith)
    _ = _ := by field_simp [hlam0.ne', hμF0.ne']; ring

private theorem stepSize_A2_nonneg {L μG lam alp bet : ℝ}
    (hL0 : 0 < L) (hμG0 : 0 < μG) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hbet0 : 0 < bet)
    (hbet_le_alp : bet ≤ alp) (hL_al : L * (alp / lam) ≤ 1 / 24)
    (hal2 : alp / lam ≤ μG / (144 * (1 + μG))) (hal_small : alp / lam ≤ 1 / 144) :
    0 ≤ lam / 4 - 12 * L ^ 2 * bet ^ 2 / lam - 12 * L ^ 2 * bet ^ 2 / lam
      - (8 + μG) * bet / μG - 4 * L ^ 2 * alp * bet - 2 * bet ^ 2 := by
  have halp0 : 0 < alp := lt_of_lt_of_le hbet0 hbet_le_alp
  have hbl_le_al : bet / lam ≤ alp / lam := div_le_div_of_nonneg_right hbet_le_alp hlam0.le
  have hL_bl : L * (bet / lam) ≤ 1 / 24 :=
    le_trans (mul_le_mul_of_nonneg_left hbl_le_al hL0.le) hL_al
  have ht1 : 24 * L ^ 2 * (bet / lam) ^ 2 ≤ 1 / 24 := by
    linarith [pow_le_pow_left₀ (by positivity) hL_bl 2,
      show (L * (bet / lam)) ^ 2 = L ^ 2 * (bet / lam) ^ 2 by ring]
  have ht2 : (8 + μG) * (bet / lam) / μG ≤ 1 / 18 := by
    have h2 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_trans hbl_le_al hal2) (show 0 ≤ 8 + μG by linarith)) hμG0.le
    have h3 : (8 + μG) / (144 * (1 + μG)) ≤ 1 / 18 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [show (8 + μG) * (μG / (144 * (1 + μG))) / μG =
      (8 + μG) / (144 * (1 + μG)) by field_simp [hμG0.ne']]
  have ht3 : 4 * L ^ 2 * lam * (alp / lam) * (bet / lam) ≤ 1 / 576 := by
    linarith [mul_le_mul hlam (mul_le_mul hL_al hL_bl (by positivity) (by norm_num))
        (by positivity) (by norm_num),
      show 4 * L ^ 2 * lam * (alp / lam) * (bet / lam) =
        4 * (lam * ((L * (alp / lam)) * (L * (bet / lam)))) by ring]
  have ht4 : 2 * lam * (bet / lam) ^ 2 ≤ 1 / 41472 := by
    linarith [mul_le_mul hlam (pow_le_pow_left₀ (by positivity) (le_trans hbl_le_al hal_small) 2)
      (sq_nonneg _) (by norm_num)]
  calc 0 ≤ lam * (1 / 4 - 24 * L ^ 2 * (bet / lam) ^ 2 - (8 + μG) * (bet / lam) / μG
        - 4 * L ^ 2 * lam * (alp / lam) * (bet / lam) - 2 * lam * (bet / lam) ^ 2) :=
      mul_nonneg hlam0.le (by linarith)
    _ = _ := by field_simp [hlam0.ne', hμG0.ne']; ring

private theorem stepSize_A3_nonneg {L μF μG lam alp bet : ℝ}
    (hL0 : 0 < L) (hμG0 : 0 < μG) (hμGF : μG ≤ μF)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (halp0 : 0 < alp) (hbet0 : 0 < bet)
    (hba : bet / alp ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4)) (hba_small : bet / alp ≤ 1 / 32)
    (ha1 : alp ≤ μF / (32 * L ^ 2 * (L + 1) ^ 2))
    (hal3 : alp / lam ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2)) :
    0 ≤ μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG
      - 8 * L ^ 2 * bet / μG - 20 * L ^ 4 * alp ^ 2 / lam - 20 * L ^ 4 * alp ^ 2 / lam
      - L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 - 2 * L ^ 2 * bet ^ 2 := by
  have hμF0 : 0 < μF := lt_of_lt_of_le hμG0 hμGF
  have hpoly : 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) + 8 * L ^ 2 ≤ 8 * L ^ 2 * (1 + L) ^ 4 := by
    linarith [show 8 * L ^ 2 * (1 + L) ^ 4 - (4 * L ^ 3 * (1 + L * (1 + L) ^ 2) + 8 * L ^ 2) =
        4 * L ^ 2 * (7 * L + 11 * L ^ 2 + 6 * L ^ 3 + L ^ 4) by ring,
      show 0 ≤ 4 * L ^ 2 * (7 * L + 11 * L ^ 2 + 6 * L ^ 3 + L ^ 4) by positivity]
  have ht1 : (4 * L ^ 3 * (1 + L * (1 + L) ^ 2) + 8 * L ^ 2) * (bet / alp) / μG ≤ μF / 4 := by
    linarith [div_le_div_of_nonneg_right
        (mul_le_mul hpoly hba (by positivity) (by positivity)) hμG0.le,
      show (8 * L ^ 2 * (1 + L) ^ 4) * (μF * μG / (32 * L ^ 2 * (1 + L) ^ 4)) / μG =
        μF / 4 by field_simp [hL0.ne', (show (1 + L) ≠ 0 by linarith), hμG0.ne']; ring]
  have hL4_al : L ^ 4 * (alp / lam) ≤ μF / 192 := by
    have h2 : μG / (192 * (1 + L) ^ 2) ≤ μF / 192 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (1 + L) ^ 2 by nlinarith) hμF0.le]
    linarith [mul_le_mul_of_nonneg_left hal3 (show 0 ≤ L ^ 4 by positivity),
      show L ^ 4 * (μG / (192 * L ^ 4 * (1 + L) ^ 2)) =
        μG / (192 * (1 + L) ^ 2) by field_simp [hL0.ne']]
  have ht3a : 4 * L ^ 4 * alp ≤ 1 / 192 * μF := by
    linarith [mul_le_mul hlam hL4_al (by positivity) (by norm_num),
      show 4 * L ^ 4 * alp = 4 * (lam * (L ^ 4 * (alp / lam))) by field_simp [hlam0.ne']]
  have hL2_alp : L ^ 2 * alp ≤ μF / 32 := by
    have h2 : μF / (32 * (L + 1) ^ 2) ≤ μF / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (L + 1) ^ 2 by nlinarith) hμF0.le]
    linarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg L),
      show L ^ 2 * (μF / (32 * L ^ 2 * (L + 1) ^ 2)) =
        μF / (32 * (L + 1) ^ 2) by field_simp [hL0.ne']]
  have ht4 : 2 * L ^ 2 * alp * (bet / alp) ^ 2 ≤ μF / 16384 := by
    linarith [mul_le_mul hL2_alp (pow_le_pow_left₀ (by positivity) hba_small 2)
      (sq_nonneg _) (by positivity)]
  calc 0 ≤ alp * (μF / 2 - (4 * L ^ 3 * (1 + L * (1 + L) ^ 2) + 8 * L ^ 2) * (bet / alp) / μG
        - 40 * L ^ 4 * (alp / lam) - 4 * L ^ 4 * alp - L ^ 2 * alp
        - 2 * L ^ 2 * alp * (bet / alp) ^ 2) := mul_nonneg halp0.le (by linarith)
    _ = _ := by field_simp [halp0.ne', hlam0.ne', hμG0.ne']; ring

private theorem stepSize_A4_nonneg {L μG lam alp bet : ℝ}
    (hL0 : 0 < L) (hμG0 : 0 < μG) (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (hbet0 : 0 < bet)
    (hbet_le_alp : bet ≤ alp) (hal3 : alp / lam ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2)) :
    0 ≤ μG * bet / 4 - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam
      - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam - 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet := by
  have halp0 : 0 < alp := lt_of_lt_of_le hbet0 hbet_le_alp
  have hC_al : L ^ 4 * (1 + L) ^ 2 * (alp / lam) ≤ μG / 192 := by
    linarith [mul_le_mul_of_nonneg_left hal3 (show 0 ≤ L ^ 4 * (1 + L) ^ 2 by positivity),
      show L ^ 4 * (1 + L) ^ 2 * (μG / (192 * L ^ 4 * (1 + L) ^ 2)) =
        μG / 192 by field_simp [hL0.ne', (show (1 + L) ≠ 0 by linarith)]]
  have ht1 : 24 * L ^ 4 * (1 + L) ^ 2 * (bet / lam) ≤ μG / 8 := by
    linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hbet_le_alp hlam0.le)
      (show 0 ≤ L ^ 4 * (1 + L) ^ 2 by positivity)]
  have ht2 : 4 * L ^ 4 * (1 + L) ^ 2 * alp ≤ μG / 192 := by
    linarith [mul_le_mul hlam hC_al (by positivity) (by norm_num),
      show 4 * L ^ 4 * (1 + L) ^ 2 * alp =
        4 * (lam * (L ^ 4 * (1 + L) ^ 2 * (alp / lam))) by field_simp [hlam0.ne']]
  calc 0 ≤ bet * (μG / 4 - 24 * L ^ 4 * (1 + L) ^ 2 * (bet / lam)
        - 4 * L ^ 4 * (1 + L) ^ 2 * alp) := mul_nonneg hbet0.le (by linarith)
    _ = _ := by field_simp [hlam0.ne']; ring

/-- Under the coupled step-size conditions of the main convergence theorem (with `gam = lam`),
the step sizes satisfy all prerequisite bounds for the one-step residual lemmas, the contraction
rate comparisons `μG * bet ≤ μF * alp` and `μG * bet ≤ lam`, and nonnegativity of the four
Lyapunov damping coefficients `A₁, A₂, A₃, A₄`. -/
theorem stepSize_lyapunov_coeffs_nonneg {L μF μG lam alp bet : ℝ}
    (hμG0 : 0 < μG) (hμGF : μG ≤ μF) (hμFL : μF ≤ L)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (halp0 : 0 < alp) (hbet0 : 0 < bet)
    (hba : bet / alp ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp / lam ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2)))) :
    bet ≤ alp ∧
      alp ≤ μF / L ^ 2 ∧
      bet ≤ μG / (4 * L ^ 2 * (1 + L) ^ 2) ∧
      μG * bet ≤ μF * alp ∧
      μG * bet ≤ lam ∧
      0 ≤ lam / 4 - 8 * L ^ 2 * alp ^ 2 / lam - 8 * L ^ 2 * alp ^ 2 / lam
          - 2 * alp / μF - 4 * alp ^ 2 ∧
      0 ≤ lam / 4 - 12 * L ^ 2 * bet ^ 2 / lam - 12 * L ^ 2 * bet ^ 2 / lam
          - (8 + μG) * bet / μG - 4 * L ^ 2 * alp * bet - 2 * bet ^ 2 ∧
      0 ≤ μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG
          - 8 * L ^ 2 * bet / μG - 20 * L ^ 4 * alp ^ 2 / lam - 20 * L ^ 4 * alp ^ 2 / lam
          - L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 - 2 * L ^ 2 * bet ^ 2 ∧
      0 ≤ μG * bet / 4 - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam
          - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam - 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet := by
  have hμF0 : 0 < μF := lt_of_lt_of_le hμG0 hμGF
  have hL0 : 0 < L := lt_of_lt_of_le hμF0 hμFL
  have h1L2 : (1 : ℝ) ≤ (1 + L) ^ 2 := by nlinarith
  have h1L4 : (1 : ℝ) ≤ (1 + L) ^ 4 := by nlinarith
  have ha1 : alp ≤ μF / (32 * L ^ 2 * (L + 1) ^ 2) := le_trans ha (min_le_left _ _)
  have hal1 : alp / lam ≤ 1 / (24 * L) := le_trans hal (min_le_left _ _)
  have hal2 : alp / lam ≤ μG / (144 * (1 + μG)) :=
    le_trans hal (le_trans (min_le_right _ _) (min_le_left _ _))
  have hal3 : alp / lam ≤ μG / (192 * L ^ 4 * (1 + L) ^ 2) :=
    le_trans hal (le_trans (min_le_right _ _) (min_le_right _ _))
  have hba_small : bet / alp ≤ 1 / 32 := by
    refine le_trans hba ?_; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hprod : μF * μG ≤ L ^ 2 := by
      linarith [mul_le_mul hμFL (le_trans hμGF hμFL) hμG0.le hL0.le, sq L]
    linarith [mul_le_mul_of_nonneg_left h1L4 (show 0 ≤ 32 * L ^ 2 by positivity)]
  have hbet_le_alp : bet ≤ alp := by linarith [(div_le_iff₀ halp0).mp hba_small]
  have hL_al : L * (alp / lam) ≤ 1 / 24 := by
    linarith [mul_le_mul_of_nonneg_left hal1 hL0.le,
      show L * (1 / (24 * L)) = 1 / 24 by field_simp [hL0.ne']]
  have hal_small : alp / lam ≤ 1 / 144 := by
    refine le_trans hal2 ?_; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hL_alp_lam : L * alp ≤ lam / 24 := by
    linarith [mul_le_mul_of_nonneg_left hL_al hlam0.le,
      show lam * (L * (alp / lam)) = L * alp by field_simp [hlam0.ne']]
  have halp_le_muF : alp ≤ μF / L ^ 2 := by
    refine le_trans ha1 ?_; rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL0)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (L + 1) ^ 2 by nlinarith)
      (show 0 ≤ 32 * μF * L ^ 2 by positivity), show 0 ≤ μF * L ^ 2 by positivity]
  have hbet_le_yhat : bet ≤ μG / (4 * L ^ 2 * (1 + L) ^ 2) := by
    have h1 : bet ≤ (alp * μF) * μG / (32 * L ^ 2 * (1 + L) ^ 4) := by
      linarith [(div_le_iff₀ halp0).mp hba,
        show μF * μG / (32 * L ^ 2 * (1 + L) ^ 4) * alp =
          (alp * μF) * μG / (32 * L ^ 2 * (1 + L) ^ 4) by ring]
    have h2 : alp * μF ≤ 1 / 96 :=
      le_trans (mul_le_mul_of_nonneg_left hμFL halp0.le) (by linarith)
    refine le_trans h1 ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb_le : L ^ 2 * (1 + L) ^ 2 ≤ L ^ 2 * (1 + L) ^ 4 :=
      mul_le_mul_of_nonneg_left (by
        linarith [mul_le_mul_of_nonneg_left h1L2 (sq_nonneg (1 + L)),
          show (1 + L) ^ 2 * (1 + L) ^ 2 = (1 + L) ^ 4 by ring]) (sq_nonneg L)
    have h5 := mul_le_mul (show 4 * (alp * μF) ≤ 32 by linarith) hb_le (by positivity) (by norm_num)
    linarith [mul_le_mul_of_nonneg_left (show (alp * μF) * (4 * L ^ 2 * (1 + L) ^ 2) ≤
      32 * L ^ 2 * (1 + L) ^ 4 by linarith) hμG0.le]
  have hmuG_bet_le_lam : μG * bet ≤ lam := by
    linarith [mul_le_mul (le_trans hμGF hμFL) hbet_le_alp hbet0.le hL0.le]
  exact ⟨hbet_le_alp, halp_le_muF, hbet_le_yhat, mul_le_mul hμGF hbet_le_alp hbet0.le hμF0.le,
    hmuG_bet_le_lam,
    stepSize_A1_nonneg hL0 hμG0 hμGF hlam0 hlam halp0 hL_al hal2 hal_small,
    stepSize_A2_nonneg hL0 hμG0 hlam0 hlam hbet0 hbet_le_alp hL_al hal2 hal_small,
    stepSize_A3_nonneg hL0 hμG0 hμGF hlam0 hlam halp0 hbet0 hba hba_small ha1 hal3,
    stepSize_A4_nonneg hL0 hμG0 hlam0 hlam hbet0 hbet_le_alp hal3⟩

private theorem lyapunov_combine {a b c d lam alp bet L μF μG : ℝ}
    (hlam0 : 0 < lam) (hμF0 : 0 < μF) (hμG0 : 0 < μG)
    (h1 : μG * bet ≤ μF * alp) (h2 : μG * bet ≤ lam)
    (hA1 : 0 ≤ lam / 4 - 8 * L ^ 2 * alp ^ 2 / lam - 8 * L ^ 2 * alp ^ 2 / lam
        - 2 * alp / μF - 4 * alp ^ 2)
    (hA2 : 0 ≤ lam / 4 - 12 * L ^ 2 * bet ^ 2 / lam - 12 * L ^ 2 * bet ^ 2 / lam
        - (8 + μG) * bet / μG - 4 * L ^ 2 * alp * bet - 2 * bet ^ 2)
    (hA3 : 0 ≤ μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG
        - 8 * L ^ 2 * bet / μG - 20 * L ^ 4 * alp ^ 2 / lam - 20 * L ^ 4 * alp ^ 2 / lam
        - L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 - 2 * L ^ 2 * bet ^ 2)
    (hA4 : 0 ≤ μG * bet / 4 - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam
        - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam - 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((1 - lam) * a - (1 / 4 - 8 * L ^ 2 * alp ^ 2 / lam ^ 2) * lam * a
        + 20 * L ^ 4 * alp ^ 2 / lam * c + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam * d
        + 12 * L ^ 2 * bet ^ 2 / lam * b)
      + ((1 - lam) * b - (1 / 4 - 12 * L ^ 2 * bet ^ 2 / lam ^ 2) * lam * b
        + 8 * L ^ 2 * alp ^ 2 / lam * a + 20 * L ^ 4 * alp ^ 2 / lam * c
        + 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam * d)
      + ((1 - μF * alp) * c + L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 * c
        - (μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG) * c
        + μG * bet / 4 * d + 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet * d
        + (2 * alp / μF + 4 * alp ^ 2) * a + (bet + 4 * L ^ 2 * alp * bet) * b)
      + ((1 - μG * bet) * d - μG * bet / 2 * d
        + (8 * bet / μG + 2 * bet ^ 2) * (L ^ 2 * c + b)) ≤
      (1 - μG * bet) * (a + b + c + d) := by
  calc
    _ = (1 - lam) * a + (1 - lam) * b + (1 - μF * alp) * c + (1 - μG * bet) * d
          - (lam / 4 - 8 * L ^ 2 * alp ^ 2 / lam - 8 * L ^ 2 * alp ^ 2 / lam
              - 2 * alp / μF - 4 * alp ^ 2) * a
          - (lam / 4 - 12 * L ^ 2 * bet ^ 2 / lam - 12 * L ^ 2 * bet ^ 2 / lam
              - (8 + μG) * bet / μG - 4 * L ^ 2 * alp * bet - 2 * bet ^ 2) * b
          - (μF * alp / 2 - 4 * L ^ 3 * (1 + L * (1 + L) ^ 2) * bet / μG
              - 8 * L ^ 2 * bet / μG - 20 * L ^ 4 * alp ^ 2 / lam - 20 * L ^ 4 * alp ^ 2 / lam
              - L ^ 2 * (4 * L ^ 2 + 1) * alp ^ 2 - 2 * L ^ 2 * bet ^ 2) * c
          - (μG * bet / 4 - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam
              - 12 * L ^ 4 * (1 + L) ^ 2 * bet ^ 2 / lam
              - 4 * L ^ 4 * (1 + L) ^ 2 * alp * bet) * d := by
        field_simp [hlam0.ne', hμF0.ne', hμG0.ne']; ring
    _ ≤ (1 - μG * bet) * (a + b + c + d) := by
        linarith [mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 - μG * bet by linarith) ha,
          mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 - μG * bet by linarith) hb,
          mul_le_mul_of_nonneg_right (show 1 - μF * alp ≤ 1 - μG * bet by linarith) hc,
          mul_nonneg hA1 ha, mul_nonneg hA2 hb, mul_nonneg hA3 hc, mul_nonneg hA4 hd]

section PointwiseLyapunov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise one-step contraction inequality for the candidate Lyapunov function `V` with
`gam = lam`, matching the noise factor `2 * lam ^ 2 * (‖ξ‖ ^ 2 + ‖ψ‖ ^ 2)` and linear noise
cross term `2 * (1 - lam) * lam * (⟪ξ, Δf⟫ + ⟪ψ, Δg⟫)`. -/
theorem lyapunov_one_step_pointwise {F G : E → E → E} {H : E → E} {yStar : E}
    {L μF μG lam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    (hG0 : G (H yStar) yStar = 0)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (halp0 : 0 < alp) (hbet0 : 0 < bet)
    (hba : bet / alp ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp / lam ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))))
    (ξ ψ : E) (s : Iterate E) :
    lyapunov F G H yStar (fastTSAStep F G lam lam alp bet ξ ψ s) ≤
      (1 - μG * bet) * lyapunov F G H yStar s
        + 2 * lam ^ 2 * (‖ξ‖ ^ 2 + ‖ψ‖ ^ 2)
        + 2 * (1 - lam) * lam * (⟪ξ, deltaF F s⟫_ℝ + ⟪ψ, deltaG G s⟫_ℝ) := by
  by_cases hE : Nontrivial E
  · rcases stepSize_lyapunov_coeffs_nonneg hsm.muG_pos hsm.muG_le_muF (hsm.muF_le_lip hlip)
      hlam0 hlam halp0 hbet0 hba ha hal with ⟨hba', ha', hb', h1, h2, hA1, hA2, hA3, hA4⟩
    rw [lyapunov_apply, lyapunov_apply]
    linarith [deltaF_sq_one_step_bound hlip hG0 hlam0 hlam hbet0.le hba' lam ξ ψ s,
      deltaG_sq_one_step_bound hlip hG0 hlam0 hlam hbet0.le hba' lam ξ ψ s,
      xHat_sq_one_step_bound hlip hsm hG0 hbet0.le hba' ha' lam lam ξ ψ s,
      yHat_sq_one_step_bound hlip hsm hG0 hbet0.le hb' lam lam alp ξ ψ s,
      lyapunov_combine hlam0 hsm.muF_pos hsm.muG_pos h1 h2 hA1 hA2 hA3 hA4
        (sq_nonneg ‖deltaF F s‖) (sq_nonneg ‖deltaG G s‖)
        (sq_nonneg ‖xHat H s‖) (sq_nonneg ‖yHat yStar s‖)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hz (v : E) : ‖v‖ = 0 := by rw [Subsingleton.elim v 0, norm_zero]
    have hi (u v : E) : ⟪u, v⟫_ℝ = 0 := by rw [Subsingleton.elim u 0, inner_zero_left]
    simp only [lyapunov_apply, hz, hi]; norm_num

/-- Orthogonal-decomposition pointwise one-step contraction inequality for the candidate Lyapunov
function `V` with `gam = lam`, achieving unit noise coefficient `lam ^ 2 * (‖ξ‖ ^ 2 + ‖ψ‖ ^ 2)`
and preserving the `Q_k`-measurable deterministic vectors inside the inner products with `ξ` and
`ψ`. -/
theorem lyapunov_one_step_pointwise_orthog {F G : E → E → E} {H : E → E} {yStar : E}
    {L μF μG lam alp bet : ℝ}
    (hlip : IsCoupledLipschitz F G H L)
    (hsm : IsCoupledStronglyMonotone F G H yStar μF μG)
    (hG0 : G (H yStar) yStar = 0)
    (hlam0 : 0 < lam) (hlam : lam ≤ 1 / 4) (halp0 : 0 < alp) (hbet0 : 0 < bet)
    (hba : bet / alp ≤ μF * μG / (32 * L ^ 2 * (1 + L) ^ 4))
    (ha : alp ≤ min (μF / (32 * L ^ 2 * (L + 1) ^ 2)) (μG / (L ^ 4 * (1 + L) ^ 2)))
    (hal : alp / lam ≤
      min (1 / (24 * L)) (min (μG / (144 * (1 + μG))) (μG / (192 * L ^ 4 * (1 + L) ^ 2))))
    (ξ ψ : E) (s : Iterate E) :
    lyapunov F G H yStar (fastTSAStep F G lam lam alp bet ξ ψ s) ≤
      (1 - μG * bet) * lyapunov F G H yStar s
        + lam ^ 2 * (‖ξ‖ ^ 2 + ‖ψ‖ ^ 2)
        + 2 * lam *
            (⟪(1 - lam) • deltaF F s +
                (F s.x s.y - F (s.x - alp • s.f) (s.y - bet • s.g)), ξ⟫_ℝ +
             ⟪(1 - lam) • deltaG G s +
                (G s.x s.y - G (s.x - alp • s.f) (s.y - bet • s.g)), ψ⟫_ℝ) := by
  by_cases hE : Nontrivial E
  · rcases stepSize_lyapunov_coeffs_nonneg hsm.muG_pos hsm.muG_le_muF (hsm.muF_le_lip hlip)
      hlam0 hlam halp0 hbet0 hba ha hal with ⟨hba', ha', hb', h1, h2, hA1, hA2, hA3, hA4⟩
    rw [lyapunov_apply, lyapunov_apply]
    linarith [deltaF_sq_one_step_orthog hlip hG0 hlam0 hlam hbet0.le hba' lam ξ ψ s,
      deltaG_sq_one_step_orthog hlip hG0 hlam0 hlam hbet0.le hba' lam ξ ψ s,
      xHat_sq_one_step_bound hlip hsm hG0 hbet0.le hba' ha' lam lam ξ ψ s,
      yHat_sq_one_step_bound hlip hsm hG0 hbet0.le hb' lam lam alp ξ ψ s,
      lyapunov_combine hlam0 hsm.muF_pos hsm.muG_pos h1 h2 hA1 hA2 hA3 hA4
        (sq_nonneg ‖deltaF F s‖) (sq_nonneg ‖deltaG G s‖)
        (sq_nonneg ‖xHat H s‖) (sq_nonneg ‖yHat yStar s‖)]
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hE
    have hz (v : E) : ‖v‖ = 0 := by rw [Subsingleton.elim v 0, norm_zero]
    have hi (u v : E) : ⟪u, v⟫_ℝ = 0 := by rw [Subsingleton.elim u 0, inner_zero_left]
    simp only [lyapunov_apply, hz, hi]; norm_num

end PointwiseLyapunov

end StepSizeAndLyapunov

end Papers.arxiv_2401_12764
