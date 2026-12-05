module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao Li, Zhonghua Qiao, Cheng Wang, Nan
   Zheng, "Global-in-time energy stability analysis for the exponential time differencing
   Runge-Kutta scheme for the phase field crystal equation", arXiv:2406.06272,
   https://arxiv.org/abs/2406.06272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Exponential Time Differencing $\phi$-Functions and Modewise Stability Inequalities

Formalizes the $\phi$-functions $\phi_0, \phi_1, \phi_2$ from Equation (2.1) and Lemma 2.2 of
Xiao Li, Zhonghua Qiao, Cheng Wang, and Nan Zheng, *Global-in-time energy stability analysis for
the exponential time differencing Runge--Kutta scheme for the phase field crystal equation*
(`arXiv:2406.06272`), together with the elementary real-variable inequalities powering the
modewise spectral and energy estimates.

## Main declarations

* `Papers.arxiv_2406_06272.phi0`, `Papers.arxiv_2406_06272.phi1`,
  `Papers.arxiv_2406_06272.phi2`, `Papers.arxiv_2406_06272.phiRatio21`: continuous extensions
  of the ETD $\phi$-functions to $[0, \infty)$.
* `Papers.arxiv_2406_06272.phi1_pos`, `Papers.arxiv_2406_06272.phi1_le_one`,
  `Papers.arxiv_2406_06272.phi2_pos`, `Papers.arxiv_2406_06272.phi2_le_half`,
  `Papers.arxiv_2406_06272.phiRatio21_pos`, `Papers.arxiv_2406_06272.phiRatio21_le_one`,
  `Papers.arxiv_2406_06272.phi0_strictAnti`, `Papers.arxiv_2406_06272.phi1_strictAntiOn`,
  `Papers.arxiv_2406_06272.phi2_strictAntiOn`: monotonicity and sharp bounds (Lemma 2.2).
* `Papers.arxiv_2406_06272.stabEig_lower_bound`,
  `Papers.arxiv_2406_06272.prop2_mode_ineq`,
  `Papers.arxiv_2406_06272.etdrk2_mode_stability_ineq`: algebraic and exponential inequalities
  used in the spectral and energy estimates.

## Source correspondence

* `draft1.tex` (Section 2.1, Appendix A, Appendix B):
  * `\eqref{phi-1}`: `phi0`, `phi1`, `phi2`.
  * `\label{lem:lem 1}`: `phi0_strictAnti`, `phi1_strictAntiOn`, `phi2_strictAntiOn`,
    `phi1_pos`, `phi1_le_one`, `phi2_pos`, `phi2_le_half`, `phiRatio21_pos`,
    `phiRatio21_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_06272

/-! ### 1. Definitions and Algebraic Identities for $\phi_0, \phi_1, \phi_2$ -/

/-- Zeroth ETD function $\phi_0(a) = e^{-a}$. -/
noncomputable def phi0 (a : ℝ) : ℝ := Real.exp (-a)

lemma phi0_def (a : ℝ) : phi0 a = Real.exp (-a) := rfl

/-- First ETD function $\phi_1(a) = (1 - e^{-a}) / a$, extended continuously by $\phi_1(0) = 1$. -/
noncomputable def phi1 (a : ℝ) : ℝ :=
  if a = 0 then 1 else (1 - Real.exp (-a)) / a

/-- Second ETD function $\phi_2(a) = (a - (1 - e^{-a})) / a^2$, extended continuously by
$\phi_2(0) = 1 / 2$. -/
noncomputable def phi2 (a : ℝ) : ℝ :=
  if a = 0 then 1 / 2 else (a - (1 - Real.exp (-a))) / a ^ 2

/-- Ratio $\phi_2(a) / \phi_1(a)$, extended continuously by $1 / 2$ at $a = 0$. -/
noncomputable def phiRatio21 (a : ℝ) : ℝ :=
  if a = 0 then 1 / 2 else phi2 a / phi1 a

@[simp] lemma phi0_zero : phi0 0 = 1 := by simp [phi0]
@[simp] lemma phi1_zero : phi1 0 = 1 := by simp [phi1]
@[simp] lemma phi2_zero : phi2 0 = 1 / 2 := by simp [phi2]
@[simp] lemma phiRatio21_zero : phiRatio21 0 = 1 / 2 := by simp [phiRatio21]

lemma phi1_of_ne_zero {a : ℝ} (ha : a ≠ 0) : phi1 a = (1 - Real.exp (-a)) / a :=
  ite_eq_right (fun h ↦ absurd h ha)

lemma phi2_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    phi2 a = (a - (1 - Real.exp (-a))) / a ^ 2 :=
  ite_eq_right (fun h ↦ absurd h ha)

lemma phiRatio21_of_ne_zero {a : ℝ} (ha : a ≠ 0) : phiRatio21 a = phi2 a / phi1 a :=
  ite_eq_right (fun h ↦ absurd h ha)

lemma mul_phi1 (a : ℝ) : a * phi1 a = 1 - Real.exp (-a) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [phi1_of_ne_zero ha, mul_div_cancel₀ _ ha]

lemma sq_mul_phi2 (a : ℝ) : a ^ 2 * phi2 a = a - (1 - Real.exp (-a)) := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [phi2_of_ne_zero ha, mul_div_cancel₀ _ (pow_ne_zero 2 ha)]

lemma mul_phi2 (a : ℝ) : a * phi2 a = 1 - phi1 a := by
  by_cases ha : a = 0
  · subst ha; norm_num
  · rw [phi1_of_ne_zero ha, phi2_of_ne_zero ha]
    field_simp [ha]

/-! ### 2. Sharp Bounds and Monotonicity (Lemma 2.2) -/

private lemma one_sub_lt_exp_neg {x : ℝ} (hx : 0 < x) : 1 - x < Real.exp (-x) := by
  have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne')
  linarith

private lemma exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

private lemma exp_neg_lt_one_sub_add_half_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < 1 - x + x ^ 2 / 2 := by
  have h1 : Real.exp x > 1 + x + x ^ 2 / 2 := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have hpos : 0 < x ^ 3 / 6 := by positivity
    linarith
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  nlinarith [sq_nonneg x]

lemma phi0_pos (a : ℝ) : 0 < phi0 a := Real.exp_pos (-a)

lemma phi0_le_one {a : ℝ} (ha : 0 ≤ a) : phi0 a ≤ 1 := by
  rw [phi0, Real.exp_le_one_iff]
  linarith

lemma phi0_lt_one {a : ℝ} (ha : 0 < a) : phi0 a < 1 := exp_neg_lt_one ha

/-- **Lemma 2.2 (Positivity of $\phi_1$)**: $0 < \phi_1(x)$ for all $x \ge 0$. -/
theorem phi1_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phi1 x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · rw [phi1_of_ne_zero hxpos.ne']
    exact div_pos (sub_pos.mpr (exp_neg_lt_one hxpos)) hxpos

/-- **Lemma 2.2 (Upper bound on $\phi_1$)**: $\phi_1(x) \le 1$ for all $x \ge 0$. -/
theorem phi1_le_one {x : ℝ} (hx : 0 ≤ x) : phi1 x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · rw [phi1_of_ne_zero hxpos.ne', div_le_one hxpos]
    linarith [one_sub_lt_exp_neg hxpos]

theorem phi1_lt_one {x : ℝ} (hx : 0 < x) : phi1 x < 1 := by
  rw [phi1_of_ne_zero hx.ne', div_lt_one hx]
  linarith [one_sub_lt_exp_neg hx]

/-- **Lemma 2.2 (Positivity of $\phi_2$)**: $0 < \phi_2(x)$ for all $x \ge 0$. -/
theorem phi2_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phi2 x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num
  · rw [phi2_of_ne_zero hxpos.ne']
    have hnum : 0 < x - (1 - Real.exp (-x)) := by linarith [one_sub_lt_exp_neg hxpos]
    exact div_pos hnum (sq_pos_of_pos hxpos)

/-- **Lemma 2.2 (Upper bound on $\phi_2$)**: $\phi_2(x) \le 1 / 2$ for all $x \ge 0$. -/
theorem phi2_le_half {x : ℝ} (hx : 0 ≤ x) : phi2 x ≤ 1 / 2 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num
  · rw [phi2_of_ne_zero hxpos.ne', div_le_div_iff₀ (sq_pos_of_pos hxpos) (by norm_num)]
    linarith [exp_neg_lt_one_sub_add_half_sq hxpos]

theorem phi2_lt_half {x : ℝ} (hx : 0 < x) : phi2 x < 1 / 2 := by
  rw [phi2_of_ne_zero hx.ne', div_lt_div_iff₀ (sq_pos_of_pos hx) (by norm_num)]
  linarith [exp_neg_lt_one_sub_add_half_sq hx]

lemma phi1_mul_phiRatio21 (a : ℝ) : phi1 a * phiRatio21 a = phi2 a := by
  by_cases ha : a = 0
  · subst ha; norm_num
  · rw [phiRatio21_of_ne_zero ha, mul_div_cancel₀]
    rw [phi1_of_ne_zero ha]
    refine div_ne_zero (sub_ne_zero.mpr fun h ↦ ha ?_) ha
    have hexp : Real.exp (-a) = 1 := h.symm
    rw [Real.exp_eq_one_iff] at hexp
    linarith

/-- **Lemma 2.2 (Positivity of $\phi_2 / \phi_1$)**: $0 < \phi_2(x) / \phi_1(x)$ for $x \ge 0$. -/
theorem phiRatio21_pos {x : ℝ} (hx : 0 ≤ x) : 0 < phiRatio21 x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num
  · rw [phiRatio21_of_ne_zero hxpos.ne']
    exact div_pos (phi2_pos hx) (phi1_pos hx)

/-- **Lemma 2.2 (Upper bound on $\phi_2 / \phi_1$)**: $\phi_2(x) / \phi_1(x) \le 1$ for
$x \ge 0$. -/
theorem phiRatio21_le_one {x : ℝ} (hx : 0 ≤ x) : phiRatio21 x ≤ 1 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · norm_num
  · rw [phiRatio21_of_ne_zero hxpos.ne', div_le_one (phi1_pos hx)]
    rw [phi1_of_ne_zero hxpos.ne', phi2_of_ne_zero hxpos.ne',
      div_le_div_iff₀ (sq_pos_of_pos hxpos) hxpos]
    have hexp : x + 1 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hprod : (x + 1) * Real.exp (-x) ≤ 1 := by
      calc (x + 1) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [sq_nonneg x]

/-- **Lemma 2.2 (Monotonicity of $\phi_0$)**: $\phi_0$ is strictly decreasing on $\mathbb{R}$. -/
theorem phi0_strictAnti : StrictAnti phi0 := fun _ _ hxy ↦
  Real.exp_lt_exp.mpr (neg_lt_neg hxy)

/-- **Lemma 2.2 (Monotonicity of $\phi_1$)**: $\phi_1$ is strictly decreasing on $[0, \infty)$. -/
theorem phi1_strictAntiOn : StrictAntiOn phi1 (Set.Ici 0) := by
  have hpos : StrictAntiOn phi1 (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.congr (f := fun x ↦ (1 - Real.exp (-x)) / x) ?_ ?_
      · exact ContinuousOn.div
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
          continuous_id.continuousOn fun x hx ↦ ne_of_gt hx
      · intro x hx
        exact phi1_of_ne_zero (ne_of_gt hx)
    · intro x hx
      rw [interior_Ioi] at hx
      have hcongr : phi1 =ᶠ[nhds x] fun t ↦ (1 - Real.exp (-t)) / t := by
        filter_upwards [eventually_ne_nhds hx.ne'] with t ht
        exact phi1_of_ne_zero ht
      rw [hcongr.deriv_eq]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
        simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) / t)
          ((Real.exp (-x) * x - (1 - Real.exp (-x)) * 1) / x ^ 2) x :=
        hd1.div (hasDerivAt_id x) hx.ne'
      rw [hd.deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hx)
      have hexp : x + 1 < Real.exp x := by linarith [Real.add_one_lt_exp hx.ne']
      have hprod : (x + 1) * Real.exp (-x) < 1 := by
        calc (x + 1) * Real.exp (-x) < Real.exp x * Real.exp (-x) :=
              mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simpa using phi1_lt_one hxy
  · exact hpos hxpos (lt_of_lt_of_le hxpos hxy.le) hxy

private lemma aux_phi2_numer_pos {x : ℝ} (hx : 0 < x) :
    0 < x + 2 - (2 - x) * Real.exp x := by
  let g : ℝ → ℝ := fun t ↦ t + 2 - (2 - t) * Real.exp t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (1 - (1 - t) * Real.exp t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + 2) 1 t := (hasDerivAt_id t).add_const 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := (hasDerivAt_id t).const_sub 2
    have hd3 := hd2.mul (Real.hasDerivAt_exp t)
    convert hd1.sub hd3 using 1
    ring
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((continuous_id.add continuous_const).sub
        ((continuous_const.sub continuous_id).mul Real.continuous_exp)).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      by_cases ht1 : 1 ≤ t
      · have hle : (1 - t) * Real.exp t ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg t)
        linarith
      · push Not at ht1
        have hlt : 1 - t < Real.exp (-t) := one_sub_lt_exp_neg ht
        have hprod : (1 - t) * Real.exp t < 1 := by
          calc (1 - t) * Real.exp t < Real.exp (-t) * Real.exp t :=
                mul_lt_mul_of_pos_right hlt (Real.exp_pos t)
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hgt := hmono (Set.mem_Ici.mpr (le_refl 0)) (le_of_lt hx) hx
  simpa [g, hg0] using hgt

/-- **Lemma 2.2 (Monotonicity of $\phi_2$)**: $\phi_2$ is strictly decreasing on $[0, \infty)$. -/
theorem phi2_strictAntiOn : StrictAntiOn phi2 (Set.Ici 0) := by
  have hpos : StrictAntiOn phi2 (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.congr (f := fun x ↦ (x - (1 - Real.exp (-x))) / x ^ 2) ?_ ?_
      · exact ContinuousOn.div
          ((continuous_id.sub
            (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).continuousOn)
          (continuous_pow 2).continuousOn fun x hx ↦ pow_ne_zero 2 (ne_of_gt hx)
      · intro x hx
        exact phi2_of_ne_zero (ne_of_gt hx)
    · intro x hx
      rw [interior_Ioi] at hx
      have hcongr : phi2 =ᶠ[nhds x] fun t ↦ (t - (1 - Real.exp (-t))) / t ^ 2 := by
        filter_upwards [eventually_ne_nhds hx.ne'] with t ht
        exact phi2_of_ne_zero ht
      rw [hcongr.deriv_eq]
      have hd1 : HasDerivAt (fun t : ℝ ↦ t - (1 - Real.exp (-t))) (1 - Real.exp (-x)) x := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
          simpa using ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1
        exact (hasDerivAt_id x).sub hsub
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hd := hd1.div hd2 (pow_ne_zero 2 hx.ne')
      change deriv ((fun t : ℝ ↦ t - (1 - Real.exp (-t))) / fun t : ℝ ↦ t ^ 2) x < 0
      rw [hd.deriv]
      refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos (sq_pos_of_pos hx))
      have hnum_pos := aux_phi2_numer_pos hx
      have hmul : (x + 2 - (2 - x) * Real.exp x) * Real.exp (-x) > 0 :=
        mul_pos hnum_pos (Real.exp_pos (-x))
      have hexp_cancel : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hrew : ((1 - Real.exp (-x)) * x ^ 2 - (x - (1 - Real.exp (-x))) * (2 * x)) =
          -x * ((x + 2 - (2 - x) * Real.exp x) * Real.exp (-x)) := by
        calc (1 - Real.exp (-x)) * x ^ 2 - (x - (1 - Real.exp (-x))) * (2 * x)
            = -x * ((x + 2) * Real.exp (-x) - (2 - x) * 1) := by ring
          _ = -x * ((x + 2) * Real.exp (-x) - (2 - x) * (Real.exp x * Real.exp (-x))) := by
              rw [hexp_cancel]
          _ = -x * ((x + 2 - (2 - x) * Real.exp x) * Real.exp (-x)) := by ring
      rw [hrew]
      have hxpos : (0 : ℝ) < x := hx
      nlinarith
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simpa using phi2_lt_half hxy
  · exact hpos hxpos (lt_of_lt_of_le hxpos hxy.le) hxy

/-! ### 3. Modewise Algebraic and Exponential Inequalities -/

/-- Eigenvalue coercivity bound used in Proposition 2.4:
$((1 - \lambda)^2 + \kappa)\lambda \ge \frac{1}{2}\lambda^3 + (\kappa - 1)\lambda$ for
$\lambda \ge 0$ and $\kappa \ge 1$. -/
theorem stabEig_lower_bound {κ lam : ℝ} (hlam : 0 ≤ lam) :
    (1 / 2) * lam ^ 3 + (κ - 1) * lam ≤ ((1 - lam) ^ 2 + κ) * lam := by
  have hsq : 0 ≤ (1 / 2) * (2 - lam) ^ 2 * lam := by positivity
  linarith [show ((1 - lam) ^ 2 + κ) * lam - ((1 / 2) * lam ^ 3 + (κ - 1) * lam) =
    (1 / 2) * (2 - lam) ^ 2 * lam by ring]

/-- Modewise inequality from Appendix B (Proposition 2.5): for $x > 0$ and $a, b \in \mathbb{R}$,
$e^x a^2 + (1 - e^{-x})^{-1} b^2 \ge (|a| + |b|)^2$. -/
theorem prop2_mode_ineq {x : ℝ} (hx : 0 < x) (a b : ℝ) :
    (|a| + |b|) ^ 2 ≤ Real.exp x * a ^ 2 + (1 / (1 - Real.exp (-x))) * b ^ 2 := by
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx.le
  have h2 : 0 < 1 - Real.exp (-x) := sub_pos.mpr (exp_neg_lt_one hx)
  have h3 : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
  have hprod : (Real.exp x - 1) * (1 / (1 - Real.exp (-x)) - 1) = 1 := by
    have hexp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [h2.ne']
    linarith
  have ha_nonneg : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr h1
  have hb_nonneg : 0 ≤ 1 / (1 - Real.exp (-x)) - 1 := sub_nonneg.mpr ((one_le_div h2).mpr h3)
  let u := Real.sqrt (Real.exp x - 1) * |a|
  let v := Real.sqrt (1 / (1 - Real.exp (-x)) - 1) * |b|
  have huv : u * v = |a| * |b| := by
    dsimp [u, v]
    have hsqrt_prod :
        Real.sqrt (Real.exp x - 1) * Real.sqrt (1 / (1 - Real.exp (-x)) - 1) = 1 := by
      rw [← Real.sqrt_mul ha_nonneg, hprod, Real.sqrt_one]
    calc Real.sqrt (Real.exp x - 1) * |a| * (Real.sqrt (1 / (1 - Real.exp (-x)) - 1) * |b|)
        = (Real.sqrt (Real.exp x - 1) * Real.sqrt (1 / (1 - Real.exp (-x)) - 1)) * (|a| * |b|) := by
            ring
      _ = |a| * |b| := by rw [hsqrt_prod, one_mul]
  have hu2 : u ^ 2 = (Real.exp x - 1) * a ^ 2 := by
    dsimp [u]; rw [mul_pow, Real.sq_sqrt ha_nonneg, sq_abs]
  have hv2 : v ^ 2 = (1 / (1 - Real.exp (-x)) - 1) * b ^ 2 := by
    dsimp [v]; rw [mul_pow, Real.sq_sqrt hb_nonneg, sq_abs]
  have hsq : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  have hamgm : 2 * |a| * |b| ≤
      (Real.exp x - 1) * a ^ 2 + (1 / (1 - Real.exp (-x)) - 1) * b ^ 2 := by
    linarith [show (u - v) ^ 2 = u ^ 2 + v ^ 2 - 2 * (u * v) by ring]
  nlinarith [sq_abs a, sq_abs b]

/-- Modewise exponential discriminant inequality for single-step ETDRK2 energy stability
(Lemma 2.3): $4 e^{2x} - (x + 7) e^x + 3 \ge 0$ for all $x \ge 0$. -/
theorem etdrk2_mode_stability_ineq {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 4 * Real.exp (2 * x) - (x + 7) * Real.exp x + 3 := by
  let f : ℝ → ℝ := fun t ↦ 4 * Real.exp (2 * t) - (t + 7) * Real.exp t + 3
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.exp t * (8 * Real.exp t - t - 8)) t := fun t ↦ by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * s)) (Real.exp (2 * t) * 2) t :=
      (Real.hasDerivAt_exp (2 * t)).comp t h2s
    have hd1 : HasDerivAt (fun s : ℝ ↦ 4 * Real.exp (2 * s)) (8 * Real.exp (2 * t)) t := by
      convert hexp2.const_mul 4 using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s + 7) * Real.exp s)
        (1 * Real.exp t + (t + 7) * Real.exp t) t :=
      ((hasDerivAt_id t).add_const 7).mul (Real.hasDerivAt_exp t)
    convert (hd1.sub hd2).add_const 3 using 1
    rw [show 2 * t = t + t by ring, Real.exp_add]
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
        ((continuous_id.add continuous_const).mul Real.continuous_exp)).add
        continuous_const |>.continuousOn
    · intro t _
      exact (hf_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hf_deriv t).deriv]
      have hexp : t + 1 ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      exact mul_nonneg (Real.exp_nonneg t) (by linarith)
  have hf0 : f 0 = 0 := by simp [f]; norm_num
  have hge := hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx
  simpa [f, hf0] using hge

end Papers.arxiv_2406_06272
