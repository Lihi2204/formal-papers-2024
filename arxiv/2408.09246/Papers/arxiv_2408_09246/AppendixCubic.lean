module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2408_09246.RateProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Appendix Cubic Derivation and Rate Profile Properties (arXiv:2408.09246v1)

Formalization of:
1. **Section 5.1.3 & 5.1.4 (Appendix, Eqs. 49–55)**: Third-segment backward-time differentiation,
   counterexample and repaired integrals for the missing $1/\tau_3$ factor in Eqs. (50)–(51),
   depressed cubic reduction $\tau^3 + p\tau + q = 0$ (Eq. 53), negative discriminant inequality
   $4p^3 + 27q^2 < 0$, and Viète trigonometric root verification, range selection in $[0, \tau_3]$,
   and uniqueness (Eq. 54).
2. **Section 2.4.3 (Eqs. 26–35, Remarks 5–6)**: Triangular ($\tau_2 < 0$) profile rescaling,
   discriminant, and root selection (Eqs. 31–34), global range bounds
   $0 \le \omega_R(\theta_e) \le \omega_{R_{\max}}$ and boundary continuity at $\tau_2 = 0$,
   Remark 5 global bang-bang domination and finite-time convergence, and Remark 6 modified
   trapezoidal profile (Eq. 35) global comparison and exponential convergence.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Real Filter Topology Set

/-! ## Section 5.1.3–5.1.4: Third Segment, Depressed Cubic, and Root Selection (Eqs. 49–55)

Note: In `AAStemplatev2_0_6.tex`, the intermediate display integrals in Eqs. (50)–(51) (lines
615–621) omit the $1/\tau_3$ denominator factor in the integrand, whereas Eqs. (49) and (52)
(lines 607–613 and 623–629) include the exact $1/\tau_3$ factor. We formalize both a counterexample
to the unscaled integral identities and the repaired definite integrals below. -/

/-- Derivative of the backward-time third-segment velocity profile $\omega(\tau) = \omega_3 -
\frac{\alpha_R}{2\tau_3}\tau^2$ with respect to remaining time $\tau = t_3 - t$ is
$-\alpha(\tau) = -\alpha_R \frac{\tau}{\tau_3}$, Eq. (49) (`AAStemplatev2_0_6.tex:607-613`). -/
theorem hasDerivAt_seg3Omega (αR τ3 ω3 τ : ℝ) :
    HasDerivAt (seg3Omega αR τ3 ω3) (-seg3Alpha αR τ3 τ) τ := by
  have hfn : seg3Omega αR τ3 ω3 = fun s : ℝ => ω3 - (αR / (2 * τ3)) * s ^ 2 :=
    funext (seg3Omega_def αR τ3 ω3)
  rw [hfn, seg3Alpha_def]
  have h : HasDerivAt (fun s : ℝ => ω3 - (αR / (2 * τ3)) * s ^ 2)
      (0 - (αR / (2 * τ3)) * (2 * τ ^ (2 - 1) * 1)) τ :=
    (hasDerivAt_const τ ω3).sub (((hasDerivAt_id τ).pow 2).const_mul (αR / (2 * τ3)))
  convert h using 1
  ring

/-- Derivative of the backward-time third-segment position profile $\theta(\tau) = \theta_3 -
\omega_3 \tau + \frac{\alpha_R}{6\tau_3}\tau^3$ with respect to remaining time $\tau = t_3 - t$ is
$-\omega(\tau)$, Eq. (49) (`AAStemplatev2_0_6.tex:607-613`). -/
theorem hasDerivAt_seg3Theta (αR τ3 ω3 θ3 τ : ℝ) :
    HasDerivAt (seg3Theta αR τ3 ω3 θ3) (-seg3Omega αR τ3 ω3 τ) τ := by
  have hfn : seg3Theta αR τ3 ω3 θ3 = fun s : ℝ => θ3 - ω3 * s + (αR / (6 * τ3)) * s ^ 3 :=
    funext (seg3Theta_def αR τ3 ω3 θ3)
  rw [hfn, seg3Omega_def]
  have h1 : HasDerivAt (fun s : ℝ => θ3 - ω3 * s) (0 - ω3 * 1) τ :=
    (hasDerivAt_const τ θ3).sub ((hasDerivAt_id τ).const_mul ω3)
  have h2 : HasDerivAt (fun s : ℝ => (αR / (6 * τ3)) * s ^ 3)
      ((αR / (6 * τ3)) * (3 * τ ^ (3 - 1) * 1)) τ :=
    ((hasDerivAt_id τ).pow 3).const_mul (αR / (6 * τ3))
  convert h1.add h2 using 1
  ring

/-- Counterexample showing that the literal intermediate integral formulas in Eqs. (50)–(51)
(`AAStemplatev2_0_6.tex:615-621`), which omit the factor $1/\tau_3$, fail for $\tau_3 \neq 1$. -/
theorem eq50_eq51_missing_inv_tau3_counterexample :
    ∃ αR τ3 ω3 θ3 τ : ℝ, 0 < αR ∧ 0 < τ3 ∧ 0 < τ ∧ τ ≤ τ3 ∧
      0 ≤ trapOmega2 αR τ3 ω3 ∧
      ω3 - seg3Omega αR τ3 ω3 τ ≠ (1 / 2 : ℝ) * αR * τ ^ 2 ∧
      θ3 - seg3Theta αR τ3 ω3 θ3 τ ≠ ω3 * τ - (1 / 6 : ℝ) * αR * τ ^ 3 := by
  refine ⟨1, 2, 3, 10, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [trapOmega2_def]; norm_num
  · rw [seg3Omega_def]; norm_num
  · rw [seg3Theta_def]; norm_num

/-- Repaired velocity integral for Eq. (50) (`AAStemplatev2_0_6.tex:615-617`) restoring the
$1/\tau_3$ factor in $\alpha(\sigma) = \alpha_R \sigma / \tau_3$. -/
theorem seg3_omega_integral_repaired (αR τ3 ω3 τ : ℝ) :
    ∫ σ in (0 : ℝ)..τ, seg3Alpha αR τ3 σ = ω3 - seg3Omega αR τ3 ω3 τ := by
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (-seg3Omega αR τ3 ω3) (seg3Alpha αR τ3 σ) σ := fun σ _ => by
    simpa only [neg_neg] using (hasDerivAt_seg3Omega αR τ3 ω3 σ).neg
  have hcont : Continuous (seg3Alpha αR τ3) := by
    rw [show seg3Alpha αR τ3 = fun s : ℝ => αR * (s / τ3) from funext (seg3Alpha_def αR τ3)]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
  simp only [Pi.neg_apply, seg3Omega_def]
  ring

/-- Repaired position integral for Eq. (51) (`AAStemplatev2_0_6.tex:618-621`) restoring the
$1/\tau_3$ factor in $\omega(\sigma) = \omega_3 - \frac{\alpha_R}{2\tau_3}\sigma^2$. -/
theorem seg3_theta_integral_repaired (αR τ3 ω3 θ3 τ : ℝ) :
    ∫ σ in (0 : ℝ)..τ, seg3Omega αR τ3 ω3 σ = θ3 - seg3Theta αR τ3 ω3 θ3 τ := by
  have hderiv : ∀ σ ∈ uIcc (0 : ℝ) τ,
      HasDerivAt (-seg3Theta αR τ3 ω3 θ3) (seg3Omega αR τ3 ω3 σ) σ := fun σ _ => by
    simpa only [neg_neg] using (hasDerivAt_seg3Theta αR τ3 ω3 θ3 σ).neg
  have hcont : Continuous (seg3Omega αR τ3 ω3) := by
    rw [show seg3Omega αR τ3 ω3 = fun s : ℝ => ω3 - (αR / (2 * τ3)) * s ^ 2 from
      funext (seg3Omega_def αR τ3 ω3)]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
  simp only [Pi.neg_apply, seg3Theta_def]
  ring

/-- Boundary value of the third-segment velocity at $\tau = \tau_3$ (beginning of the third segment)
equals $\omega_2 = \omega_{R_{\max}} - \frac{1}{2}\alpha_R \tau_3$, Eqs. (49) and (52)
(`AAStemplatev2_0_6.tex:610,625-628`). -/
theorem seg3_at_tau3_omega {αR τ3 ωRMaxVal : ℝ} (hτ3 : τ3 ≠ 0) :
    seg3Omega αR τ3 ωRMaxVal τ3 = trapOmega2 αR τ3 ωRMaxVal := by
  rw [seg3Omega_def, trapOmega2_def, sq, ← mul_assoc, div_mul_eq_mul_div,
    show αR * τ3 / (2 * τ3) = αR / 2 from mul_div_mul_right _ _ hτ3]
  ring

/-- Boundary value of the third-segment position at $\tau = \tau_3$ (beginning of the third segment)
equals $\theta_2$, Eq. (52) (`AAStemplatev2_0_6.tex:623-629`). -/
theorem seg3_at_tau3_theta {αR τ1 τ3 ωRMaxVal : ℝ} (hτ3 : τ3 ≠ 0) :
    seg3Theta αR τ3 ωRMaxVal (trapTheta3 αR τ1 τ3 ωRMaxVal) τ3 =
      trapTheta2 αR τ1 τ3 ωRMaxVal := by
  rw [seg3Theta_def, trapTheta3_def, trapOmega2_def,
    show αR / (6 * τ3) * τ3 ^ 3 = αR * τ3 ^ 2 / 6 by
      rw [show τ3 ^ 3 = τ3 ^ 2 * τ3 by ring, div_mul_eq_mul_div, ← mul_assoc]
      exact mul_div_mul_right _ _ hτ3]
  ring

/-- Equivalence between the third-segment position equation $\theta(\tau) = \theta_e$ and the
depressed cubic $\tau^3 + p \tau + q = 0$, Eq. (53) (`AAStemplatev2_0_6.tex:631-634`). -/
theorem seg3Theta_eq_iff_cubic {αR τ3 ω3 θ3 θe τ : ℝ}
    (hα : αR ≠ 0) (hτ3 : τ3 ≠ 0) :
    seg3Theta αR τ3 ω3 θ3 τ = θe ↔
      τ ^ 3 + cubicP αR τ3 ω3 * τ + cubicQ αR τ3 θ3 θe = 0 := by
  rw [seg3Theta_def, cubicP_def, cubicQ_def]
  have hrel :
      τ ^ 3 + -(6 * ω3 * τ3) / αR * τ + 6 * τ3 * (θ3 - θe) / αR =
        (6 * τ3 / αR) * ((θ3 - ω3 * τ + αR / (6 * τ3) * τ ^ 3) - θe) := by
    field_simp [hα, hτ3]; ring
  rw [hrel, mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero (by norm_num) hτ3) hα),
    sub_eq_zero]

/-- Trigonometric solution of the depressed cubic $\tau^3 + p\tau + q = 0$ when $p < 0$ and
$4p^3 + 27q^2 \le 0$, Eqs. (28), (32), and (54) (`AAStemplatev2_0_6.tex:326,349,635-639`). -/
theorem trapezoidalCubicTau_is_root {p q : ℝ}
    (hp : p < 0) (hdisc : 4 * p ^ 3 + 27 * q ^ 2 ≤ 0) :
    trapezoidalCubicTau p q ^ 3 + p * trapezoidalCubicTau p q + q = 0 := by
  let A := (3 * q / (2 * p)) * Real.sqrt (-3 / p)
  let φ := (1 / 3 : ℝ) * Real.arccos A - 2 * Real.pi / 3
  have hp_ne : p ≠ 0 := ne_of_lt hp
  have h_div3_nonneg : 0 ≤ -p / 3 := by linarith
  have h_3div_nonneg : 0 ≤ -3 / p := div_nonneg_of_nonpos (by norm_num) hp.le
  have hA_sq : A ^ 2 ≤ 1 := by
    have hcalc : A ^ 2 = (27 * q ^ 2) / (-4 * p ^ 3) := by
      dsimp [A]; rw [mul_pow, Real.sq_sqrt h_3div_nonneg]; field_simp [hp_ne]; ring
    have hden_pos : 0 < -4 * p ^ 3 := by
      have hp3 : p ^ 3 < 0 := Odd.pow_neg (by decide) hp
      linarith
    rw [hcalc, div_le_one hden_pos]; linarith
  have hA_bounds : -1 ≤ A ∧ A ≤ 1 :=
    abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by simpa [sq] using hA_sq))
  have htriple : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = A := by
    rw [← Real.cos_three_mul, show 3 * φ = Real.arccos A - 2 * Real.pi by dsimp [φ]; ring,
      Real.cos_sub_two_pi, Real.cos_arccos hA_bounds.1 hA_bounds.2]
  have hsqrt_prod : Real.sqrt (-p / 3) * Real.sqrt (-3 / p) = 1 := by
    rw [← Real.sqrt_mul h_div3_nonneg, show (-p / 3) * (-3 / p) = 1 by field_simp [hp_ne],
      Real.sqrt_one]
  rw [trapezoidalCubicTau_def]
  have hpoly :
      (2 * Real.sqrt (-p / 3) * Real.cos φ) ^ 3 +
        p * (2 * Real.sqrt (-p / 3) * Real.cos φ) =
      (2 * Real.sqrt (-p / 3) ^ 3 + p * (2 * Real.sqrt (-p / 3)) / 3) * Real.cos φ * 3 +
        2 * Real.sqrt (-p / 3) ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) := by ring
  have hpow3 : Real.sqrt (-p / 3) ^ 3 = (-p / 3) * Real.sqrt (-p / 3) := by
    rw [pow_succ, Real.sq_sqrt h_div3_nonneg]
  change (2 * Real.sqrt (-p / 3) * Real.cos φ) ^ 3 +
      p * (2 * Real.sqrt (-p / 3) * Real.cos φ) + q = 0
  rw [hpoly, hpow3, htriple]
  dsimp [A]
  have hprod :
      2 * (-p / 3 * Real.sqrt (-p / 3)) * (3 * q / (2 * p) * Real.sqrt (-3 / p)) =
        -q * (Real.sqrt (-p / 3) * Real.sqrt (-3 / p)) := by field_simp [hp_ne]
  have hzero :
      (2 * (-p / 3 * Real.sqrt (-p / 3)) + p * (2 * Real.sqrt (-p / 3)) / 3) *
        Real.cos φ * 3 = 0 := by ring
  rw [hzero, zero_add, hprod, hsqrt_prod]; ring

private theorem cubic_discriminant_nonpos_of_theta2 {αR τ3 ωRMaxVal θ2 θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hθ2 : θ2 ≤ θe)
    (hθ3 : θe ≤ θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2) :
    let θ3 := θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
    4 * cubicP αR τ3 ωRMaxVal ^ 3 + 27 * cubicQ αR τ3 θ3 θe ^ 2 ≤ 0 := by
  intro θ3
  let p := cubicP αR τ3 ωRMaxVal
  let q := cubicQ αR τ3 θ3 θe
  let q2 := cubicQ αR τ3 θ3 θ2
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]; rw [cubicQ_def]; have : 0 ≤ θ3 - θe := sub_nonneg.mpr hθ3; positivity
  have hq_le_q2 : q ≤ q2 := by
    dsimp [q, q2]; rw [cubicQ_def, cubicQ_def]
    exact div_le_div_of_nonneg_right (by nlinarith) hα.le
  have hq_sq : q ^ 2 ≤ q2 ^ 2 := by nlinarith
  have hq2_eq : q2 = -p * τ3 - τ3 ^ 3 := by
    dsimp [q2, p, θ3]; rw [cubicQ_def, cubicP_def, trapOmega2_def]; field_simp [hα_ne]; ring
  have hdisc_q2 :
      4 * p ^ 3 + 27 * q2 ^ 2 = -27 * (-p / 3 - τ3 ^ 2) ^ 2 * (-4 * p / 3 - τ3 ^ 2) := by
    rw [hq2_eq]; ring
  have hr4 : -4 * p / 3 - τ3 ^ 2 = 8 * trapOmega2 αR τ3 ωRMaxVal * τ3 / αR + 3 * τ3 ^ 2 := by
    dsimp [p]; rw [cubicP_def, trapOmega2_def]; field_simp [hα_ne]; ring
  have h4r_nonneg : 0 ≤ -4 * p / 3 - τ3 ^ 2 := by rw [hr4]; positivity
  have hq2_nonpos : 4 * p ^ 3 + 27 * q2 ^ 2 ≤ 0 := by
    rw [hdisc_q2]; nlinarith [sq_nonneg (-p / 3 - τ3 ^ 2)]
  nlinarith

private theorem cubic_discriminant_neg_of_theta2 {αR τ3 ωRMaxVal θ2 θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hθ2 : θ2 < θe)
    (hθ3 : θe ≤ θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2) :
    let θ3 := θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
    4 * cubicP αR τ3 ωRMaxVal ^ 3 + 27 * cubicQ αR τ3 θ3 θe ^ 2 < 0 := by
  intro θ3
  have hle := cubic_discriminant_nonpos_of_theta2 hα hτ3 hω2 le_rfl (le_trans hθ2.le hθ3)
  let q := cubicQ αR τ3 θ3 θe
  let q2 := cubicQ αR τ3 θ3 θ2
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]; rw [cubicQ_def]; have : 0 ≤ θ3 - θe := sub_nonneg.mpr hθ3; positivity
  have hq_lt_q2 : q < q2 := by
    dsimp [q, q2]; rw [cubicQ_def, cubicQ_def]
    exact div_lt_div_of_pos_right (by nlinarith) hα
  nlinarith

/-- In the third segment ($\theta_2 \le \theta_e \le \theta_3$) with $\alpha_R > 0$, $\tau_3 > 0$,
and $\omega_2 \ge 0$, the depressed cubic discriminant satisfies $4p^3 + 27q^2 \le 0$ (and strictly
$4p^3 + 27q^2 < 0$ for $\theta_2 < \theta_e \le \theta_3$, proving the assumption stated without
proof on line 635 of `AAStemplatev2_0_6.tex`). -/
theorem third_segment_discriminant_nonpos {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hθ2 : trapTheta2 αR τ1 τ3 ωRMaxVal ≤ θe)
    (hθ3 : θe ≤ trapTheta3 αR τ1 τ3 ωRMaxVal) :
    4 * cubicP αR τ3 ωRMaxVal ^ 3 +
      27 * cubicQ αR τ3 (trapTheta3 αR τ1 τ3 ωRMaxVal) θe ^ 2 ≤ 0 := by
  rw [trapTheta3_def] at hθ3 ⊢
  exact cubic_discriminant_nonpos_of_theta2 hα hτ3 hω2 hθ2 hθ3

/-- Strict negative discriminant $4p^3 + 27q^2 < 0$ on $(\theta_2, \theta_3]$, confirming line 635
of `AAStemplatev2_0_6.tex`. -/
theorem third_segment_discriminant_neg {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hθ2 : trapTheta2 αR τ1 τ3 ωRMaxVal < θe)
    (hθ3 : θe ≤ trapTheta3 αR τ1 τ3 ωRMaxVal) :
    4 * cubicP αR τ3 ωRMaxVal ^ 3 +
      27 * cubicQ αR τ3 (trapTheta3 αR τ1 τ3 ωRMaxVal) θe ^ 2 < 0 := by
  rw [trapTheta3_def] at hθ3 ⊢
  exact cubic_discriminant_neg_of_theta2 hα hτ3 hω2 hθ2 hθ3

private theorem cubicP_neg_and_tau3_le_sqrt {αR τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal) :
    cubicP αR τ3 ωRMaxVal < 0 ∧ τ3 ≤ Real.sqrt (-cubicP αR τ3 ωRMaxVal / 3) := by
  have hωMax_pos : 0 < ωRMaxVal := by
    rw [trapOmega2_def] at hω2
    have : 0 < (1 / 2 : ℝ) * αR * τ3 := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · rw [cubicP_def]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hα
  · have hdiff : -cubicP αR τ3 ωRMaxVal / 3 - τ3 ^ 2 =
        2 * trapOmega2 αR τ3 ωRMaxVal * τ3 / αR := by
      rw [cubicP_def, trapOmega2_def]; field_simp [ne_of_gt hα]; ring
    have hsq_le : τ3 ^ 2 ≤ -cubicP αR τ3 ωRMaxVal / 3 := by
      have : 0 ≤ 2 * trapOmega2 αR τ3 ωRMaxVal * τ3 / αR := by positivity
      linarith
    calc
      τ3 = Real.sqrt (τ3 ^ 2) := (Real.sqrt_sq hτ3.le).symm
      _ ≤ Real.sqrt (-cubicP αR τ3 ωRMaxVal / 3) := Real.sqrt_le_sqrt hsq_le

private theorem depressedCubic_strictAnti {p x y : ℝ}
    (hp : p < 0) (hx0 : 0 ≤ x) (hxy : x < y) (hy : y ≤ Real.sqrt (-p / 3)) :
    y ^ 3 + p * y < x ^ 3 + p * x := by
  have hdiv : 0 ≤ -p / 3 := by linarith
  have hs_pos : 0 < Real.sqrt (-p / 3) := Real.sqrt_pos.mpr (by linarith)
  have hy_sq : y ^ 2 ≤ -p / 3 := by
    calc
      y ^ 2 ≤ Real.sqrt (-p / 3) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (le_trans hx0 hxy.le), abs_of_nonneg hs_pos.le]; exact hy)
      _ = -p / 3 := Real.sq_sqrt hdiv
  have hx_sq : x ^ 2 < -p / 3 := by
    calc
      x ^ 2 < Real.sqrt (-p / 3) ^ 2 := sq_lt_sq.mpr (by
        rw [abs_of_nonneg hx0, abs_of_nonneg hs_pos.le]; exact lt_of_lt_of_le hxy hy)
      _ = -p / 3 := Real.sq_sqrt hdiv
  have hxy_lt : x * y < -p / 3 := by
    have : x * y < y ^ 2 := by nlinarith
    linarith
  have hfac : (y ^ 3 + p * y) - (x ^ 3 + p * x) = (y - x) * (y ^ 2 + x * y + x ^ 2 + p) := by
    ring
  have hprod : (y - x) * (y ^ 2 + x * y + x ^ 2 + p) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hxy) (by linarith)
  linarith

/-- Proper cubic root selection in $[0, \tau_3]$, Eq. (54) (`AAStemplatev2_0_6.tex:635-639`):
for $\alpha_R > 0$, $\tau_3 > 0$, $\omega_2 \ge 0$, and $\theta_2 \le \theta_e \le \theta_3$, the
trigonometric root `trapezoidalCubicTau p q` lies in $[0, \tau_3]$. -/
theorem trapezoidalCubicTau_mem_Icc {αR τ3 ωRMaxVal θ2 θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hθ2 : θ2 ≤ θe)
    (hθ3 : θe ≤ θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2) :
    let θ3 := θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
    let p := cubicP αR τ3 ωRMaxVal
    let q := cubicQ αR τ3 θ3 θe
    0 ≤ trapezoidalCubicTau p q ∧ trapezoidalCubicTau p q ≤ τ3 := by
  intro θ3 p q
  obtain ⟨hp, hτ3_le_sqrt⟩ := cubicP_neg_and_tau3_le_sqrt hα hτ3 hω2
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]; rw [cubicQ_def]; have : 0 ≤ θ3 - θe := sub_nonneg.mpr hθ3; positivity
  have hdisc : 4 * p ^ 3 + 27 * q ^ 2 ≤ 0 :=
    cubic_discriminant_nonpos_of_theta2 hα hτ3 hω2 hθ2 hθ3
  let A := (3 * q / (2 * p)) * Real.sqrt (-3 / p)
  let φ := (1 / 3 : ℝ) * Real.arccos A - 2 * Real.pi / 3
  have hA_nonpos : A ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (Real.sqrt_nonneg _)
  have harccos_ge : Real.pi / 2 ≤ Real.arccos A := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hA_nonpos
  have harccos_le : Real.arccos A ≤ Real.pi := Real.arccos_le_pi A
  have hcos_nonneg : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith [Real.pi_pos]⟩
  have hcos_le : Real.cos φ ≤ 1 / 2 := by
    rw [← Real.cos_neg φ, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by dsimp [φ]; linarith [Real.pi_pos]) (by dsimp [φ]; linarith)
  have htau_eq : trapezoidalCubicTau p q = 2 * Real.sqrt (-p / 3) * Real.cos φ :=
    trapezoidalCubicTau_def p q
  have htau_nonneg : 0 ≤ trapezoidalCubicTau p q := by rw [htau_eq]; positivity
  have htau_le_sqrt : trapezoidalCubicTau p q ≤ Real.sqrt (-p / 3) := by
    rw [htau_eq]; nlinarith [Real.sqrt_nonneg (-p / 3)]
  have hroot : trapezoidalCubicTau p q ^ 3 + p * trapezoidalCubicTau p q + q = 0 :=
    trapezoidalCubicTau_is_root hp hdisc
  have hf_τ3 : τ3 ^ 3 + p * τ3 + q ≤ 0 := by
    have hval : τ3 ^ 3 + p * τ3 + q = 6 * τ3 * (θ2 - θe) / αR := by
      dsimp [p, q, θ3]; rw [cubicP_def, cubicQ_def, trapOmega2_def]
      field_simp [ne_of_gt hα]; ring
    rw [hval]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hα.le
  refine ⟨htau_nonneg, ?_⟩
  by_contra hgt
  push Not at hgt
  have hlt := depressedCubic_strictAnti hp hτ3.le hgt htau_le_sqrt
  linarith

/-- Uniqueness of the third-segment remaining time $\tau \in [0, \tau_3]$ solving
$\theta(\tau) = \theta_e$, Eq. (54) (`AAStemplatev2_0_6.tex:635-639`). -/
theorem trapezoidalCubicTau_unique_in_Icc {αR τ3 ωRMaxVal θ3 θe τ' : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hτ' : τ' ∈ Icc 0 τ3)
    (hroot : seg3Theta αR τ3 ωRMaxVal θ3 τ' = θe) :
    τ' = trapezoidalCubicTau (cubicP αR τ3 ωRMaxVal) (cubicQ αR τ3 θ3 θe) := by
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  let p := cubicP αR τ3 ωRMaxVal
  let q := cubicQ αR τ3 θ3 θe
  obtain ⟨hp, hτ3_le_sqrt⟩ := cubicP_neg_and_tau3_le_sqrt hα hτ3 hω2
  have hcubic' : τ' ^ 3 + p * τ' + q = 0 :=
    (seg3Theta_eq_iff_cubic hα_ne (ne_of_gt hτ3)).mp hroot
  let θ2 := θ3 - trapOmega2 αR τ3 ωRMaxVal * τ3 - (1 / 3 : ℝ) * αR * τ3 ^ 2
  have hθ3_eq : θ3 = θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2 := by
    dsimp [θ2]; ring
  have hθ2_le : θ2 ≤ θe := by
    have h0 : τ3 ^ 3 + p * τ3 ≤ τ' ^ 3 + p * τ' := by
      rcases eq_or_lt_of_le hτ'.2 with rfl | hlt
      · exact le_rfl
      · exact (depressedCubic_strictAnti hp hτ'.1 hlt hτ3_le_sqrt).le
    have hval : τ3 ^ 3 + p * τ3 + q = 6 * τ3 * (θ2 - θe) / αR := by
      dsimp [p, q, θ2]; rw [cubicP_def, cubicQ_def, trapOmega2_def]; field_simp [hα_ne]; ring
    have hnum : 6 * τ3 * (θ2 - θe) / αR ≤ 0 := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg hnum hα.le
    rw [div_mul_cancel₀ _ hα_ne] at this
    nlinarith
  have hθe_le : θe ≤ θ3 := by
    have h0 : τ' ^ 3 + p * τ' ≤ 0 ^ 3 + p * 0 := by
      rcases eq_or_lt_of_le hτ'.1 with h0eq | hlt
      · rw [← h0eq]
      · exact (depressedCubic_strictAnti hp le_rfl hlt (le_trans hτ'.2 hτ3_le_sqrt)).le
    have hq_nonneg : 0 ≤ q := by linarith
    dsimp [q] at hq_nonneg; rw [cubicQ_def] at hq_nonneg
    have := mul_nonneg hq_nonneg hα.le
    rw [div_mul_cancel₀ _ hα_ne] at this
    nlinarith
  have hmem := trapezoidalCubicTau_mem_Icc hα hτ3 hω2 hθ2_le (hθ3_eq ▸ hθe_le)
  dsimp only at hmem; rw [← hθ3_eq] at hmem
  have hdisc := cubic_discriminant_nonpos_of_theta2 hα hτ3 hω2 hθ2_le (hθ3_eq ▸ hθe_le)
  dsimp only at hdisc; rw [← hθ3_eq] at hdisc
  have hcubic_tau : trapezoidalCubicTau p q ^ 3 + p * trapezoidalCubicTau p q + q = 0 :=
    trapezoidalCubicTau_is_root hp hdisc
  rcases lt_trichotomy τ' (trapezoidalCubicTau p q) with hlt | heq | hgt
  · have := depressedCubic_strictAnti hp hτ'.1 hlt (le_trans hmem.2 hτ3_le_sqrt)
    linarith
  · exact heq
  · have := depressedCubic_strictAnti hp hmem.1 hgt (le_trans hτ'.2 hτ3_le_sqrt)
    linarith

/-! ## Section 2.4.3 & Section 5.1.4: Triangular Case ($\tau_2 < 0$, Eqs. 31–34) & Global Bounds -/

/-- When $\tau_2 < 0$, the scaled parameters $\alpha_{R'}$ and $\tau_{i'}$ in Eq. (31) preserve the
jerk slope $\alpha_{R'} / \tau_{i'} = \alpha_R / \tau_i$ (`AAStemplatev2_0_6.tex:340-344`). -/
theorem trapNeg_jerk_slope {αR τ1 τ3 ωRMaxVal τi : ℝ}
    (hα : αR ≠ 0) (hαp : trapAlphaRPrime αR τ1 τ3 ωRMaxVal ≠ 0) :
    trapAlphaRPrime αR τ1 τ3 ωRMaxVal / trapTauPrime αR τ1 τ3 ωRMaxVal τi = αR / τi := by
  rw [trapTauPrime_def]; field_simp [hα, hαp]

/-- When $\tau_2 < 0$, the rescaled acceleration $\alpha_{R'}$ and durations $\tau_{1'}, \tau_{3'}$
in Eq. (31) reach exact peak velocity $\omega_1 + \frac{1}{2}\alpha_{R'}\tau_{3'} =
\omega_{R_{\max}}$ with zero plateau duration (`AAStemplatev2_0_6.tex:339-345`). -/
theorem trapNeg_velocity_matching {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ : 0 < τ1 + τ3) (hω : 0 ≤ ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    trapOmega1 αRp τ1p + (1 / 2 : ℝ) * αRp * τ3p = ωRMaxVal := by
  dsimp
  rw [trapOmega1_def, trapTauPrime_def, trapTauPrime_def]
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hτ_ne : τ1 + τ3 ≠ 0 := ne_of_gt hτ
  have hcalc :
      1 / 2 * trapAlphaRPrime αR τ1 τ3 ωRMaxVal *
          (trapAlphaRPrime αR τ1 τ3 ωRMaxVal / αR * τ1) +
        1 / 2 * trapAlphaRPrime αR τ1 τ3 ωRMaxVal *
          (trapAlphaRPrime αR τ1 τ3 ωRMaxVal / αR * τ3) =
      trapAlphaRPrime αR τ1 τ3 ωRMaxVal ^ 2 * (τ1 + τ3) / (2 * αR) := by field_simp [hα_ne]
  rw [hcalc, trapAlphaRPrime_def, Real.sq_sqrt (by positivity)]
  field_simp [hα_ne, hτ_ne]

/-- Positivity of the rescaled peak acceleration $\alpha_{R'} > 0$, Eq. (31)
(`AAStemplatev2_0_6.tex:340-344`). -/
theorem trapAlphaRPrime_pos {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal) :
    0 < trapAlphaRPrime αR τ1 τ3 ωRMaxVal := by
  rw [trapAlphaRPrime_def]; exact Real.sqrt_pos.mpr (by positivity)

/-- When $\tau_2 < 0$, the rescaled peak acceleration is strictly smaller than the nominal
regulating acceleration: $\alpha_{R'} < \alpha_R$, Eq. (31) (`AAStemplatev2_0_6.tex:339-344`). -/
theorem trapAlphaRPrime_lt {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hτ2 : trapTau2 αR τ1 τ3 ωRMaxVal < 0) :
    trapAlphaRPrime αR τ1 τ3 ωRMaxVal < αR := by
  rw [trapTau2_def, trapOmega2_def, trapOmega1_def] at hτ2
  have hnum : ωRMaxVal - 1 / 2 * αR * τ3 - 1 / 2 * αR * τ1 < 0 := by
    have := mul_neg_of_neg_of_pos hτ2 hα
    rwa [div_mul_cancel₀ _ (ne_of_gt hα)] at this
  have hrad_lt : 2 * αR * ωRMaxVal / (τ1 + τ3) < αR ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  calc
    trapAlphaRPrime αR τ1 τ3 ωRMaxVal = Real.sqrt (2 * αR * ωRMaxVal / (τ1 + τ3)) :=
      trapAlphaRPrime_def αR τ1 τ3 ωRMaxVal
    _ < Real.sqrt (αR ^ 2) := Real.sqrt_lt_sqrt (by positivity) hrad_lt
    _ = αR := Real.sqrt_sq hα.le

/-- Positivity of the rescaled segment duration $\tau_{i'} > 0$ for $\tau_i > 0$, Eq. (31)
(`AAStemplatev2_0_6.tex:340-344`). -/
theorem trapTauPrime_pos {αR τ1 τ3 ωRMaxVal τi : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal) (hτi : 0 < τi) :
    0 < trapTauPrime αR τ1 τ3 ωRMaxVal τi := by
  rw [trapTauPrime_def]
  have := trapAlphaRPrime_pos hα hτ1 hτ3 hω
  positivity

/-- Velocity continuity between segments in the triangular ($\tau_2 < 0$) profile:
$\omega_2(\alpha_{R'}, \tau_{3'}, \omega_{R_{\max}}) = \omega_1(\alpha_{R'}, \tau_{1'})$,
Eqs. (26), (31), and (33) (`AAStemplatev2_0_6.tex:340-357`). -/
theorem trapOmega2_trapAlphaRPrime_eq {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 ≤ ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    trapOmega2 αRp τ3p ωRMaxVal = trapOmega1 αRp τ1p := by
  intro αRp τ1p τ3p
  have hmatch := trapNeg_velocity_matching hα (by linarith : 0 < τ1 + τ3) hω
  dsimp only at hmatch
  rw [trapOmega2_def]; linarith

private theorem trapNeg_theta2_eq {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    0 ≤ trapOmega2 αRp τ3p ωRMaxVal ∧
      trapNegTheta2 αR τ1 τ3 ωRMaxVal =
        trapTheta1 αRp τ1p + trapOmega2 αRp τ3p ωRMaxVal * τ3p + (1 / 3 : ℝ) * αRp * τ3p ^ 2 := by
  intro αRp τ1p τ3p
  have hαp := trapAlphaRPrime_pos hα hτ1 hτ3 hω
  have hτ1p := trapTauPrime_pos hα hτ1 hτ3 hω hτ1
  have hω2_eq := trapOmega2_trapAlphaRPrime_eq hα hτ1 hτ3 hω.le
  dsimp only at hω2_eq
  refine ⟨by rw [hω2_eq, trapOmega1_def]; positivity, by rw [trapNegTheta2_def, hω2_eq]⟩

/-- Nonpositive depressed cubic discriminant for the $\tau_2 < 0$ profile on $[\theta_1, \theta_2]$,
Eqs. (32)–(34) (`AAStemplatev2_0_6.tex:346-361`). -/
theorem trapNeg_discriminant_nonpos {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hθ1 : trapTheta1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal)
      (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) ≤ θe)
    (hθ2 : θe ≤ trapNegTheta2 αR τ1 τ3 ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    4 * cubicP αRp τ3p ωRMaxVal ^ 3 +
      27 * cubicQ αRp τ3p (trapNegTheta2 αR τ1 τ3 ωRMaxVal) θe ^ 2 ≤ 0 := by
  intro αRp τ3p
  obtain ⟨hω2, hθ2_eq⟩ := trapNeg_theta2_eq hα hτ1 hτ3 hω
  have h := cubic_discriminant_nonpos_of_theta2 (trapAlphaRPrime_pos hα hτ1 hτ3 hω)
    (trapTauPrime_pos hα hτ1 hτ3 hω hτ3) hω2 hθ1 (hθ2_eq ▸ hθ2)
  dsimp only at h; rwa [← hθ2_eq] at h

/-- Strictly negative depressed cubic discriminant for the $\tau_2 < 0$ profile on
$(\theta_1, \theta_2]$, Eqs. (32)–(34) (`AAStemplatev2_0_6.tex:346-361`). -/
theorem trapNeg_discriminant_neg {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hθ1 : trapTheta1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal)
      (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) < θe)
    (hθ2 : θe ≤ trapNegTheta2 αR τ1 τ3 ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    4 * cubicP αRp τ3p ωRMaxVal ^ 3 +
      27 * cubicQ αRp τ3p (trapNegTheta2 αR τ1 τ3 ωRMaxVal) θe ^ 2 < 0 := by
  intro αRp τ3p
  obtain ⟨hω2, hθ2_eq⟩ := trapNeg_theta2_eq hα hτ1 hτ3 hω
  have h := cubic_discriminant_neg_of_theta2 (trapAlphaRPrime_pos hα hτ1 hτ3 hω)
    (trapTauPrime_pos hα hτ1 hτ3 hω hτ3) hω2 hθ1 (hθ2_eq ▸ hθ2)
  dsimp only at h; rwa [← hθ2_eq] at h

/-- Trigonometric cubic root verification for the $\tau_2 < 0$ profile on $[\theta_1, \theta_2]$,
Eqs. (32)–(34) (`AAStemplatev2_0_6.tex:346-361`). -/
theorem trapNeg_cubic_is_root {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hθ1 : trapTheta1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal)
      (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) ≤ θe)
    (hθ2 : θe ≤ trapNegTheta2 αR τ1 τ3 ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    let p := cubicP αRp τ3p ωRMaxVal
    let q := cubicQ αRp τ3p (trapNegTheta2 αR τ1 τ3 ωRMaxVal) θe
    trapezoidalCubicTau p q ^ 3 + p * trapezoidalCubicTau p q + q = 0 := by
  intro αRp τ3p p q
  have hαp := trapAlphaRPrime_pos hα hτ1 hτ3 hω
  have hτ3p := trapTauPrime_pos hα hτ1 hτ3 hω hτ3
  have hp : p < 0 := by
    dsimp [p]; rw [cubicP_def]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hαp
  exact trapezoidalCubicTau_is_root hp (trapNeg_discriminant_nonpos hα hτ1 hτ3 hω hθ1 hθ2)

/-- Cubic root range selection $0 \le \tau \le \tau_{3'}$ for the $\tau_2 < 0$ profile on
$[\theta_1, \theta_2]$, Eqs. (32)–(34) (`AAStemplatev2_0_6.tex:346-361`). -/
theorem trapNeg_cubic_mem_Icc {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hθ1 : trapTheta1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal)
      (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) ≤ θe)
    (hθ2 : θe ≤ trapNegTheta2 αR τ1 τ3 ωRMaxVal) :
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    let p := cubicP αRp τ3p ωRMaxVal
    let q := cubicQ αRp τ3p (trapNegTheta2 αR τ1 τ3 ωRMaxVal) θe
    0 ≤ trapezoidalCubicTau p q ∧ trapezoidalCubicTau p q ≤ τ3p := by
  intro αRp τ3p p q
  obtain ⟨hω2, hθ2_eq⟩ := trapNeg_theta2_eq hα hτ1 hτ3 hω
  have h := trapezoidalCubicTau_mem_Icc (trapAlphaRPrime_pos hα hτ1 hτ3 hω)
    (trapTauPrime_pos hα hτ1 hτ3 hω hτ3) hω2 hθ1 (hθ2_eq ▸ hθ2)
  dsimp only at h; rwa [← hθ2_eq] at h

private theorem seg1TauOfTheta_le_tau1 {αR τ1 θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hθ0 : 0 ≤ θe) (hθ1 : θe ≤ trapTheta1 αR τ1) :
    seg1TauOfTheta αR τ1 θe ≤ τ1 := by
  rw [seg1TauOfTheta_def]
  have hle : 6 * θe * τ1 / αR ≤ τ1 ^ 3 := by
    rw [trapTheta1_def] at hθ1; rw [div_le_iff₀ hα]; nlinarith
  calc
    (6 * θe * τ1 / αR) ^ (1 / 3 : ℝ) ≤ (τ1 ^ 3) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hle (by norm_num)
    _ = τ1 := by rw [← Real.rpow_natCast τ1 3, ← Real.rpow_mul hτ1.le]; norm_num

private theorem seg1_omega_bounds {αR τ1 θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hθ0 : 0 ≤ θe) (hθ1 : θe ≤ trapTheta1 αR τ1) :
    0 ≤ (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ∧
      (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ≤ trapOmega1 αR τ1 := by
  have hτ_nonneg : 0 ≤ seg1TauOfTheta αR τ1 θe := by rw [seg1TauOfTheta_def]; positivity
  have hτ_le := seg1TauOfTheta_le_tau1 hα hτ1 hθ0 hθ1
  refine ⟨by positivity, ?_⟩
  have hsq : seg1TauOfTheta αR τ1 θe ^ 2 ≤ τ1 ^ 2 := by nlinarith
  rw [trapOmega1_def]
  calc
    (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ≤
        (1 / 2 : ℝ) * (αR / τ1) * τ1 ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (1 / 2 : ℝ) * αR * τ1 := by field_simp [ne_of_gt hτ1]

private theorem seg3_omega_ge_omega2 {αR τ3 ωRMaxVal τ : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hτ0 : 0 ≤ τ) (hτle : τ ≤ τ3) :
    trapOmega2 αR τ3 ωRMaxVal ≤ ωRMaxVal - (1 / 2 : ℝ) * (αR / τ3) * τ ^ 2 := by
  have hsq : τ ^ 2 ≤ τ3 ^ 2 := by nlinarith
  have hsub : (1 / 2 : ℝ) * (αR / τ3) * τ ^ 2 ≤ (1 / 2 : ℝ) * αR * τ3 := by
    calc
      (1 / 2 : ℝ) * (αR / τ3) * τ ^ 2 ≤ (1 / 2 : ℝ) * (αR / τ3) * τ3 ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (1 / 2 : ℝ) * αR * τ3 := by field_simp [ne_of_gt hτ3]
  rw [trapOmega2_def]; linarith

private theorem omega_order_of_tau2_nonneg {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal) :
    0 < trapOmega1 αR τ1 ∧ trapOmega1 αR τ1 ≤ trapOmega2 αR τ3 ωRMaxVal ∧
      trapOmega2 αR τ3 ωRMaxVal ≤ ωRMaxVal := by
  have hω1 : 0 < trapOmega1 αR τ1 := by rw [trapOmega1_def]; positivity
  have h12 : trapOmega1 αR τ1 ≤ trapOmega2 αR τ3 ωRMaxVal := by
    rw [trapTau2_def] at hτ2
    have := mul_nonneg hτ2 hα.le
    rw [div_mul_cancel₀ _ (ne_of_gt hα)] at this
    linarith
  have h2m : trapOmega2 αR τ3 ωRMaxVal ≤ ωRMaxVal := by
    rw [trapOmega2_def]
    have : 0 < (1 / 2 : ℝ) * αR * τ3 := by positivity
    linarith
  exact ⟨hω1, h12, h2m⟩

private theorem ite_and_right_of_ge {α : Type*} {P : Prop} {x y : ℝ}
    (h : y ≤ x) (a b : α) [Decidable (P ∧ x < y)] :
    (if P ∧ x < y then a else b) = b :=
  ite_eq_right_iff.mpr fun hc => (not_lt_of_ge h hc.2).elim

private theorem trapezoidalProfilePos_ge_omega1 {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal)
    (hθ1 : trapTheta1 αR τ1 ≤ θe) :
    trapOmega1 αR τ1 ≤ trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe := by
  obtain ⟨hω1, h12, h2m⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
  rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
  rw [ite_and_right_of_ge hθ1]
  split_ifs with h2 h3
  · rw [← seg2Omega_def, seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
    calc
      trapOmega1 αR τ1 = Real.sqrt (trapOmega1 αR τ1 ^ 2) := (Real.sqrt_sq hω1.le).symm
      _ ≤ Real.sqrt (trapOmega1 αR τ1 ^ 2 + 2 * αR * (θe - trapTheta1 αR τ1)) :=
        Real.sqrt_le_sqrt (by nlinarith)
  · have hmem := trapezoidalCubicTau_mem_Icc hα hτ3 (le_trans hω1.le h12) h3.1 h3.2.le
    exact le_trans h12 (seg3_omega_ge_omega2 hα hτ3 hmem.1 hmem.2)
  · exact le_trans h12 h2m

private theorem trapezoidalProfilePos_le_omegaRMax {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal)
    (hθ0 : 0 ≤ θe) :
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe ≤ ωRMaxVal := by
  obtain ⟨hω1, h12, h2m⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
  rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
  split_ifs with h1 h2 h3
  · exact le_trans (seg1_omega_bounds hα hτ1 hθ0 h1.2.le).2 (le_trans h12 h2m)
  · rw [← seg2Omega_def, seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
    have hsq : trapOmega1 αR τ1 ^ 2 + 2 * αR * (θe - trapTheta1 αR τ1) ≤
        trapOmega2 αR τ3 ωRMaxVal ^ 2 := by
      have hrel :
          trapOmega1 αR τ1 ^ 2 + 2 * αR *
              (trapOmega1 αR τ1 * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
                1 / 2 * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2) =
            trapOmega2 αR τ3 ωRMaxVal ^ 2 := by field_simp [ne_of_gt hα]; ring
      nlinarith [h2.2]
    calc
      Real.sqrt (trapOmega1 αR τ1 ^ 2 + 2 * αR * (θe - trapTheta1 αR τ1)) ≤
          Real.sqrt (trapOmega2 αR τ3 ωRMaxVal ^ 2) := Real.sqrt_le_sqrt hsq
      _ = trapOmega2 αR τ3 ωRMaxVal := Real.sqrt_sq (le_trans hω1.le h12)
      _ ≤ ωRMaxVal := h2m
  · exact sub_le_self _ (by positivity)
  · exact le_rfl

private theorem trapezoidalProfileNeg_ge_omega1 {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    (hθ1 : trapTheta1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal)
      (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) ≤ θe) :
    trapOmega1 (trapAlphaRPrime αR τ1 τ3 ωRMaxVal) (trapTauPrime αR τ1 τ3 ωRMaxVal τ1) ≤
      trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal θe := by
  let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
  let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
  let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
  have hαp := trapAlphaRPrime_pos hα hτ1 hτ3 hω
  have hτ3p := trapTauPrime_pos hα hτ1 hτ3 hω hτ3
  have hω2_eq := trapOmega2_trapAlphaRPrime_eq hα hτ1 hτ3 hω.le
  dsimp only at hω2_eq
  rw [trapezoidalProfileNeg_def]; dsimp only
  rw [ite_and_right_of_ge hθ1]
  split_ifs with h2
  · have hmem := trapNeg_cubic_mem_Icc hα hτ1 hτ3 hω h2.1 h2.2.le
    dsimp only at hmem
    rw [← hω2_eq]; exact seg3_omega_ge_omega2 hαp hτ3p hmem.1 hmem.2
  · rw [← hω2_eq, trapOmega2_def]
    have : 0 < (1 / 2 : ℝ) * αRp * τ3p := by positivity
    linarith

/-- Global range bounds $0 \le \omega_R(\theta_e) \le \omega_{R_{\max}}$ for the unified
trapezoidal profile across all segments and both $\tau_2 \ge 0$ and $\tau_2 < 0$ regimes,
Eqs. (26)–(34) (`AAStemplatev2_0_6.tex:304-362`). -/
theorem trapezoidalProfile_nonneg_and_le_omegaRMax {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal) (hθ0 : 0 ≤ θe) :
    0 ≤ trapezoidalProfile αR τ1 τ3 ωRMaxVal θe ∧
      trapezoidalProfile αR τ1 τ3 ωRMaxVal θe ≤ ωRMaxVal := by
  rw [trapezoidalProfile_def]
  split_ifs with hτ2
  · refine ⟨?_, trapezoidalProfilePos_le_omegaRMax hα hτ1 hτ3 hτ2 hθ0⟩
    by_cases h1 : θe < trapTheta1 αR τ1
    · rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim)]
      exact (seg1_omega_bounds hα hτ1 hθ0 h1.le).1
    · push Not at h1
      obtain ⟨hω1, _, _⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
      exact le_trans hω1.le (trapezoidalProfilePos_ge_omega1 hα hτ1 hτ3 hτ2 h1)
  · let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    have hαp := trapAlphaRPrime_pos hα hτ1 hτ3 hω
    have hτ1p := trapTauPrime_pos hα hτ1 hτ3 hω hτ1
    have hτ3p := trapTauPrime_pos hα hτ1 hτ3 hω hτ3
    have hω1p_pos : 0 < trapOmega1 αRp τ1p := by rw [trapOmega1_def]; positivity
    have hω1p_le : trapOmega1 αRp τ1p ≤ ωRMaxVal := by
      have hm := trapNeg_velocity_matching hα (by linarith : 0 < τ1 + τ3) hω.le
      dsimp only at hm
      have : 0 < (1 / 2 : ℝ) * αRp * τ3p := by positivity
      linarith
    by_cases h1 : θe < trapTheta1 αRp τ1p
    · rw [trapezoidalProfileNeg_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim)]
      have hb := seg1_omega_bounds hαp hτ1p hθ0 h1.le
      exact ⟨hb.1, le_trans hb.2 hω1p_le⟩
    · push Not at h1
      refine ⟨le_trans hω1p_pos.le (trapezoidalProfileNeg_ge_omega1 hα hτ1 hτ3 hω h1), ?_⟩
      rw [trapezoidalProfileNeg_def]; dsimp only
      rw [ite_and_right_of_ge h1]
      split_ifs with h2
      · exact sub_le_self _ (by positivity)
      · exact le_rfl

/-- Exact agreement between the $\tau_2 > 0$ profile (Eq. 28) and the $\tau_2 < 0$ profile (Eq. 32)
on the boundary $\tau_2 = 0$, Eqs. (27)–(34) (`AAStemplatev2_0_6.tex:308-362`). -/
theorem trapezoidalProfilePos_eq_trapezoidalProfileNeg_of_tau2_eq_zero
    {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3)
    (hτ2 : trapTau2 αR τ1 τ3 ωRMaxVal = 0) (θe : ℝ) :
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal θe =
      trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal θe := by
  have hα_ne : αR ≠ 0 := ne_of_gt hα
  have hτ_ne : τ1 + τ3 ≠ 0 := ne_of_gt (by linarith)
  have hω2_eq : trapOmega2 αR τ3 ωRMaxVal = trapOmega1 αR τ1 := by
    rw [trapTau2_def, div_eq_zero_iff] at hτ2
    rcases hτ2 with hsub | hα0
    · linarith
    · exact absurd hα0 hα_ne
  have hωMax_eq : ωRMaxVal = (1 / 2 : ℝ) * αR * (τ1 + τ3) := by
    rw [trapOmega2_def, trapOmega1_def] at hω2_eq; linarith
  have hαp : trapAlphaRPrime αR τ1 τ3 ωRMaxVal = αR := by
    rw [trapAlphaRPrime_def, hωMax_eq,
      show 2 * αR * (1 / 2 * αR * (τ1 + τ3)) / (τ1 + τ3) = αR ^ 2 by field_simp [hτ_ne],
      Real.sqrt_sq hα.le]
  have hτ1p : trapTauPrime αR τ1 τ3 ωRMaxVal τ1 = τ1 := by
    rw [trapTauPrime_def, hαp, div_self hα_ne, one_mul]
  have hτ3p : trapTauPrime αR τ1 τ3 ωRMaxVal τ3 = τ3 := by
    rw [trapTauPrime_def, hαp, div_self hα_ne, one_mul]
  have hθ2_eq : trapNegTheta2 αR τ1 τ3 ωRMaxVal =
      trapTheta1 αR τ1 + trapOmega1 αR τ1 * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2 := by
    rw [trapNegTheta2_def, hαp, hτ1p, hτ3p]
  rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def, trapezoidalProfileNeg_def]
  dsimp only
  rw [hαp, hτ1p, hτ3p, hθ2_eq, hω2_eq]
  simp only [sub_self, zero_div, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [ite_eq_right_iff.mpr fun h : _ ∧ _ => (not_lt_of_ge h.1 h.2).elim]

/-! ## Section 2.4.3: Remark 5 — Global Bang-Bang Bound and Finite-Time Convergence -/

private theorem seg3_omega_sq_le_bang_bang {αR τ3 ωRMaxVal θ2 τ : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hinit : trapOmega2 αR τ3 ωRMaxVal ^ 2 ≤ 2 * αR * θ2)
    (hτ0 : 0 ≤ τ) (hτle : τ ≤ τ3) :
    let θ3 := θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
    seg3Omega αR τ3 ωRMaxVal τ ^ 2 ≤ 2 * αR * seg3Theta αR τ3 ωRMaxVal θ3 τ := by
  intro θ3
  have hdiff :
      (2 * αR * seg3Theta αR τ3 ωRMaxVal θ3 τ - seg3Omega αR τ3 ωRMaxVal τ ^ 2) -
        (2 * αR * θ2 - trapOmega2 αR τ3 ωRMaxVal ^ 2) =
      (αR / τ3) * trapOmega2 αR τ3 ωRMaxVal * (τ3 - τ) ^ 2 +
        (αR ^ 2 / (12 * τ3 ^ 2)) * (τ3 - τ) ^ 3 * (5 * τ3 + 3 * τ) := by
    dsimp [θ3]; rw [seg3Theta_def, seg3Omega_def, trapOmega2_def]
    field_simp [ne_of_gt hτ3]; ring
  have hsub_nonneg : 0 ≤ τ3 - τ := sub_nonneg.mpr hτle
  have : 0 ≤ (αR / τ3) * trapOmega2 αR τ3 ωRMaxVal * (τ3 - τ) ^ 2 +
      (αR ^ 2 / (12 * τ3 ^ 2)) * (τ3 - τ) ^ 3 * (5 * τ3 + 3 * τ) := by positivity
  linarith

private theorem seg1_le_bang_bang {a t x : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hx0 : 0 ≤ x) (hx1 : x ≤ trapTheta1 a t) :
    (1 / 2 : ℝ) * (a / t) * seg1TauOfTheta a t x ^ 2 ≤ Real.sqrt (2 * a * x) := by
  let τ := seg1TauOfTheta a t x
  have hτ0 : 0 ≤ τ := by dsimp [τ]; rw [seg1TauOfTheta_def]; positivity
  have hτ_le : τ ≤ t := seg1TauOfTheta_le_tau1 ha ht hx0 hx1
  have hx_eq : x = seg1Theta a t τ := (seg1Theta_seg1TauOfTheta ha ht hx0).symm
  have hsq : ((1 / 2 : ℝ) * (a / t) * τ ^ 2) ^ 2 ≤ 2 * a * x := by
    rw [hx_eq, seg1Theta_def]
    have hdiff :
        2 * a * (a * (τ ^ 3 / (6 * t))) - ((1 / 2 : ℝ) * (a / t) * τ ^ 2) ^ 2 =
          (a ^ 2 * τ ^ 3 / (12 * t ^ 2)) * (4 * t - 3 * τ) := by
      field_simp [ne_of_gt ht]; ring
    have : 0 ≤ (a ^ 2 * τ ^ 3 / (12 * t ^ 2)) * (4 * t - 3 * τ) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private theorem seg3_and_seg4_le_bang_bang {αR τ3 ωRMaxVal θ2 θe : ℝ}
    (hα : 0 < αR) (hτ3 : 0 < τ3) (hω2 : 0 ≤ trapOmega2 αR τ3 ωRMaxVal)
    (hinit : trapOmega2 αR τ3 ωRMaxVal ^ 2 ≤ 2 * αR * θ2) (hθ2 : θ2 ≤ θe) :
    let θ3 := θ2 + trapOmega2 αR τ3 ωRMaxVal * τ3 + (1 / 3 : ℝ) * αR * τ3 ^ 2
    (if θ2 ≤ θe ∧ θe < θ3 then
      ωRMaxVal - (1 / 2 : ℝ) * (αR / τ3) *
        trapezoidalCubicTau (cubicP αR τ3 ωRMaxVal) (cubicQ αR τ3 θ3 θe) ^ 2
     else ωRMaxVal) ≤ Real.sqrt (2 * αR * θe) := by
  intro θ3
  split_ifs with h3
  · have hmem := trapezoidalCubicTau_mem_Icc hα hτ3 hω2 h3.1 h3.2.le
    dsimp only at hmem
    obtain ⟨hp, _⟩ := cubicP_neg_and_tau3_le_sqrt hα hτ3 hω2
    have hdisc := cubic_discriminant_nonpos_of_theta2 hα hτ3 hω2 h3.1 h3.2.le
    dsimp only at hdisc
    set τ := trapezoidalCubicTau (cubicP αR τ3 ωRMaxVal) (cubicQ αR τ3 θ3 θe)
    have hseg3_eq : seg3Theta αR τ3 ωRMaxVal θ3 τ = θe :=
      (seg3Theta_eq_iff_cubic (ne_of_gt hα) (ne_of_gt hτ3)).mpr
        (trapezoidalCubicTau_is_root hp hdisc)
    have hsq := seg3_omega_sq_le_bang_bang hα hτ3 hω2 hinit hmem.1 hmem.2
    dsimp only at hsq; rw [hseg3_eq] at hsq
    rw [show ωRMaxVal - 1 / 2 * (αR / τ3) * τ ^ 2 = seg3Omega αR τ3 ωRMaxVal τ by
      rw [seg3Omega_def]; ring]
    exact Real.le_sqrt_of_sq_le hsq
  · have hθ3_le : θ3 ≤ θe := by
      by_contra hlt; push Not at hlt; exact h3 ⟨hθ2, hlt⟩
    dsimp only [θ3] at hθ3_le
    have hsq0 := seg3_omega_sq_le_bang_bang hα hτ3 hω2 hinit le_rfl hτ3.le
    dsimp only at hsq0; rw [seg3Omega_def, seg3Theta_def] at hsq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero,
      add_zero] at hsq0
    exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **Remark 5** (`AAStemplatev2_0_6.tex:366`): For all $\theta_e \ge 0$ across all segments and
both $\tau_2 \ge 0$ and $\tau_2 < 0$ regimes, the trapezoidal regulating rate profile lies inside
the ideal bang-bang envelope: $\omega_R(\theta_e) \le \sqrt{2\alpha_R \theta_e}$. -/
theorem remark_5_trapezoidal_le_bang_bang {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal) (hθ0 : 0 ≤ θe) :
    trapezoidalProfile αR τ1 τ3 ωRMaxVal θe ≤ Real.sqrt (2 * αR * θe) := by
  rw [trapezoidalProfile_def]
  split_ifs with hτ2
  · obtain ⟨hω1, h12, _⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
    have hθ2_init : trapOmega2 αR τ3 ωRMaxVal ^ 2 ≤ 2 * αR * trapTheta2 αR τ1 τ3 ωRMaxVal := by
      have hcalc :
          2 * αR * trapTheta2 αR τ1 τ3 ωRMaxVal - trapOmega2 αR τ3 ωRMaxVal ^ 2 =
            (1 / 12 : ℝ) * αR ^ 2 * τ1 ^ 2 := by
        rw [trapTheta2_def, trapTau2_def, trapTheta1_def, trapOmega1_def]
        field_simp [ne_of_gt hα]; ring
      have : 0 ≤ (1 / 12 : ℝ) * αR ^ 2 * τ1 ^ 2 := by positivity
      linarith
    rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
    have hθ2_rew :
        trapTheta1 αR τ1 + trapOmega1 αR τ1 *
            ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
          1 / 2 * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2 =
        trapTheta2 αR τ1 τ3 ωRMaxVal := by rw [trapTheta2_def, trapTau2_def]
    simp only [hθ2_rew]
    by_cases h1 : θe < trapTheta1 αR τ1
    · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim)]
      exact seg1_le_bang_bang hα hτ1 hθ0 h1.le
    · push Not at h1
      rw [ite_and_right_of_ge h1]
      by_cases h2 : θe < trapTheta2 αR τ1 τ3 ωRMaxVal
      · rw [ite_eq_left_iff.mpr (fun h => (h ⟨h1, h2⟩).elim), ← seg2Omega_def,
          seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
        apply Real.sqrt_le_sqrt
        have hdiff :
            2 * αR * θe - (trapOmega1 αR τ1 ^ 2 + 2 * αR * (θe - trapTheta1 αR τ1)) =
              (1 / 12 : ℝ) * αR ^ 2 * τ1 ^ 2 := by
          rw [trapOmega1_def, trapTheta1_def]; ring
        have : 0 ≤ (1 / 12 : ℝ) * αR ^ 2 * τ1 ^ 2 := by positivity
        linarith
      · push Not at h2
        rw [ite_and_right_of_ge h2]
        exact seg3_and_seg4_le_bang_bang hα hτ3 (le_trans hω1.le h12) hθ2_init h2
  · push Not at hτ2
    let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
    let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
    let τ3p := trapTauPrime αR τ1 τ3 ωRMaxVal τ3
    have hαp := trapAlphaRPrime_pos hα hτ1 hτ3 hω
    have hαp_lt := trapAlphaRPrime_lt hα hτ1 hτ3 hω hτ2
    have hτ1p := trapTauPrime_pos hα hτ1 hτ3 hω hτ1
    have hτ3p := trapTauPrime_pos hα hτ1 hτ3 hω hτ3
    obtain ⟨hω2, hθ2_eq⟩ := trapNeg_theta2_eq hα hτ1 hτ3 hω
    have hω2_eq := trapOmega2_trapAlphaRPrime_eq hα hτ1 hτ3 hω.le
    dsimp only at hω2_eq hθ2_eq
    have hθ1_init : trapOmega2 αRp τ3p ωRMaxVal ^ 2 ≤ 2 * αRp * trapTheta1 αRp τ1p := by
      rw [hω2_eq, trapOmega1_def, trapTheta1_def]
      have : 0 ≤ (1 / 12 : ℝ) * αRp ^ 2 * τ1p ^ 2 := by positivity
      linarith
    have hsqrt_mono : Real.sqrt (2 * αRp * θe) ≤ Real.sqrt (2 * αR * θe) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [trapezoidalProfileNeg_def]; dsimp only
    by_cases h1 : θe < trapTheta1 αRp τ1p
    · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim)]
      exact le_trans (seg1_le_bang_bang hαp hτ1p hθ0 h1.le) hsqrt_mono
    · push Not at h1
      rw [ite_and_right_of_ge h1, hθ2_eq]
      exact le_trans (seg3_and_seg4_le_bang_bang hαp hτ3p hω2 hθ1_init h1) hsqrt_mono

private theorem finite_time_convergence_of_seg1_profile {f : ℝ → ℝ} {a τ : ℝ}
    (ha : 0 < a) (hτ : 0 < τ)
    (hf_seg1 : ∀ x, 0 ≤ x → x < trapTheta1 a τ →
      f x = (1 / 2 : ℝ) * (a / τ) * seg1TauOfTheta a τ x ^ 2)
    (hf_ge : ∀ x, trapTheta1 a τ ≤ x → trapOmega1 a τ ≤ f x)
    {θe : ℝ → ℝ} (hθ0 : 0 ≤ θe 0) :
    let Tmax : ℝ := max 0 ((θe 0 - trapTheta1 a τ) / trapOmega1 a τ) + τ
    0 ≤ Tmax ∧
      (ContinuousOn θe (Icc 0 Tmax) →
        (∀ t ∈ Ico 0 Tmax, 0 < θe t → HasDerivAt θe (-f (θe t)) t) →
        ∃ tStar ∈ Icc 0 Tmax, θe tStar = 0) := by
  intro Tmax
  let θ1 := trapTheta1 a τ
  let ω1 := trapOmega1 a τ
  let T1 := max 0 ((θe 0 - θ1) / ω1)
  have hω1_pos : 0 < ω1 := by dsimp [ω1]; rw [trapOmega1_def]; positivity
  have hT1_nonneg : 0 ≤ T1 := le_max_left _ _
  have hTmax_nonneg : 0 ≤ Tmax := by change 0 ≤ T1 + τ; linarith
  refine ⟨hTmax_nonneg, fun hcont hderiv => ?_⟩
  by_contra hno
  push Not at hno
  -- Step 1: θe remains strictly positive on [0, Tmax] by IVT.
  have hpos : ∀ t ∈ Icc 0 Tmax, 0 < θe t := by
    intro t ht
    by_contra hle; push Not at hle
    have hlt : θe t < 0 := lt_of_le_of_ne hle (hno t ht)
    have h0_pos : 0 < θe 0 := lt_of_le_of_ne hθ0 (Ne.symm (hno 0 ⟨le_rfl, hTmax_nonneg⟩))
    have hsub : Icc 0 t ⊆ Icc 0 Tmax := Icc_subset_Icc_right ht.2
    obtain ⟨s, hs_mem, hs_zero⟩ :=
      intermediate_value_Icc' ht.1 (hcont.mono hsub) ⟨hlt.le, h0_pos.le⟩
    exact hno s (hsub hs_mem) hs_zero
  have hf_pos : ∀ x, 0 < x → 0 < f x := by
    intro x hx
    by_cases hx1 : x < θ1
    · rw [hf_seg1 x hx.le hx1, seg1TauOfTheta_def]; positivity
    · push Not at hx1; exact lt_of_lt_of_le hω1_pos (hf_ge x hx1)
  -- Step 2: θe is antitone on [0, Tmax].
  have hanti : AntitoneOn θe (Icc 0 Tmax) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 Tmax) hcont
    · intro t ht; rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2⟩
        (hpos t ⟨ht.1.le, ht.2.le⟩)).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hderiv t ⟨ht.1.le, ht.2⟩ (hpos t ⟨ht.1.le, ht.2.le⟩)).deriv]
      linarith [hf_pos (θe t) (hpos t ⟨ht.1.le, ht.2.le⟩)]
  -- Step 3: θe T1 ≤ θ1.
  have hT1_le_Tmax : T1 ≤ Tmax := by change T1 ≤ T1 + τ; linarith
  have hθe_T1_le : θe T1 ≤ θ1 := by
    by_cases h0_le : θe 0 ≤ θ1
    · exact le_trans (hanti ⟨le_rfl, hTmax_nonneg⟩ ⟨hT1_nonneg, hT1_le_Tmax⟩ hT1_nonneg) h0_le
    · push Not at h0_le
      have hmul : ω1 * T1 = θe 0 - θ1 := by
        have hT1_eq : T1 = (θe 0 - θ1) / ω1 := max_eq_right (div_nonneg (by linarith) hω1_pos.le)
        rw [hT1_eq, mul_div_cancel₀ _ (ne_of_gt hω1_pos)]
      by_contra hgt; push Not at hgt
      let g : ℝ → ℝ := fun s => θe s + ω1 * s
      have hg_cont : ContinuousOn g (Icc 0 T1) :=
        (hcont.mono (Icc_subset_Icc_right hT1_le_Tmax)).add
          (continuousOn_const.mul continuousOn_id)
      have hg_deriv : ∀ t ∈ Ioo 0 T1, HasDerivAt g (-f (θe t) + ω1) t := fun t ht => by
        have hd := hderiv t ⟨ht.1.le, lt_of_lt_of_le ht.2 hT1_le_Tmax⟩
          (hpos t ⟨ht.1.le, le_trans ht.2.le hT1_le_Tmax⟩)
        have hlin : HasDerivAt (fun s => ω1 * s) (ω1 * 1) t := (hasDerivAt_id t).const_mul ω1
        convert hd.add hlin using 1; ring
      have hg_anti : AntitoneOn g (Icc 0 T1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T1) hg_cont
        · intro t ht; rw [interior_Icc] at ht
          exact (hg_deriv t ht).differentiableAt.differentiableWithinAt
        · intro t ht; rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
          have hθt_ge : θ1 ≤ θe t := le_trans hgt.le
            (hanti ⟨ht.1.le, le_trans ht.2.le hT1_le_Tmax⟩ ⟨hT1_nonneg, hT1_le_Tmax⟩ ht.2.le)
          linarith [hf_ge (θe t) hθt_ge]
      have hgle := hg_anti ⟨le_rfl, hT1_nonneg⟩ ⟨hT1_nonneg, le_rfl⟩ hT1_nonneg
      dsimp [g] at hgle; linarith
  -- Step 4: On [T1, Tmax], u(t) = (6 * θe t * τ / a)^(1/3) decreases at rate ≤ -1.
  let c := 6 * τ / a
  have hc_pos : 0 < c := by positivity
  let h : ℝ → ℝ := fun s => (c * θe s) ^ (1 / 3 : ℝ) + s
  have hsub2 : Icc T1 Tmax ⊆ Icc 0 Tmax := Icc_subset_Icc_left hT1_nonneg
  have hh_cont : ContinuousOn h (Icc T1 Tmax) :=
    ((continuousOn_const.mul (hcont.mono hsub2)).rpow_const
      (fun s hs => Or.inl (ne_of_gt (mul_pos hc_pos (hpos s (hsub2 hs)))))).add continuousOn_id
  have hf_ge_seg1 : ∀ x, 0 < x → x ≤ θ1 →
      (1 / 2 : ℝ) * (a / τ) * (c * x) ^ (2 / 3 : ℝ) ≤ f x := by
    intro x hx0 hx1
    have hpow2 : (c * x) ^ (2 / 3 : ℝ) = seg1TauOfTheta a τ x ^ 2 := by
      rw [seg1TauOfTheta_def, show 6 * x * τ / a = c * x by dsimp [c]; ring,
        ← Real.rpow_natCast ((c * x) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow2]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hτ_eq : seg1TauOfTheta a τ θ1 = τ := by
        dsimp [θ1]; rw [seg1TauOfTheta_def, trapTheta1_def,
          show 6 * (1 / 6 * a * τ ^ 2) * τ / a = τ ^ 3 by field_simp [ne_of_gt ha],
          ← Real.rpow_natCast τ 3, ← Real.rpow_mul hτ.le]
        norm_num
      rw [hτ_eq, show (1 / 2 : ℝ) * (a / τ) * τ ^ 2 = ω1 by
        dsimp [ω1]; rw [trapOmega1_def]; field_simp [ne_of_gt hτ]]
      exact hf_ge θ1 le_rfl
    · rw [hf_seg1 x hx0.le hlt]
  have hh_deriv : ∀ t ∈ Ioo T1 Tmax,
      HasDerivAt h ((1 / 3 : ℝ) * (c * θe t) ^ ((1 / 3 : ℝ) - 1) * (c * (-f (θe t))) + 1) t := by
    intro t ht
    have hmem : t ∈ Icc 0 Tmax := hsub2 ⟨ht.1.le, ht.2.le⟩
    have hθt_pos : 0 < θe t := hpos t hmem
    have hrpow := ((hderiv t ⟨hmem.1, ht.2⟩ hθt_pos).const_mul c).rpow_const (p := (1 / 3 : ℝ))
      (Or.inl (ne_of_gt (mul_pos hc_pos hθt_pos)))
    have hadd : HasDerivAt h
        (c * -f (θe t) * (1 / 3 : ℝ) * (c * θe t) ^ ((1 / 3 : ℝ) - 1) + 1) t :=
      hrpow.add (hasDerivAt_id t)
    exact hadd.congr_deriv (by ring)
  have hh_anti : AntitoneOn h (Icc T1 Tmax) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc T1 Tmax) hh_cont
    · intro t ht; rw [interior_Icc] at ht
      exact (hh_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hh_deriv t ht).deriv]
      have hmem : t ∈ Icc 0 Tmax := hsub2 ⟨ht.1.le, ht.2.le⟩
      have hθt_pos : 0 < θe t := hpos t hmem
      have hθt_le : θe t ≤ θ1 :=
        le_trans (hanti ⟨hT1_nonneg, hT1_le_Tmax⟩ hmem ht.1.le) hθe_T1_le
      have hcx_pos : 0 < c * θe t := mul_pos hc_pos hθt_pos
      have hcancel :
          (1 / 3 : ℝ) * (c * θe t) ^ ((1 / 3 : ℝ) - 1) * c *
            ((1 / 2 : ℝ) * (a / τ) * (c * θe t) ^ (2 / 3 : ℝ)) = 1 := by
        have hconst : (1 / 3 : ℝ) * c * ((1 / 2 : ℝ) * (a / τ)) = 1 := by
          dsimp [c]; field_simp [ne_of_gt ha, ne_of_gt hτ]; ring
        have hpow : (c * θe t) ^ ((1 / 3 : ℝ) - 1) * (c * θe t) ^ (2 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hcx_pos]; norm_num
        calc
          _ = ((1 / 3 : ℝ) * c * ((1 / 2 : ℝ) * (a / τ))) *
              ((c * θe t) ^ ((1 / 3 : ℝ) - 1) * (c * θe t) ^ (2 / 3 : ℝ)) := by ring
          _ = 1 := by rw [hconst, hpow, mul_one]
      have hmul_le := mul_le_mul_of_nonneg_left (hf_ge_seg1 (θe t) hθt_pos hθt_le)
        (by positivity : 0 ≤ (1 / 3 : ℝ) * (c * θe t) ^ ((1 / 3 : ℝ) - 1) * c)
      rw [hcancel] at hmul_le; linarith
  have hh_le := hh_anti ⟨le_rfl, hT1_le_Tmax⟩ ⟨hT1_le_Tmax, le_rfl⟩ hT1_le_Tmax
  dsimp [h] at hh_le
  have hu_T1_le : (c * θe T1) ^ (1 / 3 : ℝ) ≤ τ := by
    rw [show c * θe T1 = 6 * θe T1 * τ / a by dsimp [c]; ring, ← seg1TauOfTheta_def]
    exact seg1TauOfTheta_le_tau1 ha hτ (hpos T1 ⟨hT1_nonneg, hT1_le_Tmax⟩).le hθe_T1_le
  have hu_Tmax_pos : 0 < (c * θe Tmax) ^ (1 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (mul_pos hc_pos (hpos Tmax ⟨hTmax_nonneg, le_rfl⟩)) _
  have hTmax_eq : Tmax = T1 + τ := rfl
  linarith

/-- **Remark 5** (`AAStemplatev2_0_6.tex:366`): Finite-time convergence along the trapezoidal
regulating rate profile $\dot{\theta}_e = -\omega_R(\theta_e)$ in both $\tau_2 \ge 0$ and
$\tau_2 < 0$ regimes, with an explicit finite upper bound $T_{\max} \ge 0$ on the convergence
time. -/
theorem remark_5_finite_time_convergence {αR τ1 τ3 ωRMaxVal : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hω : 0 < ωRMaxVal)
    {θe : ℝ → ℝ} (hθ0 : 0 ≤ θe 0) :
    let Tmax : ℝ :=
      if 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal then
        max 0 ((θe 0 - trapTheta1 αR τ1) / trapOmega1 αR τ1) + τ1
      else
        let αRp := trapAlphaRPrime αR τ1 τ3 ωRMaxVal
        let τ1p := trapTauPrime αR τ1 τ3 ωRMaxVal τ1
        max 0 ((θe 0 - trapTheta1 αRp τ1p) / trapOmega1 αRp τ1p) + τ1p
    0 ≤ Tmax ∧
      (ContinuousOn θe (Icc 0 Tmax) →
        (∀ t ∈ Ico 0 Tmax, 0 < θe t →
          HasDerivAt θe (-trapezoidalProfile αR τ1 τ3 ωRMaxVal (θe t)) t) →
        ∃ tStar ∈ Icc 0 Tmax, θe tStar = 0) := by
  by_cases hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal
  · simp only [hτ2, ↓reduceIte]
    have hprof : ∀ x, trapezoidalProfile αR τ1 τ3 ωRMaxVal x =
        trapezoidalProfilePos αR τ1 τ3 ωRMaxVal x := fun x => by
      rw [trapezoidalProfile_def, ite_eq_left_iff.mpr (fun h => (h hτ2).elim)]
    exact finite_time_convergence_of_seg1_profile hα hτ1
      (fun x hx0 hx1 => by
        rw [hprof x, trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h => (h ⟨hx0, hx1⟩).elim)])
      (fun x hx1 => by rw [hprof x]; exact trapezoidalProfilePos_ge_omega1 hα hτ1 hτ3 hτ2 hx1)
      hθ0
  · simp only [hτ2, ↓reduceIte]
    have hprof : ∀ x, trapezoidalProfile αR τ1 τ3 ωRMaxVal x =
        trapezoidalProfileNeg αR τ1 τ3 ωRMaxVal x := fun x => by
      rw [trapezoidalProfile_def, ite_eq_right_iff.mpr (fun h => (hτ2 h).elim)]
    exact finite_time_convergence_of_seg1_profile
      (trapAlphaRPrime_pos hα hτ1 hτ3 hω) (trapTauPrime_pos hα hτ1 hτ3 hω hτ1)
      (fun x hx0 hx1 => by
        rw [hprof x, trapezoidalProfileNeg_def]; dsimp only
        rw [ite_eq_left_iff.mpr (fun h => (h ⟨hx0, hx1⟩).elim)])
      (fun x hx1 => by rw [hprof x]; exact trapezoidalProfileNeg_ge_omega1 hα hτ1 hτ3 hω hx1)
      hθ0

/-! ## Section 2.4.3: Modified Trapezoidal Profile and Remark 6 (Eq. 35) -/

/-- At $\theta_e = 0$, the standard trapezoidal profile evaluates to $0$, Eq. (28)
(`AAStemplatev2_0_6.tex:322-328`). -/
theorem trapezoidalProfilePos_zero {αR τ1 : ℝ} (hα : 0 < αR) (hτ1 : 0 < τ1)
    (τ3 ωRMaxVal : ℝ) :
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal 0 = 0 := by
  rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]
  have hθ1 : 0 < trapTheta1 αR τ1 := by rw [trapTheta1_def]; positivity
  rw [ite_eq_left_iff.mpr (fun h => (h ⟨le_rfl, hθ1⟩).elim), seg1TauOfTheta_def]
  simp

/-- At $\theta_e = 0$, the modified trapezoidal profile evaluates to $0$, Eq. (35)
(`AAStemplatev2_0_6.tex:377-382`). -/
@[simp]
theorem modifiedTrapezoidalProfile_zero {αR τ1 : ℝ} (hα : 0 < αR) (hτ1 : 0 < τ1)
    (τ3 ωRMaxVal : ℝ) :
    modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal 0 = 0 := by
  rw [modifiedTrapezoidalProfile_def]
  have hθ1 : 0 < trapTheta1 αR τ1 := by rw [trapTheta1_def]; positivity
  rw [ite_eq_left_iff.mpr (fun h => (h ⟨le_rfl, hθ1⟩).elim), mul_zero]

/-- **Remarks 5 and 6** (`AAStemplatev2_0_6.tex:366,385`): On the first segment
$0 < \theta_e \le \theta_1 = \frac{1}{6}\alpha_R \tau_1^2$ (with $\alpha_R > 0$ and $\tau_1 > 0$),
the modified trapezoidal linear profile (Eq. 35) lies strictly inside the trapezoidal profile
(Eq. 28), which in turn lies strictly inside the ideal bang-bang rate profile
$\omega_{\mathrm{bb}}(\theta_e) = \sqrt{2\alpha_R \theta_e}$. -/
theorem remark_6_modified_lt_trapezoidal_lt_bang_bang {αR τ1 θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1)
    (hθ0 : 0 < θe) (hθ1 : θe ≤ trapTheta1 αR τ1) :
    Real.sqrt (αR / trapTheta1 αR τ1) * θe <
        (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ∧
      (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 <
        Real.sqrt (2 * αR * θe) := by
  let τ := seg1TauOfTheta αR τ1 θe
  have hτ_pos : 0 < τ := by dsimp [τ]; rw [seg1TauOfTheta_def]; positivity
  have hθ_eq : θe = seg1Theta αR τ1 τ := (seg1Theta_seg1TauOfTheta hα hτ1 hθ0.le).symm
  have hτ_le_τ1 : τ ≤ τ1 := seg1TauOfTheta_le_tau1 hα hτ1 hθ0.le hθ1
  have hθ1_pos : 0 < trapTheta1 αR τ1 := by rw [trapTheta1_def]; positivity
  constructor
  · have hsq_lt : (Real.sqrt (αR / trapTheta1 αR τ1) * θe) ^ 2 <
        ((1 / 2 : ℝ) * (αR / τ1) * τ ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hθ_eq, seg1Theta_def, trapTheta1_def]
      have hdiff :
          ((1 / 2 : ℝ) * (αR / τ1) * τ ^ 2) ^ 2 -
            αR / (1 / 6 * αR * τ1 ^ 2) * (αR * (τ ^ 3 / (6 * τ1))) ^ 2 =
          (αR ^ 2 * τ ^ 4 / (12 * τ1 ^ 4)) * (3 * τ1 ^ 2 - 2 * τ ^ 2) := by
        field_simp [ne_of_gt hα, ne_of_gt hτ1]; ring
      have : 0 < (αR ^ 2 * τ ^ 4 / (12 * τ1 ^ 4)) * (3 * τ1 ^ 2 - 2 * τ ^ 2) :=
        mul_pos (by positivity) (by nlinarith)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  · have hsq_lt : ((1 / 2 : ℝ) * (αR / τ1) * τ ^ 2) ^ 2 < Real.sqrt (2 * αR * θe) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hθ_eq, seg1Theta_def]
      have hdiff :
          2 * αR * (αR * (τ ^ 3 / (6 * τ1))) - ((1 / 2 : ℝ) * (αR / τ1) * τ ^ 2) ^ 2 =
            (αR ^ 2 * τ ^ 3 / (12 * τ1 ^ 2)) * (4 * τ1 - 3 * τ) := by
        field_simp [ne_of_gt hτ1]; ring
      have : 0 < (αR ^ 2 * τ ^ 3 / (12 * τ1 ^ 2)) * (4 * τ1 - 3 * τ) :=
        mul_pos (by positivity) (by linarith)
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- **Remarks 5 and 6** non-strict comparison across the entire first segment $0 \le \theta_e \le
\theta_1$, Eq. (35) (`AAStemplatev2_0_6.tex:366,385`). -/
theorem remark_6_modified_le_trapezoidal_le_bang_bang {αR τ1 θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1)
    (hθ0 : 0 ≤ θe) (hθ1 : θe ≤ trapTheta1 αR τ1) :
    Real.sqrt (αR / trapTheta1 αR τ1) * θe ≤
        (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ∧
      (1 / 2 : ℝ) * (αR / τ1) * seg1TauOfTheta αR τ1 θe ^ 2 ≤
        Real.sqrt (2 * αR * θe) := by
  rcases eq_or_lt_of_le hθ0 with rfl | hpos
  · simp [seg1TauOfTheta_def]
  · have hlt := remark_6_modified_lt_trapezoidal_lt_bang_bang hα hτ1 hpos hθ1
    exact ⟨hlt.1.le, hlt.2.le⟩

private theorem trapezoidalProfilePos_mono_on_Ici {αR τ1 τ3 ωRMaxVal a b : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal)
    (ha : trapTheta1 αR τ1 ≤ a) (hab : a ≤ b) :
    trapezoidalProfilePos αR τ1 τ3 ωRMaxVal a ≤ trapezoidalProfilePos αR τ1 τ3 ωRMaxVal b := by
  obtain ⟨hω1, h12, h2m⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
  have hω2_nonneg : 0 ≤ trapOmega2 αR τ3 ωRMaxVal := le_trans hω1.le h12
  have hθ1_pos : 0 < trapTheta1 αR τ1 := by rw [trapTheta1_def]; positivity
  have hθ2_rew :
      trapTheta1 αR τ1 + trapOmega1 αR τ1 * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
        1 / 2 * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2 =
      trapTheta2 αR τ1 τ3 ωRMaxVal := by rw [trapTheta2_def, trapTau2_def]
  have hseg2_le_ω2 : ∀ x, trapTheta1 αR τ1 ≤ x → x < trapTheta2 αR τ1 τ3 ωRMaxVal →
      trapezoidalProfilePos αR τ1 τ3 ωRMaxVal x ≤ trapOmega2 αR τ3 ωRMaxVal := by
    intro x hx1 hx2
    rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
    rw [hθ2_rew, ite_and_right_of_ge hx1,
      ite_eq_left_iff.mpr (fun h => (h ⟨hx1, hx2⟩).elim), ← seg2Omega_def,
      seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
    have hsq : trapOmega1 αR τ1 ^ 2 + 2 * αR * (x - trapTheta1 αR τ1) ≤
        trapOmega2 αR τ3 ωRMaxVal ^ 2 := by
      rw [trapTheta2_def, trapTau2_def] at hx2
      have hrel :
          trapOmega1 αR τ1 ^ 2 + 2 * αR *
              (trapOmega1 αR τ1 * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
                1 / 2 * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2) =
            trapOmega2 αR τ3 ωRMaxVal ^ 2 := by field_simp [ne_of_gt hα]; ring
      nlinarith
    calc
      Real.sqrt (trapOmega1 αR τ1 ^ 2 + 2 * αR * (x - trapTheta1 αR τ1)) ≤
          Real.sqrt (trapOmega2 αR τ3 ωRMaxVal ^ 2) := Real.sqrt_le_sqrt hsq
      _ = trapOmega2 αR τ3 ωRMaxVal := Real.sqrt_sq hω2_nonneg
  have hge_ω2 : ∀ x, trapTheta2 αR τ1 τ3 ωRMaxVal ≤ x →
      trapOmega2 αR τ3 ωRMaxVal ≤ trapezoidalProfilePos αR τ1 τ3 ωRMaxVal x := by
    intro x hx2
    have hx1 : trapTheta1 αR τ1 ≤ x := by
      rw [trapTheta2_def] at hx2
      have : 0 ≤ trapOmega1 αR τ1 * trapTau2 αR τ1 τ3 ωRMaxVal +
          (1 / 2 : ℝ) * αR * trapTau2 αR τ1 τ3 ωRMaxVal ^ 2 := by positivity
      linarith
    rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
    rw [hθ2_rew, ite_and_right_of_ge hx1, ite_and_right_of_ge hx2]
    split_ifs with h3
    · have hmem := trapezoidalCubicTau_mem_Icc hα hτ3 hω2_nonneg h3.1 h3.2.le
      exact seg3_omega_ge_omega2 hα hτ3 hmem.1 hmem.2
    · exact h2m
  have hb : trapTheta1 αR τ1 ≤ b := le_trans ha hab
  by_cases hb3 : trapTheta3 αR τ1 τ3 ωRMaxVal ≤ b
  · have hb_eq : trapezoidalProfilePos αR τ1 τ3 ωRMaxVal b = ωRMaxVal := by
      have h23 : trapTheta2 αR τ1 τ3 ωRMaxVal ≤ trapTheta3 αR τ1 τ3 ωRMaxVal := by
        rw [trapTheta3_def]
        have : 0 ≤ trapOmega2 αR τ3 ωRMaxVal * τ3 +
          (1 / 3 : ℝ) * αR * τ3 ^ 2 := by positivity
        linarith
      rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
      rw [hθ2_rew, ← trapTheta3_def, ite_and_right_of_ge hb,
        ite_and_right_of_ge (le_trans h23 hb3), ite_and_right_of_ge hb3]
    rw [hb_eq]
    exact trapezoidalProfilePos_le_omegaRMax hα hτ1 hτ3 hτ2 (le_trans hθ1_pos.le ha)
  · push Not at hb3
    by_cases ha2 : a < trapTheta2 αR τ1 τ3 ωRMaxVal
    · by_cases hb2 : b < trapTheta2 αR τ1 τ3 ωRMaxVal
      · rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def,
          trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
        rw [hθ2_rew, ite_and_right_of_ge ha, ite_and_right_of_ge hb,
          ite_eq_left_iff.mpr (fun h => (h ⟨ha, ha2⟩).elim),
          ite_eq_left_iff.mpr (fun h => (h ⟨hb, hb2⟩).elim),
          ← seg2Omega_def, ← seg2Omega_def,
          seg2Omega_seg2TauOfTheta (ne_of_gt hα), seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      · push Not at hb2
        exact le_trans (hseg2_le_ω2 a ha ha2) (hge_ω2 b hb2)
    · push Not at ha2
      have hb2 : trapTheta2 αR τ1 τ3 ωRMaxVal ≤ b := le_trans ha2 hab
      have ha3 : a < trapTheta3 αR τ1 τ3 ωRMaxVal := lt_of_le_of_lt hab hb3
      rw [trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def,
        trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]; dsimp only
      rw [hθ2_rew, ← trapTheta3_def,
        ite_and_right_of_ge ha, ite_and_right_of_ge hb,
        ite_and_right_of_ge ha2, ite_and_right_of_ge hb2,
        ite_eq_left_iff.mpr (fun h => (h ⟨ha2, ha3⟩).elim),
        ite_eq_left_iff.mpr (fun h => (h ⟨hb2, hb3⟩).elim)]
      set p := cubicP αR τ3 ωRMaxVal
      set qa := cubicQ αR τ3 (trapTheta3 αR τ1 τ3 ωRMaxVal) a
      set qb := cubicQ αR τ3 (trapTheta3 αR τ1 τ3 ωRMaxVal) b
      set τa := trapezoidalCubicTau p qa
      set τb := trapezoidalCubicTau p qb
      obtain ⟨hp, hτ3_le_sqrt⟩ := cubicP_neg_and_tau3_le_sqrt hα hτ3 hω2_nonneg
      have hma := trapezoidalCubicTau_mem_Icc hα hτ3 hω2_nonneg ha2
        (by rw [← trapTheta3_def]; exact ha3.le)
      have hmb := trapezoidalCubicTau_mem_Icc hα hτ3 hω2_nonneg hb2
        (by rw [← trapTheta3_def]; exact hb3.le)
      dsimp only at hma hmb; rw [← trapTheta3_def] at hma hmb
      have hra := trapezoidalCubicTau_is_root hp
        (third_segment_discriminant_nonpos hα hτ3 hω2_nonneg ha2 ha3.le)
      have hrb := trapezoidalCubicTau_is_root hp
        (third_segment_discriminant_nonpos hα hτ3 hω2_nonneg hb2 hb3.le)
      have hqb_le_qa : qb ≤ qa := by
        dsimp [qa, qb]; rw [cubicQ_def, cubicQ_def]
        exact div_le_div_of_nonneg_right (by nlinarith) hα.le
      have hτb_le_τa : τb ≤ τa := by
        by_contra hgt; push Not at hgt
        have := depressedCubic_strictAnti hp hma.1 hgt (le_trans hmb.2 hτ3_le_sqrt)
        linarith
      have hsq : τb ^ 2 ≤ τa ^ 2 := by nlinarith [hma.1, hmb.1]
      have hmul : (1 / 2 : ℝ) * (αR / τ3) * τb ^ 2 ≤ (1 / 2 : ℝ) * (αR / τ3) * τa ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith

/-- **Remark 6** (`AAStemplatev2_0_6.tex:385`): Global envelope ordering across all $\theta_e \ge 0$
when $\tau_2 \ge 0$: the modified trapezoidal profile (Eq. 35) lies everywhere inside the
trapezoidal profile (Eq. 28), which lies everywhere inside the ideal bang-bang envelope
$\sqrt{2\alpha_R \theta_e}$. -/
theorem remark_6_modified_le_trapezoidal_le_bang_bang_all {αR τ1 τ3 ωRMaxVal θe : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hτ3 : 0 < τ3) (hτ2 : 0 ≤ trapTau2 αR τ1 τ3 ωRMaxVal)
    (hθ0 : 0 ≤ θe) :
    modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal θe ≤
        trapezoidalProfile αR τ1 τ3 ωRMaxVal θe ∧
      trapezoidalProfile αR τ1 τ3 ωRMaxVal θe ≤ Real.sqrt (2 * αR * θe) := by
  obtain ⟨hω1, h12, h2m⟩ := omega_order_of_tau2_nonneg hα hτ1 hτ3 hτ2
  have hωMax_pos : 0 < ωRMaxVal := lt_of_lt_of_le hω1 (le_trans h12 h2m)
  refine ⟨?_, remark_5_trapezoidal_le_bang_bang hα hτ1 hτ3 hωMax_pos hθ0⟩
  rw [trapezoidalProfile_def, ite_eq_left_iff.mpr (fun h => (h hτ2).elim)]
  let θ1 := trapTheta1 αR τ1
  let ω1 := trapOmega1 αR τ1
  let k := Real.sqrt (αR / θ1)
  let ω1' := k * θ1
  have hθ1_pos : 0 < θ1 := by dsimp [θ1]; rw [trapTheta1_def]; positivity
  by_cases h1 : θe < θ1
  · rw [modifiedTrapezoidalProfile_def, trapezoidalProfilePos_def, trapezoidalProfileWithOmega1_def]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim),
      ite_eq_left_iff.mpr (fun h => (h ⟨hθ0, h1⟩).elim)]
    exact (remark_6_modified_le_trapezoidal_le_bang_bang hα hτ1 hθ0 h1.le).1
  · push Not at h1
    let Δ := (1 / 24 : ℝ) * αR * τ1 ^ 2
    have hΔ_pos : 0 < Δ := by positivity
    have hshift_sq : ω1' ^ 2 + 2 * αR * Δ = ω1 ^ 2 := by
      have hω1'_sq : ω1' ^ 2 = (1 / 6 : ℝ) * αR ^ 2 * τ1 ^ 2 := by
        dsimp [ω1', k]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        dsimp [θ1]; rw [trapTheta1_def]; field_simp [ne_of_gt hα, ne_of_gt hτ1]
      rw [hω1'_sq]; dsimp [Δ, ω1]; rw [trapOmega1_def]; ring
    have hθ2_rew :
        trapTheta1 αR τ1 + trapOmega1 αR τ1 *
            ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
          1 / 2 * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2 =
        trapTheta2 αR τ1 τ3 ωRMaxVal := by rw [trapTheta2_def, trapTau2_def]
    have hθ2'_eq :
        θ1 + ω1' * ((trapOmega2 αR τ3 ωRMaxVal - ω1') / αR) +
          (1 / 2 : ℝ) * αR * ((trapOmega2 αR τ3 ωRMaxVal - ω1') / αR) ^ 2 =
        trapTheta2 αR τ1 τ3 ωRMaxVal + Δ := by
      have hα_ne : αR ≠ 0 := ne_of_gt hα
      rw [← hθ2_rew]
      have hlhs :
          θ1 + ω1' * ((trapOmega2 αR τ3 ωRMaxVal - ω1') / αR) +
            (1 / 2 : ℝ) * αR * ((trapOmega2 αR τ3 ωRMaxVal - ω1') / αR) ^ 2 =
          θ1 + (trapOmega2 αR τ3 ωRMaxVal ^ 2 - ω1' ^ 2) / (2 * αR) := by field_simp [hα_ne]; ring
      have hrhs :
          trapTheta1 αR τ1 + trapOmega1 αR τ1 *
              ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) +
            (1 / 2 : ℝ) * αR * ((trapOmega2 αR τ3 ωRMaxVal - trapOmega1 αR τ1) / αR) ^ 2 =
          θ1 + (trapOmega2 αR τ3 ωRMaxVal ^ 2 - ω1 ^ 2) / (2 * αR) := by
        dsimp [θ1, ω1]; field_simp [hα_ne]; ring
      rw [hlhs, hrhs, ← hshift_sq]; field_simp [hα_ne]; ring
    have hθ1_le_θ2 : θ1 ≤ trapTheta2 αR τ1 τ3 ωRMaxVal := by
      rw [trapTheta2_def]
      have : 0 ≤ ω1 * trapTau2 αR τ1 τ3 ωRMaxVal +
          (1 / 2 : ℝ) * αR * trapTau2 αR τ1 τ3 ωRMaxVal ^ 2 := by positivity
      linarith
    by_cases hmid : θe < θ1 + Δ
    · rw [modifiedTrapezoidalProfile_def]; dsimp only
      rw [ite_and_right_of_ge h1, trapezoidalProfileWithOmega1_def]
      dsimp only
      rw [ite_and_right_of_ge h1, hθ2'_eq,
        ite_eq_left_iff.mpr (fun h => (h ⟨h1, by linarith⟩).elim), ← seg2Omega_def,
        seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
      have hle_ω1 : Real.sqrt (ω1' ^ 2 + 2 * αR * (θe - θ1)) ≤ ω1 := by
        calc
          Real.sqrt (ω1' ^ 2 + 2 * αR * (θe - θ1)) ≤ Real.sqrt (ω1' ^ 2 + 2 * αR * Δ) :=
            Real.sqrt_le_sqrt (by nlinarith)
          _ = Real.sqrt (ω1 ^ 2) := by rw [hshift_sq]
          _ = ω1 := Real.sqrt_sq hω1.le
      exact le_trans hle_ω1 (trapezoidalProfilePos_ge_omega1 hα hτ1 hτ3 hτ2 h1)
    · push Not at hmid
      have hshift_eq :
          modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal θe =
            trapezoidalProfilePos αR τ1 τ3 ωRMaxVal (θe - Δ) := by
        rw [modifiedTrapezoidalProfile_def]; dsimp only
        rw [ite_and_right_of_ge h1,
          trapezoidalProfileWithOmega1_def, trapezoidalProfilePos_def,
          trapezoidalProfileWithOmega1_def]; dsimp only
        rw [ite_and_right_of_ge h1,
          ite_and_right_of_ge (by linarith : θ1 ≤ θe - Δ),
          hθ2'_eq, hθ2_rew]
        by_cases hc2 : θe < trapTheta2 αR τ1 τ3 ωRMaxVal + Δ
        · rw [ite_eq_left_iff.mpr (fun h => (h ⟨h1, hc2⟩).elim),
            ite_eq_left_iff.mpr (fun h => (h ⟨by linarith, by linarith⟩).elim),
            ← seg2Omega_def, ← seg2Omega_def,
            seg2Omega_seg2TauOfTheta (ne_of_gt hα), seg2Omega_seg2TauOfTheta (ne_of_gt hα)]
          congr 1; linarith
        · push Not at hc2
          have hc2' : trapTheta2 αR τ1 τ3 ωRMaxVal ≤ θe - Δ := by linarith
          rw [ite_and_right_of_ge hc2, ite_and_right_of_ge hc2']
          by_cases hc3 : θe < trapTheta3 αR τ1 τ3 ωRMaxVal + Δ
          · have hlt_l : θe < trapTheta2 αR τ1 τ3 ωRMaxVal + Δ +
                trapOmega2 αR τ3 ωRMaxVal * τ3 + 1 / 3 * αR * τ3 ^ 2 := by
              rw [trapTheta3_def] at hc3; linarith
            have hlt_r : θe - Δ < trapTheta2 αR τ1 τ3 ωRMaxVal +
                trapOmega2 αR τ3 ωRMaxVal * τ3 + 1 / 3 * αR * τ3 ^ 2 := by
              rw [trapTheta3_def] at hc3; linarith
            rw [ite_eq_left_iff.mpr (fun h => (h ⟨hc2, hlt_l⟩).elim),
              ite_eq_left_iff.mpr (fun h => (h ⟨by linarith, hlt_r⟩).elim)]
            have hq_eq :
                cubicQ αR τ3 (trapTheta2 αR τ1 τ3 ωRMaxVal + Δ + trapOmega2 αR τ3 ωRMaxVal * τ3 +
                  1 / 3 * αR * τ3 ^ 2) θe =
                cubicQ αR τ3 (trapTheta2 αR τ1 τ3 ωRMaxVal + trapOmega2 αR τ3 ωRMaxVal * τ3 +
                  1 / 3 * αR * τ3 ^ 2) (θe - Δ) := by rw [cubicQ_def, cubicQ_def]; ring
            rw [hq_eq]
          · push Not at hc3
            rw [trapTheta3_def] at hc3
            have hc3_l : trapTheta2 αR τ1 τ3 ωRMaxVal + Δ +
                trapOmega2 αR τ3 ωRMaxVal * τ3 + 1 / 3 * αR * τ3 ^ 2 ≤ θe := by linarith
            have hc3_r : trapTheta2 αR τ1 τ3 ωRMaxVal +
                trapOmega2 αR τ3 ωRMaxVal * τ3 + 1 / 3 * αR * τ3 ^ 2 ≤ θe - Δ := by linarith
            rw [ite_and_right_of_ge hc3_l, ite_and_right_of_ge hc3_r]
      rw [hshift_eq]
      exact trapezoidalProfilePos_mono_on_Ici hα hτ1 hτ3 hτ2 (by linarith) (by linarith)

/-- **Remark 6** (`AAStemplatev2_0_6.tex:385`): Along the linear first segment of the modified
trapezoidal profile (Eq. 35) starting from $0 < \theta_0 < \theta_1$, the closed-form trajectory
$\theta(t) = \theta_0 \exp(-\sqrt{\alpha_R / \theta_1}\,t)$ solves the ODE
$\dot{\theta} = -\omega_{R,\mathrm{mod}}(\theta)$ for all $t \ge 0$, remains strictly positive for
all $t \in \mathbb{R}$ (ruling out finite-time arrival), and converges exponentially to $0$ as
$t \to \infty$. -/
theorem remark_6_exponential_convergence {αR τ1 θ0 : ℝ}
    (hα : 0 < αR) (hτ1 : 0 < τ1) (hθ0 : 0 < θ0) (hθ0_lt : θ0 < trapTheta1 αR τ1)
    (τ3 ωRMaxVal : ℝ) :
    let θ := fun s => θ0 * Real.exp (-Real.sqrt (αR / trapTheta1 αR τ1) * s)
    (∀ t ≥ 0, HasDerivAt θ (-modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal (θ t)) t) ∧
      (∀ t, 0 < θ t) ∧
      Tendsto θ atTop (𝓝 0) := by
  intro θ
  have hθ1_pos : 0 < trapTheta1 αR τ1 := by rw [trapTheta1_def]; positivity
  have hk_pos : 0 < Real.sqrt (αR / trapTheta1 αR τ1) := Real.sqrt_pos.mpr (by positivity)
  have hpos : ∀ t, 0 < θ t := fun t => mul_pos hθ0 (Real.exp_pos _)
  refine ⟨?_, hpos, ?_⟩
  · intro t ht
    have hθ_lt : θ t < trapTheta1 αR τ1 := by
      have hexp_le : Real.exp (-Real.sqrt (αR / trapTheta1 αR τ1) * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hle : θ t ≤ θ0 := by dsimp [θ]; nlinarith
      exact lt_of_le_of_lt hle hθ0_lt
    have hprof : modifiedTrapezoidalProfile αR τ1 τ3 ωRMaxVal (θ t) =
        Real.sqrt (αR / trapTheta1 αR τ1) * θ t := by
      rw [modifiedTrapezoidalProfile_def]; dsimp only
      rw [ite_eq_left_iff.mpr (fun h => (h ⟨(hpos t).le, hθ_lt⟩).elim)]
    rw [hprof]
    have h1 : HasDerivAt (fun s : ℝ => -Real.sqrt (αR / trapTheta1 αR τ1) * s)
        (-Real.sqrt (αR / trapTheta1 αR τ1) * 1) t :=
      (hasDerivAt_id t).const_mul (-Real.sqrt (αR / trapTheta1 αR τ1))
    convert h1.exp.const_mul θ0 using 1
    dsimp [θ]; ring
  · have hlin : Tendsto (fun s : ℝ => -Real.sqrt (αR / trapTheta1 αR τ1) * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk_pos) tendsto_id
    have hexp : Tendsto (fun s : ℝ => Real.exp (-Real.sqrt (αR / trapTheta1 αR τ1) * s))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
    simpa [θ] using hexp.const_mul θ0

end Papers.arxiv_2408_09246
