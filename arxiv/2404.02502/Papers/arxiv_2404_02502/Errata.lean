module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Nonlinear integral
   extension of PID control with improved convergence of perturbed second-order dynamic
   systems", arXiv:2404.02502 (v3), https://arxiv.org/abs/2404.02502. Original paper copyright
   (c) 2025 Michael Ruderman, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02502.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Formalization Notes: Counterexamples and Sharp Repairs

This module formalizes concrete counterexamples and repaired statements for the mathematical
discrepancies identified in `ADJ_paper_ACCEPTED_for_Arxiv.tex`
(`arXiv:2404.02502v3`), together with verification of frequency-response peak monotonicity:

1. **Eigenvalue sign slip in Section 3.2 (eqs. (19)–(21))**:
   `erratum_negative_lambda_counterexample` shows that assuming $\lambda_1, \lambda_2 < 0$ in
   $a = 2\lambda_1 + \lambda_2$, $b = \lambda_1^2 + 2\lambda_1\lambda_2$,
   $\Omega = \lambda_1^2 \lambda_2$ produces negative gains $a, \Omega < 0$, an unstable closed-loop
   matrix (`pidMatrix (-4) 5 (-2)` has eigenvalue $1 > 0$), and an exponentially diverging unit-step
   disturbance response $y(t) \to +\infty$. `erratum_positive_lambda_repaired` proves the repaired
   statement for $\lambda_1, \lambda_2 > 0$: $a, b, \Omega > 0$, $\Omega < a b$, `pidMatrix a b Ω`
   is Hurwitz stable, and `stepPoleOutput lam₁ lam₂ t → 0` as $t \to \infty$ (with
   $\lambda_1 \neq \lambda_2$ giving the non-degenerate unit-step response).
2. **Signed frequency-response numerator and peak monotonicity in Section 3.2 (eq. (17))**:
   `erratum_signed_freq_modulus_counterexample` exhibits $\omega = -1 < 0$ where
   the true modulus $\|S_{\sigma y}(j\omega)\| = 1 > 0$ disagrees with the signed expression in
   eq. (17) ($-1 < 0$), and `erratum_abs_freq_modulus_repaired` establishes the identity with
   $|\omega|$ for all $\omega \in \mathbb{R}$. Moreover, `freqMagSq_resonant_strictMono` and
   `freqMagSq_peak_strictMono` verify that for $a, b > 0$, both the resonant gain at
   $\omega = \sqrt{\Omega / a}$ and the global peak $\sup_{\omega} |S_{\sigma y}(j\omega)|$
   strictly increase with $\Omega \in (0, a b)$.
3. **Actuator-extended loop transfer function denominator in Section 3.4 (eq. (24))**:
   `erratum_actuator_tf_counterexample` shows that inserting actuator dynamics
   $F(s)$ into the forward path yields $H(s) = F(s) / (s^3 + F(s)(a s^2 + b s + c))$ rather than
   $F(s) / (s^3 + a s^2 + b s + c)$, giving DC gain $1/c$ instead of $F(0)/c$
   (`erratum_actuator_tf_repaired`).
-/

public section

namespace Papers.arxiv_2404_02502

open Filter Matrix Polynomial Topology

/-! ### 1. Eigenvalue Sign Discrepancy in Pole Placement (Section 3.2, eqs. (3.2.6)–(3.2.8)) -/

section PolePlacementErratum

/-- Closed-form unit-step disturbance response $y(t)$ of eq. (3.2.7) corresponding to poles at
$-\lambda_1$ (multiplicity $2$) and $-\lambda_2$ (multiplicity $1$). -/
noncomputable def stepPoleOutput (lam₁ lam₂ t : ℝ) : ℝ :=
  (lam₁ - lam₂)⁻¹ ^ 2 *
    (Real.exp (-lam₂ * t) - (1 - (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t))

/-- Definitional expansion of `stepPoleOutput`. -/
@[simp]
theorem stepPoleOutput_def (lam₁ lam₂ t : ℝ) :
    stepPoleOutput lam₁ lam₂ t =
      (lam₁ - lam₂)⁻¹ ^ 2 *
        (Real.exp (-lam₂ * t) - (1 - (lam₂ - lam₁) * t) * Real.exp (-lam₁ * t)) := by
  delta stepPoleOutput; rfl

/-- **Counterexample to $\lambda_1, \lambda_2 < 0$ in Section 3.2 (line 572,
eqs. (3.2.6)–(3.2.8))**: taking $\lambda_1 = -1 < 0$ and $\lambda_2 = -2 < 0$ yields
$a = -4 < 0$, $b = 5$, and $\Omega = -2 < 0$, violating $a, \Omega > 0$; `pidMatrix (-4) 5 (-2)`
fails Hurwitz stability (having real eigenvalue $1 > 0$), and $y(t)$ grows without bound
($y(1) > 1$ and $y(t) \to +\infty$ as $t \to \infty$). -/
theorem erratum_negative_lambda_counterexample :
    let lam₁ : ℝ := -1
    let lam₂ : ℝ := -2
    let a : ℝ := 2 * lam₁ + lam₂
    let b : ℝ := lam₁ ^ 2 + 2 * lam₁ * lam₂
    let Ω : ℝ := lam₁ ^ 2 * lam₂
    a < 0 ∧ Ω < 0 ∧ ¬ (pidMatrix a b Ω).IsHurwitzStable ∧
      1 < stepPoleOutput lam₁ lam₂ 1 ∧
      Tendsto (stepPoleOutput lam₁ lam₂) atTop atTop := by
  dsimp only
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro hhurw
    have hroot : aeval (1 : ℂ) (pidMatrix (2 * -1 + -2) ((-1) ^ 2 + 2 * -1 * -2)
        ((-1) ^ 2 * -2)).charpoly = 0 := by
      rw [charpoly_pidMatrix]
      simp only [map_add, map_mul, map_pow, aeval_X, aeval_C]
      norm_num
    have hre := Matrix.isHurwitzStable_iff.mp hhurw (1 : ℂ) hroot
    simp only [Complex.one_re] at hre
    linarith
  · have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hexp_half : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]
      norm_num
    have hexp_quarter : Real.exp (1 / 2) = Real.exp (1 / 4) * Real.exp (1 / 4) := by
      rw [← Real.exp_add]
      norm_num
    have hq : (5 / 4 : ℝ) ≤ Real.exp (1 / 4) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h2 : (25 / 16 : ℝ) ≤ Real.exp (1 / 2) := by nlinarith
    have he : (625 / 256 : ℝ) ≤ Real.exp 1 := by nlinarith
    have hval : stepPoleOutput (-1) (-2) 1 = Real.exp 1 * Real.exp 1 - 2 * Real.exp 1 := by
      simp only [stepPoleOutput_def]
      rw [← hexp2]
      ring_nf
    rw [hval]
    nlinarith
  · have hmono : ∀ᶠ t : ℝ in atTop, Real.exp t ≤ stepPoleOutput (-1) (-2) t := by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
      have hhalf : t / 2 + 1 ≤ Real.exp (t / 2) := Real.add_one_le_exp (t / 2)
      have hexpt : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
        rw [← Real.exp_add]
        ring_nf
      have hexp2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by
        rw [← Real.exp_add]
        ring_nf
      have hquad : 1 ≤ Real.exp t - (1 + t) := by
        nlinarith [sq_nonneg (t - 2)]
      have hmul : Real.exp t * 1 ≤ Real.exp t * (Real.exp t - (1 + t)) :=
        mul_le_mul_of_nonneg_left hquad (Real.exp_pos t).le
      have hneg2 : (- -2 : ℝ) * t = 2 * t := by ring
      have hneg1 : (- -1 : ℝ) * t = t := by ring
      have heq : stepPoleOutput (-1) (-2) t = Real.exp t * (Real.exp t - (1 + t)) := by
        simp only [stepPoleOutput_def, hneg2, hneg1]
        rw [hexp2t]
        ring
      linarith
    exact tendsto_atTop_mono' atTop hmono Real.tendsto_exp_atTop

/-- **Repaired pole-placement criterion for eqs. (19)–(21)**: when $\lambda_1, \lambda_2 > 0$,
the poles $-\lambda_1, -\lambda_2$ lie in the open left half-plane, the gains
$a = 2\lambda_1 + \lambda_2$, $b = \lambda_1^2 + 2\lambda_1\lambda_2$,
$\Omega = \lambda_1^2\lambda_2$ satisfy $a, b, \Omega > 0$ and $\Omega < a b$, `pidMatrix a b Ω`
is Hurwitz stable, and `stepPoleOutput lam₁ lam₂ t → 0` as $t \to \infty$.
(Note: for the non-degenerate case $\lambda_1 \neq \lambda_2$, `stepPoleOutput lam₁ lam₂` is the
actual unit-step transient response of eq. (20); when $\lambda_1 = \lambda_2$, `stepPoleOutput`
evaluates to $0$ via $(0 : \mathbb{R})^{-1} = 0$.) -/
theorem erratum_positive_lambda_repaired {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    let a : ℝ := 2 * lam₁ + lam₂
    let b : ℝ := lam₁ ^ 2 + 2 * lam₁ * lam₂
    let Ω : ℝ := lam₁ ^ 2 * lam₂
    0 < a ∧ 0 < b ∧ 0 < Ω ∧ Ω < a * b ∧ (pidMatrix a b Ω).IsHurwitzStable ∧
      Tendsto (stepPoleOutput lam₁ lam₂) atTop (𝓝 0) := by
  dsimp only
  have ha : 0 < 2 * lam₁ + lam₂ := by positivity
  have hb : 0 < lam₁ ^ 2 + 2 * lam₁ * lam₂ := by positivity
  have hΩ : 0 < lam₁ ^ 2 * lam₂ := by positivity
  have habΩ : lam₁ ^ 2 * lam₂ < (2 * lam₁ + lam₂) * (lam₁ ^ 2 + 2 * lam₁ * lam₂) := by
    nlinarith [sq_pos_of_pos h₁, sq_pos_of_pos h₂, mul_pos h₁ h₂]
  refine ⟨ha, hb, hΩ, habΩ, (isHurwitzStable_pidMatrix_iff ha hb hΩ).mpr habΩ, ?_⟩
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-lam₂ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -lam₂ * t) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop h₂ tendsto_id) using 1
      ext t; dsimp; ring
    exact Real.tendsto_exp_atBot.comp hlin
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-lam₁ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -lam₁ * t) atTop atBot := by
      convert tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop h₁ tendsto_id) using 1
      ext t; dsimp; ring
    exact Real.tendsto_exp_atBot.comp hlin
  have htexp1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-lam₁ * t)) atTop (𝓝 0) := by
    have hhalf_pos : 0 < lam₁ / 2 := half_pos h₁
    have hupper : Tendsto (fun t : ℝ ↦ (2 / lam₁) * Real.exp (-(lam₁ / 2) * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(lam₁ / 2) * t) atTop atBot := by
        convert tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hhalf_pos tendsto_id) using 1
        ext t; dsimp; ring
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (2 / lam₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonneg ht (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hbound : (lam₁ / 2) * t ≤ Real.exp ((lam₁ / 2) * t) := by
        linarith [Real.add_one_le_exp ((lam₁ / 2) * t)]
      have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (-lam₁ * t)).le
      have hexp_prod : Real.exp ((lam₁ / 2) * t) * Real.exp (-lam₁ * t) =
          Real.exp (-(lam₁ / 2) * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_prod] at hmul
      have hscale := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / lam₁)
      have hcancel : (2 / lam₁) * ((lam₁ / 2) * t * Real.exp (-lam₁ * t)) =
          t * Real.exp (-lam₁ * t) := by
        field_simp [h₁.ne']
      linarith
  have hcomb : Tendsto (fun t : ℝ ↦ (lam₁ - lam₂)⁻¹ ^ 2 *
      (Real.exp (-lam₂ * t) - (Real.exp (-lam₁ * t) -
        (lam₂ - lam₁) * (t * Real.exp (-lam₁ * t))))) atTop (𝓝 0) := by
    have h0 := (hexp2.sub (hexp1.sub (htexp1.const_mul (lam₂ - lam₁)))).const_mul
      ((lam₁ - lam₂)⁻¹ ^ 2)
    simpa only [mul_zero, sub_zero] using h0
  refine hcomb.congr fun t ↦ ?_
  simp only [stepPoleOutput_def]
  ring

end PolePlacementErratum

/-! ### 2. Frequency-Response Modulus Sign and Peak Monotonicity (Section 3.2, eq. (3.2.4)) -/

section FrequencyResponseErratum

/-- **Counterexample to the signed numerator in eq. (3.2.4) (line 531)**: at $\omega = -1 < 0$ with
$a = 1, b = 2, \Omega = 1$, the true modulus $\|S_{\sigma y}(j\omega)\|$ equals $1 > 0$, whereas
the signed right-hand side of eq. (3.2.4) evaluates to $-1 < 0$. -/
theorem erratum_signed_freq_modulus_counterexample :
    let a : ℝ := 1
    let b : ℝ := 2
    let Ω : ℝ := 1
    let ω : ℝ := -1
    0 < a ∧ 0 < b ∧ Ω < a * b ∧ ω < 0 ∧
      ‖(Complex.I * (ω : ℂ)) / ((Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
        (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ))‖ = 1 ∧
      ω / Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) = -1 := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hnum : Complex.I * ((-1 : ℝ) : ℂ) = -Complex.I := by push_cast; ring
    have hden : (Complex.I * ((-1 : ℝ) : ℂ)) ^ 3 +
        ((1 : ℝ) : ℂ) * (Complex.I * ((-1 : ℝ) : ℂ)) ^ 2 +
        ((2 : ℝ) : ℂ) * (Complex.I * ((-1 : ℝ) : ℂ)) + ((1 : ℝ) : ℂ) = -Complex.I := by
      rw [hnum]
      calc (-Complex.I) ^ 3 + ((1 : ℝ) : ℂ) * (-Complex.I) ^ 2 +
            ((2 : ℝ) : ℂ) * (-Complex.I) + ((1 : ℝ) : ℂ)
          = -(Complex.I ^ 2 * Complex.I) + Complex.I ^ 2 - 2 * Complex.I + 1 := by push_cast; ring
        _ = -((-1 : ℂ) * Complex.I) + (-1 : ℂ) - 2 * Complex.I + 1 := by rw [Complex.I_sq]
        _ = -Complex.I := by ring
    rw [hden, hnum, div_self (neg_ne_zero.mpr Complex.I_ne_zero), norm_one]
  · norm_num

/-- **Repaired frequency-response modulus identity for eq. (3.2.4)**: replacing $\omega$ by
$|\omega|$ in the numerator yields the exact modulus $\|S_{\sigma y}(j\omega)\|$ for all
$\omega \in \mathbb{R}$. -/
theorem erratum_abs_freq_modulus_repaired (a b Ω ω : ℝ) :
    ‖(Complex.I * (ω : ℂ)) / ((Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
      (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ))‖ =
      |ω| / Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) := by
  set D : ℂ := (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
    (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ)
  have hD : D = (((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ)) := by
    dsimp only [D]
    calc (Complex.I * (ω : ℂ)) ^ 3 + (a : ℂ) * (Complex.I * (ω : ℂ)) ^ 2 +
          (b : ℂ) * (Complex.I * (ω : ℂ)) + (Ω : ℂ)
        = (Complex.I ^ 2) * Complex.I * (ω : ℂ) ^ 3 + (a : ℂ) * ((Complex.I ^ 2) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (Ω : ℂ) := by ring
      _ = (-1 : ℂ) * Complex.I * (ω : ℂ) ^ 3 + (a : ℂ) * ((-1 : ℂ) * (ω : ℂ) ^ 2) +
            (b : ℂ) * Complex.I * (ω : ℂ) + (Ω : ℂ) := by rw [Complex.I_sq]
      _ = (((Ω - a * ω ^ 2 : ℝ) : ℂ) + Complex.I * ((b * ω - ω ^ 3 : ℝ) : ℂ)) := by
          push_cast; ring
  have hre : D.re = Ω - a * ω ^ 2 := by
    rw [hD, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : D.im = b * ω - ω ^ 3 := by
    rw [hD, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnonneg : 0 ≤ (b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2 := by positivity
  have hnormD : ‖D‖ = Real.sqrt ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) := by
    symm
    rw [Real.sqrt_eq_iff_mul_self_eq hnonneg (norm_nonneg D), ← sq,
      Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, hnormD]

/-- Squared magnitude $|S_{\sigma y}(j\omega)|^2$ of the perturbation-to-output transfer
function in eq. (3.2.4). -/
noncomputable def freqMagSq (a b Ω ω : ℝ) : ℝ :=
  ω ^ 2 / ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2)

/-- Definitional expansion of `freqMagSq`. -/
@[simp]
theorem freqMagSq_def (a b Ω ω : ℝ) :
    freqMagSq a b Ω ω = ω ^ 2 / ((b * ω - ω ^ 3) ^ 2 + (Ω - a * ω ^ 2) ^ 2) := by
  delta freqMagSq; rfl

private lemma freqMagSq_at_sqrt_div {a b Ω : ℝ} (ha : 0 < a) (hΩ : 0 < Ω)
    (hΩab : Ω < a * b) :
    freqMagSq a b Ω (Real.sqrt (Ω / a)) = 1 / (b - Ω / a) ^ 2 := by
  have hu_pos : 0 < Ω / a := div_pos hΩ ha
  have hu_sq : Real.sqrt (Ω / a) ^ 2 = Ω / a := Real.sq_sqrt hu_pos.le
  have hbu_pos : 0 < b - Ω / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  have hcube : Real.sqrt (Ω / a) ^ 3 = (Ω / a) * Real.sqrt (Ω / a) := by
    calc Real.sqrt (Ω / a) ^ 3 = Real.sqrt (Ω / a) ^ 2 * Real.sqrt (Ω / a) := by ring
      _ = (Ω / a) * Real.sqrt (Ω / a) := by rw [hu_sq]
  have h1 : (b * Real.sqrt (Ω / a) - (Ω / a) * Real.sqrt (Ω / a)) ^ 2 =
      (Ω / a) * (b - Ω / a) ^ 2 := by
    calc (b * Real.sqrt (Ω / a) - (Ω / a) * Real.sqrt (Ω / a)) ^ 2
        = Real.sqrt (Ω / a) ^ 2 * (b - Ω / a) ^ 2 := by ring
      _ = (Ω / a) * (b - Ω / a) ^ 2 := by rw [hu_sq]
  have h2 : Ω - a * (Ω / a) = 0 := by field_simp [ha.ne']; ring
  simp only [freqMagSq_def, hcube, hu_sq, h1, h2]
  field_simp [hu_pos.ne', hbu_pos.ne']
  ring

/-- For $a > 0$, the squared response magnitude at the resonant frequency
$\omega = \sqrt{\Omega / a}$ strictly increases with $\Omega \in (0, a b)$. -/
theorem freqMagSq_resonant_strictMono {a b Ω₁ Ω₂ : ℝ} (ha : 0 < a)
    (hΩ₁ : 0 < Ω₁) (hΩ₁₂ : Ω₁ < Ω₂) (hΩ₂ : Ω₂ < a * b) :
    freqMagSq a b Ω₁ (Real.sqrt (Ω₁ / a)) < freqMagSq a b Ω₂ (Real.sqrt (Ω₂ / a)) := by
  rw [freqMagSq_at_sqrt_div ha hΩ₁ (hΩ₁₂.trans hΩ₂),
    freqMagSq_at_sqrt_div ha (hΩ₁.trans hΩ₁₂) hΩ₂]
  have h1 : 0 < b - Ω₂ / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  have h2 : b - Ω₂ / a < b - Ω₁ / a :=
    sub_lt_sub_left (div_lt_div_of_pos_right hΩ₁₂ ha) b
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos h1) (sq_lt_sq.mpr (by
    rw [abs_of_pos h1, abs_of_pos (h1.trans h2)]; exact h2))

private lemma freqMagSq_denom_pos {a b Ω u : ℝ} (ha : 0 < a) (hΩab : Ω < a * b)
    (hu : 0 < u) :
    0 < u * (b - u) ^ 2 + (Ω - a * u) ^ 2 := by
  have hnonneg : 0 ≤ u * (b - u) ^ 2 + (Ω - a * u) ^ 2 := by positivity
  refine lt_of_le_of_ne hnonneg (Ne.symm fun hzero ↦ ?_)
  have h1 : u * (b - u) ^ 2 = 0 := by nlinarith [sq_nonneg (b - u), sq_nonneg (Ω - a * u)]
  have h2 : (Ω - a * u) ^ 2 = 0 := by nlinarith [sq_nonneg (b - u), sq_nonneg (Ω - a * u)]
  have hbu_eq : u = b := by
    rcases mul_eq_zero.mp h1 with h0 | hsq0
    · linarith
    · linarith [sq_eq_zero_iff.mp hsq0]
  have hΩ_eq : Ω = a * u := by linarith [sq_eq_zero_iff.mp h2]
  nlinarith

/-- **Peak monotonicity of $|S_{\sigma y}(j\omega)|$ on $(0, a b)$ (lines 535–538)**: for any
$a > 0$ and $0 < \Omega_1 < \Omega_2 < a b$, every frequency value $|S_{\sigma y}(j\omega_1)|^2$
at $\Omega_1$ is strictly exceeded by some frequency value at $\Omega_2$. -/
theorem freqMagSq_peak_strictMono {a b Ω₁ Ω₂ : ℝ} (ha : 0 < a)
    (hΩ₁ : 0 < Ω₁) (hΩ₁₂ : Ω₁ < Ω₂) (hΩ₂ : Ω₂ < a * b) (ω₁ : ℝ) :
    ∃ ω₂ : ℝ, freqMagSq a b Ω₁ ω₁ < freqMagSq a b Ω₂ ω₂ := by
  have hΩ₂_pos : 0 < Ω₂ := hΩ₁.trans hΩ₁₂
  have hres₂ := freqMagSq_at_sqrt_div ha hΩ₂_pos hΩ₂
  have hbu₂ : 0 < b - Ω₂ / a := sub_pos.mpr ((div_lt_iff₀ ha).mpr (by linarith))
  by_cases hω₁ : ω₁ = 0
  · refine ⟨Real.sqrt (Ω₂ / a), ?_⟩
    rw [hω₁, hres₂]
    simp only [freqMagSq_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · set u₁ : ℝ := ω₁ ^ 2
    have hu₁_pos : 0 < u₁ := sq_pos_of_ne_zero hω₁
    have hden₁ : (b * ω₁ - ω₁ ^ 3) ^ 2 + (Ω₁ - a * ω₁ ^ 2) ^ 2 =
        u₁ * (b - u₁) ^ 2 + (Ω₁ - a * u₁) ^ 2 := by
      dsimp only [u₁]; ring
    by_cases hcase : Ω₁ < a * u₁ ∧ Ω₂ ≤ a * u₁
    · refine ⟨ω₁, ?_⟩
      have hden₂ : (b * ω₁ - ω₁ ^ 3) ^ 2 + (Ω₂ - a * ω₁ ^ 2) ^ 2 =
          u₁ * (b - u₁) ^ 2 + (Ω₂ - a * u₁) ^ 2 := by
        dsimp only [u₁]; ring
      simp only [freqMagSq_def, hden₁, hden₂]
      change u₁ / (u₁ * (b - u₁) ^ 2 + (Ω₁ - a * u₁) ^ 2) <
        u₁ / (u₁ * (b - u₁) ^ 2 + (Ω₂ - a * u₁) ^ 2)
      have hsq : (Ω₂ - a * u₁) ^ 2 < (Ω₁ - a * u₁) ^ 2 := by nlinarith
      have hpos₂ := freqMagSq_denom_pos ha hΩ₂ hu₁_pos
      exact div_lt_div_of_pos_left hu₁_pos hpos₂ (by linarith)
    · refine ⟨Real.sqrt (Ω₂ / a), ?_⟩
      rw [hres₂]
      have hu₁_lt_u₂ : u₁ < Ω₂ / a := by
        by_cases h1 : a * u₁ ≤ Ω₁
        · exact lt_of_le_of_lt ((le_div_iff₀ ha).mpr (by linarith))
            (div_lt_div_of_pos_right hΩ₁₂ ha)
        · push Not at h1
          have h2 : a * u₁ < Ω₂ := by
            by_contra hle; push Not at hle; exact hcase ⟨h1, hle⟩
          exact (lt_div_iff₀ ha).mpr (by linarith)
      have hbu₁ : b - Ω₂ / a < b - u₁ := sub_lt_sub_left hu₁_lt_u₂ b
      have hsq : (b - Ω₂ / a) ^ 2 < (b - u₁) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_pos hbu₂, abs_of_pos (hbu₂.trans hbu₁)]; exact hbu₁)
      simp only [freqMagSq_def, hden₁]
      change u₁ / (u₁ * (b - u₁) ^ 2 + (Ω₁ - a * u₁) ^ 2) < 1 / (b - Ω₂ / a) ^ 2
      have hpos₁ := freqMagSq_denom_pos ha (hΩ₁₂.trans hΩ₂) hu₁_pos
      rw [div_lt_div_iff₀ hpos₁ (sq_pos_of_pos hbu₂), one_mul]
      nlinarith [sq_nonneg (Ω₁ - a * u₁)]

end FrequencyResponseErratum

/-! ### 3. Actuator-Extended Loop Transfer Function Denominator (Section 3.3, eq. (3.3.3)) -/

section ActuatorExtensionErratum

/-- True actuator-extended SISO loop transfer function
$H_{\mathrm{true}}(s) = \frac{F(s)}{s^3 + F(s)(a s^2 + b s + c)}$ from nonlinear feedback
$u_{\mathrm{nl}}$ to integral output $z = \int y\,dt$ for plant $G(s) = s^{-2}$, linear PID
controller $C(s) = (a s^2 + b s + c)/s$, and actuator dynamics $F(s)$ (Section 3.3,
eqs. (3.3.1)–(3.3.2)). -/
noncomputable def actuatorLoopTransferFun (F : ℂ → ℂ) (a b c : ℝ) (s : ℂ) : ℂ :=
  F s / (s ^ 3 + F s * ((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)))

/-- Derivation of `actuatorLoopTransferFun` from the feedback interconnection
$H_{\mathrm{true}}(s) = \frac{1}{s} \cdot \frac{G(s) F(s)}{1 + C(s) G(s) F(s)}$ for $s \neq 0$. -/
theorem actuatorLoopTransferFun_eq_feedback (F : ℂ → ℂ) (a b c : ℝ) {s : ℂ} (hs : s ≠ 0) :
    (1 / s) * (((1 / s ^ 2) * F s) /
      (1 + (((a : ℂ) * s ^ 2 + (b : ℂ) * s + (c : ℂ)) / s) * ((1 / s ^ 2) * F s))) =
      actuatorLoopTransferFun F a b c s := by
  dsimp only [actuatorLoopTransferFun]
  field_simp [hs]

/-- **Counterexample to eq. (3.3.3) (Section 3.3, line 687)**: for the first-order actuator
$F(s) = 2 / (s + 1)$ and PID gains $a = b = c = 1$, at $s = 0$ the true loop transfer function
evaluates to $1$, whereas eq. (3.3.3) ($F(s)/(s^3 + a s^2 + b s + c)$) evaluates to $2 \neq 1$. -/
theorem erratum_actuator_tf_counterexample :
    let F : ℂ → ℂ := fun s ↦ 2 / (s + 1)
    actuatorLoopTransferFun F 1 1 1 0 = 1 ∧
      F 0 / ((0 : ℂ) ^ 3 + (1 : ℂ) * (0 : ℂ) ^ 2 + (1 : ℂ) * (0 : ℂ) + (1 : ℂ)) = 2 := by
  dsimp only [actuatorLoopTransferFun]
  norm_num

/-- **Repaired DC gain of the actuator-extended loop transfer function**: whenever $F(0) \neq 0$
and $c \neq 0$, $H_{\mathrm{true}}(0) = 1 / c$ (whereas eq. (3.3.3) gives $F(0) / c$). -/
theorem erratum_actuator_tf_repaired {F : ℂ → ℂ} (hF : F 0 ≠ 0) (a b : ℝ) {c : ℝ} (hc : c ≠ 0) :
    actuatorLoopTransferFun F a b c 0 = 1 / (c : ℂ) := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  dsimp only [actuatorLoopTransferFun]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  field_simp [hF, hcC]

end ActuatorExtensionErratum

end Papers.arxiv_2404_02502
