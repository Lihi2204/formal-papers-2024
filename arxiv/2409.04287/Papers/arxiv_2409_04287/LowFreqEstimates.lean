module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Duong, Tuan Anh Dao, "Sharp
   higher-order $L^2$-asymptotic expansion of solutions to \sigma-evolution equations with
   different damping types", arXiv:2409.04287, https://arxiv.org/abs/2409.04287. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04287.FaaDiBruno

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Low-Frequency Partial Derivative Estimates and Origin Scaling Identities

This module establishes the low-frequency mixed partial derivative bounds on $[0, 1]^2$ for
$r \in (0, \varepsilon^*]$ and the exact polynomial-exponential evaluations at $(a, b) = (0, 0)$
for all $r > 0$ for the auxiliary quantities $\Gamma_1, \Gamma_2$, characteristic roots
$\lambda_1^0, \lambda_2^0$, inverse discriminant $G^{-1}$, and fundamental solution Fourier
multipliers $\widehat{K_0^1}, \widehat{K_0^2}, \widehat{K_1^1}, \widehat{K_1^2}$.

## Main declarations

* `contDiffOn_kernelHat01`..`contDiffOn_kernelHat12`: $C^\infty$ regularity on $(-1/8, 9/8)^2$
  for $r \in (0, \varepsilon^*]$.
* `lemma2_2_gamma1_bound`, `lemma2_2_gamma1_zero`, `lemma2_2_gamma2_bound`,
  `lemma2_2_gamma2_zero`: bounds and origin evaluations for $\Gamma_1^\alpha, \Gamma_2$.
* `lemma2_3_charRoot1_bound`..`lemma2_3_exp_charRoot2_zero_pos`,
  `lemma2_3_zero_zero_errata_counterexample`: bounds and $(0, 0)$ counterexample.
* `lemma2_4_bound`, `lemma2_4_zero`, `discSqrt_inv_partial_k0_zero`,
  `discSqrt_inv_partial_0k_zero_ne_zero`: bounds and origin/axis derivatives of $G^{-1}$.
* `prop2_1_kernelHat01_bound`..`prop2_1_kernelHat12_zero`, `prop2_1_kernelHat11_zero_k0`,
  `prop2_1_kernelHat11_zero_0k`, `prop2_1_kernelHat11_zero_diag`: Proposition 2.1 estimates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 3.2
(`Lemma2.2`, `lemma2.3`, `lemma2.4`, `pro2.1`), formalized under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the `h = 0` summation index at `(j, m) = (0, 0)` in
`Re2.3.2` and `Re2.3.4`, witnessed by `lemma2_3_zero_zero_errata_counterexample`.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open Finset

/-! ### Low-Frequency Box Bounds, Smoothness, and Homogeneous Origin Scaling -/

private abbrev lowBox : Set (ℝ × ℝ) :=
  Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8) ×ˢ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)

private lemma lowBox_neg_div :
    lowBox = Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) := by
  simp only [lowBox, neg_div]

private lemma contDiffAt_inv_of_ne {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hne : f x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ (f y)⁻¹) x := by
  simpa only [Real.rpow_neg_one] using hf.rpow_const_of_ne (p := (-1 : ℝ)) hne

private lemma contDiffOn_inv_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f s) (hne : ∀ x ∈ s, f x ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ (f x)⁻¹) s := by
  simpa only [Real.rpow_neg_one] using hf.rpow_const_of_ne (p := (-1 : ℝ)) hne

private lemma low_rpow_bounds {σ σ₁ σ₂ r : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    0 < r ^ (2 * (σ₂ - σ₁)) ∧ r ^ (2 * (σ₂ - σ₁)) ≤ 1 ∧
      0 < r ^ (2 * (σ - 2 * σ₁)) ∧ 4 * r ^ (2 * (σ - 2 * σ₁)) ≤ 1 / 2 :=
  ⟨Real.rpow_pos_of_pos hr.1 _, Real.rpow_le_one hr.1.le (hr.2.trans (epsStar_le_one σ σ₁ σ₂))
    (by linarith), Real.rpow_pos_of_pos hr.1 _, by
    have := Real.rpow_le_rpow hr.1.le hr.2 (by linarith : 0 ≤ 2 * (σ - 2 * σ₁))
    linarith [four_mul_epsStar_rpow_low_le (σ₁ := σ₁) (σ₂ := σ₂) hσ₁']⟩

private lemma gamma1_box_bounds {σ σ₁ σ₂ r a : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) (ha : a ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 + 1 / 8)) :
    7 / 8 < 1 + a * r ^ (2 * (σ₂ - σ₁)) ∧ 0 < gamma1 σ₁ σ₂ r a ∧ gamma1 σ₁ σ₂ r a < 8 / 7 := by
  obtain ⟨_, hu_le, -, -⟩ := low_rpow_bounds hσ₁' hσ₂ hr
  have hden : 7 / 8 < 1 + a * r ^ (2 * (σ₂ - σ₁)) := by by_cases ha0 : 0 ≤ a <;> nlinarith [ha.1]
  rw [gamma1_def]
  exact ⟨hden, by positivity, (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)⟩

private lemma gamma2_radicand_pos_on_box {σ σ₁ σ₂ r : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) {p : ℝ × ℝ} (hp : p ∈ lowBox) :
    1 / 4 < 1 - 4 * p.2 * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r p.1) ^ 2 := by
  obtain ⟨-, -, hv_pos, hv4⟩ := low_rpow_bounds hσ₁' hσ₂ hr
  obtain ⟨-, hg1_pos, hg1_lt⟩ := gamma1_box_bounds hσ₁' hσ₂ hr hp.1
  rcases le_or_gt 0 p.2 with hb0 | hb0
  · have h1 := mul_le_mul (show p.2 ≤ 9 / 8 by linarith [hp.2.2]) hv4
      (by positivity) (by norm_num)
    have := mul_le_mul h1 (show (gamma1 σ₁ σ₂ r p.1) ^ 2 ≤ 64 / 49 by nlinarith)
      (by positivity) (by norm_num); linarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      hv_pos.le) (sq_nonneg (gamma1 σ₁ σ₂ r p.1))]

private lemma gamma_unit_bounds {σ σ₁ σ₂ r a b : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 ≤ gamma1 σ₁ σ₂ r a ∧ gamma1 σ₁ σ₂ r a ≤ 1) ∧
      (1 / 2 ≤ gamma2 σ σ₁ σ₂ r a b ∧ gamma2 σ σ₁ σ₂ r a b ≤ 1) ∧
      charRoot1 σ σ₁ σ₂ r a b ≤ -(1 / 2) * r ^ (2 * (σ - σ₁)) ∧
      charRoot2 σ σ₁ σ₂ r a b ≤ -(1 / 2) * r ^ (2 * σ₁) := by
  obtain ⟨_, hu_le, hv_pos, hv4⟩ := low_rpow_bounds hσ₁' hσ₂ hr
  have hden_lo : 1 ≤ 1 + a * r ^ (2 * (σ₂ - σ₁)) := by nlinarith [ha.1]
  have hg1 : 1 / 2 ≤ gamma1 σ₁ σ₂ r a ∧ gamma1 σ₁ σ₂ r a ≤ 1 := ⟨by
      rw [gamma1_def, le_inv_comm₀ (by norm_num) (by linarith)]; nlinarith [ha.2],
    by rw [gamma1_def]; exact inv_le_one_of_one_le₀ hden_lo⟩
  have hrad_lo : 1 / 2 ≤ 1 - 4 * b * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r a) ^ 2 := by
    have := mul_le_mul (mul_le_mul hb.2 hv4 (by positivity) zero_le_one)
      (by nlinarith [hg1.1, hg1.2] : (gamma1 σ₁ σ₂ r a) ^ 2 ≤ 1) (sq_nonneg _) (by norm_num)
    linarith
  have hg2 : 1 / 2 ≤ gamma2 σ σ₁ σ₂ r a b ∧ gamma2 σ σ₁ σ₂ r a b ≤ 1 := ⟨by
      rw [gamma2_def, Real.le_sqrt (by norm_num) (by linarith)]; linarith, by
      rw [gamma2_def, Real.sqrt_le_one]; have := hb.1
      linarith [show 0 ≤ 4 * b * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r a) ^ 2 by positivity]⟩
  have : 1 / 2 ≤ (1 + gamma2 σ σ₁ σ₂ r a b)⁻¹ :=
    (le_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
  have : 1 / 4 ≤ gamma1 σ₁ σ₂ r a * (1 + gamma2 σ σ₁ σ₂ r a b)⁻¹ := by nlinarith
  have : 1 ≤ (1 + a * r ^ (2 * (σ₂ - σ₁))) * (1 + gamma2 σ σ₁ σ₂ r a b) := by nlinarith
  exact ⟨hg1, hg2, by rw [charRoot1_def]; nlinarith [Real.rpow_nonneg hr.1.le (2 * (σ - σ₁))],
    by rw [charRoot2_def]; nlinarith [Real.rpow_nonneg hr.1.le (2 * σ₁)]⟩

private lemma contDiffOn_gamma1_fst {σ σ₁ σ₂ r : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ gamma1 σ₁ σ₂ r p.1) lowBox :=
  (funext fun p ↦ gamma1_def σ₁ σ₂ r p.1 : (fun p : ℝ × ℝ ↦ gamma1 σ₁ σ₂ r p.1) = _) ▸
    contDiffOn_inv_of_ne (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const))
      fun p hp ↦ by linarith [(gamma1_box_bounds hσ₁' hσ₂ hr hp.1).1]

private lemma contDiffOn_gamma2 {σ σ₁ σ₂ r : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (gamma2 σ σ₁ σ₂ r)) lowBox :=
  (funext fun p ↦ gamma2_def σ σ₁ σ₂ r p.1 p.2 : Function.uncurry (gamma2 σ σ₁ σ₂ r) = _) ▸
    (contDiffOn_const.sub (((contDiffOn_const.mul contDiffOn_snd).mul contDiffOn_const).mul
      ((contDiffOn_gamma1_fst hσ₁' hσ₂ hr).pow 2))).sqrt fun p hp ↦
        ne_of_gt (lt_trans (by norm_num) (gamma2_radicand_pos_on_box hσ₁' hσ₂ hr hp))

private lemma contDiffOn_one_add_gamma2_inv {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (1 + gamma2 σ σ₁ σ₂ r p.1 p.2)⁻¹) lowBox :=
  contDiffOn_inv_of_ne (contDiffOn_const.add (contDiffOn_gamma2 hσ₁' hσ₂ hr)) fun p _ ↦ by
    rw [gamma2_def]; linarith [Real.sqrt_nonneg
      (1 - 4 * p.2 * r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r p.1) ^ 2)]

private lemma contDiffOn_charRoot1 {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (charRoot1 σ σ₁ σ₂ r)) lowBox :=
  (funext fun p ↦ charRoot1_def σ σ₁ σ₂ r p.1 p.2 : Function.uncurry (charRoot1 σ σ₁ σ₂ r) = _) ▸
    (contDiffOn_const.mul (contDiffOn_gamma1_fst hσ₁' hσ₂ hr)).mul
      (contDiffOn_one_add_gamma2_inv hσ₁' hσ₂ hr)

private lemma contDiffOn_charRoot2 {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (charRoot2 σ σ₁ σ₂ r)) lowBox :=
  (funext fun p ↦ charRoot2_def σ σ₁ σ₂ r p.1 p.2 : Function.uncurry (charRoot2 σ σ₁ σ₂ r) = _) ▸
    (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const))).mul
      (contDiffOn_const.add (contDiffOn_gamma2 hσ₁' hσ₂ hr))

private lemma contDiffOn_discSqrt_inv {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (discSqrt σ σ₁ σ₂ r p.1 p.2)⁻¹) lowBox :=
  contDiffOn_inv_of_ne ((funext fun p ↦ discSqrt_def σ σ₁ σ₂ r p.1 p.2 :
      (fun p : ℝ × ℝ ↦ discSqrt σ σ₁ σ₂ r p.1 p.2) = _) ▸
    (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const))).mul
      (contDiffOn_gamma2 hσ₁' hσ₂ hr)) fun p hp ↦ ne_of_gt <| by
    rw [discSqrt_def, gamma2_def]
    have := Real.rpow_pos_of_pos hr.1 (2 * σ₁); have := (gamma1_box_bounds hσ₁' hσ₂ hr hp.1).1
    have := Real.sqrt_pos.mpr
      (lt_trans (by norm_num) (gamma2_radicand_pos_on_box hσ₁' hσ₂ hr hp)); positivity

private lemma contDiffOn_discSqrt_inv_mul_exp {σ σ₁ σ₂ r : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂))
    {R : ℝ → ℝ → ℝ} (hR : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry R) lowBox) (t : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ (discSqrt σ σ₁ σ₂ r p.1 p.2)⁻¹ * Real.exp (R p.1 p.2 * t)) lowBox :=
  (contDiffOn_discSqrt_inv hσ₁' hσ₂ hr).mul
    (Real.contDiff_exp.comp_contDiffOn (hR.mul contDiffOn_const))

/-- Smoothness of $\widehat{K_0^1}(t, r, \cdot, \cdot)$ on $(-1/8, 9/8)^2$ for
$r \in (0, \varepsilon^*]$. -/
theorem contDiffOn_kernelHat01 {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat01 σ σ₁ σ₂ t r))
      (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
  lowBox_neg_div ▸ (funext fun p ↦ by simp only [Function.uncurry, kernelHat01_def]; ring :
      Function.uncurry (kernelHat01 σ σ₁ σ₂ t r) = fun p : ℝ × ℝ ↦ charRoot1 σ σ₁ σ₂ r p.1 p.2 *
        ((discSqrt σ σ₁ σ₂ r p.1 p.2)⁻¹ * Real.exp (charRoot2 σ σ₁ σ₂ r p.1 p.2 * t))) ▸
    (contDiffOn_charRoot1 hσ₁' hσ₂ hr).mul
      (contDiffOn_discSqrt_inv_mul_exp hσ₁' hσ₂ hr (contDiffOn_charRoot2 hσ₁' hσ₂ hr) t)

/-- Smoothness of $\widehat{K_0^2}(t, r, \cdot, \cdot)$ on $(-1/8, 9/8)^2$ for
$r \in (0, \varepsilon^*]$. -/
theorem contDiffOn_kernelHat02 {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat02 σ σ₁ σ₂ t r))
      (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
  lowBox_neg_div ▸ (funext fun p ↦ by simp only [Function.uncurry, kernelHat02_def]; ring :
      Function.uncurry (kernelHat02 σ σ₁ σ₂ t r) = fun p : ℝ × ℝ ↦ charRoot2 σ σ₁ σ₂ r p.1 p.2 *
        ((discSqrt σ σ₁ σ₂ r p.1 p.2)⁻¹ * Real.exp (charRoot1 σ σ₁ σ₂ r p.1 p.2 * t))) ▸
    (contDiffOn_charRoot2 hσ₁' hσ₂ hr).mul
      (contDiffOn_discSqrt_inv_mul_exp hσ₁' hσ₂ hr (contDiffOn_charRoot1 hσ₁' hσ₂ hr) t)

/-- Smoothness of $\widehat{K_1^1}(t, r, \cdot, \cdot)$ on $(-1/8, 9/8)^2$ for
$r \in (0, \varepsilon^*]$. -/
theorem contDiffOn_kernelHat11 {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ σ₁ σ₂ t r))
      (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
  lowBox_neg_div ▸ (funext fun p ↦ kernelHat11_def σ σ₁ σ₂ t r p.1 p.2 :
    Function.uncurry (kernelHat11 σ σ₁ σ₂ t r) = _) ▸
    contDiffOn_discSqrt_inv_mul_exp hσ₁' hσ₂ hr (contDiffOn_charRoot1 hσ₁' hσ₂ hr) t

/-- Smoothness of $\widehat{K_1^2}(t, r, \cdot, \cdot)$ on $(-1/8, 9/8)^2$ for
$r \in (0, \varepsilon^*]$. -/
theorem contDiffOn_kernelHat12 {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (t : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat12 σ σ₁ σ₂ t r))
      (Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) ×ˢ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8)) :=
  lowBox_neg_div ▸ (funext fun p ↦ kernelHat12_def σ σ₁ σ₂ t r p.1 p.2 :
    Function.uncurry (kernelHat12 σ σ₁ σ₂ t r) = _) ▸
    contDiffOn_discSqrt_inv_mul_exp hσ₁' hσ₂ hr (contDiffOn_charRoot2 hσ₁' hσ₂ hr) t

private lemma mixedPartialAB_scale_zero_on (j m : ℕ) {f : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f)
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε))) (u v : ℝ) :
    mixedPartialAB j m (fun a b ↦ f (u * a) (v * b)) 0 0 =
      u ^ j * v ^ m * mixedPartialAB j m f 0 0 := by
  obtain ⟨F, hF, hFeq, hFpart⟩ := exists_contDiff_eq_on_box hε hf
  have hcongr : mixedPartialAB j m (fun a b ↦ f (u * a) (v * b)) 0 0 =
      mixedPartialAB j m (fun a b ↦ F (u * a) (v * b)) 0 0 :=
    mixedPartialAB_congr_nhds j m <| Filter.eventually_of_mem
      (((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd)).continuousAt.preimage_mem_nhds
          ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (by simp only [mul_zero]; exact
            ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ : ((u * 0, v * 0) : ℝ × ℝ) ∈
              Set.Ioo (-ε / 2) (1 + ε / 2) ×ˢ Set.Ioo (-ε / 2) (1 + ε / 2))))
      fun p hp ↦ (hFeq (u * p.1) hp.1 (v * p.2) hp.2).symm
  have hm (a : ℝ) : iteratedDeriv m (fun b ↦ F (u * a) (v * b)) 0 =
      v ^ m * mixedPartialAB 0 m F (u * a) 0 := by
    simpa [mixedPartialAB_def, Function.comp_def, mul_zero] using congrFun
      (iteratedDeriv_comp_const_mul ((hF.comp (contDiff_const.prodMk contDiff_id)).of_le
        (by simp)) v) 0
  rw [hcongr, mixedPartialAB_def]; simp_rw [hm]
  rw [iteratedDeriv_const_mul_field, congrFun (iteratedDeriv_comp_const_mul
    ((contDiff_mixedPartialAB_left 0 m hF 0).of_le (by simp)) u) 0, mul_zero,
    show iteratedDeriv j (fun x ↦ mixedPartialAB 0 m F x 0) 0 = mixedPartialAB j m F 0 0 by
      simp [mixedPartialAB_def], ← hFpart 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ j m]
  ring

private lemma epsStar_half_mem (σ σ₁ σ₂ : ℝ) :
    epsStar σ σ₁ σ₂ / 2 ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂) :=
  ⟨half_pos (epsStar_pos σ σ₁ σ₂), half_le_self (epsStar_pos σ σ₁ σ₂).le⟩

private lemma mul_rpow_div_cancel {r r₀ p x : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) :
    ((r / r₀) ^ p * x) * r₀ ^ p = x * r ^ p := by
  rw [mul_comm _ x, mul_assoc, ← Real.mul_rpow (div_pos hr hr₀).le hr₀.le,
    div_mul_cancel₀ r hr₀.ne']

private lemma div_rpow_mul_rpow {r r₀ p : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) :
    (r / r₀) ^ p * r₀ ^ p = r ^ p := by
  simpa using mul_rpow_div_cancel (p := p) (x := (1 : ℝ)) hr hr₀

private lemma rpow_scale_combine {r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (α β γ : ℝ) (j m : ℕ) :
    (r / r₀) ^ α * (((r / r₀) ^ β) ^ j * (((r / r₀) ^ γ) ^ m *
      r₀ ^ (α + (j : ℝ) * β + (m : ℝ) * γ))) = r ^ (α + (j : ℝ) * β + (m : ℝ) * γ) := by
  have hq : 0 < r / r₀ := div_pos hr hr₀
  rw [← Real.rpow_natCast _ j, ← Real.rpow_mul hq.le, ← Real.rpow_natCast _ m,
    ← Real.rpow_mul hq.le, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hq, ← Real.rpow_add hq,
    show α + β * (j : ℝ) + γ * (m : ℝ) = α + (j : ℝ) * β + (m : ℝ) * γ by ring,
    ← Real.mul_rpow hq.le hr₀.le, div_mul_cancel₀ r hr₀.ne']

private lemma mixedPartialAB_zero_ext_all_pos (j m : ℕ) {r₀ ε α β γ c : ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hf_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (f r₀)) (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    (hf_sc : ∀ {r : ℝ}, 0 < r → ∀ a b : ℝ,
      f r a b = (r / r₀) ^ α * f r₀ ((r / r₀) ^ β * a) ((r / r₀) ^ γ * b))
    (hf_r₀ : mixedPartialAB j m (f r₀) 0 0 = c * r₀ ^ (α + (j : ℝ) * β + (m : ℝ) * γ))
    {r : ℝ} (hr : 0 < r) :
    mixedPartialAB j m (f r) 0 0 = c * r ^ (α + (j : ℝ) * β + (m : ℝ) * γ) := by
  rw [show f r = fun a b ↦ (r / r₀) ^ α * f r₀ ((r / r₀) ^ β * a) ((r / r₀) ^ γ * b) from
      funext fun a ↦ funext fun b ↦ hf_sc hr a b,
    mixedPartialAB_const_mul, mixedPartialAB_scale_zero_on j m hε hf_sm, hf_r₀]
  linear_combination c * rpow_scale_combine hr hr₀ α β γ j m

private lemma mixedPartialAB_time_zero_ext_all_pos (j m : ℕ) {r₀ ε α β γ ω : ℝ}
    {S : Finset ℕ} {C_star : ℕ → ℝ} {K : ℝ → ℝ → ℝ → ℝ → ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε)
    (hK_sm : ∀ t' : ℝ, ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (K t' r₀))
      (Set.Ioo (-ε) (1 + ε) ×ˢ Set.Ioo (-ε) (1 + ε)))
    (hK_sc : ∀ {r : ℝ}, 0 < r → ∀ t a b : ℝ,
      K t r a b = (r / r₀) ^ α * K ((r / r₀) ^ ω * t) r₀ ((r / r₀) ^ β * a) ((r / r₀) ^ γ * b))
    (hK_r₀ : ∀ t' : ℝ, mixedPartialAB j m (K t' r₀) 0 0 = Real.exp (-r₀ ^ ω * t') *
      r₀ ^ (α + (j : ℝ) * β + (m : ℝ) * γ) * ∑ h ∈ S, C_star h * (r₀ ^ ω * t') ^ h)
    {r : ℝ} (hr : 0 < r) (t : ℝ) : mixedPartialAB j m (K t r) 0 0 = Real.exp (-r ^ ω * t) *
      r ^ (α + (j : ℝ) * β + (m : ℝ) * γ) * ∑ h ∈ S, C_star h * (r ^ ω * t) ^ h := by
  set t' := (r / r₀) ^ ω * t
  have hω_eq : r₀ ^ ω * t' = r ^ ω * t := by
    linear_combination mul_rpow_div_cancel (p := ω) (x := t) hr hr₀
  rw [show K t r = fun a b ↦ (r / r₀) ^ α * K t' r₀ ((r / r₀) ^ β * a) ((r / r₀) ^ γ * b) from
      funext fun a ↦ funext fun b ↦ hK_sc hr t a b,
    mixedPartialAB_const_mul, mixedPartialAB_scale_zero_on j m hε (hK_sm t'), hK_r₀ t', hω_eq,
    show -r₀ ^ ω * t' = -r ^ ω * t by linarith]
  linear_combination (Real.exp (-r ^ ω * t) * ∑ h ∈ S, C_star h * (r ^ ω * t) ^ h) *
    rpow_scale_combine hr hr₀ α β γ j m

private lemma rpow_scale_uv {r : ℝ} (hr : 0 < r) (u v a : ℝ) (p q : ℕ) :
    r ^ a * (r ^ (2 * u)) ^ p * (r ^ (2 * v)) ^ q =
      r ^ (a + 2 * (p : ℝ) * u + 2 * (q : ℝ) * v) := by
  rw [← Real.rpow_natCast _ p, ← Real.rpow_natCast _ q, ← Real.rpow_mul hr.le,
    ← Real.rpow_mul hr.le, mul_assoc, ← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring

private lemma rpow_scale_uv0 {r : ℝ} (hr : 0 < r) (u v : ℝ) (p q : ℕ) :
    (r ^ (2 * u)) ^ p * (r ^ (2 * v)) ^ q = r ^ (2 * (p : ℝ) * u + 2 * (q : ℝ) * v) := by
  have h := rpow_scale_uv hr u v 0 p q; rwa [Real.rpow_zero, one_mul, zero_add] at h

private lemma gamma1_scale {σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (a : ℝ) :
    gamma1 σ₁ σ₂ r a = gamma1 σ₁ σ₂ r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) := by
  rw [gamma1_def, gamma1_def, mul_rpow_div_cancel hr hr₀]

private lemma gamma2_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (a b : ℝ) :
    gamma2 σ σ₁ σ₂ r a b = gamma2 σ σ₁ σ₂ r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [gamma2_def, gamma2_def, ← gamma1_scale hr hr₀ a]; congr 2
  linear_combination -4 * (gamma1 σ₁ σ₂ r a) ^ 2 *
    mul_rpow_div_cancel (p := 2 * (σ - 2 * σ₁)) (x := b) hr hr₀

private lemma charRoot1_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (a b : ℝ) :
    charRoot1 σ σ₁ σ₂ r a b = (r / r₀) ^ (2 * (σ - σ₁)) * charRoot1 σ σ₁ σ₂ r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [charRoot1_def, charRoot1_def, ← gamma1_scale hr hr₀ a, ← gamma2_scale hr hr₀ a b,
    ← div_rpow_mul_rpow (p := 2 * (σ - σ₁)) hr hr₀]; ring

private lemma charRoot2_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (a b : ℝ) :
    charRoot2 σ σ₁ σ₂ r a b = (r / r₀) ^ (2 * σ₁) * charRoot2 σ σ₁ σ₂ r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [charRoot2_def, charRoot2_def, mul_rpow_div_cancel hr hr₀, ← gamma2_scale hr hr₀ a b,
    ← div_rpow_mul_rpow (p := 2 * σ₁) hr hr₀]; ring

private lemma discSqrt_inv_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (a b : ℝ) :
    (discSqrt σ σ₁ σ₂ r a b)⁻¹ = (r / r₀) ^ (-2 * σ₁) * (discSqrt σ σ₁ σ₂ r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b))⁻¹ := by
  have hd : discSqrt σ σ₁ σ₂ r a b = (r / r₀) ^ (2 * σ₁) * discSqrt σ σ₁ σ₂ r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
    rw [discSqrt_def, discSqrt_def, ← gamma2_scale hr hr₀ a b, mul_rpow_div_cancel hr hr₀,
      ← div_rpow_mul_rpow (p := 2 * σ₁) hr hr₀]; ring
  rw [hd, mul_inv, show -2 * σ₁ = -(2 * σ₁) by ring, Real.rpow_neg (div_pos hr hr₀).le]

private lemma kernelHat01_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (t a b : ℝ) :
    kernelHat01 σ σ₁ σ₂ t r a b = (r / r₀) ^ (2 * (σ - 2 * σ₁)) * kernelHat01 σ σ₁ σ₂
      ((r / r₀) ^ (2 * σ₁) * t) r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a)
      ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [kernelHat01_def, kernelHat01_def, discSqrt_inv_scale hr hr₀, charRoot1_scale hr hr₀,
    charRoot2_scale hr hr₀, mul_mul_mul_comm ((r / r₀) ^ (-2 * σ₁)),
    ← Real.rpow_add (div_pos hr hr₀)]; ring_nf

private lemma kernelHat02_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (t a b : ℝ) :
    kernelHat02 σ σ₁ σ₂ t r a b = (r / r₀) ^ (0 : ℝ) * kernelHat02 σ σ₁ σ₂
      ((r / r₀) ^ (2 * (σ - σ₁)) * t) r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a)
      ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [kernelHat02_def, kernelHat02_def, discSqrt_inv_scale hr hr₀, charRoot2_scale hr hr₀,
    charRoot1_scale hr hr₀, mul_mul_mul_comm ((r / r₀) ^ (-2 * σ₁)),
    ← Real.rpow_add (div_pos hr hr₀)]; ring_nf

private lemma kernelHat11_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (t a b : ℝ) :
    kernelHat11 σ σ₁ σ₂ t r a b = (r / r₀) ^ (-2 * σ₁) * kernelHat11 σ σ₁ σ₂
      ((r / r₀) ^ (2 * (σ - σ₁)) * t) r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a)
      ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [kernelHat11_def, kernelHat11_def, discSqrt_inv_scale hr hr₀, charRoot1_scale hr hr₀]
  ring_nf

private lemma kernelHat12_scale {σ σ₁ σ₂ r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀) (t a b : ℝ) :
    kernelHat12 σ σ₁ σ₂ t r a b = (r / r₀) ^ (-2 * σ₁) * kernelHat12 σ σ₁ σ₂
      ((r / r₀) ^ (2 * σ₁) * t) r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a)
      ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) := by
  rw [kernelHat12_def, kernelHat12_def, discSqrt_inv_scale hr hr₀, charRoot2_scale hr hr₀]
  ring_nf

/-! ### Lemma 2.2: Derivative Estimates and Origin Scaling for $\Gamma_1^\alpha$ and $\Gamma_2$ -/

private lemma iteratedDeriv_one_add_mul_rpow (j : ℕ) (u p : ℝ) {x : ℝ} (hx : 0 < 1 + u * x) :
    iteratedDeriv j (fun y ↦ (1 + u * y) ^ p) x =
      (∏ i ∈ Finset.range j, (p - (i : ℝ))) * u ^ j * (1 + u * x) ^ (p - (j : ℝ)) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have hev : iteratedDeriv j (fun y ↦ (1 + u * y) ^ p) =ᶠ[nhds x] fun y ↦
        (∏ i ∈ Finset.range j, (p - (i : ℝ))) * u ^ j * (1 + u * y) ^ (p - (j : ℝ)) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds hx) fun _ ↦ ih
    have hd : HasDerivAt (fun y ↦ (∏ i ∈ Finset.range j, (p - (i : ℝ))) * u ^ j *
        (1 + u * y) ^ (p - (j : ℝ))) ((∏ i ∈ Finset.range j, (p - (i : ℝ))) * u ^ j *
          (u * (p - (j : ℝ)) * (1 + u * x) ^ (p - (j : ℝ) - 1))) x :=
      ((by simpa using ((hasDerivAt_id x).const_mul u).const_add 1 :
        HasDerivAt (fun y ↦ 1 + u * y) u x).rpow_const (Or.inl hx.ne')).const_mul _
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv, Finset.prod_range_succ, pow_succ,
      Nat.cast_add, Nat.cast_one, show p - ((j : ℝ) + 1) = p - (j : ℝ) - 1 by ring]; ring

private lemma iteratedDeriv_gamma1_rpow (j : ℕ) (σ₁ σ₂ α : ℝ) {r a : ℝ} (hr : 0 < r)
    (ha : 0 < 1 + a * r ^ (2 * (σ₂ - σ₁))) :
    iteratedDeriv j (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ α) a =
      (∏ i ∈ Finset.range j, (-α - (i : ℝ))) * r ^ (2 * (j : ℝ) * (σ₂ - σ₁)) *
        (1 + a * r ^ (2 * (σ₂ - σ₁))) ^ (-α - (j : ℝ)) := by
  set u := r ^ (2 * (σ₂ - σ₁))
  have ha' : 0 < 1 + u * a := by simpa [u, mul_comm] using ha
  have hev : (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ α) =ᶠ[nhds a] fun a' ↦ (1 + u * a') ^ (-α) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_const.add
      (continuous_const.mul continuous_id))).mem_nhds ha') fun y (hy : 0 < 1 + u * y) ↦ by
      dsimp only; rw [gamma1_def, mul_comm y u, Real.inv_rpow hy.le, Real.rpow_neg hy.le]
  rw [hev.iteratedDeriv_eq j, iteratedDeriv_one_add_mul_rpow j u (-α) ha', mul_comm u a,
    show u ^ j = r ^ (2 * (j : ℝ) * (σ₂ - σ₁)) by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring]

/-- Uniform low-frequency bound (`estimate2.2.1`) for
$\partial_a^j (\Gamma_1(r, a))^\alpha$ on $(0, \varepsilon^*] \times [0, 1]$. -/
theorem lemma2_2_gamma1_bound {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (_hσ₁' : σ₁ < σ / 2) (_hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (j : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ a ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv j (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ α) a| ≤
        C * r ^ (2 * (j : ℝ) * (σ₂ - σ₁)) := by
  let c₀ := |∏ i ∈ Finset.range j, (-α - (i : ℝ))|
  refine ⟨c₀ + 1, by positivity, fun r hr a ha ↦ ?_⟩
  have h1 : 1 ≤ 1 + a * r ^ (2 * (σ₂ - σ₁)) := by
    nlinarith [ha.1, Real.rpow_pos_of_pos hr.1 (2 * (σ₂ - σ₁))]
  have hpow : (1 + a * r ^ (2 * (σ₂ - σ₁))) ^ (-α - (j : ℝ)) ≤ 1 := by
    rw [show -α - (j : ℝ) = -(α + (j : ℝ)) by ring, Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by positivity))
  rw [iteratedDeriv_gamma1_rpow j σ₁ σ₂ α hr.1 (by linarith), abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hr.1 _), abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
  exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg hr.1.le _))).trans
      (by dsimp [c₀]; nlinarith [Real.rpow_nonneg hr.1.le (2 * (j : ℝ) * (σ₂ - σ₁))])

/-- Exact origin scaling (`Re2.2.1`) of $\partial_a^j (\Gamma_1(r, a))^\alpha$ at
$a = 0$ for all $r > 0$. -/
theorem lemma2_2_gamma1_zero {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (_hσ₁' : σ₁ < σ / 2) (_hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ)
    (j : ℕ) {α : ℝ} (_hα : 0 < α) :
    ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → iteratedDeriv j (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ α) 0 =
      c * r ^ (2 * (j : ℝ) * (σ₂ - σ₁)) :=
  ⟨∏ i ∈ Finset.range j, (-α - (i : ℝ)), fun {r} hr ↦ by
    rw [iteratedDeriv_gamma1_rpow j σ₁ σ₂ α hr (by simp)]; simp⟩

private lemma leibniz2_rpow_bound (j m : ℕ) {r : ℝ} (hr : 0 < r) (α₁ α₂ γ₁ γ₂ : ℝ)
    (A₁ A₂ B₁ B₂ : ℕ → ℕ → ℝ) (hB₁ : ∀ p q, 0 < B₁ p q)
    (hA₁ : ∀ p ≤ j, ∀ q ≤ m, |A₁ p q| ≤ B₁ p q * r ^ (α₁ + (p : ℝ) * γ₁ + (q : ℝ) * γ₂))
    (hA₂ : ∀ p ≤ j, ∀ q ≤ m, |A₂ (j - p) (m - q)| ≤
      B₂ (j - p) (m - q) * r ^ (α₂ + ((j - p : ℕ) : ℝ) * γ₁ + ((m - q : ℕ) : ℝ) * γ₂)) :
    |∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1),
      (j.choose p : ℝ) * (m.choose q : ℝ) * A₁ p q * A₂ (j - p) (m - q)| ≤
      (∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1),
        (j.choose p : ℝ) * (m.choose q : ℝ) * B₁ p q * B₂ (j - p) (m - q)) *
        r ^ ((α₁ + α₂) + (j : ℝ) * γ₁ + (m : ℝ) * γ₂) := by
  simp_rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦ ?_))
  have hpj := Nat.lt_succ_iff.mp (mem_range.mp hp)
  have hqm := Nat.lt_succ_iff.mp (mem_range.mp hq)
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.choose p : ℝ) * _)]
  have hexp : r ^ (α₁ + (p : ℝ) * γ₁ + (q : ℝ) * γ₂) *
      r ^ (α₂ + ((j - p : ℕ) : ℝ) * γ₁ + ((m - q : ℕ) : ℝ) * γ₂) =
      r ^ ((α₁ + α₂) + (j : ℝ) * γ₁ + (m : ℝ) * γ₂) := by
    rw [← Real.rpow_add hr, Nat.cast_sub hpj, Nat.cast_sub hqm]; congr 1; ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hA₁ p hpj q hqm) (by positivity))
    (hA₂ p hpj q hqm) (abs_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg (hB₁ p q).le (Real.rpow_nonneg hr.le _)))).trans_eq ?_
  linear_combination ((j.choose p : ℝ) * (m.choose q : ℝ) * B₁ p q * B₂ (j - p) (m - q)) * hexp

private lemma mixedPartialAB_mul_snd (p q : ℕ) (φ : ℝ → ℝ) (a b : ℝ) :
    mixedPartialAB p q (fun a' b' ↦ b' * φ a') a b =
      if q = 0 then b * iteratedDeriv p φ a else if q = 1 then iteratedDeriv p φ a else 0 := by
  rcases q with _ | _ | q'
  · simp [mixedPartialAB_zero_right, iteratedDeriv_const_mul_field]
  · simp [mixedPartialAB_def]
  · simp [mixedPartialAB_def, iteratedDeriv_succ', iteratedDeriv_const]

private lemma gamma2_bound_and_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    (∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (gamma2 σ σ₁ σ₂ r) a b| ≤
          C * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))) ∧
    (∃ c : ℝ, ∀ {r : ℝ}, 0 < r →
      mixedPartialAB j m (gamma2 σ σ₁ σ₂ r) 0 0 =
        c * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))) := by
  let g : ℝ → ℝ → ℝ → ℝ := fun r a b ↦ b * (r ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r a) ^ 2)
  let f : ℝ → ℝ := fun y ↦ Real.sqrt (1 - 4 * y)
  choose B₁ _ hB₁_bd using fun p ↦ lemma2_2_gamma1_bound hσ₁ hσ₁' hσ₂ hσ₂' p two_pos
  choose d₁ hd₁_zero using fun p ↦ lemma2_2_gamma1_zero hσ₁ hσ₁' hσ₂ hσ₂' p two_pos
  let B : ℕ → ℕ → ℝ := fun p q ↦ if q ≤ 1 then B₁ p else 0
  let d : ℕ → ℕ → ℝ := fun p q ↦ if q = 1 then d₁ p else 0
  have hpu (p : ℕ) {r : ℝ} (hr : 0 < r) :
      r ^ (2 * (p : ℝ) * (σ₂ - σ₁)) = (r ^ (2 * (σ₂ - σ₁))) ^ p := by
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hr.le]; congr 1; ring
  have hg_deriv (p q : ℕ) {r : ℝ} (a b : ℝ) : mixedPartialAB p q (g r) a b =
      if q = 0 then b * (r ^ (2 * (σ - 2 * σ₁)) *
        iteratedDeriv p (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ (2 : ℝ)) a)
      else if q = 1 then r ^ (2 * (σ - 2 * σ₁)) *
        iteratedDeriv p (fun a' ↦ (gamma1 σ₁ σ₂ r a') ^ (2 : ℝ)) a else 0 := by
    dsimp only [g]; rw [mixedPartialAB_mul_snd, iteratedDeriv_const_mul_field]
    simp only [Real.rpow_two]
  rcases mixedPartialAB_comp_bound_and_zero j m (lo := 0) (hi := 1 / 8) (g₀ := 0)
      (f := f) (g := g) (u := fun r ↦ r ^ (2 * (σ₂ - σ₁)))
      (v := fun r ↦ r ^ (2 * (σ - 2 * σ₁))) (B := B) (d := d) (by norm_num : (0 : ℝ) < 1 / 8)
      (fun r hr ↦ contDiffOn_snd.mul
        (contDiffOn_const.mul ((contDiffOn_gamma1_fst hσ₁' hσ₂ hr).pow 2)))
      (fun r hr a ha b hb ↦ by
        obtain ⟨-, -, _, hv4⟩ := low_rpow_bounds hσ₁' hσ₂ hr
        obtain ⟨⟨_, hg1_hi⟩, -⟩ := gamma_unit_bounds hσ₁' hσ₂ hr ha hb
        have h1 := mul_le_mul (mul_le_mul hb.2 hv4 (by positivity) zero_le_one)
          (by nlinarith : (gamma1 σ₁ σ₂ r a) ^ 2 ≤ 1) (sq_nonneg _) (by norm_num)
        exact ⟨by dsimp [g]; have := hb.1; positivity, by dsimp [g]; linarith⟩)
      (fun y hy ↦ (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).sqrt
        (by dsimp; linarith [hy.2]))
      (fun r hr ↦ Real.rpow_nonneg hr.1.le _) (fun r hr ↦ Real.rpow_nonneg hr.1.le _)
      (fun p q _ _ r hr a ha b hb ↦ by
        rw [hg_deriv p q a b]; obtain ⟨-, -, hv_pos, hv4⟩ := low_rpow_bounds hσ₁' hσ₂ hr
        have hbd := hB₁_bd p r hr a ha
        by_cases hq0 : q = 0
        · subst hq0; simp only [↓reduceIte, pow_zero, mul_one, B, Nat.zero_le]
          rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_pos hv_pos]
          exact (mul_le_mul hb.2 (mul_le_mul (by linarith : r ^ (2 * (σ - 2 * σ₁)) ≤ 1) hbd
            (abs_nonneg _) zero_le_one) (mul_nonneg hv_pos.le (abs_nonneg _))
            zero_le_one).trans_eq (by rw [one_mul, one_mul, hpu p hr.1])
        · by_cases hq1 : q = 1
          · subst hq1; simp only [one_ne_zero, ↓reduceIte, pow_one, B, le_rfl]
            rw [abs_mul, abs_of_pos hv_pos]
            exact (mul_le_mul_of_nonneg_left hbd hv_pos.le).trans_eq (by rw [hpu p hr.1]; ring)
          · simp [hq0, hq1, B, show ¬q ≤ 1 by omega])
      (fun p q _ _ r hr ↦ by
        rw [hg_deriv p q 0 0]; by_cases hq0 : q = 0; · subst hq0; simp [d]
        by_cases hq1 : q = 1
        · subst hq1; simp only [one_ne_zero, ↓reduceIte, pow_one, d]
          rw [hd₁_zero p hr.1, hpu p hr.1]; ring
        · simp [hq0, hq1, d])
      (fun _ _ ↦ by simp [g]) with ⟨C, hC_pos, c, hrc⟩
  have hfn (r : ℝ) : gamma2 σ σ₁ σ₂ r = fun a b ↦ f (g r a b) :=
    funext fun a ↦ funext fun b ↦ by rw [gamma2_def]; dsimp [f, g]; ring_nf
  let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
  refine ⟨⟨C, hC_pos, fun r hr a ha b hb ↦ ?_⟩,
    ⟨c, fun {r} hr ↦ (mixedPartialAB_zero_ext_all_pos (α := 0) (β := 2 * (σ₂ - σ₁))
      (γ := 2 * (σ - 2 * σ₁)) j m hr₀.1 (by norm_num : (0 : ℝ) < 1 / 8)
      (contDiffOn_gamma2 hσ₁' hσ₂ hr₀)
      (fun {r'} hr' a b ↦ by rw [gamma2_scale hr' hr₀.1 a b, Real.rpow_zero, one_mul])
      (by rw [hfn r₀, (hrc r₀ hr₀).2, mul_assoc c, rpow_scale_uv0 hr₀.1]; congr 2; ring) hr).trans
      (by congr 2; ring)⟩⟩
  rw [hfn r]; exact ((hrc r hr).1 a ha b hb).trans_eq (by rw [mul_assoc C, rpow_scale_uv0 hr.1])

/-- Uniform low-frequency bound (`estimate2.2.2`) for
$\partial_a^j \partial_b^m \Gamma_2(r, a, b)$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem lemma2_2_gamma2_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (gamma2 σ σ₁ σ₂ r) a b| ≤
          C * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (gamma2_bound_and_zero hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Exact origin scaling (`Re2.2.2`) of $\partial_a^j \partial_b^m \Gamma_2(r, a, b)$
at $(a, b) = (0, 0)$ for all $r > 0$. -/
theorem lemma2_2_gamma2_zero {σ σ₁ σ₂ : ℝ}
    (_hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (_hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → mixedPartialAB j m (gamma2 σ σ₁ σ₂ r) 0 0 =
      c * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (gamma2_bound_and_zero _hσ₁ hσ₁' hσ₂ _hσ₂' j m).2

private abbrev low_bd_pred (σ σ₁ σ₂ α : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |mixedPartialAB j m (F r) a b| ≤
        C * r ^ (α + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))

private abbrev low_z_pred (σ σ₁ σ₂ α : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ c : ℝ, ∀ {r : ℝ}, 0 < r →
    mixedPartialAB j m (F r) 0 0 =
      c * r ^ (α + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))

private abbrev exp_bd_pred (σ σ₁ σ₂ ω : ℝ) (E_root : ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |mixedPartialAB j m (fun a' b' ↦ Real.exp (E_root r a' b' * t)) a b| ≤
        C * Real.exp (-c * r ^ ω * t) *
          r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))

private abbrev exp_z_pred (σ σ₁ σ₂ ω : ℝ) (E_root : ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
    mixedPartialAB j m (fun a' b' ↦ Real.exp (E_root r a' b' * t)) 0 0 =
      Real.exp (-r ^ ω * t) * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ range (j + m + 1), C_star h * (r ^ ω * t) ^ h

private lemma prod_2d_bound_and_zero_all {σ σ₁ σ₂ : ℝ} (j m : ℕ) (α β : ℝ)
    {F F₁ F₂ : ℝ → ℝ → ℝ → ℝ} (hF_eq : ∀ r a b, F r a b = F₁ r a b * F₂ r a b)
    (hF_sc : ∀ {r r₀ : ℝ}, 0 < r → 0 < r₀ → ∀ a b : ℝ, F r a b = (r / r₀) ^ (α + β) * F r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b))
    (hF₁_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F₁ r)) lowBox)
    (hF₂_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F₂ r)) lowBox)
    (hF₁_bz : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ α F₁ p q ∧ low_z_pred σ σ₁ σ₂ α F₁ p q)
    (hF₂_bz : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ β F₂ p q ∧ low_z_pred σ σ₁ σ₂ β F₂ p q) :
    low_bd_pred σ σ₁ σ₂ (α + β) F j m ∧ low_z_pred σ σ₁ σ₂ (α + β) F j m := by
  choose B₁ hB₁_pos hB₁_bd using fun p q ↦ (hF₁_bz p q).1
  choose B₂ hB₂_pos hB₂_bd using fun p q ↦ (hF₂_bz p q).1
  choose d₁ hd₁_zero using fun p q ↦ (hF₁_bz p q).2
  choose d₂ hd₂_zero using fun p q ↦ (hF₂_bz p q).2
  let C₀ := ∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1),
    (j.choose p : ℝ) * (m.choose q : ℝ) * B₁ p q * B₂ (j - p) (m - q)
  let c := ∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1),
    (j.choose p : ℝ) * (m.choose q : ℝ) * d₁ p q * d₂ (j - p) (m - q)
  have hF_fn (r' : ℝ) : F r' = fun a' b' ↦ F₁ r' a' b' * F₂ r' a' b' :=
    funext fun _ ↦ funext fun _ ↦ hF_eq r' _ _
  refine ⟨⟨C₀ + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ by
      have := hB₁_pos p q; have := hB₂_pos (j - p) (m - q); positivity) zero_lt_one,
      fun r hr a ha b hb ↦ by
    rw [hF_fn r, mixedPartialAB_mul_on j m (by norm_num : (0 : ℝ) < 1 / 8)
      (hF₁_sm r hr) (hF₂_sm r hr) ha hb]
    exact ((leibniz2_rpow_bound j m hr.1 α β (2 * (σ₂ - σ₁)) (2 * (σ - 2 * σ₁))
      (fun p q ↦ mixedPartialAB p q (F₁ r) a b) (fun p q ↦ mixedPartialAB p q (F₂ r) a b)
      B₁ B₂ hB₁_pos (fun p _ q _ ↦ (hB₁_bd p q r hr a ha b hb).trans_eq (by congr 2; ring))
      (fun p _ q _ ↦ (hB₂_bd (j - p) (m - q) r hr a ha b hb).trans_eq
        (by congr 2; ring))).trans_eq (by congr 2; ring)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) (Real.rpow_nonneg hr.1.le _))⟩,
    ⟨c, fun {r} hr ↦ ?_⟩⟩
  let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
  refine (mixedPartialAB_zero_ext_all_pos j m hr₀.1 (by norm_num : (0 : ℝ) < 1 / 8)
    ((funext fun p ↦ hF_eq r₀ p.1 p.2 : Function.uncurry (F r₀) = _) ▸
      (hF₁_sm r₀ hr₀).mul (hF₂_sm r₀ hr₀))
    (fun {r'} hr' a b ↦ hF_sc hr' hr₀.1 a b) ?_ hr).trans (by congr 2; ring)
  rw [hF_fn r₀, mixedPartialAB_mul_on j m (by norm_num : (0 : ℝ) < 1 / 8)
    (hF₁_sm r₀ hr₀) (hF₂_sm r₀ hr₀) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩]
  dsimp only [c]; simp_rw [sum_mul]; refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
  have hexp : r₀ ^ (α + 2 * (p : ℝ) * (σ₂ - σ₁) + 2 * (q : ℝ) * (σ - 2 * σ₁)) * r₀ ^ (β +
      2 * ((j - p : ℕ) : ℝ) * (σ₂ - σ₁) + 2 * ((m - q : ℕ) : ℝ) * (σ - 2 * σ₁)) =
      r₀ ^ ((α + β) + (j : ℝ) * (2 * (σ₂ - σ₁)) + (m : ℝ) * (2 * (σ - 2 * σ₁))) := by
    rw [← Real.rpow_add hr₀.1, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hp)),
      Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hq))]; congr 1; ring
  rw [hd₁_zero p q hr₀.1, hd₂_zero (j - p) (m - q) hr₀.1]
  linear_combination ((j.choose p : ℝ) * (m.choose q : ℝ) * d₁ p q * d₂ (j - p) (m - q)) * hexp

private lemma gamma1_pow_1_fst_bz {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (p q : ℕ) :
    low_bd_pred σ σ₁ σ₂ 0 (fun r a _ ↦ gamma1 σ₁ σ₂ r a) p q ∧
    low_z_pred σ σ₁ σ₂ 0 (fun r a _ ↦ gamma1 σ₁ σ₂ r a) p q := by
  obtain ⟨B, hB, hB_bd⟩ := lemma2_2_gamma1_bound hσ₁ hσ₁' hσ₂ hσ₂' p one_pos
  obtain ⟨d, hd_zero⟩ := lemma2_2_gamma1_zero hσ₁ hσ₁' hσ₂ hσ₂' p one_pos
  cases q with
  | zero => exact ⟨⟨B, hB, fun r hr a ha _ _ ↦ by
      simpa [mixedPartialAB_zero_right, Real.rpow_one] using hB_bd r hr a ha⟩,
    ⟨d, fun {r} hr ↦ by simpa [mixedPartialAB_zero_right, Real.rpow_one] using hd_zero hr⟩⟩
  | succ _ => exact ⟨⟨1, zero_lt_one, fun r hr _ _ _ _ ↦ by
      simp [mixedPartialAB_def, iteratedDeriv_const, Real.rpow_nonneg hr.1.le]⟩,
    ⟨0, fun {r} _ ↦ by simp [mixedPartialAB_def, iteratedDeriv_const]⟩⟩

private lemma rpow_mul_fst_gamma2_bz {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    (α c₀ : ℝ) {g₁ : ℝ → ℝ → ℝ} (hg₁_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ g₁ r p.1) lowBox)
    (hg₁_bz : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ 0 (fun r a _ ↦ g₁ r a) p q ∧
      low_z_pred σ σ₁ σ₂ 0 (fun r a _ ↦ g₁ r a) p q)
    {f₂ : ℝ → ℝ} (hf₂_sm : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 1, ContDiffAt ℝ (⊤ : ℕ∞) f₂ y)
    (hf₂_box : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun a b ↦ f₂ (gamma2 σ σ₁ σ₂ r a b)) lowBox)
    {F : ℝ → ℝ → ℝ → ℝ} (hF_eq : ∀ {r : ℝ}, 0 < r → ∀ a b,
      F r a b = (c₀ * r ^ α * g₁ r a) * f₂ (gamma2 σ σ₁ σ₂ r a b))
    (hF_sc : ∀ {r r₀ : ℝ}, 0 < r → 0 < r₀ → ∀ a b : ℝ, F r a b = (r / r₀) ^ α * F r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b)) (j m : ℕ) :
    low_bd_pred σ σ₁ σ₂ α F j m ∧ low_z_pred σ σ₁ σ₂ α F j m := by
  have h1 : ∀ p q, low_bd_pred σ σ₁ σ₂ α (fun r a _ ↦ c₀ * r ^ α * g₁ r a) p q ∧
      low_z_pred σ σ₁ σ₂ α (fun r a _ ↦ c₀ * r ^ α * g₁ r a) p q := fun p q ↦
    ⟨let ⟨B, hB, hbd⟩ := (hg₁_bz p q).1; ⟨(|c₀| + 1) * B, by positivity, fun r hr a ha b hb ↦ by
      rw [mixedPartialAB_const_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr.1 _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : |c₀| ≤ |c₀| + 1)
          (Real.rpow_nonneg hr.1.le _)) ((hbd r hr a ha b hb).trans_eq (by rw [zero_add]))
        (abs_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le _))).trans_eq
          (by rw [mul_mul_mul_comm (|c₀| + 1), ← Real.rpow_add hr.1, add_assoc])⟩,
     let ⟨d, hd⟩ := (hg₁_bz p q).2; ⟨c₀ * d, fun {r} hr ↦ by rw [mixedPartialAB_const_mul,
       hd hr, zero_add, mul_mul_mul_comm c₀, ← Real.rpow_add hr, add_assoc]⟩⟩
  choose B _ hB_bd using lemma2_2_gamma2_bound hσ₁ hσ₁' hσ₂ hσ₂'
  choose d hd_zero using lemma2_2_gamma2_zero hσ₁ hσ₁' hσ₂ hσ₂'
  let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
  have h2 (p q : ℕ) : low_bd_pred σ σ₁ σ₂ 0 (fun r a b ↦ f₂ (gamma2 σ σ₁ σ₂ r a b)) p q ∧
      low_z_pred σ σ₁ σ₂ 0 (fun r a b ↦ f₂ (gamma2 σ σ₁ σ₂ r a b)) p q := by
    rcases mixedPartialAB_comp_bound_and_zero p q (lo := 1 / 2) (hi := 1) (g₀ := 1) (f := f₂)
        (g := gamma2 σ σ₁ σ₂) (u := fun r ↦ r ^ (2 * (σ₂ - σ₁)))
        (v := fun r ↦ r ^ (2 * (σ - 2 * σ₁))) (B := B) (d := d) (by norm_num : (0 : ℝ) < 1 / 8)
        (fun r hr ↦ contDiffOn_gamma2 hσ₁' hσ₂ hr)
        (fun r hr a ha b hb ↦ (gamma_unit_bounds hσ₁' hσ₂ hr ha hb).2.1) hf₂_sm
        (fun r hr ↦ Real.rpow_nonneg hr.1.le _) (fun r hr ↦ Real.rpow_nonneg hr.1.le _)
        (fun a' b' _ _ r hr a ha b hb ↦ by
          rw [mul_assoc (B a' b'), rpow_scale_uv0 hr.1]; exact hB_bd a' b' r hr a ha b hb)
        (fun a' b' _ _ r hr ↦ by
          rw [mul_assoc (d a' b'), rpow_scale_uv0 hr.1]; exact hd_zero a' b' hr.1)
        (fun r _ ↦ by simp [gamma2_def]) with ⟨C, hC_pos, c, hrc⟩
    refine ⟨⟨C, hC_pos, fun r hr a ha b hb ↦ ((hrc r hr).1 a ha b hb).trans_eq
      (by rw [mul_assoc C, rpow_scale_uv0 hr.1]; congr 2; ring)⟩,
      ⟨c, fun {r} hr ↦ (mixedPartialAB_zero_ext_all_pos (α := 0) (β := 2 * (σ₂ - σ₁))
        (γ := 2 * (σ - 2 * σ₁)) (f := fun r' a' b' ↦ f₂ (gamma2 σ σ₁ σ₂ r' a' b')) p q hr₀.1
        (by norm_num : (0 : ℝ) < 1 / 8) (hf₂_box r₀ hr₀)
        (fun {r'} hr' a b ↦ by rw [gamma2_scale hr' hr₀.1 a b, Real.rpow_zero, one_mul])
        ((hrc r₀ hr₀).2.trans
          (by rw [mul_assoc c, rpow_scale_uv0 hr₀.1]; congr 2; ring)) hr).trans
        (by congr 2; ring)⟩⟩
  obtain ⟨⟨C, hC, hbd⟩, ⟨c, hc⟩⟩ := prod_2d_bound_and_zero_all j m α 0
    (F := fun r a b ↦ (c₀ * r ^ α * g₁ r a) * f₂ (gamma2 σ σ₁ σ₂ r a b)) (fun _ _ _ ↦ rfl)
    (fun {r r₀} hr hr₀ a b ↦ by
      have h := hF_sc hr hr₀ a b; rw [hF_eq hr, hF_eq hr₀] at h; simpa only [add_zero] using h)
    (fun r hr ↦ contDiffOn_const.mul (hg₁_sm r hr)) hf₂_box h1 h2
  exact ⟨⟨C, hC, fun r hr a ha b hb ↦ by
      simpa only [show F r = _ from funext fun a ↦ funext fun b ↦ hF_eq hr.1 a b, add_zero]
        using hbd r hr a ha b hb⟩,
    ⟨c, fun {r} hr ↦ by
      simpa only [show F r = _ from funext fun a ↦ funext fun b ↦ hF_eq hr a b, add_zero]
        using hc hr⟩⟩

private abbrev exp_root_pred (σ σ₁ σ₂ ω : ℝ) (root : ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  exp_bd_pred σ σ₁ σ₂ ω root j m ∧ ∃ C_star : ℕ → ℝ,
    (∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (root r a' b' * t)) 0 0 =
        Real.exp (-r ^ ω * t) * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ range (j + m + 1), C_star h * (r ^ ω * t) ^ h) ∧
    (1 ≤ j + m → ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (root r a' b' * t)) 0 0 =
        Real.exp (-r ^ ω * t) * r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Icc 1 (j + m), C_star h * (r ^ ω * t) ^ h)

private lemma exp_charRoot_bound_and_zero_core {σ σ₁ σ₂ : ℝ} (j m : ℕ) (ω : ℝ)
    {root : ℝ → ℝ → ℝ → ℝ} (hroot_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (root r)) lowBox)
    (hroot_sc : ∀ {r r₀ : ℝ}, 0 < r → 0 < r₀ → ∀ a b : ℝ, root r a b = (r / r₀) ^ ω * root r₀
      ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b))
    (hroot_upper : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, root r a b ≤ -(1 / 2 : ℝ) * r ^ ω)
    (hroot_val_zero : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), root r 0 0 = -r ^ ω)
    (hroot_bd : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ ω root p q)
    (hroot_zero : ∀ p q : ℕ, low_z_pred σ σ₁ σ₂ ω root p q) :
    exp_root_pred σ σ₁ σ₂ ω root j m := by
  choose B _ hB_bd using hroot_bd; choose d hd_zero using hroot_zero
  obtain ⟨⟨C, hC_pos, hbd⟩, ⟨C_star, _, _, hrange_r₀, hIcc_r₀⟩⟩ :=
    mixedPartialAB_exp_mul_bound_and_zero j m (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (0 : ℝ) < 1 / 2) (g := root) (w := fun r ↦ r ^ ω)
      (u := fun r ↦ r ^ (2 * (σ₂ - σ₁))) (v := fun r ↦ r ^ (2 * (σ - 2 * σ₁))) (B := B) (d := d)
      hroot_sm (fun r hr ↦ Real.rpow_nonneg hr.1.le _) (fun r hr ↦ Real.rpow_nonneg hr.1.le _)
      (fun r hr ↦ Real.rpow_nonneg hr.1.le _) hroot_upper hroot_val_zero
      (fun p q _ _ r hr a ha b hb ↦ by
        rw [mul_assoc (B p q), mul_assoc (B p q), rpow_scale_uv hr.1 (σ₂ - σ₁) (σ - 2 * σ₁) ω p q]
        exact hB_bd p q r hr a ha b hb)
      (fun p q _ _ r hr ↦ by
        rw [mul_assoc (d p q), mul_assoc (d p q), rpow_scale_uv hr.1 (σ₂ - σ₁) (σ - 2 * σ₁) ω p q]
        exact hd_zero p q hr.1)
  let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
  have h0_uv : (r₀ ^ (2 * (σ₂ - σ₁))) ^ j * (r₀ ^ (2 * (σ - 2 * σ₁))) ^ m =
      r₀ ^ (0 + (j : ℝ) * (2 * (σ₂ - σ₁)) + (m : ℝ) * (2 * (σ - 2 * σ₁))) :=
    (rpow_scale_uv0 hr₀.1 _ _ j m).trans (by congr 1; ring)
  have hext (S : Finset ℕ) (hS : ∀ t' : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (root r₀ a' b' * t')) 0 0 =
        Real.exp (-r₀ ^ ω * t') * (r₀ ^ (2 * (σ₂ - σ₁))) ^ j * (r₀ ^ (2 * (σ - 2 * σ₁))) ^ m *
          ∑ h ∈ S, C_star h * (r₀ ^ ω * t') ^ h) {r : ℝ} (hr : 0 < r) (t : ℝ) :
      mixedPartialAB j m (fun a' b' ↦ Real.exp (root r a' b' * t)) 0 0 = Real.exp (-r ^ ω * t) *
        r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ S, C_star h * (r ^ ω * t) ^ h :=
    (mixedPartialAB_time_zero_ext_all_pos (α := 0) (β := 2 * (σ₂ - σ₁)) (γ := 2 * (σ - 2 * σ₁))
      (ω := ω) (K := fun t' r' a' b' ↦ Real.exp (root r' a' b' * t')) j m hr₀.1
      (by norm_num : (0 : ℝ) < 1 / 8)
      (fun t' ↦ Real.contDiff_exp.comp_contDiffOn ((hroot_sm r₀ hr₀).mul contDiffOn_const))
      (fun {r'} hr' t' a b ↦ by rw [Real.rpow_zero, one_mul, hroot_sc hr' hr₀.1]; congr 1; ring)
      (fun t' ↦ by have h1 := hS t'; rwa [mul_assoc (Real.exp _), h0_uv] at h1) hr t).trans
      (by congr 3; ring)
  refine ⟨⟨1 / 4, by norm_num, C, hC_pos, fun r hr t ht a ha b hb ↦ by
      have h1 := hbd r hr t ht a ha b hb; rwa [show -((1 / 2 : ℝ) / 2) = -(1 / 4 : ℝ) by ring,
        mul_assoc (C * Real.exp _), rpow_scale_uv0 hr.1] at h1⟩,
    ⟨C_star, hext _ (hrange_r₀ r₀ hr₀), fun hjm ↦ hext _ (hIcc_r₀ hjm r₀ hr₀)⟩⟩

private lemma charRoot1_bound_and_zero_core {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    low_bd_pred σ σ₁ σ₂ (2 * (σ - σ₁)) (charRoot1 σ σ₁ σ₂) j m ∧
    low_z_pred σ σ₁ σ₂ (2 * (σ - σ₁)) (charRoot1 σ σ₁ σ₂) j m :=
  rpow_mul_fst_gamma2_bz hσ₁ hσ₁' hσ₂ hσ₂' (2 * (σ - σ₁)) (-2) (f₂ := fun y ↦ (1 + y)⁻¹)
    (fun _ ↦ contDiffOn_gamma1_fst hσ₁' hσ₂) (gamma1_pow_1_fst_bz hσ₁ hσ₁' hσ₂ hσ₂')
    (fun y hy ↦ contDiffAt_inv_of_ne (contDiffAt_const.add contDiffAt_id) (by linarith [hy.1]))
    (fun _ ↦ contDiffOn_one_add_gamma2_inv hσ₁' hσ₂) (fun _ a b ↦ by rw [charRoot1_def])
    (@charRoot1_scale σ σ₁ σ₂) j m

/-- Uniform low-frequency bound (`estimate2.3.1`) for
$\partial_a^j \partial_b^m \lambda_1^0(r, a, b)$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem lemma2_3_charRoot1_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (charRoot1 σ σ₁ σ₂ r) a b| ≤
          C * r ^ (2 * (σ - σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (charRoot1_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Exact origin scaling (`Re2.3.1`) of
$\partial_a^j \partial_b^m \lambda_1^0(r, a, b)$ at $(a, b) = (0, 0)$ for all $r > 0$. -/
theorem lemma2_3_charRoot1_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → mixedPartialAB j m (charRoot1 σ σ₁ σ₂ r) 0 0 =
      c * r ^ (2 * (σ - σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (charRoot1_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).2

private lemma exp_charRoot1_all {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    exp_root_pred σ σ₁ σ₂ (2 * (σ - σ₁)) (charRoot1 σ σ₁ σ₂) j m :=
  exp_charRoot_bound_and_zero_core j m (2 * (σ - σ₁))
    (fun _ ↦ contDiffOn_charRoot1 hσ₁' hσ₂) (@charRoot1_scale σ σ₁ σ₂)
    (fun _ hr a ha b hb ↦ (gamma_unit_bounds hσ₁' hσ₂ hr ha hb).2.2.1)
    (fun r _ ↦ by simp [charRoot1_def, gamma2_def, gamma1_def]; ring)
    (lemma2_3_charRoot1_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (fun p q ↦ lemma2_3_charRoot1_zero hσ₁ hσ₁' hσ₂ hσ₂' p q)

/-- Uniform low-frequency exponential bound (`estimate2.3.2`) for
$\partial_a^j \partial_b^m e^{\lambda_1^0(r, a, b) t}$ on $(0, \varepsilon^*] \times [0, 1]^2$
for $t \ge 0$. -/
theorem lemma2_3_exp_charRoot1_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot1 σ σ₁ σ₂ r a' b' * t)) a b| ≤
          C * Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (exp_charRoot1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Origin polynomial-exponential expansion (`Re2.3.2` for all $j, m \in \mathbb{N}$) of
$\partial_a^j \partial_b^m e^{\lambda_1^0(r, a, b) t}$ at $(a, b) = (0, 0)$ for all $r > 0$
and $t \in \mathbb{R}$ with $0 \le h \le j + m$. -/
theorem lemma2_3_exp_charRoot1_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot1 σ σ₁ σ₂ r a' b' * t)) 0 0 =
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
          r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h :=
  let h := (exp_charRoot1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2; ⟨h.choose, h.choose_spec.1⟩

/-- Origin polynomial-exponential expansion (`Re2.3.2` for $1 \le j + m$) of
$\partial_a^j \partial_b^m e^{\lambda_1^0(r, a, b) t}$ at $(a, b) = (0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$ with $1 \le h \le j + m$. -/
theorem lemma2_3_exp_charRoot1_zero_pos {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    {j m : ℕ} (hjm : 1 ≤ j + m) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot1 σ σ₁ σ₂ r a' b' * t)) 0 0 =
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
          r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.Icc 1 (j + m), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h :=
  let h := (exp_charRoot1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2; ⟨h.choose, h.choose_spec.2 hjm⟩

private lemma one_add_a_rpow_fst_bz {σ σ₁ σ₂ : ℝ} (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂)
    (p q : ℕ) :
    low_bd_pred σ σ₁ σ₂ 0 (fun r a _ ↦ 1 + a * r ^ (2 * (σ₂ - σ₁))) p q ∧
    low_z_pred σ σ₁ σ₂ 0 (fun r a _ ↦ 1 + a * r ^ (2 * (σ₂ - σ₁))) p q := by
  have hd (r : ℝ) : deriv (fun a' ↦ 1 + a' * r ^ (2 * (σ₂ - σ₁))) =
      fun _ ↦ r ^ (2 * (σ₂ - σ₁)) := funext fun _ ↦ by simp
  rcases q with _ | _
  · rcases p with _ | _ | p'
    · refine ⟨⟨2, by norm_num, fun r hr a ha _ _ ↦ ?_⟩, ⟨1, fun {r} _ ↦ by simp⟩⟩
      obtain ⟨_, hu_le, -⟩ := low_rpow_bounds hσ₁' hσ₂ hr
      rw [mixedPartialAB_zero_zero, abs_of_nonneg (by have := ha.1; positivity)]
      simp; nlinarith [ha.1, ha.2]
    · exact ⟨⟨1, zero_lt_one, fun r hr _ _ _ _ ↦ by
        simp [mixedPartialAB_def, abs_of_nonneg (Real.rpow_nonneg hr.1.le _)]⟩,
        ⟨1, fun {r} _ ↦ by simp [mixedPartialAB_def]⟩⟩
    · exact ⟨⟨1, zero_lt_one, fun r hr _ _ _ _ ↦ by
        simp [mixedPartialAB_def, iteratedDeriv_succ', hd r, iteratedDeriv_const,
          Real.rpow_nonneg hr.1.le]⟩, ⟨0, fun {r} _ ↦ by
        simp [mixedPartialAB_def, iteratedDeriv_succ', hd r, iteratedDeriv_const]⟩⟩
  · exact ⟨⟨1, zero_lt_one, fun r hr _ _ _ _ ↦ by
      simp [mixedPartialAB_def, iteratedDeriv_const, Real.rpow_nonneg hr.1.le]⟩,
      ⟨0, fun {r} _ ↦ by simp [mixedPartialAB_def, iteratedDeriv_const]⟩⟩

private lemma charRoot2_bound_and_zero_core {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    low_bd_pred σ σ₁ σ₂ (2 * σ₁) (charRoot2 σ σ₁ σ₂) j m ∧
    low_z_pred σ σ₁ σ₂ (2 * σ₁) (charRoot2 σ σ₁ σ₂) j m :=
  rpow_mul_fst_gamma2_bz hσ₁ hσ₁' hσ₂ hσ₂' (2 * σ₁) (-(1 / 2))
    (g₁ := fun r a ↦ 1 + a * r ^ (2 * (σ₂ - σ₁))) (f₂ := fun y ↦ 1 + y)
    (fun _ _ ↦ contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_const))
    (one_add_a_rpow_fst_bz hσ₁' hσ₂) (fun _ _ ↦ contDiffAt_const.add contDiffAt_id)
    (fun _ hr ↦ contDiffOn_const.add (contDiffOn_gamma2 hσ₁' hσ₂ hr))
    (fun _ a b ↦ by rw [charRoot2_def]; ring) (@charRoot2_scale σ σ₁ σ₂) j m

/-- Uniform low-frequency bound (`estimate2.3.3`) for
$\partial_a^j \partial_b^m \lambda_2^0(r, a, b)$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem lemma2_3_charRoot2_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (charRoot2 σ σ₁ σ₂ r) a b| ≤
          C * r ^ (2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (charRoot2_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Exact origin scaling (`Re2.3.3`) of
$\partial_a^j \partial_b^m \lambda_2^0(r, a, b)$ at $(a, b) = (0, 0)$ for all $r > 0$. -/
theorem lemma2_3_charRoot2_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c : ℝ, ∀ {r : ℝ}, 0 < r → mixedPartialAB j m (charRoot2 σ σ₁ σ₂ r) 0 0 =
      c * r ^ (2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (charRoot2_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).2

private lemma exp_charRoot2_all {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    exp_root_pred σ σ₁ σ₂ (2 * σ₁) (charRoot2 σ σ₁ σ₂) j m :=
  exp_charRoot_bound_and_zero_core j m (2 * σ₁)
    (fun _ ↦ contDiffOn_charRoot2 hσ₁' hσ₂) (@charRoot2_scale σ σ₁ σ₂)
    (fun _ hr a ha b hb ↦ (gamma_unit_bounds hσ₁' hσ₂ hr ha hb).2.2.2)
    (fun r _ ↦ by simp [charRoot2_def, gamma2_def]; ring)
    (lemma2_3_charRoot2_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (fun p q ↦ lemma2_3_charRoot2_zero hσ₁ hσ₁' hσ₂ hσ₂' p q)

/-- Uniform low-frequency exponential bound (`estimate2.3.4`) for
$\partial_a^j \partial_b^m e^{\lambda_2^0(r, a, b) t}$ on $(0, \varepsilon^*] \times [0, 1]^2$
for $t \ge 0$. -/
theorem lemma2_3_exp_charRoot2_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot2 σ σ₁ σ₂ r a' b' * t)) a b| ≤
          C * Real.exp (-c * r ^ (2 * σ₁) * t) *
            r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (exp_charRoot2_all hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Origin polynomial-exponential expansion (`Re2.3.4` for all $j, m \in \mathbb{N}$) of
$\partial_a^j \partial_b^m e^{\lambda_2^0(r, a, b) t}$ at $(a, b) = (0, 0)$ for all $r > 0$
and $t \in \mathbb{R}$ with $0 \le h \le j + m$. -/
theorem lemma2_3_exp_charRoot2_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot2 σ σ₁ σ₂ r a' b' * t)) 0 0 =
        Real.exp (-r ^ (2 * σ₁) * t) *
          r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h :=
  let h := (exp_charRoot2_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2; ⟨h.choose, h.choose_spec.1⟩

/-- Origin polynomial-exponential expansion (`Re2.3.4` for $1 \le j + m$) of
$\partial_a^j \partial_b^m e^{\lambda_2^0(r, a, b) t}$ at $(a, b) = (0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$ with $1 \le h \le j + m$. -/
theorem lemma2_3_exp_charRoot2_zero_pos {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ)
    {j m : ℕ} (hjm : 1 ≤ j + m) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (fun a' b' ↦ Real.exp (charRoot2 σ σ₁ σ₂ r a' b' * t)) 0 0 =
        Real.exp (-r ^ (2 * σ₁) * t) *
          r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.Icc 1 (j + m), C_star h * (r ^ (2 * σ₁) * t) ^ h :=
  let h := (exp_charRoot2_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2; ⟨h.choose, h.choose_spec.2 hjm⟩

/-- Counterexample showing that `Re2.3.2` and `Re2.3.4` cannot hold at $(j, m) = (0, 0)$ if the
lower summation limit is $h = 1$: the left-hand side is strictly positive, whereas any sum over
$h \in \mathrm{Icc}\ 1\ (0 + 0)$ is empty and vanishes. -/
theorem lemma2_3_zero_zero_errata_counterexample :
    let r : ℝ := epsStar 1 (1 / 4) (3 / 4)
    0 < r ∧ r ≤ epsStar 1 (1 / 4) (3 / 4) ∧
      mixedPartialAB 0 0 (fun a b ↦ Real.exp (charRoot1 1 (1 / 4) (3 / 4) r a b * 1)) 0 0 ≠ 0 ∧
      mixedPartialAB 0 0 (fun a b ↦ Real.exp (charRoot2 1 (1 / 4) (3 / 4) r a b * 1)) 0 0 ≠ 0 ∧
      ∀ C_star : ℕ → ℝ,
        (∑ h ∈ Finset.Icc 1 (0 + 0), C_star h * (r ^ (2 * ((1 : ℝ) - 1 / 4)) * 1) ^ h) = 0 ∧
        (∑ h ∈ Finset.Icc 1 (0 + 0), C_star h * (r ^ (2 * (1 / 4 : ℝ)) * 1) ^ h) = 0 := by
  refine ⟨epsStar_pos 1 (1 / 4) (3 / 4), le_rfl, ?_, ?_, fun C_star ↦ ?_⟩
  · rw [mixedPartialAB_zero_zero]; exact Real.exp_ne_zero _
  · rw [mixedPartialAB_zero_zero]; exact Real.exp_ne_zero _
  · simp

/-! ### Lemma 2.4: Derivative Estimates and Non-Vanishing Axis Derivatives for $G^{-1}$ -/

private lemma discSqrt_inv_bound_and_zero_core {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    low_bd_pred σ σ₁ σ₂ (-2 * σ₁) (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) j m ∧
    low_z_pred σ σ₁ σ₂ (-2 * σ₁) (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) j m :=
  rpow_mul_fst_gamma2_bz hσ₁ hσ₁' hσ₂ hσ₂' (-2 * σ₁) 1 (f₂ := fun y ↦ y⁻¹)
    (fun _ ↦ contDiffOn_gamma1_fst hσ₁' hσ₂) (gamma1_pow_1_fst_bz hσ₁ hσ₁' hσ₂ hσ₂')
    (fun y hy ↦ contDiffAt_inv_of_ne contDiffAt_id (by linarith [hy.1]))
    (fun _ hr ↦ contDiffOn_inv_of_ne (contDiffOn_gamma2 hσ₁' hσ₂ hr) fun p hp ↦ by
      rw [gamma2_def]; exact ne_of_gt <| Real.sqrt_pos.mpr <|
        lt_trans (by norm_num) (gamma2_radicand_pos_on_box hσ₁' hσ₂ hr hp))
    (fun hr a b ↦ by
      rw [discSqrt_def, gamma1_def, mul_inv, mul_inv, one_mul,
        show -2 * σ₁ = -(2 * σ₁) by ring, Real.rpow_neg hr.le])
    (@discSqrt_inv_scale σ σ₁ σ₂) j m

/-- Uniform low-frequency bound for $\partial_a^j \partial_b^m (G(r, a, b))^{-1}$ on
$(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem lemma2_4_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (fun a' b' ↦ (discSqrt σ σ₁ σ₂ r a' b')⁻¹) a b| ≤
          C * r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (discSqrt_inv_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).1

/-- Exact origin scaling of $\partial_a^j \partial_b^m (G(r, a, b))^{-1}$ at
$(a, b) = (0, 0)$ for all $r > 0$. -/
theorem lemma2_4_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c : ℝ, ∀ {r : ℝ}, 0 < r →
      mixedPartialAB j m (fun a' b' ↦ (discSqrt σ σ₁ σ₂ r a' b')⁻¹) 0 0 =
        c * r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (discSqrt_inv_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂' j m).2

/-- Explicit $(k, 0)$ derivative of $G(r, a, b)^{-1}$ at $(0, 0)$ for all $r > 0$: equals
$(-1)^k k! r^{-2\sigma_1 + 2k(\sigma_2 - \sigma_1)}$, which is nonzero. -/
theorem discSqrt_inv_partial_k0_zero (σ σ₁ σ₂ : ℝ) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB k 0 (fun a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) 0 0 =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * r ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ₂ - σ₁)) := by
  rw [mixedPartialAB_zero_right, show (fun a ↦ (discSqrt σ σ₁ σ₂ r a 0)⁻¹) =
      fun a ↦ r ^ (-2 * σ₁) * (gamma1 σ₁ σ₂ r a) ^ (1 : ℝ) from funext fun a ↦ by
        rw [discSqrt_def, gamma2_def, gamma1_def]
        simp [Real.rpow_neg hr.le, show -2 * σ₁ = -(2 * σ₁) by ring, mul_comm],
    iteratedDeriv_const_mul_field, iteratedDeriv_gamma1_rpow k σ₁ σ₂ 1 hr (by simp),
    show (∏ i ∈ range k, (-1 - (i : ℝ))) = (-1 : ℝ) ^ k * (k.factorial : ℝ) by
      induction k with | zero => simp | succ k ih =>
        rw [prod_range_succ, ih, pow_succ, Nat.factorial_succ]; push_cast; ring,
    zero_mul, add_zero, Real.one_rpow, mul_one,
    ← (Real.rpow_add hr (-2 * σ₁) (2 * (k : ℝ) * (σ₂ - σ₁))).symm]; ring

/-- Explicit $(0, k)$ derivative of $G(r, a, b)^{-1}$ at $(0, 0)$ for all $r > 0$: equals
$c \cdot r^{-2\sigma_1 + 2k(\sigma - 2\sigma_1)}$ for a nonzero constant $c \neq 0$. -/
theorem discSqrt_inv_partial_0k_zero_ne_zero (σ σ₁ σ₂ : ℝ) (k : ℕ) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ {r : ℝ}, 0 < r →
      mixedPartialAB 0 k (fun a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) 0 0 =
        c * r ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ - 2 * σ₁)) := by
  let c : ℝ := (-4 : ℝ) ^ k * ∏ i ∈ range k, (-(1 / 2 : ℝ) - i)
  refine ⟨c, mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.mpr fun i _ ↦ by
      linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]), fun {r} hr ↦ ?_⟩
  set u := -4 * r ^ (2 * (σ - 2 * σ₁))
  have hev : (fun b ↦ (discSqrt σ σ₁ σ₂ r 0 b)⁻¹) =ᶠ[nhds 0]
      fun b ↦ r ^ (-2 * σ₁) * (1 + u * b) ^ (-(1 / 2 : ℝ)) :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const
      (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds (by simp))
      fun b (hb : 0 < 1 + u * b) ↦ by
        dsimp only; rw [discSqrt_def, gamma2_def, gamma1_def, zero_mul, add_zero, inv_one,
          one_pow, mul_one, mul_one,
          show 1 - 4 * b * r ^ (2 * (σ - 2 * σ₁)) = 1 + u * b by dsimp [u]; ring,
          Real.sqrt_eq_rpow, mul_inv, ← Real.rpow_neg hb.le, show -2 * σ₁ = -(2 * σ₁) by ring,
          Real.rpow_neg hr.le]
  rw [mixedPartialAB_zero_left, hev.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
    iteratedDeriv_one_add_mul_rpow k u (-(1 / 2 : ℝ)) (by simp),
    show u ^ k = (-4 : ℝ) ^ k * r ^ (2 * (k : ℝ) * (σ - 2 * σ₁)) by
      dsimp [u]; rw [mul_pow, ← Real.rpow_natCast (r ^ _) k, ← Real.rpow_mul hr.le]
      congr 2; ring,
    mul_zero, add_zero, Real.one_rpow, mul_one, Real.rpow_add hr]; dsimp [c]; ring

/-! ### Proposition 2.1: Fundamental Multiplier Bounds, Origin Expansions, and Non-Vanishing -/

private abbrev prop2_1_bd_pred (σ σ₁ σ₂ α ω : ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
    ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      |mixedPartialAB j m (K t r) a b| ≤ C * Real.exp (-c * r ^ ω * t) *
        r ^ (α + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁))

private abbrev prop2_1_z_pred (σ σ₁ σ₂ α ω : ℝ) (K : ℝ → ℝ → ℝ → ℝ → ℝ) (j m : ℕ) : Prop :=
  ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
    mixedPartialAB j m (K t r) 0 0 = Real.exp (-r ^ ω * t) *
      r ^ (α + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
      ∑ h ∈ range (j + m + 1), C_star h * (r ^ ω * t) ^ h

private lemma kernel_prod_bound_and_zero {σ σ₁ σ₂ : ℝ} (j m : ℕ) (α ω : ℝ)
    (K : ℝ → ℝ → ℝ → ℝ → ℝ) (F E_root : ℝ → ℝ → ℝ → ℝ)
    (hK_eq : ∀ t r a b, K t r a b = F r a b * Real.exp (E_root r a b * t))
    (hK_sc : ∀ {r r₀ : ℝ}, 0 < r → 0 < r₀ → ∀ t a b : ℝ,
      K t r a b = (r / r₀) ^ α * K ((r / r₀) ^ ω * t) r₀
        ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b))
    (hF_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (F r)) lowBox)
    (hE_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (E_root r)) lowBox)
    (hF_bz : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ α F p q ∧ low_z_pred σ σ₁ σ₂ α F p q)
    (hE_bd : ∀ p q : ℕ, exp_bd_pred σ σ₁ σ₂ ω E_root p q)
    (hE_zero : ∀ p q : ℕ, exp_z_pred σ σ₁ σ₂ ω E_root p q) :
    prop2_1_bd_pred σ σ₁ σ₂ α ω K j m ∧ prop2_1_z_pred σ σ₁ σ₂ α ω K j m := by
  choose B₁ hB₁_pos hB₁_bd using fun p q ↦ (hF_bz p q).1
  choose d₁ hd₁_zero using fun p q ↦ (hF_bz p q).2
  choose cE hcE_pos CE hCE_pos hCE_bd using hE_bd; choose CE_star hCE_zero using hE_zero
  have hS_ne : (range (j + 1) ×ˢ range (m + 1)).Nonempty := ⟨(0, 0), by simp⟩
  let c_min := (range (j + 1) ×ˢ range (m + 1)).inf' hS_ne fun idx ↦ cE (j - idx.1) (m - idx.2)
  let C₀ := ∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1),
    (j.choose p : ℝ) * (m.choose q : ℝ) * B₁ p q * CE (j - p) (m - q)
  let C_star : ℕ → ℝ := fun h ↦ ∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1), if h ≤ (j - p) + (m - q)
    then (j.choose p : ℝ) * (m.choose q : ℝ) * d₁ p q * CE_star (j - p) (m - q) h else 0
  have hK_fn (t' r') : K t' r' = fun a' b' ↦ F r' a' b' * Real.exp (E_root r' a' b' * t') :=
    funext fun _ ↦ funext fun _ ↦ hK_eq t' r' _ _
  have hExp_sm (t' r' : ℝ) (hr' : r' ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂)) : ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry fun a' b' ↦ Real.exp (E_root r' a' b' * t')) lowBox :=
    Real.contDiff_exp.comp_contDiffOn ((hE_sm r' hr').mul contDiffOn_const)
  refine ⟨⟨c_min, (lt_inf'_iff hS_ne).mpr fun _ _ ↦ hcE_pos _ _, C₀ + 1,
      add_pos_of_nonneg_of_pos (sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ by
        have := hB₁_pos p q; have := hCE_pos (j - p) (m - q); positivity) zero_lt_one,
      fun r hr t ht a ha b hb ↦ ?_⟩, ⟨C_star, fun {r} hr t ↦ ?_⟩⟩
  · rw [hK_fn t r, mixedPartialAB_mul_on j m (by norm_num : (0 : ℝ) < 1 / 8)
      (hF_sm r hr) (hExp_sm t r hr) ha hb]
    have hce (p : ℕ) (hp : p ≤ j) (q : ℕ) (hq : q ≤ m) :
        Real.exp (-cE (j - p) (m - q) * r ^ ω * t) ≤ Real.exp (-c_min * r ^ ω * t) :=
      Real.exp_le_exp.mpr <| by
        rw [mul_assoc (-cE _ _), mul_assoc (-c_min)]
        exact mul_le_mul_of_nonneg_right (neg_le_neg (inf'_le (b := (p, q)) _ (mem_product.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le hp), mem_range.mpr (Nat.lt_succ_of_le hq)⟩)))
          (mul_nonneg (Real.rpow_nonneg hr.1.le ω) ht)
    refine (leibniz2_rpow_bound j m hr.1 α 0 (2 * (σ₂ - σ₁)) (2 * (σ - 2 * σ₁))
      (fun p q ↦ mixedPartialAB p q (F r) a b)
      (fun p q ↦ mixedPartialAB p q (fun a' b' ↦ Real.exp (E_root r a' b' * t)) a b)
      B₁ (fun p q ↦ CE p q * Real.exp (-c_min * r ^ ω * t)) hB₁_pos
      (fun p _ q _ ↦ (hB₁_bd p q r hr a ha b hb).trans_eq (by congr 2; ring))
      (fun p hp q hq ↦ ((hCE_bd (j - p) (m - q) r hr t ht a ha b hb).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hce p hp q hq)
          (hCE_pos _ _).le) (Real.rpow_nonneg hr.1.le _))).trans_eq
        (by congr 2; ring))).trans ?_
    rw [show (∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1), (j.choose p : ℝ) * (m.choose q : ℝ) *
          B₁ p q * (CE (j - p) (m - q) * Real.exp (-c_min * r ^ ω * t))) =
        C₀ * Real.exp (-c_min * r ^ ω * t) by
          dsimp [C₀]; simp_rw [sum_mul]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
      add_zero, show α + (j : ℝ) * (2 * (σ₂ - σ₁)) + (m : ℝ) * (2 * (σ - 2 * σ₁)) =
        α + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (Real.exp_pos _).le) (Real.rpow_nonneg hr.1.le _)
  · let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
    refine (mixedPartialAB_time_zero_ext_all_pos j m hr₀.1 (by norm_num : (0 : ℝ) < 1 / 8)
      (fun t' ↦ (funext fun p ↦ hK_eq t' r₀ p.1 p.2 :
        Function.uncurry (K t' r₀) = fun p ↦ F r₀ p.1 p.2 * Real.exp (E_root r₀ p.1 p.2 * t')) ▸
          (hF_sm r₀ hr₀).mul (hExp_sm t' r₀ hr₀))
      (fun {r'} hr' t' a b ↦ hK_sc hr' hr₀.1 t' a b) (fun t' ↦ ?_) hr t).trans (by congr 3; ring)
    rw [hK_fn t' r₀, mixedPartialAB_mul_on j m (by norm_num : (0 : ℝ) < 1 / 8)
      (hF_sm r₀ hr₀) (hExp_sm t' r₀ hr₀) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩]
    let T : ℕ → ℕ → ℕ → ℝ := fun p q h ↦ (if h ≤ (j - p) + (m - q) then
      (j.choose p : ℝ) * (m.choose q : ℝ) * d₁ p q * CE_star (j - p) (m - q) h else 0) *
      (r₀ ^ ω * t') ^ h
    trans Real.exp (-r₀ ^ ω * t') * r₀ ^ (α + (j : ℝ) * (2 * (σ₂ - σ₁)) +
        (m : ℝ) * (2 * (σ - 2 * σ₁))) *
        ∑ p ∈ range (j + 1), ∑ q ∈ range (m + 1), ∑ h ∈ range (j + m + 1), T p q h
    · simp_rw [mul_sum]; refine sum_congr rfl fun p hp ↦ sum_congr rfl fun q hq ↦ ?_
      have hexp : r₀ ^ (α + 2 * (p : ℝ) * (σ₂ - σ₁) + 2 * (q : ℝ) * (σ - 2 * σ₁)) *
          r₀ ^ (2 * ((j - p : ℕ) : ℝ) * (σ₂ - σ₁) + 2 * ((m - q : ℕ) : ℝ) * (σ - 2 * σ₁)) =
          r₀ ^ (α + (j : ℝ) * (2 * (σ₂ - σ₁)) + (m : ℝ) * (2 * (σ - 2 * σ₁))) := by
        rw [← Real.rpow_add hr₀.1, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hp)),
          Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hq))]; congr 1; ring
      rw [hd₁_zero p q hr₀.1, hCE_zero (j - p) (m - q) hr₀.1 t', ← show
        (range (j + m + 1)).filter (fun h ↦ h ≤ (j - p) + (m - q)) = range ((j - p) + (m - q) + 1)
          from by ext h; simp only [mem_filter, mem_range]; omega, sum_filter]
      simp_rw [mul_sum]; refine sum_congr rfl fun h _ ↦ ?_; dsimp [T]; split_ifs
      · linear_combination ((j.choose p : ℝ) * (m.choose q : ℝ) * d₁ p q *
          CE_star (j - p) (m - q) h * Real.exp (-r₀ ^ ω * t') * (r₀ ^ ω * t') ^ h) * hexp
      · simp
    · congr 1; simp_rw [fun p ↦ sum_comm (s := range (m + 1)) (t := range (j + m + 1)) (f := T p)]
      rw [sum_comm]; refine sum_congr rfl fun h _ ↦ ?_
      dsimp [C_star, T]; rw [sum_mul]; exact sum_congr rfl fun p _ ↦ (sum_mul _ _ _).symm

private lemma discSqrt_inv_mul_bz {σ σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2)
    (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (α β : ℝ) (hα : -2 * σ₁ + β = α) (R₁ : ℝ → ℝ → ℝ → ℝ)
    (hR₁_sm : ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (R₁ r)) lowBox)
    (hR₁_sc : ∀ {r r₀ : ℝ}, 0 < r → 0 < r₀ → ∀ a b : ℝ, R₁ r a b = (r / r₀) ^ β *
      R₁ r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a) ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b))
    (hR₁_bz : ∀ p q : ℕ, low_bd_pred σ σ₁ σ₂ β R₁ p q ∧ low_z_pred σ σ₁ σ₂ β R₁ p q)
    (p q : ℕ) : low_bd_pred σ σ₁ σ₂ α (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹ * R₁ r a b) p q ∧
      low_z_pred σ σ₁ σ₂ α (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹ * R₁ r a b) p q := by
  simpa only [hα] using prod_2d_bound_and_zero_all p q (-2 * σ₁) β
    (F := fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹ * R₁ r a b) (fun _ _ _ ↦ rfl)
    (fun {r r₀} hr hr₀ a b ↦ by
      rw [discSqrt_inv_scale hr hr₀ a b, hR₁_sc hr hr₀ a b, Real.rpow_add (div_pos hr hr₀)]; ring)
    (fun _ ↦ contDiffOn_discSqrt_inv hσ₁' hσ₂) hR₁_sm
    (discSqrt_inv_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂') hR₁_bz

private lemma prop2_1_all {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    (prop2_1_bd_pred σ σ₁ σ₂ (2 * (σ - 2 * σ₁)) (2 * σ₁) (kernelHat01 σ σ₁ σ₂) j m ∧
     prop2_1_z_pred σ σ₁ σ₂ (2 * (σ - 2 * σ₁)) (2 * σ₁) (kernelHat01 σ σ₁ σ₂) j m) ∧
    (prop2_1_bd_pred σ σ₁ σ₂ 0 (2 * (σ - σ₁)) (kernelHat02 σ σ₁ σ₂) j m ∧
     prop2_1_z_pred σ σ₁ σ₂ 0 (2 * (σ - σ₁)) (kernelHat02 σ σ₁ σ₂) j m) ∧
    (prop2_1_bd_pred σ σ₁ σ₂ (-2 * σ₁) (2 * (σ - σ₁)) (kernelHat11 σ σ₁ σ₂) j m ∧
     prop2_1_z_pred σ σ₁ σ₂ (-2 * σ₁) (2 * (σ - σ₁)) (kernelHat11 σ σ₁ σ₂) j m) ∧
    (prop2_1_bd_pred σ σ₁ σ₂ (-2 * σ₁) (2 * σ₁) (kernelHat12 σ σ₁ σ₂) j m ∧
     prop2_1_z_pred σ σ₁ σ₂ (-2 * σ₁) (2 * σ₁) (kernelHat12 σ σ₁ σ₂) j m) :=
  let hF01 := discSqrt_inv_mul_bz hσ₁ hσ₁' hσ₂ hσ₂' (2 * (σ - 2 * σ₁)) (2 * (σ - σ₁)) (by ring)
    (charRoot1 σ σ₁ σ₂) (fun _ ↦ contDiffOn_charRoot1 hσ₁' hσ₂) (@charRoot1_scale σ σ₁ σ₂)
    (charRoot1_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂')
  let hF02 := discSqrt_inv_mul_bz hσ₁ hσ₁' hσ₂ hσ₂' 0 (2 * σ₁) (by ring)
    (charRoot2 σ σ₁ σ₂) (fun _ ↦ contDiffOn_charRoot2 hσ₁' hσ₂) (@charRoot2_scale σ σ₁ σ₂)
    (charRoot2_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂')
  ⟨kernel_prod_bound_and_zero j m (2 * (σ - 2 * σ₁)) (2 * σ₁) (kernelHat01 σ σ₁ σ₂)
    (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot1 σ σ₁ σ₂ r a b) (charRoot2 σ σ₁ σ₂)
    (kernelHat01_def σ σ₁ σ₂) (@kernelHat01_scale σ σ₁ σ₂)
    (fun _ hr ↦ (contDiffOn_discSqrt_inv hσ₁' hσ₂ hr).mul (contDiffOn_charRoot1 hσ₁' hσ₂ hr))
    (fun _ ↦ contDiffOn_charRoot2 hσ₁' hσ₂) hF01
    (lemma2_3_exp_charRoot2_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot2_zero hσ₁ hσ₁' hσ₂ hσ₂'),
   kernel_prod_bound_and_zero j m 0 (2 * (σ - σ₁)) (kernelHat02 σ σ₁ σ₂)
    (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹ * charRoot2 σ σ₁ σ₂ r a b) (charRoot1 σ σ₁ σ₂)
    (kernelHat02_def σ σ₁ σ₂) (@kernelHat02_scale σ σ₁ σ₂)
    (fun _ hr ↦ (contDiffOn_discSqrt_inv hσ₁' hσ₂ hr).mul (contDiffOn_charRoot2 hσ₁' hσ₂ hr))
    (fun _ ↦ contDiffOn_charRoot1 hσ₁' hσ₂) hF02
    (lemma2_3_exp_charRoot1_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot1_zero hσ₁ hσ₁' hσ₂ hσ₂'),
   kernel_prod_bound_and_zero j m (-2 * σ₁) (2 * (σ - σ₁)) (kernelHat11 σ σ₁ σ₂)
    (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) (charRoot1 σ σ₁ σ₂) (kernelHat11_def σ σ₁ σ₂)
    (@kernelHat11_scale σ σ₁ σ₂) (fun _ ↦ contDiffOn_discSqrt_inv hσ₁' hσ₂)
    (fun _ ↦ contDiffOn_charRoot1 hσ₁' hσ₂) (discSqrt_inv_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot1_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot1_zero hσ₁ hσ₁' hσ₂ hσ₂'),
   kernel_prod_bound_and_zero j m (-2 * σ₁) (2 * σ₁) (kernelHat12 σ σ₁ σ₂)
    (fun r a b ↦ (discSqrt σ σ₁ σ₂ r a b)⁻¹) (charRoot2 σ σ₁ σ₂) (kernelHat12_def σ σ₁ σ₂)
    (@kernelHat12_scale σ σ₁ σ₂) (fun _ ↦ contDiffOn_discSqrt_inv hσ₁' hσ₂)
    (fun _ ↦ contDiffOn_charRoot2 hσ₁' hσ₂) (discSqrt_inv_bound_and_zero_core hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot2_bound hσ₁ hσ₁' hσ₂ hσ₂')
    (lemma2_3_exp_charRoot2_zero hσ₁ hσ₁' hσ₂ hσ₂')⟩

/-- Low-frequency bound for $\widehat{K_0^1}$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem prop2_1_kernelHat01_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) a b| ≤
          C * Real.exp (-c * r ^ (2 * σ₁) * t) *
            r ^ (2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).1.1

/-- Origin expansion for $\widehat{K_0^1}$ at $(0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$. -/
theorem prop2_1_kernelHat01_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (kernelHat01 σ σ₁ σ₂ t r) 0 0 = Real.exp (-r ^ (2 * σ₁) * t) *
        r ^ (2 * (σ - 2 * σ₁) + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).1.2

/-- Low-frequency bound for $\widehat{K_0^2}$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem prop2_1_kernelHat02_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) a b| ≤
          C * Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) := by
  simpa only [prop2_1_bd_pred, zero_add] using (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.1.1

/-- Origin expansion for $\widehat{K_0^2}$ at $(0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$. -/
theorem prop2_1_kernelHat02_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (kernelHat02 σ σ₁ σ₂ t r) 0 0 = Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
        r ^ (2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h := by
  simpa only [prop2_1_z_pred, zero_add] using (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.1.2

/-- Low-frequency bound for $\widehat{K_1^1}$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem prop2_1_kernelHat11_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) a b| ≤
          C * Real.exp (-c * r ^ (2 * (σ - σ₁)) * t) *
            r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.2.1.1

/-- Origin expansion for $\widehat{K_1^1}$ at $(0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$. -/
theorem prop2_1_kernelHat11_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0 = Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
        r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.2.1.2

/-- Low-frequency bound for $\widehat{K_1^2}$ on $(0, \varepsilon^*] \times [0, 1]^2$. -/
theorem prop2_1_kernelHat12_bound {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ r ∈ Set.Ioc 0 (epsStar σ σ₁ σ₂), ∀ t : ℝ, 0 ≤ t →
      ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
        |mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) a b| ≤
          C * Real.exp (-c * r ^ (2 * σ₁) * t) *
            r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.2.2.1

/-- Origin expansion for $\widehat{K_1^2}$ at $(0, 0)$ for all $r > 0$ and
$t \in \mathbb{R}$. -/
theorem prop2_1_kernelHat12_zero {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (j m : ℕ) :
    ∃ C_star : ℕ → ℝ, ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB j m (kernelHat12 σ σ₁ σ₂ t r) 0 0 = Real.exp (-r ^ (2 * σ₁) * t) *
        r ^ (-2 * σ₁ + 2 * (j : ℝ) * (σ₂ - σ₁) + 2 * (m : ℝ) * (σ - 2 * σ₁)) *
        ∑ h ∈ Finset.range (j + m + 1), C_star h * (r ^ (2 * σ₁) * t) ^ h :=
  (prop2_1_all hσ₁ hσ₁' hσ₂ hσ₂' j m).2.2.2.2

private lemma kernelHat11_const_ne_zero {σ σ₁ σ₂ : ℝ} {j m : ℕ} {C_star : ℕ → ℝ} {w : ℝ}
    (hC : ∀ {r : ℝ}, 0 < r → ∀ t : ℝ, mixedPartialAB j m (kernelHat11 σ σ₁ σ₂ t r) 0 0 =
      Real.exp (-r ^ (2 * (σ - σ₁)) * t) * r ^ w *
        ∑ h ∈ range (j + m + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h)
    (hne : mixedPartialAB j m (fun a b ↦ (discSqrt σ σ₁ σ₂ 1 a b)⁻¹) 0 0 ≠ 0) :
    C_star 0 ≠ 0 := by
  have h1 := hC zero_lt_one 0
  have hsum0 : (∑ h ∈ range (j + m + 1), C_star h * if h = 0 then (1 : ℝ) else 0) = C_star 0 := by
    rw [sum_eq_single 0] <;> simp +contextual
  rw [show kernelHat11 σ σ₁ σ₂ 0 1 = fun a b ↦ (discSqrt σ σ₁ σ₂ 1 a b)⁻¹ from
    funext fun _ ↦ funext fun _ ↦ by simp [kernelHat11_def]] at h1
  simp only [mul_zero, Real.exp_zero, Real.one_rpow, one_mul, zero_pow_eq, mul_one, hsum0] at h1
  rwa [← h1]

/-- Non-vanishing $(k, 0)$ polynomial expansion for $\widehat{K_1^1}$ at $(0, 0)$: the constant
term $C^*(0) \ne 0$ for all $k \in \mathbb{N}$
(leading order when $\sigma_2 + \sigma_1 < \sigma$). -/
theorem prop2_1_kernelHat11_zero_k0 {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ C_star : ℕ → ℝ, C_star 0 ≠ 0 ∧ ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB k 0 (kernelHat11 σ σ₁ σ₂ t r) 0 0 =
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) * r ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ₂ - σ₁)) *
          ∑ h ∈ Finset.range (k + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h := by
  obtain ⟨C_star, hC⟩ := prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' k 0
  refine ⟨C_star, kernelHat11_const_ne_zero (j := k) (m := 0) (fun {r} hr t ↦ by
      simpa using hC hr t) ?_, fun {r} hr t ↦ by simpa using hC hr t⟩
  rw [discSqrt_inv_partial_k0_zero σ σ₁ σ₂ k zero_lt_one, Real.one_rpow, mul_one]
  exact mul_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Non-vanishing $(0, k)$ polynomial expansion for $\widehat{K_1^1}$ at $(0, 0)$: the constant
term $C^*(0) \ne 0$ for all $k \in \mathbb{N}$
(leading order when $\sigma_2 + \sigma_1 > \sigma$). -/
theorem prop2_1_kernelHat11_zero_0k {σ σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₁' : σ₁ < σ / 2) (hσ₂ : σ / 2 < σ₂) (hσ₂' : σ₂ ≤ σ) (k : ℕ) :
    ∃ C_star : ℕ → ℝ, C_star 0 ≠ 0 ∧ ∀ {r : ℝ}, 0 < r → ∀ t : ℝ,
      mixedPartialAB 0 k (kernelHat11 σ σ₁ σ₂ t r) 0 0 =
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) * r ^ (-2 * σ₁ + 2 * (k : ℝ) * (σ - 2 * σ₁)) *
          ∑ h ∈ Finset.range (k + 1), C_star h * (r ^ (2 * (σ - σ₁)) * t) ^ h := by
  obtain ⟨C_star, hC⟩ := prop2_1_kernelHat11_zero hσ₁ hσ₁' hσ₂ hσ₂' 0 k
  obtain ⟨c0, hc0_ne, hc0_eq⟩ := discSqrt_inv_partial_0k_zero_ne_zero σ σ₁ σ₂ k
  exact ⟨C_star, kernelHat11_const_ne_zero (j := 0) (m := k) (fun {r} hr t ↦ by
      simpa using hC hr t) (by simpa [hc0_eq zero_lt_one] using hc0_ne),
    fun {r} hr t ↦ by simpa using hC hr t⟩

/-- Non-vanishing diagonal identity for $\widehat{K_1^1}$ at $(0, 0)$ when $\sigma_2 + \sigma_1 =
\sigma$: the homogeneous sum of order $k$ equals
$e^{-r^{2(\sigma - \sigma_1)} t} r^{-2\sigma_1 + 2 k \delta}$ for all $k \in \mathbb{N}$, $r > 0$,
and $t \in \mathbb{R}$. -/
theorem prop2_1_kernelHat11_zero_diag {σ σ₁ σ₂ : ℝ}
    (hσ₁' : σ₁ < σ / 2) (hdiag : σ₂ + σ₁ = σ) (k : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∑ p ∈ Finset.antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t r) 0 0) =
      Real.exp (-r ^ (2 * (σ - σ₁)) * t) * r ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
  have hσ₂ : σ / 2 < σ₂ := (by linarith); have hσ_eq : σ₂ - σ₁ = σ - 2 * σ₁ := by linarith
  have hδ : deltaExp σ σ₁ σ₂ = σ - 2 * σ₁ := deltaExp_eq_of_ge (by linarith)
  let r₀ := epsStar σ σ₁ σ₂ / 2; have hr₀ := epsStar_half_mem σ σ₁ σ₂
  have hsm_box (t' : ℝ) :
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry (kernelHat11 σ σ₁ σ₂ t' r₀)) lowBox :=
    (funext fun p ↦ kernelHat11_def σ σ₁ σ₂ t' r₀ p.1 p.2 : Function.uncurry _ = _) ▸
      contDiffOn_discSqrt_inv_mul_exp hσ₁' hσ₂ hr₀ (contDiffOn_charRoot1 hσ₁' hσ₂ hr₀) t'
  have hr₀_res (t' : ℝ) : (∑ p ∈ antidiagonal k, (1 / ((p.1.factorial : ℝ) *
        (p.2.factorial : ℝ))) * mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t' r₀) 0 0) =
      Real.exp (-r₀ ^ (2 * (σ - σ₁)) * t') * r₀ ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
    obtain ⟨F, hF_sm, hFeq, hFpart⟩ :=
      exists_contDiff_eq_on_box (by norm_num : (0 : ℝ) < 1 / 8) (hsm_box t')
    simp_rw [fun p : ℕ × ℕ ↦ hFpart 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ p.1 p.2]
    set u := r₀ ^ (2 * deltaExp σ σ₁ σ₂)
    have hprod : (∏ i ∈ range k, (-1 - (i : ℝ))) * (-u) ^ k = (k.factorial : ℝ) * u ^ k := by
      induction k with | zero => simp | succ n ih =>
        rw [prod_range_succ, pow_succ, pow_succ, Nat.factorial_succ]; push_cast
        linear_combination ((n : ℝ) + 1) * u * ih
    have hline := iteratedDeriv_affine_line_div_factorial k hF_sm 0 0 1 1 0
    simp only [zero_add, one_pow, mul_one, mul_zero] at hline; rw [← hline]
    have hu1 : r₀ ^ (2 * (σ₂ - σ₁)) = u := by dsimp [u]; rw [hδ, hσ_eq]
    have hu_b : 0 ≤ u ∧ u ≤ 1 := ⟨Real.rpow_nonneg hr₀.1.le _,
      by simpa [u, hδ, hσ_eq] using (low_rpow_bounds hσ₁' hσ₂ hr₀).2.1⟩
    have hev_line : (fun s ↦ F s s) =ᶠ[nhds (0 : ℝ)]
        fun s ↦ Real.exp (-r₀ ^ (2 * (σ - σ₁)) * t') * r₀ ^ (-2 * σ₁) * (1 - u * s)⁻¹ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (⟨by norm_num, by norm_num⟩ :
          (0 : ℝ) ∈ Set.Ioo (-1 / 16 : ℝ) (1 / 16))) fun s hs ↦ by
        have h1pu : 0 < 1 + s * u := by nlinarith [hs.1, hu_b.1, hu_b.2]
        have hsI : s ∈ Set.Ioo (-(1 / 8) / 2 : ℝ) (1 + 1 / 8 / 2) :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hg2 : gamma2 σ σ₁ σ₂ r₀ s s = (1 - s * u) / (1 + s * u) := by
          rw [gamma2_def, show 1 - 4 * s * r₀ ^ (2 * (σ - 2 * σ₁)) * (gamma1 σ₁ σ₂ r₀ s) ^ 2 =
              ((1 - s * u) / (1 + s * u)) ^ 2 by
                rw [gamma1_def, hu1, ← hδ]; field_simp [h1pu.ne']; ring,
            Real.sqrt_sq (div_nonneg (by nlinarith [hs.2, hu_b.1, hu_b.2]) h1pu.le)]
        dsimp only; rw [hFeq s hsI s hsI, kernelHat11_def, charRoot1_def, discSqrt_def,
          gamma1_def, hu1, hg2,
          show -2 * r₀ ^ (2 * (σ - σ₁)) * (1 + s * u)⁻¹ * (1 + (1 - s * u) / (1 + s * u))⁻¹ =
            -r₀ ^ (2 * (σ - σ₁)) by field_simp [h1pu.ne']; ring,
          show r₀ ^ (2 * σ₁) * (1 + s * u) * ((1 - s * u) / (1 + s * u)) =
            r₀ ^ (2 * σ₁) * (1 - u * s) by field_simp [h1pu.ne'],
          mul_inv, show -2 * σ₁ = -(2 * σ₁) by ring, Real.rpow_neg hr₀.1.le]; ring
    rw [show (fun t ↦ F (1 * t) (1 * t)) = fun s ↦ F s s from funext fun _ ↦ by simp,
      hev_line.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      show (fun s : ℝ ↦ (1 - u * s)⁻¹) = fun s ↦ (1 + (-u) * s) ^ (-1 : ℝ) from
        funext fun s ↦ by rw [Real.rpow_neg_one]; ring_nf,
      iteratedDeriv_one_add_mul_rpow k (-u) (-1) (by norm_num), mul_zero, add_zero, Real.one_rpow,
      mul_one, hprod, show u ^ k = r₀ ^ (2 * (k : ℝ) * deltaExp σ σ₁ σ₂) by
        dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.1.le]; congr 1; ring,
      Real.rpow_add hr₀.1]
    dsimp [r₀]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  set t' := (r / r₀) ^ (2 * (σ - σ₁)) * t
  trans (r / r₀) ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) *
      (∑ p ∈ antidiagonal k, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t' r₀) 0 0)
  · rw [mul_sum]; refine sum_congr rfl fun p hp ↦ ?_
    rw [show kernelHat11 σ σ₁ σ₂ t r = fun a b ↦ (r / r₀) ^ (-2 * σ₁) *
          kernelHat11 σ σ₁ σ₂ t' r₀ ((r / r₀) ^ (2 * (σ₂ - σ₁)) * a)
            ((r / r₀) ^ (2 * (σ - 2 * σ₁)) * b) from
          funext fun a ↦ funext fun b ↦ kernelHat11_scale hr hr₀.1 t a b,
      mixedPartialAB_const_mul, mixedPartialAB_scale_zero_on p.1 p.2 (by norm_num) (hsm_box t')]
    have hp_pow : (r / r₀) ^ (-2 * σ₁) * ((r / r₀) ^ (2 * (σ₂ - σ₁))) ^ p.1 *
        ((r / r₀) ^ (2 * (σ - 2 * σ₁))) ^ p.2 =
        (r / r₀) ^ (-2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) := by
      rw [rpow_scale_uv (div_pos hr hr₀.1) (σ₂ - σ₁) (σ - 2 * σ₁) (-2 * σ₁) p.1 p.2, hδ, hσ_eq]
      congr 1; linear_combination 2 * (σ - 2 * σ₁) *
        (by exact_mod_cast mem_antidiagonal.mp hp : (p.1 : ℝ) + (p.2 : ℝ) = (k : ℝ))
    linear_combination ((1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
      mixedPartialAB p.1 p.2 (kernelHat11 σ σ₁ σ₂ t' r₀) 0 0) * hp_pow
  · rw [hr₀_res t', show -r₀ ^ (2 * (σ - σ₁)) * t' = -r ^ (2 * (σ - σ₁)) * t by
      linear_combination -mul_rpow_div_cancel (p := 2 * (σ - σ₁)) (x := t) hr hr₀.1]
    linear_combination Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
      div_rpow_mul_rpow (p := -2 * σ₁ + 2 * (k : ℝ) * deltaExp σ σ₁ σ₂) hr hr₀.1

end

end

end Papers.arxiv_2409_04287
