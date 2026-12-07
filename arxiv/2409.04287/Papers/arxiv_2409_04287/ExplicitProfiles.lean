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

public import Papers.arxiv_2409_04287.MixedPartial

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Explicit First- and Second-Order Asymptotic Profiles and High-Frequency Counterexamples

This module computes the exact zeroth- and first-order mixed partial derivatives at $(a, b) =
(0, 0)$ of the four fundamental Fourier multiplier components $\widehat{K_0^1}, \widehat{K_0^2},
\widehat{K_1^1}, \widehat{K_1^2}$ for all $r > 0$, derives the closed-form expressions for the
first- and second-order asymptotic profile symbols $\mathcal{A}_0^k, \mathcal{A}_1^k$ ($k = 1, 2$)
and $\mathcal{B}_0^k, \mathcal{B}_1^k$ ($k = 1, 2$ at $\sigma_1 = 0$), and establishes genuine
Euclidean-space counterexamples for the typographical exponent slips in `Optimal_Rep` and for the
omitted $\sigma_1 > 0$ requirement on $\mathcal{A}_0^k, \mathcal{A}_1^k$ in `lemma2.6`.

## Main declarations

* `kernelHat01_zero_zero`, `kernelHat02_zero_zero`, `kernelHat11_zero_zero`,
  `kernelHat12_zero_zero`: exact values of $\widehat{K_i^j}(t, r, 0, 0)$ for $r > 0$.
* `mixedPartialAB_one_zero_kernelHat01` .. `mixedPartialAB_one_zero_kernelHat12` and
  `mixedPartialAB_zero_one_kernelHat01` .. `mixedPartialAB_zero_one_kernelHat12`: exact first-order
  partial derivatives $\partial_a \widehat{K_i^j}(t, r, 0, 0)$ and
  $\partial_b \widehat{K_i^j}(t, r, 0, 0)$ for $r > 0$.
* `remark2_1_asympProfileA0_one`, `remark2_1_asympProfileA1_one`,
  `remark2_1_asympProfileA0_two`, `remark2_1_asympProfileA1_two`: closed-form formulas for
  $\mathcal{A}_0^1, \mathcal{A}_1^1, \mathcal{A}_0^2, \mathcal{A}_1^2$.
* `remark2_1_A0_one_typo_counterexample`, `remark2_1_A0_two_typo_counterexample`: counterexamples
  witnessing the two typographical exponent slips in the displayed formulas for $\mathcal{A}_0^1$
  and $\mathcal{A}_0^2$.
* `remark2_2_asympProfileB0_one`, `remark2_2_asympProfileB1_one`,
  `remark2_2_asympProfileB0_two`, `remark2_2_asympProfileB1_two`: closed-form formulas for
  $\mathcal{B}_0^1, \mathcal{B}_1^1, \mathcal{B}_0^2, \mathcal{B}_1^2$ when $\sigma_1 = 0$.
* `lemma2_6_A0_sigma1_zero_unbounded`, `lemma2_6_A1_sigma1_zero_unbounded`,
  `lemma2_6_A1_sigma1_zero_two_unbounded`, `lemma2_6_A1_sigma1_zero_s0_unbounded`: counterexamples
  on `EuclideanSpace ℝ (Fin n)` proving that the high-frequency $L^\infty$ bounds for
  $\mathcal{A}_0^k$ and $\mathcal{A}_1^k$ fail at $\sigma_1 = 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.04287v2`), Section 2.2
(explicit profile calculations in `Optimal_Rep` and the $\sigma_1 = 0$ remark) and Section 3.3
(`lemma2.6` boundary behavior at $\sigma_1 = 0$), formalized under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for details on `remark2_1_A0_one_typo_counterexample`,
`remark2_1_A0_two_typo_counterexample`, and `lemma2_6_A0_sigma1_zero_unbounded` /
`lemma2_6_A1_sigma1_zero_unbounded` / `lemma2_6_A1_sigma1_zero_s0_unbounded`.
-/

namespace Papers.arxiv_2409_04287

public section

noncomputable section

open MeasureTheory

/-! ### Auxiliary Values and First-Order Derivatives of Characteristic Quantities at `(0, 0)` -/

private lemma rpow_sigma1_mul_v {σ σ₁ r : ℝ} (hr : 0 < r) :
    r ^ (2 * σ₁) * r ^ (2 * (σ - 2 * σ₁)) = r ^ (2 * (σ - σ₁)) := by
  rw [← Real.rpow_add hr]
  congr 1
  ring

private lemma rpow_w_eq (σ σ₁ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ (2 * (σ - σ₁)) = r ^ (2 * σ₁) * r ^ (2 * (σ - 2 * σ₁)) :=
  (rpow_sigma1_mul_v hr).symm

private lemma gamma1_zero (σ₁ σ₂ r : ℝ) : gamma1 σ₁ σ₂ r 0 = 1 := by
  rw [gamma1_def]
  simp

private lemma gamma2_b_zero (σ σ₁ σ₂ r a : ℝ) : gamma2 σ σ₁ σ₂ r a 0 = 1 := by
  rw [gamma2_def]
  simp

private lemma charRoot1_zero_zero (σ σ₁ σ₂ r : ℝ) :
    charRoot1 σ σ₁ σ₂ r 0 0 = -r ^ (2 * (σ - σ₁)) := by
  rw [charRoot1_def, gamma1_zero, gamma2_b_zero]
  ring

private lemma charRoot2_zero_zero (σ σ₁ σ₂ r : ℝ) :
    charRoot2 σ σ₁ σ₂ r 0 0 = -r ^ (2 * σ₁) := by
  rw [charRoot2_def, gamma2_b_zero]
  ring

private lemma discSqrt_zero_zero (σ σ₁ σ₂ r : ℝ) :
    discSqrt σ σ₁ σ₂ r 0 0 = r ^ (2 * σ₁) := by
  rw [discSqrt_def, gamma2_b_zero]
  ring

/-- Exact value of $\widehat{K_0^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem kernelHat01_zero_zero (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    kernelHat01 σ σ₁ σ₂ t r 0 0 =
      -r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) := by
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  rw [kernelHat01_def, discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero,
    ← rpow_sigma1_mul_v hr]
  field_simp [hq]

/-- Exact value of $\widehat{K_0^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem kernelHat02_zero_zero (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    kernelHat02 σ σ₁ σ₂ t r 0 0 =
      -Real.exp (-r ^ (2 * (σ - σ₁)) * t) := by
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  rw [kernelHat02_def, discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero]
  field_simp [hq]

/-- Exact value of $\widehat{K_1^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem kernelHat11_zero_zero (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    kernelHat11 σ σ₁ σ₂ t r 0 0 =
      Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁) := by
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  rw [kernelHat11_def, discSqrt_zero_zero, charRoot1_zero_zero, eq_div_iff hq]
  field_simp [hq]

/-- Exact value of $\widehat{K_1^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem kernelHat12_zero_zero (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    kernelHat12 σ σ₁ σ₂ t r 0 0 =
      Real.exp (-r ^ (2 * σ₁) * t) / r ^ (2 * σ₁) := by
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  rw [kernelHat12_def, discSqrt_zero_zero, charRoot2_zero_zero, eq_div_iff hq]
  field_simp [hq]

/-! ### First-Order Partial Derivatives in `a` at `(0, 0)` -/

private lemma hasDerivAt_one_add_mul_zero (u : ℝ) :
    HasDerivAt (fun a : ℝ ↦ 1 + a * u) u 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add 1

private lemma hasDerivAt_gamma1_zero (σ₁ σ₂ r : ℝ) :
    HasDerivAt (fun a ↦ gamma1 σ₁ σ₂ r a) (-r ^ (2 * (σ₂ - σ₁))) 0 := by
  have h := (hasDerivAt_one_add_mul_zero (r ^ (2 * (σ₂ - σ₁)))).inv (by norm_num)
  have hfn : ((fun a : ℝ ↦ 1 + a * r ^ (2 * (σ₂ - σ₁)))⁻¹) =
      fun a ↦ gamma1 σ₁ σ₂ r a := by
    ext a
    simp [gamma1_def]
  rw [hfn] at h
  convert h using 1
  ring

private lemma hasDerivAt_inv_discSqrt_a_zero (σ σ₁ σ₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun a ↦ (discSqrt σ σ₁ σ₂ r a 0)⁻¹)
      (-r ^ (2 * (σ₂ - σ₁)) / r ^ (2 * σ₁)) 0 := by
  set q := r ^ (2 * σ₁)
  set u := r ^ (2 * (σ₂ - σ₁))
  have hq : q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hd : HasDerivAt (fun a ↦ q * (1 + a * u)) (q * u) 0 :=
    (hasDerivAt_one_add_mul_zero u).const_mul q
  have hinv := hd.inv (by simp [hq])
  have hfn : ((fun a : ℝ ↦ q * (1 + a * u))⁻¹) =
      fun a ↦ (discSqrt σ σ₁ σ₂ r a 0)⁻¹ := by
    ext a
    simp [discSqrt_def, gamma2_b_zero, q, u]
  rw [hfn] at hinv
  convert hinv using 1
  simp only [zero_mul, add_zero, mul_one]
  field_simp [hq]

private lemma hasDerivAt_charRoot1_a_zero (σ σ₁ σ₂ r : ℝ) :
    HasDerivAt (fun a ↦ charRoot1 σ σ₁ σ₂ r a 0)
      (r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ₂ - σ₁))) 0 := by
  set w := r ^ (2 * (σ - σ₁))
  have hfn : (fun a ↦ charRoot1 σ σ₁ σ₂ r a 0) = fun a ↦ -w * gamma1 σ₁ σ₂ r a := by
    ext a
    rw [charRoot1_def, gamma2_b_zero]
    dsimp only [w]
    ring
  rw [hfn]
  convert (hasDerivAt_gamma1_zero σ₁ σ₂ r).const_mul (-w) using 1
  ring

private lemma hasDerivAt_charRoot2_a_zero (σ σ₁ σ₂ r : ℝ) :
    HasDerivAt (fun a ↦ charRoot2 σ σ₁ σ₂ r a 0)
      (-r ^ (2 * σ₁) * r ^ (2 * (σ₂ - σ₁))) 0 := by
  set q := r ^ (2 * σ₁)
  set u := r ^ (2 * (σ₂ - σ₁))
  have hfn : (fun a ↦ charRoot2 σ σ₁ σ₂ r a 0) = fun a ↦ -q * (1 + a * u) := by
    ext a
    rw [charRoot2_def, gamma2_b_zero]
    dsimp only [q, u]
    ring
  rw [hfn]
  convert (hasDerivAt_one_add_mul_zero u).const_mul (-q) using 1

private lemma hasDerivAt_exp_charRoot1_a_zero (σ σ₁ σ₂ t r : ℝ) :
    HasDerivAt (fun a ↦ Real.exp (charRoot1 σ σ₁ σ₂ r a 0 * t))
      (t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ₂ - σ₁)) *
        Real.exp (-r ^ (2 * (σ - σ₁)) * t)) 0 := by
  have h1 := ((hasDerivAt_charRoot1_a_zero σ σ₁ σ₂ r).mul_const t).exp
  rw [charRoot1_zero_zero] at h1
  convert h1 using 1
  ring

private lemma hasDerivAt_exp_charRoot2_a_zero (σ σ₁ σ₂ t r : ℝ) :
    HasDerivAt (fun a ↦ Real.exp (charRoot2 σ σ₁ σ₂ r a 0 * t))
      (-t * r ^ (2 * σ₁) * r ^ (2 * (σ₂ - σ₁)) *
        Real.exp (-r ^ (2 * σ₁) * t)) 0 := by
  have h1 := ((hasDerivAt_charRoot2_a_zero σ σ₁ σ₂ r).mul_const t).exp
  rw [charRoot2_zero_zero] at h1
  convert h1 using 1
  ring

private lemma deriv_mul3_zero {F f g h : ℝ → ℝ} {f' g' h' : ℝ}
    (hF : ∀ x, F x = f x * g x * h x)
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) :
    deriv F 0 = (f' * g 0 + f 0 * g') * h 0 + (f 0 * g 0) * h' := by
  have hd := (hf.mul hg).mul hh
  have heq : F = ((f * g) * h) := funext hF
  rw [heq, hd.deriv]
  rfl

private lemma deriv_mul2_zero {F f g : ℝ → ℝ} {f' g' : ℝ}
    (hF : ∀ x, F x = f x * g x)
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    deriv F 0 = f' * g 0 + f 0 * g' := by
  have hd := hf.mul hg
  have heq : F = (f * g) := funext hF
  rw [heq, hd.deriv]

/-- Exact first-order `a`-derivative $\partial_a \widehat{K_0^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_one_zero_kernelHat01 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 1 0 (kernelHat01 σ σ₁ σ₂ t r) 0 0 =
      2 * r ^ (2 * (σ₂ - σ₁)) * r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) +
        t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ₂ - σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) := by
  rw [mixedPartialAB_zero_right, iteratedDeriv_one,
    deriv_mul3_zero (fun a ↦ kernelHat01_def σ σ₁ σ₂ t r a 0)
      (hasDerivAt_inv_discSqrt_a_zero σ σ₁ σ₂ hr)
      (hasDerivAt_charRoot1_a_zero σ σ₁ σ₂ r)
      (hasDerivAt_exp_charRoot2_a_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero, rpow_w_eq σ σ₁ hr]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-- Exact first-order `a`-derivative $\partial_a \widehat{K_0^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_one_zero_kernelHat02 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 1 0 (kernelHat02 σ σ₁ σ₂ t r) 0 0 =
      -t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ₂ - σ₁)) *
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) := by
  rw [mixedPartialAB_zero_right, iteratedDeriv_one,
    deriv_mul3_zero (fun a ↦ kernelHat02_def σ σ₁ σ₂ t r a 0)
      (hasDerivAt_inv_discSqrt_a_zero σ σ₁ σ₂ hr)
      (hasDerivAt_charRoot2_a_zero σ σ₁ σ₂ r)
      (hasDerivAt_exp_charRoot1_a_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-- Exact first-order `a`-derivative $\partial_a \widehat{K_1^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_one_zero_kernelHat11 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 1 0 (kernelHat11 σ σ₁ σ₂ t r) 0 0 =
      -r ^ (2 * (σ₂ - σ₁)) * (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) +
        t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ₂ - σ₁)) *
          (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) := by
  rw [mixedPartialAB_zero_right, iteratedDeriv_one,
    deriv_mul2_zero (fun a ↦ kernelHat11_def σ σ₁ σ₂ t r a 0)
      (hasDerivAt_inv_discSqrt_a_zero σ σ₁ σ₂ hr)
      (hasDerivAt_exp_charRoot1_a_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot1_zero_zero]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]

/-- Exact first-order `a`-derivative $\partial_a \widehat{K_1^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_one_zero_kernelHat12 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 1 0 (kernelHat12 σ σ₁ σ₂ t r) 0 0 =
      -r ^ (2 * (σ₂ - σ₁)) * (Real.exp (-r ^ (2 * σ₁) * t) / r ^ (2 * σ₁)) -
        t * r ^ (2 * (σ₂ - σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) := by
  rw [mixedPartialAB_zero_right, iteratedDeriv_one,
    deriv_mul2_zero (fun a ↦ kernelHat12_def σ σ₁ σ₂ t r a 0)
      (hasDerivAt_inv_discSqrt_a_zero σ σ₁ σ₂ hr)
      (hasDerivAt_exp_charRoot2_a_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot2_zero_zero]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-! ### First-Order Partial Derivatives in `b` at `(0, 0)` -/

private lemma hasDerivAt_gamma2_b_zero (σ σ₁ σ₂ r : ℝ) :
    HasDerivAt (fun b ↦ gamma2 σ σ₁ σ₂ r 0 b) (-2 * r ^ (2 * (σ - 2 * σ₁))) 0 := by
  set v := r ^ (2 * (σ - 2 * σ₁))
  have hfn : (fun b ↦ gamma2 σ σ₁ σ₂ r 0 b) = fun b ↦ Real.sqrt (1 - 4 * v * b) := by
    ext b
    rw [gamma2_def, gamma1_zero]
    congr 1
    dsimp only [v]
    ring
  rw [hfn]
  have hlin : HasDerivAt (fun b : ℝ ↦ 1 - 4 * v * b) (-4 * v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * v)).const_sub 1
  have hsq := hlin.sqrt (by norm_num)
  convert hsq using 1
  simp only [mul_zero, sub_zero, Real.sqrt_one]
  ring

private lemma hasDerivAt_inv_discSqrt_b_zero (σ σ₁ σ₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun b ↦ (discSqrt σ σ₁ σ₂ r 0 b)⁻¹)
      (2 * r ^ (2 * (σ - 2 * σ₁)) / r ^ (2 * σ₁)) 0 := by
  set q := r ^ (2 * σ₁)
  set v := r ^ (2 * (σ - 2 * σ₁))
  have hq : q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  have hd : HasDerivAt (fun b ↦ q * gamma2 σ σ₁ σ₂ r 0 b) (q * (-2 * v)) 0 :=
    (hasDerivAt_gamma2_b_zero σ σ₁ σ₂ r).const_mul q
  have hinv := hd.inv (by rw [gamma2_b_zero]; simp [hq])
  have hfn : ((fun b ↦ q * gamma2 σ σ₁ σ₂ r 0 b)⁻¹) =
      fun b ↦ (discSqrt σ σ₁ σ₂ r 0 b)⁻¹ := by
    ext b
    simp [discSqrt_def, q]
  rw [hfn] at hinv
  convert hinv using 1
  rw [gamma2_b_zero, mul_one]
  field_simp [hq]

private lemma hasDerivAt_charRoot1_b_zero (σ σ₁ σ₂ r : ℝ) :
    HasDerivAt (fun b ↦ charRoot1 σ σ₁ σ₂ r 0 b)
      (-r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ - 2 * σ₁))) 0 := by
  set w := r ^ (2 * (σ - σ₁))
  set v := r ^ (2 * (σ - 2 * σ₁))
  have h1 : HasDerivAt (fun b ↦ 1 + gamma2 σ σ₁ σ₂ r 0 b) (-2 * v) 0 :=
    (hasDerivAt_gamma2_b_zero σ σ₁ σ₂ r).const_add 1
  have hinv := (h1.inv (by rw [gamma2_b_zero]; norm_num)).const_mul (-2 * w)
  have hfn : (fun x ↦ -2 * w * ((fun b ↦ 1 + gamma2 σ σ₁ σ₂ r 0 b)⁻¹ x)) =
      fun b ↦ charRoot1 σ σ₁ σ₂ r 0 b := by
    ext b
    simp [charRoot1_def, gamma1_zero, w]
  rw [hfn] at hinv
  convert hinv using 1
  rw [gamma2_b_zero]
  ring

private lemma hasDerivAt_charRoot2_b_zero (σ σ₁ σ₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun b ↦ charRoot2 σ σ₁ σ₂ r 0 b) (r ^ (2 * (σ - σ₁))) 0 := by
  set q := r ^ (2 * σ₁)
  set v := r ^ (2 * (σ - 2 * σ₁))
  have hfn : (fun b ↦ charRoot2 σ σ₁ σ₂ r 0 b) =
      fun b ↦ -(q / 2) * (1 + gamma2 σ σ₁ σ₂ r 0 b) := by
    ext b
    simp [charRoot2_def, q]
  rw [hfn]
  have h1 : HasDerivAt (fun b ↦ 1 + gamma2 σ σ₁ σ₂ r 0 b) (-2 * v) 0 :=
    (hasDerivAt_gamma2_b_zero σ σ₁ σ₂ r).const_add 1
  convert h1.const_mul (-(q / 2)) using 1
  rw [← rpow_sigma1_mul_v hr]
  ring

private lemma hasDerivAt_exp_charRoot1_b_zero (σ σ₁ σ₂ t r : ℝ) :
    HasDerivAt (fun b ↦ Real.exp (charRoot1 σ σ₁ σ₂ r 0 b * t))
      (-t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ - 2 * σ₁)) *
        Real.exp (-r ^ (2 * (σ - σ₁)) * t)) 0 := by
  have h1 := ((hasDerivAt_charRoot1_b_zero σ σ₁ σ₂ r).mul_const t).exp
  rw [charRoot1_zero_zero] at h1
  convert h1 using 1
  ring

private lemma hasDerivAt_exp_charRoot2_b_zero (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun b ↦ Real.exp (charRoot2 σ σ₁ σ₂ r 0 b * t))
      (t * r ^ (2 * (σ - σ₁)) * Real.exp (-r ^ (2 * σ₁) * t)) 0 := by
  have h1 := ((hasDerivAt_charRoot2_b_zero σ σ₁ σ₂ hr).mul_const t).exp
  rw [charRoot2_zero_zero] at h1
  convert h1 using 1
  ring

/-- Exact first-order `b`-derivative $\partial_b \widehat{K_0^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_zero_one_kernelHat01 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 0 1 (kernelHat01 σ σ₁ σ₂ t r) 0 0 =
      -3 * (r ^ (2 * (σ - 2 * σ₁))) ^ 2 * Real.exp (-r ^ (2 * σ₁) * t) -
        t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) := by
  rw [mixedPartialAB_zero_left, iteratedDeriv_one,
    deriv_mul3_zero (fun b ↦ kernelHat01_def σ σ₁ σ₂ t r 0 b)
      (hasDerivAt_inv_discSqrt_b_zero σ σ₁ σ₂ hr)
      (hasDerivAt_charRoot1_b_zero σ σ₁ σ₂ r)
      (hasDerivAt_exp_charRoot2_b_zero σ σ₁ σ₂ t hr),
    discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero, rpow_w_eq σ σ₁ hr]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-- Exact first-order `b`-derivative $\partial_b \widehat{K_0^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_zero_one_kernelHat02 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 0 1 (kernelHat02 σ σ₁ σ₂ t r) 0 0 =
      -r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * (σ - σ₁)) * t) +
        t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ - 2 * σ₁)) *
          Real.exp (-r ^ (2 * (σ - σ₁)) * t) := by
  rw [mixedPartialAB_zero_left, iteratedDeriv_one,
    deriv_mul3_zero (fun b ↦ kernelHat02_def σ σ₁ σ₂ t r 0 b)
      (hasDerivAt_inv_discSqrt_b_zero σ σ₁ σ₂ hr)
      (hasDerivAt_charRoot2_b_zero σ σ₁ σ₂ hr)
      (hasDerivAt_exp_charRoot1_b_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot1_zero_zero, charRoot2_zero_zero, rpow_w_eq σ σ₁ hr]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-- Exact first-order `b`-derivative $\partial_b \widehat{K_1^1}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_zero_one_kernelHat11 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 0 1 (kernelHat11 σ σ₁ σ₂ t r) 0 0 =
      2 * r ^ (2 * (σ - 2 * σ₁)) * (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) -
        t * r ^ (2 * (σ - σ₁)) * r ^ (2 * (σ - 2 * σ₁)) *
          (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) := by
  rw [mixedPartialAB_zero_left, iteratedDeriv_one,
    deriv_mul2_zero (fun b ↦ kernelHat11_def σ σ₁ σ₂ t r 0 b)
      (hasDerivAt_inv_discSqrt_b_zero σ σ₁ σ₂ hr)
      (hasDerivAt_exp_charRoot1_b_zero σ σ₁ σ₂ t r),
    discSqrt_zero_zero, charRoot1_zero_zero]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]
  ring

/-- Exact first-order `b`-derivative $\partial_b \widehat{K_1^2}(t, r, 0, 0)$ for $r > 0$. -/
theorem mixedPartialAB_zero_one_kernelHat12 (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    mixedPartialAB 0 1 (kernelHat12 σ σ₁ σ₂ t r) 0 0 =
      2 * r ^ (2 * (σ - 2 * σ₁)) * (Real.exp (-r ^ (2 * σ₁) * t) / r ^ (2 * σ₁)) +
        t * r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) := by
  rw [mixedPartialAB_zero_left, iteratedDeriv_one,
    deriv_mul2_zero (fun b ↦ kernelHat12_def σ σ₁ σ₂ t r 0 b)
      (hasDerivAt_inv_discSqrt_b_zero σ σ₁ σ₂ hr)
      (hasDerivAt_exp_charRoot2_b_zero σ σ₁ σ₂ t hr),
    discSqrt_zero_zero, charRoot2_zero_zero, rpow_w_eq σ σ₁ hr]
  have hq : r ^ (2 * σ₁) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hr _)
  field_simp [hq]

/-! ### Explicit First- and Second-Order Asymptotic Profiles $\mathcal{A}_0^k, \mathcal{A}_1^k$ -/

private lemma sum_antidiagonal_one (F : ℕ × ℕ → ℝ) :
    ∑ p ∈ Finset.antidiagonal 1, F p = F (0, 1) + F (1, 0) := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp

/-- Closed-form expression for the first-order asymptotic profile $\mathcal{A}_0^1(t, r)$ for
$r > 0$. -/
theorem remark2_1_asympProfileA0_one (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileA0 σ σ₁ σ₂ 1 t r =
      -r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) +
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) := by
  rw [asympProfileA0_succ, asympProfileA0_zero]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_self one_ne_zero, one_mul, zero_add, mixedPartialAB_zero_zero]
  rw [kernelHat01_zero_zero σ σ₁ σ₂ t hr, kernelHat02_zero_zero σ σ₁ σ₂ t hr]
  ring

/-- Closed-form expression for the first-order asymptotic profile $\mathcal{A}_1^1(t, r)$ for
$r > 0$. -/
theorem remark2_1_asympProfileA1_one (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileA1 σ σ₁ σ₂ 1 t r =
      Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁) -
        Real.exp (-r ^ (2 * σ₁) * t) / r ^ (2 * σ₁) := by
  rw [asympProfileA1_succ, asympProfileA1_zero]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_self one_ne_zero, one_mul, zero_add, mixedPartialAB_zero_zero]
  rw [kernelHat11_zero_zero σ σ₁ σ₂ t hr, kernelHat12_zero_zero σ σ₁ σ₂ t hr]

/-- Closed-form expression for the second-order asymptotic profile $\mathcal{A}_0^2(t, r)$ for
$r > 0$. -/
theorem remark2_1_asympProfileA0_two (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileA0 σ σ₁ σ₂ 2 t r =
      -r ^ (2 * (σ - 2 * σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) *
          (1 - 2 * r ^ (2 * (σ₂ - σ₁)) + 3 * r ^ (2 * (σ - 2 * σ₁))) +
        t * r ^ (2 * (σ - σ₁)) * Real.exp (-r ^ (2 * σ₁) * t) *
          (r ^ (2 * (σ₂ - σ₁)) - r ^ (2 * (σ - 2 * σ₁))) +
        Real.exp (-r ^ (2 * (σ - σ₁)) * t) * (1 + r ^ (2 * (σ - 2 * σ₁))) +
        t * r ^ (2 * (σ - σ₁)) * Real.exp (-r ^ (2 * (σ - σ₁)) * t) *
          (r ^ (2 * (σ₂ - σ₁)) - r ^ (2 * (σ - 2 * σ₁))) := by
  rw [asympProfileA0_succ, remark2_1_asympProfileA0_one σ σ₁ σ₂ t hr, sum_antidiagonal_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_self one_ne_zero, one_mul]
  rw [mixedPartialAB_zero_one_kernelHat01 σ σ₁ σ₂ t hr,
    mixedPartialAB_zero_one_kernelHat02 σ σ₁ σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat01 σ σ₁ σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat02 σ σ₁ σ₂ t hr]
  ring

/-- Closed-form expression for the second-order asymptotic profile $\mathcal{A}_1^2(t, r)$ for
$r > 0$. -/
theorem remark2_1_asympProfileA1_two (σ σ₁ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileA1 σ σ₁ σ₂ 2 t r =
      (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) *
          (1 - r ^ (2 * (σ₂ - σ₁)) + 2 * r ^ (2 * (σ - 2 * σ₁))) +
        t * r ^ (2 * (σ - σ₁)) * (Real.exp (-r ^ (2 * (σ - σ₁)) * t) / r ^ (2 * σ₁)) *
          (r ^ (2 * (σ₂ - σ₁)) - r ^ (2 * (σ - 2 * σ₁))) -
        (Real.exp (-r ^ (2 * σ₁) * t) / r ^ (2 * σ₁)) *
          (1 - r ^ (2 * (σ₂ - σ₁)) + 2 * r ^ (2 * (σ - 2 * σ₁))) -
        t * Real.exp (-r ^ (2 * σ₁) * t) *
          (-r ^ (2 * (σ₂ - σ₁)) + r ^ (2 * (σ - 2 * σ₁))) := by
  rw [asympProfileA1_succ, remark2_1_asympProfileA1_one σ σ₁ σ₂ t hr, sum_antidiagonal_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_self one_ne_zero, one_mul]
  rw [mixedPartialAB_zero_one_kernelHat11 σ σ₁ σ₂ t hr,
    mixedPartialAB_zero_one_kernelHat12 σ σ₁ σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat11 σ σ₁ σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat12 σ σ₁ σ₂ t hr]
  ring

/-- Counterexample witnessing that omitting the factor $t$ in the second exponential of
$\mathcal{A}_0^1(t, r)$ disagrees with `asympProfileA0` under admissible parameters
$(\sigma, \sigma_1, \sigma_2, t, r) = (1, 1/4, 3/4, 2, 1)$. -/
theorem remark2_1_A0_one_typo_counterexample :
    asympProfileA0 1 (1 / 4) (3 / 4) 1 2 1 ≠
      -(1 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ))) *
          Real.exp (-(1 : ℝ) ^ (2 * (1 / 4 : ℝ)) * 2) +
        Real.exp (-(1 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ))) := by
  rw [remark2_1_asympProfileA0_one 1 (1 / 4) (3 / 4) 2 zero_lt_one]
  simp only [Real.one_rpow, neg_mul, one_mul]
  have hlt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Counterexample witnessing that omitting the factor $2$ in the exponent of
$1 + r^{2(\sigma - 2\sigma_1)}$ in $\mathcal{A}_0^2(t, r)$ disagrees with `asympProfileA0` under
admissible parameters $(\sigma, \sigma_1, \sigma_2, t, r) = (1, 1/4, 3/4, 1, 4)$. -/
theorem remark2_1_A0_two_typo_counterexample :
    asympProfileA0 1 (1 / 4) (3 / 4) 2 1 4 ≠
      -(4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ))) *
          Real.exp (-(4 : ℝ) ^ (2 * (1 / 4 : ℝ)) * 1) *
          (1 - 2 * (4 : ℝ) ^ (2 * (3 / 4 - 1 / 4 : ℝ)) +
            3 * (4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ)))) +
        1 * (4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) *
          Real.exp (-(4 : ℝ) ^ (2 * (1 / 4 : ℝ)) * 1) *
          ((4 : ℝ) ^ (2 * (3 / 4 - 1 / 4 : ℝ)) -
            (4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ)))) +
        Real.exp (-(4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) * 1) *
          (1 + (4 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) +
        1 * (4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) *
          Real.exp (-(4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) * 1) *
          ((4 : ℝ) ^ (2 * (3 / 4 - 1 / 4 : ℝ)) -
            (4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ)))) := by
  rw [remark2_1_asympProfileA0_two 1 (1 / 4) (3 / 4) 1 (by norm_num)]
  have hexp : 0 < Real.exp (-(4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) * 1) := Real.exp_pos _
  have hpow : (4 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) < (4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  intro heq
  have hmul : Real.exp (-(4 : ℝ) ^ (2 * (1 - 1 / 4 : ℝ)) * 1) *
      ((4 : ℝ) ^ (2 * (1 - 2 * (1 / 4 : ℝ))) - (4 : ℝ) ^ (1 - 2 * (1 / 4 : ℝ))) = 0 := by
    linarith
  rcases mul_eq_zero.mp hmul with h0 | h0
  · linarith
  · linarith

/-! ### Explicit First- and Second-Order Asymptotic Profiles $\mathcal{B}_0^k, \mathcal{B}_1^k$
at $\sigma_1 = 0$ -/

/-- Closed-form expression for the first-order asymptotic profile $\mathcal{B}_0^1(t, r)$ when
$\sigma_1 = 0$ and $r > 0$. -/
theorem remark2_2_asympProfileB0_one (σ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileB0 σ 0 σ₂ 1 t r = Real.exp (-r ^ (2 * σ) * t) := by
  rw [asympProfileB0_succ, asympProfileB0_zero]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_self one_ne_zero, zero_add, mixedPartialAB_zero_zero]
  rw [kernelHat02_zero_zero σ 0 σ₂ t hr]
  simp

/-- Closed-form expression for the first-order asymptotic profile $\mathcal{B}_1^1(t, r)$ when
$\sigma_1 = 0$ and $r > 0$. -/
theorem remark2_2_asympProfileB1_one (σ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileB1 σ 0 σ₂ 1 t r = Real.exp (-r ^ (2 * σ) * t) := by
  rw [asympProfileB1_succ, asympProfileB1_zero]
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one,
    mul_one, div_self one_ne_zero, one_mul, zero_add, mixedPartialAB_zero_zero]
  rw [kernelHat11_zero_zero σ 0 σ₂ t hr]
  simp

/-- Closed-form expression for the second-order asymptotic profile $\mathcal{B}_0^2(t, r)$ when
$\sigma_1 = 0$ and $r > 0$. -/
theorem remark2_2_asympProfileB0_two (σ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileB0 σ 0 σ₂ 2 t r =
      Real.exp (-r ^ (2 * σ) * t) * (1 + r ^ (2 * σ)) +
        t * r ^ (2 * σ) * Real.exp (-r ^ (2 * σ) * t) *
          (r ^ (2 * σ₂) - r ^ (2 * σ)) := by
  rw [asympProfileB0_succ, remark2_2_asympProfileB0_one σ σ₂ t hr, sum_antidiagonal_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_self one_ne_zero]
  rw [mixedPartialAB_zero_one_kernelHat02 σ 0 σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat02 σ 0 σ₂ t hr]
  simp only [sub_zero, mul_zero]
  ring

/-- Closed-form expression for the second-order asymptotic profile $\mathcal{B}_1^2(t, r)$ when
$\sigma_1 = 0$ and $r > 0$. -/
theorem remark2_2_asympProfileB1_two (σ σ₂ t : ℝ) {r : ℝ} (hr : 0 < r) :
    asympProfileB1 σ 0 σ₂ 2 t r =
      Real.exp (-r ^ (2 * σ) * t) * (1 - r ^ (2 * σ₂) + 2 * r ^ (2 * σ)) +
        t * r ^ (2 * σ) * Real.exp (-r ^ (2 * σ) * t) *
          (r ^ (2 * σ₂) - r ^ (2 * σ)) := by
  rw [asympProfileB1_succ, remark2_2_asympProfileB1_one σ σ₂ t hr, sum_antidiagonal_one]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_self one_ne_zero, one_mul]
  rw [mixedPartialAB_zero_one_kernelHat11 σ 0 σ₂ t hr,
    mixedPartialAB_one_zero_kernelHat11 σ 0 σ₂ t hr]
  simp only [sub_zero, mul_zero, Real.rpow_zero, div_one]
  ring

/-! ### Counterexamples on `EuclideanSpace ℝ (Fin n)` for $\mathcal{A}_0^k, \mathcal{A}_1^k$
at $\sigma_1 = 0$ -/

private lemma not_ae_le_of_large_norm {n : ℕ} (hn : 1 ≤ n)
    {F : ℝ → ℝ} {B R : ℝ} (hR : 0 ≤ R) (hFB : ∀ r : ℝ, R < r → B < F r) :
    ¬ ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), F ‖ξ‖ ≤ B := by
  intro hae
  let i₀ : Fin n := ⟨0, hn⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 i₀
  let ξ₀ : EuclideanSpace ℝ (Fin n) := (R + 1) • e₀
  have hξ₀_norm : ‖ξ₀‖ = R + 1 := by
    rw [norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  let U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball ξ₀ (1 / 2)
  have hsub : U ⊆ {ξ : EuclideanSpace ℝ (Fin n) | ¬ F ‖ξ‖ ≤ B} := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_eq_norm] at hξ
    have htri : ‖ξ₀‖ ≤ ‖ξ‖ + ‖ξ₀ - ξ‖ := norm_le_norm_add_norm_sub' ξ₀ ξ
    rw [norm_sub_rev] at htri
    have hr : R < ‖ξ‖ := by linarith
    exact not_le.mpr (hFB ‖ξ‖ hr)
  have hnull : volume U = 0 := measure_mono_null hsub (ae_iff.mp hae)
  have hempty : U = ∅ := Metric.isOpen_ball.eq_empty_of_measure_zero hnull
  have hmem : ξ₀ ∈ U := Metric.mem_ball_self (by norm_num)
  rw [hempty] at hmem
  exact hmem

private lemma exp_one_mul_exp_neg_one : Real.exp 1 * Real.exp (-1) = 1 := by
  rw [← Real.exp_add]
  simp

private lemma exp_two_mul_exp_neg_two : Real.exp 2 * Real.exp (-2) = 1 := by
  rw [← Real.exp_add]
  simp

private lemma not_exists_ae_weighted_cutoffHigh_le {n : ℕ} (hn : 1 ≤ n)
    {σ σ₁ σ₂ s : ℝ} {g : ℝ → ℝ}
    (hg : ∀ B : ℝ, ∃ R : ℝ, 2 ≤ R ∧ ∀ r : ℝ, R < r → B < r ^ s * |g r|) :
    ¬ ∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖ξ‖ ^ s * |g ‖ξ‖| * cutoffHigh σ σ₁ σ₂ ‖ξ‖ ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨R, hR2, hRB⟩ := hg B
  refine not_ae_le_of_large_norm hn
    (F := fun r ↦ r ^ s * |g r| * cutoffHigh σ σ₁ σ₂ r)
    (B := B) (R := R) (by linarith) (fun r hr ↦ ?_) hB
  have hr1 : 1 ≤ r := by linarith
  have hcut : cutoffHigh σ σ₁ σ₂ r = 1 :=
    cutoffHigh_eq_one_of_ge σ σ₁ σ₂ ((epsStar_le_one σ σ₁ σ₂).trans hr1)
  rw [hcut, mul_one]
  exact hRB r hr

/-- Counterexample showing that for $n \ge 1$, $\sigma \ge 1$, $s \ge 0$, and $\sigma_1 = 0$,
the high-frequency profile $\|\xi\|^s |\mathcal{A}_0^1(1, \|\xi\|)| \chi_{\mathrm{H}}(\|\xi\|)$
is not essentially bounded on $\mathbb{R}^n$. -/
theorem lemma2_6_A0_sigma1_zero_unbounded {n : ℕ} (hn : 1 ≤ n)
    {σ s : ℝ} (hσ : 1 ≤ σ) (hs : 0 ≤ s) (σ₂ : ℝ) :
    ¬ ∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖ξ‖ ^ s * |asympProfileA0 σ 0 σ₂ 1 1 ‖ξ‖| * cutoffHigh σ 0 σ₂ ‖ξ‖ ≤ B := by
  refine not_exists_ae_weighted_cutoffHigh_le hn fun B ↦ ?_
  refine ⟨max 2 ((max B 0 + 2) * Real.exp 1), le_max_left _ _, fun r hr ↦ ?_⟩
  have hR2 : 2 ≤ max 2 ((max B 0 + 2) * Real.exp 1) := le_max_left _ _
  have hRB : (max B 0 + 2) * Real.exp 1 ≤ max 2 ((max B 0 + 2) * Real.exp 1) := le_max_right _ _
  have hr_pos : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hrs : 1 ≤ r ^ s := Real.one_le_rpow hr1 hs
  have hrpow : r ≤ r ^ (2 * σ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr1 (show (1 : ℝ) ≤ 2 * σ by linarith)
  have hexp_le : Real.exp (-r ^ (2 * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hA0 : asympProfileA0 σ 0 σ₂ 1 1 r =
      -r ^ (2 * σ) * Real.exp (-1) + Real.exp (-r ^ (2 * σ)) := by
    rw [remark2_1_asympProfileA0_one σ 0 σ₂ 1 hr_pos]
    simp
  have he1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hr_exp : max B 0 + 2 < r * Real.exp (-1) := by
    calc max B 0 + 2
        = (max B 0 + 2) * (Real.exp 1 * Real.exp (-1)) := by
          rw [exp_one_mul_exp_neg_one, mul_one]
      _ = ((max B 0 + 2) * Real.exp 1) * Real.exp (-1) := by ring
      _ ≤ max 2 ((max B 0 + 2) * Real.exp 1) * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right hRB (le_of_lt he1_pos)
      _ < r * Real.exp (-1) := mul_lt_mul_of_pos_right hr he1_pos
  have hrpow_exp : r * Real.exp (-1) ≤ r ^ (2 * σ) * Real.exp (-1) :=
    mul_le_mul_of_nonneg_right hrpow (le_of_lt he1_pos)
  have habs : max B 0 + 1 < |asympProfileA0 σ 0 σ₂ 1 1 r| := by
    rw [abs_of_neg (by linarith [le_max_right B 0])]
    linarith
  have hprod : |asympProfileA0 σ 0 σ₂ 1 1 r| ≤ r ^ s * |asympProfileA0 σ 0 σ₂ 1 1 r| :=
    le_mul_of_one_le_left (abs_nonneg _) hrs
  linarith [le_max_left B 0]

/-- Counterexample showing that for $n \ge 1$, $\sigma \ge 1$, $s = 1$, and $\sigma_1 = 0$, the
weighted high-frequency profile $\|\xi\|^1 |\mathcal{A}_1^1(1, \|\xi\|)| \chi_{\mathrm{H}}(\|\xi\|)$
is not essentially bounded on $\mathbb{R}^n$. -/
theorem lemma2_6_A1_sigma1_zero_unbounded {n : ℕ} (hn : 1 ≤ n)
    {σ : ℝ} (hσ : 1 ≤ σ) (σ₂ : ℝ) :
    ¬ ∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖ξ‖ ^ (1 : ℝ) * |asympProfileA1 σ 0 σ₂ 1 1 ‖ξ‖| * cutoffHigh σ 0 σ₂ ‖ξ‖ ≤ B := by
  refine not_exists_ae_weighted_cutoffHigh_le hn fun B ↦ ?_
  set R : ℝ := max 2 ((max B 0 + 1) * Real.exp 2)
  refine ⟨R, le_max_left _ _, fun r hr ↦ ?_⟩
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRB : (max B 0 + 1) * Real.exp 2 ≤ R := le_max_right _ _
  have hr_pos : 0 < r := by linarith
  have hrpow : 2 ≤ r ^ (2 * σ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r)
      (show (1 : ℝ) ≤ 2 * σ by linarith)
    rw [Real.rpow_one] at h
    linarith
  have hexp_le : Real.exp (-r ^ (2 * σ)) ≤ Real.exp (-2) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_gap : Real.exp (-2 : ℝ) ≤ Real.exp (-1 : ℝ) - Real.exp (-2 : ℝ) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmul : Real.exp (-2 : ℝ) * 2 ≤ Real.exp (-2 : ℝ) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left he1 (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add, show (-2 : ℝ) + 1 = -1 by ring] at hmul
    linarith
  have hA1 : asympProfileA1 σ 0 σ₂ 1 1 r = Real.exp (-r ^ (2 * σ)) - Real.exp (-1) := by
    rw [remark2_1_asympProfileA1_one σ 0 σ₂ 1 hr_pos]
    simp
  have habs : Real.exp (-2 : ℝ) ≤ |asympProfileA1 σ 0 σ₂ 1 1 r| := by
    rw [abs_of_neg (by linarith [Real.exp_pos (-2 : ℝ)])]
    linarith
  have he2_pos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  have hr_exp : max B 0 + 1 < r * Real.exp (-2) := by
    calc max B 0 + 1
        = (max B 0 + 1) * (Real.exp 2 * Real.exp (-2)) := by
          rw [exp_two_mul_exp_neg_two, mul_one]
      _ = ((max B 0 + 1) * Real.exp 2) * Real.exp (-2) := by ring
      _ ≤ R * Real.exp (-2) := mul_le_mul_of_nonneg_right hRB (le_of_lt he2_pos)
      _ < r * Real.exp (-2) := mul_lt_mul_of_pos_right hr he2_pos
  have hprod : r * Real.exp (-2) ≤ r ^ (1 : ℝ) * |asympProfileA1 σ 0 σ₂ 1 1 r| := by
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left habs (le_of_lt hr_pos)
  linarith [le_max_left B 0]

/-- Counterexample showing that for $n \ge 1$, $1 \le \sigma$, $\sigma_2 \le \sigma$, $s \ge 0$,
and $\sigma_1 = 0$, the second-order high-frequency profile
$\|\xi\|^s |\mathcal{A}_1^2(1, \|\xi\|)| \chi_{\mathrm{H}}(\|\xi\|)$ is not essentially bounded
on $\mathbb{R}^n$ (even at $s = 0$). -/
theorem lemma2_6_A1_sigma1_zero_two_unbounded {n : ℕ} (hn : 1 ≤ n)
    {σ σ₂ s : ℝ} (hσ : 1 ≤ σ) (hσ₂ : σ₂ ≤ σ) (hs : 0 ≤ s) :
    ¬ ∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖ξ‖ ^ s * |asympProfileA1 σ 0 σ₂ 2 1 ‖ξ‖| * cutoffHigh σ 0 σ₂ ‖ξ‖ ≤ B := by
  refine not_exists_ae_weighted_cutoffHigh_le hn fun B ↦ ?_
  set R : ℝ := max 2 ((max B 0 + 4) * Real.exp 1)
  refine ⟨R, le_max_left _ _, fun r hr ↦ ?_⟩
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRB : (max B 0 + 4) * Real.exp 1 ≤ R := le_max_right _ _
  have hr_pos : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hrs : 1 ≤ r ^ s := Real.one_le_rpow hr1 hs
  have hrpow : r ≤ r ^ (2 * σ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr1 (show (1 : ℝ) ≤ 2 * σ by linarith)
  have hσ₂_le_σ : r ^ (2 * σ₂) ≤ r ^ (2 * σ) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hrσ₂_nonneg : 0 ≤ r ^ (2 * σ₂) := le_of_lt (Real.rpow_pos_of_pos hr_pos _)
  have hexp_le_one : Real.exp (-r ^ (2 * σ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmul_exp_le_one : r ^ (2 * σ) * Real.exp (-r ^ (2 * σ)) ≤ 1 := by
    have h1 : r ^ (2 * σ) ≤ Real.exp (r ^ (2 * σ)) := by
      linarith [Real.add_one_le_exp (r ^ (2 * σ))]
    calc r ^ (2 * σ) * Real.exp (-r ^ (2 * σ))
        ≤ Real.exp (r ^ (2 * σ)) * Real.exp (-r ^ (2 * σ)) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hA1 : asympProfileA1 σ 0 σ₂ 2 1 r =
      Real.exp (-r ^ (2 * σ)) * (1 - r ^ (2 * σ₂) + 2 * r ^ (2 * σ)) +
        r ^ (2 * σ) * Real.exp (-r ^ (2 * σ)) * (r ^ (2 * σ₂) - r ^ (2 * σ)) -
        Real.exp (-1) * (1 - 2 * r ^ (2 * σ₂) + 3 * r ^ (2 * σ)) := by
    rw [remark2_1_asympProfileA1_two σ 0 σ₂ 1 hr_pos]
    simp only [sub_zero, mul_zero, Real.rpow_zero, div_one, mul_one, one_mul]
    ring
  have hterm1 : Real.exp (-r ^ (2 * σ)) * (1 - r ^ (2 * σ₂) + 2 * r ^ (2 * σ)) ≤ 3 := by
    have hsplit : Real.exp (-r ^ (2 * σ)) * (1 - r ^ (2 * σ₂) + 2 * r ^ (2 * σ)) =
        Real.exp (-r ^ (2 * σ)) - Real.exp (-r ^ (2 * σ)) * r ^ (2 * σ₂) +
          2 * (r ^ (2 * σ) * Real.exp (-r ^ (2 * σ))) := by ring
    have hnonneg : 0 ≤ Real.exp (-r ^ (2 * σ)) * r ^ (2 * σ₂) :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) hrσ₂_nonneg
    linarith
  have hterm2 : r ^ (2 * σ) * Real.exp (-r ^ (2 * σ)) * (r ^ (2 * σ₂) - r ^ (2 * σ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _)))
      (by linarith)
  have he1_pos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
  have hterm3 : (1 + r) * Real.exp (-1) ≤
      Real.exp (-1) * (1 - 2 * r ^ (2 * σ₂) + 3 * r ^ (2 * σ)) := by
    have hpoly : 1 + r ≤ 1 - 2 * r ^ (2 * σ₂) + 3 * r ^ (2 * σ) := by linarith
    calc (1 + r) * Real.exp (-1)
        = Real.exp (-1) * (1 + r) := mul_comm _ _
      _ ≤ Real.exp (-1) * (1 - 2 * r ^ (2 * σ₂) + 3 * r ^ (2 * σ)) :=
          mul_le_mul_of_nonneg_left hpoly (le_of_lt he1_pos)
  have hr_exp : max B 0 + 4 < r * Real.exp (-1) := by
    calc max B 0 + 4
        = (max B 0 + 4) * (Real.exp 1 * Real.exp (-1)) := by
          rw [exp_one_mul_exp_neg_one, mul_one]
      _ = ((max B 0 + 4) * Real.exp 1) * Real.exp (-1) := by ring
      _ ≤ R * Real.exp (-1) := mul_le_mul_of_nonneg_right hRB (le_of_lt he1_pos)
      _ < r * Real.exp (-1) := mul_lt_mul_of_pos_right hr he1_pos
  have habs : max B 0 + 1 < |asympProfileA1 σ 0 σ₂ 2 1 r| := by
    rw [abs_of_neg (by linarith [le_max_right B 0])]
    linarith
  have hprod : |asympProfileA1 σ 0 σ₂ 2 1 r| ≤ r ^ s * |asympProfileA1 σ 0 σ₂ 2 1 r| :=
    le_mul_of_one_le_left (abs_nonneg _) hrs
  linarith [le_max_left B 0]

/-- Concrete specialization at $(\sigma, \sigma_1, \sigma_2, k, s, t) = (1, 0, 1, 2, 0, 1)$
showing that $|\mathcal{A}_1^2(1, \|\xi\|)| \chi_{\mathrm{H}}(\|\xi\|)$ is not essentially bounded
on $\mathbb{R}^n$ even for unweighted $L^2$ ($s = 0$). -/
theorem lemma2_6_A1_sigma1_zero_s0_unbounded {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ B : ℝ, ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      ‖ξ‖ ^ (0 : ℝ) * |asympProfileA1 1 0 1 2 1 ‖ξ‖| * cutoffHigh 1 0 1 ‖ξ‖ ≤ B :=
  lemma2_6_A1_sigma1_zero_two_unbounded hn le_rfl le_rfl le_rfl

end

end

end Papers.arxiv_2409_04287
