module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.DiscreteSumLimits
public import Papers.arxiv_2410_20929.XiRegularization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Thermodynamic-Limit Analysis of the Second-Order Discrete Sum $S_2$

Formalization of the $S_2$ portion of Appendix A of Sant'Ana and Liu (`arXiv:2410.20929v4`):
the regularized sum $S_{2,\mathrm{reg}}$, the contact-term sum $S_{2,\mathrm{const}}$, the exact
Basel identity $\sum_{j \in \mathbb{Z}} (j - 1/2)^{-2} = \pi^2$ yielding
$S_{2,\mathrm{const}} = \frac{1}{4} f(\lambda_\ell)$, the Cauchy principal value derivative
identity for $\partial_q \Xi(x, t, q)$, and the $O(1/L)$ continuum limit
$L\bigl(S_2 - \frac{1}{4} f(\lambda_\ell)\bigr) \to \frac{1}{2\pi}\partial_q \Xi(x, t, q)$
under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter MeasureTheory Set
open scoped BigOperators Topology

/-! ### 1. Second-Order Discrete Sums $S_{2,\mathrm{reg}}$, $S_{2,\mathrm{const}}$, and $S_2$ -/

/-- Regularized $O(1/L)$-rescaled part of $S_2$:
$S_{2,\mathrm{reg}} = \frac{1}{L}\sum'_{j\in\mathbb{Z}}
\frac{f(\mu_j) - f(\lambda_\ell)}{(\mu_j - \lambda_\ell)^2}$. -/
def tgSumS2Reg (L x t : ℝ) (l : ℤ) : ℂ :=
  (1 / (L : ℂ)) * ∑' j : ℤ,
    (tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l)) /
      ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2
/-- Unapplied defining equation for `tgSumS2Reg`. -/
theorem tgSumS2Reg_def : tgSumS2Reg = fun (L x t : ℝ) (l : ℤ) ↦
    (1 / (L : ℂ)) * ∑' j : ℤ,
      (tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l)) /
        ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl
/-- Evaluation of `tgSumS2Reg`. -/
@[simp] theorem tgSumS2Reg_apply (L x t : ℝ) (l : ℤ) : tgSumS2Reg L x t l =
    (1 / (L : ℂ)) * ∑' j : ℤ,
      (tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l)) /
        ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl
/-- Contact-term part of $S_2$:
$S_{2,\mathrm{const}} = \frac{1}{L^2}\sum'_{j\in\mathbb{Z}}
\frac{f(\lambda_\ell)}{(\mu_j - \lambda_\ell)^2}$. -/
def tgSumS2Const (L x t : ℝ) (l : ℤ) : ℂ :=
  (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeLambda L l) /
    ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2
/-- Unapplied defining equation for `tgSumS2Const`. -/
theorem tgSumS2Const_def : tgSumS2Const = fun (L x t : ℝ) (l : ℤ) ↦
    (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeLambda L l) /
      ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl
/-- Evaluation of `tgSumS2Const`. -/
@[simp] theorem tgSumS2Const_apply (L x t : ℝ) (l : ℤ) : tgSumS2Const L x t l =
    (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeLambda L l) /
      ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl
/-- Second-order discrete sum $S_2 = \frac{1}{L^2}\sum'_{j\in\mathbb{Z}}
\frac{f(\mu_j)}{(\mu_j - \lambda_\ell)^2}$. -/
def tgSumS2 (L x t : ℝ) (l : ℤ) : ℂ :=
  (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeMu L j) /
    ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2
/-- Unapplied defining equation for `tgSumS2`. -/
theorem tgSumS2_def : tgSumS2 = fun (L x t : ℝ) (l : ℤ) ↦
    (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeMu L j) /
      ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl
/-- Evaluation of `tgSumS2`. -/
@[simp] theorem tgSumS2_apply (L x t : ℝ) (l : ℤ) : tgSumS2 L x t l =
    (1 / (L : ℂ) ^ 2) * ∑' j : ℤ, tgOscillatoryFn x t (tgLatticeMu L j) /
      ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 := by rfl

/-! ### 2. Basel Contact Term and Exact Additive Decomposition -/

private lemma inv_add_half_sq_eq (n : ℕ) :
    (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2 = (4 : ℝ) * ((1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) := by
  have h1 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  have h2 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast at h2 ⊢; field_simp [h1, h2]; ring

private lemma summable_inv_add_half_sq_nat :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2) := by
  have hs_odd : Summable (fun n : ℕ ↦ (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective fun _ _ h ↦ by omega
  simpa only [← inv_add_half_sq_eq] using hs_odd.mul_left 4

private lemma summable_inv_sub_half_sq_int :
    Summable (fun j : ℤ ↦ (1 : ℝ) / ((j : ℝ) - 1 / 2) ^ 2) := by
  rw [← (Equiv.addRight (1 : ℤ)).summable_iff]
  refine Summable.of_nat_of_neg_add_one (f := fun j : ℤ ↦ (1 : ℝ) / (((j + 1 : ℤ) : ℝ) - 1 / 2) ^ 2)
    ?_ ?_
  · exact summable_inv_add_half_sq_nat.congr fun n ↦ by push_cast; ring
  · exact summable_inv_add_half_sq_nat.congr fun n ↦ by push_cast; ring

/-- Exact Basel-derived half-integer sum $\sum_{j \in \mathbb{Z}} (j - 1/2)^{-2} = \pi^2$. -/
theorem tsum_inv_sub_half_sq : (∑' j : ℤ, (1 : ℝ) / ((j : ℝ) - 1 / 2) ^ 2) = Real.pi ^ 2 := by
  let f : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hs_z : Summable f := hasSum_zeta_two.summable
  have hfe : (fun n : ℕ ↦ f (2 * n)) = fun n : ℕ ↦ (1 / 4 : ℝ) * f n := by
    ext n; dsimp only [f]; push_cast; ring
  have hs_even : Summable (fun n : ℕ ↦ f (2 * n)) := by rw [hfe]; exact hs_z.mul_left (1 / 4)
  have hs_odd : Summable (fun n : ℕ ↦ f (2 * n + 1)) := hs_z.comp_injective fun _ _ h ↦ by omega
  have hsum_even : ∑' n : ℕ, f (2 * n) = Real.pi ^ 2 / 24 := by
    rw [hfe, tsum_mul_left, hasSum_zeta_two.tsum_eq]; ring
  have hsum_odd : ∑' n : ℕ, f (2 * n + 1) = Real.pi ^ 2 / 8 := by
    have hsplit := tsum_even_add_odd (f := f) hs_even hs_odd
    rw [hasSum_zeta_two.tsum_eq, hsum_even] at hsplit; linarith
  have hsum_half : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2 = Real.pi ^ 2 / 2 := by
    rw [show (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2) = fun n : ℕ ↦ 4 * f (2 * n + 1) from
      funext inv_add_half_sq_eq, tsum_mul_left, hsum_odd]; ring
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ ↦ (1 : ℝ) / ((j : ℝ) - 1 / 2) ^ 2)]
  change (∑' j : ℤ, (1 : ℝ) / (((j + 1 : ℤ) : ℝ) - 1 / 2) ^ 2) = Real.pi ^ 2
  have hpos : (fun n : ℕ ↦ (1 : ℝ) / (((((n : ℤ) + 1 : ℤ) : ℝ) - 1 / 2) ^ 2)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2 := by ext n; push_cast; ring
  have hneg : (fun n : ℕ ↦ (1 : ℝ) / (((((-(n + 1 : ℤ) + 1 : ℤ) : ℝ) - 1 / 2) ^ 2))) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1 / 2) ^ 2 := by ext n; push_cast; ring
  rw [tsum_of_nat_of_neg_add_one (f := fun j : ℤ ↦ (1 : ℝ) / (((j + 1 : ℤ) : ℝ) - 1 / 2) ^ 2)
    (by rw [hpos]; exact summable_inv_add_half_sq_nat)
    (by rw [hneg]; exact summable_inv_add_half_sq_nat)]
  simp only [hpos, hneg, hsum_half]; ring

private lemma summable_tgSumS2_term {L : ℝ} (hL : L ≠ 0) (l : ℤ)
    (g : ℤ → ℂ) {C : ℝ} (hC : ∀ j : ℤ, ‖g j‖ ≤ C) :
    Summable (fun j : ℤ ↦ g j / ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2) := by
  have hshift : Summable (fun j : ℤ ↦ (1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) ^ 2) :=
    (((Equiv.subRight l).summable_iff).mpr summable_inv_sub_half_sq_int).congr fun j ↦ by
      simp only [Function.comp_apply, Equiv.subRight_apply]; push_cast; ring
  refine Summable.of_norm_bounded (hshift.mul_left (max C 0 * (L / (2 * Real.pi)) ^ 2)) fun j ↦ ?_
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    tgLatticeMu_sub_tgLatticeLambda, mul_pow]
  have h2piL : (2 * Real.pi / L) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL)
  rw [show ‖g j‖ / ((2 * Real.pi / L) ^ 2 * ((j : ℝ) - (l : ℝ) - 1 / 2) ^ 2) =
      (‖g j‖ * (L / (2 * Real.pi)) ^ 2) * ((1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) ^ 2) by
    field_simp [h2piL, hL, Real.pi_ne_zero]]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((hC j).trans (le_max_left _ _)) (sq_nonneg _)) (by positivity)

/-- Exact contact-term evaluation $S_{2,\mathrm{const}} = \frac{1}{4} f(\lambda_\ell)$. -/
theorem tgSumS2Const_eq {L : ℝ} (hL : L ≠ 0) (x t : ℝ) (l : ℤ) :
    tgSumS2Const L x t l = (1 / 4 : ℂ) * tgOscillatoryFn x t (tgLatticeLambda L l) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [tgSumS2Const_apply]
  have hterm : (fun j : ℤ ↦ tgOscillatoryFn x t (tgLatticeLambda L l) /
        ((tgLatticeMu L j - tgLatticeLambda L l : ℝ) : ℂ) ^ 2) =
      fun j : ℤ ↦ (tgOscillatoryFn x t (tgLatticeLambda L l) *
        ((L : ℂ) ^ 2 / (4 * (Real.pi : ℂ) ^ 2))) *
        (((1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) := by
    ext j; rw [tgLatticeMu_sub_tgLatticeLambda]; push_cast
    have hne : ((j : ℂ) - (l : ℂ) - 1 / 2) ≠ 0 := by
      simpa [Int.cast_sub] using Complex.ofReal_ne_zero.mpr (int_sub_half_ne_zero (j - l))
    field_simp [hLc, hpi, hne]; ring
  rw [hterm, tsum_mul_left, ← Complex.ofReal_tsum]
  have hshift : (∑' j : ℤ, (1 : ℝ) / ((j : ℝ) - (l : ℝ) - 1 / 2) ^ 2) = Real.pi ^ 2 := by
    rw [← tsum_inv_sub_half_sq,
      ← (Equiv.subRight l).tsum_eq (fun k : ℤ ↦ (1 : ℝ) / ((k : ℝ) - 1 / 2) ^ 2)]
    exact tsum_congr fun j ↦ by simp only [Equiv.subRight_apply]; push_cast; ring
  rw [hshift]; push_cast; field_simp [hLc, hpi]

/-- Exact additive decomposition
$S_2 = \frac{1}{L} S_{2,\mathrm{reg}} + \frac{1}{4} f(\lambda_\ell)$. -/
theorem tgSumS2_eq_add {L : ℝ} (hL : L ≠ 0) (x t : ℝ) (l : ℤ) :
    tgSumS2 L x t l =
      (1 / (L : ℂ)) * tgSumS2Reg L x t l +
      (1 / 4 : ℂ) * tgOscillatoryFn x t (tgLatticeLambda L l) := by
  rw [← tgSumS2Const_eq hL x t l, tgSumS2_apply, tgSumS2Reg_apply, tgSumS2Const_apply,
    ← mul_assoc, show (1 / (L : ℂ)) * (1 / (L : ℂ)) = 1 / (L : ℂ) ^ 2 by ring, ← mul_add]
  congr 1
  have hs1 := summable_tgSumS2_term hL l
    (fun j ↦ tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l))
    (C := 2) fun j ↦ (norm_sub_le _ _).trans
      (by rw [norm_tgOscillatoryFn, norm_tgOscillatoryFn]; norm_num)
  have hs2 := summable_tgSumS2_term hL l (fun _ ↦ tgOscillatoryFn x t (tgLatticeLambda L l))
    (C := 1) fun _ ↦ (norm_tgOscillatoryFn _ _ _).le
  rw [← hs1.tsum_add hs2]
  exact tsum_congr fun j ↦ by rw [← add_div, sub_add_cancel]

/-! ### 3. Cauchy Principal Value Derivative Identity for $\partial_q \Xi$ -/

private lemma tendsto_intervalIntegral_oscillatory_shifted {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ k in (q - R)..(q + R), tgOscillatoryFn x t k)
      atTop (𝓝 (tgUpsilon x t)) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) := by
    fun_prop
  have heven : ∀ B : ℝ,
      (∫ u in (-B)..B, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) =
        2 * ∫ u in (0 : ℝ)..B, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2) := fun B ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-B) 0) (hcont.intervalIntegrable 0 B)]
    have hneg := intervalIntegral.integral_comp_neg
      (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) (a := (0 : ℝ)) (b := B)
    simp only [Complex.ofReal_neg, neg_sq, neg_zero] at hneg; rw [hneg]; ring
  have hhalf : Tendsto (fun B : ℝ ↦ ∫ u in (0 : ℝ)..B,
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) atTop (𝓝 (tgUpsilon 0 t / 2)) := by
    have h0 := (tendsto_intervalIntegral_upsilon ht 0).const_mul (1 / 2 : ℂ)
    rw [show (1 / 2 : ℂ) * tgUpsilon 0 t = tgUpsilon 0 t / 2 by ring] at h0
    refine h0.congr fun B ↦ ?_
    rw [show (∫ k in (-B)..B, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 -
        Complex.I * ((0 : ℝ) : ℂ) * k)) =
      ∫ u in (-B)..B, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2) from
        intervalIntegral.integral_congr fun _ _ ↦ by simp, heven B]; ring
  set c : ℝ := x / (2 * t)
  have hsum := (hhalf.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c - q)))).add
    (hhalf.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := q - c))))
  rw [add_halves] at hsum
  have hmul := hsum.const_mul (Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))))
  rw [show Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) * tgUpsilon 0 t =
      tgUpsilon x t by rw [tgUpsilon_apply, tgUpsilon_apply]; simp [mul_comm]] at hmul
  refine hmul.congr fun R ↦ ?_; dsimp only [Function.comp_apply, id_eq]
  have hsq : ∀ k : ℝ, tgOscillatoryFn x t k =
      Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) *
        Complex.exp (Complex.I * (t : ℂ) * ((k - c : ℝ) : ℂ) ^ 2) := fun k ↦ by
    rw [tgOscillatoryFn_apply, ← Complex.exp_add]; congr 1; dsimp only [c]; push_cast
    field_simp [htc]; ring
  simp_rw [hsq, intervalIntegral.integral_const_mul]; congr 1
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) c (a := q - R) (b := q + R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (q - R - c) 0) (hcont.intervalIntegrable 0 (q + R - c))]
  have hneg := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) (a := (0 : ℝ)) (b := R + (c - q))
  simp only [Complex.ofReal_neg, neg_sq, neg_zero] at hneg
  rw [hneg, show -(R + (c - q)) = q - R - c by ring, show R + (q - c) = q + R - c by ring]

/-- Iterated Cauchy principal value identity for the derivative $\partial_q \Xi(x, t, q)$ via
integration by parts on $(q - R, q - \varepsilon) \cup (q + \varepsilon, q + R)$. -/
theorem cauchyPV_deriv_tgXi_iterated {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R ≥ R₀, ∃ ε₀ ∈ Set.Ioo 0 R, ∀ ε ∈ Set.Ioo 0 ε₀,
      ‖((∫ k in (q - R)..(q - ε),
            (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2) +
          (∫ k in (q + ε)..(q + R),
            (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2)) -
        deriv (fun q' ↦ tgXi x t q') q‖ < δ := by
  intro δ hδ
  let H : ℝ → ℂ := fun k ↦ -(tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ)
  have hf_cont : Continuous (fun k : ℝ ↦ tgOscillatoryFn x t k) := by
    rw [funext fun k ↦ tgOscillatoryFn_apply x t k]; fun_prop
  have hibp : ∀ a b : ℝ, (∀ k ∈ Set.uIcc a b, k ≠ q) →
      (∫ k in a..b, (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2) =
        (H b - H a) + (2 * Complex.I * (t : ℂ)) * (∫ k in a..b, tgOscillatoryFn x t k) +
        (Complex.I * ((2 * t * q - x : ℝ) : ℂ)) *
          (∫ k in a..b, tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) := by
    intro a b hne
    have hne_c : ∀ k ∈ Set.uIcc a b, ((k - q : ℝ) : ℂ) ≠ 0 :=
      fun k hk ↦ Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hne k hk))
    have hderiv_H : ∀ k ∈ Set.uIcc a b, HasDerivAt H
        ((tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2 -
          (2 * Complex.I * (t : ℂ) * tgOscillatoryFn x t k +
            Complex.I * ((2 * t * q - x : ℝ) : ℂ) *
              (tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)))) k := fun k hk ↦ by
      have hkq : ((k - q : ℝ) : ℂ) ≠ 0 := hne_c k hk
      have hkq' : (k : ℂ) - (q : ℂ) ≠ 0 := by simpa [Complex.ofReal_sub] using hkq
      have hnum : HasDerivAt (fun u : ℝ ↦ -(tgOscillatoryFn x t u - tgOscillatoryFn x t q))
          (-(Complex.I * ((2 * t * k - x : ℝ) : ℂ) * tgOscillatoryFn x t k)) k :=
        ((hasDerivAt_tgOscillatoryFn x t k).sub_const _).neg
      have hden : HasDerivAt (fun u : ℝ ↦ ((u - q : ℝ) : ℂ)) 1 k := by
        simpa [Complex.ofReal_sub] using (Complex.ofRealCLM.hasDerivAt (x := k)).sub_const (q : ℂ)
      refine (hnum.div hden hkq).congr_deriv ?_
      push_cast; field_simp [hkq']; ring
    have hint1 : IntervalIntegrable
        (fun k ↦ (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2)
        volume a b :=
      (ContinuousOn.div (hf_cont.continuousOn.sub continuousOn_const)
        ((by fun_prop : ContinuousOn (fun k : ℝ ↦ ((k - q : ℝ) : ℂ)) _).pow 2)
        (fun k hk ↦ pow_ne_zero 2 (hne_c k hk))).intervalIntegrable
    have hint2 := hf_cont.intervalIntegrable (μ := volume) a b
    have hint3 : IntervalIntegrable (fun k ↦ tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ))
        volume a b := (ContinuousOn.div hf_cont.continuousOn (by fun_prop) hne_c).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_H
      (hint1.sub ((hint2.const_mul _).add (hint3.const_mul _)))
    rw [intervalIntegral.integral_sub hint1 ((hint2.const_mul _).add (hint3.const_mul _)),
      intervalIntegral.integral_add (hint2.const_mul _) (hint3.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    linear_combination hftc
  set c₁ : ℝ := 2 * |t| + 1; have hc₁ : 0 < c₁ := by dsimp only [c₁]; positivity
  set c₂ : ℝ := |2 * t * q - x| + 1; have hc₂ : 0 < c₂ := by dsimp only [c₂]; positivity
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp (tendsto_intervalIntegral_oscillatory_shifted ht x q)
    (δ / (4 * c₁)) (by positivity)
  obtain ⟨R₂, hR₂⟩ := cauchyPV_tgXi_iterated ht x q (δ / (4 * c₂)) (by positivity)
  refine ⟨max (max R₁ R₂) (max 1 (16 / δ)), by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_trans (le_max_left 1 _) (le_max_right _ _)) hR)
  have hR_big : 16 / δ ≤ R := le_trans (le_trans (le_max_right 1 _) (le_max_right _ _)) hR
  have hU_dist := hR₁ R (le_trans (le_trans (le_max_left R₁ R₂) (le_max_left _ _)) hR)
  rw [dist_eq_norm] at hU_dist
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hR₂ R (le_trans (le_trans (le_max_right R₁ R₂) (le_max_left _ _)) hR)
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := tendsto_osc_boundary_symm x t q (δ / 8) (by positivity)
  set ε₀ : ℝ := min (min ε₁ ε₂) (min (R / 2) (δ / (16 * c₁)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min hε₁_pos hε₂_pos) (lt_min (half_pos hR_pos) (by positivity))
  have hε₀_lt_R : ε₀ < R :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hR_pos)
  refine ⟨ε₀, ⟨hε₀_pos, hε₀_lt_R⟩, fun ε hε ↦ ?_⟩
  have hε_lt_R : ε < R := lt_trans hε.2 hε₀_lt_R
  rw [hibp (q - R) (q - ε) (fun k hk ↦ by rw [Set.uIcc_of_le (by linarith)] at hk; linarith [hk.2,
      hε.1]),
    hibp (q + ε) (q + R) (fun k hk ↦ by rw [Set.uIcc_of_le (by linarith)] at hk; linarith [hk.1,
      hε.1]),
    deriv_tgXi x ht q]
  have hf_split : (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t k) +
        (∫ k in (q + ε)..(q + R), tgOscillatoryFn x t k) =
      (∫ k in (q - R)..(q + R), tgOscillatoryFn x t k) -
        ∫ k in (q - ε)..(q + ε), tgOscillatoryFn x t k := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (q - R) (q - ε))
      (hf_cont.intervalIntegrable (μ := volume) (q - ε) (q + ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) (q - R) (q + ε))
      (hf_cont.intervalIntegrable (μ := volume) (q + ε) (q + R))
    linear_combination h1 + h2
  set IU := ∫ k in (q - R)..(q + R), tgOscillatoryFn x t k
  set Ie := ∫ k in (q - ε)..(q + ε), tgOscillatoryFn x t k
  set IX := (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) +
    ∫ k in (q + ε)..(q + R), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)
  have hrearr :
      ((H (q - ε) - H (q - R)) +
          2 * Complex.I * (t : ℂ) * (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t k) +
          Complex.I * ((2 * t * q - x : ℝ) : ℂ) *
            (∫ k in (q - R)..(q - ε), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) +
        ((H (q + R) - H (q + ε)) +
          2 * Complex.I * (t : ℂ) * (∫ k in (q + ε)..(q + R), tgOscillatoryFn x t k) +
          Complex.I * ((2 * t * q - x : ℝ) : ℂ) *
            (∫ k in (q + ε)..(q + R), tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)))) -
      (Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgXi x t q +
        2 * Complex.I * (t : ℂ) * tgUpsilon x t) =
      ((H (q - ε) - H (q + ε)) + (H (q + R) - H (q - R))) +
      (2 * Complex.I * (t : ℂ) * (IU - tgUpsilon x t) - 2 * Complex.I * (t : ℂ) * Ie) +
      Complex.I * ((2 * t * q - x : ℝ) : ℂ) * (IX - tgXi x t q) := by
    dsimp only [IU, Ie, IX]; linear_combination 2 * Complex.I * (t : ℂ) * hf_split
  rw [hrearr]
  have hb1a : ‖H (q - ε) - H (q + ε)‖ < δ / 8 := by
    have hε_in : ε ∈ Set.Ioo 0 ε₂ :=
      ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
    simpa only [H, show q - ε - q = -ε by ring, show q + ε - q = ε by ring] using hε₂ ε hε_in
  have hb1b : ‖H (q + R) - H (q - R)‖ ≤ δ / 4 := by
    have hbd : ∀ s : ℝ, |s| = R → ‖H (q + s)‖ ≤ 2 / R := fun s hs ↦ by
      dsimp only [H]
      rw [norm_div, norm_neg, show q + s - q = s by ring, Complex.norm_real, Real.norm_eq_abs, hs]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (by rw [norm_tgOscillatoryFn, norm_tgOscillatoryFn]; norm_num)) hR_pos.le
    calc ‖H (q + R) - H (q - R)‖ ≤ 2 / R + 2 / R := (norm_sub_le _ _).trans (add_le_add
          (hbd R (abs_of_pos hR_pos))
          (by simpa [sub_eq_add_neg] using hbd (-R) (by rw [abs_neg, abs_of_pos hR_pos])))
      _ = 4 / R := by ring
      _ ≤ 4 / (16 / δ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hR_big
      _ = δ / 4 := by field_simp [hδ.ne']; ring
  have h2t_norm : ‖2 * Complex.I * (t : ℂ)‖ = 2 * |t| := by
    rw [norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.norm_I, mul_one]
  have hb2a : ‖2 * Complex.I * (t : ℂ) * (IU - tgUpsilon x t)‖ < δ / 4 := by
    rw [norm_mul, h2t_norm]
    exact (mul_le_mul_of_nonneg_right (by dsimp only [c₁]; linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hU_dist hc₁).trans_eq (by field_simp [hc₁.ne']))
  have hb2b : ‖2 * Complex.I * (t : ℂ) * Ie‖ ≤ δ / 8 := by
    rw [norm_mul, h2t_norm]
    have hint_bd : ‖Ie‖ ≤ 2 * ε := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := q - ε)
        (b := q + ε) (f := tgOscillatoryFn x t) fun k _ ↦ (norm_tgOscillatoryFn x t k).le
      rwa [show q + ε - (q - ε) = 2 * ε by ring, abs_of_pos (mul_pos two_pos hε.1), one_mul] at h
    have hε_bd : ε ≤ δ / (16 * c₁) := hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc 2 * |t| * ‖Ie‖ ≤ c₁ * (2 * ε) := by gcongr; dsimp only [c₁]; linarith
      _ ≤ c₁ * (2 * (δ / (16 * c₁))) := by gcongr
      _ = δ / 8 := by field_simp [hc₁.ne']; ring
  have hb3 : ‖Complex.I * ((2 * t * q - x : ℝ) : ℂ) * (IX - tgXi x t q)‖ < δ / 4 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcongr : ∀ a b : ℝ, (∫ k in a..b, tgOscillatoryFn x t k / ((k - q : ℝ) : ℂ)) =
        ∫ k in a..b, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
          ((k - q : ℝ) : ℂ) := fun a b ↦ intervalIntegral.integral_congr fun k _ ↦ by
      rw [tgOscillatoryFn_apply]; congr 2; push_cast; ring
    dsimp only [IX]; rw [hcongr, hcongr]
    have hPV := hε₁ ε ⟨hε.1, lt_of_lt_of_le hε.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    exact (mul_le_mul_of_nonneg_right (by dsimp only [c₂]; linarith) (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hPV hc₂).trans_eq (by field_simp [hc₂.ne']))
  refine ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sub_le _ _))) le_rfl)).trans_lt ?_
  linarith

/-! ### 4. Second-Order Regularized Difference Quotient and Continuum Limit of $S_2$ -/

private def oscSecondQuot (x t q u : ℝ) : ℂ :=
  if u = 0 then
    (1 / 2 : ℂ) * ((2 * Complex.I * (t : ℂ) - ((2 * t * q - x : ℝ) : ℂ) ^ 2) *
      tgOscillatoryFn x t q)
  else
    (tgOscillatoryFn x t (q + u) - tgOscillatoryFn x t q -
      Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgOscillatoryFn x t q * (u : ℂ)) / ((u : ℂ) ^ 2)

private lemma oscSecondQuot_eq_integral (x t q u : ℝ) :
    oscSecondQuot x t q u =
      ∫ s in (0 : ℝ)..1,
        ((1 - s : ℝ) : ℂ) *
          ((2 * Complex.I * (t : ℂ) - ((2 * t * (q + s * u) - x : ℝ) : ℂ) ^ 2) *
            tgOscillatoryFn x t (q + s * u)) := by
  dsimp only [oscSecondQuot]; split_ifs with hu
  · subst hu; simp only [mul_zero, add_zero, intervalIntegral.integral_mul_const]
    have h1 : ∫ s in (0 : ℝ)..1, ((1 - s : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [intervalIntegral.integral_ofReal]
      have hid : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 1 :=
        continuous_id.intervalIntegrable (μ := volume) 0 1
      have : ∫ s in (0 : ℝ)..1, (1 - s : ℝ) = 1 / 2 := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const hid]; simp; norm_num
      rw [this]; push_cast; rfl
    rw [h1]
  · have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    let f' : ℝ → ℂ := fun k ↦ Complex.I * ((2 * t * k - x : ℝ) : ℂ) * tgOscillatoryFn x t k
    let f'' : ℝ → ℂ := fun k ↦
      (2 * Complex.I * (t : ℂ) - ((2 * t * k - x : ℝ) : ℂ) ^ 2) * tgOscillatoryFn x t k
    have hf'_deriv : ∀ k : ℝ, HasDerivAt f' (f'' k) k := fun k ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ Complex.I * ((2 * t * r - x : ℝ) : ℂ))
          (2 * Complex.I * (t : ℂ)) k := by
        have h1 : HasDerivAt (fun r : ℝ ↦ Complex.I * (2 * (t : ℂ) * (r : ℂ) - (x : ℂ)))
            (Complex.I * (2 * (t : ℂ) * 1)) k :=
          (((Complex.ofRealCLM.hasDerivAt (x := k)).const_mul (2 * (t : ℂ))).sub_const
            (x : ℂ)).const_mul Complex.I
        exact (h1.congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by push_cast; rfl)).congr_deriv (by ring)
      refine (hlin.mul (hasDerivAt_tgOscillatoryFn x t k)).congr_deriv ?_
      dsimp only [f'']; ring_nf; rw [Complex.I_sq]; ring
    let G : ℝ → ℂ := fun s ↦
      ((1 - s : ℝ) : ℂ) * f' (q + s * u) / (u : ℂ) + tgOscillatoryFn x t (q + s * u) / (u : ℂ) ^ 2
    have hG_deriv : ∀ s : ℝ, HasDerivAt G (((1 - s : ℝ) : ℂ) * f'' (q + s * u)) s := fun s ↦ by
      have haff : HasDerivAt (fun r : ℝ ↦ q + r * u) u s := by
        simpa using ((hasDerivAt_id s).mul_const u).const_add q
      have h1s : HasDerivAt (fun r : ℝ ↦ ((1 - r : ℝ) : ℂ)) (-1) s := by
        simpa [Complex.ofReal_sub] using (Complex.ofRealCLM.hasDerivAt (x := s)).const_sub (1 : ℂ)
      have hf'c : HasDerivAt (fun r : ℝ ↦ f' (q + r * u)) ((u : ℂ) * f'' (q + s * u)) s :=
        ((hf'_deriv (q + s * u)).scomp (h := fun r ↦ q + r * u) s haff).congr_deriv
          (by simp only [Complex.real_smul])
      have hfc : HasDerivAt (fun r : ℝ ↦ tgOscillatoryFn x t (q + r * u))
          ((u : ℂ) * f' (q + s * u)) s :=
        ((hasDerivAt_tgOscillatoryFn x t (q + s * u)).scomp
          (h := fun r ↦ q + r * u) s haff).congr_deriv (by simp only [Complex.real_smul]; rfl)
      refine (((h1s.mul hf'c).div_const (u : ℂ)).add (hfc.div_const ((u : ℂ) ^ 2))).congr_deriv ?_
      field_simp [huc]; ring
    have hcont : Continuous (fun s : ℝ ↦ ((1 - s : ℝ) : ℂ) * f'' (q + s * u)) := by
      dsimp only [f'']; simp_rw [tgOscillatoryFn_apply]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
      (hcont.intervalIntegrable (μ := volume) 0 1)]
    dsimp only [G, f']
    simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_div, zero_add, one_mul, sub_zero,
      Complex.ofReal_one, add_zero]
    field_simp [huc]; ring

private lemma continuous_oscSecondQuot (x t : ℝ) :
    Continuous (Function.uncurry (oscSecondQuot x t)) := by
  rw [show Function.uncurry (oscSecondQuot x t) = fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..1,
      ((1 - s : ℝ) : ℂ) * ((2 * Complex.I * (t : ℂ) -
        ((2 * t * (p.1 + s * p.2) - x : ℝ) : ℂ) ^ 2) * tgOscillatoryFn x t (p.1 + s * p.2)) from
    funext fun ⟨q, u⟩ ↦ oscSecondQuot_eq_integral ..]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by simp_rw [tgOscillatoryFn_apply]; fun_prop) 0 1

private lemma tendsto_integral_oscSecondQuot {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ u in (-R)..R, oscSecondQuot x t q u)
      atTop (𝓝 (deriv (fun q' ↦ tgXi x t q') q)) := by
  have h0 := tendsto_integral_of_punctured (g := oscSecondQuot x t q) (c := 0)
    ((continuous_oscSecondQuot x t).comp (continuous_const.prodMk continuous_id))
    (L := deriv (fun q' ↦ tgXi x t q') q) fun δ hδ ↦ by
      obtain ⟨R₀, hR₀_pos, hR₀⟩ := cauchyPV_deriv_tgXi_iterated ht x q δ hδ
      refine ⟨R₀, hR₀_pos, fun R hR ↦ ?_⟩; obtain ⟨ε₀, hε₀_mem, hε₀⟩ := hR₀ R hR
      refine ⟨ε₀, hε₀_mem, fun ε hε ↦ ?_⟩; have hε_lt_R : ε < R := lt_trans hε.2 hε₀_mem.2
      simp only [zero_sub, zero_add]
      let c : ℂ := Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgOscillatoryFn x t q
      have hpt : ∀ a b : ℝ, (∀ u ∈ Set.uIcc a b, u ≠ 0) →
          (∫ u in a..b, oscSecondQuot x t q u) =
            (∫ u in a..b, (tgOscillatoryFn x t (q + u) - tgOscillatoryFn x t q) / ((u : ℂ) ^ 2)) -
              ∫ u in a..b, c / (u : ℂ) := fun a b hne ↦ by
        have hf_cont : Continuous (fun u : ℝ ↦ tgOscillatoryFn x t (q + u)) := by
          simp_rw [tgOscillatoryFn_apply]; fun_prop
        have hne_c : ∀ u ∈ Set.uIcc a b, (u : ℂ) ≠ 0 :=
          fun u hu ↦ Complex.ofReal_ne_zero.mpr (hne u hu)
        have hi1 : IntervalIntegrable (fun u : ℝ ↦
            (tgOscillatoryFn x t (q + u) - tgOscillatoryFn x t q) / (u : ℂ) ^ 2) volume a b :=
          (ContinuousOn.div (hf_cont.continuousOn.sub continuousOn_const)
            (Complex.continuous_ofReal.continuousOn.pow 2)
            (fun u hu ↦ pow_ne_zero 2 (hne_c u hu))).intervalIntegrable
        have hi2 : IntervalIntegrable (fun u : ℝ ↦ c / (u : ℂ)) volume a b :=
          (ContinuousOn.div continuousOn_const
            Complex.continuous_ofReal.continuousOn hne_c).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        dsimp only [oscSecondQuot, c]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hne u hu))]; field_simp [hne_c u hu]
      have hodd : (∫ u in (-R)..(-ε), c / (u : ℂ)) + ∫ u in ε..R, c / (u : ℂ) = 0 := by
        have hneg := intervalIntegral.integral_comp_neg (fun u : ℝ ↦ c / (u : ℂ)) (a := ε) (b := R)
        simp only [Complex.ofReal_neg, div_neg, intervalIntegral.integral_neg] at hneg
        rw [← hneg, neg_add_cancel]
      have hshift : ∀ a b : ℝ,
          (∫ u in a..b, (tgOscillatoryFn x t (q + u) - tgOscillatoryFn x t q) / ((u : ℂ) ^ 2)) =
          ∫ k in (a + q)..(b + q),
            (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2 := fun a b ↦ by
        rw [← intervalIntegral.integral_comp_add_right
          (fun k : ℝ ↦ (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2)
          q (a := a) (b := b)]
        exact intervalIntegral.integral_congr fun u _ ↦ by rw [add_sub_cancel_right, add_comm u q]
      have hPV_eq : (∫ u in (-R)..(-ε), oscSecondQuot x t q u) +
            (∫ u in ε..R, oscSecondQuot x t q u) =
          (∫ k in (q - R)..(q - ε),
              (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2) +
          (∫ k in (q + ε)..(q + R),
              (tgOscillatoryFn x t k - tgOscillatoryFn x t q) / ((k - q : ℝ) : ℂ) ^ 2) := by
        rw [hpt (-R) (-ε) (fun u hu ↦ by rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.2,
          hε.1]),
          hpt ε R (fun u hu ↦ by rw [Set.uIcc_of_le (by linarith)] at hu; linarith [hu.1, hε.1]),
          hshift (-R) (-ε), hshift ε R, show -R + q = q - R by ring, show -ε + q = q - ε by ring,
          show ε + q = q + ε by ring, show R + q = q + R by ring]
        linear_combination -hodd
      rw [hPV_eq]; exact hε₀ ε hε
  simpa only [zero_sub, zero_add] using h0

private lemma tsum_tail_inv_sub_half_sq_le {M : ℕ} (hM : 1 ≤ M) :
    (∑' j : {j : ℤ // j ∉ Finset.Icc (1 - (M : ℤ)) M}, (1 : ℝ) / ((j.1 : ℝ) - 1 / 2) ^ 2) ≤
      2 / (M : ℝ) := by
  have htele : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ))
      (1 / (M : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ n : ℕ, (∑ k ∈ Finset.range n,
            ((1 : ℝ) / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ))) =
          1 / (M : ℝ) - 1 / ((n + M : ℕ) : ℝ) := fun n ↦ by
        simpa [Nat.add_assoc, Nat.add_comm 1 M] using
          Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ)) n
      simp_rw [hpart]
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n + M : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat M))
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    · intro k; exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.le_succ (k + M)))
  have hle_pt : ∀ k : ℕ, (1 : ℝ) / (((k + M : ℕ) : ℝ) + 1 / 2) ^ 2 ≤
      (1 : ℝ) / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ) := fun k ↦ by
    have hkM : (0 : ℝ) < ((k + M : ℕ) : ℝ) := by positivity
    rw [show (1 : ℝ) / ((k + M : ℕ) : ℝ) - 1 / ((k + M + 1 : ℕ) : ℝ) =
        1 / (((k + M : ℕ) : ℝ) * (((k + M : ℕ) : ℝ) + 1)) by push_cast; field_simp; ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hs_nat : Summable (fun k : ℕ ↦ (1 : ℝ) / (((k + M : ℕ) : ℝ) + 1 / 2) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_pt htele.summable
  have hsum_nat : (∑' k : ℕ, (1 : ℝ) / (((k + M : ℕ) : ℝ) + 1 / 2) ^ 2) ≤ 1 / (M : ℝ) := by
    rw [← htele.tsum_eq]; exact hs_nat.tsum_le_tsum hle_pt htele.summable
  let e : ℤ ≃ {j : ℤ // j ∉ Finset.Icc (1 - (M : ℤ)) M} :=
    { toFun := fun k ↦
        if hk : 0 ≤ k then ⟨k + (M : ℤ) + 1, by rw [Finset.mem_Icc]; omega⟩
        else ⟨k + 1 - (M : ℤ), by rw [Finset.mem_Icc]; omega⟩
      invFun := fun j ↦
        if (M : ℤ) < j.1 then j.1 - (M : ℤ) - 1 else j.1 - 1 + (M : ℤ)
      left_inv := fun k ↦ by dsimp only; split_ifs <;> simp_all <;> omega
      right_inv := fun ⟨j, hj⟩ ↦ by
        rw [Finset.mem_Icc] at hj; dsimp only; split_ifs <;> (ext; dsimp only; omega) }
  rw [← e.tsum_eq]
  have hpos : (fun n : ℕ ↦ (1 : ℝ) / (((e (n : ℤ)).1 : ℝ) - 1 / 2) ^ 2) =
      fun n : ℕ ↦ (1 : ℝ) / (((n + M : ℕ) : ℝ) + 1 / 2) ^ 2 := by
    ext n; dsimp only [e, Equiv.coe_fn_mk]; split_ifs <;> [ (push_cast; ring) ; omega ]
  have hneg : (fun n : ℕ ↦ (1 : ℝ) / (((e (-(n + 1 : ℤ))).1 : ℝ) - 1 / 2) ^ 2) =
      fun n : ℕ ↦ (1 : ℝ) / (((n + M : ℕ) : ℝ) + 1 / 2) ^ 2 := by
    ext n; dsimp only [e, Equiv.coe_fn_mk]; split_ifs <;> [ omega ; (push_cast; ring) ]
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ ↦ (1 : ℝ) / (((e k).1 : ℝ) - 1 / 2) ^ 2)
    (by rw [hpos]; exact hs_nat) (by rw [hneg]; exact hs_nat), hpos, hneg]
  calc (∑' n : ℕ, (1 : ℝ) / (((n + M : ℕ) : ℝ) + 1 / 2) ^ 2) +
        (∑' n : ℕ, (1 : ℝ) / (((n + M : ℕ) : ℝ) + 1 / 2) ^ 2)
      ≤ 1 / (M : ℝ) + 1 / (M : ℝ) := add_le_add hsum_nat hsum_nat
    _ = 2 / (M : ℝ) := by ring

/-- Thermodynamic continuum limit of the $O(1/L)$-rescaled regularized sum $S_{2,\mathrm{reg}}$:
$S_{2,\mathrm{reg}}(L, x, t, \ell(L)) \to \frac{1}{2\pi}\partial_q \Xi(x, t, q)$ as
$L \to +\infty$ with $\lambda_{\ell(L)} \to q$. -/
theorem tendsto_tgSumS2Reg {t : ℝ} (ht : t ≠ 0) (x q : ℝ) (lSeq : ℝ → ℤ)
    (hlSeq : Tendsto (fun L : ℝ ↦ tgLatticeLambda L (lSeq L)) atTop (𝓝 q)) :
    Tendsto (fun L : ℝ ↦ tgSumS2Reg L x t (lSeq L)) atTop
      (𝓝 ((1 / (2 * (Real.pi : ℂ))) * deriv (fun q' ↦ tgXi x t q') q)) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hint_lim : Tendsto (fun R : ℝ ↦
        (1 / (2 * (Real.pi : ℂ))) * ∫ u in (-R)..R, oscSecondQuot x t q u)
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * deriv (fun q' ↦ tgXi x t q') q)) :=
    (tendsto_integral_oscSecondQuot ht x q).const_mul _
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hint_lim (δ / 3) (by positivity)
  set R : ℝ := max (max R₁ 1) (12 / (Real.pi * δ))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) (le_max_left _ _))
  have hI_dist : ‖(1 / (2 * (Real.pi : ℂ))) * (∫ u in (-R)..R, oscSecondQuot x t q u) -
      (1 / (2 * (Real.pi : ℂ))) * deriv (fun q' ↦ tgXi x t q') q‖ < δ / 3 := by
    simpa [dist_eq_norm] using hR₁ R (le_trans (le_max_left R₁ 1) (le_max_left _ _))
  have hfloor := tendsto_floor_mul_step hR_pos
  have ha : Tendsto (fun L : ℝ ↦ -(Nat.floor (R * L / (2 * Real.pi)) : ℝ) * (2 * Real.pi / L))
      atTop (𝓝 (-R)) := by simpa only [neg_mul] using hfloor.neg
  have hb : Tendsto (fun L : ℝ ↦ -(Nat.floor (R * L / (2 * Real.pi)) : ℝ) * (2 * Real.pi / L) +
      ((2 * Nat.floor (R * L / (2 * Real.pi)) : ℕ) : ℝ) * (2 * Real.pi / L)) atTop (𝓝 R) :=
    hfloor.congr fun L ↦ by push_cast; ring
  have hcore_lim := (tendsto_param_midpoint_sum (continuous_oscSecondQuot x t)
    (by linarith : -R < R) hlSeq ha hb).const_mul (1 / (2 * (Real.pi : ℂ)))
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp hcore_lim (δ / 3) (by positivity)
  refine ⟨max L₁ (4 * Real.pi / R), fun L hL ↦ ?_⟩
  have hL_ge : 4 * Real.pi / R ≤ L := le_trans (le_max_right _ _) hL
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set M : ℕ := Nat.floor (R * L / (2 * Real.pi)); set h : ℝ := 2 * Real.pi / L
  have hh_pos : 0 < h := div_pos (by positivity) hL_pos
  have hRL_ge : 2 ≤ R * L / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith [(div_le_iff₀ hR_pos).mp hL_ge]
  have hM_ge : 1 ≤ M := le_trans (by norm_num) (Nat.le_floor hRL_ge)
  have hMh_ge : R / 2 ≤ (M : ℝ) * h := by
    have hh_le : h ≤ R / 2 := by
      dsimp only [h]; rw [div_le_iff₀ hL_pos]; linarith [(div_le_iff₀ hR_pos).mp hL_ge]
    have heq : (R * L / (2 * Real.pi) - 1) * h = R - h := by
      dsimp only [h]; field_simp [hL_pos.ne', Real.pi_ne_zero]
    have := mul_le_mul_of_nonneg_right (Nat.sub_one_lt_floor (R * L / (2 * Real.pi))).le hh_pos.le
    linarith
  set l : ℤ := lSeq L; set qL : ℝ := tgLatticeLambda L l
  let F : ℤ → ℂ := fun m ↦
    (tgOscillatoryFn x t (qL + ((m : ℝ) - 1 / 2) * h) - tgOscillatoryFn x t qL) /
      ((((m : ℝ) - 1 / 2) * h : ℝ) : ℂ) ^ 2
  have hF_pt : ∀ m : ℤ,
      (tgOscillatoryFn x t (tgLatticeMu L (l + m)) - tgOscillatoryFn x t (tgLatticeLambda L l)) /
        ((tgLatticeMu L (l + m) - tgLatticeLambda L l : ℝ) : ℂ) ^ 2 = F m := fun m ↦ by
    have hdiff : tgLatticeMu L (l + m) - tgLatticeLambda L l = ((m : ℝ) - 1 / 2) * h := by
      rw [tgLatticeMu_sub_tgLatticeLambda]; dsimp only [h]; push_cast; ring
    have hmu : tgLatticeMu L (l + m) = qL + ((m : ℝ) - 1 / 2) * h := by dsimp only [qL]; linarith
    dsimp only [F]; rw [hdiff, hmu]
  have hF_shift : tgSumS2Reg L x t l = (1 / (L : ℂ)) * ∑' m : ℤ, F m := by
    rw [tgSumS2Reg_apply]; congr 1; rw [← (Equiv.addLeft l).tsum_eq]
    exact tsum_congr fun m ↦ hF_pt m
  have hF_sum : Summable F := by
    have h0 := summable_tgSumS2_term hL_pos.ne' l
      (fun j ↦ tgOscillatoryFn x t (tgLatticeMu L j) - tgOscillatoryFn x t (tgLatticeLambda L l))
      (C := 2) fun j ↦ (norm_sub_le _ _).trans
        (by rw [norm_tgOscillatoryFn, norm_tgOscillatoryFn]; norm_num)
    exact ((Equiv.addLeft l).summable_iff.mpr h0).congr fun m ↦ hF_pt m
  set S : Finset ℤ := Finset.Icc (1 - (M : ℤ)) M
  have htsum_split := hF_sum.sum_add_tsum_subtype_compl S
  have hcore_eq : (1 / (L : ℂ)) * (∑ m ∈ S, F m) =
      (1 / (2 * (Real.pi : ℂ))) * (((h : ℝ) : ℂ) *
        ∑ k ∈ Finset.range (2 * M), oscSecondQuot x t qL
          (-(M : ℝ) * h + ((k : ℝ) + 1 / 2) * h)) := by
    rw [← mul_assoc, show (1 / (2 * (Real.pi : ℂ))) * ((h : ℝ) : ℂ) = 1 / (L : ℂ) by
      dsimp only [h]; push_cast; field_simp [hpi]]
    congr 1
    have hbij : ∑ k ∈ Finset.range (2 * M), oscSecondQuot x t qL
          (-(M : ℝ) * h + ((k : ℝ) + 1 / 2) * h) =
        ∑ m ∈ S, oscSecondQuot x t qL (((m : ℝ) - 1 / 2) * h) :=
      Finset.sum_nbij' (fun k : ℕ ↦ 1 - (M : ℤ) + (k : ℤ))
        (fun m : ℤ ↦ (m - (1 - (M : ℤ))).toNat)
        (fun k hk ↦ by rw [Finset.mem_Icc]; have := Finset.mem_range.mp hk; constructor <;> omega)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega))
        (fun _ _ ↦ by omega) (fun m hm ↦ by rw [Finset.mem_Icc] at hm; omega)
        (fun k _ ↦ by congr 1; push_cast; ring)
    rw [hbij]
    set c : ℂ := Complex.I * ((2 * t * qL - x : ℝ) : ℂ) * tgOscillatoryFn x t qL
    have hzero : ∑ m ∈ S, c / ((((m : ℝ) - 1 / 2) * h : ℝ) : ℂ) = 0 := by
      have hre : (∑ m ∈ S, c / ((((m : ℝ) - 1 / 2) * h : ℝ) : ℂ)) =
          (c / (h : ℂ)) * ((∑ m ∈ S, (1 : ℝ) / ((m : ℝ) - 1 / 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_pos.ne'
        have hm_c : ((m : ℂ) - 1 / 2) ≠ 0 := by
          simpa using Complex.ofReal_ne_zero.mpr (int_sub_half_ne_zero m)
        push_cast; field_simp [hh_c, hm_c]
      rw [hre, sum_inv_sub_half_paired_eq_zero M, Complex.ofReal_zero, mul_zero]
    have hpt : ∑ m ∈ S, F m =
        (∑ m ∈ S, oscSecondQuot x t qL (((m : ℝ) - 1 / 2) * h)) +
          ∑ m ∈ S, c / ((((m : ℝ) - 1 / 2) * h : ℝ) : ℂ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hne_u : ((m : ℝ) - 1 / 2) * h ≠ 0 := mul_ne_zero (int_sub_half_ne_zero m) hh_pos.ne'
      have hne_uc : ((((m : ℝ) - 1 / 2) * h : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hne_u
      dsimp only [F, oscSecondQuot, c]
      rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne_u)]; field_simp [hne_uc]; ring
    rw [hpt, hzero, add_zero]
  have htail_le : ‖(1 / (L : ℂ)) * ∑' m : {m : ℤ // m ∉ S}, F m‖ ≤ δ / 3 := by
    have hF_sub : Summable (fun m : {m : ℤ // m ∉ S} ↦ F m.1) := hF_sum.subtype _
    have hnorm_le : ‖∑' m : {m : ℤ // m ∉ S}, F m.1‖ ≤
        (2 / h ^ 2) * ∑' m : {m : ℤ // m ∉ S}, (1 : ℝ) / ((m.1 : ℝ) - 1 / 2) ^ 2 := by
      refine (norm_tsum_le_tsum_norm hF_sub.norm).trans ?_; rw [← tsum_mul_left]
      refine hF_sub.norm.tsum_le_tsum (fun m ↦ ?_)
        ((summable_inv_sub_half_sq_int.subtype _).mul_left _)
      dsimp only [F]; rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have hnum : ‖tgOscillatoryFn x t (qL + ((m.1 : ℝ) - 1 / 2) * h) -
          tgOscillatoryFn x t qL‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_tgOscillatoryFn, norm_tgOscillatoryFn]; norm_num)
      rw [show (2 / h ^ 2) * ((1 : ℝ) / ((m.1 : ℝ) - 1 / 2) ^ 2) =
          2 / (((m.1 : ℝ) - 1 / 2) ^ 2 * h ^ 2) by
        field_simp [hh_pos.ne', int_sub_half_ne_zero m.1]]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL_pos]
    calc (1 / L) * ‖∑' m : {m : ℤ // m ∉ S}, F m.1‖
        ≤ (1 / L) * ((2 / h ^ 2) * (2 / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (hnorm_le.trans (mul_le_mul_of_nonneg_left
            (tsum_tail_inv_sub_half_sq_le hM_ge) (by positivity))) (by positivity)
      _ = 2 / (Real.pi * ((M : ℝ) * h)) := by
          dsimp only [h]; field_simp [hL_pos.ne', Real.pi_ne_zero, (show (M : ℝ) ≠ 0 by positivity)]
      _ ≤ 2 / (Real.pi * (R / 2)) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hMh_ge Real.pi_pos.le)
      _ = 4 / (Real.pi * R) := by ring
      _ ≤ 4 / (Real.pi * (12 / (Real.pi * δ))) := div_le_div_of_nonneg_left (by norm_num)
            (by positivity) (mul_le_mul_of_nonneg_left (le_max_right _ _) Real.pi_pos.le)
      _ = δ / 3 := by field_simp [Real.pi_ne_zero, hδ.ne']; norm_num
  have hcore_dist : ‖(1 / (L : ℂ)) * (∑ m ∈ S, F m) -
      (1 / (2 * (Real.pi : ℂ))) * ∫ u in (-R)..R, oscSecondQuot x t q u‖ < δ / 3 := by
    rw [hcore_eq]
    have h1 := hL₁ L (le_trans (le_max_left _ _) hL); rw [dist_eq_norm] at h1; exact h1
  rw [dist_eq_norm, hF_shift, ← htsum_split, mul_add]
  set A := (1 / (L : ℂ)) * ∑ m ∈ S, F m
  set B := (1 / (L : ℂ)) * ∑' m : {m : ℤ // m ∉ S}, F m.1
  set C := (1 / (2 * (Real.pi : ℂ))) * ∫ u in (-R)..R, oscSecondQuot x t q u
  set D := (1 / (2 * (Real.pi : ℂ))) * deriv (fun q' ↦ tgXi x t q') q
  have htri : ‖A + B - D‖ ≤ ‖B‖ + (‖A - C‖ + ‖C - D‖) := by
    rw [show A + B - D = B + ((A - C) + (C - D)) by ring]
    exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  linarith

/-- Rescaled continuum limit of $S_2$ after subtracting the exact $\frac{1}{4}f(\lambda_\ell)$
contact term: $L\bigl(S_2(L, x, t, \ell(L)) - \frac{1}{4}f(\lambda_{\ell(L)})\bigr) \to
\frac{1}{2\pi}\partial_q \Xi(x, t, q)$. -/
theorem tendsto_mul_tgSumS2_sub_quarter {t : ℝ} (ht : t ≠ 0) (x q : ℝ) (lSeq : ℝ → ℤ)
    (hlSeq : Tendsto (fun L : ℝ ↦ tgLatticeLambda L (lSeq L)) atTop (𝓝 q)) :
    Tendsto (fun L : ℝ ↦ (L : ℂ) * (tgSumS2 L x t (lSeq L) -
        (1 / 4 : ℂ) * tgOscillatoryFn x t (tgLatticeLambda L (lSeq L))))
      atTop (𝓝 ((1 / (2 * (Real.pi : ℂ))) * deriv (fun q' ↦ tgXi x t q') q)) := by
  refine (tendsto_tgSumS2Reg ht x q lSeq hlSeq).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [tgSumS2_eq_add hL.ne' x t (lSeq L), add_sub_cancel_right, ← mul_assoc,
    mul_one_div_cancel hLc, one_mul]

end Papers.arxiv_2410_20929
