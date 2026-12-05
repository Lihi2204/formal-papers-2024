module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Costa, "Approximations of the
   integral of a class of sinusoidal composite functions", arXiv:2401.08080 (v1),
   https://arxiv.org/abs/2401.08080v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08080.LinearAndPeriodicCorrection

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Analysis for the First Approximation $C_1(x)$

This module formalizes the error analysis for definite integrals approximated via
$C_1(x) = P(x) + L(x)$: the approximation error $\epsilon(l, u)$, its representation in terms of
the exact periodic multiplier $k(t)$ satisfying $C(t) = k(t)\tilde{P}(t) + L(t)$, the symmetric
extremal endpoints $l_h = -\pi / 4 + h \frac{\pi}{2}$ and $u_h = \pi / 4 + h \frac{\pi}{2}$, the
exact closed-form evaluation $|\tilde{P}(\pi / 4)| = \sqrt{2}\sin(\sqrt{2} / 2) - \sin(1)$ and
numerical bound $|\tilde{P}(\pi / 4)|(k_a - k_b) \le 9.6 \cdot 10^{-4} < 10^{-3}$, an
unconditional global uniform bound $\epsilon(l, u) < 9.6 \cdot 10^{-4}$ for all $l, u \in
\mathbb{R}$, and the zero-error best-case scenario at half-period endpoints $h \frac{\pi}{2}$.

## Main declarations

* **Definite-integral error and exact multiplier representation**:
  `approxFirstError`, `approxFirstError_def`, `approxFirstError_nonneg`, `approxFirstError_symm`,
  `approxFirstError_self`, `approxFirstError_eq_exactIntegral`,
  `exactScale`, `exactScale_def`, `exactIntegral_eq_exactScale_mul_periodicPart_add_linearPart`,
  `approxFirstError_eq_of_scale_repr`, `approxFirstError_eq_scale_diff`.
* **Worst-case symmetric endpoints and scale-interval error bound**:
  `worstLower`, `worstLower_def`, `worstUpper`, `worstUpper_def`,
  `periodicPart_worstUpper_eq_neg_worstLower`,
  `abs_periodicPart_worstLower`, `abs_periodicPart_worstUpper`,
  `approxFirstError_worst_le_mul_add`, `abs_sub_scaleK_le_of_mem_Icc`,
  `approxFirstError_worst_le_of_scale_mem_Icc`.
* **Exact closed-form evaluation at $\pi / 4$ and numerical upper bound**:
  `periodicPart_pi_div_four`, `periodicPart_pi_div_four_neg`, `abs_periodicPart_pi_div_four`,
  `abs_periodicPart_pi_div_four_lt`,
  `abs_periodicPart_pi_div_four_mul_scale_diff_eq`,
  `abs_periodicPart_pi_div_four_mul_scale_diff_le`,
  `abs_periodicPart_pi_div_four_mul_scale_diff_lt_thousandth`.
* **Unconditional global uniform error bound and best-case scenario**:
  `abs_exactIntegral_sub_approxFirst_lt`, `approxFirstError_lt`,
  `approxFirstError_lt_thousandth`,
  `periodicPart_int_mul_pi_div_two`, `approxFirst_int_mul_pi_div_two`,
  `approxFirstError_int_mul_pi_div_two`, `approxFirstError_best_case`.

## Source correspondence

* Alberto Costa, *"Approximations of the integral of a class of sinusoidal composite functions"*,
  `arXiv:2401.08080v1`, Section 2.3 (`\label{sec:erran}`, lines 351–402):
  * Definite-integral error $\epsilon$ (line 357):
    `approxFirstError`, `approxFirstError_eq_exactIntegral`.
  * Multiplier representation $C(t) = k(t)\tilde{P}(t) + L(t)$ and error identity
    (`\label{eq:err_def}`, lines 364–369):
    `exactScale`, `exactIntegral_eq_exactScale_mul_periodicPart_add_linearPart`,
    `approxFirstError_eq_of_scale_repr`, `approxFirstError_eq_scale_diff`.
  * Worst-case endpoints $l_h = -\frac{\pi}{4} + h\frac{\pi}{2}$,
    $u_h = \frac{\pi}{4} + h\frac{\pi}{2}$, symmetry $\tilde{P}(u_h) = -\tilde{P}(l_h)$, and
    scale-interval bound (lines 359, 373–386):
    `worstLower`, `worstUpper`, `periodicPart_worstUpper_eq_neg_worstLower`,
    `approxFirstError_worst_le_mul_add`, `abs_sub_scaleK_le_of_mem_Icc`,
    `approxFirstError_worst_le_of_scale_mem_Icc`.
  * Closed-form evaluation and numerical upper bound $\epsilon \le 9.6 \cdot 10^{-4} < 10^{-3}$
    (lines 389, 398):
    `periodicPart_pi_div_four`, `abs_periodicPart_pi_div_four`,
    `abs_periodicPart_pi_div_four_mul_scale_diff_eq`,
    `abs_periodicPart_pi_div_four_mul_scale_diff_le`,
    `abs_periodicPart_pi_div_four_mul_scale_diff_lt_thousandth`,
    `abs_exactIntegral_sub_approxFirst_lt`, `approxFirstError_lt`.
  * Best-case zero-error scenario $l = h\frac{\pi}{2}$, $u = \frac{\pi}{2} + h\frac{\pi}{2}$
    (line 400):
    `periodicPart_int_mul_pi_div_two`, `approxFirst_int_mul_pi_div_two`,
    `approxFirstError_int_mul_pi_div_two`, `approxFirstError_best_case`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08080

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Definite-Integral Error and Exact Multiplier Representation -/

/-- Definite-integral approximation error
$\epsilon(l, u) = \left|\int_l^u \cos(\cos(x))\,\mathrm{d}x - C_1(u) + C_1(l)\right|$
when approximating $\int_l^u \cos(\cos(x))\,\mathrm{d}x$ by $C_1(u) - C_1(l)$. -/
noncomputable def approxFirstError (l u : ℝ) : ℝ :=
  |(∫ x in l..u, Real.cos (Real.cos x)) - approxFirst u + approxFirst l|

theorem approxFirstError_def (l u : ℝ) :
    approxFirstError l u =
      |(∫ x in l..u, Real.cos (Real.cos x)) - approxFirst u + approxFirst l| := rfl

/-- Nonnegativity of `approxFirstError l u`. -/
theorem approxFirstError_nonneg (l u : ℝ) : 0 ≤ approxFirstError l u :=
  abs_nonneg _

/-- Symmetry $\epsilon(u, l) = \epsilon(l, u)$ under swapping integration endpoints. -/
theorem approxFirstError_symm (l u : ℝ) : approxFirstError u l = approxFirstError l u := by
  rw [approxFirstError_def, approxFirstError_def, intervalIntegral.integral_symm l u]
  rw [← abs_neg]
  congr 1
  ring

@[simp]
theorem approxFirstError_self (x : ℝ) : approxFirstError x x = 0 := by
  simp [approxFirstError_def]

/-- Exact antiderivative error formula
$\epsilon(l, u) = |C(u) - C(l) - C_1(u) + C_1(l)|$. -/
theorem approxFirstError_eq_exactIntegral (l u : ℝ) :
    approxFirstError l u = |exactIntegral u - exactIntegral l - approxFirst u + approxFirst l| := by
  rw [approxFirstError_def, intervalIntegral_cos_cos]

/-- Exact periodic multiplier $k(t)$ satisfying $C(t) = k(t)\tilde{P}(t) + L(t)$ for every
$t \in \mathbb{R}$, defined as $(C(t) - L(t)) / \tilde{P}(t)$ when $\tilde{P}(t) \neq 0$ and
$k$ at the common zeros $t = h\frac{\pi}{2}$ ($h \in \mathbb{Z}$) where both $C(t) - L(t) = 0$
and $\tilde{P}(t) = 0$. -/
noncomputable def exactScale (t : ℝ) : ℝ :=
  if periodicPart t = 0 then scaleK else (exactIntegral t - linearPart t) / periodicPart t

theorem exactScale_def (t : ℝ) :
    exactScale t =
      if periodicPart t = 0 then scaleK else (exactIntegral t - linearPart t) / periodicPart t :=
  rfl

/-- Exact decomposition $C(t) = k(t)\tilde{P}(t) + L(t)$ valid for every $t \in \mathbb{R}$. -/
theorem exactIntegral_eq_exactScale_mul_periodicPart_add_linearPart (t : ℝ) :
    exactIntegral t = exactScale t * periodicPart t + linearPart t := by
  rw [exactScale_def]
  split_ifs with hp
  · obtain ⟨h, rfl⟩ := (periodicPart_eq_zero_iff t).mp hp
    rw [hp, mul_zero, zero_add, exactIntegral_int_mul_pi_div_two h]
  · rw [div_mul_cancel₀ _ hp, sub_add_cancel]

/-- Algebraic error identity $\epsilon(l, u) = |(k_u - k)\tilde{P}(u) - (k_l - k)\tilde{P}(l)|$
for any multipliers $k_l, k_u \in \mathbb{R}$ representing $C(l)$ and $C(u)$. -/
theorem approxFirstError_eq_of_scale_repr {l u kₗ kᵤ : ℝ}
    (hl : exactIntegral l = kₗ * periodicPart l + linearPart l)
    (hu : exactIntegral u = kᵤ * periodicPart u + linearPart u) :
    approxFirstError l u =
      |(kᵤ - scaleK) * periodicPart u - (kₗ - scaleK) * periodicPart l| := by
  rw [approxFirstError_eq_exactIntegral, hl, hu,
    approxFirst_eq_scaleK_mul_periodicPart_add_linearPart l,
    approxFirst_eq_scaleK_mul_periodicPart_add_linearPart u]
  congr 1
  ring

/-- Exact multiplier-difference representation
$\epsilon(l, u) = |(k(u) - k)\tilde{P}(u) - (k(l) - k)\tilde{P}(l)|$ for all
$l, u \in \mathbb{R}$. -/
theorem approxFirstError_eq_scale_diff (l u : ℝ) :
    approxFirstError l u =
      |(exactScale u - scaleK) * periodicPart u - (exactScale l - scaleK) * periodicPart l| :=
  approxFirstError_eq_of_scale_repr
    (exactIntegral_eq_exactScale_mul_periodicPart_add_linearPart l)
    (exactIntegral_eq_exactScale_mul_periodicPart_add_linearPart u)

/-! ### 2. Worst-Case Symmetric Endpoints and Scale-Interval Error Bound -/

/-- Symmetric lower integration endpoint
$l_h = -\frac{\pi}{4} + h\frac{\pi}{2}$ ($h \in \mathbb{Z}$). -/
noncomputable def worstLower (h : ℤ) : ℝ :=
  -(Real.pi / 4) + h * (Real.pi / 2)

theorem worstLower_def (h : ℤ) :
    worstLower h = -(Real.pi / 4) + h * (Real.pi / 2) := rfl

/-- Symmetric upper integration endpoint
$u_h = \frac{\pi}{4} + h\frac{\pi}{2}$ ($h \in \mathbb{Z}$). -/
noncomputable def worstUpper (h : ℤ) : ℝ :=
  Real.pi / 4 + h * (Real.pi / 2)

theorem worstUpper_def (h : ℤ) :
    worstUpper h = Real.pi / 4 + h * (Real.pi / 2) := rfl

private lemma periodicPart_shift_half_pi (x : ℝ) (h : ℤ) :
    periodicPart (x + h * (Real.pi / 2)) =
      if Even h then periodicPart x else periodicPart (x + Real.pi / 2) := by
  rcases Int.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have harg : x + ((k + k : ℤ) : ℝ) * (Real.pi / 2) = x + k * Real.pi := by push_cast; ring
    have hev : Even (k + k) := ⟨k, rfl⟩
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hev hnot, harg, periodic_periodicPart_pi.int_mul k x]
  · have hodd : ¬ Even (2 * k + 1) := Int.not_even_iff_odd.mpr ⟨k, rfl⟩
    have harg : x + ((2 * k + 1 : ℤ) : ℝ) * (Real.pi / 2) = (x + Real.pi / 2) + k * Real.pi := by
      push_cast; ring
    rw [ite_eq_right_iff.mpr fun hev ↦ absurd hev hodd, harg,
      periodic_periodicPart_pi.int_mul k (x + Real.pi / 2)]

private lemma periodicPart_pi_div_four_add_pi_div_two :
    periodicPart (Real.pi / 4 + Real.pi / 2) = -periodicPart (Real.pi / 4) := by
  have harg : Real.pi / 4 + Real.pi / 2 = -(Real.pi / 4) + Real.pi := by ring
  rw [harg, periodic_periodicPart_pi (-(Real.pi / 4)), periodicPart_neg]

/-- Antisymmetry $\tilde{P}(u_h) = -\tilde{P}(l_h)$ at the symmetric extremal endpoints
$l_h = -\frac{\pi}{4} + h\frac{\pi}{2}$ and $u_h = \frac{\pi}{4} + h\frac{\pi}{2}$. -/
theorem periodicPart_worstUpper_eq_neg_worstLower (h : ℤ) :
    periodicPart (worstUpper h) = -periodicPart (worstLower h) := by
  rw [worstUpper_def, worstLower_def, periodicPart_shift_half_pi, periodicPart_shift_half_pi]
  split_ifs
  · rw [periodicPart_neg]
    ring
  · have hsum : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
    rw [hsum, periodicPart_pi_div_four_add_pi_div_two]

/-- Equal magnitude $|\tilde{P}(l_h)| = |\tilde{P}(\pi / 4)|$ for every $h \in \mathbb{Z}$. -/
theorem abs_periodicPart_worstLower (h : ℤ) :
    |periodicPart (worstLower h)| = |periodicPart (Real.pi / 4)| := by
  rw [worstLower_def, periodicPart_shift_half_pi]
  split_ifs
  · rw [periodicPart_neg, abs_neg]
  · have hsum : -(Real.pi / 4) + Real.pi / 2 = Real.pi / 4 := by ring
    rw [hsum]

/-- Equal magnitude $|\tilde{P}(u_h)| = |\tilde{P}(\pi / 4)|$ for every $h \in \mathbb{Z}$. -/
theorem abs_periodicPart_worstUpper (h : ℤ) :
    |periodicPart (worstUpper h)| = |periodicPart (Real.pi / 4)| := by
  rw [periodicPart_worstUpper_eq_neg_worstLower, abs_neg, abs_periodicPart_worstLower]

/-- Triangle-inequality error bound at the symmetric endpoints $(l_h, u_h)$:
$\epsilon(l_h, u_h) \le |\tilde{P}(\pi / 4)|(|k(u_h) - k| + |k(l_h) - k|)$. -/
theorem approxFirstError_worst_le_mul_add (h : ℤ) :
    approxFirstError (worstLower h) (worstUpper h) ≤
      |periodicPart (Real.pi / 4)| *
        (|exactScale (worstUpper h) - scaleK| + |exactScale (worstLower h) - scaleK|) := by
  rw [approxFirstError_eq_scale_diff, periodicPart_worstUpper_eq_neg_worstLower]
  have hfac :
      (exactScale (worstUpper h) - scaleK) * (-periodicPart (worstLower h)) -
        (exactScale (worstLower h) - scaleK) * periodicPart (worstLower h) =
      (-periodicPart (worstLower h)) *
        ((exactScale (worstUpper h) - scaleK) + (exactScale (worstLower h) - scaleK)) := by ring
  rw [hfac, abs_mul, abs_neg, abs_periodicPart_worstLower]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)

/-- Half-width deviation bound: if $k_b \le \kappa \le k_a$ and $k = (k_a + k_b) / 2$, then
$|\kappa - k| \le (k_a - k_b) / 2$. -/
theorem abs_sub_scaleK_le_of_mem_Icc {κ : ℝ} (hκ : κ ∈ Icc scaleKb scaleKa) :
    |κ - scaleK| ≤ (scaleKa - scaleKb) / 2 := by
  rw [scaleK_def, abs_le]
  exact ⟨by linarith [hκ.1], by linarith [hκ.2]⟩

/-- Symmetric worst-case upper bound $\epsilon(l_h, u_h) \le |\tilde{P}(\pi / 4)|(k_a - k_b)$
whenever $k(l_h), k(u_h) \in [k_b, k_a]$. -/
theorem approxFirstError_worst_le_of_scale_mem_Icc {h : ℤ}
    (hl : exactScale (worstLower h) ∈ Icc scaleKb scaleKa)
    (hu : exactScale (worstUpper h) ∈ Icc scaleKb scaleKa) :
    approxFirstError (worstLower h) (worstUpper h) ≤
      |periodicPart (Real.pi / 4)| * (scaleKa - scaleKb) := by
  have h1 := approxFirstError_worst_le_mul_add h
  have h2 : |exactScale (worstUpper h) - scaleK| + |exactScale (worstLower h) - scaleK| ≤
      scaleKa - scaleKb := by
    linarith [abs_sub_scaleK_le_of_mem_Icc hu, abs_sub_scaleK_le_of_mem_Icc hl]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))

/-! ### 3. Closed-Form Evaluation at $\pi / 4$ and Numerical Error Bound -/

/-- Closed-form evaluation $\tilde{P}(\pi / 4) = \sin(1) - \sqrt{2}\sin(\sqrt{2} / 2)$. -/
theorem periodicPart_pi_div_four :
    periodicPart (Real.pi / 4) = Real.sin 1 - Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2) := by
  rw [periodicPart_def, Real.cot_eq_cos_div_sin, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hsq2]
  calc -(2 * Real.sin (Real.sqrt 2 / 2)) + Real.sqrt 2 * Real.sin 1
      = -(Real.sqrt 2 ^ 2 * Real.sin (Real.sqrt 2 / 2)) + Real.sqrt 2 * Real.sin 1 := by rw [hsq]
    _ = Real.sqrt 2 * (Real.sin 1 - Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2)) := by ring

private lemma hasSum_alternating_four_bounds {c : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n) S)
    (hstrict : ∀ n, c (n + 1) < c n) :
    ∑ n ∈ Finset.range 4, ((-1 : ℝ) ^ n * c n) < S ∧
      S < ∑ n ∈ Finset.range 3, ((-1 : ℝ) ^ n * c n) := by
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * c n
  have hf : Summable f := hS.summable
  have hpos : ∀ m : ℕ, 0 < ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + m) := by
    intro m
    let g : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * c (k + m)
    have hg_eq : g = fun k ↦ (-1 : ℝ) ^ m * f (k + m) := funext fun k ↦ by
      dsimp only [g, f]
      have hpow : (-1 : ℝ) ^ (k + m) = (-1 : ℝ) ^ m * (-1 : ℝ) ^ k := by
        rw [add_comm k m, pow_add]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      calc (-1 : ℝ) ^ k * c (k + m)
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((-1 : ℝ) ^ k * c (k + m)) := by rw [hsq, one_mul]
        _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ k * c (k + m)) := by ring
        _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (k + m) * c (k + m)) := by rw [hpow]
    have hf_shift : Summable (fun k ↦ f (k + m)) :=
      hf.comp_injective fun _ _ h ↦ by omega
    have hg : Summable g := by
      rw [hg_eq]
      exact hf_shift.const_smul ((-1 : ℝ) ^ m)
    have heven : Summable (fun j : ℕ ↦ g (2 * j)) := hg.comp_injective fun _ _ h ↦ by omega
    have hodd : Summable (fun j : ℕ ↦ g (2 * j + 1)) := hg.comp_injective fun _ _ h ↦ by omega
    have hpair : Summable (fun j : ℕ ↦ g (2 * j) + g (2 * j + 1)) := heven.add hodd
    rw [← tsum_even_add_odd heven hodd, ← heven.tsum_add hodd,
      ← Summable.sum_add_tsum_nat_add 1 hpair, Finset.sum_range_one]
    have h0 : g (2 * 0) + g (2 * 0 + 1) = c m - c (m + 1) := by
      simp only [g, mul_zero, zero_add, pow_zero, pow_one, one_mul, neg_one_mul]
      rw [add_comm 1 m]
      ring
    have htail_nn : 0 ≤ ∑' j : ℕ, (g (2 * (j + 1)) + g (2 * (j + 1) + 1)) := by
      refine tsum_nonneg fun j ↦ ?_
      have he : (-1 : ℝ) ^ (2 * (j + 1)) = 1 := by rw [pow_mul]; norm_num
      have ho : (-1 : ℝ) ^ (2 * (j + 1) + 1) = -1 := by rw [pow_succ, he]; norm_num
      simp only [g, he, ho, one_mul, neg_one_mul]
      have hs := hstrict (2 * (j + 1) + m)
      rw [show 2 * (j + 1) + m + 1 = 2 * (j + 1) + 1 + m by omega] at hs
      linarith
    linarith [hstrict m]
  rw [← hS.tsum_eq]
  constructor
  · have hsplit := (Summable.sum_add_tsum_nat_add 4 hf).symm
    have h4 : (∑' k : ℕ, f (k + 4)) = ∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 4) :=
      tsum_congr fun k ↦ by dsimp only [f]; rw [pow_add]; norm_num
    linarith [hpos 4]
  · have hsplit := (Summable.sum_add_tsum_nat_add 3 hf).symm
    have h3 : (∑' k : ℕ, f (k + 3)) = -(∑' k : ℕ, (-1 : ℝ) ^ k * c (k + 3)) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      dsimp only [f]
      rw [pow_add]; norm_num
    linarith [hpos 3]

private lemma sqrt_two_mul_sin_sqrt_two_div_two_bounds :
    (37043 : ℝ) / 40320 < Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2) ∧
      Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2) < (147 : ℝ) / 160 := by
  let c : ℕ → ℝ := fun n ↦ 1 / ((2 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ))
  have hS : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * c n)
      (Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2)) := by
    refine ((Real.hasSum_sin (Real.sqrt 2 / 2)).mul_left (Real.sqrt 2)).congr_fun fun n ↦ ?_
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpow : Real.sqrt 2 * (Real.sqrt 2 / 2) ^ (2 * n + 1) = (1 / 2 : ℝ) ^ n := by
      have h1 : (Real.sqrt 2 / 2) ^ (2 * n + 1) =
          (Real.sqrt 2 / 2) * ((Real.sqrt 2 / 2) ^ 2) ^ n := by
        rw [← pow_mul, ← pow_succ']
      have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, hsq]
        norm_num
      rw [h1, h2, ← mul_assoc, div_eq_mul_inv, ← mul_assoc, ← sq, hsq]
      ring
    dsimp only [c]
    exact (calc Real.sqrt 2 * ((-1 : ℝ) ^ n * (Real.sqrt 2 / 2) ^ (2 * n + 1) /
            ((2 * n + 1).factorial : ℝ))
        = (-1 : ℝ) ^ n * (Real.sqrt 2 * (Real.sqrt 2 / 2) ^ (2 * n + 1)) /
            ((2 * n + 1).factorial : ℝ) := by ring
      _ = (-1 : ℝ) ^ n * (1 / 2 : ℝ) ^ n / ((2 * n + 1).factorial : ℝ) := by rw [hpow]
      _ = (-1 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ))) := by
            rw [one_div_pow]
            ring).symm
  have hstrict : ∀ n, c (n + 1) < c n := fun n ↦ by
    dsimp only [c]
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hfac_le : ((2 * n + 1).factorial : ℝ) ≤ ((2 * (n + 1) + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    calc (2 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ)
        < (2 : ℝ) ^ (n + 1) * ((2 * n + 1).factorial : ℝ) := by
          rw [pow_succ (2 : ℝ) n]
          linarith [show (0 : ℝ) < (2 : ℝ) ^ n * ((2 * n + 1).factorial : ℝ) by positivity]
      _ ≤ (2 : ℝ) ^ (n + 1) * ((2 * (n + 1) + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac_le (by positivity)
  obtain ⟨hlo, hhi⟩ := hasSum_alternating_four_bounds hS hstrict
  have hsum4 : ∑ n ∈ Finset.range 4, ((-1 : ℝ) ^ n * c n) = (37043 : ℝ) / 40320 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have hsum3 : ∑ n ∈ Finset.range 3, ((-1 : ℝ) ^ n * c n) = (147 : ℝ) / 160 := by
    simp only [c, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact ⟨hsum4 ▸ hlo, hsum3 ▸ hhi⟩

/-- Strict negativity $\tilde{P}(\pi / 4) < 0$. -/
theorem periodicPart_pi_div_four_neg : periodicPart (Real.pi / 4) < 0 := by
  rw [periodicPart_pi_div_four]
  linarith [sin_one_lt, sqrt_two_mul_sin_sqrt_two_div_two_bounds.1]

/-- Exact positive formula
$|\tilde{P}(\pi / 4)| = \sqrt{2}\sin(\sqrt{2} / 2) - \sin(1)$. -/
theorem abs_periodicPart_pi_div_four :
    |periodicPart (Real.pi / 4)| = Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2) - Real.sin 1 := by
  rw [abs_of_neg periodicPart_pi_div_four_neg, periodicPart_pi_div_four]
  ring

/-- Strict rational upper bound $|\tilde{P}(\pi / 4)| < 7728 / 100000$. -/
theorem abs_periodicPart_pi_div_four_lt :
    |periodicPart (Real.pi / 4)| < (7728 : ℝ) / 100000 := by
  rw [abs_periodicPart_pi_div_four]
  linarith [sin_one_gt, sqrt_two_mul_sin_sqrt_two_div_two_bounds.2]

/-- Exact closed-form expansion of the worst-case bound
$|\tilde{P}(\pi / 4)|(k_a - k_b) =
\left(\sqrt{2}\sin\left(\frac{\sqrt{2}}{2}\right) - \sin(1)\right)
\left(\frac{2(\cos(1) - J_0(1))}{\cos(1) - \sin(1)} - \frac{1 - J_0(1)}{1 - \sin(1)}\right)$. -/
theorem abs_periodicPart_pi_div_four_mul_scale_diff_eq :
    |periodicPart (Real.pi / 4)| * (scaleKa - scaleKb) =
      (Real.sqrt 2 * Real.sin (Real.sqrt 2 / 2) - Real.sin 1) *
        (2 * (Real.cos 1 - Real.besselJ 0 1) / (Real.cos 1 - Real.sin 1) -
          (1 - Real.besselJ 0 1) / (1 - Real.sin 1)) := by
  rw [abs_periodicPart_pi_div_four, scaleKa_def, scaleKb_def]

/-- Numerical upper bound $|\tilde{P}(\pi / 4)|(k_a - k_b) \le 9.6 \cdot 10^{-4}$. -/
theorem abs_periodicPart_pi_div_four_mul_scale_diff_le :
    |periodicPart (Real.pi / 4)| * (scaleKa - scaleKb) ≤ (96 : ℝ) / 100000 := by
  have h1 : 0 ≤ |periodicPart (Real.pi / 4)| := abs_nonneg _
  have h2 : 0 ≤ scaleKa - scaleKb := sub_nonneg.mpr scaleKb_lt_scaleKa.le
  have hlt1 := abs_periodicPart_pi_div_four_lt
  have hlt2 := scaleKa_sub_scaleKb_lt
  nlinarith

/-- Strict numerical bound $|\tilde{P}(\pi / 4)|(k_a - k_b) < 10^{-3}$. -/
theorem abs_periodicPart_pi_div_four_mul_scale_diff_lt_thousandth :
    |periodicPart (Real.pi / 4)| * (scaleKa - scaleKb) < (1 : ℝ) / 1000 :=
  abs_periodicPart_pi_div_four_mul_scale_diff_le.trans_lt (by norm_num)

/-! ### 4. Unconditional Global Uniform Error Bound and Best-Case Scenario -/

private lemma integral_zero_pow_div (u c : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..u, t ^ n / c) = u ^ (n + 1) / ((n + 1 : ℝ) * c) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    div_div]

private lemma one_sub_sq_div_two_le_cos_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    1 - u ^ 2 / 2 ≤ Real.cos u := by
  have hsin : ∀ t ∈ Icc (0 : ℝ) u, Real.sin t ≤ t := fun t ht ↦ Real.sin_le ht.1
  have hint := intervalIntegral.integral_mono_on hu
    (Real.continuous_sin.intervalIntegrable (μ := volume) 0 u)
    ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 u) hsin
  have hid : (∫ t in (0 : ℝ)..u, t) = u ^ 2 / 2 := by
    have h := integral_zero_pow_div u 1 1
    simp only [pow_one, div_one, Nat.cast_one] at h
    linarith
  rw [integral_sin, Real.cos_zero, hid] at hint
  linarith

private lemma sin_le_sub_cube_div_six_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 3 / 6 ≤ Real.sin u := by
  have hcos : ∀ t ∈ Icc (0 : ℝ) u, 1 - t ^ 2 / 2 ≤ Real.cos t := fun t ht ↦
    one_sub_sq_div_two_le_cos_of_nonneg ht.1
  have hint := intervalIntegral.integral_mono_on hu
    ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2).intervalIntegrable (μ := volume) 0 u)
    (Real.continuous_cos.intervalIntegrable (μ := volume) 0 u) hcos
  have hsub : (∫ t in (0 : ℝ)..u, (1 - t ^ 2 / 2)) = u - u ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 2 / 2).intervalIntegrable (μ := volume) 0 u),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_zero_pow_div]
    norm_num
  rw [hsub, integral_cos, Real.sin_zero, sub_zero] at hint
  linarith

private lemma cos_le_taylor4 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  suffices h : ∀ w : ℝ, 0 ≤ w → Real.cos w ≤ 1 - w ^ 2 / 2 + w ^ 4 / 24 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have h4 : (-u) ^ 4 = u ^ 4 := by ring
      have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have hneg := h (-u) (neg_nonneg.mpr hu)
      rw [Real.cos_neg, h2, h4] at hneg
      exact hneg
  intro w hw
  have hsin : ∀ t ∈ Icc (0 : ℝ) w, t - t ^ 3 / 6 ≤ Real.sin t := fun t ht ↦
    sin_le_sub_cube_div_six_of_nonneg ht.1
  have hint := intervalIntegral.integral_mono_on hw
    ((by fun_prop : Continuous fun t : ℝ ↦ t - t ^ 3 / 6).intervalIntegrable (μ := volume) 0 w)
    (Real.continuous_sin.intervalIntegrable (μ := volume) 0 w) hsin
  have hsub : (∫ t in (0 : ℝ)..w, (t - t ^ 3 / 6)) = w ^ 2 / 2 - w ^ 4 / 24 := by
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 w)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 / 6).intervalIntegrable (μ := volume) 0 w),
      integral_zero_pow_div]
    have hid : (∫ t in (0 : ℝ)..w, t) = w ^ 2 / 2 := by
      have h := integral_zero_pow_div w 1 1
      simp only [pow_one, div_one, Nat.cast_one] at h
      linarith
    rw [hid]
    norm_num
  rw [hsub, integral_sin, Real.cos_zero] at hint
  linarith

private lemma cos_ge_taylor6 (u : ℝ) :
    1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 ≤ Real.cos u := by
  suffices h : ∀ w : ℝ, 0 ≤ w → 1 - w ^ 2 / 2 + w ^ 4 / 24 - w ^ 6 / 720 ≤ Real.cos w by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      have h6 : (-u) ^ 6 = u ^ 6 := by ring
      have hneg := h (-u) (neg_nonneg.mpr hu)
      rw [Real.cos_neg, h2, h4, h6] at hneg
      exact hneg
  intro w hw
  have hsin_ub : ∀ t ∈ Icc (0 : ℝ) w, Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t ht
    have hcos_ub : ∀ s ∈ Icc (0 : ℝ) t, Real.cos s ≤ 1 - s ^ 2 / 2 + s ^ 4 / 24 := fun s _ ↦
      cos_le_taylor4 s
    have hi := intervalIntegral.integral_mono_on ht.1
      (Real.continuous_cos.intervalIntegrable (μ := volume) 0 t)
      ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24).intervalIntegrable
        (μ := volume) 0 t)
      hcos_ub
    have hrhs : (∫ s in (0 : ℝ)..t, (1 - s ^ 2 / 2 + s ^ 4 / 24)) =
        t - t ^ 3 / 6 + t ^ 5 / 120 := by
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun s : ℝ ↦ 1 - s ^ 2 / 2).intervalIntegrable
          (μ := volume) 0 t)
        ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 4 / 24).intervalIntegrable (μ := volume) 0 t),
        intervalIntegral.integral_sub intervalIntegrable_const
          ((by fun_prop : Continuous fun s : ℝ ↦ s ^ 2 / 2).intervalIntegrable (μ := volume) 0 t),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
        integral_zero_pow_div, integral_zero_pow_div]
      norm_num
    rw [hrhs, integral_cos, Real.sin_zero, sub_zero] at hi
    exact hi
  have hint := intervalIntegral.integral_mono_on hw
    (Real.continuous_sin.intervalIntegrable (μ := volume) 0 w)
    ((by fun_prop : Continuous fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120).intervalIntegrable
      (μ := volume) 0 w)
    hsin_ub
  have hrhs : (∫ t in (0 : ℝ)..w, (t - t ^ 3 / 6 + t ^ 5 / 120)) =
      w ^ 2 / 2 - w ^ 4 / 24 + w ^ 6 / 720 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ ↦ t - t ^ 3 / 6).intervalIntegrable (μ := volume) 0 w)
      ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 5 / 120).intervalIntegrable (μ := volume) 0 w),
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t : ℝ ↦ t).intervalIntegrable (μ := volume) 0 w)
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ 3 / 6).intervalIntegrable (μ := volume) 0 w),
      integral_zero_pow_div, integral_zero_pow_div]
    have hid : (∫ t in (0 : ℝ)..w, t) = w ^ 2 / 2 := by
      have h := integral_zero_pow_div w 1 1
      simp only [pow_one, div_one, Nat.cast_one] at h
      linarith
    rw [hid]
    norm_num
  rw [hrhs, integral_sin, Real.cos_zero] at hint
  linarith

private lemma cos_le_taylor8 (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 := by
  suffices h : ∀ w : ℝ, 0 ≤ w →
      Real.cos w ≤ 1 - w ^ 2 / 2 + w ^ 4 / 24 - w ^ 6 / 720 + w ^ 8 / 40320 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have h2 : (-u) ^ 2 = u ^ 2 := by ring
      have h4 : (-u) ^ 4 = u ^ 4 := by ring
      have h6 : (-u) ^ 6 = u ^ 6 := by ring
      have h8 : (-u) ^ 8 = u ^ 8 := by ring
      have hneg := h (-u) (neg_nonneg.mpr hu)
      rw [Real.cos_neg, h2, h4, h6, h8] at hneg
      exact hneg
  intro w hw
  have hsin : ∀ t ∈ Icc (0 : ℝ) w,
      t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := fun t ht ↦ by
    have hd : ∀ s : ℝ, HasDerivAt (fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)
        (1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720) s := fun s ↦
      (((((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
        ((hasDerivAt_pow 5 s).div_const 120)).sub
        ((hasDerivAt_pow 7 s).div_const 5040))).congr_deriv (by ring)
    have hcont : Continuous fun s : ℝ ↦ 1 - s ^ 2 / 2 + s ^ 4 / 24 - s ^ 6 / 720 := by fun_prop
    have hint := intervalIntegral.integral_mono_on ht.1
      (hcont.intervalIntegrable (μ := volume) 0 t)
      (Real.continuous_cos.intervalIntegrable (μ := volume) 0 t) fun s _ ↦ cos_ge_taylor6 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
      (hcont.intervalIntegrable (μ := volume) 0 t),
      integral_cos, Real.sin_zero] at hint
    linarith
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x ↦ x ^ 2 / 2 - x ^ 4 / 24 + x ^ 6 / 720 - x ^ 8 / 40320)
      (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040) t := fun t ↦
    (((((hasDerivAt_pow 2 t).div_const 2).sub ((hasDerivAt_pow 4 t).div_const 24)).add
      ((hasDerivAt_pow 6 t).div_const 720)).sub
      ((hasDerivAt_pow 8 t).div_const 40320)).congr_deriv (by ring)
  have hcont2 : Continuous fun t : ℝ ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 := by fun_prop
  have hint2 := intervalIntegral.integral_mono_on hw
    (hcont2.intervalIntegrable (μ := volume) 0 w)
    (Real.continuous_sin.intervalIntegrable (μ := volume) 0 w) hsin
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd2 t)
    (hcont2.intervalIntegrable (μ := volume) 0 w),
    integral_sin, Real.cos_zero] at hint2
  linarith

private lemma sinResidualKernel_sandwich_quad {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    -1 / 6 + (1 + v) / 120 - (1 + v + v ^ 2) / 5040 ≤ sinResidualKernel v ∧
      sinResidualKernel v ≤ -1 / 6 + (1 + v) / 120 := by
  have hlo := sinResidualKernel_ge_poly4_add_term4 hv
  have hhi := sinResidualKernel_le_poly4 hv
  rw [sinResidualPoly4_eq] at hlo hhi
  rw [sinResidualTerm_four_eq] at hlo
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  have hv3_nn : 0 ≤ v ^ 3 := by positivity
  have hv3_le : v ^ 3 ≤ v ^ 2 := by nlinarith
  have hv4_le : v ^ 4 ≤ v ^ 3 := by nlinarith
  exact ⟨by linarith, by linarith⟩

private noncomputable def approxFirstPoly (v : ℝ) : ℝ :=
  ((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1) +
    (-(1 - scaleK) / 2 - 799 * scaleK / 5040) * v +
    ((1 - scaleK) / 24 + 41 * scaleK / 5040) * v ^ 2 +
    (-(1 - scaleK) / 720 - scaleK / 5040) * v ^ 3

private noncomputable def approxFirstPrim (t : ℝ) : ℝ :=
  ((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1) * t +
    (-(1 - scaleK) / 2 - 799 * scaleK / 5040) * (t / 2 + Real.sin (2 * t) / 4) +
    ((1 - scaleK) / 24 + 41 * scaleK / 5040) *
      (3 * t / 8 + Real.sin (2 * t) / 4 + Real.sin (4 * t) / 32) +
    (-(1 - scaleK) / 720 - scaleK / 5040) *
      (5 * t / 16 + 15 * Real.sin (2 * t) / 64 + 3 * Real.sin (4 * t) / 64 +
        Real.sin (6 * t) / 192)

private lemma hasDerivAt_approxFirstPrim (t : ℝ) :
    HasDerivAt approxFirstPrim (approxFirstPoly (Real.cos t ^ 2)) t := by
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * t) / 2) t := by
    have h := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
    exact (h.div_const 4).congr_deriv (by ring)
  have h4 : HasDerivAt (fun x : ℝ ↦ Real.sin (4 * x) / 32) (Real.cos (4 * t) / 8) t := by
    have h := (Real.hasDerivAt_sin (4 * t)).comp t ((hasDerivAt_id t).const_mul (4 : ℝ))
    exact (h.div_const 32).congr_deriv (by ring)
  have h6 : HasDerivAt (fun x : ℝ ↦ Real.sin (6 * x) / 192) (Real.cos (6 * t) / 32) t := by
    have h := (Real.hasDerivAt_sin (6 * t)).comp t ((hasDerivAt_id t).const_mul (6 : ℝ))
    exact (h.div_const 192).congr_deriv (by ring)
  have hp1 : HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * x) / 4) (Real.cos t ^ 2) t := by
    have h := ((hasDerivAt_id t).div_const 2).add h2
    refine h.congr_deriv ?_
    have hc2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
    linarith
  have hp2 : HasDerivAt (fun x : ℝ ↦ 3 * x / 8 + Real.sin (2 * x) / 4 + Real.sin (4 * x) / 32)
      ((Real.cos t ^ 2) ^ 2) t := by
    have h := ((((hasDerivAt_id t).const_mul (3 : ℝ)).div_const 8).add h2).add h4
    refine h.congr_deriv ?_
    have hc2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
    have hc4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
      simpa [show 2 * (2 * t) = 4 * t by ring] using Real.cos_two_mul (2 * t)
    rw [hc4, hc2]
    ring
  have hp3 : HasDerivAt (fun x : ℝ ↦
      5 * x / 16 + 15 * Real.sin (2 * x) / 64 + 3 * Real.sin (4 * x) / 64 +
        Real.sin (6 * x) / 192) ((Real.cos t ^ 2) ^ 3) t := by
    have h2' : HasDerivAt (fun x : ℝ ↦ 15 * Real.sin (2 * x) / 64)
        (15 * Real.cos (2 * t) / 32) t := by
      have h := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
      exact ((h.const_mul (15 : ℝ)).div_const 64).congr_deriv (by ring)
    have h4' : HasDerivAt (fun x : ℝ ↦ 3 * Real.sin (4 * x) / 64)
        (3 * Real.cos (4 * t) / 16) t := by
      have h := (Real.hasDerivAt_sin (4 * t)).comp t ((hasDerivAt_id t).const_mul (4 : ℝ))
      exact ((h.const_mul (3 : ℝ)).div_const 64).congr_deriv (by ring)
    have h := (((((hasDerivAt_id t).const_mul (5 : ℝ)).div_const 16).add h2').add h4').add h6
    refine h.congr_deriv ?_
    have hc2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
    have hc4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
      simpa [show 2 * (2 * t) = 4 * t by ring] using Real.cos_two_mul (2 * t)
    have hc6 : Real.cos (6 * t) = 4 * Real.cos (2 * t) ^ 3 - 3 * Real.cos (2 * t) := by
      simpa [show 3 * (2 * t) = 6 * t by ring] using Real.cos_three_mul (2 * t)
    rw [hc6, hc4, hc2]
    ring
  have hall :=
    ((((hasDerivAt_id t).const_mul ((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1)).add
      (hp1.const_mul (-(1 - scaleK) / 2 - 799 * scaleK / 5040))).add
      (hp2.const_mul ((1 - scaleK) / 24 + 41 * scaleK / 5040))).add
      (hp3.const_mul (-(1 - scaleK) / 720 - scaleK / 5040))
  exact hall.congr_deriv (by dsimp only [approxFirstPoly]; ring)

private lemma deriv_sub_approxFirstPoly_bounds (t : ℝ) :
    -(2974619 / 2000000 - 1) * ((Real.cos t ^ 2) ^ 4 / 40320) ≤
        deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2) ∧
      deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2) ≤
        (2974619 / 2000000) *
          ((Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2 + (Real.cos t ^ 2) ^ 3) / 5040) := by
  have hd : HasDerivAt (fun x ↦ exactIntegral x - approxFirst x)
      (Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1)) t :=
    (hasDerivAt_exactIntegral t).sub (hasDerivAt_approxFirst t)
  rw [hd.deriv, deriv_periodicPart]
  have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hv1 : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have hv2 : 0 ≤ (Real.cos t ^ 2) ^ 2 := sq_nonneg _
  have hv3 : 0 ≤ (Real.cos t ^ 2) ^ 3 := by positivity
  have hv4 : 0 ≤ (Real.cos t ^ 2) ^ 4 := by positivity
  have hcos_lo : 1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 -
      (Real.cos t ^ 2) ^ 3 / 720 ≤ Real.cos (Real.cos t) := by
    have h := cos_ge_taylor6 (Real.cos t)
    have h4 : Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 := by ring
    have h6 : Real.cos t ^ 6 = (Real.cos t ^ 2) ^ 3 := by ring
    linarith
  have hcos_hi : Real.cos (Real.cos t) ≤ 1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 -
      (Real.cos t ^ 2) ^ 3 / 720 + (Real.cos t ^ 2) ^ 4 / 40320 := by
    have h := cos_le_taylor8 (Real.cos t)
    have h4 : Real.cos t ^ 4 = (Real.cos t ^ 2) ^ 2 := by ring
    have h6 : Real.cos t ^ 6 = (Real.cos t ^ 2) ^ 3 := by ring
    have h8 : Real.cos t ^ 8 = (Real.cos t ^ 2) ^ 4 := by ring
    linarith
  obtain ⟨hphi_lo, hphi_hi⟩ := sinResidualKernel_sandwich_quad ⟨hv0, hv1⟩
  have hk_gt : (2974613 : ℝ) / 2000000 < scaleK := scaleK_gt
  have hk_lt : scaleK < (2974619 : ℝ) / 2000000 := scaleK_lt
  have h1k_neg : 1 - scaleK < 0 := by linarith
  have hk_pos : 0 < scaleK := by linarith
  have hr1_lo : -(2974619 / 2000000 - 1) * ((Real.cos t ^ 2) ^ 4 / 40320) ≤
      (1 - scaleK) * (Real.cos (Real.cos t) -
        (1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 - (Real.cos t ^ 2) ^ 3 / 720)) := by
    have h1 : (1 - scaleK) * ((Real.cos t ^ 2) ^ 4 / 40320) ≤
        (1 - scaleK) * (Real.cos (Real.cos t) -
          (1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 - (Real.cos t ^ 2) ^ 3 / 720)) :=
      mul_le_mul_of_nonpos_left (by linarith) h1k_neg.le
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h1
  have hr1_hi :
      (1 - scaleK) * (Real.cos (Real.cos t) -
        (1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 - (Real.cos t ^ 2) ^ 3 / 720)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h1k_neg.le (by linarith)
  have hker_diff_nn : 0 ≤ Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) -
      (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
        (Real.cos t ^ 2) ^ 3 / 5040) := by
    have h1 : Real.cos t ^ 2 * (-1 / 6 + (1 + Real.cos t ^ 2) / 120 -
        (1 + Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2) / 5040) ≤
        Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) :=
      mul_le_mul_of_nonneg_left hphi_lo hv0
    have hpoly_eq : Real.cos t ^ 2 * (-1 / 6 + (1 + Real.cos t ^ 2) / 120 -
        (1 + Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2) / 5040) =
        -799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
          (Real.cos t ^ 2) ^ 3 / 5040 := by ring
    linarith
  have hker_diff_ub : Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) -
      (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
        (Real.cos t ^ 2) ^ 3 / 5040) ≤
      (Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2 + (Real.cos t ^ 2) ^ 3) / 5040 := by
    have h1 : Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) ≤
        Real.cos t ^ 2 * (-1 / 6 + (1 + Real.cos t ^ 2) / 120) :=
      mul_le_mul_of_nonneg_left hphi_hi hv0
    have hpoly_eq : Real.cos t ^ 2 * (-1 / 6 + (1 + Real.cos t ^ 2) / 120) -
        (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
          (Real.cos t ^ 2) ^ 3 / 5040) =
        (Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2 + (Real.cos t ^ 2) ^ 3) / 5040 := by ring
    linarith
  have hr2_lo : 0 ≤ scaleK * (Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) -
      (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
        (Real.cos t ^ 2) ^ 3 / 5040)) :=
    mul_nonneg hk_pos.le hker_diff_nn
  have hr2_hi : scaleK * (Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) -
      (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
        (Real.cos t ^ 2) ^ 3 / 5040)) ≤
      (2974619 / 2000000) *
        ((Real.cos t ^ 2 + (Real.cos t ^ 2) ^ 2 + (Real.cos t ^ 2) ^ 3) / 5040) :=
    (mul_le_mul_of_nonneg_left hker_diff_ub hk_pos.le).trans
      (mul_le_mul_of_nonneg_right hk_lt.le (by positivity))
  have heq : Real.cos (Real.cos t) -
      (scaleK * (Real.cos (Real.cos t) - Real.sin 1 -
        Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2)) + Real.besselJ 0 1) -
      approxFirstPoly (Real.cos t ^ 2) =
      (1 - scaleK) * (Real.cos (Real.cos t) -
        (1 - Real.cos t ^ 2 / 2 + (Real.cos t ^ 2) ^ 2 / 24 - (Real.cos t ^ 2) ^ 3 / 720)) +
      scaleK * (Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2) -
        (-799 * Real.cos t ^ 2 / 5040 + 41 * (Real.cos t ^ 2) ^ 2 / 5040 -
          (Real.cos t ^ 2) ^ 3 / 5040)) := by
    dsimp only [approxFirstPoly]
    ring
  rw [heq]
  constructor <;> linarith only [hr1_lo, hr1_hi, hr2_lo, hr2_hi]

private lemma scaleK_mul_sin_one_bounds :
    (2974613 : ℝ) / 2000000 * (33588829 / 39916800) ≤ scaleK * Real.sin 1 ∧
      scaleK * Real.sin 1 ≤ (2974619 : ℝ) / 2000000 * (305353 / 362880) :=
  ⟨(mul_le_mul_of_nonneg_left sin_one_gt.le (by norm_num)).trans
      (mul_le_mul_of_nonneg_right scaleK_gt.le (by linarith [sin_one_gt])),
    (mul_le_mul_of_nonneg_right scaleK_lt.le (by linarith [sin_one_gt])).trans
      (mul_le_mul_of_nonneg_left sin_one_lt.le (by norm_num))⟩

private lemma approxFirstPoly_coeff_bounds :
    (-(983 : ℝ) / 1000000 ≤ (1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1 ∧
      (1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1 ≤ -(976 : ℝ) / 1000000) ∧
    ((7867 : ℝ) / 1000000 ≤ -(1 - scaleK) / 2 - 799 * scaleK / 5040 ∧
      -(1 - scaleK) / 2 - 799 * scaleK / 5040 ≤ (7869 : ℝ) / 1000000) ∧
    (-(8206 : ℝ) / 1000000 ≤ (1 - scaleK) / 24 + 41 * scaleK / 5040 ∧
      (1 - scaleK) / 24 + 41 * scaleK / 5040 ≤ -(8205 : ℝ) / 1000000) ∧
    ((381 : ℝ) / 1000000 ≤ -(1 - scaleK) / 720 - scaleK / 5040 ∧
      -(1 - scaleK) / 720 - scaleK / 5040 ≤ (383 : ℝ) / 1000000) := by
  have hk_gt : (2974613 : ℝ) / 2000000 < scaleK := scaleK_gt
  have hk_lt : scaleK < (2974619 : ℝ) / 2000000 := scaleK_lt
  obtain ⟨hsin_prod_lo, hsin_prod_hi⟩ := scaleK_mul_sin_one_bounds
  have hb_gt := besselJ_zero_one_gt
  have hb_lt := besselJ_zero_one_lt
  exact ⟨⟨by linarith only [hk_lt, hsin_prod_lo, hb_lt],
          by linarith only [hk_gt, hsin_prod_hi, hb_gt]⟩,
    ⟨by linarith only [hk_gt], by linarith only [hk_lt]⟩,
    ⟨by linarith only [hk_lt], by linarith only [hk_gt]⟩,
    ⟨by linarith only [hk_gt], by linarith only [hk_lt]⟩⟩

private lemma approxFirstPoly_bounds {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    -(983 : ℝ) / 1000000 ≤ approxFirstPoly v ∧ approxFirstPoly v ≤ (1430 : ℝ) / 1000000 := by
  obtain ⟨⟨hc0_lo, hc0_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩, ⟨hc3_lo, hc3_hi⟩⟩ :=
    approxFirstPoly_coeff_bounds
  have hv0 : 0 ≤ v := hv.1
  have hv1 : v ≤ 1 := hv.2
  have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
  have hv2_le : v ^ 2 ≤ v := by nlinarith
  have hv3_nn : 0 ≤ v ^ 3 := by positivity
  have hv3_le : v ^ 3 ≤ v ^ 2 := by nlinarith
  have hsq1 : 0 ≤ (1 - v) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (v - 7869 / 15644) ^ 2 := sq_nonneg _
  dsimp only [approxFirstPoly]
  constructor <;> nlinarith

/-- Global derivative error bound $|C'(t) - C_1'(t)| \le 31 / 10000$ for every $t \in \mathbb{R}$.
-/
theorem abs_deriv_exactIntegral_sub_approxFirst_le (t : ℝ) :
    |deriv (fun x ↦ exactIntegral x - approxFirst x) t| ≤ (31 : ℝ) / 10000 := by
  have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hv1 : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  obtain ⟨hp_lo, hp_hi⟩ := approxFirstPoly_bounds ⟨hv0, hv1⟩
  obtain ⟨hr_lo, hr_hi⟩ := deriv_sub_approxFirstPoly_bounds t
  have hv2_le : (Real.cos t ^ 2) ^ 2 ≤ 1 := by nlinarith
  have hv3_le : (Real.cos t ^ 2) ^ 3 ≤ 1 := by nlinarith
  have hv4_le : (Real.cos t ^ 2) ^ 4 ≤ 1 := by nlinarith
  rw [abs_le]
  constructor <;> linarith

private lemma continuous_approxFirstPoly_cos_sq :
    Continuous fun t : ℝ ↦ approxFirstPoly (Real.cos t ^ 2) := by
  unfold approxFirstPoly
  fun_prop

private lemma continuous_deriv_sub_approxFirstPoly :
    Continuous fun t : ℝ ↦
      deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2) := by
  have hd_eq : deriv (fun x ↦ exactIntegral x - approxFirst x) = fun t ↦
      Real.cos (Real.cos t) - (scaleK * deriv periodicPart t + Real.besselJ 0 1) :=
    funext fun t ↦ ((hasDerivAt_exactIntegral t).sub (hasDerivAt_approxFirst t)).deriv
  rw [hd_eq, funext deriv_periodicPart]
  have hker : Continuous fun t : ℝ ↦ sinResidualKernel (Real.cos t ^ 2) :=
    contDiff_sinResidualKernel.continuous.comp (Real.continuous_cos.pow 2)
  have hpoly : Continuous fun t : ℝ ↦ approxFirstPoly (Real.cos t ^ 2) :=
    continuous_approxFirstPoly_cos_sq
  have h1 : Continuous fun t : ℝ ↦
      Real.cos (Real.cos t) -
        (scaleK * (Real.cos (Real.cos t) - Real.sin 1 -
          Real.cos t ^ 2 * sinResidualKernel (Real.cos t ^ 2)) + Real.besselJ 0 1) :=
    (Real.continuous_cos.comp Real.continuous_cos).sub
      ((continuous_const.mul (((Real.continuous_cos.comp Real.continuous_cos).sub
        continuous_const).sub ((Real.continuous_cos.pow 2).mul hker))).add continuous_const)
  exact h1.sub hpoly

private lemma approxFirstPrim_fourier (t : ℝ) :
    approxFirstPrim t =
      (((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1) +
          (-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 2 +
          3 * ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 8 +
          5 * (-(1 - scaleK) / 720 - scaleK / 5040) / 16) * t +
        ((-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 4 +
          ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 4 +
          15 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) * Real.sin (2 * t) +
        (((1 - scaleK) / 24 + 41 * scaleK / 5040) / 32 +
          3 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) * Real.sin (4 * t) +
        ((-(1 - scaleK) / 720 - scaleK / 5040) / 192) * Real.sin (6 * t) := by
  unfold approxFirstPrim
  ring

private lemma approxFirstPrim_fourier_coeff_bounds :
    (-(8 : ℝ) / 1000000 ≤
        (((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1) +
          (-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 2 +
          3 * ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 8 +
          5 * (-(1 - scaleK) / 720 - scaleK / 5040) / 16) ∧
      (((1 - scaleK) + scaleK * Real.sin 1 - Real.besselJ 0 1) +
          (-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 2 +
          3 * ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 8 +
          5 * (-(1 - scaleK) / 720 - scaleK / 5040) / 16) ≤ (1 : ℝ) / 1000000) ∧
    ((4 : ℝ) / 1000000 ≤
        ((-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 4 +
          ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 4 +
          15 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) ∧
      ((-(1 - scaleK) / 2 - 799 * scaleK / 5040) / 4 +
          ((1 - scaleK) / 24 + 41 * scaleK / 5040) / 4 +
          15 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) ≤ (6 : ℝ) / 1000000) ∧
    (-(239 : ℝ) / 1000000 ≤
        (((1 - scaleK) / 24 + 41 * scaleK / 5040) / 32 +
          3 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) ∧
      (((1 - scaleK) / 24 + 41 * scaleK / 5040) / 32 +
          3 * (-(1 - scaleK) / 720 - scaleK / 5040) / 64) ≤ -(238 : ℝ) / 1000000) ∧
    ((1 : ℝ) / 1000000 ≤ (-(1 - scaleK) / 720 - scaleK / 5040) / 192 ∧
      (-(1 - scaleK) / 720 - scaleK / 5040) / 192 ≤ (2 : ℝ) / 1000000) := by
  obtain ⟨⟨hc0_lo, hc0_hi⟩, ⟨hc1_lo, hc1_hi⟩, ⟨hc2_lo, hc2_hi⟩, ⟨hc3_lo, hc3_hi⟩⟩ :=
    approxFirstPoly_coeff_bounds
  exact ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

private lemma abs_approxFirstPrim_le_of_mem_Icc {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    |approxFirstPrim t| ≤ (260 : ℝ) / 1000000 := by
  obtain ⟨⟨ha0_lo, ha0_hi⟩, ⟨ha2_lo, ha2_hi⟩, ⟨ha4_lo, ha4_hi⟩, ⟨ha6_lo, ha6_hi⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hs2 := abs_le.mp (Real.abs_sin_le_one (2 * t))
  have hs4 := abs_le.mp (Real.abs_sin_le_one (4 * t))
  have hs6 := abs_le.mp (Real.abs_sin_le_one (6 * t))
  have ht0 := ht.1
  have ht1 := ht.2
  rw [approxFirstPrim_fourier, abs_le]
  constructor <;> nlinarith

private lemma approxFirstPrim_le_of_mem_Icc_quarter {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (Real.pi / 4)) :
    approxFirstPrim t ≤ (18 : ℝ) / 1000000 := by
  obtain ⟨⟨_, ha0_hi⟩, ⟨_, ha2_hi⟩, ⟨_, ha4_hi⟩, ⟨_, ha6_hi⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hs2 := abs_le.mp (Real.abs_sin_le_one (2 * t))
  have hs6 := abs_le.mp (Real.abs_sin_le_one (6 * t))
  have hs4_nn : 0 ≤ Real.sin (4 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have ht0 := ht.1
  have ht1 := ht.2
  rw [approxFirstPrim_fourier]
  nlinarith

private lemma approxFirstPrim_pi_div_four_bounds :
    -(5 : ℝ) / 1000000 ≤ approxFirstPrim (Real.pi / 4) ∧
      approxFirstPrim (Real.pi / 4) ≤ (5 : ℝ) / 1000000 := by
  obtain ⟨⟨ha0_lo, ha0_hi⟩, ⟨ha2_lo, ha2_hi⟩, _, ⟨ha6_lo, ha6_hi⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hpi_pos := Real.pi_pos
  have h6 : Real.sin (6 * (Real.pi / 4)) = -1 := by
    rw [show 6 * (Real.pi / 4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  rw [approxFirstPrim_fourier,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show 4 * (Real.pi / 4) = Real.pi by ring,
    Real.sin_pi_div_two, Real.sin_pi, h6]
  constructor <;> nlinarith

private lemma approxFirstPrim_pi_div_two_bounds :
    -(13 : ℝ) / 1000000 ≤ approxFirstPrim (Real.pi / 2) ∧
      approxFirstPrim (Real.pi / 2) ≤ (2 : ℝ) / 1000000 := by
  obtain ⟨⟨ha0_lo, ha0_hi⟩, _, _, _⟩ := approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hpi_pos := Real.pi_pos
  have h6 : Real.sin (6 * (Real.pi / 2)) = 0 := by
    have h := Real.sin_int_mul_pi 3
    simpa [show (3 : ℝ) * Real.pi = 6 * (Real.pi / 2) by ring] using h
  rw [approxFirstPrim_fourier,
    show 2 * (Real.pi / 2) = Real.pi by ring,
    show 4 * (Real.pi / 2) = 2 * Real.pi by ring,
    Real.sin_pi, Real.sin_two_pi, h6]
  constructor <;> nlinarith

private lemma approxFirstPrim_ge_of_mem_Icc_eighth {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (Real.pi / 8)) :
    -(243 : ℝ) / 1000000 ≤ approxFirstPrim t := by
  obtain ⟨⟨ha0_lo, _⟩, ⟨ha2_lo, _⟩, ⟨ha4_lo, _⟩, ⟨ha6_lo, _⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hs2_nn : 0 ≤ Real.sin (2 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hs6_nn : 0 ≤ Real.sin (6 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
  have hs4 := abs_le.mp (Real.abs_sin_le_one (4 * t))
  have ht0 := ht.1
  have ht1 := ht.2
  rw [approxFirstPrim_fourier]
  nlinarith

private lemma approxFirstPrim_ge_of_mem_Icc_eighth_sixth {t : ℝ}
    (ht : t ∈ Icc (Real.pi / 8) (Real.pi / 6)) :
    -(244 : ℝ) / 1000000 ≤ approxFirstPrim t := by
  obtain ⟨⟨ha0_lo, _⟩, ⟨ha2_lo, _⟩, ⟨ha4_lo, _⟩, ⟨ha6_lo, _⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hs2_nn : 0 ≤ Real.sin (2 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2, Real.pi_pos])
  have hs6_nn : 0 ≤ Real.sin (6 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2, Real.pi_pos])
  have hs4 := abs_le.mp (Real.abs_sin_le_one (4 * t))
  have ht0 : 0 ≤ t := by linarith [ht.1, Real.pi_pos]
  have ht1 := ht.2
  rw [approxFirstPrim_fourier]
  nlinarith

private lemma approxFirstPrim_ge_of_mem_Icc_sixth_quarter {t : ℝ}
    (ht : t ∈ Icc (Real.pi / 6) (Real.pi / 4)) :
    -(217 : ℝ) / 1000000 ≤ approxFirstPrim t := by
  obtain ⟨⟨ha0_lo, _⟩, ⟨ha2_lo, _⟩, ⟨ha4_lo, _⟩, ⟨ha6_lo, _⟩⟩ :=
    approxFirstPrim_fourier_coeff_bounds
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hs2_nn : 0 ≤ Real.sin (2 * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos])
      (by linarith [ht.2, Real.pi_pos])
  have hs6 := abs_le.mp (Real.abs_sin_le_one (6 * t))
  have hs4_le : Real.sin (4 * t) ≤ (87 : ℝ) / 100 := by
    have h1 : Real.sin (Real.pi - 4 * t) ≤ Real.sin (Real.pi / 3) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ht.2, Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [ht.1])
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at h1
    have hsq3_hi : Real.sqrt 3 < (174 : ℝ) / 100 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
    linarith
  have ht0 : 0 ≤ t := by linarith [ht.1, Real.pi_pos]
  have ht1 := ht.2
  rw [approxFirstPrim_fourier]
  nlinarith

private lemma exactIntegral_sub_approxFirst_split (a b : ℝ) :
    (exactIntegral b - approxFirst b) - (exactIntegral a - approxFirst a) =
      (approxFirstPrim b - approxFirstPrim a) +
        ∫ t in a..b,
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
            approxFirstPoly (Real.cos t ^ 2)) := by
  let E : ℝ → ℝ := fun t ↦ exactIntegral t - approxFirst t
  have hE_diff : Differentiable ℝ E := fun t ↦
    ((hasDerivAt_exactIntegral t).sub (hasDerivAt_approxFirst t)).differentiableAt
  have hE_cont : Continuous (deriv E) :=
    continuous_deriv_sub_approxFirstPoly.add continuous_approxFirstPoly_cos_sq |>.congr fun t ↦ by
      simp [E]
  have hftc : (∫ t in a..b, deriv E t) = E b - E a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hE_diff t).hasDerivAt)
      (hE_cont.intervalIntegrable (μ := volume) a b)
  have hF_prim : (∫ t in a..b, approxFirstPoly (Real.cos t ^ 2)) =
      approxFirstPrim b - approxFirstPrim a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_approxFirstPrim t)
      (continuous_approxFirstPoly_cos_sq.intervalIntegrable (μ := volume) a b)
  have hsum : (∫ t in a..b, deriv E t) =
      (∫ t in a..b, approxFirstPoly (Real.cos t ^ 2)) +
        ∫ t in a..b, (deriv E t - approxFirstPoly (Real.cos t ^ 2)) := by
    rw [← intervalIntegral.integral_add
      (continuous_approxFirstPoly_cos_sq.intervalIntegrable (μ := volume) a b)
      (continuous_deriv_sub_approxFirstPoly.intervalIntegrable (μ := volume) a b)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  change E b - E a = _
  rw [← hftc, hsum, hF_prim]

private lemma integral_R_half_quad_bounds {y : ℝ}
    (hy : y ∈ Icc (Real.pi / 4) (Real.pi / 2)) :
    -(88 : ℝ) / 1000000 * (Real.pi / 2 - y) ≤
        ∫ t in y..(Real.pi / 2),
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2)) ∧
      (∫ t in y..(Real.pi / 2),
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2))) ≤
        (260 : ℝ) / 1000000 * (Real.pi / 2 - y) := by
  have hcos_sq_le : ∀ t ∈ Icc y (Real.pi / 2), Real.cos t ^ 2 ≤ 1 / 2 := by
    intro t ht
    have hcos_le : Real.cos t ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [ht.2, Real.pi_pos]) (hy.1.trans ht.1)
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, ht.1, Real.pi_pos], ht.2⟩
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  constructor
  · have hconst : (∫ _t in y..(Real.pi / 2), (-(88 : ℝ) / 1000000)) =
        -(88 : ℝ) / 1000000 * (Real.pi / 2 - y) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hy.2 intervalIntegrable_const
      (continuous_deriv_sub_approxFirstPoly.intervalIntegrable (μ := volume) y (Real.pi / 2))
      fun t ht ↦ ?_
    have hv_le := hcos_sq_le t ht
    have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    have hv2 : (Real.cos t ^ 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hv4 : (Real.cos t ^ 2) ^ 4 ≤ 1 / 16 := by nlinarith
    linarith [(deriv_sub_approxFirstPoly_bounds t).1]
  · have hconst : (∫ _t in y..(Real.pi / 2), ((260 : ℝ) / 1000000)) =
        (260 : ℝ) / 1000000 * (Real.pi / 2 - y) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hy.2
      (continuous_deriv_sub_approxFirstPoly.intervalIntegrable (μ := volume) y (Real.pi / 2))
      intervalIntegrable_const fun t ht ↦ ?_
    have hv_le := hcos_sq_le t ht
    have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
    have hv2 : (Real.cos t ^ 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have hv3 : (Real.cos t ^ 2) ^ 3 ≤ 1 / 8 := by nlinarith
    linarith [(deriv_sub_approxFirstPoly_bounds t).2]

private lemma exactIntegral_sub_approxFirst_pi_div_four_bounds :
    -(85 : ℝ) / 1000000 ≤ exactIntegral (Real.pi / 4) - approxFirst (Real.pi / 4) ∧
      exactIntegral (Real.pi / 4) - approxFirst (Real.pi / 4) ≤ (88 : ℝ) / 1000000 := by
  have hE_half : exactIntegral (Real.pi / 2) - approxFirst (Real.pi / 2) = 0 := by
    have h1 := exactIntegral_int_mul_pi_div_two 1
    simp only [Int.cast_one, one_mul] at h1
    rw [approxFirst_eq_scaleK_mul_periodicPart_add_linearPart,
      (periodicPart_eq_zero_iff (Real.pi / 2)).mpr ⟨1, by simp⟩,
      mul_zero, zero_add, h1]
    ring
  have hsp : -(exactIntegral (Real.pi / 4) - approxFirst (Real.pi / 4)) =
      (approxFirstPrim (Real.pi / 2) - approxFirstPrim (Real.pi / 4)) +
        ∫ t in (Real.pi / 4)..(Real.pi / 2),
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
            approxFirstPoly (Real.cos t ^ 2)) := by
    have h := exactIntegral_sub_approxFirst_split (Real.pi / 4) (Real.pi / 2)
    rw [hE_half, zero_sub] at h
    exact h
  have hcos_sq_le : ∀ t ∈ Icc (Real.pi / 4) (Real.pi / 2), Real.cos t ^ 2 ≤ 1 / 2 := by
    intro t ht
    have hcos_le : Real.cos t ≤ Real.cos (Real.pi / 4) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith [ht.2, Real.pi_pos]) ht.1
    have hcos_nn : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hR_ub :
      (∫ t in (Real.pi / 4)..(Real.pi / 2),
        (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
          approxFirstPoly (Real.cos t ^ 2))) ≤ (78 : ℝ) / 1000000 := by
    have hstep :
        (∫ t in (Real.pi / 4)..(Real.pi / 2),
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
            approxFirstPoly (Real.cos t ^ 2))) ≤
          ∫ t in (Real.pi / 4)..(Real.pi / 2),
            ((2974619 : ℝ) / 2000000 * (7 / 4) / 5040) * Real.cos t ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (continuous_deriv_sub_approxFirstPoly.intervalIntegrable _ _)
        ((Real.continuous_cos.pow 2).const_mul _ |>.intervalIntegrable _ _) fun t ht ↦ ?_
      have hv_le := hcos_sq_le t ht
      have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
      have hv2 : (Real.cos t ^ 2) ^ 2 ≤ Real.cos t ^ 2 / 2 := by nlinarith
      have hv3 : (Real.cos t ^ 2) ^ 3 ≤ Real.cos t ^ 2 / 4 := by nlinarith
      have hb := (deriv_sub_approxFirstPoly_bounds t).2
      linarith
    have hprim : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ x / 2 + Real.sin (2 * x) / 4)
        (Real.cos t ^ 2) t := fun t ↦ by
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / 4) (Real.cos (2 * t) / 2) t := by
        have h := (Real.hasDerivAt_sin (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))
        exact (h.div_const 4).congr_deriv (by ring)
      have h := ((hasDerivAt_id t).div_const 2).add h2
      refine h.congr_deriv ?_
      have hc2 : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      linarith
    have hcos_int : (∫ t in (Real.pi / 4)..(Real.pi / 2), Real.cos t ^ 2) =
        Real.pi / 8 - 1 / 4 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
        ((Real.continuous_cos.pow 2).intervalIntegrable _ _)]
      rw [show 2 * (Real.pi / 2) = Real.pi by ring,
        show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        Real.sin_pi, Real.sin_pi_div_two]
      ring
    rw [intervalIntegral.integral_const_mul, hcos_int] at hstep
    have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
    linarith
  obtain ⟨hR_lo, _⟩ := integral_R_half_quad_bounds ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hw4 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
  rw [hw4] at hR_lo
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hR_lb : -(70 : ℝ) / 1000000 ≤
      ∫ t in (Real.pi / 4)..(Real.pi / 2),
        (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
          approxFirstPoly (Real.cos t ^ 2)) := by linarith
  obtain ⟨hF4_lo, hF4_hi⟩ := approxFirstPrim_pi_div_four_bounds
  obtain ⟨hF2_lo, hF2_hi⟩ := approxFirstPrim_pi_div_two_bounds
  constructor <;> linarith

private lemma abs_exactIntegral_sub_approxFirst_lt_half_quad {y : ℝ}
    (hy : y ∈ Icc (Real.pi / 4) (Real.pi / 2)) :
    |exactIntegral y - approxFirst y| < (48 : ℝ) / 100000 := by
  let E : ℝ → ℝ := fun t ↦ exactIntegral t - approxFirst t
  have hE_half : E (Real.pi / 2) = 0 := by
    have h1 := exactIntegral_int_mul_pi_div_two 1
    simp only [Int.cast_one, one_mul] at h1
    dsimp only [E]
    rw [approxFirst_eq_scaleK_mul_periodicPart_add_linearPart,
      (periodicPart_eq_zero_iff (Real.pi / 2)).mpr ⟨1, by simp⟩,
      mul_zero, zero_add, h1]
    ring
  have hsp : -E y = (approxFirstPrim (Real.pi / 2) - approxFirstPrim y) +
      ∫ t in y..(Real.pi / 2),
        (deriv E t - approxFirstPoly (Real.cos t ^ 2)) := by
    have h := exactIntegral_sub_approxFirst_split y (Real.pi / 2)
    change E (Real.pi / 2) - E y = _ at h
    rw [hE_half, zero_sub] at h
    exact h
  obtain ⟨hR_lo, hR_hi⟩ := integral_R_half_quad_bounds hy
  obtain ⟨hF2_lo, hF2_hi⟩ := approxFirstPrim_pi_div_two_bounds
  have hFy := abs_le.mp (abs_approxFirstPrim_le_of_mem_Icc
    ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩)
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hy_w : Real.pi / 2 - y ≤ Real.pi / 4 := by linarith [hy.1]
  change |E y| < (48 : ℝ) / 100000
  rw [abs_lt]
  constructor <;> linarith

private lemma integral_R_ge_on_Icc {a b : ℝ} (hab : a ≤ b) :
    -(13 : ℝ) / 1000000 * (b - a) ≤
      ∫ t in a..b,
        (deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2)) := by
  have hconst : (∫ _t in a..b, (-(13 : ℝ) / 1000000)) = -(13 : ℝ) / 1000000 * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (continuous_deriv_sub_approxFirstPoly.intervalIntegrable (μ := volume) a b) fun t _ ↦ ?_
  have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hv1 : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have hv4 : (Real.cos t ^ 2) ^ 4 ≤ 1 := pow_le_one₀ hv0 hv1
  linarith [(deriv_sub_approxFirstPoly_bounds t).1]

private lemma integral_R_le_on_Icc {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b,
      (deriv (fun x ↦ exactIntegral x - approxFirst x) t - approxFirstPoly (Real.cos t ^ 2))) ≤
      (886 : ℝ) / 1000000 * (b - a) := by
  have hconst : (∫ _t in a..b, ((886 : ℝ) / 1000000)) = (886 : ℝ) / 1000000 * (b - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hab
    (continuous_deriv_sub_approxFirstPoly.intervalIntegrable (μ := volume) a b)
    intervalIntegrable_const fun t _ ↦ ?_
  have hv0 : 0 ≤ Real.cos t ^ 2 := sq_nonneg _
  have hv1 : Real.cos t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have hv2 : (Real.cos t ^ 2) ^ 2 ≤ 1 := pow_le_one₀ hv0 hv1
  have hv3 : (Real.cos t ^ 2) ^ 3 ≤ 1 := pow_le_one₀ hv0 hv1
  linarith [(deriv_sub_approxFirstPoly_bounds t).2]

private lemma abs_exactIntegral_sub_approxFirst_lt_first_quad {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) (Real.pi / 4)) :
    |exactIntegral y - approxFirst y| < (48 : ℝ) / 100000 := by
  let E : ℝ → ℝ := fun t ↦ exactIntegral t - approxFirst t
  have hE_zero : E 0 = 0 := by simp [E]
  have hF0 : approxFirstPrim 0 = 0 := by unfold approxFirstPrim; simp
  have hpi_hi : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  obtain ⟨hE4_lo, hE4_hi⟩ := exactIntegral_sub_approxFirst_pi_div_four_bounds
  change -(85 : ℝ) / 1000000 ≤ E (Real.pi / 4) at hE4_lo
  change E (Real.pi / 4) ≤ (88 : ℝ) / 1000000 at hE4_hi
  obtain ⟨hF4_lo, hF4_hi⟩ := approxFirstPrim_pi_div_four_bounds
  have hF_le18 := approxFirstPrim_le_of_mem_Icc_quarter hy
  have hE_hi : E y < (48 : ℝ) / 100000 := by
    rcases le_total y (Real.pi / 8) with hy8 | hy8
    · have hsp := exactIntegral_sub_approxFirst_split 0 y
      change E y - E 0 = _ at hsp
      rw [hE_zero, sub_zero] at hsp
      have hR := integral_R_le_on_Icc hy.1
      rw [sub_zero] at hR
      linarith
    · have hsp := exactIntegral_sub_approxFirst_split y (Real.pi / 4)
      change E (Real.pi / 4) - E y = _ at hsp
      have hR := integral_R_ge_on_Icc hy.2
      have hw : Real.pi / 4 - y ≤ Real.pi / 8 := by linarith
      linarith
  have hE_lo : -(48 / 100000 : ℝ) < E y := by
    have hsp := exactIntegral_sub_approxFirst_split 0 y
    change E y - E 0 = _ at hsp
    rw [hE_zero, sub_zero] at hsp
    have hR := integral_R_ge_on_Icc hy.1
    rw [sub_zero] at hR
    have hR' : -(13 : ℝ) / 1000000 ≤
        ∫ t in (0 : ℝ)..y,
          (deriv (fun x ↦ exactIntegral x - approxFirst x) t -
            approxFirstPoly (Real.cos t ^ 2)) := by
      have hy_lt : y < 1 := by linarith [hy.2]
      linarith
    have hF_ge : -(244 : ℝ) / 1000000 ≤ approxFirstPrim y := by
      rcases le_total y (Real.pi / 8) with hy8 | hy8
      · linarith [approxFirstPrim_ge_of_mem_Icc_eighth ⟨hy.1, hy8⟩]
      · rcases le_total y (Real.pi / 6) with hy6 | hy6
        · exact approxFirstPrim_ge_of_mem_Icc_eighth_sixth ⟨hy8, hy6⟩
        · linarith [approxFirstPrim_ge_of_mem_Icc_sixth_quarter ⟨hy6, hy.2⟩]
    linarith
  change |E y| < (48 : ℝ) / 100000
  rw [abs_lt]
  exact ⟨hE_lo, hE_hi⟩

/-- Unconditional global pointwise error bound $|C(x) - C_1(x)| < 4.8 \cdot 10^{-4}$ for every
$x \in \mathbb{R}$. -/
theorem abs_exactIntegral_sub_approxFirst_lt (x : ℝ) :
    |exactIntegral x - approxFirst x| < (48 : ℝ) / 100000 := by
  let E : ℝ → ℝ := fun t ↦ exactIntegral t - approxFirst t
  have hE_odd : ∀ t, E (-t) = -E t := fun t ↦ by
    dsimp only [E]
    rw [exactIntegral_neg, approxFirst_neg]
    ring
  have hE_per : Function.Periodic E Real.pi := fun t ↦ by
    have h1 := periodic_exactIntegral_sub_linearPart t
    have h2 := periodic_periodicCorrected_pi t
    dsimp only [E]
    rw [approxFirst_def, approxFirst_def]
    linarith
  have hE_bound_Icc : ∀ y ∈ Icc (0 : ℝ) (Real.pi / 2), |E y| < (48 : ℝ) / 100000 := by
    intro y hy
    rcases le_total y (Real.pi / 4) with hle | hge
    · exact abs_exactIntegral_sub_approxFirst_lt_first_quad ⟨hy.1, hle⟩
    · exact abs_exactIntegral_sub_approxFirst_lt_half_quad ⟨hge, hy.2⟩
  let n : ℤ := ⌊x / Real.pi⌋
  let r : ℝ := x - n * Real.pi
  have hr_nn : 0 ≤ r := by
    have hle := Int.floor_le (x / Real.pi)
    rw [le_div_iff₀ Real.pi_pos] at hle
    dsimp only [r, n]
    linarith
  have hr_lt : r < Real.pi := by
    have hlt := Int.lt_floor_add_one (x / Real.pi)
    rw [div_lt_iff₀ Real.pi_pos] at hlt
    dsimp only [r, n]
    linarith
  have hx_eq : E x = E r := by
    have hx_split : x = r + n * Real.pi := by dsimp only [r]; ring
    rw [hx_split, hE_per.int_mul n r]
  change |E x| < (48 : ℝ) / 100000
  rw [hx_eq]
  rcases le_total r (Real.pi / 2) with hle | hgt
  · exact hE_bound_Icc r ⟨hr_nn, hle⟩
  · have hsym : E (Real.pi - r) = -E r := by
      have harg : Real.pi - r = -r + Real.pi := by ring
      rw [harg, hE_per (-r), hE_odd r]
    have habs : |E r| = |E (Real.pi - r)| := by rw [hsym, abs_neg]
    rw [habs]
    exact hE_bound_Icc (Real.pi - r) ⟨by linarith, by linarith⟩

/-- Unconditional global definite-integral error bound
$\epsilon(l, u) = \left|\int_l^u \cos(\cos(x))\,\mathrm{d}x - C_1(u) + C_1(l)\right| <
9.6 \cdot 10^{-4}$ valid for all $l, u \in \mathbb{R}$. -/
theorem approxFirstError_lt (l u : ℝ) :
    approxFirstError l u < (96 : ℝ) / 100000 := by
  rw [approxFirstError_eq_exactIntegral]
  have hsplit : exactIntegral u - exactIntegral l - approxFirst u + approxFirst l =
      (exactIntegral u - approxFirst u) - (exactIntegral l - approxFirst l) := by ring
  rw [hsplit]
  have htri : |(exactIntegral u - approxFirst u) - (exactIntegral l - approxFirst l)| ≤
      |exactIntegral u - approxFirst u| + |exactIntegral l - approxFirst l| := abs_sub _ _
  linarith [abs_exactIntegral_sub_approxFirst_lt u, abs_exactIntegral_sub_approxFirst_lt l]

/-- Unconditional global definite-integral error bound $\epsilon(l, u) < 10^{-3}$ for all
$l, u \in \mathbb{R}$. -/
theorem approxFirstError_lt_thousandth (l u : ℝ) :
    approxFirstError l u < (1 : ℝ) / 1000 :=
  (approxFirstError_lt l u).trans (by norm_num)

/-- Vanishing $\tilde{P}(h \frac{\pi}{2}) = 0$ at every half-period node $h \frac{\pi}{2}$
($h \in \mathbb{Z}$). -/
theorem periodicPart_int_mul_pi_div_two (h : ℤ) :
    periodicPart (h * (Real.pi / 2)) = 0 :=
  (periodicPart_eq_zero_iff _).mpr ⟨h, rfl⟩

/-- Exact agreement $C_1(h \frac{\pi}{2}) = C(h \frac{\pi}{2})$ at every half-period node
$h \frac{\pi}{2}$ ($h \in \mathbb{Z}$). -/
theorem approxFirst_int_mul_pi_div_two (h : ℤ) :
    approxFirst (h * (Real.pi / 2)) = exactIntegral (h * (Real.pi / 2)) := by
  rw [approxFirst_eq_scaleK_mul_periodicPart_add_linearPart,
    periodicPart_int_mul_pi_div_two h, mul_zero, zero_add,
    exactIntegral_int_mul_pi_div_two h]

/-- Zero definite-integral error $\epsilon(h_1 \frac{\pi}{2}, h_2 \frac{\pi}{2}) = 0$ between any
two half-period nodes ($h_1, h_2 \in \mathbb{Z}$). -/
theorem approxFirstError_int_mul_pi_div_two (h₁ h₂ : ℤ) :
    approxFirstError (h₁ * (Real.pi / 2)) (h₂ * (Real.pi / 2)) = 0 := by
  rw [approxFirstError_eq_exactIntegral, approxFirst_int_mul_pi_div_two h₁,
    approxFirst_int_mul_pi_div_two h₂]
  norm_num

/-- Best-case zero-error scenario: when $l = h \frac{\pi}{2}$ and
$u = \frac{\pi}{2} + h \frac{\pi}{2}$ ($h \in \mathbb{Z}$), the approximation error is
$\epsilon(l, u) = 0$. -/
theorem approxFirstError_best_case (h : ℤ) :
    approxFirstError (h * (Real.pi / 2)) (Real.pi / 2 + h * (Real.pi / 2)) = 0 := by
  have hu : Real.pi / 2 + h * (Real.pi / 2) = ((h + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
    push_cast; ring
  rw [hu]
  exact approxFirstError_int_mul_pi_div_two h (h + 1)

end Papers.arxiv_2401_08080
