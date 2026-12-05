module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.NumberTheory.ModularForms.JacobiTheta.SimpleZero
import TauCeti.Probability.Distributions.Gaussian.Periodization

/-!
# Alternating Gaussian Lattice Series

This module develops the analytic theory of the alternating Gaussian lattice series
$$g_a(x) = \frac{1}{\sqrt{2\pi}} \sum_{k \in \mathbb{Z}} (-1)^k e^{-(x + ka)^2 / 2},$$
which governs the central-bin stay probability and sparsity threshold for $\{-a, 0, a\}$-valued
and $\{-a, a\}$-valued adversarial perturbations of standard normal samples in Gleb Smirnov,
*Detecting adversarial attacks on random samples* (`arXiv:2408.06166v1`).

We establish summability, even symmetry, $a$-anti-periodicity, boundary zeros at $\pm a / 2$,
factorization through Mathlib's two-variable Jacobi theta function `jacobiTheta₂`, the
Poisson-summation exponential series representation, continuity, nonvanishing and strict positivity
on $(-a / 2, a / 2)$, and strict domination by the standard Gaussian density
`gaussianPDFReal 0 1`, together with reusable strictly decreasing alternating-series comparison
lemmas and Gaussian integral identities.

## Main declarations

- `Papers.«arxiv-2408.06166».alternating_tsum_pos_of_strictAnti`,
  `Papers.«arxiv-2408.06166».alternating_tsum_lt_first_of_strictAnti`,
  `Papers.«arxiv-2408.06166».first_sub_second_lt_alternating_tsum_of_strictAnti`,
  `Papers.«arxiv-2408.06166».tsum_int_split_zero`,
  `Papers.«arxiv-2408.06166».gaussianReal_real_eq_integral`:
  reusable strictly decreasing alternating-series inequalities, zero-split integer summation, and
  standard normal measure-to-integral identity.
- `Papers.«arxiv-2408.06166».alternatingGaussian`: the alternating periodized standard Gaussian
  density $g_a(x)$, with `alternatingGaussian_def`, `alternatingGaussian_eq_tsum_gaussianPDFReal`,
  `alternatingGaussian_zero_left`, and `summable_alternatingGaussian_term`.
- `Papers.«arxiv-2408.06166».alternatingGaussian_neg`,
  `Papers.«arxiv-2408.06166».alternatingGaussian_add_period`,
  `Papers.«arxiv-2408.06166».alternatingGaussian_half`,
  `Papers.«arxiv-2408.06166».alternatingGaussian_neg_half`,
  `Papers.«arxiv-2408.06166».continuous_alternatingGaussian`:
  even symmetry, anti-periodicity of period $a$, vanishing at $\pm a / 2$, and continuity for
  $a > 0$.
- `Papers.«arxiv-2408.06166».ofReal_alternatingGaussian_eq_mul_jacobiTheta₂`,
  `Papers.«arxiv-2408.06166».ofReal_alternatingGaussian_eq_poisson_tsum`,
  `Papers.«arxiv-2408.06166».summable_poisson_bound`:
  factorization through Mathlib's `jacobiTheta₂` and the Poisson-summation Fourier expansion.
- `Papers.«arxiv-2408.06166».alternatingGaussian_ne_zero_of_abs_lt_half`,
  `Papers.«arxiv-2408.06166».alternatingGaussian_pos_of_abs_lt_half`,
  `Papers.«arxiv-2408.06166».alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half`:
  nonvanishing and strict positivity on $(-a / 2, a / 2)$, and strict upper bound by the standard
  Gaussian density `gaussianPDFReal 0 1`.

## Source correspondence

- `main.tex` (`arXiv:2408.06166v1`):
  - Section 1 (`\label{intro}`), Equation (`\label{g}`, lines 187–190):
    `Papers.«arxiv-2408.06166».alternatingGaussian`.
  - Section 4 (`\label{g_testing}`), Poisson summation expansion (lines 532–555):
    `Papers.«arxiv-2408.06166».ofReal_alternatingGaussian_eq_mul_jacobiTheta₂`,
    `Papers.«arxiv-2408.06166».ofReal_alternatingGaussian_eq_poisson_tsum`.
  - Section 5 (`\label{generator}`), Equations (`\label{positive}`, `\label{nozero}`) and upper
    bound (lines 674–723):
    `Papers.«arxiv-2408.06166».alternatingGaussian_ne_zero_of_abs_lt_half`,
    `Papers.«arxiv-2408.06166».alternatingGaussian_pos_of_abs_lt_half`,
    `Papers.«arxiv-2408.06166».alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half`,
    `Papers.«arxiv-2408.06166».alternatingGaussian_half`,
    `Papers.«arxiv-2408.06166».alternatingGaussian_neg_half`.
-/

@[expose] public section

namespace Papers.arxiv_2408_06166

open Complex Filter MeasureTheory Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Real

/-! ### Alternating-Series, Integer-Summation, and Gaussian Integral Helpers -/

/-- An alternating series `∑' k : ℕ, (-1 : ℝ) ^ k * f k` with strictly decreasing summable
terms is strictly positive. -/
lemma alternating_tsum_pos_of_strictAnti {f : ℕ → ℝ} (hanti : StrictAnti f)
    (hsum : Summable f) : 0 < ∑' k : ℕ, (-1 : ℝ) ^ k * f k := by
  have heven : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m) * f (2 * m) :=
    hsum.alternating.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable fun m : ℕ ↦ (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1) :=
    hsum.alternating.comp_injective fun _ _ hab ↦ by omega
  have heven' : Summable fun m : ℕ ↦ f (2 * m) := heven.congr fun _ ↦ by simp
  have hodd' : Summable fun m : ℕ ↦ f (2 * m + 1) :=
    hodd.neg.congr fun m ↦ by rw [pow_add, pow_one]; simp
  rw [← tsum_even_add_odd heven hodd]
  have h1 : (∑' m : ℕ, (-1 : ℝ) ^ (2 * m) * f (2 * m)) = ∑' m : ℕ, f (2 * m) :=
    tsum_congr fun _ ↦ by simp
  have h2 :
      (∑' m : ℕ, (-1 : ℝ) ^ (2 * m + 1) * f (2 * m + 1)) = -(∑' m : ℕ, f (2 * m + 1)) := by
    rw [← tsum_neg]
    exact tsum_congr fun m ↦ by rw [pow_add, pow_one]; simp
  rw [h1, h2, ← sub_eq_add_neg, ← heven'.tsum_sub hodd']
  exact (heven'.sub hodd').tsum_pos (fun m ↦ sub_nonneg.mpr (hanti (by omega)).le) 0
    (sub_pos.mpr (hanti zero_lt_one))

private lemma alternating_tsum_peel_zero {f : ℕ → ℝ} (hsum : Summable f) :
    (∑' k : ℕ, (-1 : ℝ) ^ k * f k) = f 0 - ∑' k : ℕ, (-1 : ℝ) ^ k * f (k + 1) := by
  rw [hsum.alternating.tsum_eq_zero_add, pow_zero, one_mul, sub_eq_add_neg, ← tsum_neg]
  congr 1
  exact tsum_congr fun k ↦ by rw [pow_succ]; ring

/-- An alternating series `∑' k : ℕ, (-1 : ℝ) ^ k * f k` with strictly decreasing summable
terms is strictly less than its initial term `f 0`. -/
lemma alternating_tsum_lt_first_of_strictAnti {f : ℕ → ℝ} (hanti : StrictAnti f)
    (hsum : Summable f) : ∑' k : ℕ, (-1 : ℝ) ^ k * f k < f 0 := by
  rw [alternating_tsum_peel_zero hsum]
  have hpos := alternating_tsum_pos_of_strictAnti
    (fun _ _ hab ↦ hanti (Nat.add_lt_add_right hab 1)) ((summable_nat_add_iff 1).mpr hsum)
  linarith

/-- An alternating series `∑' k : ℕ, (-1 : ℝ) ^ k * f k` with strictly decreasing summable
terms strictly exceeds the two-term partial sum `f 0 - f 1`. -/
lemma first_sub_second_lt_alternating_tsum_of_strictAnti {f : ℕ → ℝ} (hanti : StrictAnti f)
    (hsum : Summable f) : f 0 - f 1 < ∑' k : ℕ, (-1 : ℝ) ^ k * f k := by
  rw [alternating_tsum_peel_zero hsum]
  have hlt := alternating_tsum_lt_first_of_strictAnti
    (fun _ _ hab ↦ hanti (Nat.add_lt_add_right hab 1)) ((summable_nat_add_iff 1).mpr hsum)
  linarith

/-- Splitting a summable integer-indexed series at `0` into positive, zero, and negative parts. -/
lemma tsum_int_split_zero {f : ℤ → ℝ} (hf : Summable f) :
    (∑' k : ℤ, f k) =
      (∑' n : ℕ, f ((n : ℤ) + 1)) + f 0 + (∑' n : ℕ, f (-((n : ℤ) + 1))) := by
  have hp : Summable (fun n : ℕ ↦ f ((n : ℤ) + 1)) :=
    hf.comp_injective fun _ _ hmn ↦ Int.ofNat.inj (add_right_cancel hmn)
  have hn : Summable (fun n : ℕ ↦ f (-((n : ℤ) + 1))) :=
    hf.comp_injective fun _ _ hmn ↦ Int.ofNat.inj (add_right_cancel (neg_inj.mp hmn))
  exact tsum_of_add_one_of_neg_add_one hp hn

/-- Expressing the real-valued standard normal probability `(gaussianReal 0 1).real s` as the
set integral of its density `gaussianPDFReal 0 1` over `s`. -/
lemma gaussianReal_real_eq_integral (s : Set ℝ) :
    (gaussianReal 0 1).real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero s,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_one (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private lemma gaussianPDFReal_zero_one_eq (y : ℝ) :
    gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

/-! ### Alternating Gaussian Lattice Series `alternatingGaussian` -/

/-- The alternating periodized standard Gaussian series
$g_a(x) = (2\pi)^{-1/2} \sum_{k \in \mathbb{Z}} (-1)^k \exp(-(x + k a)^2 / 2)$. -/
noncomputable def alternatingGaussian (a x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2)

/-- Definitional unfolding of `Papers.«arxiv-2408.06166».alternatingGaussian`. -/
lemma alternatingGaussian_def (a x : ℝ) :
    alternatingGaussian a x =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2) :=
  rfl

/-- Representation of `alternatingGaussian` as the alternating lattice sum of standard Gaussian
densities `gaussianPDFReal 0 1 (x + k * a)`. -/
theorem alternatingGaussian_eq_tsum_gaussianPDFReal (a x : ℝ) :
    alternatingGaussian a x =
      ∑' k : ℤ, (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a) := by
  rw [alternatingGaussian_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [gaussianPDFReal_zero_one_eq]
  ring

/-- At period $a = 0$, the series is not summable and `alternatingGaussian 0 x` vanishes. -/
@[simp]
theorem alternatingGaussian_zero_left (x : ℝ) : alternatingGaussian 0 x = 0 := by
  rw [alternatingGaussian_def]
  have hns :
      ¬ Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-(x + (k : ℝ) * 0) ^ 2 / 2)) := by
    intro hs
    have ht := (hs.comp_injective Nat.cast_injective).tendsto_atTop_zero.norm
    have hconst : (fun n : ℕ ↦
        ‖(-1 : ℝ) ^ (n : ℤ) * Real.exp (-(x + ((n : ℤ) : ℝ) * 0) ^ 2 / 2)‖) =
        fun _ : ℕ ↦ Real.exp (-x ^ 2 / 2) := by
      ext n
      simp [abs_of_pos (Real.exp_pos _)]
    simp only [Function.comp_def] at ht
    rw [hconst, tendsto_const_nhds_iff, norm_zero] at ht
    exact (Real.exp_ne_zero _) ht
  rw [tsum_eq_zero_of_not_summable hns, mul_zero]

/-- For every $a \neq 0$ and $x \in \mathbb{R}$, the alternating Gaussian lattice series
$k \mapsto (-1)^k \exp(-(x + k a)^2 / 2)$ is summable. -/
theorem summable_alternatingGaussian_term {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2)) := by
  have hpdf := TauCeti.Probability.summable_gaussianPDFReal_add_zsmul 0 1 ha x
  have hexp : Summable (fun k : ℤ ↦ Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2)) := by
    refine (hpdf.mul_left (Real.sqrt (2 * Real.pi))).congr fun k ↦ ?_
    rw [zsmul_eq_mul, gaussianPDFReal_zero_one_eq, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]
  refine hexp.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (Real.exp_pos _)]

private lemma summable_alternatingGaussian_pdf {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Summable (fun k : ℤ ↦ (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a)) := by
  refine ((summable_alternatingGaussian_term ha x).mul_left
    (Real.sqrt (2 * Real.pi))⁻¹).congr fun k ↦ ?_
  rw [gaussianPDFReal_zero_one_eq]
  ring

/-- Evenness of `alternatingGaussian` in the spatial variable $x$. -/
@[simp]
theorem alternatingGaussian_neg (a x : ℝ) :
    alternatingGaussian a (-x) = alternatingGaussian a x := by
  rw [alternatingGaussian_def, alternatingGaussian_def]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg, neg_one_zpow_neg]
  congr 2
  ring

/-- Anti-periodicity of `alternatingGaussian` under translation by the period $a \neq 0$:
$g_a(x + a) = -g_a(x)$. -/
theorem alternatingGaussian_add_period {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    alternatingGaussian a (x + a) = -alternatingGaussian a x := by
  have hs := (summable_alternatingGaussian_term ha x).hasSum.neg
  have hshift :
      HasSum (fun k : ℤ ↦ (-1 : ℝ) ^ k * Real.exp (-(x + a + (k : ℝ) * a) ^ 2 / 2))
        (-∑' k : ℤ, (-1 : ℝ) ^ k * Real.exp (-(x + (k : ℝ) * a) ^ 2 / 2)) := by
    refine ((Equiv.addRight (1 : ℤ)).hasSum_iff.mpr hs).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addRight, neg_one_zpow_add_one,
      Int.cast_add, Int.cast_one, neg_mul, neg_neg]
    congr 2
    ring
  rw [alternatingGaussian_def, alternatingGaussian_def, hshift.tsum_eq, mul_neg]

/-- Boundary zero at $x = a / 2$ for $a \neq 0$: $g_a(a / 2) = 0$. -/
theorem alternatingGaussian_half {a : ℝ} (ha : a ≠ 0) : alternatingGaussian a (a / 2) = 0 := by
  have h := alternatingGaussian_add_period ha (-(a / 2))
  rw [show -(a / 2) + a = a / 2 by ring, alternatingGaussian_neg] at h
  linarith

/-- Boundary zero at $x = -a / 2$ for $a \neq 0$: $g_a(-a / 2) = 0$. -/
theorem alternatingGaussian_neg_half {a : ℝ} (ha : a ≠ 0) :
    alternatingGaussian a (-a / 2) = 0 := by
  rw [neg_div, alternatingGaussian_neg, alternatingGaussian_half ha]

private lemma im_tau_eq {a : ℝ} :
    (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)).im = a ^ 2 / (2 * Real.pi) := by
  have h : (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi) : ℂ) =
      ((a ^ 2 / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.im_ofReal_mul, Complex.I_im, mul_one]

private lemma im_tau_pos {a : ℝ} (ha : 0 < a) :
    0 < (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)).im := by
  rw [im_tau_eq]
  positivity

/-- Factorization of `alternatingGaussian` through the standard Gaussian density and Mathlib's
two-variable Jacobi theta function `jacobiTheta₂` for $a > 0$. -/
theorem ofReal_alternatingGaussian_eq_mul_jacobiTheta₂ {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (alternatingGaussian a x : ℂ) =
      (gaussianPDFReal 0 1 x : ℂ) *
        jacobiTheta₂ (1 / 2 + Complex.I * (a : ℂ) * (x : ℂ) / (2 * Real.pi))
          (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)) := by
  set z : ℂ := 1 / 2 + Complex.I * (a : ℂ) * (x : ℂ) / (2 * Real.pi)
  set τ : ℂ := Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)
  have hlhs := Complex.ofRealCLM.hasSum
    (((summable_alternatingGaussian_term ha.ne' x).hasSum).mul_left (Real.sqrt (2 * Real.pi))⁻¹)
  have hrhs := (hasSum_jacobiTheta₂_term z (im_tau_pos ha)).mul_left (gaussianPDFReal 0 1 x : ℂ)
  refine hlhs.unique (hrhs.congr_fun fun k ↦ ?_)
  rw [gaussianPDFReal_zero_one_eq, jacobiTheta₂_term]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * z +
          (Real.pi : ℂ) * Complex.I * (k : ℂ) ^ 2 * τ =
        (k : ℂ) * ((Real.pi : ℂ) * Complex.I) +
          (-((k : ℝ) * a * x + (k : ℝ) ^ 2 * a ^ 2 / 2) : ℝ) := by
    simp only [z, τ]
    push_cast
    field_simp [hpi]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hneg1 : cexp ((k : ℂ) * ((Real.pi : ℂ) * Complex.I)) = ((-1 : ℝ) ^ k : ℝ) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
    push_cast
    rfl
  rw [hexp, Complex.exp_add, hneg1, ← Complex.ofReal_exp, Complex.ofRealCLM_apply,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj,
    mul_assoc, mul_left_comm (Real.exp (-x ^ 2 / 2)), ← Real.exp_add]
  congr 3
  ring

/-- Continuity of `alternatingGaussian a` for every $a > 0$. -/
theorem continuous_alternatingGaussian {a : ℝ} (ha : 0 < a) :
    Continuous (alternatingGaussian a) := by
  have hre : ∀ x : ℝ, alternatingGaussian a x =
      ((gaussianPDFReal 0 1 x : ℂ) *
        jacobiTheta₂ (1 / 2 + Complex.I * (a : ℂ) * (x : ℂ) / (2 * Real.pi))
          (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi))).re := fun x ↦ by
    rw [← ofReal_alternatingGaussian_eq_mul_jacobiTheta₂ ha x, Complex.ofReal_re]
  rw [funext hre]
  have hθ : Continuous (fun z : ℂ ↦ jacobiTheta₂ z (Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi))) :=
    Differentiable.continuous fun z ↦ differentiableAt_jacobiTheta₂_fst z (im_tau_pos ha)
  have hpdf : Continuous (gaussianPDFReal 0 1) := by
    rw [funext gaussianPDFReal_zero_one_eq]; fun_prop
  exact Complex.continuous_re.comp
    ((Complex.continuous_ofReal.comp hpdf).mul (hθ.comp (by fun_prop)))

/-- Zero-free strip (`\eqref{nozero}`): for $a > 0$ and $|x| < a / 2$,
`alternatingGaussian a x ≠ 0`. -/
theorem alternatingGaussian_ne_zero_of_abs_lt_half {a x : ℝ} (ha : 0 < a) (hx : |x| < a / 2) :
    alternatingGaussian a x ≠ 0 := by
  intro h0
  set z : ℂ := 1 / 2 + Complex.I * (a : ℂ) * (x : ℂ) / (2 * Real.pi)
  set τ : ℂ := Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)
  have hmul := ofReal_alternatingGaussian_eq_mul_jacobiTheta₂ ha x
  rw [h0, Complex.ofReal_zero] at hmul
  have hpdf_ne : (gaussianPDFReal 0 1 x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  have hθ0 : jacobiTheta₂ z τ = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hpdf_ne
  obtain ⟨m, n, hmn⟩ :=
    PeriodPair.mem_lattice.mp ((jacobiTheta₂_eq_zero_iff (im_tau_pos ha) z).mp hθ0)
  simp only [UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one] at hmn
  have him := congr_arg Complex.im hmn
  have hzim : z.im = a * x / (2 * Real.pi) := by
    have hz' : z = (1 / 2 : ℝ) + ((a * x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      simp only [z]; push_cast; ring
    rw [hz', Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.I_im, mul_one]
  have hlhs_im :
      (z + (1 + τ) / 2).im = a * x / (2 * Real.pi) + a ^ 2 / (4 * Real.pi) := by
    rw [show z + (1 + τ) / 2 = z + (1 / 2 : ℝ) + (1 / 2 : ℝ) * τ by push_cast; ring,
      Complex.add_im, Complex.add_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul,
      hzim, im_tau_eq]
    ring
  have hrhs_im : ((m : ℂ) * τ + (n : ℂ)).im = (m : ℝ) * (a ^ 2 / (2 * Real.pi)) := by
    rw [Complex.add_im, ← Complex.ofReal_intCast, Complex.im_ofReal_mul,
      ← Complex.ofReal_intCast, Complex.ofReal_im, add_zero, im_tau_eq]
  rw [hlhs_im, hrhs_im] at him
  have hm_eq : (m : ℝ) = (x + a / 2) / a := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp [hpi_ne, ha_ne] at him ⊢
    linarith
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have hm0 : 0 < m := Int.cast_pos.mp (hm_eq ▸ div_pos (by linarith) ha)
  have hm1 : m < 1 := by
    exact_mod_cast (hm_eq ▸ (div_lt_one ha).mpr (by linarith) : (m : ℝ) < 1)
  omega

/-- Poisson-summation Fourier expansion of `alternatingGaussian a x` for $a > 0$. -/
theorem ofReal_alternatingGaussian_eq_poisson_tsum {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (alternatingGaussian a x : ℂ) =
      (a : ℂ)⁻¹ *
        ∑' m : ℤ,
          cexp (-((2 * (m : ℂ) - 1) ^ 2 * (Real.pi : ℂ) ^ 2) / (2 * (a : ℂ) ^ 2) +
            (2 * (m : ℂ) - 1) * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (a : ℂ)) := by
  rw [ofReal_alternatingGaussian_eq_mul_jacobiTheta₂ ha x]
  set z : ℂ := 1 / 2 + Complex.I * (a : ℂ) * (x : ℂ) / (2 * Real.pi)
  set τ : ℂ := Complex.I * (a : ℂ) ^ 2 / (2 * Real.pi)
  rw [jacobiTheta₂_functional_equation z τ, jacobiTheta₂]
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hτ_ne : τ ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 ha_ne))
    (mul_ne_zero two_ne_zero hpi_ne)
  have hnegIτ : -Complex.I * τ = ((a ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [τ]; push_cast; field_simp [hpi_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hcpow : (-Complex.I * τ) ^ (1 / 2 : ℂ) = (a : ℂ) / (Real.sqrt (2 * Real.pi) : ℂ) := by
    rw [hnegIτ, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ a ^ 2 / (2 * Real.pi))]
    norm_cast
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg a), Real.sqrt_sq ha.le]
  have hpref :
      (gaussianPDFReal 0 1 x : ℂ) *
          (1 / (-Complex.I * τ) ^ (1 / 2 : ℂ) *
            cexp (-(Real.pi : ℂ) * Complex.I * z ^ 2 / τ)) =
        (a : ℂ)⁻¹ * cexp ((-(x ^ 2 / 2) : ℝ) - (Real.pi : ℂ) * Complex.I * z ^ 2 / τ) := by
    rw [gaussianPDFReal_zero_one_eq, hcpow]
    push_cast
    rw [sub_eq_add_neg, Complex.exp_add,
      show -((x : ℂ) ^ 2 / 2) = -(x : ℂ) ^ 2 / 2 by ring,
      show -((Real.pi : ℂ) * Complex.I * z ^ 2 / τ) =
        -(Real.pi : ℂ) * Complex.I * z ^ 2 / τ by ring]
    field_simp [ha_ne, hsqrt_ne]
  rw [← mul_assoc, hpref, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun m ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  simp only [z, τ]
  push_cast
  field_simp [ha_ne, hpi_ne, hτ_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Summability of the Gaussian-decaying odd-harmonic envelope in the Poisson summation series of
`alternatingGaussian a` for $a > 0$. -/
lemma summable_poisson_bound {a : ℝ} (ha : 0 < a) :
    Summable (fun m : ℤ ↦
      Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2))) := by
  have hb : 0 < 2 * a ^ 2 / (4 * Real.pi ^ 2) := by positivity
  refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (1 / 2) hb).congr fun m ↦ ?_
  rw [pow_zero, one_mul]
  congr 1
  field_simp [Real.pi_ne_zero, ha.ne']
  ring

private lemma alternatingGaussian_zero_pos {a : ℝ} (ha : 0 < a) :
    0 < alternatingGaussian a 0 := by
  have hc := ofReal_alternatingGaussian_eq_poisson_tsum ha 0
  have hsimp :
      (alternatingGaussian a 0 : ℂ) =
        ((a⁻¹ * ∑' m : ℤ,
          Real.exp (-((2 * (m : ℝ) - 1) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)) : ℝ) : ℂ) := by
    rw [hc]
    push_cast
    congr 1
    exact tsum_congr fun m ↦ by simp
  rw [Complex.ofReal_injective hsimp]
  exact mul_pos (inv_pos.mpr ha)
    ((summable_poisson_bound ha).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _))

/-- Strict positivity on the central bin (`\eqref{positive}`): for $a > 0$ and $|x| < a / 2$,
`0 < alternatingGaussian a x`. -/
theorem alternatingGaussian_pos_of_abs_lt_half {a x : ℝ} (ha : 0 < a) (hx : |x| < a / 2) :
    0 < alternatingGaussian a x := by
  by_contra! hle
  have hlt : alternatingGaussian a x < 0 :=
    lt_of_le_of_ne hle (alternatingGaussian_ne_zero_of_abs_lt_half ha hx)
  have h0 : 0 < alternatingGaussian a 0 := alternatingGaussian_zero_pos ha
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  have h0_mem : (0 : ℝ) ∈ Ioo (-a / 2) (a / 2) := ⟨by linarith, by linarith⟩
  have hx_mem : x ∈ Ioo (-a / 2) (a / 2) := ⟨by linarith, hx2⟩
  have hivt := isPreconnected_Ioo.intermediate_value hx_mem h0_mem
    (continuous_alternatingGaussian ha).continuousOn
  obtain ⟨y, hy_mem, hy_eq⟩ := hivt ⟨hlt.le, h0.le⟩
  exact alternatingGaussian_ne_zero_of_abs_lt_half ha
    (abs_lt.mpr ⟨by linarith [hy_mem.1], hy_mem.2⟩) hy_eq

private lemma strictAnti_shifted_pdf {a x : ℝ} (ha : 0 < a) (hx : -a / 2 < x) :
    StrictAnti (fun n : ℕ ↦ gaussianPDFReal 0 1 (x + ((n : ℝ) + 1) * a)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  simp only [gaussianPDFReal_zero_one_eq]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by positivity)
  push_cast
  have hna : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg n) ha.le
  have hprod : 0 < a * (2 * x + (2 * (n : ℝ) + 3) * a) := mul_pos ha (by linarith)
  have hdiff : (x + ((n : ℝ) + 1 + 1) * a) ^ 2 - (x + ((n : ℝ) + 1) * a) ^ 2 =
      a * (2 * x + (2 * (n : ℝ) + 3) * a) := by ring
  linarith

private lemma summable_shifted_pdf {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    Summable (fun n : ℕ ↦ gaussianPDFReal 0 1 (x + ((n : ℝ) + 1) * a)) := by
  have hp := TauCeti.Probability.summable_gaussianPDFReal_add_zsmul 0 1 ha x
  refine (hp.comp_injective (fun m n hmn ↦
    Int.ofNat.inj (add_right_cancel (hmn : (m : ℤ) + 1 = (n : ℤ) + 1)))).congr fun n ↦ ?_
  simp [zsmul_eq_mul]

/-- Strict upper bound by the standard Gaussian density on the central bin: for $a > 0$ and
$|x| < a / 2$, `alternatingGaussian a x < gaussianPDFReal 0 1 x`. -/
theorem alternatingGaussian_lt_gaussianPDFReal_of_abs_lt_half {a x : ℝ} (ha : 0 < a)
    (hx : |x| < a / 2) : alternatingGaussian a x < gaussianPDFReal 0 1 x := by
  obtain ⟨hx1, hx2⟩ := abs_lt.mp hx
  let term : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k * gaussianPDFReal 0 1 (x + (k : ℝ) * a)
  have hsum : Summable term := summable_alternatingGaussian_pdf ha.ne' x
  have hsplit : alternatingGaussian a x =
      (∑' n : ℕ, term ((n : ℤ) + 1)) + term 0 + (∑' n : ℕ, term (-((n : ℤ) + 1))) := by
    rw [alternatingGaussian_eq_tsum_gaussianPDFReal]
    exact tsum_int_split_zero hsum
  have hterm0 : term 0 = gaussianPDFReal 0 1 x := by simp [term]
  have heq₁ : (∑' n : ℕ, term ((n : ℤ) + 1)) =
      -(∑' n : ℕ, (-1 : ℝ) ^ n * gaussianPDFReal 0 1 (x + ((n : ℝ) + 1) * a)) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [term, neg_one_zpow_add_one, zpow_natCast, Int.cast_add, Int.cast_natCast,
      Int.cast_one, neg_mul]
  have heq₂ : (∑' n : ℕ, term (-((n : ℤ) + 1))) =
      -(∑' n : ℕ, (-1 : ℝ) ^ n * gaussianPDFReal 0 1 (-x + ((n : ℝ) + 1) * a)) := by
    rw [← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    simp only [term, neg_one_zpow_neg, neg_one_zpow_add_one, zpow_natCast, Int.cast_neg,
      Int.cast_add, Int.cast_natCast, Int.cast_one, gaussianPDFReal_zero_one_eq]
    have hsq : (x + -((n : ℝ) + 1) * a) ^ 2 = (-x + ((n : ℝ) + 1) * a) ^ 2 := by ring
    rw [hsq]
    ring
  rw [hsplit, hterm0, heq₁, heq₂]
  linarith [alternating_tsum_pos_of_strictAnti (strictAnti_shifted_pdf ha (by linarith))
      (summable_shifted_pdf ha.ne' x),
    alternating_tsum_pos_of_strictAnti (strictAnti_shifted_pdf ha (by linarith))
      (summable_shifted_pdf ha.ne' (-x))]

end Papers.arxiv_2408_06166
