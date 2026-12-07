module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, Dashdondog Tsedenbayar,
   "On the real and imaginary parts of powers of the Volterra operator", arXiv:2402.09287,
   https://arxiv.org/abs/2402.09287. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09287.VolterraPowers

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hilbert–Schmidt Norms of Real and Imaginary Parts of Volterra Powers

This module formalizes the Hilbert–Schmidt norm formulas and bounds from Section 3
(`\label{S:norms}`) of Ransford and Tsedenbayar (`arXiv:2402.09287v1`): exact evaluation of
$\|\mathrm{Re}(V^n)\|_{\mathrm{HS}}$ and $\|\mathrm{Im}(V^n)\|_{\mathrm{HS}}$, the parallelogram
relation with $\|V^n\|_{\mathrm{HS}}$, the lower bound on $\|(\mathrm{Re}(V^n))^2\|_{\mathrm{HS}}$,
the Hilbert–Schmidt norm of $(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2 = \mathrm{Re}(V^{2n})$,
and the resulting lower bound on $\|(\mathrm{Im}(V^n))^2\|_{\mathrm{HS}}$.

## Main declarations

- `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_realPart_volterraPow`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_imaginaryPart_volterraPow`: exact evaluation of
  $\|\mathrm{Re}(V^n)\|_{\mathrm{HS}}$ and $\|\mathrm{Im}(V^n)\|_{\mathrm{HS}}$ for $n \ge 1$
  (Theorem `\ref{T:HS}`).
- `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_realPart_eq_div_sqrt_two_volterraPow`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_imaginaryPart_eq_div_sqrt_two_volterraPow`:
  comparison with $\|V^n\|_{\mathrm{HS}} / \sqrt{2}$ (`\eqref{E:parallelogram}`).
- `Papers.«arxiv-2402.09287».le_hilbertSchmidtNorm_realPart_volterraPow_sq`,
  `Papers.«arxiv-2402.09287».errata_sq_kernel_split_counterexample`,
  `Papers.«arxiv-2402.09287».errata_sq_n_two_counterexample`: repaired lower bound on
  $\|(\mathrm{Re}(V^n))^2\|_{\mathrm{HS}}$ for $n \ge 1$ (Lemma `\ref{L:sq}`) with $4(n - 1)!^2$
  in place of $2(n - 1)!^2$, together with counterexamples to the intermediate equality on line
  509 and to the printed $n = 2$ inequality.
- `Papers.«arxiv-2402.09287».realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq`,
  `Papers.«arxiv-2402.09287».hilbertSchmidtNorm_realPart_sq_sub_imaginaryPart_sq`: identity
  $(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2 = \mathrm{Re}(V^{2n})$ and exact evaluation of
  $\|(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2\|_{\mathrm{HS}}$ for $n \ge 1$
  (Lemma `\ref{L:sqdiff}`).
- `Papers.«arxiv-2402.09287».le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq`: repaired lower
  bound on $\|(\mathrm{Im}(V^n))^2\|_{\mathrm{HS}}$ for $n \ge 1$ (Lemma `\ref{L:sq2}`).

## Source correspondence

- `paper_v4.tex` (`arXiv:2402.09287v1`), Section 3
  (`\label{S:norms}`):
  - Theorem `\ref{T:HS}` and `\eqref{E:doubleint}` (lines 400–428):
    `hilbertSchmidtNorm_realPart_volterraPow`, `hilbertSchmidtNorm_imaginaryPart_volterraPow`
  - Remark `\eqref{E:parallelogram}` (lines 430–452):
    `hilbertSchmidtNorm_realPart_eq_div_sqrt_two_volterraPow`,
    `hilbertSchmidtNorm_imaginaryPart_eq_div_sqrt_two_volterraPow`
  - Lemma `\ref{L:sq}` (lines 489–523):
    `le_hilbertSchmidtNorm_realPart_volterraPow_sq`, `errata_sq_kernel_split_counterexample`,
    `errata_sq_n_two_counterexample`
  - Lemma `\ref{L:sqdiff}` (lines 533–548):
    `realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq`,
    `hilbertSchmidtNorm_realPart_sq_sub_imaginaryPart_sq`
  - Lemma `\ref{L:sq2}` (lines 550–570):
    `le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq`

## Formalization notes

- In `paper_v4.tex`, Section 3 (proof of Lemma `\ref{L:sq}`, line 509), the display claims that
  for $0 \le x \le y \le 1$,
  $(\int_0^x + \int_y^1) |x - t|^{n - 1} |t - y|^{n - 1}\,dt =
  2 \int_0^x (x - t)^{n - 1} (y - t)^{n - 1}\,dt$.
  Since $\int_y^1 (t - x)^{n - 1} (t - y)^{n - 1}\,dt =
  \int_0^{1 - y} u^{n - 1}(u + y - x)^{n - 1}\,du$, this equality fails whenever $x + y \ne 1$
  (for instance, at $n = 1, x = 0, y = 1 / 2$, the left-hand side is $1 / 2$ while the right-hand
  side is $0$; `errata_sq_kernel_split_counterexample`). Dropping the spurious factor of $2$
  yields $\int_0^1 |x - t|^{n - 1}|t - y|^{n - 1}\,dt \ge x^n y^{n - 1} / (2n - 1)$, which gives
  the sharp lower bound $\|(\mathrm{Re}(V^n))^2\|_{\mathrm{HS}} \ge
  \frac{1}{4(n - 1)!^2}\frac{1}{(2n - 1)\sqrt{2n(2n + 1)}}$
  (`le_hilbertSchmidtNorm_realPart_volterraPow_sq`). The printed bound in Lemma `\ref{L:sq}`
  (line 493, with $2(n - 1)!^2$ instead of $4(n - 1)!^2$) is false at $n = 2$, where
  $\|(\mathrm{Re}(V^2))^2\|_{\mathrm{HS}}^2 = 41 / 40320 < 1 / 720$
  (`errata_sq_n_two_counterexample`), and consequently Lemma `\ref{L:sq2}` (line 554) carries the
  repaired prefactor $1 / (4(n - 1)!^2)$ and factor $(1 - 2 \binom{2n - 2}{n - 1}^{-1})$
  (`le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_09287

open ComplexStarModule ContinuousLinearMap Filter MeasureTheory Set intervalIntegral
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

attribute [local instance] separableSpace_lp_two_unitIcc

section IntegrationHelpers

private lemma unitIccMeasure_eq : unitIccMeasure = volume.restrict (Icc (0 : ℝ) 1) := rfl

private lemma ae_mem_unitIcc : ∀ᵐ x ∂unitIccMeasure, x ∈ Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private lemma ae_mem_unitIcc_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure),
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 :=
  ((Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
    (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc).and
    ((Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually ae_mem_unitIcc)

private lemma ae_ne_unitIcc_prod :
    ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≠ p.2} :=
    Set.compl_ofPred (fun p : ℝ × ℝ ↦ p.1 = p.2) ▸
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae hm]
  refine .of_forall fun x ↦ ?_
  rw [eventually_iff, mem_ae_iff, show {y : ℝ | x ≠ y}ᶜ = {x} by ext y; simp [eq_comm]]
  exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ {x}).trans_eq Real.volume_singleton)

private lemma integral_unitIccMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) : ∫ x, g x ∂unitIccMeasure = ∫ x in (0 : ℝ)..1, g x := by
  rw [unitIccMeasure_eq, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma integral_unitIcc_indicator_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (g : ℝ → ℝ) :
    ∫ x, (Icc a b).indicator g x ∂unitIccMeasure = ∫ x in a..b, g x := by
  have hset : Icc (0 : ℝ) 1 ∩ Icc a b = Icc a b :=
    inter_eq_right.mpr (Icc_subset_Icc ha hb)
  rw [unitIccMeasure_eq, setIntegral_indicator measurableSet_Icc, hset,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

private lemma integrable_swap_prod {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitIccMeasure.prod unitIccMeasure)) :
    Integrable (fun p : ℝ × ℝ ↦ f p.swap) (unitIccMeasure.prod unitIccMeasure) :=
  memLp_one_iff_integrable.mp
    ((memLp_one_iff_integrable.mpr hf).comp_measurePreserving Measure.measurePreserving_swap)

private lemma norm_sq_lp_eq_integral_norm_sq {α 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α]
    {μ : Measure α} (f : Lp 𝕜 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h : ∀ x, ⟪f x, f x⟫_𝕜 = ((‖f x‖ ^ 2 : ℝ) : 𝕜) := fun x ↦ by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), L2.inner_def,
    integral_congr_ae (.of_forall h), _root_.integral_ofReal, RCLike.ofReal_re]

private lemma integral_unitIcc_prod_of_integrable (f : ℝ × ℝ → ℝ)
    (hf : Integrable f (unitIccMeasure.prod unitIccMeasure)) :
    ∫ p, f p ∂(unitIccMeasure.prod unitIccMeasure) =
      ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (x, t) := by
  rw [integral_prod f hf, integral_unitIccMeasure]
  exact intervalIntegral.integral_congr fun x _ ↦ integral_unitIccMeasure (fun t ↦ f (x, t))

private lemma integral_unitIcc_prod_of_continuous (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ p, f p ∂(unitIccMeasure.prod unitIccMeasure) =
      ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, f (x, t) := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  have hint : Integrable f (unitIccMeasure.prod unitIccMeasure) := by
    refine Integrable.of_bound hf.aestronglyMeasurable C ?_
    filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
    exact hC p ⟨hp1, hp2⟩
  exact integral_unitIcc_prod_of_integrable f hint

private lemma integral_abs_sub_pow_unitIcc (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..1, |x - t| ^ k = (x ^ (k + 1) + (1 - x) ^ (k + 1)) / (k + 1 : ℝ) := by
  have hcont : Continuous (fun t : ℝ ↦ |x - t| ^ k) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1)]
  have h1 : ∫ t in (0 : ℝ)..x, |x - t| ^ k = x ^ (k + 1) / (k + 1 : ℝ) := by
    have hcongr : ∫ t in (0 : ℝ)..x, |x - t| ^ k = ∫ t in (0 : ℝ)..x, (x - t) ^ k := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.1] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) x (a := 0) (b := x)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  have h2 : ∫ t in x..(1 : ℝ), |x - t| ^ k = (1 - x) ^ (k + 1) / (k + 1 : ℝ) := by
    have hcongr : ∫ t in x..(1 : ℝ), |x - t| ^ k = ∫ t in x..(1 : ℝ), (t - x) ^ k := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hx.2] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
    rw [hcongr]
    have hsub := intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ k) x (a := x) (b := 1)
    simp only [sub_self] at hsub
    rw [hsub, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
  rw [h1, h2, add_div]

private lemma double_integral_abs_sub_pow (k : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, |x - t| ^ k = 2 / ((k + 1 : ℝ) * (k + 2)) := by
  have hcongr : (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, |x - t| ^ k) =
      ∫ x in (0 : ℝ)..1, (x ^ (k + 1) + (1 - x) ^ (k + 1)) / (k + 1 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact integral_abs_sub_pow_unitIcc k hx
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ x ^ (k + 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ ↦ (1 - x) ^ (k + 1)).intervalIntegrable _ _),
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero]
  have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (k + 1)) 1 (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero (k + 1)), sub_zero]
  push_cast
  field_simp
  ring

end IntegrationHelpers

section ExactHilbertSchmidtNorms

private lemma norm_volterraRealPartKernelL2_sq {n : ℕ} (hn : 1 ≤ n) :
    ‖volterraRealPartKernelL2 n‖ ^ 2 =
      1 / (2 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n * (2 * n - 1))) := by
  set μ₂ := unitIccMeasure.prod unitIccMeasure
  rw [norm_sq_lp_eq_integral_norm_sq]
  have hae : (fun p : ℝ × ℝ ↦ ‖volterraRealPartKernelL2 n p‖ ^ 2) =ᵐ[μ₂]
      fun p : ℝ × ℝ ↦ (1 / (4 * (((n - 1).factorial : ℝ) ^ 2))) *
        |p.1 - p.2| ^ (2 * (n - 1)) := by
    filter_upwards [coeFn_volterraRealPartKernelL2 n] with p hp
    rw [hp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_pow, ← pow_mul, mul_comm (n - 1) 2]
    ring
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  rw [integral_congr_ae hae, MeasureTheory.integral_const_mul,
    integral_unitIcc_prod_of_continuous _ (by fun_prop),
    double_integral_abs_sub_pow (2 * (n - 1)), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn]
  push_cast
  have hden : (2 * ((n : ℝ) - 1) + 1) * (2 * ((n : ℝ) - 1) + 2) =
      2 * (n : ℝ) * (2 * (n : ℝ) - 1) := by
    ring
  rw [hden]
  field_simp
  ring

private lemma norm_volterraImaginaryPartKernelL2_eq (n : ℕ) :
    ‖volterraImaginaryPartKernelL2 n‖ = ‖volterraRealPartKernelL2 n‖ := by
  have hsq : ‖volterraImaginaryPartKernelL2 n‖ ^ 2 = ‖volterraRealPartKernelL2 n‖ ^ 2 := by
    rw [norm_sq_lp_eq_integral_norm_sq, norm_sq_lp_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_volterraImaginaryPartKernelL2 n, coeFn_volterraRealPartKernelL2 n,
      ae_ne_unitIcc_prod] with p him hre hne
    rw [him, hre, norm_div, Complex.norm_I, div_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul]
    have hsgn : |Real.sign (p.1 - p.2)| = 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_neg, abs_one]
      · rw [Real.sign_of_pos (sub_pos.mpr hgt), abs_one]
    rw [hsgn, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Theorem `\ref{T:HS}` (real part)**: for all $n \ge 1$,
$\|\mathrm{Re}(V^n)\|_{\mathrm{HS}} = \frac{1}{\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n - 1)}}$. -/
theorem hilbertSchmidtNorm_realPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    ((ℜ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtNorm =
      1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) * (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
  rw [realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn,
    hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
    ← Real.sqrt_sq (norm_nonneg (volterraRealPartKernelL2 n)),
    norm_volterraRealPartKernelL2_sq hn]
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hpos : (0 : ℝ) < 2 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n * (2 * n - 1)) := by
    positivity
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
    Real.sqrt_sq (Nat.cast_nonneg _)]
  field_simp

/-- **Theorem `\ref{T:HS}` (imaginary part)**: for all $n \ge 1$,
$\|\mathrm{Im}(V^n)\|_{\mathrm{HS}} = \frac{1}{\sqrt{2}(n - 1)!}\frac{1}{\sqrt{2n(2n - 1)}}$. -/
theorem hilbertSchmidtNorm_imaginaryPart_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    ((ℑ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtNorm =
      1 / (Real.sqrt 2 * ((n - 1).factorial : ℝ)) * (1 / Real.sqrt (2 * n * (2 * n - 1))) := by
  rw [imaginaryPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn,
    hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq, norm_volterraImaginaryPartKernelL2_eq,
    ← hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
    ← realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn]
  exact hilbertSchmidtNorm_realPart_volterraPow hn

/-- **Parallelogram relation `\eqref{E:parallelogram}` (real part)**: for all $n \ge 1$,
$\|\mathrm{Re}(V^n)\|_{\mathrm{HS}} = \|V^n\|_{\mathrm{HS}} / \sqrt{2}$. -/
theorem hilbertSchmidtNorm_realPart_eq_div_sqrt_two_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    ((ℜ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtNorm =
      (volterraL2CLM ℂ ^ n).hilbertSchmidtNorm / Real.sqrt 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  rw [hilbertSchmidtNorm_realPart_volterraPow hn, Nat.succ_eq_add_one, Nat.add_sub_cancel,
    volterraL2CLM_def, ← hilbertSchmidtIntegralCLM_iteratedKernelL2,
    hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
    ← Real.sqrt_sq (norm_nonneg (iteratedKernelL2 (volterraKernelL2 ℂ) m)),
    norm_iteratedKernelL2_volterraKernelL2_sq]
  have hcast :
      ((2 * m + 1 : ℝ) * (2 * m + 2)) =
        2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
    push_cast
    ring
  have hnonneg : (0 : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
    push_cast
    nlinarith
  rw [hcast, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul hnonneg, Real.sqrt_sq (Nat.cast_nonneg _)]
  push_cast
  field_simp

/-- **Parallelogram relation `\eqref{E:parallelogram}` (imaginary part)**: for all $n \ge 1$,
$\|\mathrm{Im}(V^n)\|_{\mathrm{HS}} = \|V^n\|_{\mathrm{HS}} / \sqrt{2}$. -/
theorem hilbertSchmidtNorm_imaginaryPart_eq_div_sqrt_two_volterraPow {n : ℕ} (hn : 1 ≤ n) :
    ((ℑ (volterraL2CLM ℂ ^ n) :
      Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)).hilbertSchmidtNorm =
      (volterraL2CLM ℂ ^ n).hilbertSchmidtNorm / Real.sqrt 2 := by
  rw [hilbertSchmidtNorm_imaginaryPart_volterraPow hn,
    ← hilbertSchmidtNorm_realPart_volterraPow hn]
  exact hilbertSchmidtNorm_realPart_eq_div_sqrt_two_volterraPow hn

end ExactHilbertSchmidtNorms

section RealPartSquareLowerBound

private def realPartSqKernel (n : ℕ) (x y : ℝ) : ℝ :=
  (1 / (4 * (((n - 1).factorial : ℝ) ^ 2))) *
    ∫ t in (0 : ℝ)..1, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)

private lemma realPartSqKernel_nonneg (n : ℕ) (x y : ℝ) : 0 ≤ realPartSqKernel n x y := by
  unfold realPartSqKernel
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity)

private lemma realPartSqKernel_symm (n : ℕ) (x y : ℝ) :
    realPartSqKernel n x y = realPartSqKernel n y x := by
  unfold realPartSqKernel
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [abs_sub_comm x t, abs_sub_comm t y, mul_comm]

private lemma continuous_realPartSqKernel (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2) := by
  unfold realPartSqKernel
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun p₀ ↦ ?_)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hcontOn : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, |p.1 - t| ^ (n - 1) * |t - p.2| ^ (n - 1))
      (Metric.ball p₀ 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun _ ↦ (‖p₀‖ + 2) ^ (n - 1) * (‖p₀‖ + 2) ^ (n - 1)) ?_ ?_ ?_ ?_
    · exact fun p ↦ (by fun_prop : Continuous fun t : ℝ ↦
        |p.1.1 - t| ^ (n - 1) * |t - p.1.2| ^ (n - 1)).aestronglyMeasurable
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hp_norm : ‖p.1‖ ≤ ‖p₀‖ + 1 := by
        have hp : p.1 ∈ Metric.ball p₀ 1 := p.2
        rw [Metric.mem_ball, dist_eq_norm] at hp
        linarith [norm_sub_norm_le p.1 p₀]
      have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have h1 : |p.1.1 - t| ≤ ‖p₀‖ + 2 := by
        calc |p.1.1 - t| ≤ ‖p.1.1‖ + |t| := abs_sub p.1.1 t
          _ ≤ ‖p.1‖ + 1 := add_le_add (norm_fst_le p.1) ht_abs
          _ ≤ ‖p₀‖ + 2 := by linarith
      have h2 : |t - p.1.2| ≤ ‖p₀‖ + 2 := by
        calc |t - p.1.2| ≤ |t| + ‖p.1.2‖ := abs_sub t p.1.2
          _ ≤ 1 + ‖p.1‖ := add_le_add ht_abs (norm_snd_le p.1)
          _ ≤ ‖p₀‖ + 2 := by linarith
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 _)
        (pow_le_pow_left₀ (abs_nonneg _) h2 _) (pow_nonneg (abs_nonneg _) _) (by positivity)
    · exact integrableOn_const (by simp)
    · exact Filter.Eventually.of_forall fun _ ↦ by fun_prop
  exact hcontOn.continuousAt (Metric.ball_mem_nhds p₀ zero_lt_one)

private lemma integrable_realPartSqKernel_sq (n : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2 ^ 2)
      (unitIccMeasure.prod unitIccMeasure) := by
  have hcont : Continuous (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2 ^ 2) :=
    (continuous_realPartSqKernel n).pow 2
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
  exact hC p ⟨hp1, hp2⟩

private lemma coeFn_compKernelL2_volterraRealPartKernelL2 (n : ℕ) :
    (compKernelL2 (volterraRealPartKernelL2 n) (volterraRealPartKernelL2 n) : ℝ × ℝ → ℂ)
      =ᵐ[unitIccMeasure.prod unitIccMeasure]
        fun p ↦ ((realPartSqKernel n p.1 p.2 : ℝ) : ℂ) := by
  have h1 : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ t ∂unitIccMeasure,
      volterraRealPartKernelL2 n (p.1, t) =
        ((|p.1 - t| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) :=
    (Measure.quasiMeasurePreserving_fst (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (coeFn_volterraRealPartKernelL2 n))
  have h2 : ∀ᵐ p : ℝ × ℝ ∂(unitIccMeasure.prod unitIccMeasure), ∀ᵐ t ∂unitIccMeasure,
      volterraRealPartKernelL2 n (t, p.2) =
        ((|t - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)) : ℝ) : ℂ) :=
    (Measure.quasiMeasurePreserving_snd (μ := unitIccMeasure)
      (ν := unitIccMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := unitIccMeasure)
          (ν := unitIccMeasure)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_volterraRealPartKernelL2 n))
  filter_upwards [coeFn_compKernelL2 (volterraRealPartKernelL2 n) (volterraRealPartKernelL2 n),
    h1, h2] with p hcomp hp1 hp2
  rw [hcomp]
  have hint : ∫ t, volterraRealPartKernelL2 n (p.1, t) *
      volterraRealPartKernelL2 n (t, p.2) ∂unitIccMeasure =
      ∫ t, RCLike.ofReal (K := ℂ)
        ((|p.1 - t| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ))) *
          (|t - p.2| ^ (n - 1) / (2 * ((n - 1).factorial : ℝ)))) ∂unitIccMeasure := by
    refine integral_congr_ae ((hp1.and hp2).mono fun t ⟨ht1, ht2⟩ ↦ ?_)
    dsimp only at ht1 ht2 ⊢
    rw [ht1, ht2, ← Complex.ofReal_mul]
    rfl
  rw [hint, _root_.integral_ofReal, integral_unitIccMeasure]
  congr 1
  change _ = (1 / (4 * (((n - 1).factorial : ℝ) ^ 2))) * _
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

private lemma integral_left_piece_ge {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) :
    x ^ n * y ^ (n - 1) / (2 * n - 1 : ℝ) ≤
      ∫ t in (0 : ℝ)..x, (x - t) ^ (n - 1) * (y - t) ^ (n - 1) := by
  by_cases hx : x = 0
  · subst hx
    simp [zero_pow (Nat.pos_iff_ne_zero.mp hn)]
  have hsub := intervalIntegral.mul_integral_comp_mul_left
    (a := 0) (b := 1) (f := fun s : ℝ ↦ (x - s) ^ (n - 1) * (y - s) ^ (n - 1)) x
  simp only [mul_zero, mul_one] at hsub
  rw [← hsub]
  have hmono : (∫ s in (0 : ℝ)..1, x ^ (n - 1) * y ^ (n - 1) * (1 - s) ^ (2 * (n - 1))) ≤
      ∫ s in (0 : ℝ)..1, (x - x * s) ^ (n - 1) * (y - x * s) ^ (n - 1) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun s : ℝ ↦
        x ^ (n - 1) * y ^ (n - 1) * (1 - s) ^ (2 * (n - 1))).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦
        (x - x * s) ^ (n - 1) * (y - x * s) ^ (n - 1)).intervalIntegrable _ _)
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hfactor : x ^ (n - 1) * y ^ (n - 1) * (1 - s) ^ (2 * (n - 1)) =
        (x - x * s) ^ (n - 1) * (y * (1 - s)) ^ (n - 1) := by
      have hx_eq : x - x * s = x * (1 - s) := by ring
      rw [hx_eq, mul_pow, mul_pow, two_mul, pow_add]
      ring
    rw [hfactor]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by nlinarith) _)
    exact pow_le_pow_left₀ (mul_nonneg (hx0.trans hxy) hs1) (by nlinarith) _
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have heval : (∫ s in (0 : ℝ)..1, x ^ (n - 1) * y ^ (n - 1) * (1 - s) ^ (2 * (n - 1))) =
      x ^ (n - 1) * y ^ (n - 1) / (2 * n - 1 : ℝ) := by
    rw [intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u ^ (2 * (n - 1))) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero] at hcomp
    rw [hcomp, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn]
    push_cast
    have hden : 2 * ((n : ℝ) - 1) + 1 = 2 * (n : ℝ) - 1 := by ring
    rw [hden]
    field_simp
  have hx_pow : x ^ n = x * x ^ (n - 1) := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hn_eq, pow_succ']
  calc
    x ^ n * y ^ (n - 1) / (2 * n - 1 : ℝ)
        = x * (x ^ (n - 1) * y ^ (n - 1) / (2 * n - 1 : ℝ)) := by rw [hx_pow]; ring
    _ = x * ∫ s in (0 : ℝ)..1, x ^ (n - 1) * y ^ (n - 1) * (1 - s) ^ (2 * (n - 1)) := by
          rw [heval]
    _ ≤ x * ∫ s in (0 : ℝ)..1, (x - x * s) ^ (n - 1) * (y - x * s) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hmono hx0

private def sqLowerTerm (n : ℕ) (x y : ℝ) : ℝ :=
  (1 / (4 * (((n - 1).factorial : ℝ) ^ 2))) * (x ^ n * y ^ (n - 1) / (2 * n - 1 : ℝ))

private lemma sqLowerTerm_nonneg {n : ℕ} (hn : 1 ≤ n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ sqLowerTerm n x y := by
  unfold sqLowerTerm
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  positivity

private lemma realPartSqKernel_ge_sqLowerTerm {n : ℕ} (hn : 1 ≤ n) {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    sqLowerTerm n x y ≤ realPartSqKernel n x y := by
  unfold sqLowerTerm realPartSqKernel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcont : Continuous (fun t : ℝ ↦ |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) := by fun_prop
  have hsplit : (∫ t in (0 : ℝ)..1, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) =
      (∫ t in (0 : ℝ)..x, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) +
        ((∫ t in x..y, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) +
          ∫ t in y..(1 : ℝ), |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := x) (c := 1)
      (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x 1),
      ← intervalIntegral.integral_add_adjacent_intervals
      (a := x) (b := y) (c := 1)
      (hcont.intervalIntegrable x y) (hcont.intervalIntegrable y 1)]
  have hmid : 0 ≤ ∫ t in x..y, |x - t| ^ (n - 1) * |t - y| ^ (n - 1) :=
    intervalIntegral.integral_nonneg hxy fun t _ ↦ by positivity
  have hright : 0 ≤ ∫ t in y..(1 : ℝ), |x - t| ^ (n - 1) * |t - y| ^ (n - 1) :=
    intervalIntegral.integral_nonneg hy1 fun t _ ↦ by positivity
  have hleft : (∫ t in (0 : ℝ)..x, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) =
      ∫ t in (0 : ℝ)..x, (x - t) ^ (n - 1) * (y - t) ^ (n - 1) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx0] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hxy)),
      neg_sub]
  linarith [hsplit, hmid, hright, hleft, integral_left_piece_ge hn hx0 hxy]

private lemma integral_sqLowerTerm_sq_inner {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    (∫ x in (0 : ℝ)..y, sqLowerTerm n x y ^ 2) =
      (1 / (4 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n - 1 : ℝ))) ^ 2 *
        (y ^ (2 * n - 2) * (y ^ (2 * n + 1) / (2 * n + 1 : ℝ))) := by
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hfun : (fun x : ℝ ↦ sqLowerTerm n x y ^ 2) =
      fun x : ℝ ↦ ((1 / (4 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n - 1 : ℝ))) ^ 2 *
        y ^ (2 * n - 2)) * x ^ (2 * n) := by
    ext x
    unfold sqLowerTerm
    have hpow_y : (y ^ (n - 1)) ^ 2 = y ^ (2 * n - 2) := by
      rw [← pow_mul]; congr 1; omega
    have hpow_x : (x ^ n) ^ 2 = x ^ (2 * n) := by
      rw [← pow_mul, mul_comm n 2]
    calc
      ((1 / (4 * (((n - 1).factorial : ℝ) ^ 2))) *
          (x ^ n * y ^ (n - 1) / (2 * n - 1 : ℝ))) ^ 2
          = (1 / (4 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n - 1 : ℝ))) ^ 2 *
            (y ^ (n - 1)) ^ 2 * (x ^ n) ^ 2 := by field_simp
      _ = ((1 / (4 * (((n - 1).factorial : ℝ) ^ 2) * (2 * n - 1 : ℝ))) ^ 2 *
            y ^ (2 * n - 2)) * x ^ (2 * n) := by rw [hpow_y, hpow_x]
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero (2 * n)), sub_zero]
  push_cast
  ring

private lemma integral_sqLowerTerm_sq {n : ℕ} (hn : 1 ≤ n) :
    ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, sqLowerTerm n x y ^ 2 =
      1 / (64 * (((n - 1).factorial : ℝ) ^ 4) *
        (n * (2 * n + 1) * ((2 * n - 1 : ℝ) ^ 2))) := by
  simp_rw [integral_sqLowerTerm_sq_inner hn, intervalIntegral.integral_const_mul]
  have hpow_y : (fun y : ℝ ↦ y ^ (2 * n - 2) * (y ^ (2 * n + 1) / (2 * n + 1 : ℝ))) =
      fun y : ℝ ↦ (1 / (2 * n + 1 : ℝ)) * y ^ (4 * n - 1) := by
    ext y
    have hexp : (2 * n - 2) + (2 * n + 1) = 4 * n - 1 := by omega
    calc
      y ^ (2 * n - 2) * (y ^ (2 * n + 1) / (2 * n + 1 : ℝ))
          = (1 / (2 * n + 1 : ℝ)) * (y ^ (2 * n - 2) * y ^ (2 * n + 1)) := by ring
      _ = (1 / (2 * n + 1 : ℝ)) * y ^ (4 * n - 1) := by rw [← pow_add, hexp]
  simp_rw [hpow_y]
  rw [intervalIntegral.integral_const_mul, integral_pow, one_pow]
  have h4n0 : 4 * n - 1 + 1 ≠ 0 := by omega
  rw [zero_pow h4n0, sub_zero, Nat.cast_sub (by omega)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  push_cast
  field_simp
  ring

private lemma integrableOn_upper_realPartSqKernel_sq (n : ℕ) :
    IntegrableOn
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2) (Ioc 0 1) volume := by
  have hint := integrable_realPartSqKernel_sq n
  have h2d : Integrable
      ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2 ^ 2))
      (unitIccMeasure.prod unitIccMeasure) :=
    hint.indicator (measurableSet_le measurable_fst measurable_snd)
  have hswap : IntegrableOn
      (fun y : ℝ ↦ ∫ x,
        ({p : ℝ × ℝ | p.1 ≤ p.2}.indicator
          (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2 ^ 2)) (x, y) ∂unitIccMeasure)
      (Icc 0 1) volume :=
    (integrable_swap_prod h2d).integral_prod_left
  refine (hswap.mono_set Ioc_subset_Icc_self).congr_fun (fun y hy ↦ ?_) measurableSet_Ioc
  dsimp only
  rw [integral_unitIccMeasure]
  have hcongr : (∫ x in (0 : ℝ)..1,
      ({q : ℝ × ℝ | q.1 ≤ q.2}.indicator
        (fun q : ℝ × ℝ ↦ realPartSqKernel n q.1 q.2 ^ 2)) (x, y)) =
      ∫ x in (0 : ℝ)..1, (Icc 0 y).indicator (fun z : ℝ ↦ realPartSqKernel n z y ^ 2) x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [Set.indicator, mem_ofPred_eq, mem_Icc, hx.1, true_and]
  rw [hcongr, ← integral_unitIccMeasure, integral_unitIcc_indicator_Icc le_rfl hy.1.le hy.2]

private lemma integral_realPartSqKernel_sq_ge {n : ℕ} (hn : 1 ≤ n) :
    1 / (32 * (((n - 1).factorial : ℝ) ^ 4) *
        (n * (2 * n + 1) * ((2 * n - 1 : ℝ) ^ 2))) ≤
      ∫ p, realPartSqKernel n p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure) := by
  have hint := integrable_realPartSqKernel_sq n
  have hprod_eq : (∫ p, realPartSqKernel n p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure)) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, realPartSqKernel n x y ^ 2 := by
    rw [← integral_prod_swap,
      integral_unitIcc_prod_of_integrable
        (fun p : ℝ × ℝ ↦ realPartSqKernel n p.swap.1 p.swap.2 ^ 2) (integrable_swap_prod hint)]
    dsimp only [Prod.swap]
  rw [hprod_eq]
  have hcont_ker : Continuous (fun p : ℝ × ℝ ↦ realPartSqKernel n p.1 p.2 ^ 2) :=
    (continuous_realPartSqKernel n).pow 2
  have hcont_inner : ∀ y : ℝ, Continuous (fun x : ℝ ↦ realPartSqKernel n x y ^ 2) := fun y ↦
    hcont_ker.comp (continuous_id.prodMk continuous_const)
  have hint_upper : IntervalIntegrable
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (integrableOn_upper_realPartSqKernel_sq n)
  have hint_total : IntervalIntegrable
      (fun y : ℝ ↦ ∫ x in (0 : ℝ)..1, realPartSqKernel n x y ^ 2) volume 0 1 := by
    have hswap : IntegrableOn
        (fun y : ℝ ↦ ∫ x, realPartSqKernel n x y ^ 2 ∂unitIccMeasure) (Icc 0 1) volume :=
      (integrable_swap_prod hint).integral_prod_left
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
    refine (hswap.mono_set Ioc_subset_Icc_self).congr_fun (fun y _ ↦ ?_) measurableSet_Ioc
    exact integral_unitIccMeasure (fun x ↦ realPartSqKernel n x y ^ 2)
  have hint_lower : IntervalIntegrable
      (fun y : ℝ ↦ ∫ x in y..(1 : ℝ), realPartSqKernel n x y ^ 2) volume 0 1 := by
    refine (hint_total.sub hint_upper).congr fun y _ ↦ ?_
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hcont_inner y).intervalIntegrable (μ := volume) 0 y)
      ((hcont_inner y).intervalIntegrable (μ := volume) y 1)
    linarith
  have hsplit_x : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, realPartSqKernel n x y ^ 2) =
      (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2) +
        ∫ y in (0 : ℝ)..1, ∫ x in y..(1 : ℝ), realPartSqKernel n x y ^ 2 := by
    rw [← intervalIntegral.integral_add hint_upper hint_lower]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_inner y).intervalIntegrable 0 y) ((hcont_inner y).intervalIntegrable y 1)).symm
  have hnonneg_lower :
      0 ≤ ∫ y in (0 : ℝ)..1, ∫ x in y..(1 : ℝ), realPartSqKernel n x y ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
    exact intervalIntegral.integral_nonneg (by linarith [Set.mem_Icc.mp ‹_›]) fun x _ ↦ sq_nonneg _
  have hcont_l : Continuous (fun p : ℝ × ℝ ↦ sqLowerTerm n p.1 p.2 ^ 2) := by
    unfold sqLowerTerm; fun_prop
  have hcont_l_y : Continuous (fun y : ℝ ↦ ∫ x in (0 : ℝ)..y, sqLowerTerm n x y ^ 2) := by
    simp_rw [integral_sqLowerTerm_sq_inner hn]
    fun_prop
  have htri_ge : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, sqLowerTerm n x y ^ 2) ≤
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2 := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_l_y.intervalIntegrable 0 1) hint_upper fun y hy ↦ ?_
    refine intervalIntegral.integral_mono_on hy.1
      ((hcont_l.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 y)
      ((hcont_inner y).intervalIntegrable 0 y) fun x hx ↦ ?_
    have hge := realPartSqKernel_ge_sqLowerTerm hn hx.1 hx.2 hy.2
    exact (sq_le_sq₀ (sqLowerTerm_nonneg hn hx.1 (hx.1.trans hx.2))
      (realPartSqKernel_nonneg n x y)).mpr hge
  -- Lower triangle `{y ≤ x}` equals upper triangle `{x ≤ y}` by `(x, y) ↦ (1 - y, 1 - x)`.
  have hsymm_tri : (∫ y in (0 : ℝ)..1, ∫ x in y..(1 : ℝ), realPartSqKernel n x y ^ 2) =
      ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2 := by
    have hinner_sub : ∀ y : ℝ, (∫ x in y..(1 : ℝ), realPartSqKernel n x y ^ 2) =
        ∫ u in (0 : ℝ)..(1 - y), realPartSqKernel n (1 - u) y ^ 2 := fun y ↦ by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ realPartSqKernel n (1 - u) y ^ 2) 1 (a := y) (b := 1)
      simp only [sub_self, sub_sub_cancel] at hsub
      exact hsub
    simp_rw [hinner_sub]
    have houter_sub := intervalIntegral.integral_comp_sub_left
      (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, realPartSqKernel n (1 - u) (1 - v) ^ 2) 1 (a := 0) (b := 1)
    simp only [sub_self, sub_zero, sub_sub_cancel] at houter_sub
    have hker_one_sub : ∀ u v : ℝ,
        realPartSqKernel n (1 - u) (1 - v) = realPartSqKernel n v u := fun u v ↦ by
      unfold realPartSqKernel
      congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun s : ℝ ↦ |(1 - u) - s| ^ (n - 1) * |s - (1 - v)| ^ (n - 1)) 1 (a := 0) (b := 1)
      simp only [sub_self, sub_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have h1 : |(1 - u) - (1 - t)| = |t - u| := by ring_nf
      have h2 : |(1 - t) - (1 - v)| = |v - t| := by ring_nf
      rw [h1, h2, mul_comm]
    rw [houter_sub]
    refine intervalIntegral.integral_congr fun v _ ↦ intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hker_one_sub, realPartSqKernel_symm]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h2n1 : 2 * (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  rw [hsplit_x, hsymm_tri, ← two_mul]
  calc
    1 / (32 * (((n - 1).factorial : ℝ) ^ 4) * (n * (2 * n + 1) * ((2 * n - 1 : ℝ) ^ 2)))
        = 2 * (1 / (64 * (((n - 1).factorial : ℝ) ^ 4) *
            (n * (2 * n + 1) * ((2 * n - 1 : ℝ) ^ 2)))) := by
          field_simp
          ring
    _ = 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, sqLowerTerm n x y ^ 2 := by
          rw [integral_sqLowerTerm_sq hn]
    _ ≤ 2 * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..y, realPartSqKernel n x y ^ 2 :=
          mul_le_mul_of_nonneg_left htri_ge zero_le_two

/-- **Repaired Lemma `\ref{L:sq}`**: for all $n \ge 1$,
$\|(\mathrm{Re}(V^n))^2\|_{\mathrm{HS}} \ge
\frac{1}{4(n - 1)!^2} \frac{1}{(2n - 1)\sqrt{2n(2n + 1)}}$. -/
theorem le_hilbertSchmidtNorm_realPart_volterraPow_sq {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) ≤
      (((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2).hilbertSchmidtNorm := by
  set K2 : Lp ℂ 2 (unitIccMeasure.prod unitIccMeasure) :=
    compKernelL2 (volterraRealPartKernelL2 n) (volterraRealPartKernelL2 n)
  have hop_eq :
      ((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2 =
        hilbertSchmidtIntegralCLM K2 := by
    rw [pow_two, ContinuousLinearMap.mul_def,
      realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM hn,
      ← hilbertSchmidtIntegralCLM_compKernelL2]
  rw [hop_eq, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]
  have hnorm_sq : ‖K2‖ ^ 2 =
      ∫ p, realPartSqKernel n p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure) := by
    rw [norm_sq_lp_eq_integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_compKernelL2_volterraRealPartKernelL2 n] with p hp
    rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hsq_le : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))) ^ 2 ≤ ‖K2‖ ^ 2 := by
    rw [hnorm_sq]
    have hrad : (0 : ℝ) ≤ 2 * (n : ℝ) * (2 * (n : ℝ) + 1) := by positivity
    have hsq_r : Real.sqrt (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) ^ 2 =
        2 * (n : ℝ) * (2 * (n : ℝ) + 1) := Real.sq_sqrt hrad
    have hlhs_sq : (1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))) ^ 2 =
        1 / (32 * (((n - 1).factorial : ℝ) ^ 4) *
          (n * (2 * n + 1) * ((2 * n - 1 : ℝ) ^ 2))) := by
      rw [mul_pow, one_div_pow, one_div_pow, mul_pow (2 * (n : ℝ) - 1) _, hsq_r]
      field_simp
      ring
    rw [hlhs_sq]
    exact integral_realPartSqKernel_sq_ge hn
  have hlhs_nonneg : 0 ≤ 1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) := by positivity
  exact (sq_le_sq₀ hlhs_nonneg (norm_nonneg K2)).mp hsq_le

/-- Counterexample at $n = 1$, $x = 0$, $y = 1 / 2$ showing that the intermediate equality
$(\int_0^x + \int_y^1) |x - t|^{n - 1} |t - y|^{n - 1}\,dt =
2 \int_0^x (x - t)^{n - 1} (y - t)^{n - 1}\,dt$ in the proof of Lemma `\ref{L:sq}`
(`paper_v4.tex`, line 509) fails when $x + y \ne 1$. -/
theorem errata_sq_kernel_split_counterexample :
    let n : ℕ := 1
    let x : ℝ := 0
    let y : ℝ := 1 / 2
    (∫ t in (0 : ℝ)..x, |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) +
      (∫ t in y..(1 : ℝ), |x - t| ^ (n - 1) * |t - y| ^ (n - 1)) ≠
      2 * ∫ t in (0 : ℝ)..x, (x - t) ^ (n - 1) * (y - t) ^ (n - 1) := by
  norm_num

/-- Counterexample at $n = 2$ showing that the printed inequality in Lemma `\ref{L:sq}`
(`paper_v4.tex`, line 493, with $2(n - 1)!^2$ instead of $4(n - 1)!^2$) fails for
$\mathrm{Re}(V^2)$, since $\|(\mathrm{Re}(V^2))^2\|_{\mathrm{HS}}^2 = 41 / 40320 < 1 / 720$. -/
theorem errata_sq_n_two_counterexample :
    ¬ (1 / (2 * (((2 - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * 2 - 1) * Real.sqrt (2 * 2 * (2 * 2 + 1)))) ≤
      (((ℜ (volterraL2CLM ℂ ^ 2) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2).hilbertSchmidtNorm) := by
  intro hle
  set K2 : Lp ℂ 2 (unitIccMeasure.prod unitIccMeasure) :=
    compKernelL2 (volterraRealPartKernelL2 2) (volterraRealPartKernelL2 2)
  have hop_eq :
      ((ℜ (volterraL2CLM ℂ ^ 2) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2 =
        hilbertSchmidtIntegralCLM K2 := by
    rw [pow_two, ContinuousLinearMap.mul_def,
      realPart_volterraL2CLM_pow_eq_hilbertSchmidtIntegralCLM (by norm_num),
      ← hilbertSchmidtIntegralCLM_compKernelL2]
  rw [hop_eq, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq] at hle
  have hsq_ge : (1 / (2 * (((2 - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * 2 - 1) * Real.sqrt (2 * 2 * (2 * 2 + 1))))) ^ 2 ≤ ‖K2‖ ^ 2 :=
    sq_le_sq₀ (by positivity) (norm_nonneg K2) |>.mpr hle
  have hsq_lt : ‖K2‖ ^ 2 < (1 / (2 * (((2 - 1).factorial : ℝ) ^ 2)) *
      (1 / ((2 * 2 - 1) * Real.sqrt (2 * 2 * (2 * 2 + 1))))) ^ 2 := by
    rw [norm_sq_lp_eq_integral_norm_sq]
    have hae : (fun p : ℝ × ℝ ↦ ‖K2 p‖ ^ 2) =ᵐ[unitIccMeasure.prod unitIccMeasure]
        fun p : ℝ × ℝ ↦ realPartSqKernel 2 p.1 p.2 ^ 2 := by
      filter_upwards [coeFn_compKernelL2_volterraRealPartKernelL2 2] with p hp
      rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_congr_ae hae]
    have hint_quad : ∀ a₀ b₀ c₀ c₁ c₂ : ℝ,
        (∫ t in a₀..b₀, c₀ + c₁ * t + c₂ * t ^ 2) =
          c₀ * (b₀ - a₀) + c₁ * ((b₀ ^ 2 - a₀ ^ 2) / 2) + c₂ * ((b₀ ^ 3 - a₀ ^ 3) / 3) := by
      intro a₀ b₀ c₀ c₁ c₂
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_id, integral_pow, smul_eq_mul]
      norm_num
      ring
    let U : ℝ → ℝ → ℝ := fun x y ↦
      ((1 - 3 * x + 2 * x ^ 2) + (1 - 3 * y + 2 * y ^ 2) + 2 * x * y) / 24
    have hker_le_U : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        realPartSqKernel 2 x y ≤ U x y := by
      have hpoly : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → a ≤ b → b ∈ Icc (0 : ℝ) 1 →
          realPartSqKernel 2 a b ≤ U a b := by
        intro a b ha0 hab hb1
        unfold realPartSqKernel
        have hcont : Continuous (fun t : ℝ ↦ |a - t| ^ 1 * |t - b| ^ 1) := by fun_prop
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := a) (c := 1)
          (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a 1),
          ← intervalIntegral.integral_add_adjacent_intervals (a := a) (b := b) (c := 1)
          (hcont.intervalIntegrable a b) (hcont.intervalIntegrable b 1)]
        have hp1 : (∫ t in (0 : ℝ)..a, |a - t| ^ 1 * |t - b| ^ 1) =
            a ^ 2 * (3 * b - a) / 6 := by
          have hc : (∫ t in (0 : ℝ)..a, |a - t| ^ 1 * |t - b| ^ 1) =
              ∫ t in (0 : ℝ)..a, (a * b + -(a + b) * t + 1 * t ^ 2) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le ha0.1] at ht
            simp only [pow_one]
            rw [abs_of_nonneg (sub_nonneg.mpr ht.2),
              abs_of_nonpos (sub_nonpos.mpr (ht.2.trans hab)), neg_sub]
            ring
          rw [hc, hint_quad]; ring
        have hp2 : (∫ t in a..b, |a - t| ^ 1 * |t - b| ^ 1) = (b - a) ^ 3 / 6 := by
          have hc : (∫ t in a..b, |a - t| ^ 1 * |t - b| ^ 1) =
              ∫ t in a..b, (-a * b + (a + b) * t + (-1 : ℝ) * t ^ 2) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le hab] at ht
            simp only [pow_one]
            rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub,
              abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
            ring
          rw [hc, hint_quad]; ring
        have hp3 : (∫ t in b..(1 : ℝ), |a - t| ^ 1 * |t - b| ^ 1) =
            (1 - b) ^ 2 * (2 - 3 * a + b) / 6 := by
          have hc : (∫ t in b..(1 : ℝ), |a - t| ^ 1 * |t - b| ^ 1) =
              ∫ t in b..(1 : ℝ), (a * b + -(a + b) * t + 1 * t ^ 2) := by
            refine intervalIntegral.integral_congr fun t ht ↦ ?_
            rw [uIcc_of_le hb1.2] at ht
            simp only [pow_one]
            rw [abs_of_nonpos (sub_nonpos.mpr (hab.trans ht.1)), neg_sub,
              abs_of_nonneg (sub_nonneg.mpr ht.1)]
            ring
          rw [hc, hint_quad]; ring
        rw [hp1, hp2, hp3]
        dsimp only [U]
        have hdiff : ((1 - 3 * a + 2 * a ^ 2) + (1 - 3 * b + 2 * b ^ 2) + 2 * a * b) / 24 -
            1 / (4 * (((2 - 1).factorial : ℝ) ^ 2)) *
              (a ^ 2 * (3 * b - a) / 6 + (b - a) ^ 3 / 6 + (1 - b) ^ 2 * (2 - 3 * a + b) / 6) =
            (b - a) ^ 2 * (1 - (b - a)) / 12 := by
          norm_num; ring
        have hnonneg : 0 ≤ (b - a) ^ 2 * (1 - (b - a)) / 12 := by
          have : 0 ≤ 1 - (b - a) := by linarith [ha0.1, hb1.2]
          positivity
        linarith
      intro x hx y hy
      by_cases hxy : x ≤ y
      · exact hpoly x y hx hxy hy
      · have hUsymm : U x y = U y x := by dsimp only [U]; ring
        rw [realPartSqKernel_symm, hUsymm]
        exact hpoly y x hy (le_of_not_ge hxy) hx
    have hcontU2 : Continuous (fun p : ℝ × ℝ ↦ U p.1 p.2 ^ 2) := by dsimp only [U]; fun_prop
    have hintU2 : Integrable (fun p : ℝ × ℝ ↦ U p.1 p.2 ^ 2)
        (unitIccMeasure.prod unitIccMeasure) := by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcontU2.continuousOn
      refine Integrable.of_bound hcontU2.aestronglyMeasurable C ?_
      filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
      exact hC p ⟨hp1, hp2⟩
    have hint_le : (∫ p, realPartSqKernel 2 p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure)) ≤
        ∫ p, U p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure) := by
      refine MeasureTheory.integral_mono_ae (integrable_realPartSqKernel_sq 2) hintU2 ?_
      filter_upwards [ae_mem_unitIcc_prod] with p ⟨hp1, hp2⟩
      exact (sq_le_sq₀ (realPartSqKernel_nonneg 2 p.1 p.2)
        ((realPartSqKernel_nonneg 2 p.1 p.2).trans (hker_le_U p.1 hp1 p.2 hp2))).mpr
        (hker_le_U p.1 hp1 p.2 hp2)
    have hU_eval : (∫ p, U p.1 p.2 ^ 2 ∂(unitIccMeasure.prod unitIccMeasure)) = 23 / 17280 := by
      rw [integral_unitIcc_prod_of_continuous (fun p : ℝ × ℝ ↦ U p.1 p.2 ^ 2) hcontU2]
      have hU_inner : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, U x y ^ 2) =
          ((22 / 15 : ℝ) / 576 + (9 / 576) * x ^ 2 + (4 / 576) * x ^ 4) -
            ((5 / 576) * x ^ 1 + (8 / 576) * x ^ 3) := by
        intro x
        have hexp : (fun y : ℝ ↦ U x y ^ 2) = fun y : ℝ ↦
            ((2 - 3 * x + 2 * x ^ 2) ^ 2 / 576 +
              (2 * (2 - 3 * x + 2 * x ^ 2) * (2 * x - 3) / 576) * y +
              (((2 * x - 3) ^ 2 + 4 * (2 - 3 * x + 2 * x ^ 2)) / 576) * y ^ 2) +
              ((4 * (2 * x - 3) / 576) * y ^ 3 + ((4 : ℝ) / 576) * y ^ 4) := by
          ext y; dsimp only [U]; ring
        rw [hexp, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
          hint_quad, intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp only [intervalIntegral.integral_const_mul, integral_pow]
        norm_num
        ring
      simp_rw [hU_inner]
      rw [intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_pow, smul_eq_mul]
      norm_num
    have hrhs : (1 / (2 * (((2 - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * 2 - 1) * Real.sqrt (2 * 2 * (2 * 2 + 1))))) ^ 2 = 1 / 720 := by
      have hsq_r : Real.sqrt (2 * 2 * (2 * 2 + 1)) ^ 2 = 2 * 2 * (2 * 2 + 1) :=
        Real.sq_sqrt (by norm_num)
      rw [mul_pow, one_div_pow, one_div_pow, mul_pow ((2 * 2 - 1 : ℝ)) _, hsq_r]
      norm_num
    linarith [hint_le, hU_eval, hrhs]
  linarith

end RealPartSquareLowerBound

section SquareDifferenceAndImaginaryLowerBound

private lemma realPart_sq_sub_imaginaryPart_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) :
    (ℜ T : E →L[ℂ] E) ^ 2 - (ℑ T : E →L[ℂ] E) ^ 2 =
      (2⁻¹ : ℂ) • (T ^ 2 + adjoint T ^ 2) := by
  rw [realPart_coe_eq, imaginaryPart_coe_eq, pow_two, pow_two, pow_two, pow_two,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
  ext x
  simp only [sub_apply, smul_apply, add_apply, comp_apply, map_add, map_sub, map_smul,
    smul_add, smul_sub, smul_smul]
  have hc_sub : (2⁻¹ : ℂ) * 2⁻¹ - ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹ = (2⁻¹ : ℂ) := by
    field_simp [Complex.I_ne_zero]
    linear_combination -Complex.I_sq
  have hc_add : (2⁻¹ : ℂ) * 2⁻¹ + ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹ = 0 := by
    field_simp [Complex.I_ne_zero]
    linear_combination Complex.I_sq
  calc
    ((2⁻¹ : ℂ) * 2⁻¹) • T (T x) + ((2⁻¹ : ℂ) * 2⁻¹) • (adjoint T) (T x) +
        (((2⁻¹ : ℂ) * 2⁻¹) • T ((adjoint T) x) +
          ((2⁻¹ : ℂ) * 2⁻¹) • (adjoint T) ((adjoint T) x)) -
      ((((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • T (T x) -
        (((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • (adjoint T) (T x) -
        ((((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • T ((adjoint T) x) -
          (((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • (adjoint T) ((adjoint T) x)))
        = ((2⁻¹ : ℂ) * 2⁻¹ - ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • T (T x) +
          ((2⁻¹ : ℂ) * 2⁻¹ + ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • (adjoint T) (T x) +
          ((2⁻¹ : ℂ) * 2⁻¹ + ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) • T ((adjoint T) x) +
          ((2⁻¹ : ℂ) * 2⁻¹ - ((2 * Complex.I)⁻¹ : ℂ) * (2 * Complex.I)⁻¹) •
            (adjoint T) ((adjoint T) x) := by module
    _ = (2⁻¹ : ℂ) • T (T x) + (2⁻¹ : ℂ) • (adjoint T) ((adjoint T) x) := by
          rw [hc_sub, hc_add, zero_smul, zero_smul, add_zero, add_zero]

/-- **Algebraic identity in Lemma `\ref{L:sqdiff}`**: for every $n \in \mathbb{N}$,
$(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2 = \mathrm{Re}(V^{2n})$. -/
theorem realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq (n : ℕ) :
    ((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2 -
      ((ℑ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2 =
      (ℜ (volterraL2CLM ℂ ^ (2 * n)) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure) := by
  rw [realPart_sq_sub_imaginaryPart_sq, realPart_coe_eq]
  have hpow : (volterraL2CLM ℂ ^ n) ^ 2 = volterraL2CLM ℂ ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
  have hadj : adjoint (volterraL2CLM ℂ ^ n) ^ 2 = adjoint (volterraL2CLM ℂ ^ (2 * n)) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← star_pow, hpow,
      ContinuousLinearMap.star_eq_adjoint]
  rw [hpow, hadj]

/-- **Lemma `\ref{L:sqdiff}`**: for all $n \ge 1$,
$\|(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2\|_{\mathrm{HS}} =
\frac{1}{2(2n - 1)!}\frac{1}{\sqrt{2n(4n - 1)}}$. -/
theorem hilbertSchmidtNorm_realPart_sq_sub_imaginaryPart_sq {n : ℕ} (hn : 1 ≤ n) :
    (((ℜ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2 -
      ((ℑ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2).hilbertSchmidtNorm =
      1 / (2 * ((2 * n - 1).factorial : ℝ)) * (1 / Real.sqrt (2 * n * (4 * n - 1))) := by
  rw [realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq,
    hilbertSchmidtNorm_realPart_volterraPow (n := 2 * n) (by omega)]
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  have h4n1_eq : 2 * (2 * (n : ℝ)) - 1 = 4 * (n : ℝ) - 1 := by ring
  rw [hcast, h4n1_eq]
  have h4n1_pos : (0 : ℝ) < 4 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hsq : Real.sqrt (2 * (2 * (n : ℝ)) * (4 * n - 1)) =
      Real.sqrt 2 * Real.sqrt (2 * n * (4 * n - 1)) := by
    have hmul : 2 * (2 * (n : ℝ)) * (4 * n - 1) = 2 * (2 * n * (4 * n - 1)) := by ring
    rw [hmul, Real.sqrt_mul zero_le_two]
  rw [hsq]
  field_simp
  rw [Real.sq_sqrt zero_le_two]

/-- **Repaired Lemma `\ref{L:sq2}`**: for all $n \ge 1$,
$\|(\mathrm{Im}(V^n))^2\|_{\mathrm{HS}} \ge
\frac{1}{4(n - 1)!^2}\frac{1}{(2n - 1)\sqrt{2n(2n + 1)}}
\left(1 - 2\binom{2n - 2}{n - 1}^{-1}\right)$. -/
theorem le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
        (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1)))) *
        (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹) ≤
      (((ℑ (volterraL2CLM ℂ ^ n) :
        Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2).hilbertSchmidtNorm := by
  set R2 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    ((ℜ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2
  set I2 : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure :=
    ((ℑ (volterraL2CLM ℂ ^ n) : Lp ℂ 2 unitIccMeasure →L[ℂ] Lp ℂ 2 unitIccMeasure)) ^ 2
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 unitIccMeasure)
  have hfin_diff : (R2 - I2).hilbertSchmidtEnergy b ≠ ⊤ := by
    dsimp only [R2, I2]
    rw [realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq]
    exact hilbertSchmidtEnergy_realPart_volterraL2CLM_pow_ne_top (by omega) b
  have htri : R2.hilbertSchmidtNorm ≤ (R2 - I2).hilbertSchmidtNorm + I2.hilbertSchmidtNorm := by
    have hsum : (R2 - I2) + I2 = R2 := sub_add_cancel R2 I2
    calc
      R2.hilbertSchmidtNorm = ((R2 - I2) + I2).hilbertSchmidtNorm := by rw [hsum]
      _ ≤ (R2 - I2).hilbertSchmidtNorm + I2.hilbertSchmidtNorm :=
            ContinuousLinearMap.hilbertSchmidtNorm_add_le (R2 - I2) I2 b hfin_diff
  have hsub_le : R2.hilbertSchmidtNorm - (R2 - I2).hilbertSchmidtNorm ≤ I2.hilbertSchmidtNorm :=
    sub_le_iff_le_add'.mpr htri
  have hR2_ge := le_hilbertSchmidtNorm_realPart_volterraPow_sq hn
  have hdiff_eq := hilbertSchmidtNorm_realPart_sq_sub_imaginaryPart_sq hn
  set A : ℝ := 1 / (4 * (((n - 1).factorial : ℝ) ^ 2)) *
    (1 / ((2 * n - 1) * Real.sqrt (2 * n * (2 * n + 1))))
  set B : ℝ := 1 / (2 * ((2 * n - 1).factorial : ℝ)) *
    (1 / Real.sqrt (2 * n * (4 * n - 1)))
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have h4n1 : (0 : ℝ) < 4 * n - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hA_nonneg : 0 ≤ A := by positivity
  have hchoose_nat :
      Nat.choose (2 * n - 2) (n - 1) * (n - 1).factorial * (n - 1).factorial =
        (2 * n - 2).factorial := by
    have hsub_nat : (2 * n - 2) - (n - 1) = n - 1 := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n - 1 ≤ 2 * n - 2)
    rwa [hsub_nat] at h
  have hfac_nat : (2 * n - 1).factorial = (2 * n - 1) * (2 * n - 2).factorial := by
    have hsucc : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [hsucc, Nat.factorial_succ]
  have hchoose_cast :
      ((Nat.choose (2 * n - 2) (n - 1) : ℝ)) * (((n - 1).factorial : ℝ) ^ 2) =
        ((2 * n - 2).factorial : ℝ) := by
    have hc := congrArg (fun m : ℕ ↦ (m : ℝ)) hchoose_nat
    push_cast at hc
    linarith [show ((Nat.choose (2 * n - 2) (n - 1) : ℝ)) * ((n - 1).factorial : ℝ) *
      ((n - 1).factorial : ℝ) =
      ((Nat.choose (2 * n - 2) (n - 1) : ℝ)) * (((n - 1).factorial : ℝ) ^ 2) by ring]
  have hfac_cast : ((2 * n - 1).factorial : ℝ) =
      (2 * (n : ℝ) - 1) * ((2 * n - 2).factorial : ℝ) := by
    have hf := congrArg (fun m : ℕ ↦ (m : ℝ)) hfac_nat
    have h2n1_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    push_cast at hf
    rwa [h2n1_cast] at hf
  have hchoose_pos : (0 : ℝ) < Nat.choose (2 * n - 2) (n - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hB_eq : B = A * (2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹ *
      (Real.sqrt (2 * n + 1) / Real.sqrt (4 * n - 1))) := by
    dsimp only [A, B]
    rw [hfac_cast, ← hchoose_cast]
    have hsq1 : Real.sqrt (2 * (n : ℝ) * (2 * n + 1)) =
        Real.sqrt (2 * n) * Real.sqrt (2 * n + 1) :=
      Real.sqrt_mul (by positivity) _
    have hsq2 : Real.sqrt (2 * (n : ℝ) * (4 * n - 1)) =
        Real.sqrt (2 * n) * Real.sqrt (4 * n - 1) :=
      Real.sqrt_mul (by positivity) _
    rw [hsq1, hsq2]
    field_simp
    norm_num
  have hsqrt_le : Real.sqrt (2 * (n : ℝ) + 1) / Real.sqrt (4 * n - 1) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr h4n1)]
    refine Real.sqrt_le_sqrt ?_
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hB_le : B ≤ A * (2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹) := by
    rw [hB_eq]
    refine mul_le_mul_of_nonneg_left ?_ hA_nonneg
    exact mul_le_of_le_one_right (by positivity) hsqrt_le
  calc
    A * (1 - 2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹)
        = A - A * (2 * ((Nat.choose (2 * n - 2) (n - 1) : ℝ))⁻¹) := by ring
    _ ≤ A - B := sub_le_sub_left hB_le A
    _ ≤ R2.hilbertSchmidtNorm - (R2 - I2).hilbertSchmidtNorm := by
          rw [hdiff_eq]
          exact sub_le_sub_right hR2_ge _
    _ ≤ I2.hilbertSchmidtNorm := hsub_le

end SquareDifferenceAndImaginaryLowerBound

end Papers.arxiv_2402_09287
