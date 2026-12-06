module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonghua Li, Shengbo Zhao, "Omega Theorems
   for Logarithmic Derivatives of Zeta and L-functions Near the 1-line", arXiv:2404.17250,
   https://arxiv.org/abs/2404.17250. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17250.Defs
public import Papers.arxiv_2404_17250.Resonator

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian-Smoothed Zeta Resonator Moments and Fourier Lower Bounds

This module defines the Gaussian weight $\Phi(t) = e^{-t^2 / 2}$, its Fourier transform, and the
resonator moment integrals $M_1(R, T)$, $M_2(R, T)$, $I_1(R, T)$, $I_2(R, T)$ from Sections 3 and 4
of Zhonghua Li and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and
$L$-Functions Near the $1$-Line* (`arXiv:2404.17250v1`), and proves their diagonal, prime-shift,
and tail-truncation estimates unconditionally in Lean with standard axioms.

## Main declarations

- `gaussianWindow`: the Gaussian window $\Phi(t) = \exp(-t^2 / 2)$ with positivity,
  integrability, and Fourier transform $\widehat{\Phi}(\xi) = \sqrt{2\pi}\,\Phi(\xi)$.
- `zetaResonatorMoment1`, `zetaResonatorMoment2`: truncated resonator moments $M_1(R, T)$ and
  $M_2(R, T)$ on $[T^\beta, T]$.
- `zetaResonatorFullMoment1`, `zetaResonatorFullMoment2`: full-line resonator moments
  $I_1(R, T)$ and $I_2(R, T)$ on $(-\infty, \infty)$.
- `zetaResonatorFullMoment1_ge_diagonal`: diagonal lower bound
  $I_1(R, T) \ge \sqrt{2\pi} (T / \log T)$.
- `zetaResonatorFullMoment2_ge_prime_sum_mul_fullMoment1`: prime-shift lower bound
  $I_2(R, T) \ge (\sum_{p \le X} (\log p / p^\sigma) r(p)) I_1(R, T)$.
- `integral_Ioi_gaussianWindow_scaled_le`,
  `abs_integral_even_mul_resonator_sub_two_mul_Icc_le`: truncation formulas `\eqref{M1I1}` and
  `\eqref{M2I2}` relating $I_j(R, T)$ and $2 M_j(R, T)$.
- `exists_mem_Icc_re_truncVonMangoldtSum_ge_div`: averaging lower bound on $[T^\beta, T]$.

## Source correspondence

- `PNMLB.tex` (`arXiv:2404.17250v1`), Section 3
  (`\label{proofthm1}`, equations `\eqref{final2}`, `\eqref{M2I2}`, `\eqref{M1I1}`,
  `\eqref{final5}`, lines 332–431) and Section 4 (`\label{proofthm2}`, lines 507–517).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology ArithmeticFunction

namespace Papers.arxiv_2404_17250

/-! ### 1. Gaussian Window and Fourier Transform -/

/-- Gaussian resonator window $\Phi(t) := \exp(-t^2 / 2)$. -/
noncomputable def gaussianWindow (t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 2)

theorem gaussianWindow_def (t : ℝ) : gaussianWindow t = Real.exp (-t ^ 2 / 2) :=
  rfl

theorem gaussianWindow_pos (t : ℝ) : 0 < gaussianWindow t :=
  Real.exp_pos _

theorem gaussianWindow_nonneg (t : ℝ) : 0 ≤ gaussianWindow t :=
  (gaussianWindow_pos t).le

theorem gaussianWindow_le_one (t : ℝ) : gaussianWindow t ≤ 1 := by
  unfold gaussianWindow
  rw [Real.exp_le_one_iff]
  nlinarith [sq_nonneg t]

theorem gaussianWindow_neg (t : ℝ) : gaussianWindow (-t) = gaussianWindow t := by
  simp [gaussianWindow]

theorem continuous_gaussianWindow : Continuous gaussianWindow :=
  Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)

theorem integrable_gaussianWindow : Integrable gaussianWindow := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  unfold gaussianWindow; ring_nf

/-- Fourier transform of `gaussianWindow`:
`∫ t : ℝ, Φ(t) * exp(-i t ξ) = √(2π) * Φ(ξ)`. -/
theorem integral_gaussianWindow_fourier (ξ : ℝ) :
    ∫ t : ℝ, (gaussianWindow t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) =
      ((Real.sqrt (2 * Real.pi) * gaussianWindow ξ : ℝ) : ℂ) := by
  have hb : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hfg := fourierIntegral_gaussian hb (-(ξ : ℂ))
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
        Complex.exp (-((1 / 2 : ℂ)) * (x : ℂ) ^ 2)) =
      ∫ t : ℝ, (gaussianWindow t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (ξ : ℂ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [gaussianWindow]
    rw [Complex.ofReal_exp, mul_comm]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  have hrhs : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((-(ξ : ℂ)) ^ 2) / (4 * (1 / 2 : ℂ))) =
      ((Real.sqrt (2 * Real.pi) * gaussianWindow ξ : ℝ) : ℂ) := by
    have hpi : ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (2 * Real.pi) : ℂ) := by
      have h1 : (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
      rw [h1, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-((-(ξ : ℂ)) ^ 2) / (4 * (1 / 2 : ℂ))) =
        (gaussianWindow ξ : ℂ) := by
      dsimp only [gaussianWindow]
      rw [Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hpi, hexp, Complex.ofReal_mul]
  rw [← hlhs, hfg, hrhs]

/-- Real part of the scaled Gaussian Fourier integral
`∫ t : ℝ, a^(i t) * b^(-i t) * Φ(t log T / T)` is nonnegative for `T > 1`, `a, b > 0`, and
equals `√(2π) * (T / log T)` when `a = b`. -/
theorem re_integral_gaussianWindow_rpow_ratio {T a b : ℝ} (hT : 1 < T) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (∫ t : ℝ, (a : ℂ) ^ ((t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I) *
      (gaussianWindow (t * Real.log T / T) : ℂ)).re ∧
    (a = b → (∫ t : ℝ, (a : ℂ) ^ ((t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I) *
      (gaussianWindow (t * Real.log T / T) : ℂ)).re =
      Real.sqrt (2 * Real.pi) * (T / Real.log T)) := by
  have hT_pos : 0 < T := zero_lt_one.trans hT
  have hlogT_pos : 0 < Real.log T := Real.log_pos hT
  set S : ℝ := T / Real.log T
  have hS_pos : 0 < S := div_pos hT_pos hlogT_pos
  set ξ : ℝ := S * Real.log (b / a)
  have hsubst :
      (∫ t : ℝ, (a : ℂ) ^ ((t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I) *
        (gaussianWindow (t * Real.log T / T) : ℂ)) =
      (S : ℂ) * ∫ u : ℝ,
        (gaussianWindow u : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ξ : ℂ)) := by
    have hsmul := Measure.integral_comp_mul_left
      (fun t : ℝ ↦ (a : ℂ) ^ ((t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I) *
        (gaussianWindow (t * Real.log T / T) : ℂ)) S
    rw [abs_of_pos (inv_pos.mpr hS_pos), Complex.real_smul, Complex.ofReal_inv] at hsmul
    have hcongr : (∫ u : ℝ, (a : ℂ) ^ (((S * u : ℝ) : ℂ) * Complex.I) *
          (b : ℂ) ^ (-((S * u : ℝ) : ℂ) * Complex.I) *
          (gaussianWindow ((S * u) * Real.log T / T) : ℂ)) =
        ∫ u : ℝ, (gaussianWindow u : ℂ) * Complex.exp (-Complex.I * (u : ℂ) * (ξ : ℂ)) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      have harg : (S * u) * Real.log T / T = u := by
        dsimp only [S]; field_simp [hT_pos.ne', hlogT_pos.ne']
      rw [harg, mul_comm _ (gaussianWindow u : ℂ)]
      congr 1
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr ha.ne'),
        Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le]
      congr 1
      have hlog_div : Real.log (b / a) = Real.log b - Real.log a := Real.log_div hb.ne' ha.ne'
      dsimp only [ξ]
      rw [hlog_div]
      push_cast; ring
    have hres : (∫ t : ℝ, (a : ℂ) ^ ((t : ℂ) * Complex.I) * (b : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (gaussianWindow (t * Real.log T / T) : ℂ)) =
        (S : ℂ) * ∫ u : ℝ, (a : ℂ) ^ (((S * u : ℝ) : ℂ) * Complex.I) *
          (b : ℂ) ^ (-((S * u : ℝ) : ℂ) * Complex.I) *
          (gaussianWindow ((S * u) * Real.log T / T) : ℂ) := by
      have hmul := congrArg (fun z : ℂ ↦ (S : ℂ) * z) hsmul
      rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr hS_pos.ne'), one_mul] at hmul
      exact hmul.symm
    rw [hres, hcongr]
  rw [hsubst, integral_gaussianWindow_fourier, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨by positivity [gaussianWindow_nonneg ξ], fun hab ↦ ?_⟩
  have hξ0 : ξ = 0 := by simp [ξ, hab]
  rw [hξ0]
  dsimp only [gaussianWindow]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one, S]
  ring

/-! ### 2. Zeta Resonator Moment Definitions -/

/-- Truncated first resonator moment
`M_1(R, T) = ∫_{T^β}^T ‖R(t)‖^2 Φ(t log T / T) dt`. -/
noncomputable def zetaResonatorMoment1 (X β T : ℝ) : ℝ :=
  ∫ t in T ^ β..T, ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)

theorem zetaResonatorMoment1_def (X β T : ℝ) :
    zetaResonatorMoment1 X β T =
      ∫ t in T ^ β..T, ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) :=
  rfl

/-- Truncated second resonator moment
`M_2(R, T) = ∫_{T^β}^T Re(∑_{n ≤ Y} Λ(n) n^{-σ - it}) ‖R(t)‖^2 Φ(t log T / T) dt`. -/
noncomputable def zetaResonatorMoment2 (X Y σ β T : ℝ) : ℝ :=
  ∫ t in T ^ β..T, (truncVonMangoldtSum Y σ t).re *
    ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)

theorem zetaResonatorMoment2_def (X Y σ β T : ℝ) :
    zetaResonatorMoment2 X Y σ β T =
      ∫ t in T ^ β..T, (truncVonMangoldtSum Y σ t).re *
        ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) :=
  rfl

/-- Full-line first resonator moment
`I_1(R, T) = ∫_{-∞}^∞ ‖R(t)‖^2 Φ(t log T / T) dt`. -/
noncomputable def zetaResonatorFullMoment1 (X T : ℝ) : ℝ :=
  ∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)

theorem zetaResonatorFullMoment1_def (X T : ℝ) :
    zetaResonatorFullMoment1 X T =
      ∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) :=
  rfl

/-- Full-line second resonator moment
`I_2(R, T) = ∫_{-∞}^∞ Re(∑_{n ≤ Y} Λ(n) n^{-σ - it}) ‖R(t)‖^2 Φ(t log T / T) dt`. -/
noncomputable def zetaResonatorFullMoment2 (X Y σ T : ℝ) : ℝ :=
  ∫ t : ℝ, (truncVonMangoldtSum Y σ t).re *
    ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)

theorem zetaResonatorFullMoment2_def (X Y σ T : ℝ) :
    zetaResonatorFullMoment2 X Y σ T =
      ∫ t : ℝ, (truncVonMangoldtSum Y σ t).re *
        ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) :=
  rfl

private lemma integrable_gaussianWindow_scaled {T : ℝ} (hT : 1 < T) :
    Integrable (fun t : ℝ ↦ gaussianWindow (t * Real.log T / T)) := by
  have hS : Real.log T / T ≠ 0 := div_ne_zero (Real.log_pos hT).ne' (zero_lt_one.trans hT).ne'
  have h1 := integrable_gaussianWindow.comp_mul_right' hS
  refine h1.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_def]; congr 1; ring

private lemma integrable_norm_sq_nearOneResonatorZeta_mul_window (X : ℝ) {T : ℝ} (hT : 1 < T) :
    Integrable
      (fun t : ℝ ↦ ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) volume :=
    (((continuous_nearOneResonatorZeta X).norm.pow 2).mul
      (continuous_gaussianWindow.comp
        ((continuous_id.mul continuous_const).div_const T))).aestronglyMeasurable
  refine ((integrable_gaussianWindow_scaled hT).const_mul
    ((∑' n : ℕ, nearOneResonatorCoeff X n) ^ 2)).mono' hmeas
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_nearOneResonatorZeta_le X t) 2)
    (gaussianWindow_nonneg _)

theorem zetaResonatorMoment1_nonneg {X β T : ℝ} (hβ : T ^ β ≤ T) :
    0 ≤ zetaResonatorMoment1 X β T :=
  intervalIntegral.integral_nonneg hβ fun _ _ ↦ mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _)

theorem zetaResonatorMoment1_le_fullMoment1 (X : ℝ) {β T : ℝ} (hT : 1 < T) (hβ : T ^ β ≤ T) :
    zetaResonatorMoment1 X β T ≤ zetaResonatorFullMoment1 X T := by
  unfold zetaResonatorMoment1 zetaResonatorFullMoment1
  rw [intervalIntegral.integral_of_le hβ]
  exact setIntegral_le_integral (integrable_norm_sq_nearOneResonatorZeta_mul_window X hT)
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))

/-! ### 3. Diagonal and Prime-Shift Full-Moment Lower Bounds -/

private lemma summable_nearOneResonatorCoeff_prod (X : ℝ) :
    Summable fun p : ℕ × ℕ ↦ nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 :=
  Summable.mul_of_nonneg (summable_nearOneResonatorCoeff X) (summable_nearOneResonatorCoeff X)
    (nearOneResonatorCoeff_nonneg X) (nearOneResonatorCoeff_nonneg X)

private lemma integral_rpow_mul_norm_sq_nearOneResonatorZeta_eq (X : ℝ) {T : ℝ} (hT : 1 < T)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ t : ℝ, ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
      ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
      (gaussianWindow (t * Real.log T / T) : ℂ))).re =
    ∑' p : ℕ × ℕ, nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
      (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
        (∫ t : ℝ, ((p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
          ((n * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (gaussianWindow (t * Real.log T / T) : ℂ))).re
      else 0) := by
  have hsum_r : Summable (nearOneResonatorCoeff X) := summable_nearOneResonatorCoeff X
  have hsum_pair := summable_nearOneResonatorCoeff_prod X
  have hnorm_sq_expand : ∀ t : ℝ,
      (n : ℂ) ^ (-(t : ℂ) * Complex.I) * ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
        (gaussianWindow (t * Real.log T / T) : ℂ) =
      ∑' p : ℕ × ℕ,
        ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ)) := by
    intro t
    have hsum_f : Summable fun m : ℕ ↦
        (nearOneResonatorCoeff X m : ℂ) * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
      rw [← summable_norm_iff]
      refine hsum_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (nearOneResonatorCoeff_nonneg X m), Complex.norm_natCast_cpow_of_pos hm]
        simp
    have hsum_g : Summable fun m : ℕ ↦
        (nearOneResonatorCoeff X m : ℂ) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
      rw [← summable_norm_iff]
      refine hsum_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (nearOneResonatorCoeff_nonneg X m), Complex.norm_natCast_cpow_of_pos hm]
        simp
    have hprod := tsum_mul_tsum_of_summable_norm hsum_f.norm hsum_g.norm
    have hprod_summable : Summable fun p : ℕ × ℕ ↦
        ((nearOneResonatorCoeff X p.1 : ℂ) * (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)) *
          ((nearOneResonatorCoeff X p.2 : ℂ) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      rw [← summable_norm_iff]
      simpa only [norm_mul] using
        Summable.mul_of_nonneg hsum_f.norm hsum_g.norm
          (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    have hnsq : ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) =
        nearOneResonatorZeta X t * star (nearOneResonatorZeta X t) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hstar : star (nearOneResonatorZeta X t) =
        ∑' m : ℕ, (nearOneResonatorCoeff X m : ℂ) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
      rw [nearOneResonatorZeta_def]
      simp only [Complex.star_def]
      rw [Complex.conj_tsum]
      refine tsum_congr fun m ↦ ?_
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have harg : ((m : ℝ) : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg m)]
          exact Real.pi_ne_zero.symm
        have hconj_exp :
            (t : ℂ) * Complex.I = starRingEnd ℂ (-(t : ℂ) * Complex.I) := by
          simp
        rw [map_mul, Complex.conj_ofReal, ← Complex.ofReal_natCast, hconj_exp,
          Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
    rw [hnsq, hstar, nearOneResonatorZeta_def, hprod, ← hprod_summable.tsum_mul_left,
      ← (hprod_summable.mul_left _).tsum_mul_right]
    refine tsum_congr fun p ↦ ?_
    push_cast; ring
  have hterm_int : ∀ p : ℕ × ℕ, Integrable fun t : ℝ ↦
      ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
          (gaussianWindow (t * Real.log T / T) : ℂ)) := by
    intro p
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))) volume := by
      rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
      · have hzero : (fun t : ℝ ↦
            ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
                (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
                (gaussianWindow (t * Real.log T / T) : ℂ))) = fun _ ↦ 0 := by
          ext t; simp [hp1]
        rw [hzero]; exact aestronglyMeasurable_const
      · rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
        · have hzero : (fun t : ℝ ↦
              ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
                ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
                  (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
                  (gaussianWindow (t * Real.log T / T) : ℂ))) = fun _ ↦ 0 := by
            ext t; simp [hp2]
          rw [hzero]; exact aestronglyMeasurable_const
        · refine Continuous.aestronglyMeasurable ?_
          have hc_n : Continuous (fun t : ℝ ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
          have hc_p1 : Continuous (fun t : ℝ ↦ (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hp1.ne'))
          have hc_p2 : Continuous (fun t : ℝ ↦ (p.2 : ℂ) ^ ((t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hp2.ne'))
          have hc_w : Continuous (fun t : ℝ ↦ (gaussianWindow (t * Real.log T / T) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
          exact continuous_const.mul (((hc_n.mul hc_p1).mul hc_p2).mul hc_w)
    refine ((integrable_gaussianWindow_scaled hT).const_mul
      (nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2)).mono' hmeas
      (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
        (nearOneResonatorCoeff_nonneg X p.2)), norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
    have hn_le : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hn]; simp
    have hp1_le : ‖(p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · rcases eq_or_ne t 0 with rfl | ht0
        · simp [h0]
        · rw [h0, Nat.cast_zero, Complex.zero_cpow (by simp [Complex.ext_iff, ht0]), norm_zero]
          exact zero_le_one
      · rw [Complex.norm_natCast_cpow_of_pos hpos]; simp
    have hp2_le : ‖(p.2 : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 := by
      rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
      · rcases eq_or_ne t 0 with rfl | ht0
        · simp [h0]
        · rw [h0, Nat.cast_zero, Complex.zero_cpow (by simp [Complex.ext_iff, ht0]), norm_zero]
          exact zero_le_one
      · rw [Complex.norm_natCast_cpow_of_pos hpos]; simp
    have hprod_le : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ *
        ‖(p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)‖ * ‖(p.2 : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 := by
      have h12 : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ *
          ‖(p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hn_le).trans hp1_le
      exact (mul_le_of_le_one_left (norm_nonneg _) h12).trans hp2_le
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (gaussianWindow_nonneg _) hprod_le)
      (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2))
  have hsum_norm_int : Summable fun p : ℕ × ℕ ↦
      ∫ t : ℝ, ‖((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
          (gaussianWindow (t * Real.log T / T) : ℂ))‖ := by
    refine (hsum_pair.mul_right (∫ t : ℝ, gaussianWindow (t * Real.log T / T))).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun p ↦ ?_
    calc ∫ t : ℝ, ‖((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
              (gaussianWindow (t * Real.log T / T) : ℂ))‖
        ≤ ∫ t : ℝ, nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
            gaussianWindow (t * Real.log T / T) := by
          refine integral_mono (hterm_int p).norm
            ((integrable_gaussianWindow_scaled hT).const_mul _) fun t ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
              (nearOneResonatorCoeff_nonneg X p.2)), norm_mul, norm_mul, norm_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
          have hn_le : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
            rw [Complex.norm_natCast_cpow_of_pos hn]; simp
          have hp1_le : ‖(p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ≤ 1 := by
            rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
            · rcases eq_or_ne t 0 with rfl | ht0
              · simp [h0]
              · rw [h0, Nat.cast_zero,
                  Complex.zero_cpow (by simp [Complex.ext_iff, ht0]), norm_zero]
                exact zero_le_one
            · rw [Complex.norm_natCast_cpow_of_pos hpos]; simp
          have hp2_le : ‖(p.2 : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 := by
            rcases Nat.eq_zero_or_pos p.2 with h0 | hpos
            · rcases eq_or_ne t 0 with rfl | ht0
              · simp [h0]
              · rw [h0, Nat.cast_zero,
                  Complex.zero_cpow (by simp [Complex.ext_iff, ht0]), norm_zero]
                exact zero_le_one
            · rw [Complex.norm_natCast_cpow_of_pos hpos]; simp
          have hprod_le : ‖(n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ *
              ‖(p.1 : ℂ) ^ (-(t : ℂ) * Complex.I)‖ * ‖(p.2 : ℂ) ^ ((t : ℂ) * Complex.I)‖ ≤ 1 :=
            (mul_le_of_le_one_left (norm_nonneg _)
              ((mul_le_of_le_one_left (norm_nonneg _) hn_le).trans hp1_le)).trans hp2_le
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (gaussianWindow_nonneg _) hprod_le)
            (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2))
      _ = nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
            ∫ t : ℝ, gaussianWindow (t * Real.log T / T) :=
          integral_const_mul _ _
  have hsum_lintegral :
      (∑' p : ℕ × ℕ, ∫⁻ t : ℝ,
        ‖((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))‖ₑ) ≠ ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hterm_int _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm_int]
    exact ENNReal.ofReal_ne_top
  simp_rw [hnorm_sq_expand]
  rw [integral_tsum (fun p ↦ (hterm_int p).aestronglyMeasurable) hsum_lintegral]
  have hsum_term_summable : Summable fun p : ℕ × ℕ ↦
      ∫ t : ℝ, ((nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 : ℝ) : ℂ) *
        ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
          (gaussianWindow (t * Real.log T / T) : ℂ)) :=
    Summable.of_norm (hsum_norm_int.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_integral_le_integral_norm _))
  rw [Complex.re_tsum hsum_term_summable]
  refine tsum_congr fun p ↦ ?_
  rw [integral_const_mul, Complex.re_ofReal_mul]
  rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
  · simp [hp1]
  · rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
    · simp [hp2]
    · simp only [Nat.one_le_iff_ne_zero.mpr hp1.ne', Nat.one_le_iff_ne_zero.mpr hp2.ne',
        and_self, ↓reduceIte]
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      have hmul_cpow : ((n * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) =
          (n : ℂ) ^ (-(t : ℂ) * Complex.I) * (p.1 : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        rw [Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg p.1)]
      rw [hmul_cpow]; ring

/-- **Diagonal lower bound (`I_1(R, T) ≥ √(2π) * (T / log T)`)**: for every `T > 1` and `X`,
`zetaResonatorFullMoment1 X T ≥ Real.sqrt (2 * Real.pi) * (T / Real.log T)`. -/
theorem zetaResonatorFullMoment1_ge_diagonal (X : ℝ) {T : ℝ} (hT : 1 < T) :
    Real.sqrt (2 * Real.pi) * (T / Real.log T) ≤ zetaResonatorFullMoment1 X T := by
  have h1 : zetaResonatorFullMoment1 X T =
      (∫ t : ℝ, ((1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
        ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
        (gaussianWindow (t * Real.log T / T) : ℂ)).re := by
    unfold zetaResonatorFullMoment1
    have hof : (((∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T) : ℝ)) : ℂ) =
        ∫ t : ℝ, ((‖nearOneResonatorZeta X t‖ ^ 2 *
          gaussianWindow (t * Real.log T / T) : ℝ) : ℂ) :=
      integral_ofReal.symm
    rw [← Complex.ofReal_re (∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 *
      gaussianWindow (t * Real.log T / T)), hof]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only; simp [Nat.cast_one]
  rw [h1, integral_rpow_mul_norm_sq_nearOneResonatorZeta_eq X hT le_rfl]
  have hsum_pair := summable_nearOneResonatorCoeff_prod X
  have hterm_nonneg : ∀ p : ℕ × ℕ,
      0 ≤ nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          (∫ t : ℝ, ((p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re
        else 0) := by
    intro p
    refine mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
      (nearOneResonatorCoeff_nonneg X p.2)) ?_
    split_ifs with hp
    · exact (re_integral_gaussianWindow_rpow_ratio hT
        (Nat.cast_pos.mpr hp.2) (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_one hp.1))).1
    · exact le_rfl
  have hterm_summable : Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          (∫ t : ℝ, ((p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re
        else 0) := by
    refine (hsum_pair.mul_right (∫ t : ℝ, gaussianWindow (t * Real.log T / T))).of_nonneg_of_le
      hterm_nonneg fun p ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2))
    split_ifs with hp
    · refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      refine integral_mono
        (by
          have hc2 : Continuous (fun t : ℝ ↦ (p.2 : ℂ) ^ ((t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
          have hc1 : Continuous (fun t : ℝ ↦ ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop)
              (Or.inl (Nat.cast_ne_zero.mpr (Nat.mul_pos zero_lt_one hp.1).ne'))
          have hcw : Continuous (fun t : ℝ ↦ (gaussianWindow (t * Real.log T / T) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
          exact ((integrable_gaussianWindow_scaled hT).mono'
            ((hc2.mul hc1).mul hcw).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t ↦ by
              dsimp only [Pi.mul_apply]
              rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hp.2,
                Complex.norm_natCast_cpow_of_pos (Nat.mul_pos zero_lt_one hp.1),
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
              simp)).norm)
        (integrable_gaussianWindow_scaled hT) fun t ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hp.2,
        Complex.norm_natCast_cpow_of_pos (Nat.mul_pos zero_lt_one hp.1),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
      simp
    · exact integral_nonneg fun _ ↦ gaussianWindow_nonneg _
  have hle := hterm_summable.le_tsum (1, 1) fun p _ ↦ hterm_nonneg p
  simp only [le_refl, and_self, ↓reduceIte, nearOneResonatorCoeff_one, one_mul, Nat.cast_one,
    Complex.one_cpow] at hle
  have hof2 : (((∫ t : ℝ, gaussianWindow (t * Real.log T / T) : ℝ)) : ℂ) =
      ∫ t : ℝ, (gaussianWindow (t * Real.log T / T) : ℂ) := integral_ofReal.symm
  rw [← hof2, Complex.ofReal_re] at hle
  have hdiag := (re_integral_gaussianWindow_rpow_ratio (T := T) (a := (1 : ℝ)) (b := (1 : ℝ))
    hT zero_lt_one zero_lt_one).2 rfl
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hdiag
  rw [← hof2, Complex.ofReal_re] at hdiag
  rw [hdiag] at hle
  simpa only [one_mul] using hle

/-- **Prime-shift lower bound**: for `T > 1` and `X ≤ Y`,
`I_2(R, T) ≥ (∑_{p ≤ X} (log p / p^σ) * r(p)) * I_1(R, T)`. -/
theorem zetaResonatorFullMoment2_ge_prime_sum_mul_fullMoment1 {X Y : ℝ} (hXY : X ≤ Y)
    (σ : ℝ) {T : ℝ} (hT : 1 < T) :
    (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
        (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) *
      zetaResonatorFullMoment1 X T ≤
    zetaResonatorFullMoment2 X Y σ T := by
  have hsum_pair := summable_nearOneResonatorCoeff_prod X
  have hI1_eq : zetaResonatorFullMoment1 X T =
      ∑' p : ℕ × ℕ, nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          (∫ t : ℝ, ((p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re
        else 0) := by
    have h1 : zetaResonatorFullMoment1 X T =
        (∫ t : ℝ, ((1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
          ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianWindow (t * Real.log T / T) : ℂ)).re := by
      unfold zetaResonatorFullMoment1
      have hof : (((∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 *
          gaussianWindow (t * Real.log T / T) : ℝ)) : ℂ) =
          ∫ t : ℝ, ((‖nearOneResonatorZeta X t‖ ^ 2 *
            gaussianWindow (t * Real.log T / T) : ℝ) : ℂ) :=
        integral_ofReal.symm
      rw [← Complex.ofReal_re (∫ t : ℝ, ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)), hof]
      congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only; simp
    rw [h1, integral_rpow_mul_norm_sq_nearOneResonatorZeta_eq X hT le_rfl]
  have hI2_expand : zetaResonatorFullMoment2 X Y σ T =
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, (Λ n / (n : ℝ) ^ σ) *
        (∫ t : ℝ, ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianWindow (t * Real.log T / T) : ℂ))).re := by
    unfold zetaResonatorFullMoment2
    have hcongr : (fun t : ℝ ↦
        (truncVonMangoldtSum Y σ t).re *
          ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) =
        fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n / (n : ℝ) ^ σ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ)).re := by
      ext t
      rw [truncVonMangoldtSum_def, Complex.re_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hterm : (Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) =
          ((Λ n / (n : ℝ) ^ σ : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := by
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
        rw [Complex.cpow_add _ _ hn_ne, neg_mul, Complex.cpow_neg, ← Complex.ofReal_natCast,
          ← Complex.ofReal_cpow (Nat.cast_nonneg n), div_mul_eq_div_div,
          ← Complex.ofReal_div, div_eq_mul_inv]
      rw [hterm, Complex.re_ofReal_mul, mul_assoc (Λ n / (n : ℝ) ^ σ),
        mul_assoc (Λ n / (n : ℝ) ^ σ)]
      congr 1
      have hre_mul : ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          (((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re =
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I)).re *
            (‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) := by
        rw [← Complex.ofReal_mul, mul_comm, Complex.re_ofReal_mul, mul_comm]
      rw [mul_assoc ((n : ℂ) ^ (-(t : ℂ) * Complex.I)), hre_mul, ← mul_assoc]
    have hterm_cplx_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun t : ℝ ↦
        (n : ℂ) ^ (-(t : ℂ) * Complex.I) *
          ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
          (gaussianWindow (t * Real.log T / T) : ℂ)) := by
      intro n hn_pos
      have hc1 : Continuous (fun t : ℝ ↦ (n : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
      have hc2 : Continuous (fun t : ℝ ↦ ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp ((continuous_nearOneResonatorZeta X).norm.pow 2)
      have hc3 : Continuous (fun t : ℝ ↦ (gaussianWindow (t * Real.log T / T) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
      refine (integrable_norm_sq_nearOneResonatorZeta_mul_window X hT).mono'
        ((hc1.mul hc2).mul hc3).aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
      simp
    have hterm_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦
        (Λ n / (n : ℝ) ^ σ) *
          ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
            ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
            (gaussianWindow (t * Real.log T / T) : ℂ)).re) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp only [Nat.cast_zero, ArithmeticFunction.map_zero, zero_div, zero_mul]
        exact integrable_zero _ _ _
      · exact (hterm_cplx_int n hn_pos).re.const_mul (Λ n / (n : ℝ) ^ σ)
    have hsum_int : ∀ s : Finset ℕ,
        (∫ t : ℝ, ∑ n ∈ s,
          (Λ n / (n : ℝ) ^ σ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ)).re) =
        ∑ n ∈ s, ∫ t : ℝ,
          (Λ n / (n : ℝ) ^ σ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ)).re := by
      intro s
      have hs_int : ∀ t_set : Finset ℕ, Integrable (fun t : ℝ ↦ ∑ n ∈ t_set,
          (Λ n / (n : ℝ) ^ σ) *
            ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ)).re) := by
        intro t_set
        induction t_set using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact integrable_zero _ _ _
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hterm_int a).add ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hterm_int a) (hs_int s), ih]
    rw [hcongr, hsum_int]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hre_int := integral_re (hterm_cplx_int n hn_pos)
    simp only [RCLike.re_to_complex] at hre_int
    rw [integral_const_mul, hre_int]
  rw [hI2_expand]
  have hprimes_sub : (Finset.Iic ⌊X⌋₊).filter Nat.Prime ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hp_le, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Icc]
    exact ⟨hp_pr.pos, (Finset.mem_Iic.mp hp_le).trans (Nat.floor_le_floor hXY)⟩
  have hsum_i1 : Summable fun p : ℕ × ℕ ↦
      nearOneResonatorCoeff X p.1 * nearOneResonatorCoeff X p.2 *
        (if 1 ≤ p.1 ∧ 1 ≤ p.2 then
          (∫ t : ℝ, ((p.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re
        else 0) := by
    refine (hsum_pair.mul_right (∫ t : ℝ, gaussianWindow (t * Real.log T / T))).of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
        (nearOneResonatorCoeff_nonneg X p.2)) (by
          split_ifs with hp
          · exact (re_integral_gaussianWindow_rpow_ratio hT
              (Nat.cast_pos.mpr hp.2) (Nat.cast_pos.mpr (Nat.mul_pos zero_lt_one hp.1))).1
          · exact le_rfl)) fun p ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1) (nearOneResonatorCoeff_nonneg X p.2))
    split_ifs with hp
    · refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
      refine integral_mono
        (by
          have hc2 : Continuous (fun t : ℝ ↦ (p.2 : ℂ) ^ ((t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
          have hc1 : Continuous (fun t : ℝ ↦ ((1 * p.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
            Continuous.const_cpow (by fun_prop)
              (Or.inl (Nat.cast_ne_zero.mpr (Nat.mul_pos zero_lt_one hp.1).ne'))
          have hcw : Continuous (fun t : ℝ ↦ (gaussianWindow (t * Real.log T / T) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
          exact ((integrable_gaussianWindow_scaled hT).mono'
            ((hc2.mul hc1).mul hcw).aestronglyMeasurable
            (Filter.Eventually.of_forall fun t ↦ by
              dsimp only [Pi.mul_apply]
              rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hp.2,
                Complex.norm_natCast_cpow_of_pos (Nat.mul_pos zero_lt_one hp.1),
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
              simp)).norm)
        (integrable_gaussianWindow_scaled hT) fun t ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hp.2,
        Complex.norm_natCast_cpow_of_pos (Nat.mul_pos zero_lt_one hp.1),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
      simp
    · exact integral_nonneg fun _ ↦ gaussianWindow_nonneg _
  have hprime_term_le : ∀ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
      (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p * zetaResonatorFullMoment1 X T ≤
        (Λ p / (p : ℝ) ^ σ) *
          (∫ t : ℝ, ((p : ℂ) ^ (-(t : ℂ) * Complex.I) *
            ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re := by
    intro p hp
    obtain ⟨_, hp_pr⟩ := Finset.mem_filter.mp hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, mul_assoc,
      integral_rpow_mul_norm_sq_nearOneResonatorZeta_eq X hT hp_pr.pos, hI1_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hsum_i1.tsum_mul_left (nearOneResonatorCoeff X p)]
    set g : ℕ × ℕ → ℝ := fun q_pair ↦
      nearOneResonatorCoeff X q_pair.1 * nearOneResonatorCoeff X q_pair.2 *
        (if 1 ≤ q_pair.1 ∧ 1 ≤ q_pair.2 then
          (∫ t : ℝ, ((q_pair.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
            ((p * q_pair.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
            (gaussianWindow (t * Real.log T / T) : ℂ))).re
        else 0)
    have hg_nn : ∀ q_pair : ℕ × ℕ, 0 ≤ g q_pair := fun q_pair ↦ by
      dsimp only [g]
      refine mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X q_pair.1)
        (nearOneResonatorCoeff_nonneg X q_pair.2)) ?_
      split_ifs with hq
      · exact (re_integral_gaussianWindow_rpow_ratio hT
          (Nat.cast_pos.mpr hq.2) (Nat.cast_pos.mpr (Nat.mul_pos hp_pr.pos hq.1))).1
      · exact le_rfl
    have hg_sum : Summable g := by
      refine (hsum_pair.mul_right (∫ t : ℝ, gaussianWindow (t * Real.log T / T))).of_nonneg_of_le
        hg_nn fun q_pair ↦ ?_
      dsimp only [g]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (nearOneResonatorCoeff_nonneg X q_pair.1)
          (nearOneResonatorCoeff_nonneg X q_pair.2))
      split_ifs with hq
      · refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
        refine integral_mono
          (by
            have hc2 : Continuous (fun t : ℝ ↦ (q_pair.2 : ℂ) ^ ((t : ℂ) * Complex.I)) :=
              Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
            have hc1 : Continuous (fun t : ℝ ↦
                ((p * q_pair.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I)) :=
              Continuous.const_cpow (by fun_prop)
                (Or.inl (Nat.cast_ne_zero.mpr (Nat.mul_pos hp_pr.pos hq.1).ne'))
            have hcw : Continuous (fun t : ℝ ↦ (gaussianWindow (t * Real.log T / T) : ℂ)) :=
              Complex.continuous_ofReal.comp
                (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
            exact ((integrable_gaussianWindow_scaled hT).mono'
              ((hc2.mul hc1).mul hcw).aestronglyMeasurable
              (Filter.Eventually.of_forall fun t ↦ by
                dsimp only [Pi.mul_apply]
                rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hq.2,
                  Complex.norm_natCast_cpow_of_pos (Nat.mul_pos hp_pr.pos hq.1),
                  Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
                simp)).norm)
          (integrable_gaussianWindow_scaled hT) fun t ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hq.2,
          Complex.norm_natCast_cpow_of_pos (Nat.mul_pos hp_pr.pos hq.1),
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianWindow_nonneg _)]
        simp
      · exact integral_nonneg fun _ ↦ gaussianWindow_nonneg _
    let ι : ℕ × ℕ → ℕ × ℕ := fun a ↦ (a.1, p * a.2)
    have hinj : Function.Injective ι := fun a₁ a₂ hEq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext h1 (Nat.mul_left_cancel hp_pr.pos h2)
    have hmatch : ∀ a : ℕ × ℕ,
        nearOneResonatorCoeff X p *
          (nearOneResonatorCoeff X a.1 * nearOneResonatorCoeff X a.2 *
            (if 1 ≤ a.1 ∧ 1 ≤ a.2 then
              (∫ t : ℝ, ((a.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
                ((1 * a.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
                (gaussianWindow (t * Real.log T / T) : ℂ))).re
            else 0)) = g (ι a) := by
      intro a
      dsimp only [g, ι]
      rw [nearOneResonatorCoeff_mul X p a.2]
      have hcond : (1 ≤ a.1 ∧ 1 ≤ a.2) ↔ (1 ≤ a.1 ∧ 1 ≤ p * a.2) :=
        ⟨fun ha ↦ ⟨ha.1, Nat.mul_pos hp_pr.pos ha.2⟩,
         fun ha ↦ ⟨ha.1, Nat.pos_of_mul_pos_left (show 0 < p * a.2 from ha.2)⟩⟩
      by_cases ha : 1 ≤ a.1 ∧ 1 ≤ a.2
      · have ha' := hcond.mp ha
        simp only [ha, ha', one_mul]
        have hint_eq :
            (∫ t : ℝ, (a.2 : ℂ) ^ ((t : ℂ) * I) * (a.1 : ℂ) ^ (-(t : ℂ) * I) *
              (gaussianWindow (t * Real.log T / T) : ℂ)) =
            ∫ t : ℝ, ((p * a.2 : ℕ) : ℂ) ^ ((t : ℂ) * I) *
              ((p * a.1 : ℕ) : ℂ) ^ (-(t : ℂ) * I) *
              (gaussianWindow (t * Real.log T / T) : ℂ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only
          have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pr.ne_zero
          have hcancel : (p : ℂ) ^ ((t : ℂ) * I) * (p : ℂ) ^ (-(t : ℂ) * I) = 1 := by
            rw [← Complex.cpow_add _ _ hp_ne, show (t : ℂ) * I + -(t : ℂ) * I = 0 by ring,
              Complex.cpow_zero]
          rw [Nat.cast_mul, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
            ← Complex.ofReal_natCast,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg a.2),
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg a.1)]
          calc (a.2 : ℂ) ^ ((t : ℂ) * I) * (a.1 : ℂ) ^ (-(t : ℂ) * I) *
                (gaussianWindow (t * Real.log T / T) : ℂ)
              = ((p : ℂ) ^ ((t : ℂ) * I) * (p : ℂ) ^ (-(t : ℂ) * I)) *
                  ((a.2 : ℂ) ^ ((t : ℂ) * I) * (a.1 : ℂ) ^ (-(t : ℂ) * I) *
                    (gaussianWindow (t * Real.log T / T) : ℂ)) := by
                  rw [hcancel, one_mul]
            _ = (p : ℂ) ^ ((t : ℂ) * I) * (a.2 : ℂ) ^ ((t : ℂ) * I) *
                  ((p : ℂ) ^ (-(t : ℂ) * I) * (a.1 : ℂ) ^ (-(t : ℂ) * I)) *
                  (gaussianWindow (t * Real.log T / T) : ℂ) := by ring
        rw [hint_eq]; ring
      · have ha' : ¬ (1 ≤ a.1 ∧ 1 ≤ p * a.2) := fun h ↦ ha (hcond.mpr h)
        simp only [ha, ha', ↓reduceIte, mul_zero]
    have hmatch_fn :
        (fun a : ℕ × ℕ ↦ nearOneResonatorCoeff X p *
          (nearOneResonatorCoeff X a.1 * nearOneResonatorCoeff X a.2 *
            (if 1 ≤ a.1 ∧ 1 ≤ a.2 then
              (∫ t : ℝ, ((a.2 : ℂ) ^ ((t : ℂ) * Complex.I) *
                ((1 * a.1 : ℕ) : ℂ) ^ (-(t : ℂ) * Complex.I) *
                (gaussianWindow (t * Real.log T / T) : ℂ))).re
            else 0))) = fun a ↦ g (ι a) := funext hmatch
    rw [hmatch_fn]
    exact Summable.tsum_le_tsum_of_inj ι hinj (fun b _ ↦ hg_nn b) (fun _ ↦ le_rfl)
      (hg_sum.comp_injective hinj) hg_sum
  calc (∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p) *
        zetaResonatorFullMoment1 X T
      = ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Real.log p / (p : ℝ) ^ σ) * nearOneResonatorCoeff X p * zetaResonatorFullMoment1 X T :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ p ∈ (Finset.Iic ⌊X⌋₊).filter Nat.Prime,
          (Λ p / (p : ℝ) ^ σ) *
            (∫ t : ℝ, ((p : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ))).re :=
        Finset.sum_le_sum hprime_term_le
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n / (n : ℝ) ^ σ) *
            (∫ t : ℝ, ((n : ℂ) ^ (-(t : ℂ) * Complex.I) *
              ((‖nearOneResonatorZeta X t‖ ^ 2 : ℝ) : ℂ) *
              (gaussianWindow (t * Real.log T / T) : ℂ))).re :=
        Finset.sum_le_sum_of_subset_of_nonneg hprimes_sub fun n hn _ ↦ by
          have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
          rw [integral_rpow_mul_norm_sq_nearOneResonatorZeta_eq X hT hn_pos]
          refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (Nat.cast_nonneg n) σ)) (tsum_nonneg fun p ↦ ?_)
          refine mul_nonneg (mul_nonneg (nearOneResonatorCoeff_nonneg X p.1)
            (nearOneResonatorCoeff_nonneg X p.2)) ?_
          split_ifs with hp
          · exact (re_integral_gaussianWindow_rpow_ratio hT
              (Nat.cast_pos.mpr hp.2) (Nat.cast_pos.mpr (Nat.mul_pos hn_pos hp.1))).1
          · exact le_rfl

/-! ### 4. Tail Truncation and Interval Averaging -/

/-- Upper bound `∫_T^∞ Φ(t log T / T) dt ≤ 8` for `T ≥ exp 1`. -/
theorem integral_Ioi_gaussianWindow_scaled_le {T : ℝ} (hT : Real.exp 1 ≤ T) :
    ∫ t in Set.Ioi T, gaussianWindow (t * Real.log T / T) ≤ 8 := by
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hT
    rwa [Real.log_exp] at h1
  have hlogT_pos : 0 < Real.log T := by linarith
  set c : ℝ := (Real.log T) ^ 2 / (2 * T)
  have hc_pos : 0 < c := by positivity
  have hdom : ∀ t ∈ Set.Ioi T,
      gaussianWindow (t * Real.log T / T) ≤ Real.exp (-c * t) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    dsimp only [gaussianWindow]
    rw [Real.exp_le_exp]
    have hsq : T * t ≤ t ^ 2 := by nlinarith
    have hmul : (Real.log T) ^ 2 * (T * t) ≤ (Real.log T) ^ 2 * t ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hdiv : ((Real.log T) ^ 2 * (T * t)) / (2 * T ^ 2) ≤
        ((Real.log T) ^ 2 * t ^ 2) / (2 * T ^ 2) :=
      div_le_div_of_nonneg_right hmul (by positivity)
    have h1 : c * t = ((Real.log T) ^ 2 * (T * t)) / (2 * T ^ 2) := by
      dsimp only [c]; field_simp [hT_pos.ne']
    have heq2 : ((Real.log T) ^ 2 * t ^ 2) / (2 * T ^ 2) = (t * Real.log T / T) ^ 2 / 2 := by
      ring
    linarith
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi T) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) T
  calc ∫ t in Set.Ioi T, gaussianWindow (t * Real.log T / T)
      ≤ ∫ t in Set.Ioi T, Real.exp (-c * t) :=
        setIntegral_mono_on (integrable_gaussianWindow_scaled
          ((Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hT)).integrableOn
          hint_exp measurableSet_Ioi hdom
    _ = Real.exp (-c * T) / c := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc_pos) T, neg_div_neg_eq]
    _ ≤ 8 := by
        have hcT : c * T = (Real.log T) ^ 2 / 2 := by
          dsimp only [c]; field_simp [hT_pos.ne']
        have hexp_T : Real.exp (-c * T) * (2 * T) ≤ 8 * (Real.log T) ^ 2 := by
          have harg : -c * T + Real.log T ≤ 1 := by
            have h1 : (Real.log T - 1) ^ 2 ≥ 0 := sq_nonneg _
            linarith
          have hexp1_le : Real.exp 1 ≤ 4 := by
            have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
              linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
            have hsq1 : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
              have h2 := pow_le_pow_left₀ (by norm_num) hhalf 2
              rw [← Real.exp_nat_mul] at h2
              norm_num at h2
              linarith
            have hinv : (Real.exp (-1 : ℝ))⁻¹ ≤ 4 := by
              rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
              linarith
            rw [← neg_neg (1 : ℝ), Real.exp_neg]
            exact hinv
          calc Real.exp (-c * T) * (2 * T)
              = 2 * (Real.exp (-c * T) * Real.exp (Real.log T)) := by
                rw [Real.exp_log hT_pos]; ring
            _ = 2 * Real.exp (-c * T + Real.log T) := by rw [← Real.exp_add]
            _ ≤ 2 * Real.exp 1 := by gcongr
            _ ≤ 8 * 1 := by linarith
            _ ≤ 8 * (Real.log T) ^ 2 := by nlinarith
        rw [div_le_iff₀ hc_pos]
        dsimp only [c]
        rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)]
        linarith [hexp_T]

/-- **Truncation formula (`\label{M1I1}` and `\label{M2I2}`)**: for any even continuous
function `w : ℝ → ℝ` bounded in absolute value by `W_max ≥ 0`, `β < 1`, and `T ≥ exp 1`,
`|∫_{-∞}^∞ w(t) ‖R(t)‖^2 Φ(t log T / T) dt - 2 ∫_{T^β}^T w(t) ‖R(t)‖^2 Φ(t log T / T) dt|
≤ 2 * W_max * R_max^2 * (T^β + 8)`. -/
theorem abs_integral_even_mul_resonator_sub_two_mul_Icc_le
    {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_even : ∀ t : ℝ, w (-t) = w t)
    {W_max R_max X β T : ℝ} (hW : 0 ≤ W_max)
    (hw_bd : ∀ t : ℝ, |w t| ≤ W_max) (hR_bd : ∀ t : ℝ, ‖nearOneResonatorZeta X t‖ ≤ R_max)
    (hβ1 : β < 1) (hT : Real.exp 1 ≤ T) :
    |(∫ t : ℝ, w t * ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) -
      2 * ∫ t in T ^ β..T, w t * ‖nearOneResonatorZeta X t‖ ^ 2 *
        gaussianWindow (t * Real.log T / T)| ≤
    2 * W_max * R_max ^ 2 * (T ^ β + 8) := by
  have hT_pos : 0 < T := (Real.exp_pos 1).trans_le hT
  have hT_gt1 : 1 < T := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hT
  have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
  have hTβ_le_T : T ^ β ≤ T := by
    calc T ^ β ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le hβ1.le
      _ = T := Real.rpow_one T
  set f : ℝ → ℝ := fun t ↦
    w t * ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)
  have hf_cont : Continuous f :=
    (hw_cont.mul ((continuous_nearOneResonatorZeta X).norm.pow 2)).mul
      (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
  have hf_even : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    dsimp only [f]
    rw [hw_even, nearOneResonatorZeta_neg, Complex.norm_conj, neg_mul, neg_div, gaussianWindow_neg]
  have hf_pt : ∀ t : ℝ,
      |f t| ≤ W_max * R_max ^ 2 * gaussianWindow (t * Real.log T / T) := fun t ↦ by
    dsimp only [f]
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖nearOneResonatorZeta X t‖),
      abs_of_nonneg (gaussianWindow_nonneg _)]
    have hRsq : ‖nearOneResonatorZeta X t‖ ^ 2 ≤ R_max ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hR_bd t) 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hw_bd t) hRsq (sq_nonneg _) hW) (gaussianWindow_nonneg _)
  have hf_int : Integrable f :=
    ((integrable_gaussianWindow_scaled hT_gt1).const_mul (W_max * R_max ^ 2)).mono'
      hf_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]; exact hf_pt t)
  have heven_split : ∫ t : ℝ, f t = 2 * ∫ t in Set.Ioi (0 : ℝ), f t := by
    have h1 := integral_add_compl (measurableSet_Iic (a := (0 : ℝ))) hf_int
    rw [Set.compl_Iic] at h1
    have h2 : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
      have hneg := integral_comp_neg_Ioi (f := f) (c := (0 : ℝ))
      simp only [neg_zero, hf_even] at hneg
      exact hneg.symm
    linarith
  have hIoi_split : ∫ t in Set.Ioi (0 : ℝ), f t =
      (∫ t in (0 : ℝ)..(T ^ β), f t) + (∫ t in (T ^ β)..T, f t) +
        (∫ t in Set.Ioi T, f t) := by
    have h0T : (∫ t in (0 : ℝ)..(T ^ β), f t) + (∫ t in (T ^ β)..T, f t) =
        ∫ t in (0 : ℝ)..T, f t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 (T ^ β)) (hf_cont.intervalIntegrable (T ^ β) T)
    have h0T_set : ∫ t in (0 : ℝ)..T, f t = ∫ t in Set.Ioc (0 : ℝ) T, f t :=
      intervalIntegral.integral_of_le hT_pos.le
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T :=
      (Set.Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
    rw [h0T, h0T_set, hunion, setIntegral_union hdisj measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn]
  have hsmall_bd : |∫ t in (0 : ℝ)..(T ^ β), f t| ≤ W_max * R_max ^ 2 * T ^ β := by
    calc |∫ t in (0 : ℝ)..(T ^ β), f t|
        ≤ ∫ t in (0 : ℝ)..(T ^ β), |f t| :=
          intervalIntegral.abs_integral_le_integral_abs hTβ_pos.le
      _ ≤ ∫ _t in (0 : ℝ)..(T ^ β), W_max * R_max ^ 2 :=
          intervalIntegral.integral_mono_on hTβ_pos.le
            (hf_cont.abs.intervalIntegrable 0 (T ^ β)) intervalIntegrable_const fun t _ ↦ by
              calc |f t| ≤ W_max * R_max ^ 2 * gaussianWindow (t * Real.log T / T) := hf_pt t
                _ ≤ W_max * R_max ^ 2 * 1 :=
                    mul_le_mul_of_nonneg_left (gaussianWindow_le_one _) (by positivity)
                _ = W_max * R_max ^ 2 := mul_one _
      _ = W_max * R_max ^ 2 * T ^ β := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have htail_bd : |∫ t in Set.Ioi T, f t| ≤ W_max * R_max ^ 2 * 8 := by
    calc |∫ t in Set.Ioi T, f t|
        ≤ ∫ t in Set.Ioi T, |f t| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi T, W_max * R_max ^ 2 * gaussianWindow (t * Real.log T / T) :=
          setIntegral_mono_on hf_int.abs.integrableOn
            ((integrable_gaussianWindow_scaled hT_gt1).const_mul _).integrableOn
            measurableSet_Ioi fun t _ ↦ hf_pt t
      _ = W_max * R_max ^ 2 * ∫ t in Set.Ioi T, gaussianWindow (t * Real.log T / T) :=
          integral_const_mul _ _
      _ ≤ W_max * R_max ^ 2 * 8 :=
          mul_le_mul_of_nonneg_left (integral_Ioi_gaussianWindow_scaled_le hT) (by positivity)
  have hdiff : (∫ t : ℝ, f t) - 2 * ∫ t in (T ^ β)..T, f t =
      2 * ((∫ t in (0 : ℝ)..(T ^ β), f t) + (∫ t in Set.Ioi T, f t)) := by
    rw [heven_split, hIoi_split]; ring
  rw [hdiff, abs_mul, abs_of_pos two_pos]
  calc 2 * |(∫ t in (0 : ℝ)..(T ^ β), f t) + (∫ t in Set.Ioi T, f t)|
      ≤ 2 * (|∫ t in (0 : ℝ)..(T ^ β), f t| + |∫ t in Set.Ioi T, f t|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) two_pos.le
    _ ≤ 2 * (W_max * R_max ^ 2 * T ^ β + W_max * R_max ^ 2 * 8) := by linarith
    _ = 2 * W_max * R_max ^ 2 * (T ^ β + 8) := by ring

/-- **Interval averaging lower bound**: if `M_1(R, T) > 0` and `T^β ≤ T`, there
exists `t ∈ [T^β, T]` such that `Re(∑_{n ≤ Y} Λ(n) n^{-σ - it}) ≥ M_2(R, T) / M_1(R, T)`. -/
theorem exists_mem_Icc_re_truncVonMangoldtSum_ge_div {X Y σ β T : ℝ}
    (hβ : T ^ β ≤ T) (hM1 : 0 < zetaResonatorMoment1 X β T) :
    ∃ t ∈ Set.Icc (T ^ β) T,
      zetaResonatorMoment2 X Y σ β T / zetaResonatorMoment1 X β T ≤
        (truncVonMangoldtSum Y σ t).re := by
  by_contra hnot
  push Not at hnot
  set M : ℝ := zetaResonatorMoment2 X Y σ β T / zetaResonatorMoment1 X β T
  have hcont_w : Continuous (fun t : ℝ ↦
      ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)) :=
    ((continuous_nearOneResonatorZeta X).norm.pow 2).mul
      (continuous_gaussianWindow.comp ((continuous_id.mul continuous_const).div_const T))
  have hcont_re : Continuous (fun t : ℝ ↦ (truncVonMangoldtSum Y σ t).re) := by
    have hcont_s : ∀ s : Finset ℕ, Continuous (fun t : ℝ ↦
        ∑ n ∈ s, (Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        refine Continuous.add ?_ ih
        rcases Nat.eq_zero_or_pos a with rfl | hn
        · simp [continuous_const]
        · exact continuous_const.div
            (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))
            (fun t ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn.ne')))
    have heq : (fun t : ℝ ↦ (truncVonMangoldtSum Y σ t).re) =
        fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)).re := by
      ext t; rw [truncVonMangoldtSum_def]
    rw [heq]
    exact Complex.continuous_re.comp (hcont_s _)
  have hstrict :
      zetaResonatorMoment2 X Y σ β T < M * zetaResonatorMoment1 X β T := by
    unfold zetaResonatorMoment2 zetaResonatorMoment1
    rw [← intervalIntegral.integral_const_mul]
    have hlt_ab : T ^ β < T := by
      rcases eq_or_lt_of_le hβ with heq | hlt
      · simp [zetaResonatorMoment1, heq] at hM1
      · exact hlt
    have hcont1 : ContinuousOn (fun t : ℝ ↦
        (truncVonMangoldtSum Y σ t).re * ‖nearOneResonatorZeta X t‖ ^ 2 *
          gaussianWindow (t * Real.log T / T)) (Set.Icc (T ^ β) T) := by
      have hmul : ContinuousOn (fun t : ℝ ↦
          (truncVonMangoldtSum Y σ t).re *
            (‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)))
          (Set.Icc (T ^ β) T) :=
        (hcont_re.mul hcont_w).continuousOn
      refine hmul.congr fun t _ ↦ ?_
      ring
    have hcont2 : ContinuousOn (fun t : ℝ ↦
        M * (‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T)))
        (Set.Icc (T ^ β) T) :=
      (continuous_const.mul hcont_w).continuousOn
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hlt_ab
      hcont1 hcont2
      (fun t ht ↦ by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hnot t (Set.Ioc_subset_Icc_self ht)).le
          (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))) ?_
    have hex_w : ∃ t₀ ∈ Set.Ioo (T ^ β) T,
        0 < ‖nearOneResonatorZeta X t₀‖ ^ 2 * gaussianWindow (t₀ * Real.log T / T) := by
      by_contra hall0
      push Not at hall0
      have hw0 : ∀ t ∈ Set.Ioc (T ^ β) T,
          ‖nearOneResonatorZeta X t‖ ^ 2 * gaussianWindow (t * Real.log T / T) = 0 := by
        intro t ht
        rcases eq_or_lt_of_le ht.2 with heq | hlt
        · rw [heq]
          have hlim : Tendsto (fun s : ℝ ↦
              ‖nearOneResonatorZeta X s‖ ^ 2 * gaussianWindow (s * Real.log T / T))
              (𝓝[<] T)
              (𝓝 (‖nearOneResonatorZeta X T‖ ^ 2 * gaussianWindow (T * Real.log T / T))) :=
            hcont_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have hev : ∀ᶠ s : ℝ in 𝓝[<] T,
              ‖nearOneResonatorZeta X s‖ ^ 2 * gaussianWindow (s * Real.log T / T) ≤ 0 := by
            filter_upwards [Ioo_mem_nhdsLT hlt_ab] with s hs using hall0 s hs
          exact le_antisymm (le_of_tendsto hlim hev)
            (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))
        · exact le_antisymm (hall0 t ⟨ht.1, hlt⟩)
            (mul_nonneg (sq_nonneg _) (gaussianWindow_nonneg _))
      have hM1_zero : zetaResonatorMoment1 X β T = 0 := by
        unfold zetaResonatorMoment1
        rw [intervalIntegral.integral_of_le hβ]
        exact setIntegral_eq_zero_of_forall_eq_zero hw0
      linarith
    obtain ⟨t₀, ht₀, hw_pos⟩ := hex_w
    exact ⟨t₀, Set.Ioo_subset_Icc_self ht₀, by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_right (hnot t₀ (Set.Ioo_subset_Icc_self ht₀)) hw_pos⟩
  have hMeq : M * zetaResonatorMoment1 X β T = zetaResonatorMoment2 X Y σ β T :=
    div_mul_cancel₀ _ hM1.ne'
  linarith

end Papers.arxiv_2404_17250
