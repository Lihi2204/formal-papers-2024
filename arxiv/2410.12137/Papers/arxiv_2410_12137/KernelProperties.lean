module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Properties of the $\alpha$-Poisson Kernel and $\alpha$-Harmonicity of $P_\alpha[f]$

This module establishes the core kernel identities and differential equations in Section 3 of
Bo-Yong Long's paper *Boundary behavior of $\alpha$-harmonic functions and their Riesz-Fejér
inequalities* (`arXiv:2410.12137`):
1. Mean value $M_\alpha(r) = c_\alpha \, {}_2F_1(-\alpha/2, -\alpha/2; 1; r^2)$,
   $0 < M_\alpha(r) \le 1$, and $\lim_{r \to 1^-} M_\alpha(r) = 1$ (eq. (3.1)).
2. Laplacian formula (eq. (3.7)) and $T_\alpha(K_\alpha) = 0$ on $\mathbb{D}$.
3. Differentiability under the circle average and $T_\alpha(P_\alpha[f]) = 0$ on $\mathbb{D}$.

## Main declarations

* `Papers.arxiv_2410_12137.alphaKernelMean`, `Papers.arxiv_2410_12137.alphaKernelMean_def`,
  `Papers.arxiv_2410_12137.circleAverage_alphaPoissonKernel_mul_star`.
* `Papers.arxiv_2410_12137.alphaKernelMean_eq_ordinaryHypergeometric`,
  `Papers.arxiv_2410_12137.alphaKernelMean_pos`,
  `Papers.arxiv_2410_12137.alphaKernelMean_le_one`,
  `Papers.arxiv_2410_12137.tendsto_alphaKernelMean_one`.
* `Papers.arxiv_2410_12137.laplacian_alphaPoissonKernel_eq`,
  `Papers.arxiv_2410_12137.alphaOperatorReal_alphaPoissonKernel_eq_zero`,
  `Papers.arxiv_2410_12137.isAlphaHarmonic_alphaPoissonIntegral`,
  `Papers.arxiv_2410_12137.isAlphaHarmonicReal_alphaPoissonIntegral`.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 3.

## Formalization Notes

None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2410_12137

open Complex Filter InnerProductSpace Metric MeasureTheory Real Set
open scoped Gradient Nat Real Topology

/-! ### Mean value $M_\alpha(r)$ of the $\alpha$-Poisson kernel -/

/-- The radial mean value of the $\alpha$-Poisson kernel:
$$M_\alpha(r) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(r e^{i\theta})\,d\theta.$$ -/
def alphaKernelMean (α r : ℝ) : ℝ :=
  circleAverage (fun ζ ↦ alphaPoissonKernel α ((r : ℂ) * ζ)) 0 1

/-- Unfolding lemma for `alphaKernelMean`. -/
theorem alphaKernelMean_def (α r : ℝ) :
    alphaKernelMean α r = circleAverage (fun ζ ↦ alphaPoissonKernel α ((r : ℂ) * ζ)) 0 1 :=
  rfl

/-- Rotational invariance of the kernel integral: for every $z \in \mathbb{C}$,
$$\frac{1}{2\pi}\int_0^{2\pi} K_\alpha(z e^{-it})\,dt = M_\alpha(\|z\|).$$ -/
theorem circleAverage_alphaPoissonKernel_mul_star (α : ℝ) (z : ℂ) :
    circleAverage (fun ζ ↦ alphaPoissonKernel α (z * star ζ)) 0 1 = alphaKernelMean α ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp [alphaKernelMean_def]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    let u : ℂ := z / (‖z‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        div_self hnorm_pos.ne']
    obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Complex.exp ((θ₀ : ℂ) * Complex.I) = u := by
      refine ⟨Complex.arg u, ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I u
      rw [hu_norm, Complex.ofReal_one, one_mul] at this
      exact this
    have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
      rw [hθ₀]
      dsimp only [u]
      have hne : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      rw [mul_div_cancel₀ _ hne]
    rw [alphaKernelMean_def, circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
    congr 1
    have hperiod : Function.Periodic (fun t : ℝ ↦ alphaPoissonKernel α ((‖z‖ : ℂ) *
        Complex.exp ((t : ℂ) * Complex.I))) (2 * π) := by
      intro t
      have hexp : Complex.exp (((t + 2 * π : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simp only [hexp]
    have hshift := hperiod.intervalIntegral_add_eq 0 (-θ₀)
    have hK_star : ∀ w : ℂ, alphaPoissonKernel α (star w) = alphaPoissonKernel α w := by
      intro w
      simp only [alphaPoissonKernel_def, norm_star]
      congr 2
      have : 1 - star w = star (1 - w) := by simp
      rw [this, norm_star]
    have hrew : (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t))) =
        fun t : ℝ ↦ alphaPoissonKernel α ((‖z‖ : ℂ) *
          Complex.exp (((t + (-θ₀) : ℝ) : ℂ) * Complex.I)) := by
      ext t
      have hcmap : circleMap 0 1 t = Complex.exp ((t : ℂ) * Complex.I) := by simp [circleMap]
      have hstar_z : star z = (‖z‖ : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
        rw [hz_eq, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
        simp [mul_comm]
      have harg_eq :
          star z * circleMap 0 1 t =
            (‖z‖ : ℂ) * Complex.exp (((t + (-θ₀) : ℝ) : ℂ) * Complex.I) := by
        rw [hstar_z, hcmap, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      calc
        alphaPoissonKernel α (z * star (circleMap 0 1 t))
          = alphaPoissonKernel α (star (z * star (circleMap 0 1 t))) := (hK_star _).symm
        _ = alphaPoissonKernel α (star z * circleMap 0 1 t) := by rw [star_mul, star_star, mul_comm]
        _ = alphaPoissonKernel α ((‖z‖ : ℂ) *
              Complex.exp (((t + (-θ₀) : ℝ) : ℂ) * Complex.I)) := by rw [harg_eq]
    have hneg_var :
        ∫ t in (-θ₀)..(-θ₀ + 2 * π),
          alphaPoissonKernel α ((‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
        ∫ t in (0 : ℝ)..(2 * π),
          alphaPoissonKernel α ((‖z‖ : ℂ) * circleMap 0 1 t) := by
      rw [← hshift, zero_add]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp [circleMap]
    have hlhs :
        ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * star (circleMap 0 1 t)) =
        ∫ t in (-θ₀)..(-θ₀ + 2 * π),
          alphaPoissonKernel α ((‖z‖ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
      have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
        (fun s : ℝ ↦ alphaPoissonKernel α ((‖z‖ : ℂ) * Complex.exp ((s : ℂ) * Complex.I))) (-θ₀)
      rw [zero_add, add_comm (2 * π) (-θ₀)] at hcomp
      simpa only [hrew] using hcomp
    rw [hlhs, hneg_var]

private lemma neg_one_pow_mul_ringChoose_neg_complex (b : ℂ) (n : ℕ) :
    (-1 : ℂ) ^ n * Ring.choose (-b) n = (ascPochhammer ℂ n).eval b / (n ! : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n + 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n + 1).factorial_ne_zero
    have hprev : (-1 : ℂ) ^ n * Ring.choose (-b) n * (n ! : ℂ) = (ascPochhammer ℂ n).eval b :=
      (eq_div_iff hn_ne).mp ih
    have hchoose : ((n + 1 : ℕ) : ℂ) * Ring.choose (-b) (n + 1) =
        Ring.choose (-b) n * (-b - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-b) (Nat.le_add_right n 1)
    rw [eq_div_iff hn1_ne, pow_succ, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℂ) ^ n * (n ! : ℂ) * (-hchoose) + (b + (n : ℂ)) * hprev

private lemma hasSum_one_sub_cpow_neg (b : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval b / (n ! : ℂ) * z ^ n) ((1 - z) ^ (-b)) := by
  have hz_ball : -z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, norm_neg]
    exact ENNReal.ofReal_lt_one.mpr hz
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -b)).hasSum hz_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun n ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul z, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-b) n),
    neg_one_pow_mul_ringChoose_neg_complex]

private lemma summable_pochhammer_div_fact_mul_pow (s r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖((ascPochhammer ℝ n).eval s / (n ! : ℝ)) * r ^ n‖) := by
  let d : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval s / (n ! : ℝ)
  have hd_cast : ∀ n : ℕ, (d n : ℂ) = (ascPochhammer ℂ n).eval (s : ℂ) / (n ! : ℂ) := by
    intro n; dsimp only [d]; push_cast; congr 1
    rw [← ascPochhammer_map (algebraMap ℝ ℂ) n, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
  refine (Summable.of_norm_bounded_eventually_nat (g := fun n ↦ ‖(d n : ℂ) * (r : ℂ) ^ n‖)
    ?_ (Eventually.of_forall fun n ↦ ?_))
  · let ρ : ℝ := (r + 1) / 2
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hcρ : HasSum (fun n : ℕ ↦ (d n : ℂ) * (ρ : ℂ) ^ n) ((1 - (ρ : ℂ)) ^ (-(s : ℂ))) := by
      simpa only [hd_cast] using hasSum_one_sub_cpow_neg (s : ℂ) (z := (ρ : ℂ))
        (by simpa [Complex.norm_real, Real.norm_of_nonneg hρ0] using hρ1)
    have hlim := hcρ.summable.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop] at hlim
    obtain ⟨M, hM⟩ := hlim.norm.bddAbove_range
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
      simp [d, hn0]
    · have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
      let q : ℝ := r / ρ
      have hq0 : 0 ≤ q := div_nonneg hr0 hρ_pos.le
      have hq1 : q < 1 := (div_lt_one hρ_pos).mpr (by dsimp only [ρ]; linarith)
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        ((summable_geometric_of_lt_one hq0 hq1).mul_left (max M 0))
      have hn : ‖(d n : ℂ) * (ρ : ℂ) ^ n‖ ≤ max M 0 :=
        (hM (mem_range_self n)).trans (le_max_left _ _)
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hρ0] at hn
      rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr0]
      calc
        ‖d n‖ * r ^ n = (‖d n‖ * ρ ^ n) * q ^ n := by
          have hq_mul : ρ * q = r := mul_div_cancel₀ _ hρ_pos.ne'
          rw [← hq_mul, mul_pow, ← mul_assoc]
        _ ≤ max M 0 * q ^ n := mul_le_mul_of_nonneg_right hn (pow_nonneg hq0 n)
  · simp [d, Complex.norm_real]

private lemma fourier_rpow_norm_sq_eq (s r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    ‖∑' n : ℕ, ((((ascPochhammer ℝ n).eval s / (n ! : ℝ)) * r ^ n : ℝ) : ℂ) *
        Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)‖ ^ 2 =
      (‖1 - (r : ℂ) * circleMap 0 1 t‖ ^ (2 * s))⁻¹ := by
  let d : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval s / (n ! : ℝ)
  have hd_cast : ∀ n : ℕ, (d n : ℂ) = (ascPochhammer ℂ n).eval (s : ℂ) / (n ! : ℂ) := by
    intro n; dsimp only [d]; push_cast; congr 1
    rw [← ascPochhammer_map (algebraMap ℝ ℂ) n, Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp
  have hz_t : ‖(r : ℂ) * circleMap 0 1 t‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleMap_zero, abs_one,
      mul_one]
    exact hr1
  have hseries_t :
      HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval (s : ℂ) / (n ! : ℂ) *
        ((r : ℂ) * circleMap 0 1 t) ^ n) ((1 - (r : ℂ) * circleMap 0 1 t) ^ (-(s : ℂ))) :=
    hasSum_one_sub_cpow_neg (s : ℂ) hz_t
  have hsum_eq :
      (∑' n : ℕ, ((d n * r ^ n : ℝ) : ℂ) * Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) =
      (1 - (r : ℂ) * circleMap 0 1 t) ^ (-(s : ℂ)) := by
    refine (hseries_t.congr_fun fun n ↦ ?_).tsum_eq
    rw [Complex.ofReal_mul, hd_cast]
    have hpow_exp : (circleMap 0 1 t) ^ n = Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
      congr 1; ring
    rw [mul_pow, Complex.ofReal_pow, hpow_exp]; ring
  rw [hsum_eq]
  have h1w_re : 0 < (1 - (r : ℂ) * circleMap 0 1 t).re := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, circleMap, zero_add, Complex.ofReal_one, one_mul,
      Complex.exp_ofReal_mul_I_re]
    nlinarith [Real.cos_le_one t]
  rw [← Complex.ofReal_neg, Complex.norm_cpow_real,
    ← Real.rpow_neg (norm_nonneg _), ← Real.rpow_mul_natCast (norm_nonneg _) (-s) 2]
  congr 1; ring

private lemma integral_exp_sub_mul_I_zero {m n : ℕ} (hmn : m ≠ n) :
    ∫ t in (0 : ℝ)..2 * π,
      Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I) = 0 := by
  have hc_ne : ((m : ℂ) - (n : ℂ)) * Complex.I ≠ 0 := by
    refine mul_ne_zero ?_ Complex.I_ne_zero
    rw [sub_ne_zero]
    exact Nat.cast_injective.ne hmn
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun x : ℝ ↦
        Complex.exp (((m : ℂ) - (n : ℂ)) * (x : ℂ) * Complex.I) /
          (((m : ℂ) - (n : ℂ)) * Complex.I))
        (Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ ((m : ℂ) - (n : ℂ)) * (x : ℂ) * Complex.I)
        (((m : ℂ) - (n : ℂ)) * Complex.I) t := by
      simpa using (((Complex.ofRealCLM.hasDerivAt).const_mul ((m : ℂ) - (n : ℂ))).mul_const
        Complex.I)
    have h2 := ((Complex.hasDerivAt_exp _).comp t h1).div_const (((m : ℂ) - (n : ℂ)) * Complex.I)
    rwa [mul_div_cancel_right₀ _ hc_ne] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hexp2pi :
      Complex.exp (((m : ℂ) - (n : ℂ)) * (2 * (π : ℂ)) * Complex.I) = 1 := by
    have hsplit : ((m : ℂ) - (n : ℂ)) * (2 * (π : ℂ)) * Complex.I =
        (m : ℂ) * (2 * (π : ℂ) * Complex.I) - (n : ℂ) * (2 * (π : ℂ) * Complex.I) := by ring
    rw [hsplit, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, one_pow, div_one]
  push_cast
  simp [hexp2pi]

private lemma parseval_rpow_series_sq (s r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun ζ ↦ (‖1 - (r : ℂ) * ζ‖ ^ (2 * s))⁻¹) 0 1 =
      ∑' n : ℕ, ((ascPochhammer ℝ n).eval s / (n ! : ℝ)) ^ 2 * (r ^ 2) ^ n := by
  let d : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval s / (n ! : ℝ)
  have hd_norm : Summable (fun n : ℕ ↦ ‖d n * r ^ n‖) :=
    summable_pochhammer_div_fact_mul_pow s r hr0 hr1
  let e : ℕ → ℝ → ℂ := fun n t ↦ Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)
  have he_norm : ∀ n t, ‖e n t‖ = 1 := fun n t ↦ by
    dsimp only [e]
    convert Complex.norm_exp_ofReal_mul_I ((n : ℝ) * t) using 2
    push_cast; ring
  let S : ℕ → ℝ → ℂ := fun N t ↦ ∑ n ∈ Finset.range N, ((d n * r ^ n : ℝ) : ℂ) * e n t
  let Sinf : ℝ → ℂ := fun t ↦ ∑' n : ℕ, ((d n * r ^ n : ℝ) : ℂ) * e n t
  have hS_orth : ∀ N : ℕ,
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖S N t‖ ^ 2 =
        ∑ n ∈ Finset.range N, (d n) ^ 2 * (r ^ 2) ^ n := by
    intro N
    have hnormSq : ∀ t : ℝ, (‖S N t‖ ^ 2 : ℂ) =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          ((d m * r ^ m * (d n * r ^ n) : ℝ) : ℂ) *
            Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I) := by
      intro t
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        starRingEnd_apply, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [e]
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((n : ℂ) * (t : ℂ) * Complex.I) =
          -((n : ℂ) * (t : ℂ) * Complex.I) := by simp [mul_comm]
      rw [hconj]
      calc Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) * ((d n * r ^ n : ℝ) : ℂ) *
            (((d m * r ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))
          = ((d m * r ^ m * (d n * r ^ n) : ℝ) : ℂ) *
              (Complex.exp (-((n : ℂ) * (t : ℂ) * Complex.I)) *
                Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) := by push_cast; ring
        _ = ((d m * r ^ m * (d n * r ^ n) : ℝ) : ℂ) *
              Complex.exp (((m : ℂ) - (n : ℂ)) * (t : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 2; ring
    have hint_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ → ℂ),
        (∀ n ∈ s, Continuous (g n)) →
        Continuous (fun t ↦ ∑ n ∈ s, g n t) ∧
          (∫ t in Ioc (0 : ℝ) (2 * π), ∑ n ∈ s, g n t) =
            ∑ n ∈ s, ∫ t in Ioc (0 : ℝ) (2 * π), g n t := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        obtain ⟨hc_s, hi_s⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_insert ha]
          exact (hg a (Finset.mem_insert_self a s)).add hc_s
        · simp_rw [Finset.sum_insert ha]
          rw [integral_add (hg a (Finset.mem_insert_self a s)).integrableOn_Ioc
              hc_s.integrableOn_Ioc, hi_s]
    have hint_c : (∫ t in (0 : ℝ)..2 * π, (‖S N t‖ ^ 2 : ℂ)) =
        ∑ n ∈ Finset.range N, ((2 * π * ((d n) ^ 2 * (r ^ 2) ^ n) : ℝ) : ℂ) := by
      simp_rw [hnormSq, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
      rw [(hint_sum _ _ fun n _ ↦ by fun_prop).2]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [(hint_sum _ _ fun m _ ↦ by fun_prop).2, Finset.sum_eq_single n]
      · simp only [sub_self, zero_mul, Complex.exp_zero, mul_one,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
          intervalIntegral.integral_const, sub_zero, real_smul]
        push_cast; ring
      · intro m _ hmn
        rw [integral_const_mul,
          ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
          integral_exp_sub_mul_I_zero hmn, mul_zero]
      · intro hn'; exact absurd hn hn'
    have hint_r : (∫ t in (0 : ℝ)..2 * π, ‖S N t‖ ^ 2) =
        ∑ n ∈ Finset.range N, 2 * π * ((d n) ^ 2 * (r ^ 2) ^ n) := by
      have hre := congrArg Complex.re hint_c
      simp_rw [← Complex.ofReal_pow] at hre
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
        (Continuous.intervalIntegrable (by fun_prop) _ _), Complex.re_sum] at hre
      simpa only [Complex.reCLM_apply, Complex.ofReal_re] using hre
    rw [hint_r, ← Finset.mul_sum, inv_mul_cancel_left₀ (by positivity)]
  set B : ℝ := ∑' n : ℕ, ‖d n * r ^ n‖
  have hS_tendsto : ∀ t : ℝ, Tendsto (fun N ↦ ‖S N t‖ ^ 2) atTop (𝓝 (‖Sinf t‖ ^ 2)) := by
    intro t
    have hs : Summable (fun n : ℕ ↦ ((d n * r ^ n : ℝ) : ℂ) * e n t) := by
      refine Summable.of_norm (hd_norm.congr fun n ↦ ?_)
      rw [norm_mul ((d n * r ^ n : ℝ) : ℂ), Complex.norm_real, he_norm, mul_one]
    exact ((hs.hasSum.tendsto_sum_nat).norm.pow 2)
  have hS_bound : ∀ N : ℕ, ∀ t ∈ uIoc (0 : ℝ) (2 * π), ‖‖S N t‖ ^ 2‖ ≤ B ^ 2 := by
    intro N t _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖S N t‖ ≤ B := by
      calc ‖S N t‖ ≤ ∑ n ∈ Finset.range N, ‖((d n * r ^ n : ℝ) : ℂ) * e n t‖ := norm_sum_le _ _
        _ = ∑ n ∈ Finset.range N, ‖d n * r ^ n‖ := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [norm_mul ((d n * r ^ n : ℝ) : ℂ), Complex.norm_real, he_norm, mul_one]
        _ ≤ B := hd_norm.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hlim_int : Tendsto (fun N : ℕ ↦ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖S N t‖ ^ 2) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖Sinf t‖ ^ 2)) :=
    (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B ^ 2)
      (Eventually.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun N ↦ Eventually.of_forall fun t ht ↦ hS_bound N t ht)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ ↦ hS_tendsto t)).const_mul _
  have hsum_sq : Summable (fun n : ℕ ↦ (d n) ^ 2 * (r ^ 2) ^ n) := by
    refine Summable.of_norm_bounded_eventually hd_norm ?_
    filter_upwards [hd_norm.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hrew : (d n) ^ 2 * (r ^ 2) ^ n = ‖d n * r ^ n‖ * ‖d n * r ^ n‖ := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0, ← sq_abs, sq, ← pow_mul]
      ring
    rw [Real.norm_of_nonneg (by positivity), hrew]
    exact mul_le_of_le_one_left (norm_nonneg _) hn.le
  have hlim_sum : Tendsto (fun N : ℕ ↦ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..2 * π, ‖S N t‖ ^ 2) atTop
      (𝓝 (∑' n : ℕ, (d n) ^ 2 * (r ^ 2) ^ n)) := by
    simp_rw [hS_orth]
    exact hsum_sq.hasSum.tendsto_sum_nat
  rw [circleAverage_def, smul_eq_mul, ← tendsto_nhds_unique hlim_int hlim_sum]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  dsimp only [Sinf, d, e]
  rw [fourier_rpow_norm_sq_eq s r hr0 hr1 t]

private lemma circleAverage_norm_one_sub_rpow_neg (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    circleAverage (fun ζ ↦ (‖1 - (r : ℂ) * ζ‖ ^ (α + 2))⁻¹) 0 1 =
      ordinaryHypergeometric (α / 2 + 1) (α / 2 + 1) 1 (r ^ 2) := by
  let s : ℝ := α / 2 + 1
  have h2s : 2 * s = α + 2 := by dsimp only [s]; ring
  rw [← h2s, parseval_rpow_series_sq s r hr0 hr1, ordinaryHypergeometric_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [s, ordinaryHypergeometricCoefficient]
  simp only [ascPochhammer_eval_one, smul_eq_mul]
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn_ne]

/-- **Mean value identity for the $\alpha$-Poisson kernel (eq. (3.1), Olofsson 2014 Theorem 3.1)**:
for $\alpha \in \mathbb{R}$ and $r \in [0, 1)$,
$$M_\alpha(r) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(r e^{i\theta})\,d\theta
  = c_\alpha \, {}_2F_1\!\left(-\frac{\alpha}{2}, -\frac{\alpha}{2}; 1; r^2\right).$$ -/
theorem alphaKernelMean_eq_ordinaryHypergeometric (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaKernelMean α r =
      alphaNormConst α * ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2) := by
  have hr2_0 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_1 : r ^ 2 < 1 := by nlinarith
  have h1r2 : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_1
  have heuler := Real.ordinaryHypergeometric_euler_transform (α / 2 + 1) (α / 2 + 1)
    (c := 1) (x := r ^ 2) (fun n ↦ by positivity) (by rwa [abs_of_nonneg hr2_0])
  have harg1 : 1 - (α / 2 + 1) - (α / 2 + 1) = -α - 1 := by ring
  have harg2 : 1 - (α / 2 + 1) = -(α / 2) := by ring
  rw [harg1, harg2] at heuler
  have hcircle_int :
      circleAverage (fun ζ ↦ alphaPoissonKernel α ((r : ℂ) * ζ)) 0 1 =
      (alphaNormConst α * (1 - r ^ 2) ^ (α + 1)) *
        circleAverage (fun ζ ↦ (‖1 - (r : ℂ) * ζ‖ ^ (α + 2))⁻¹) 0 1 := by
    rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul,
      mul_left_comm (alphaNormConst α * (1 - r ^ 2) ^ (α + 1)),
      ← intervalIntegral.integral_const_mul (r := alphaNormConst α * (1 - r ^ 2) ^ (α + 1))]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hnorm_rz : ‖(r : ℂ) * circleMap 0 1 t‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_circleMap_zero, abs_one,
        mul_one]
    simp only [alphaPoissonKernel_def, hnorm_rz, div_eq_mul_inv]
  rw [alphaKernelMean_def, hcircle_int, circleAverage_norm_one_sub_rpow_neg α hr0 hr1, heuler]
  have hpow_cancel : (1 - r ^ 2) ^ (α + 1) * (1 - r ^ 2) ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add h1r2]; simp
  calc
    alphaNormConst α * (1 - r ^ 2) ^ (α + 1) *
        ((1 - r ^ 2) ^ (-α - 1) * ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2))
      = alphaNormConst α * ((1 - r ^ 2) ^ (α + 1) * (1 - r ^ 2) ^ (-α - 1)) *
          ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2) := by ring
    _ = alphaNormConst α * ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1 (r ^ 2) := by
          rw [hpow_cancel, mul_one]

/-- For $\alpha > -1$ and $r \in [0, 1)$, $0 < M_\alpha(r)$. -/
theorem alphaKernelMean_pos {α : ℝ} (hα : -1 < α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < alphaKernelMean α r := by
  rw [alphaKernelMean_eq_ordinaryHypergeometric α hr0 hr1]
  refine mul_pos (alphaNormConst_pos hα) ?_
  rw [ordinaryHypergeometric_eq_tsum]
  have hsumm := (hasSum_ordinaryHypergeometric (-(α / 2)) (-(α / 2)) (1 : ℝ)
    (z := r ^ 2) (by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; nlinarith)).summable
  refine hsumm.tsum_pos (fun n ↦ ?_) 0 (by simp)
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  refine mul_nonneg ?_ (pow_nonneg (sq_nonneg r) n)
  calc 0 ≤ ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-(α / 2))) *
        ((n ! : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (-(α / 2))) := mul_self_nonneg _
    _ = _ := by ring

/-- Limit of $M_\alpha(r)$ as $r \to 1^-$: for $\alpha > -1$, $\lim_{r \to 1^-} M_\alpha(r) = 1$. -/
theorem tendsto_alphaKernelMean_one {α : ℝ} (hα : -1 < α) :
    Tendsto (alphaKernelMean α) (𝓝[<] 1) (nhds 1) := by
  have hlim_2f1 := tendsto_ordinaryHypergeometric_one_of_neg_half hα 0
  simp only [Nat.cast_zero, zero_sub, zero_add] at hlim_2f1
  have hsq_tendsto : Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun r : ℝ ↦ r ^ 2) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact pow_lt_one₀ hr.1.le hr.2 two_ne_zero
  have hcomp := (hlim_2f1.comp hsq_tendsto).const_mul (alphaNormConst α)
  have hGc_ne : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGa_ne : Real.Gamma (α / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have harg : 1 + α / 2 = α / 2 + 1 := by ring
  have hval : alphaNormConst α *
      (Real.Gamma 1 * Real.Gamma (1 + α) /
        (Real.Gamma (1 + α / 2) * Real.Gamma (1 + α / 2))) = 1 := by
    rw [alphaNormConst_def, Real.Gamma_one, harg, one_mul]
    field_simp [hGc_ne, hGa_ne]
    exact div_self (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hval] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact (alphaKernelMean_eq_ordinaryHypergeometric α hr.1.le hr.2).symm

/-- For $\alpha > -1$ and $r \in [0, 1)$, $M_\alpha(r) \le 1$. -/
theorem alphaKernelMean_le_one {α : ℝ} (hα : -1 < α) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    alphaKernelMean α r ≤ 1 := by
  have hmono : MonotoneOn (ordinaryHypergeometric (-(α / 2)) (-(α / 2)) 1) (Ico (0 : ℝ) 1) :=
    ordinaryHypergeometric_monotoneOn_of_mul_nonneg zero_lt_one (by linarith) (by linarith)
      (mul_self_nonneg _)
  have hmono_mean : MonotoneOn (alphaKernelMean α) (Ico (0 : ℝ) 1) := by
    intro x hx y hy hxy
    rw [alphaKernelMean_eq_ordinaryHypergeometric α hx.1 hx.2,
      alphaKernelMean_eq_ordinaryHypergeometric α hy.1 hy.2]
    exact mul_le_mul_of_nonneg_left
      (hmono ⟨sq_nonneg x, by nlinarith [hx.1, hx.2]⟩ ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩
        (sq_le_sq.mpr (by rwa [abs_of_nonneg hx.1, abs_of_nonneg hy.1])))
      (alphaNormConst_pos hα).le
  have hlim := tendsto_alphaKernelMean_one hα
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with s hs
  exact hmono_mean ⟨hr0, hr1⟩ ⟨hr0.trans hs.1.le, hs.2⟩ hs.1.le

/-! ### Differential equation $T_\alpha(K_\alpha) = 0$ and Laplacian formula (eq. (3.7)) -/

/-- Smoothness of $K_\alpha$ on $\mathbb{D}$: $K_\alpha$ is $C^2$ at every $z \in \mathbb{D}$. -/
theorem contDiffAt_alphaPoissonKernel (α : ℝ) {z : ℂ} (hz : z ∈ unitDisk) :
    ContDiffAt ℝ 2 (alphaPoissonKernel α) z := by
  rw [mem_unitDisk_iff] at hz
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z : z ≠ 1 := by
    intro h
    rw [h, norm_one] at hz
    linarith
  have hq1_c2 : ContDiff ℝ 2 (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hf_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (α + 1)) z :=
    ContDiffAt.comp (g := fun t : ℝ ↦ t ^ (α + 1)) (f := fun w : ℂ ↦ 1 - ‖w‖ ^ 2)
      z (Real.contDiffAt_rpow_const_of_ne h1r2.ne') hq1_c2.contDiffAt
  have hq2_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1z.symm))
  have hq2_c2 : ContDiff ℝ 2 (fun w : ℂ ↦ ‖1 - w‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)
  have hg_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ (‖1 - w‖ ^ 2) ^ (-(α / 2 + 1))) z :=
    ContDiffAt.comp (g := fun t : ℝ ↦ t ^ (-(α / 2 + 1))) (f := fun w : ℂ ↦ ‖1 - w‖ ^ 2)
      z (Real.contDiffAt_rpow_const_of_ne hq2_pos.ne') hq2_c2.contDiffAt
  have hrew : alphaPoissonKernel α =
      fun w : ℂ ↦ alphaNormConst α * ((1 - ‖w‖ ^ 2) ^ (α + 1) *
        (‖1 - w‖ ^ 2) ^ (-(α / 2 + 1))) := by
    ext w
    rw [alphaPoissonKernel_def, div_eq_mul_inv, mul_assoc]
    congr 1
    rw [← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast ‖1 - w‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  rw [hrew]
  exact contDiffAt_const.mul (hf_c2.mul hg_c2)

/-- **Laplacian identity for the $\alpha$-Poisson kernel (eq. (3.7))**: for every
$\alpha \in \mathbb{R}$ and $z \in \mathbb{D}$,
$$(1 - \|z\|^2)\Delta K_\alpha(z) =
  \alpha\left(\alpha + 4(\alpha + 1)\frac{\|z\|^2}{1 - \|z\|^2}
    - 2(\alpha + 2)\mathrm{Re}\frac{z}{1 - z}\right) K_\alpha(z).$$ -/
theorem laplacian_alphaPoissonKernel_eq (α : ℝ) {z : ℂ} (hz : z ∈ unitDisk) :
    (1 - ‖z‖ ^ 2) * Laplacian.laplacian (alphaPoissonKernel α) z =
      α * (α + 4 * (α + 1) * (‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)) -
        2 * (α + 2) * (z / (1 - z)).re) * alphaPoissonKernel α z := by
  rw [mem_unitDisk_iff] at hz
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_ne : 1 - z ≠ 0 := by
    intro h
    have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have hq2_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)
  let q₁ : ℂ → ℝ := fun w ↦ 1 - ‖w‖ ^ 2
  let q₂ : ℂ → ℝ := fun w ↦ ‖1 - w‖ ^ 2
  let f : ℂ → ℝ := fun w ↦ (q₁ w) ^ (α + 1)
  let g : ℂ → ℝ := fun w ↦ (q₂ w) ^ (-(α / 2 + 1))
  have hq₁_c2 : ContDiff ℝ 2 q₁ := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hq₂_c2 : ContDiff ℝ 2 q₂ := (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)
  have hf_c2 : ContDiffAt ℝ 2 f z :=
    ContDiffAt.comp (g := fun t : ℝ ↦ t ^ (α + 1)) (f := q₁)
      z (Real.contDiffAt_rpow_const_of_ne h1r2.ne') hq₁_c2.contDiffAt
  have hg_c2 : ContDiffAt ℝ 2 g z :=
    ContDiffAt.comp (g := fun t : ℝ ↦ t ^ (-(α / 2 + 1))) (f := q₂)
      z (Real.contDiffAt_rpow_const_of_ne hq2_pos.ne') hq₂_c2.contDiffAt
  have hK_eq : alphaPoissonKernel α = alphaNormConst α • (fun w ↦ f w * g w) := by
    ext w
    simp only [alphaPoissonKernel_def, Pi.smul_apply, smul_eq_mul, f, g, q₁, q₂, div_eq_mul_inv,
      mul_assoc]
    congr 1
    rw [← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast ‖1 - w‖ 2,
      ← Real.rpow_mul (norm_nonneg _)]
    congr 2; push_cast; ring
  have hq₁_fderiv : ∀ v : ℂ, fderiv ℝ q₁ z v = -2 * ⟪z, v⟫_ℝ := by
    intro v
    have hd : HasFDerivAt q₁ ((0 : ℂ →L[ℝ] ℝ) - (2 • innerSL ℝ z)) z :=
      (hasFDerivAt_const (1 : ℝ) z).sub (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rw [hd.fderiv]; simp [innerSL_apply_apply]; ring
  have hq₂_fderiv : ∀ v : ℂ, fderiv ℝ q₂ z v = 2 * ⟪z - 1, v⟫_ℝ := by
    intro v
    have hsub : HasFDerivAt (fun w : ℂ ↦ 1 - w) ((0 : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.id ℝ ℂ) z :=
      (hasFDerivAt_const (1 : ℂ) z).sub (hasFDerivAt_id z)
    have hd : HasFDerivAt q₂
        ((2 • innerSL ℝ (1 - z)).comp ((0 : ℂ →L[ℝ] ℂ) - ContinuousLinearMap.id ℝ ℂ)) z :=
      (hasStrictFDerivAt_norm_sq (1 - z)).hasFDerivAt.comp z hsub
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
      ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, ← neg_sub z 1,
      inner_neg_left, inner_neg_right, neg_neg]
    ring
  have hq₁_lap : Laplacian.laplacian q₁ z = -4 := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      ((hq₁_c2.contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero)]
    have hdir (v : ℂ) : (fun w ↦ fderiv ℝ q₁ w v) =
        (((-2 : ℝ) • (innerSL ℝ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ)).flip v) := by
      ext w
      have hd : HasFDerivAt q₁ ((0 : ℂ →L[ℝ] ℝ) - (2 • innerSL ℝ w)) w :=
        (hasFDerivAt_const (1 : ℝ) w).sub (hasStrictFDerivAt_norm_sq w).hasFDerivAt
      rw [hd.fderiv]
      simp [innerSL_apply_apply]
      ring
    rw [hdir 1, hdir Complex.I, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    simp [innerSL_apply_apply]
    norm_num
  have hq₂_lap : Laplacian.laplacian q₂ z = 4 := by
    have hshift : q₂ = fun w : ℂ ↦ ‖w + (-1 : ℂ)‖ ^ 2 := by
      ext w; dsimp only [q₂]; rw [norm_sub_rev, sub_eq_add_neg]
    rw [hshift, TauCeti.laplacian_comp_add_right (fun w : ℂ ↦ ‖w‖ ^ 2) (-1)]
    dsimp only
    rw [TauCeti.laplacian_norm_sq, Module.finrank_eq_card_basis Complex.basisOneI]
    simp
    norm_num
  have hF_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (α + 1)) (q₁ z) :=
    Real.contDiffAt_rpow_const_of_ne h1r2.ne'
  have hG_c2 : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ (-(α / 2 + 1))) (q₂ z) :=
    Real.contDiffAt_rpow_const_of_ne hq2_pos.ne'
  have hF_d1 : deriv (fun t : ℝ ↦ t ^ (α + 1)) (q₁ z) = (α + 1) * (q₁ z) ^ α := by
    dsimp only [q₁]
    rw [(Real.hasDerivAt_rpow_const (Or.inl h1r2.ne')).deriv]
    congr 2; ring
  have hF_d2 : deriv (deriv (fun t : ℝ ↦ t ^ (α + 1))) (q₁ z) =
      (α + 1) * α * (q₁ z) ^ (α - 1) := by
    have hev : deriv (fun t : ℝ ↦ t ^ (α + 1)) =ᶠ[𝓝 (q₁ z)]
        fun t : ℝ ↦ (α + 1) * t ^ α := by
      filter_upwards [eventually_ne_nhds h1r2.ne'] with t ht
      rw [(Real.hasDerivAt_rpow_const (Or.inl ht)).deriv]
      congr 2; ring
    dsimp only [q₁] at hev ⊢
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (Or.inl h1r2.ne')).const_mul (α + 1))).deriv]
    ring
  have hG_d1 : deriv (fun t : ℝ ↦ t ^ (-(α / 2 + 1))) (q₂ z) =
      -(α / 2 + 1) * (q₂ z) ^ (-(α / 2 + 2)) := by
    dsimp only [q₂]
    rw [(Real.hasDerivAt_rpow_const (Or.inl hq2_pos.ne')).deriv]
    congr 2; ring
  have hG_d2 : deriv (deriv (fun t : ℝ ↦ t ^ (-(α / 2 + 1)))) (q₂ z) =
      (α / 2 + 1) * (α / 2 + 2) * (q₂ z) ^ (-(α / 2 + 3)) := by
    have hev : deriv (fun t : ℝ ↦ t ^ (-(α / 2 + 1))) =ᶠ[𝓝 (q₂ z)]
        fun t : ℝ ↦ -(α / 2 + 1) * t ^ (-(α / 2 + 2)) := by
      filter_upwards [eventually_ne_nhds hq2_pos.ne'] with t ht
      rw [(Real.hasDerivAt_rpow_const (Or.inl ht)).deriv]
      congr 2; ring
    dsimp only [q₂] at hev ⊢
    rw [hev.deriv_eq,
      (((Real.hasDerivAt_rpow_const (Or.inl hq2_pos.ne')).const_mul (-(α / 2 + 1)))).deriv]
    have hexp : -(α / 2 + 2) - 1 = -(α / 2 + 3) := by ring
    rw [hexp]
    ring
  have hgrad_q1 : ‖∇ q₁ z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
    have hgrad_eq : ∇ q₁ z = (-2 : ℝ) • z := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hq₁_fderiv, inner_smul_left]
      simp
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs]
    nlinarith [sq_abs (-2 : ℝ)]
  have hgrad_q2 : ‖∇ q₂ z‖ ^ 2 = 4 * q₂ z := by
    have hgrad_eq : ∇ q₂ z = (2 : ℝ) • (z - 1) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, hq₂_fderiv, inner_smul_left]
      simp
    rw [hgrad_eq, norm_smul, Real.norm_eq_abs]
    dsimp only [q₂]
    rw [norm_sub_rev]
    nlinarith [sq_abs (2 : ℝ)]
  have hf_lap : Laplacian.laplacian f z =
      4 * (α + 1) * (α * ‖z‖ ^ 2 - q₁ z) * (q₁ z) ^ (α - 1) := by
    have hcomp : f = (fun t : ℝ ↦ t ^ (α + 1)) ∘ q₁ := rfl
    rw [hcomp, hF_c2.laplacian_comp hq₁_c2.contDiffAt, hF_d2, hgrad_q1, hF_d1, hq₁_lap]
    have hpow_split : (q₁ z) ^ α = (q₁ z) ^ (α - 1) * q₁ z := by
      conv_lhs => rw [show α = (α - 1) + 1 by ring]
      rw [Real.rpow_add h1r2, Real.rpow_one]
    rw [hpow_split]; ring
  have hg_lap : Laplacian.laplacian g z =
      (α + 2) ^ 2 * (q₂ z) ^ (-(α / 2 + 2)) := by
    have hcomp : g = (fun t : ℝ ↦ t ^ (-(α / 2 + 1))) ∘ q₂ := rfl
    rw [hcomp, hG_c2.laplacian_comp hq₂_c2.contDiffAt, hG_d2, hgrad_q2, hG_d1, hq₂_lap]
    have hpow_split : (q₂ z) ^ (-(α / 2 + 3)) * q₂ z = (q₂ z) ^ (-(α / 2 + 2)) := by
      conv_rhs => rw [show -(α / 2 + 2) = -(α / 2 + 3) + 1 by ring]
      rw [Real.rpow_add hq2_pos, Real.rpow_one]
    calc
      (α / 2 + 1) * (α / 2 + 2) * (q₂ z) ^ (-(α / 2 + 3)) * (4 * q₂ z) +
          -(α / 2 + 1) * (q₂ z) ^ (-(α / 2 + 2)) * 4
        = 4 * (α / 2 + 1) * (α / 2 + 2) * ((q₂ z) ^ (-(α / 2 + 3)) * q₂ z) -
            4 * (α / 2 + 1) * (q₂ z) ^ (-(α / 2 + 2)) := by ring
      _ = 4 * (α / 2 + 1) * (α / 2 + 2) * (q₂ z) ^ (-(α / 2 + 2)) -
            4 * (α / 2 + 1) * (q₂ z) ^ (-(α / 2 + 2)) := by rw [hpow_split]
      _ = (α + 2) ^ 2 * (q₂ z) ^ (-(α / 2 + 2)) := by ring
  have hf_fd : ∀ v : ℂ, fderiv ℝ f z v =
      -2 * (α + 1) * (q₁ z) ^ α * ⟪z, v⟫_ℝ := by
    intro v
    have hcomp : f = (fun t : ℝ ↦ t ^ (α + 1)) ∘ q₁ := rfl
    rw [hcomp, fderiv_comp z (hF_c2.differentiableAt (by norm_num))
      (hq₁_c2.contDiffAt.differentiableAt two_ne_zero), ContinuousLinearMap.comp_apply,
      fderiv_eq_smul_deriv, smul_eq_mul, hF_d1, hq₁_fderiv]
    ring
  have hg_fd : ∀ v : ℂ, fderiv ℝ g z v =
      -(α + 2) * (q₂ z) ^ (-(α / 2 + 2)) * ⟪z - 1, v⟫_ℝ := by
    intro v
    have hcomp : g = (fun t : ℝ ↦ t ^ (-(α / 2 + 1))) ∘ q₂ := rfl
    rw [hcomp, fderiv_comp z (hG_c2.differentiableAt (by norm_num))
      (hq₂_c2.contDiffAt.differentiableAt two_ne_zero), ContinuousLinearMap.comp_apply,
      fderiv_eq_smul_deriv, smul_eq_mul, hG_d1, hq₂_fderiv]
    ring
  have hinner_cross :
      ⟪z, (1 : ℂ)⟫_ℝ * ⟪z - 1, (1 : ℂ)⟫_ℝ + ⟪z, Complex.I⟫_ℝ * ⟪z - 1, Complex.I⟫_ℝ =
      ‖z‖ ^ 2 - z.re := by
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im]
    linear_combination hz_sq
  have hre_div : (z / (1 - z)).re = (z.re - ‖z‖ ^ 2) / q₂ z := by
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    dsimp only [q₂]
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    linear_combination -‖1 - z‖⁻¹ ^ 2 * hz_sq
  -- Assemble `(1 - ‖z‖^2) * Δ K_α(z)`
  rw [hK_eq, InnerProductSpace.laplacian_smul (alphaNormConst α) (hf_c2.mul hg_c2), smul_eq_mul,
    hf_c2.laplacian_fun_mul_complex hg_c2, hf_lap, hg_lap, hf_fd 1, hf_fd Complex.I,
    hg_fd 1, hg_fd Complex.I, hre_div]
  have hq1_pow : q₁ z * ((q₁ z) ^ (α - 1)) = (q₁ z) ^ α := by
    conv_rhs => rw [show α = (α - 1) + 1 by ring]
    rw [Real.rpow_add h1r2, Real.rpow_one, mul_comm]
  have hq1_pow2 : (q₁ z) ^ (α + 1) = (q₁ z) ^ α * q₁ z := by
    rw [Real.rpow_add h1r2, Real.rpow_one]
  have hq2_pow : (q₂ z) ^ (-(α / 2 + 1)) = (q₂ z) ^ (-(α / 2 + 2)) * q₂ z := by
    conv_lhs => rw [show -(α / 2 + 1) = -(α / 2 + 2) + 1 by ring]
    rw [Real.rpow_add hq2_pos, Real.rpow_one]
  have hq2_ne : q₂ z ≠ 0 := hq2_pos.ne'
  have h1r2_ne : q₁ z ≠ 0 := h1r2.ne'
  dsimp only [f, g]
  rw [hq1_pow2, hq2_pow]
  have hcross_alg :
      2 * (-2 * (α + 1) * (q₁ z) ^ α * ⟪z, (1 : ℂ)⟫_ℝ *
          (-(α + 2) * (q₂ z) ^ (-(α / 2 + 2)) * ⟪z - 1, (1 : ℂ)⟫_ℝ) +
        -2 * (α + 1) * (q₁ z) ^ α * ⟪z, Complex.I⟫_ℝ *
          (-(α + 2) * (q₂ z) ^ (-(α / 2 + 2)) * ⟪z - 1, Complex.I⟫_ℝ)) =
      4 * (α + 1) * (α + 2) * (q₁ z) ^ α * (q₂ z) ^ (-(α / 2 + 2)) * (‖z‖ ^ 2 - z.re) := by
    linear_combination
      4 * (α + 1) * (α + 2) * (q₁ z) ^ α * (q₂ z) ^ (-(α / 2 + 2)) * hinner_cross
  rw [hcross_alg]
  change q₁ z * (alphaNormConst α * _) = _
  simp only [Pi.smul_apply, smul_eq_mul, hq1_pow2, hq2_pow]
  dsimp only [q₁, q₂] at hq1_pow ⊢
  set P : ℝ := (‖1 - z‖ ^ 2) ^ (-(α / 2 + 2))
  set Q : ℝ := (1 - ‖z‖ ^ 2) ^ α
  set R : ℝ := (1 - ‖z‖ ^ 2) ^ (α - 1)
  have hq2_expand : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linear_combination hz_sq
  field_simp [hq2_ne, h1r2_ne]
  rw [hq2_expand]
  linear_combination
    4 * (α + 1) * alphaNormConst α * P * (1 - 2 * z.re + ‖z‖ ^ 2) *
      (α * ‖z‖ ^ 2 - (1 - ‖z‖ ^ 2)) * hq1_pow

/-- **The $\alpha$-Poisson kernel solves $T_\alpha(K_\alpha) = 0$ on $\mathbb{D}$**: for all
$\alpha \in \mathbb{R}$ and $z \in \mathbb{D}$,
`alphaOperatorReal α (alphaPoissonKernel α) z = 0`. -/
theorem alphaOperatorReal_alphaPoissonKernel_eq_zero (α : ℝ) {z : ℂ} (hz : z ∈ unitDisk) :
    alphaOperatorReal α (alphaPoissonKernel α) z = 0 := by
  rw [alphaOperatorReal_eq_zero_iff α (alphaPoissonKernel α) hz,
    laplacian_alphaPoissonKernel_eq α hz]
  rw [mem_unitDisk_iff] at hz
  have h1r2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1z_ne : 1 - z ≠ 0 := by
    intro h
    have : ‖z‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
    linarith
  have hq2_pos : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1z_ne)
  have hz_sq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hq2_expand : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    linear_combination hz_sq
  have hre_div : (z / (1 - z)).re = (z.re - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    linear_combination -‖1 - z‖⁻¹ ^ 2 * hz_sq
  -- Radial derivative via the ray `t ↦ t • z` at `t = 1`
  have hK_fd : fderiv ℝ (alphaPoissonKernel α) z z =
      (-2 * (α + 1) * (‖z‖ ^ 2 / (1 - ‖z‖ ^ 2)) +
        (α + 2) * (z.re - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) *
      alphaPoissonKernel α z := by
    let p₁ : ℝ → ℝ := fun t ↦ 1 - t ^ 2 * ‖z‖ ^ 2
    let p₂ : ℝ → ℝ := fun t ↦ 1 - 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2
    have hp₁_val : p₁ 1 = 1 - ‖z‖ ^ 2 := by simp [p₁]
    have hp₂_val : p₂ 1 = ‖1 - z‖ ^ 2 := by dsimp only [p₂]; rw [hq2_expand]; ring
    have hp₁_hd : HasDerivAt p₁ (-2 * ‖z‖ ^ 2) 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t ^ 2 * ‖z‖ ^ 2)
          (0 - ((2 : ℕ) : ℝ) * (1 : ℝ) ^ (2 - 1) * ‖z‖ ^ 2) 1 :=
        (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _)
      convert h1 using 1; ring
    have hp₂_hd : HasDerivAt p₂ (2 * (‖z‖ ^ 2 - z.re)) 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - 2 * t * z.re + t ^ 2 * ‖z‖ ^ 2)
          (0 - 2 * 1 * z.re + ((2 : ℕ) : ℝ) * (1 : ℝ) ^ (2 - 1) * ‖z‖ ^ 2) 1 :=
        ((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub
          (((hasDerivAt_id (1 : ℝ)).const_mul 2).mul_const _)).add
          ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _)
      convert h1 using 1; ring
    have hcomp_eq : (fun t : ℝ ↦ alphaPoissonKernel α (t • z)) =
        fun t : ℝ ↦ alphaNormConst α * ((p₁ t) ^ (α + 1) * (p₂ t) ^ (-(α / 2 + 1))) := by
      ext t
      have hn1 : 1 - ‖t • z‖ ^ 2 = p₁ t := by
        dsimp only [p₁]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hn2 : ‖1 - t • z‖ ^ 2 = p₂ t := by
        dsimp only [p₂]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.real_smul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
        linear_combination t ^ 2 * hz_sq
      rw [alphaPoissonKernel_def, div_eq_mul_inv, mul_assoc, hn1, ← Real.rpow_neg (norm_nonneg _),
        ← hn2]
      congr 1
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 2; push_cast; ring
    have hray_hd : HasDerivAt (fun t : ℝ ↦ alphaPoissonKernel α (t • z))
        (alphaNormConst α *
          (((α + 1) * (p₁ 1) ^ ((α + 1) - 1) * (-2 * ‖z‖ ^ 2)) * (p₂ 1) ^ (-(α / 2 + 1)) +
            (p₁ 1) ^ (α + 1) *
              (-(α / 2 + 1) * (p₂ 1) ^ (-(α / 2 + 1) - 1) * (2 * (‖z‖ ^ 2 - z.re))))) 1 := by
      rw [hcomp_eq]
      convert ((hp₁_hd.rpow_const (Or.inl (hp₁_val ▸ h1r2.ne'))).mul
        (hp₂_hd.rpow_const (Or.inl (hp₂_val ▸ hq2_pos.ne')))).const_mul (alphaNormConst α) using 1
      ring
    have hray_fderiv : HasDerivAt (fun t : ℝ ↦ alphaPoissonKernel α (t • z))
        (fderiv ℝ (alphaPoissonKernel α) z z) 1 := by
      have hline : HasDerivAt (fun t : ℝ ↦ t • z) z (1 : ℝ) := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
      have hK_diff : HasFDerivAt (alphaPoissonKernel α)
          (fderiv ℝ (alphaPoissonKernel α) ((1 : ℝ) • z)) ((1 : ℝ) • z) := by
        simpa using ((contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hz)).differentiableAt
          two_ne_zero).hasFDerivAt
      change HasDerivAt (alphaPoissonKernel α ∘ fun t : ℝ ↦ t • z) _ 1
      simpa using hK_diff.comp_hasDerivAt (1 : ℝ) hline
    rw [hray_fderiv.unique hray_hd, hp₁_val, hp₂_val]
    have hK_val : alphaPoissonKernel α z =
        alphaNormConst α * ((1 - ‖z‖ ^ 2) ^ (α + 1) * (‖1 - z‖ ^ 2) ^ (-(α / 2 + 1))) := by
      have hp_eq : (‖1 - z‖ ^ (α + 2))⁻¹ = (‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) := by
        rw [← Real.rpow_neg (norm_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 2; push_cast; ring
      rw [alphaPoissonKernel_def, div_eq_mul_inv, mul_assoc, hp_eq]
    have hp1_split : (1 - ‖z‖ ^ 2) ^ (α + 1) = (1 - ‖z‖ ^ 2) ^ ((α + 1) - 1) * (1 - ‖z‖ ^ 2) := by
      conv_lhs => rw [show α + 1 = ((α + 1) - 1) + 1 by ring]
      rw [Real.rpow_add h1r2, Real.rpow_one]
    have hp2_split : (‖1 - z‖ ^ 2) ^ (-(α / 2 + 1)) =
        (‖1 - z‖ ^ 2) ^ (-(α / 2 + 1) - 1) * ‖1 - z‖ ^ 2 := by
      conv_lhs => rw [show -(α / 2 + 1) = (-(α / 2 + 1) - 1) + 1 by ring]
      rw [Real.rpow_add hq2_pos, Real.rpow_one]
    rw [hK_val, hp1_split, hp2_split]
    have h1r2_ne : 1 - ‖z‖ ^ 2 ≠ 0 := h1r2.ne'
    have hq2_ne : ‖1 - z‖ ^ 2 ≠ 0 := hq2_pos.ne'
    field_simp [h1r2_ne, hq2_ne]; ring
  rw [hK_fd, hre_div, hq2_expand]
  have h1r2_ne : 1 - ‖z‖ ^ 2 ≠ 0 := h1r2.ne'
  have hq2_ne : 1 - 2 * z.re + ‖z‖ ^ 2 ≠ 0 := hq2_expand ▸ hq2_pos.ne'
  field_simp [h1r2_ne, hq2_ne]; ring

/-- Rotational invariance of $T_\alpha$: for every $\zeta \in \mathbb{T}$ and $z \in \mathbb{D}$,
$w \mapsto K_\alpha(w \bar{\zeta})$ satisfies
`alphaOperatorReal α (fun w ↦ alphaPoissonKernel α (w * star ζ)) z = 0`. -/
theorem alphaOperatorReal_alphaPoissonKernel_mul_star_eq_zero (α : ℝ) {ζ : ℂ}
    (hζ : ζ ∈ unitCircle) {z : ℂ} (hz : z ∈ unitDisk) :
    alphaOperatorReal α (fun w ↦ alphaPoissonKernel α (w * star ζ)) z = 0 := by
  have hzζ : z * star ζ ∈ unitDisk := by
    rw [mem_unitDisk_iff, norm_mul_star_of_mem_unitCircle z hζ]
    exact mem_unitDisk_iff.mp hz
  have h0 := alphaOperatorReal_alphaPoissonKernel_eq_zero α hzζ
  rw [alphaOperatorReal_def] at h0 ⊢
  rw [norm_mul_star_of_mem_unitCircle z hζ] at h0
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w ↦ w * star ζ
      invFun := fun w ↦ w * ζ
      left_inv := fun w ↦ by
        have hζ1 : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
        have hmul : star ζ * ζ = 1 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]
          norm_num
        dsimp only
        rw [mul_assoc, hmul, mul_one]
      right_inv := fun w ↦ by
        have hζ1 : ‖ζ‖ = 1 := mem_unitCircle_iff.mp hζ
        have hmul : ζ * star ζ = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ1]
          norm_num
        dsimp only
        rw [mul_assoc, hmul, mul_one]
      map_add' := fun w₁ w₂ ↦ add_mul w₁ w₂ (star ζ)
      map_smul' := fun r w ↦ by simp [mul_assoc]
      norm_map' := fun w ↦ norm_mul_star_of_mem_unitCircle w hζ }
  have hfd : fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star ζ)) z z =
      fderiv ℝ (alphaPoissonKernel α) (z * star ζ) (z * star ζ) := by
    change fderiv ℝ (alphaPoissonKernel α ∘ rot.toContinuousLinearEquiv) z z = _
    rw [fderiv_comp z ((contDiffAt_alphaPoissonKernel α hzζ).differentiableAt two_ne_zero)
      rot.toContinuousLinearEquiv.differentiableAt, ContinuousLinearEquiv.fderiv]
    simp [rot]
  have hlap : Laplacian.laplacian (fun w ↦ alphaPoissonKernel α (w * star ζ)) z =
      Laplacian.laplacian (alphaPoissonKernel α) (z * star ζ) :=
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right rot (alphaPoissonKernel α)) z
  rw [hfd, hlap]
  exact h0

private def mulRightCLM (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).flip ζ

private def alphaKernelD1 (α : ℝ) (p : ℂ × ℂ) : ℂ →L[ℝ] ℝ :=
  (fderiv ℝ (alphaPoissonKernel α) (p.1 * star p.2)).comp (mulRightCLM (star p.2))

private def alphaKernelD2 (α : ℝ) (p : ℂ × ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (mulRightCLM (star p.2))).comp
    ((fderiv ℝ (fderiv ℝ (alphaPoissonKernel α)) (p.1 * star p.2)).comp
      (mulRightCLM (star p.2)))

/-! ### $\alpha$-harmonicity of $P_\alpha[f]$ on $\mathbb{D}$ -/

private lemma alphaPoissonKernel_smooth_on_ball (α : ℝ) {r : ℝ} (hr1 : r < 1) :
    ∃ C0 C1 C2 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧
      (∀ w ∈ closedBall (0 : ℂ) r,
        Continuous (fun t : ℝ ↦ alphaPoissonKernel α (w * star (circleMap 0 1 t))) ∧
        Continuous (fun t : ℝ ↦
          fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) w) ∧
        Continuous (fun t : ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) w)) ∧
      (∀ t : ℝ, ContinuousOn (fun w : ℂ ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) w)
        (closedBall (0 : ℂ) r)) ∧
      (∀ w ∈ closedBall (0 : ℂ) r, ∀ ζ ∈ sphere (0 : ℂ) 1,
        |alphaPoissonKernel α (w * star ζ)| ≤ C0 ∧
        ‖fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star ζ)) w‖ ≤ C1 ∧
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star ζ))) w‖ ≤ C2) := by
  let S : Set (ℂ × ℂ) := closedBall (0 : ℂ) r ×ˢ sphere (0 : ℂ) 1
  have hS : IsCompact S := (isCompact_closedBall 0 r).prod (isCompact_sphere 0 1)
  have hPhi_c2 : ContDiffOn ℝ 2 (fun p : ℂ × ℂ ↦ alphaPoissonKernel α (p.1 * star p.2)) S := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := by simpa using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hp.2
    have hnorm : ‖p.1 * star p.2‖ < 1 := by
      rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
    have hK_c2 := contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hnorm)
    have hmul_c2 : ContDiff ℝ 2 (fun q : ℂ × ℂ ↦ q.1 * star q.2) :=
      contDiff_fst.mul (Complex.conjCLE.contDiff.comp contDiff_snd)
    exact (hK_c2.comp p hmul_c2.contDiffAt).contDiffWithinAt
  obtain ⟨C0, hC0⟩ := hS.exists_bound_of_continuousOn hPhi_c2.continuousOn
  have hD1_eq : ∀ p ∈ S,
      fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star p.2)) p.1 = alphaKernelD1 α p := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := by simpa using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hp.2
    have hnorm : ‖p.1 * star p.2‖ < 1 := by
      rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
    have hK_diff := (contDiffAt_alphaPoissonKernel α
      (mem_unitDisk_iff.mpr hnorm)).differentiableAt two_ne_zero
    change fderiv ℝ (alphaPoissonKernel α ∘ mulRightCLM (star p.2)) p.1 = alphaKernelD1 α p
    rw [fderiv_comp p.1 hK_diff (mulRightCLM (star p.2)).differentiableAt,
      ContinuousLinearMap.fderiv]; rfl
  have hD1_cont : ContinuousOn (alphaKernelD1 α) S := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := by simpa using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hp.2
    have hnorm : ‖p.1 * star p.2‖ < 1 := by
      rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
    have hK_c2 := contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hnorm)
    have hKd1_cont : ContinuousAt (fderiv ℝ (alphaPoissonKernel α)) (p.1 * star p.2) :=
      (hK_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousAt
    have hmul_cont : Continuous (fun q : ℂ × ℂ ↦ q.1 * star q.2) := by fun_prop
    have h1 : ContinuousAt (fun q : ℂ × ℂ ↦ fderiv ℝ (alphaPoissonKernel α) (q.1 * star q.2)) p :=
      ContinuousAt.comp (g := fderiv ℝ (alphaPoissonKernel α))
        (f := fun q : ℂ × ℂ ↦ q.1 * star q.2) hKd1_cont (hmul_cont.continuousAt (x := p))
    have h2 : Continuous (fun q : ℂ × ℂ ↦ mulRightCLM (star q.2)) :=
      (ContinuousLinearMap.mul ℝ ℂ).flip.continuous.comp
        (Complex.conjCLE.continuous.comp continuous_snd)
    exact (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).continuous₂.continuousAt.comp₂
      h1 (h2.continuousAt (x := p)) |>.continuousWithinAt
  obtain ⟨C1, hC1⟩ := hS.exists_bound_of_continuousOn hD1_cont
  have hD2_eq : ∀ p ∈ S,
      fderiv ℝ (fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star p.2))) p.1 =
        alphaKernelD2 α p := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := by simpa using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hp.2
    have hnorm : ‖p.1 * star p.2‖ < 1 := by
      rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
    have hK_c2 := contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hnorm)
    have hK_d2 : DifferentiableAt ℝ (fderiv ℝ (alphaPoissonKernel α)) (p.1 * star p.2) :=
      (hK_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hev : fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star p.2)) =ᶠ[𝓝 p.1]
        fun w ↦ ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (mulRightCLM (star p.2)))
          (fderiv ℝ (alphaPoissonKernel α) (w * star p.2)) := by
      filter_upwards [closedBall_mem_nhds_of_mem (by
        rw [Metric.mem_ball, dist_zero_right]; linarith : p.1 ∈ ball 0 ((r + 1) / 2))] with w hw
      have hw_norm : ‖w * star p.2‖ < 1 := by
        have hw1 : ‖w‖ ≤ (r + 1) / 2 := by simpa using hw
        rw [norm_mul, norm_star, hp2, mul_one]; linarith
      have hw_diff := (contDiffAt_alphaPoissonKernel α
        (mem_unitDisk_iff.mpr hw_norm)).differentiableAt two_ne_zero
      change fderiv ℝ (alphaPoissonKernel α ∘ mulRightCLM (star p.2)) w = _
      rw [fderiv_comp w hw_diff (mulRightCLM (star p.2)).differentiableAt,
        ContinuousLinearMap.fderiv]; rfl
    rw [hev.fderiv_eq]
    let L0 := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (mulRightCLM (star p.2))
    have hcomp2 : (fun w ↦ L0 (fderiv ℝ (alphaPoissonKernel α) (w * star p.2))) =
        L0 ∘ (fderiv ℝ (alphaPoissonKernel α) ∘ mulRightCLM (star p.2)) := rfl
    rw [hcomp2, fderiv_comp p.1 L0.differentiableAt
      (hK_d2.comp p.1 (mulRightCLM (star p.2)).differentiableAt),
      L0.fderiv, fderiv_comp p.1 hK_d2 (mulRightCLM (star p.2)).differentiableAt,
      ContinuousLinearMap.fderiv]; rfl
  have hD2_cont : ContinuousOn (alphaKernelD2 α) S := by
    intro p hp
    have hp1 : ‖p.1‖ ≤ r := by simpa using hp.1
    have hp2 : ‖p.2‖ = 1 := by simpa using hp.2
    have hnorm : ‖p.1 * star p.2‖ < 1 := by
      rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
    have hK_c2 := contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hnorm)
    have hKd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (alphaPoissonKernel α))) (p.1 * star p.2) :=
      ((hK_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    have hmul_cont : Continuous (fun q : ℂ × ℂ ↦ q.1 * star q.2) := by fun_prop
    have h1 : ContinuousAt (fun q : ℂ × ℂ ↦
        fderiv ℝ (fderiv ℝ (alphaPoissonKernel α)) (q.1 * star q.2)) p :=
      ContinuousAt.comp (g := fderiv ℝ (fderiv ℝ (alphaPoissonKernel α)))
        (f := fun q : ℂ × ℂ ↦ q.1 * star q.2) hKd2_cont (hmul_cont.continuousAt (x := p))
    have h2 : Continuous (fun q : ℂ × ℂ ↦ mulRightCLM (star q.2)) :=
      (ContinuousLinearMap.mul ℝ ℂ).flip.continuous.comp
        (Complex.conjCLE.continuous.comp continuous_snd)
    have h3 : ContinuousAt (fun q : ℂ × ℂ ↦
        (fderiv ℝ (fderiv ℝ (alphaPoissonKernel α)) (q.1 * star q.2)).comp
          (mulRightCLM (star q.2))) p :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℝ)).continuous₂.continuousAt.comp₂
        h1 (h2.continuousAt (x := p))
    have h4 : Continuous (fun q : ℂ × ℂ ↦
        (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (mulRightCLM (star q.2))) :=
      ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip.continuous).comp h2
    exact (ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℝ) (ℂ →L[ℝ] ℝ)).continuous₂.continuousAt.comp₂
      (h4.continuousAt (x := p)) h3 |>.continuousWithinAt
  obtain ⟨C2, hC2⟩ := hS.exists_bound_of_continuousOn hD2_cont
  refine ⟨max C0 0, max C1 0, max C2 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    ?_, ?_, ?_⟩
  · intro w hw
    have hmap : MapsTo (fun t : ℝ ↦ (w, circleMap 0 1 t)) univ S :=
      fun t _ ↦ ⟨hw, circleMap_mem_sphere 0 zero_le_one t⟩
    have hpair : Continuous (fun t : ℝ ↦ (w, circleMap 0 1 t)) :=
      continuous_const.prodMk (continuous_circleMap 0 1)
    refine ⟨?_, ?_, ?_⟩
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have ht_mem := hmap (mem_univ t)
      have hp1 : ‖w‖ ≤ r := by simpa using ht_mem.1
      have hp2 : ‖circleMap 0 1 t‖ = 1 := by simp
      have hnorm : ‖w * star (circleMap 0 1 t)‖ < 1 := by
        rw [norm_mul, norm_star, hp2, mul_one]; exact hp1.trans_lt hr1
      have hKc := (contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hnorm)).continuousAt
      have hmc : Continuous (fun s : ℝ ↦ w * star (circleMap 0 1 s)) := by fun_prop
      exact ContinuousAt.comp (g := alphaPoissonKernel α)
        (f := fun s : ℝ ↦ w * star (circleMap 0 1 s)) hKc (hmc.continuousAt (x := t))
    · have hcongr : (fun t : ℝ ↦
          fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) w) =
          alphaKernelD1 α ∘ (fun t : ℝ ↦ (w, circleMap 0 1 t)) :=
        funext fun t ↦ hD1_eq (w, circleMap 0 1 t) (hmap (mem_univ t))
      rw [hcongr]; exact hD1_cont.comp_continuous hpair (fun t ↦ hmap (mem_univ t))
    · have hcongr : (fun t : ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) w) =
          alphaKernelD2 α ∘ (fun t : ℝ ↦ (w, circleMap 0 1 t)) :=
        funext fun t ↦ hD2_eq (w, circleMap 0 1 t) (hmap (mem_univ t))
      rw [hcongr]; exact hD2_cont.comp_continuous hpair (fun t ↦ hmap (mem_univ t))
  · intro t
    have hmap : MapsTo (fun w : ℂ ↦ (w, circleMap 0 1 t)) (closedBall (0 : ℂ) r) S :=
      fun w hw ↦ ⟨hw, circleMap_mem_sphere 0 zero_le_one t⟩
    have hpair : Continuous (fun w : ℂ ↦ (w, circleMap 0 1 t)) :=
      continuous_id.prodMk continuous_const
    have hcongr : EqOn (fun w : ℂ ↦
        fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) w)
        (alphaKernelD2 α ∘ (fun w : ℂ ↦ (w, circleMap 0 1 t))) (closedBall (0 : ℂ) r) :=
      fun w hw ↦ hD2_eq (w, circleMap 0 1 t) (hmap hw)
    exact (hD2_cont.comp hpair.continuousOn hmap).congr hcongr
  · intro w hw ζ hζ
    have hp : (w, ζ) ∈ S := ⟨hw, hζ⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (Real.norm_eq_abs _ ▸ hC0 (w, ζ) hp).trans (le_max_left _ _)
    · rw [hD1_eq (w, ζ) hp]; exact (hC1 (w, ζ) hp).trans (le_max_left _ _)
    · rw [hD2_eq (w, ζ) hp]; exact (hC2 (w, ζ) hp).trans (le_max_left _ _)

/-- **Real-valued $\alpha$-Poisson integrals are $\alpha$-harmonic on $\mathbb{D}$**: for every
$\alpha \in \mathbb{R}$ and every circle-integrable $f : \mathbb{C} \to \mathbb{R}$ on
$\mathbb{T}$, `IsAlphaHarmonicReal α (alphaPoissonIntegralReal α f)`. -/
theorem isAlphaHarmonicReal_alphaPoissonIntegral (α : ℝ) {f : ℂ → ℝ}
    (hf : CircleIntegrable f 0 1) :
    IsAlphaHarmonicReal α (alphaPoissonIntegralReal α f) := by
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ f (circleMap 0 1 t)) volume 0 (2 * π) := hf
  have hsmooth_on_ball : ∀ {r : ℝ}, r < 1 → _ :=
    fun hr1 ↦ alphaPoissonKernel_smooth_on_ball α hr1
  -- Establish `C^2` regularity and derivative formulas on `unitDisk`
  have hpointwise : ∀ z ∈ unitDisk,
      ContDiffAt ℝ 2 (alphaPoissonIntegralReal α f) z ∧
      fderiv ℝ (alphaPoissonIntegralReal α f) z =
        circleAverage (fun ζ ↦ f ζ • fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star ζ)) z) 0 1 ∧
      fderiv ℝ (fderiv ℝ (alphaPoissonIntegralReal α f)) z =
        circleAverage (fun ζ ↦ f ζ •
          fderiv ℝ (fderiv ℝ (fun w ↦ alphaPoissonKernel α (w * star ζ))) z) 0 1 := by
    intro z hz
    rw [mem_unitDisk_iff] at hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hz_ball : z ∈ ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r]; linarith
    have hball_nhds : ∀ w ∈ ball (0 : ℂ) r, ball (0 : ℂ) r ∈ 𝓝 w :=
      fun w hw ↦ Metric.isOpen_ball.mem_nhds hw
    obtain ⟨C0, C1, C2, _, hC1_nn, hC2_nn, hcont_t, hcont_w, hbounds⟩ := hsmooth_on_ball hr1
    have hf_aesm : AEStronglyMeasurable (fun t : ℝ ↦ f (circleMap 0 1 t))
        (volume.restrict (uIoc 0 (2 * π))) := hf_int.def'.aestronglyMeasurable
    -- First Fréchet derivative at every `w ∈ ball 0 r`
    have hfd1_ball : ∀ w ∈ ball (0 : ℂ) r,
        HasFDerivAt (alphaPoissonIntegralReal α f)
          (circleAverage (fun ζ ↦ f ζ •
            fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star ζ)) w) 0 1) w := by
      intro w hw
      have hw_cl : w ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hw
      have hfd1_int :
          HasFDerivAt (fun x : ℂ ↦ ∫ t in (0 : ℝ)..(2 * π),
              alphaPoissonKernel α (x * star (circleMap 0 1 t)) * f (circleMap 0 1 t))
            (∫ t in (0 : ℝ)..(2 * π),
              f (circleMap 0 1 t) •
                fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) w) w := by
        refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (s := ball (0 : ℂ) r)
          (F := fun x t ↦ alphaPoissonKernel α (x * star (circleMap 0 1 t)) * f (circleMap 0 1 t))
          (F' := fun x t ↦ f (circleMap 0 1 t) •
            fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) x)
          (bound := fun t ↦ C1 * ‖f (circleMap 0 1 t)‖)
          (hball_nhds w hw) ?_ ?_ ?_ ?_ (hf_int.norm.const_mul C1) ?_
        · filter_upwards [hball_nhds w hw] with x hx
          exact (hcont_t x (ball_subset_closedBall hx)).1.aestronglyMeasurable.mul hf_aesm
        · exact hf_int.continuousOn_mul (hcont_t w hw_cl).1.continuousOn
        · exact hf_aesm.smul (hcont_t w hw_cl).2.1.aestronglyMeasurable
        · exact Eventually.of_forall fun t _ x hx ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            have hb := (hbounds x (ball_subset_closedBall hx) (circleMap 0 1 t)
              (circleMap_mem_sphere 0 zero_le_one t)).2.1
            calc
              |f (circleMap 0 1 t)| *
                  ‖fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) x‖
                ≤ |f (circleMap 0 1 t)| * C1 :=
                    mul_le_mul_of_nonneg_left hb (abs_nonneg _)
              _ = C1 * ‖f (circleMap 0 1 t)‖ := by rw [mul_comm, Real.norm_eq_abs]
        · exact Eventually.of_forall fun t _ x hx ↦ by
            have hx_norm : ‖x * star (circleMap 0 1 t)‖ < 1 := by
              rw [Metric.mem_ball, dist_zero_right] at hx
              rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
              exact hx.trans hr1
            have hK_diff := (contDiffAt_alphaPoissonKernel α
              (mem_unitDisk_iff.mpr hx_norm)).differentiableAt two_ne_zero
            have h1 : HasFDerivAt (alphaPoissonKernel α ∘ mulRightCLM (star (circleMap 0 1 t)))
                (fderiv ℝ (alphaPoissonKernel α ∘ mulRightCLM (star (circleMap 0 1 t))) x) x :=
              (hK_diff.comp x (mulRightCLM (star (circleMap 0 1 t))).differentiableAt).hasFDerivAt
            exact h1.mul_const (f (circleMap 0 1 t))
      have heq_fun : alphaPoissonIntegralReal α f =
          fun x : ℂ ↦ (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
            alphaPoissonKernel α (x * star (circleMap 0 1 t)) * f (circleMap 0 1 t) := by
        ext x
        simp [alphaPoissonIntegralReal_def, circleAverage_def, smul_eq_mul]
      rw [heq_fun, circleAverage_def]
      exact hfd1_int.const_mul ((2 * π)⁻¹)
    -- Second Fréchet derivative at every `w ∈ ball 0 r`
    have hfd2_ball : ∀ w ∈ ball (0 : ℂ) r,
        HasFDerivAt (fderiv ℝ (alphaPoissonIntegralReal α f))
          (circleAverage (fun ζ ↦ f ζ •
            fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star ζ))) w) 0 1) w := by
      intro w hw
      have hw_cl : w ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hw
      have hev_fd1 : fderiv ℝ (alphaPoissonIntegralReal α f) =ᶠ[𝓝 w]
          fun x : ℂ ↦ (2 * π)⁻¹ • ∫ t in (0 : ℝ)..(2 * π),
            f (circleMap 0 1 t) •
              fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) x := by
        filter_upwards [hball_nhds w hw] with x hx
        rw [(hfd1_ball x hx).fderiv, circleAverage_def]
      rw [hev_fd1.hasFDerivAt_iff]
      have hfd2_int :
          HasFDerivAt (fun x : ℂ ↦ ∫ t in (0 : ℝ)..(2 * π),
              f (circleMap 0 1 t) •
                fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) x)
            (∫ t in (0 : ℝ)..(2 * π),
              f (circleMap 0 1 t) •
                fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) w)
            w := by
        refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
          (s := ball (0 : ℂ) r)
          (F := fun x t ↦ f (circleMap 0 1 t) •
            fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) x)
          (F' := fun x t ↦ f (circleMap 0 1 t) •
            fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) x)
          (bound := fun t ↦ C2 * ‖f (circleMap 0 1 t)‖)
          (hball_nhds w hw) ?_ ?_ ?_ ?_ (hf_int.norm.const_mul C2) ?_
        · filter_upwards [hball_nhds w hw] with x hx
          exact hf_aesm.smul (hcont_t x (ball_subset_closedBall hx)).2.1.aestronglyMeasurable
        · exact hf_int.smul_continuousOn (hcont_t w hw_cl).2.1.continuousOn
        · exact hf_aesm.smul (hcont_t w hw_cl).2.2.aestronglyMeasurable
        · exact Eventually.of_forall fun t _ x hx ↦ by
            have hb := (hbounds x (ball_subset_closedBall hx) (circleMap 0 1 t)
              (circleMap_mem_sphere 0 zero_le_one t)).2.2
            rw [norm_smul, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        · exact Eventually.of_forall fun t _ x hx ↦ by
            have hx_norm : ‖x * star (circleMap 0 1 t)‖ < 1 := by
              rw [Metric.mem_ball, dist_zero_right] at hx
              rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
              exact hx.trans hr1
            have hK_c2 := contDiffAt_alphaPoissonKernel α (mem_unitDisk_iff.mpr hx_norm)
            have hK_d2 : DifferentiableAt ℝ (fderiv ℝ (alphaPoissonKernel α))
                (x * star (circleMap 0 1 t)) :=
              (hK_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
                one_ne_zero
            let M := mulRightCLM (star (circleMap 0 1 t))
            let L0 := (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip M
            have hev_k : fderiv ℝ (alphaPoissonKernel α ∘ M) =ᶠ[𝓝 x]
                L0 ∘ (fderiv ℝ (alphaPoissonKernel α) ∘ M) := by
              filter_upwards [hball_nhds x hx] with y hy
              have hy_norm : ‖y * star (circleMap 0 1 t)‖ < 1 := by
                rw [Metric.mem_ball, dist_zero_right] at hy
                rw [norm_mul, norm_star, norm_circleMap_zero, abs_one, mul_one]
                exact hy.trans hr1
              have hy_diff := (contDiffAt_alphaPoissonKernel α
                (mem_unitDisk_iff.mpr hy_norm)).differentiableAt two_ne_zero
              rw [fderiv_comp y hy_diff M.differentiableAt, ContinuousLinearMap.fderiv]; rfl
            have h1 : HasFDerivAt (fderiv ℝ (alphaPoissonKernel α ∘ M))
                (fderiv ℝ (fderiv ℝ (alphaPoissonKernel α ∘ M)) x) x := by
              refine DifferentiableAt.hasFDerivAt ?_
              rw [hev_k.differentiableAt_iff]
              exact L0.differentiableAt.comp x (hK_d2.comp x M.differentiableAt)
            exact h1.const_smul (f (circleMap 0 1 t))
      rw [circleAverage_def]; exact hfd2_int.const_smul ((2 * π)⁻¹)
    -- Continuity of the second Fréchet derivative on `ball 0 r`
    have hcont_d2 : ∀ w ∈ ball (0 : ℂ) r,
        ContinuousAt (fderiv ℝ (fderiv ℝ (alphaPoissonIntegralReal α f))) w := by
      intro w hw
      have hev_fd2 : fderiv ℝ (fderiv ℝ (alphaPoissonIntegralReal α f)) =ᶠ[𝓝 w]
          fun x : ℂ ↦ (2 * π)⁻¹ • ∫ t in (0 : ℝ)..(2 * π), f (circleMap 0 1 t) •
            fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) x := by
        filter_upwards [hball_nhds w hw] with x hx
        rw [(hfd2_ball x hx).fderiv, circleAverage_def]
      rw [continuousAt_congr hev_fd2]
      refine ContinuousAt.const_smul ?_ ((2 * π)⁻¹)
      refine intervalIntegral.continuousAt_of_dominated_interval
        (bound := fun t ↦ C2 * ‖f (circleMap 0 1 t)‖) ?_ ?_ (hf_int.norm.const_mul C2) ?_
      · filter_upwards [hball_nhds w hw] with x hx
        exact hf_aesm.smul (hcont_t x (ball_subset_closedBall hx)).2.2.aestronglyMeasurable
      · filter_upwards [hball_nhds w hw] with x hx
        refine Eventually.of_forall fun t _ ↦ ?_
        have hb := (hbounds x (ball_subset_closedBall hx) (circleMap 0 1 t)
          (circleMap_mem_sphere 0 zero_le_one t)).2.2
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      · refine Eventually.of_forall fun t _ ↦ ?_
        have hct := (hcont_w t).continuousAt (closedBall_mem_nhds_of_mem hw)
        exact ContinuousAt.const_smul hct (f (circleMap 0 1 t))
    -- Combine into `ContDiffAt ℝ 2` and the two derivative identities
    have hc2 : ContDiffAt ℝ 2 (alphaPoissonIntegralReal α f) z := by
      have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
      rw [h2eq, contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fderiv ℝ (alphaPoissonIntegralReal α f),
        ⟨ball 0 r, hball_nhds z hz_ball, fun x hx ↦ ?_⟩, ?_⟩
      · rw [(hfd1_ball x hx).fderiv]; exact hfd1_ball x hx
      · have h1eq : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
        rw [h1eq, contDiffAt_succ_iff_hasFDerivAt]
        refine ⟨fderiv ℝ (fderiv ℝ (alphaPoissonIntegralReal α f)),
          ⟨ball 0 r, hball_nhds z hz_ball, fun x hx ↦ ?_⟩,
          contDiffAt_zero.mpr ⟨ball 0 r, hball_nhds z hz_ball,
            fun x hx ↦ (hcont_d2 x hx).continuousWithinAt⟩⟩
        rw [(hfd2_ball x hx).fderiv]; exact hfd2_ball x hx
    exact ⟨hc2, (hfd1_ball z hz_ball).fderiv, (hfd2_ball z hz_ball).fderiv⟩
  -- Conclude `IsAlphaHarmonicReal α (alphaPoissonIntegralReal α f)`
  rw [isAlphaHarmonicReal_def]
  refine ⟨fun z hz ↦ (hpointwise z hz).1.contDiffWithinAt, fun z hz ↦ ?_⟩
  obtain ⟨hc2, hfd1, hfd2⟩ := hpointwise z hz
  have hz' := hz
  rw [mem_unitDisk_iff] at hz'
  let r : ℝ := (‖z‖ + 1) / 2
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hz_cl : z ∈ closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [r]; linarith
  obtain ⟨C0, C1, C2, _, _, _, hcont_t, _, _⟩ := hsmooth_on_ball hr1
  have h1_int : IntervalIntegrable
      (fun t : ℝ ↦ f (circleMap 0 1 t) •
        fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z) volume 0 (2 * π) :=
    hf_int.smul_continuousOn (hcont_t z hz_cl).2.1.continuousOn
  have h2_int : IntervalIntegrable
      (fun t : ℝ ↦ f (circleMap 0 1 t) •
        fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) z)
      volume 0 (2 * π) :=
    hf_int.smul_continuousOn (hcont_t z hz_cl).2.2.continuousOn
  -- Evaluate directional derivative `fderiv ℝ u z z` and Laplacian `Δ u z` under the circle average
  have hfd1_z : fderiv ℝ (alphaPoissonIntegralReal α f) z z =
      circleAverage (fun ζ ↦ f ζ *
        fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star ζ)) z z) 0 1 := by
    rw [hfd1, circleAverage_def, circleAverage_def, smul_apply, smul_eq_mul,
      smul_eq_mul, ContinuousLinearMap.intervalIntegral_apply h1_int z]
    simp [smul_eq_mul]
  have hlap_z : Laplacian.laplacian (alphaPoissonIntegralReal α f) z =
      circleAverage (fun ζ ↦ f ζ *
        Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star ζ)) z) 0 1 := by
    rw [TauCeti.laplacian_eq_traceL, hfd2, circleAverage_def, circleAverage_def,
      map_smul TauCeti.traceL ((2 * π)⁻¹), smul_eq_mul, smul_eq_mul,
      ← TauCeti.traceL.intervalIntegral_comp_comm h2_int]
    congr 2; ext t
    rw [map_smul TauCeti.traceL (f (circleMap 0 1 t)), smul_eq_mul, ← TauCeti.laplacian_eq_traceL]
  -- Combine all three terms of `alphaOperatorReal` under the circle average
  have h0_int : IntervalIntegrable
      (fun t : ℝ ↦ alphaPoissonKernel α (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t))
      volume 0 (2 * π) :=
    hf_int.continuousOn_mul (hcont_t z hz_cl).1.continuousOn
  have hfd1_z_int : IntervalIntegrable
      (fun t : ℝ ↦ f (circleMap 0 1 t) *
        fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z z)
      volume 0 (2 * π) := by
    have h1' : IntervalIntegrable
        (fun t : ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ z)
          (f (circleMap 0 1 t) •
            fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z))
        volume 0 (2 * π) :=
      ⟨(ContinuousLinearMap.apply ℝ ℝ z).integrable_comp h1_int.1,
        (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp h1_int.2⟩
    simpa [smul_eq_mul] using h1'
  have hlap_z_int : IntervalIntegrable
      (fun t : ℝ ↦ f (circleMap 0 1 t) *
        Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z)
      volume 0 (2 * π) := by
    refine hf_int.mul_continuousOn (Continuous.continuousOn ?_)
    have hrew : (fun t : ℝ ↦
          Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z) =
        TauCeti.traceL ∘ (fun t : ℝ ↦
          fderiv ℝ (fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t)))) z) := by
      ext t; simp [TauCeti.laplacian_eq_traceL]
    rw [hrew]
    exact TauCeti.traceL.continuous.comp (hcont_t z hz_cl).2.2
  rw [alphaOperatorReal_def, alphaPoissonIntegralReal_def, hfd1_z, hlap_z,
    circleAverage_def, circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hc1 : -(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
      alphaPoissonKernel α (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t)) =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), -(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) *
        (alphaPoissonKernel α (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t)) := by
    rw [intervalIntegral.integral_const_mul]; ring
  have hc2_term : α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
      f (circleMap 0 1 t) *
        fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z z) =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) *
        (f (circleMap 0 1 t) *
          fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z z) := by
    rw [intervalIntegral.integral_const_mul]; ring
  have hc3 : 1 / 4 * (1 - ‖z‖ ^ 2) ^ (-α) * ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
      f (circleMap 0 1 t) *
        Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z) =
      (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), 1 / 4 * (1 - ‖z‖ ^ 2) ^ (-α) *
        (f (circleMap 0 1 t) *
          Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z) := by
    rw [intervalIntegral.integral_const_mul]; ring
  rw [hc1, hc2_term, hc3, ← mul_add, ← mul_add,
    ← intervalIntegral.integral_add (h0_int.const_mul _) (hfd1_z_int.const_mul _),
    ← intervalIntegral.integral_add
      ((h0_int.const_mul _).add (hfd1_z_int.const_mul _)) (hlap_z_int.const_mul _)]
  have hint_zero :
      ∫ t in (0 : ℝ)..(2 * π),
        (-(α ^ 2 / 4) * (1 - ‖z‖ ^ 2) ^ (-α - 1) *
            (alphaPoissonKernel α (z * star (circleMap 0 1 t)) * f (circleMap 0 1 t)) +
          α / 2 * (1 - ‖z‖ ^ 2) ^ (-α - 1) *
            (f (circleMap 0 1 t) *
              fderiv ℝ (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z z) +
          1 / 4 * (1 - ‖z‖ ^ 2) ^ (-α) *
            (f (circleMap 0 1 t) *
              Laplacian.laplacian (fun y ↦ alphaPoissonKernel α (y * star (circleMap 0 1 t))) z)) =
      ∫ _ in (0 : ℝ)..(2 * π), (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hK0 := alphaOperatorReal_alphaPoissonKernel_mul_star_eq_zero α
      (circleMap_mem_sphere 0 zero_le_one t) hz
    rw [alphaOperatorReal_def] at hK0
    linear_combination f (circleMap 0 1 t) * hK0
  rw [hint_zero, intervalIntegral.integral_zero, mul_zero]

/-- **Complex-valued $\alpha$-Poisson integrals are $\alpha$-harmonic on $\mathbb{D}$**: for every
$\alpha \in \mathbb{R}$ and every circle-integrable $f : \mathbb{C} \to \mathbb{C}$ on
$\mathbb{T}$, `IsAlphaHarmonic α (alphaPoissonIntegral α f)`. -/
theorem isAlphaHarmonic_alphaPoissonIntegral (α : ℝ) {f : ℂ → ℂ}
    (hf : CircleIntegrable f 0 1) :
    IsAlphaHarmonic α (alphaPoissonIntegral α f) := by
  let fRe : ℂ → ℝ := fun ζ ↦ (f ζ).re
  let fIm : ℂ → ℝ := fun ζ ↦ (f ζ).im
  have hfRe : CircleIntegrable fRe 0 1 :=
    ⟨Complex.reCLM.integrable_comp hf.1, Complex.reCLM.integrable_comp hf.2⟩
  have hfIm : CircleIntegrable fIm 0 1 :=
    ⟨Complex.imCLM.integrable_comp hf.1, Complex.imCLM.integrable_comp hf.2⟩
  have hRe := isAlphaHarmonicReal_alphaPoissonIntegral α hfRe
  have hIm := isAlphaHarmonicReal_alphaPoissonIntegral α hfIm
  rw [isAlphaHarmonicReal_def] at hRe hIm
  let gRe : ℂ → ℂ := fun w ↦ (alphaPoissonIntegralReal α fRe w : ℂ)
  let gIm : ℂ → ℂ := fun w ↦ (alphaPoissonIntegralReal α fIm w : ℂ)
  have hdecomp_on : EqOn (alphaPoissonIntegral α f) (gRe + Complex.I • gIm) unitDisk := by
    intro w hw
    have hf_split : f = (fun ζ ↦ (fRe ζ : ℂ)) + Complex.I • (fun ζ ↦ (fIm ζ : ℂ)) := by
      ext ζ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fRe, fIm]
      calc f ζ = (f ζ).re + (f ζ).im * Complex.I := (Complex.re_add_im (f ζ)).symm
        _ = (f ζ).re + Complex.I * (f ζ).im := by ring
    have hRe_int : CircleIntegrable (fun ζ ↦ (fRe ζ : ℂ)) 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hfRe.1, Complex.ofRealCLM.integrable_comp hfRe.2⟩
    have hIm_int : CircleIntegrable (fun ζ ↦ (fIm ζ : ℂ)) 0 1 :=
      ⟨Complex.ofRealCLM.integrable_comp hfIm.1, Complex.ofRealCLM.integrable_comp hfIm.2⟩
    have hIm_smul : CircleIntegrable (Complex.I • fun ζ ↦ (fIm ζ : ℂ)) 0 1 :=
      ⟨hIm_int.1.smul Complex.I, hIm_int.2.smul Complex.I⟩
    rw [hf_split, alphaPoissonIntegral_add hRe_int hIm_smul hw,
      alphaPoissonIntegral_smul, alphaPoissonIntegral_ofReal, alphaPoissonIntegral_ofReal]
    simp [gRe, gIm, smul_eq_mul]
  have hgRe_c2 : ContDiffOn ℝ 2 gRe unitDisk := Complex.ofRealCLM.contDiff.comp_contDiffOn hRe.1
  have hgIm_c2 : ContDiffOn ℝ 2 gIm unitDisk := Complex.ofRealCLM.contDiff.comp_contDiffOn hIm.1
  have hsum_c2 : ContDiffOn ℝ 2 (gRe + Complex.I • gIm) unitDisk :=
    hgRe_c2.add (hgIm_c2.const_smul Complex.I)
  rw [isAlphaHarmonic_def]
  refine ⟨hsum_c2.congr hdecomp_on, fun z hz ↦ ?_⟩
  have hev : alphaPoissonIntegral α f =ᶠ[𝓝 z] gRe + Complex.I • gIm :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz) hdecomp_on
  have hfd_eq : fderiv ℝ (alphaPoissonIntegral α f) z z = fderiv ℝ (gRe + Complex.I • gIm) z z := by
    rw [hev.fderiv_eq]
  have hlap_eq : Laplacian.laplacian (alphaPoissonIntegral α f) z =
      Laplacian.laplacian (gRe + Complex.I • gIm) z := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, (hev.fderiv).fderiv_eq]
  rw [alphaOperator_def, hdecomp_on hz, hfd_eq, hlap_eq]
  have hgRe_diff : ContDiffAt ℝ 2 gRe z := hgRe_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hgIm_diff : ContDiffAt ℝ 2 gIm z := hgIm_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have hfd_sum : fderiv ℝ (gRe + Complex.I • gIm) z z =
      fderiv ℝ gRe z z + Complex.I * fderiv ℝ gIm z z := by
    rw [fderiv_add (hgRe_diff.differentiableAt two_ne_zero)
      ((hgIm_diff.differentiableAt two_ne_zero).const_smul Complex.I),
      fderiv_const_smul (hgIm_diff.differentiableAt two_ne_zero)]
    simp [smul_eq_mul]
  have hlap_sum : Laplacian.laplacian (gRe + Complex.I • gIm) z =
      Laplacian.laplacian gRe z + Complex.I * Laplacian.laplacian gIm z := by
    have hRe_d2 : DifferentiableAt ℝ (fderiv ℝ gRe) z :=
      (hgRe_diff.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hIm_d2 : DifferentiableAt ℝ (fderiv ℝ gIm) z :=
      (hgIm_diff.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hSum_d2 : DifferentiableAt ℝ (fderiv ℝ (gRe + Complex.I • gIm)) z :=
      ((hgRe_diff.add (hgIm_diff.const_smul Complex.I)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
    have hev_dir (v : ℂ) : (fun w ↦ fderiv ℝ (gRe + Complex.I • gIm) w v) =ᶠ[𝓝 z]
        (fun w ↦ fderiv ℝ gRe w v) + Complex.I • (fun w ↦ fderiv ℝ gIm w v) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      have hwRe : DifferentiableAt ℝ gRe w :=
        (hgRe_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt two_ne_zero
      have hwIm : DifferentiableAt ℝ gIm w :=
        (hgIm_c2.contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt two_ne_zero
      simp [fderiv_add hwRe (hwIm.const_smul Complex.I), fderiv_const_smul hwIm]
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hSum_d2,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hRe_d2,
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hIm_d2,
      (hev_dir 1).fderiv_eq, (hev_dir Complex.I).fderiv_eq,
      fderiv_add (hRe_d2.clm_apply (differentiableAt_const 1))
        ((hIm_d2.clm_apply (differentiableAt_const 1)).const_smul Complex.I),
      fderiv_const_smul (hIm_d2.clm_apply (differentiableAt_const 1)),
      fderiv_add (hRe_d2.clm_apply (differentiableAt_const Complex.I))
        ((hIm_d2.clm_apply (differentiableAt_const Complex.I)).const_smul Complex.I),
      fderiv_const_smul (hIm_d2.clm_apply (differentiableAt_const Complex.I))]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfd_sum, hlap_sum]
  have hOpRe : alphaOperator α gRe z = 0 := by rw [alphaOperator_ofReal, hRe.2 z hz]; simp
  have hOpIm : alphaOperator α gIm z = 0 := by rw [alphaOperator_ofReal, hIm.2 z hz]; simp
  rw [alphaOperator_def] at hOpRe hOpIm
  linear_combination hOpRe + Complex.I * hOpIm

end Papers.arxiv_2410_12137
