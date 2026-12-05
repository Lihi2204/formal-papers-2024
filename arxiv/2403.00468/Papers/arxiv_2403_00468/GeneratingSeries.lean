module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
"Probabilistic Central Bell Polynomials", arXiv:2403.00468 (v1),
https://arxiv.org/abs/2403.00468. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Probability.Moments.MGFAnalytic
public import Papers.arxiv_2403_00468.Defs

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Convergent Exponential Generating Functions for Central Factorials and Probabilistic Central Bell

This module establishes the convergent real exponential generating functions of Section 1 and
Section 2 (`Theorem 2.2`, `Equation (2)`, `Equation (6)`, `Equation (15-1)`, `Equation (16)`,
`Equation (18)`, `Equation (19)`, and `Equation (28)`) of
Rongrong Xu, Yuankui Ma, Taekyun Kim, Dae San Kim, and Salah Boulaaras,
*Probabilistic Central Bell Polynomials* (`arXiv:2403.00468v1`,
`main.tex`).

## Main declarations

- `Papers.arxiv_2403_00468.hasSum_centralFactorial_div_factorial`,
  `Papers.arxiv_2403_00468.hasSum_centralFactorial_div_factorial_arsinh`,
  `Papers.arxiv_2403_00468.hasSum_centralBellPoly_div_factorial`: convergent real generating
  series for central factorials and classical central Bell polynomials.
- `Papers.arxiv_2403_00468.hasSum_moment_div_factorial_mgf`,
  `Papers.arxiv_2403_00468.hasSum_probStirlingSecond_div_factorial`,
  `Papers.arxiv_2403_00468.hasSum_probBellPoly_div_factorial`,
  `Papers.arxiv_2403_00468.hasSum_probCentralFactorialSecond_div_factorial`,
  `Papers.arxiv_2403_00468.hasSum_probCentralBellPoly_div_factorial`,
  `Papers.arxiv_2403_00468.tsum_probCentralBellPoly_div_factorial`,
  `Papers.arxiv_2403_00468.exists_hasSum_probCentralFubiniPoly_div_factorial`: convergent real
  exponential generating functions associated with a random variable whose moment generating
  function is finite around the origin.

## Source correspondence

Source file: `main.tex` (`arXiv:2403.00468v1`):

- Equations `(2)` and `(6)` (`main.tex:87-105`): `hasSum_centralFactorial_div_factorial`,
  `hasSum_centralFactorial_div_factorial_arsinh`, `hasSum_centralBellPoly_div_factorial`.
- Equations `(15-1)`, `(16)`, `(18)` (`main.tex:157-175`):
  `hasSum_moment_div_factorial_mgf`, `hasSum_probStirlingSecond_div_factorial`,
  `hasSum_probBellPoly_div_factorial`.
- Equation `(19)` (`main.tex:187`): `hasSum_probCentralFactorialSecond_div_factorial`.
- Theorem `2.2` (`\label{24}`, `main.tex:216-221`): `hasSum_probCentralBellPoly_div_factorial`,
  `tsum_probCentralBellPoly_div_factorial`.
- Equation `(28)` (`main.tex:258`): `exists_hasSum_probCentralFubiniPoly_div_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_00468

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Polynomial PowerSeries Topology

private lemma coe_ofRealHom (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl

/-! ### Private complex Taylor-series and substitution helpers -/

section AnalyticHelpers

private lemma taylorSeries_complex_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 :=
    Complex.exp_eq_exp_ℂ ▸ NormedSpace.exp_hasFPowerSeriesAt_zero
  rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
  change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
  rw [NormedSpace.expSeries_apply_eq]
  simp

private lemma analyticAt_and_taylorSeries_range_sum (m : ℕ) (g : ℕ → ℂ → ℂ)
    (hg : ∀ k ∈ range m, AnalyticAt ℂ (g k) 0) :
    AnalyticAt ℂ (fun w : ℂ ↦ ∑ k ∈ range m, g k w) 0 ∧
      TauCeti.taylorSeries (fun w : ℂ ↦ ∑ k ∈ range m, g k w) 0 =
        ∑ k ∈ range m, TauCeti.taylorSeries (g k) 0 := by
  induction m with
  | zero =>
    simp only [range_zero, sum_empty]
    exact ⟨analyticAt_const, by simp⟩
  | succ m ih =>
    obtain ⟨han, hts⟩ := ih fun k hk ↦ hg k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
    have hgm := hg m (mem_range.mpr (Nat.lt_succ_self m))
    have hfun : (fun w : ℂ ↦ ∑ k ∈ range (m + 1), g k w) =
        (fun w ↦ ∑ k ∈ range m, g k w) + g m :=
      funext fun w ↦ sum_range_succ (fun k ↦ g k w) m
    rw [hfun]
    exact ⟨han.add hgm, by rw [TauCeti.taylorSeries_add han hgm, hts, sum_range_succ]⟩

private lemma taylorSeries_comp_of_eq_zero {F u : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hu : AnalyticAt ℂ u 0) (hu0 : u 0 = 0) :
    TauCeti.taylorSeries (fun w : ℂ ↦ F (u w)) 0 =
      (TauCeti.taylorSeries F 0).subst (TauCeti.taylorSeries u 0) := by
  have hexp : ∀ (N : ℕ) (z : ℂ), F z =
      (∑ k ∈ range N, PowerSeries.coeff k (TauCeti.taylorSeries F 0) * z ^ k) +
        z ^ N * ((Function.swap dslope 0)^[N] F z) := fun N z ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [ih, sum_range_succ, Function.iterate_succ_apply']
      have hd := sub_smul_dslope ((Function.swap dslope 0)^[N] F) 0 z
      rw [sub_zero, smul_eq_mul, ← TauCeti.coeff_taylorSeries F 0 N] at hd
      rw [eq_add_of_sub_eq' hd.symm]
      ring
  have hu_fac : ∀ w : ℂ, u w = w * dslope u 0 w := fun w ↦ by
    have hd := sub_smul_dslope u 0 w
    rw [sub_zero, hu0, sub_zero, smul_eq_mul] at hd
    exact hd.symm
  have hiter_an : ∀ N : ℕ, AnalyticAt ℂ ((Function.swap dslope 0)^[N] F) 0 := fun N ↦ by
    induction N with
    | zero => exact hF
    | succ _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.dslope 0
  have hu_const : PowerSeries.constantCoeff (TauCeti.taylorSeries u 0) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TauCeti.coeff_taylorSeries,
      Function.iterate_zero_apply, hu0]
  ext n
  let g : ℕ → ℂ → ℂ := fun k w ↦ PowerSeries.coeff k (TauCeti.taylorSeries F 0) * u w ^ k
  let G : ℂ → ℂ := fun w ↦ dslope u 0 w ^ (n + 1) * ((Function.swap dslope 0)^[n + 1] F (u w))
  obtain ⟨hS_an, hS_ts⟩ := analyticAt_and_taylorSeries_range_sum (n + 1) g
    (fun k _ ↦ analyticAt_const.mul (hu.pow k))
  have hG_an : AnalyticAt ℂ G 0 :=
    ((hu.dslope 0).pow (n + 1)).mul ((hiter_an (n + 1)).comp_of_eq hu hu0)
  have hid_an : AnalyticAt ℂ ((fun w : ℂ ↦ w - 0) ^ (n + 1)) 0 :=
    (analyticAt_id.sub analyticAt_const).pow (n + 1)
  have hdecomp : (fun w : ℂ ↦ F (u w)) =
      (fun w ↦ ∑ k ∈ range (n + 1), g k w) + (fun w : ℂ ↦ w - 0) ^ (n + 1) * G := by
    ext w
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, sub_zero, g, G]
    rw [hexp (n + 1) (u w), show u w ^ (n + 1) = w ^ (n + 1) * dslope u 0 w ^ (n + 1) by
      rw [hu_fac w, mul_pow], mul_assoc]
  rw [hdecomp, TauCeti.taylorSeries_add hS_an (hid_an.mul hG_an),
    TauCeti.taylorSeries_mul hid_an hG_an,
    TauCeti.taylorSeries_pow (analyticAt_id.sub analyticAt_const) (n + 1),
    TauCeti.taylorSeries_sub_const, map_add, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega), add_zero, hS_ts, map_sum,
    PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hu_const)]
  symm
  refine (finsum_eq_sum_of_support_subset _ (s := range (n + 1)) fun k hk ↦ ?_).trans ?_
  · rw [Function.mem_support] at hk
    by_contra hkn
    apply hk
    rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hu_const, ordBellPoly_eq_zero_of_lt
      (Nat.lt_of_not_ge fun hle ↦ hkn (mem_range.mpr (Nat.lt_succ_of_le hle))), smul_zero]
  · refine sum_congr rfl fun k _ ↦ ?_
    change _ = PowerSeries.coeff n (TauCeti.taylorSeries
      ((fun _ : ℂ ↦ PowerSeries.coeff k (TauCeti.taylorSeries F 0)) * u ^ k) 0)
    rw [TauCeti.taylorSeries_mul analyticAt_const (hu.pow k), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_pow hu k, PowerSeries.coeff_C_mul, smul_eq_mul]

private lemma taylorSeries_rescale_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ f (c * w)) 0 =
      PowerSeries.rescale c (TauCeti.taylorSeries f 0) := by
  have hu : AnalyticAt ℂ (fun w : ℂ ↦ c * w) 0 := analyticAt_const.mul analyticAt_id
  have hu_ts : TauCeti.taylorSeries (fun w : ℂ ↦ c * w) 0 = c • (PowerSeries.X : ℂ⟦X⟧) := by
    have heq : (fun w : ℂ ↦ c * w) = (fun _ : ℂ ↦ c) * (fun w : ℂ ↦ w - 0) :=
      funext fun w ↦ by simp
    rw [heq, TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.sub analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_sub_const, PowerSeries.smul_eq_C_mul]
  rw [taylorSeries_comp_of_eq_zero hf hu (mul_zero c), hu_ts, ← PowerSeries.rescale_eq_subst]

private lemma real_hasSum_of_complex_ball {h : ℂ → ℂ} (a : ℕ → ℝ) (L : ℝ) {r t : ℝ}
    (ht : |t| < r) (hh_an : AnalyticAt ℂ h 0)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r))
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries h 0) = (a n : ℂ) / (n.factorial : ℂ))
    (hval : h (t : ℂ) = (L : ℂ)) :
    HasSum (fun n : ℕ ↦ a n * t ^ n / (n.factorial : ℝ)) L := by
  have hz : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using ht
  have hsumC : HasSum (fun n : ℕ ↦ (((a n * t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ)) (L : ℂ) := by
    rw [← hval]
    refine (Complex.hasSum_taylorSeries_on_ball hh_diff hz).congr_fun fun n ↦ ?_
    have hc : (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 =
        PowerSeries.coeff n (TauCeti.taylorSeries h 0) := by
      rw [hh_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul]
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hc, hcoeff n]
    push_cast
    ring
  have hRe := Complex.hasSum_re hsumC
  rw [Complex.ofReal_re] at hRe
  exact hRe.congr_fun fun _ ↦ Complex.ofReal_re _

private lemma real_hasSum_of_complex_entire {h : ℂ → ℂ} (a : ℕ → ℝ) (L : ℝ) (t : ℝ)
    (hh_an : AnalyticAt ℂ h 0) (hh_diff : Differentiable ℂ h)
    (hcoeff : ∀ n, PowerSeries.coeff n (TauCeti.taylorSeries h 0) = (a n : ℂ) / (n.factorial : ℂ))
    (hval : h (t : ℂ) = (L : ℂ)) :
    HasSum (fun n : ℕ ↦ a n * t ^ n / (n.factorial : ℝ)) L :=
  real_hasSum_of_complex_ball a L (r := |t| + 1) (by linarith) hh_an hh_diff.differentiableOn
    hcoeff hval

private lemma powerSeries_eq_of_subst_eq {R : Type*} [CommRing R] [IsDomain R]
    {A B G : R⟦X⟧} (hG0 : PowerSeries.constantCoeff G = 0)
    (hG1 : PowerSeries.coeff 1 G ≠ 0) (heq : A.subst G = B.subst G) :
    A = B := by
  suffices hzero : ∀ D : R⟦X⟧, D.subst G = 0 → ∀ n, PowerSeries.coeff n D = 0 by
    ext n
    have hsub : (A - B).subst G = 0 := by
      rw [PowerSeries.subst_sub (PowerSeries.HasSubst.of_constantCoeff_zero' hG0), heq, sub_self]
    exact sub_eq_zero.mp (by simpa using hzero (A - B) hsub n)
  intro D hD n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hc := congrArg (PowerSeries.coeff n) hD
    rw [PowerSeries.coeff_subst_eq_sum_range D hG0 n, map_zero] at hc
    rw [sum_range_succ, sum_eq_zero (fun k hk ↦ by rw [ih k (mem_range.mp hk), zero_smul]),
      zero_add, smul_eq_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hG0,
      ordBellPoly_self] at hc
    exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero n hG1)

end AnalyticHelpers

/-! ### Section 1 convergent generating functions for central factorials and central Bell -/

section ClassicalAnalytic

private lemma add_sqrt_one_add_sq_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    z + (1 + z ^ 2) ^ (1 / 2 : ℂ) ∈ Complex.slitPlane := by
  let u : ℂ := 1 + z ^ 2
  let s : ℂ := u ^ (1 / 2 : ℂ)
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hu_ne : u ≠ 0 := by
    intro hu0
    have h1 : (1 : ℝ) = ‖z ^ 2‖ := by
      have heq : z ^ 2 = -1 := eq_neg_of_add_eq_zero_right hu0
      rw [heq, norm_neg, norm_one]
    linarith
  have hs_sq : s ^ 2 = 1 + z ^ 2 := by
    dsimp [s, u]
    rw [sq, ← Complex.cpow_add _ _ hu_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
      Complex.cpow_one]
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt] at hnot
  obtain ⟨hre_le, him_eq⟩ := hnot
  have him_zero : (z + s).im = 0 := not_ne_iff.mp him_eq
  let r : ℝ := -(z + s).re
  have hr_nonneg : 0 ≤ r := neg_nonneg.mpr hre_le
  have hzs_eq : z + s = -(r : ℂ) := by
    apply Complex.ext
    · simp [r]
    · simpa using him_zero
  have hs_eq : s = -(r : ℂ) - z := eq_sub_of_add_eq' hzs_eq
  have hquad : (r : ℂ) ^ 2 + 2 * (r : ℂ) * z = 1 := by
    have hsq := hs_sq
    rw [hs_eq] at hsq
    linear_combination hsq
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · rw [← hr0] at hquad
    simp at hquad
  · have hzim : z.im = 0 := by
      have him := congrArg Complex.im hquad
      simp only [Complex.add_im, Complex.mul_im,
        Complex.one_im, show ((r : ℂ) ^ 2).im = 0 by
          rw [ ← Complex.ofReal_pow, Complex.ofReal_im],
        show (2 * (r : ℂ)).re = 2 * r by simp, show (2 * (r : ℂ)).im = 0 by simp,
        zero_add, zero_mul, add_zero] at him
      nlinarith
    have hz_real : z = (z.re : ℂ) := Complex.ext rfl hzim
    have hquad_re : r ^ 2 + 2 * r * z.re = 1 := by
      have hre := congrArg Complex.re hquad
      rw [hz_real] at hre
      norm_cast at hre
    have hr_add_pos : 0 < r + z.re := by
      have hnum : 2 * r * (r + z.re) = 1 + r ^ 2 := by linarith
      nlinarith
    have hs_re_neg : s.re < 0 := by
      rw [hs_eq, hz_real]
      simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
      linarith
    have hs_re_pos : 0 < s.re := by
      have hu_real : u = ((1 + z.re ^ 2 : ℝ) : ℂ) := by
        dsimp [u]
        rw [hz_real]
        push_cast
        rfl
      have hpos : 0 < 1 + z.re ^ 2 := by positivity
      have hsc : s = (((1 + z.re ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
        dsimp [s]
        rw [hu_real, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_cpow hpos.le]
      rw [hsc, Complex.ofReal_re]
      positivity
    linarith

/-- Convergent real exponential generating function of `centralFactorial`:
$\sum_{n=0}^{\infty} x^{[n]} \frac{(2t)^n}{n!} = \left(t + \sqrt{t^2 + 1}\right)^{2x}$ for all
$x \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_centralFactorial_div_factorial (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ centralFactorial x n * (2 * t) ^ n / (n.factorial : ℝ))
      ((t + Real.sqrt (t ^ 2 + 1)) ^ (2 * x)) := by
  let A : ℂ → ℂ := fun z ↦ z + (1 + z ^ 2) ^ (1 / 2 : ℂ)
  let f : ℂ → ℂ := fun z ↦ Complex.exp (2 * (x : ℂ) * Complex.log (A z))
  have hA_an : ∀ z ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ A z := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz2_slit : 1 + z ^ 2 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_of_norm_lt_one (by rw [norm_pow]; nlinarith [norm_nonneg z])
    exact analyticAt_id.add ((analyticAt_const.add (analyticAt_id.pow 2)).cpow analyticAt_const
      hz2_slit)
  have hf_an : ∀ z ∈ Metric.ball (0 : ℂ) 1, AnalyticAt ℂ f z := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    exact analyticAt_cexp.comp
      ((analyticAt_const.mul ((hA_an z hz).clog (add_sqrt_one_add_sq_mem_slitPlane hz_lt))))
  have hf0 : AnalyticAt ℂ f 0 := hf_an 0 (Metric.mem_ball_self zero_lt_one)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) :=
    fun z hz ↦ (hf_an z hz).differentiableAt.differentiableWithinAt
  let g : ℂ → ℂ := fun w ↦ (Complex.exp (w / 2) - Complex.exp (-w / 2)) / 2
  have hg_an : AnalyticAt ℂ g 0 := by
    dsimp [g]
    fun_prop
  have hg0 : g 0 = 0 := by simp [g]
  have hfg_ev : (fun w ↦ f (g w)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.exp ((x : ℂ) * w) := by
    have hcont_g : ContinuousAt g 0 := hg_an.continuousAt
    have hball_g : ∀ᶠ w in 𝓝 (0 : ℂ), ‖g w‖ < 1 := by
      have hmem := hcont_g.tendsto (hg0.symm ▸ Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)
      filter_upwards [hmem] with w hw
      simpa [hg0, Metric.mem_ball, dist_zero_right] using hw
    let cfun : ℂ → ℂ := fun w ↦ (Complex.exp (w / 2) + Complex.exp (-w / 2)) / 2
    have hcont_c : ContinuousAt cfun 0 := by
      dsimp [cfun]
      fun_prop
    have hc_pos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (cfun w).re := by
      have hc0 : (cfun 0).re = 1 := by simp [cfun]
      exact (Complex.continuous_re.continuousAt.comp hcont_c).eventually
        (Ioi_mem_nhds (by rw [Function.comp_apply, hc0]; exact zero_lt_one))
    have hs_pos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < ((1 + g w ^ 2) ^ (1 / 2 : ℂ)).re := by
      have hs_an : AnalyticAt ℂ (fun w ↦ (1 + g w ^ 2) ^ (1 / 2 : ℂ)) 0 :=
        (analyticAt_const.add (hg_an.pow 2)).cpow analyticAt_const (by simp [hg0])
      have hs0 : ((1 + g 0 ^ 2) ^ (1 / 2 : ℂ)).re = 1 := by simp [hg0]
      exact (Complex.continuous_re.continuousAt.comp hs_an.continuousAt).eventually
        (Ioi_mem_nhds (by rw [Function.comp_apply, hs0]; exact zero_lt_one))
    have hw_small : ∀ᶠ w in 𝓝 (0 : ℂ), ‖w‖ < 2 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by positivity : (0 : ℝ) < 2)] with w hw
      simpa [Metric.mem_ball, dist_zero_right] using hw
    filter_upwards [hball_g, hc_pos, hs_pos, hw_small] with w hgw hcw hsw hwn
    have hu_ne : 1 + g w ^ 2 ≠ 0 := by
      intro h0
      have h1 : (1 : ℝ) = ‖g w ^ 2‖ := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      rw [norm_pow] at h1
      nlinarith [norm_nonneg (g w)]
    have hsq_eq : ((1 + g w ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = cfun w ^ 2 := by
      rw [sq, ← Complex.cpow_add _ _ hu_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num,
        Complex.cpow_one]
      dsimp [g, cfun]
      have hprod : Complex.exp (w / 2) * Complex.exp (-w / 2) = 1 := by
        rw [← Complex.exp_add]
        ring_nf
        exact Complex.exp_zero
      linear_combination -hprod
    have hsum_ne : (1 + g w ^ 2) ^ (1 / 2 : ℂ) + cfun w ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re] at hre
      linarith
    have hsqrt_eq : (1 + g w ^ 2) ^ (1 / 2 : ℂ) = cfun w := by
      have hmul : ((1 + g w ^ 2) ^ (1 / 2 : ℂ) - cfun w) *
          ((1 + g w ^ 2) ^ (1 / 2 : ℂ) + cfun w) = 0 := by
        linear_combination hsq_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_ne)
    have hAg : A (g w) = Complex.exp (w / 2) := by
      dsimp [A]
      rw [hsqrt_eq]
      dsimp [g, cfun]
      ring
    have him_pi : |(w / 2).im| < Real.pi := by
      have hle : |(w / 2).im| ≤ ‖w / 2‖ := Complex.abs_im_le_norm (w / 2)
      have hlt1 : ‖w / 2‖ < 1 := by
        rw [norm_div, Complex.norm_ofNat]
        linarith
      linarith [Real.two_le_pi]
    have hlog : Complex.log (Complex.exp (w / 2)) = w / 2 :=
      Complex.log_exp (by linarith [(abs_lt.mp him_pi).1]) (abs_lt.mp him_pi).2.le
    dsimp [f]
    rw [hAg, hlog]
    congr 1
    ring
  let G : ℂ⟦X⟧ := PowerSeries.C (1 / 2 : ℂ) *
    (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) -
      PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ))
  have hg_ts : TauCeti.taylorSeries g 0 = G := by
    have heq : g = (fun _ : ℂ ↦ (1 / 2 : ℂ)) *
        ((fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) +
          (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * w))) := by
      ext w
      dsimp [g]
      ring_nf
    have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) 0 := by fun_prop
    have ha2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * w)) 0 := by fun_prop
    rw [heq, TauCeti.taylorSeries_mul analyticAt_const (ha1.add (analyticAt_const.mul ha2)),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add ha1 (analyticAt_const.mul ha2),
      TauCeti.taylorSeries_mul analyticAt_const ha2, TauCeti.taylorSeries_const,
      taylorSeries_rescale_zero analyticAt_cexp, taylorSeries_rescale_zero analyticAt_cexp,
      taylorSeries_complex_exp_zero]
    dsimp [G]
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    ring
  let P : ℂ⟦X⟧ := PowerSeries.mk fun k ↦
    (centralFactorial (x : ℂ) k * (2 : ℂ) ^ k) / (k.factorial : ℂ)
  have hG0 : PowerSeries.constantCoeff G = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply
      (φ := PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ)),
      map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  have hG1 : PowerSeries.coeff 1 G ≠ 0 := by
    simp [G, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    norm_num
  have hP_subst : P.subst G = PowerSeries.rescale (x : ℂ) (PowerSeries.exp ℂ) := by
    ext n
    rw [PowerSeries.coeff_subst_eq_sum_range P hG0 n, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, eq_ratCast, one_div, Rat.cast_inv, Rat.cast_natCast,
      pow_eq_sum_centralFactorialSecond_mul_centralFactorial (x : ℂ) n, sum_mul]
    refine sum_congr rfl fun k _ ↦ ?_
    have hs_pow : (PowerSeries.rescale (1 / 2 : ℂ) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (-1 / 2 : ℂ) (PowerSeries.exp ℂ)) ^ k =
        (k.factorial : ℂ) • PowerSeries.centralFactorialSecondSeries ℂ k := by
      simpa using PowerSeries.exp_half_sub_exp_neg_half_pow ℂ k
    have hG_pow : G ^ k = PowerSeries.C ((1 / 2 : ℂ) ^ k * (k.factorial : ℂ)) *
        PowerSeries.centralFactorialSecondSeries ℂ k := by
      dsimp [G]
      rw [mul_pow, ← map_pow, hs_pow, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rw [smul_eq_mul, PowerSeries.coeff_mk, hG_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_centralFactorialSecondSeries, eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h2k : (2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      centralFactorial (x : ℂ) k * (2 : ℂ) ^ k / (k.factorial : ℂ) *
          ((1 / 2 : ℂ) ^ k * (k.factorial : ℂ) *
            ((centralFactorialSecond n k : ℂ) / (n.factorial : ℂ)))
        = centralFactorial (x : ℂ) k * ((2 : ℂ) ^ k * (1 / 2 : ℂ) ^ k) *
            ((k.factorial : ℂ) / (k.factorial : ℂ)) *
            ((centralFactorialSecond n k : ℂ) * (n.factorial : ℂ)⁻¹) := by
            rw [div_eq_mul_inv]
            ring
      _ = (centralFactorialSecond n k : ℂ) * centralFactorial (x : ℂ) k * (n.factorial : ℂ)⁻¹ := by
            rw [h2k, div_self hkf]
            ring
  have hf_subst : (TauCeti.taylorSeries f 0).subst G =
      PowerSeries.rescale (x : ℂ) (PowerSeries.exp ℂ) := by
    rw [← hg_ts, ← taylorSeries_comp_of_eq_zero hf0 hg_an hg0, TauCeti.taylorSeries_congr hfg_ev,
      taylorSeries_rescale_zero analyticAt_cexp, taylorSeries_complex_exp_zero]
  have hf_ts : TauCeti.taylorSeries f 0 = P :=
    powerSeries_eq_of_subst_eq hG0 hG1 (hf_subst.trans hP_subst.symm)
  have hsum := real_hasSum_of_complex_ball (h := f)
    (fun n ↦ centralFactorial x n * (2 : ℝ) ^ n) ((t + Real.sqrt (t ^ 2 + 1)) ^ (2 * x)) ht
    hf0 hf_diff
    (fun n ↦ by
      rw [hf_ts, PowerSeries.coeff_mk]
      have hmap := map_centralFactorial Complex.ofRealHom x n
      simp only [coe_ofRealHom] at hmap
      rw [← hmap]
      push_cast
      rfl)
    (by
      have ht_pos : 0 < t + Real.sqrt (t ^ 2 + 1) := by
        have hlt : -t < Real.sqrt (t ^ 2 + 1) :=
          Real.lt_sqrt_of_sq_lt (by linarith)
        linarith
      have hA_real : A (t : ℂ) = ((t + Real.sqrt (t ^ 2 + 1) : ℝ) : ℂ) := by
        dsimp [A]
        have h1 : (1 : ℂ) + (t : ℂ) ^ 2 = ((t ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
        have hp : 0 ≤ t ^ 2 + 1 := by positivity
        have hcp := (Complex.ofReal_cpow hp (1 / 2 : ℝ)).symm
        have h12 : (((1 / 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by push_cast; rfl
        rw [h12] at hcp
        rw [h1, hcp, ← Real.sqrt_eq_rpow]
        push_cast
        rfl
      dsimp [f]
      rw [hA_real, ← Complex.ofReal_log ht_pos.le, Real.rpow_def_of_pos ht_pos,
        Complex.ofReal_exp]
      congr 1
      push_cast
      ring)
  refine hsum.congr_fun fun n ↦ ?_
  rw [mul_pow, ← mul_assoc]

/-- Inverse-hyperbolic-sine form of the central-factorial exponential generating function:
$\sum_{n=0}^{\infty} x^{[n]} \frac{(2t)^n}{n!} = e^{2x\, \mathrm{arsinh}(t)}$ for $|t| < 1$. -/
theorem hasSum_centralFactorial_div_factorial_arsinh (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ centralFactorial x n * (2 * t) ^ n / (n.factorial : ℝ))
      (Real.exp (2 * x * Real.arsinh t)) := by
  have heq : (t + Real.sqrt (t ^ 2 + 1)) ^ (2 * x) = Real.exp (2 * x * Real.arsinh t) := by
    rw [show t ^ 2 + 1 = 1 + t ^ 2 by ring, ← Real.exp_arsinh t, ← Real.exp_mul]
    ring_nf
  exact heq ▸ hasSum_centralFactorial_div_factorial x ht

/-- Entire real exponential generating function of `centralBellPoly`:
$\sum_{n=0}^{\infty} B_n^{(c)}(x) \frac{t^n}{n!} = \exp\!\left(x (e^{t / 2} - e^{-t / 2})\right)$
for all $x, t \in \mathbb{R}$. -/
theorem hasSum_centralBellPoly_div_factorial (x t : ℝ) :
    HasSum (fun n : ℕ ↦ centralBellPoly ℝ n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (Real.exp (t / 2) - Real.exp (-t / 2)))) := by
  let u : ℂ → ℂ := fun w ↦ (x : ℂ) *
    (Complex.exp ((1 / 2 : ℂ) * w) - Complex.exp ((-1 / 2 : ℂ) * w))
  have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) 0 := by fun_prop
  have ha2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * w)) 0 := by fun_prop
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.mul (ha1.sub ha2)
  have hu0 : u 0 = 0 := by simp [u]
  have hu_ts : TauCeti.taylorSeries u 0 = PowerSeries.C (x : ℂ) *
      (PowerSeries.rescale (algebraMap ℚ ℂ (1 / 2)) (PowerSeries.exp ℂ) -
        PowerSeries.rescale (algebraMap ℚ ℂ (-1 / 2)) (PowerSeries.exp ℂ)) := by
    have heq : u = (fun _ : ℂ ↦ (x : ℂ)) *
        ((fun w : ℂ ↦ Complex.exp ((1 / 2 : ℂ) * w)) +
          (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ Complex.exp ((-1 / 2 : ℂ) * w))) := by
      ext w
      dsimp [u]
      ring
    rw [heq, TauCeti.taylorSeries_mul analyticAt_const (ha1.add (analyticAt_const.mul ha2)),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add ha1 (analyticAt_const.mul ha2),
      TauCeti.taylorSeries_mul analyticAt_const ha2, TauCeti.taylorSeries_const,
      taylorSeries_rescale_zero analyticAt_cexp, taylorSeries_rescale_zero analyticAt_cexp,
      taylorSeries_complex_exp_zero]
    have hq1 : algebraMap ℚ ℂ (1 / 2) = (1 / 2 : ℂ) := by norm_num
    have hq2 : algebraMap ℚ ℂ (-1 / 2) = (-1 / 2 : ℂ) := by norm_num
    rw [hq1, hq2]
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul]
    ring
  have hts : TauCeti.taylorSeries (fun w ↦ Complex.exp (u w)) 0 =
      PowerSeries.mk fun n ↦ algebraMap ℚ ℂ ((n.factorial : ℚ)⁻¹) *
        centralBellPoly ℂ n (x : ℂ) := by
    rw [taylorSeries_comp_of_eq_zero analyticAt_cexp hu_an hu0, taylorSeries_complex_exp_zero,
      hu_ts, subst_exp_centralBellPoly]
  have hdiff : Differentiable ℂ (fun w ↦ Complex.exp (u w)) := by
    dsimp [u]
    fun_prop
  exact real_hasSum_of_complex_entire (h := fun w ↦ Complex.exp (u w))
    (fun n ↦ centralBellPoly ℝ n x)
    (Real.exp (x * (Real.exp (t / 2) - Real.exp (-t / 2)))) t
    (analyticAt_cexp.comp_of_eq hu_an hu0) hdiff
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_mk, eq_ratCast]
      have hm := map_centralBellPoly Complex.ofRealHom n x
      simp only [coe_ofRealHom] at hm
      rw [← hm]
      push_cast
      ring)
    (by
      dsimp [u]
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      have h1 : (1 / 2 : ℂ) * (t : ℂ) = (t : ℂ) / 2 := by ring
      have h2 : (-1 / 2 : ℂ) * (t : ℂ) = -(t : ℂ) / 2 := by ring
      rw [h1, h2])

end ClassicalAnalytic

/-! ### Convergent moment generating series and probabilistic Bell generating functions -/

section ProbabilisticAnalytic

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma map_ofRealHom_subst {f g : ℝ⟦X⟧} (hg : PowerSeries.constantCoeff g = 0) :
    PowerSeries.map Complex.ofRealHom (f.subst g) =
      (PowerSeries.map Complex.ofRealHom f).subst (PowerSeries.map Complex.ofRealHom g) := by
  have hgc : PowerSeries.constantCoeff (PowerSeries.map Complex.ofRealHom g) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_zero]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range f hg n,
    PowerSeries.coeff_subst_eq_sum_range _ hgc n, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, map_mul, PowerSeries.coeff_map, ← map_pow, PowerSeries.coeff_map]

private lemma taylorSeries_complexMGF_zero {Y : Ω → ℝ} {μ : Measure Ω}
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    TauCeti.taylorSeries (complexMGF Y μ) 0 =
      PowerSeries.map Complex.ofRealHom (mgfSeries Y μ) := by
  have hY0 : (0 : ℂ).re ∈ interior (integrableExpSet Y μ) := by simpa using hY
  have han : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF hY0
  ext n
  rw [han.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    iteratedDeriv_complexMGF hY0 n, PowerSeries.coeff_map, coeff_mgfSeries]
  have hint : (∫ ω, (Y ω : ℂ) ^ n * Complex.exp (0 * (Y ω : ℂ)) ∂μ) = (moment Y n μ : ℂ) := by
    rw [moment_def]
    simp only [zero_mul, Complex.exp_zero, mul_one, Pi.pow_apply]
    norm_cast
  rw [hint, coe_ofRealHom]
  push_cast
  ring

private lemma differentiableOn_complexMGF_ball {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ}
    (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) :
    DifferentiableOn ℂ (complexMGF Y μ) (Metric.ball (0 : ℂ) r) := by
  have hsub : Set.Ioo (-r) r ⊆ interior (integrableExpSet Y μ) :=
    interior_maximal hY isOpen_Ioo
  intro z hz
  have hz_norm : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hz_re : z.re ∈ interior (integrableExpSet Y μ) := by
    apply hsub
    have habs : |z.re| < r := lt_of_le_of_lt (Complex.abs_re_le_norm z) hz_norm
    exact abs_lt.mp habs
  exact (analyticAt_complexMGF hz_re).differentiableAt.differentiableWithinAt

private lemma zero_mem_interior_of_Ioo_subset {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ} (hr : 0 < r)
    (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) :
    (0 : ℝ) ∈ interior (integrableExpSet Y μ) :=
  interior_maximal hY isOpen_Ioo ⟨by linarith, hr⟩

/-- Convergent Taylor expansion of the moment generating function:
$\sum_{n=0}^{\infty} E[Y^n] \frac{t^n}{n!} = E[e^{t Y}]$ whenever $(-r, r) \subseteq
\mathrm{integrableExpSet}(Y, \mu)$ and $|t| < r$. -/
theorem hasSum_moment_div_factorial_mgf (Y : Ω → ℝ) (μ : Measure Ω) {r t : ℝ} (hr : 0 < r)
    (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < r) :
    HasSum (fun n : ℕ ↦ moment Y n μ * t ^ n / (n.factorial : ℝ)) (mgf Y μ t) := by
  have h0 := zero_mem_interior_of_Ioo_subset hr hY
  exact real_hasSum_of_complex_ball (h := complexMGF Y μ) (fun n ↦ moment Y n μ) (mgf Y μ t) ht
    (analyticAt_complexMGF (by simpa using h0)) (differentiableOn_complexMGF_ball hY)
    (fun n ↦ by
      rw [taylorSeries_complexMGF_zero h0, PowerSeries.coeff_map, coeff_mgfSeries,
        coe_ofRealHom]
      push_cast
      ring)
    (complexMGF_ofReal t)

/-- Convergent exponential generating function of `probStirlingSecond`:
$\sum_{n=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_Y \frac{t^n}{n!} =
\frac{1}{k!} (E[e^{t Y}] - 1)^k$ for $|t| < r$. -/
theorem hasSum_probStirlingSecond_div_factorial (Y : Ω → ℝ) (μ : Measure Ω)
    (k : ℕ) {r t : ℝ} (hr : 0 < r)
    (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < r) :
    HasSum (fun n : ℕ ↦ probStirlingSecond Y μ n k * t ^ n / (n.factorial : ℝ))
      ((mgf Y μ t - 1) ^ k / (k.factorial : ℝ)) := by
  have h0 := zero_mem_interior_of_Ioo_subset hr hY
  let u : ℂ → ℂ := fun w ↦ complexMGF Y μ w - 1
  have hu_an : AnalyticAt ℂ u 0 :=
    (analyticAt_complexMGF (by simpa using h0)).sub analyticAt_const
  have hu_ts : TauCeti.taylorSeries u 0 =
      PowerSeries.map Complex.ofRealHom (mgfSeries Y μ - 1) := by
    have heq : u = complexMGF Y μ + fun _ ↦ (-1 : ℂ) := funext fun _ ↦ sub_eq_add_neg _ _
    rw [heq, TauCeti.taylorSeries_add (analyticAt_complexMGF (by simpa using h0)) analyticAt_const,
      taylorSeries_complexMGF_zero h0, TauCeti.taylorSeries_const, map_sub, map_one, map_neg,
      map_one, sub_eq_add_neg]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum := real_hasSum_of_complex_ball (h := u ^ k)
    (fun n ↦ (k.factorial : ℝ) * probStirlingSecond Y μ n k) ((mgf Y μ t - 1) ^ k) ht
    (hu_an.pow k)
    (fun z hz ↦ (((differentiableOn_complexMGF_ball hY z hz).sub
      (differentiableWithinAt_const 1))).pow k)
    (fun n ↦ by
      rw [TauCeti.taylorSeries_pow hu_an k, hu_ts, ← map_pow]
      have hc := congrArg (PowerSeries.coeff n) (inv_factorial_smul_mgfSeries_sub_one_pow Y μ k)
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hc
      have hc' : PowerSeries.coeff n ((mgfSeries Y μ - 1) ^ k) =
          (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probStirlingSecond Y μ n k) := by
        calc
          PowerSeries.coeff n ((mgfSeries Y μ - 1) ^ k)
            = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ *
                PowerSeries.coeff n ((mgfSeries Y μ - 1) ^ k)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
          _ = _ := by rw [hc]
      rw [PowerSeries.coeff_map, hc', coe_ofRealHom]
      push_cast
      ring)
    (by
      simp only [Pi.pow_apply, u, complexMGF_ofReal]
      push_cast
      rfl)
  exact (hsum.div_const (k.factorial : ℝ)).congr_fun fun _ ↦ by field_simp [hk0]

/-- Convergent exponential generating function of `probBellPoly`:
$\sum_{n=0}^{\infty} \phi_n^Y(x) \frac{t^n}{n!} = \exp\!\left(x (E[e^{t Y}] - 1)\right)$ for
$|t| < r$. -/
theorem hasSum_probBellPoly_div_factorial (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : ℝ) {r t : ℝ} (hr : 0 < r) (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < r) :
    HasSum (fun n : ℕ ↦ probBellPoly Y μ n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (mgf Y μ t - 1))) := by
  have h0 := zero_mem_interior_of_Ioo_subset hr hY
  let u : ℂ → ℂ := fun w ↦ (x : ℂ) * (complexMGF Y μ w - 1)
  have hm_an : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF (by simpa using h0)
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.mul (hm_an.sub analyticAt_const)
  have hu0 : u 0 = 0 := by
    dsimp [u]
    rw [← Complex.ofReal_zero, complexMGF_ofReal, mgf_zero]
    simp
  have hu_ts : TauCeti.taylorSeries u 0 =
      PowerSeries.map Complex.ofRealHom (PowerSeries.C x * (mgfSeries Y μ - 1)) := by
    have heq : u = (fun _ ↦ (x : ℂ)) * (complexMGF Y μ + fun _ ↦ (-1 : ℂ)) :=
      funext fun _ ↦ by simp [u, sub_eq_add_neg]
    rw [heq, TauCeti.taylorSeries_mul analyticAt_const (hm_an.add analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add hm_an analyticAt_const,
      taylorSeries_complexMGF_zero h0, TauCeti.taylorSeries_const, map_mul, PowerSeries.map_C,
      map_sub, map_one, map_neg, map_one, sub_eq_add_neg]
    rfl
  have hc0_r : PowerSeries.constantCoeff (PowerSeries.C x * (mgfSeries Y μ - 1)) = 0 := by
    rw [map_mul, map_sub, constantCoeff_mgfSeries, map_one, sub_self, mul_zero]
  have hts : TauCeti.taylorSeries (fun w ↦ Complex.exp (u w)) 0 =
      PowerSeries.map Complex.ofRealHom
        (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probBellPoly Y μ n x) := by
    rw [taylorSeries_comp_of_eq_zero analyticAt_cexp hu_an hu0, taylorSeries_complex_exp_zero,
      hu_ts, ← subst_exp_probBellPoly Y μ x, map_ofRealHom_subst hc0_r,
      PowerSeries.map_exp Complex.ofRealHom]
  exact real_hasSum_of_complex_ball (h := fun w ↦ Complex.exp (u w))
    (fun n ↦ probBellPoly Y μ n x) (Real.exp (x * (mgf Y μ t - 1))) ht
    (analyticAt_cexp.comp_of_eq hu_an hu0)
    (fun z hz ↦ (Complex.differentiable_exp.differentiableAt.comp_differentiableWithinAt z
      ((differentiableWithinAt_const (x : ℂ)).mul
        ((differentiableOn_complexMGF_ball hY z hz).sub (differentiableWithinAt_const 1)))))
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_map, PowerSeries.coeff_mk, coe_ofRealHom]
      push_cast
      ring)
    (by
      dsimp [u]
      rw [complexMGF_ofReal, Complex.ofReal_exp]
      congr 1
      push_cast
      rfl)

private lemma centralDiff_complexMGF_taylorSeries {Y : Ω → ℝ} {μ : Measure Ω}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) :
    AnalyticAt ℂ (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) -
        complexMGF Y μ ((-1 / 2 : ℂ) * w)) 0 ∧
      TauCeti.taylorSeries
        (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w)) 0 =
        PowerSeries.map Complex.ofRealHom
          (PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
            PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)) := by
  have hm0 : AnalyticAt ℂ (complexMGF Y μ) 0 := analyticAt_complexMGF (by simpa using h0)
  have ha1 : AnalyticAt ℂ (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w)) 0 :=
    hm0.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  have ha2 : AnalyticAt ℂ (fun w : ℂ ↦ complexMGF Y μ ((-1 / 2 : ℂ) * w)) 0 :=
    hm0.comp_of_eq (analyticAt_const.mul analyticAt_id) (mul_zero _)
  refine ⟨ha1.sub ha2, ?_⟩
  have heq : (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) -
      complexMGF Y μ ((-1 / 2 : ℂ) * w)) =
      (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w)) +
        (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ complexMGF Y μ ((-1 / 2 : ℂ) * w)) :=
    funext fun _ ↦ by simp [sub_eq_add_neg]
  rw [heq, TauCeti.taylorSeries_add ha1 (analyticAt_const.mul ha2),
    TauCeti.taylorSeries_mul analyticAt_const ha2, TauCeti.taylorSeries_const,
    taylorSeries_rescale_zero hm0, taylorSeries_rescale_zero hm0, taylorSeries_complexMGF_zero h0]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, coe_ofRealHom]
  push_cast
  ring

private lemma differentiableOn_centralDiff_complexMGF {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ}
    (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) :
    DifferentiableOn ℂ
      (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w))
      (Metric.ball (0 : ℂ) (2 * r)) := by
  have hd := differentiableOn_complexMGF_ball hY
  intro z hz
  have hzn : ‖z‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1 : (1 / 2 : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    linarith
  have h2 : (-1 / 2 : ℂ) * z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_div, norm_neg, norm_one,
      Complex.norm_ofNat]
    linarith
  have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ complexMGF Y μ ((1 / 2 : ℂ) * w)) z :=
    ((hd _ h1).differentiableAt (Metric.isOpen_ball.mem_nhds h1)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ complexMGF Y μ ((-1 / 2 : ℂ) * w)) z :=
    ((hd _ h2).differentiableAt (Metric.isOpen_ball.mem_nhds h2)).comp z
      ((differentiableAt_const _).mul differentiableAt_id)
  exact (hd1.sub hd2).differentiableWithinAt

/-- Convergent exponential generating function of `probCentralFactorialSecond`:
$\sum_{n=0}^{\infty} T^Y(n, k) \frac{t^n}{n!} =
\frac{1}{k!}\left(E[e^{t Y / 2}] - E[e^{-t Y / 2}]\right)^k$ whenever $(-r, r) \subseteq
\mathrm{integrableExpSet}(Y, \mu)$ and $|t| < 2r$. -/
theorem hasSum_probCentralFactorialSecond_div_factorial (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    {r t : ℝ} (hr : 0 < r) (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < 2 * r) :
    HasSum (fun n : ℕ ↦ probCentralFactorialSecond Y μ n k * t ^ n / (n.factorial : ℝ))
      ((mgf Y μ (t / 2) - mgf Y μ (-t / 2)) ^ k / (k.factorial : ℝ)) := by
  have h0 := zero_mem_interior_of_Ioo_subset hr hY
  obtain ⟨hd_an, hd_ts⟩ := centralDiff_complexMGF_taylorSeries h0
  let dC : ℂ → ℂ := fun w ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w)
  let dR : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hsum := real_hasSum_of_complex_ball (h := dC ^ k)
    (fun n ↦ (k.factorial : ℝ) * probCentralFactorialSecond Y μ n k)
    ((mgf Y μ (t / 2) - mgf Y μ (-t / 2)) ^ k) ht (hd_an.pow k)
    (fun z hz ↦ (differentiableOn_centralDiff_complexMGF hY z hz).pow k)
    (fun n ↦ by
      rw [TauCeti.taylorSeries_pow hd_an k, hd_ts, ← map_pow]
      have hc := congrArg (PowerSeries.coeff n) (inv_factorial_smul_centralDiff_mgfSeries_pow Y μ k)
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul] at hc
      change (k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (dR ^ k) = _ at hc
      have hc' : PowerSeries.coeff n (dR ^ k) =
          (k.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * probCentralFactorialSecond Y μ n k) := by
        calc
          PowerSeries.coeff n (dR ^ k)
            = (k.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (dR ^ k)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
          _ = _ := by rw [hc]
      rw [PowerSeries.coeff_map, coe_ofRealHom]
      change ((PowerSeries.coeff (R := ℝ) n (dR ^ k) : ℝ) : ℂ) = _
      rw [hc']
      push_cast
      ring)
    (by
      simp only [Pi.pow_apply, dC]
      have h1 : (1 / 2 : ℂ) * (t : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (-1 / 2 : ℂ) * (t : ℂ) = ((-t / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, complexMGF_ofReal, complexMGF_ofReal]
      push_cast
      rfl)
  exact (hsum.div_const (k.factorial : ℝ)).congr_fun fun _ ↦ by field_simp [hk0]

/-- Convergent exponential generating function of `probCentralBellPoly`:
$\sum_{n=0}^{\infty} B_n^{(c, Y)}(x) \frac{t^n}{n!} =
\exp\!\left(x\left(E[e^{t Y / 2}] - E[e^{-t Y / 2}]\right)\right)$ whenever $(-r, r) \subseteq
\mathrm{integrableExpSet}(Y, \mu)$ and $|t| < 2r$. -/
theorem hasSum_probCentralBellPoly_div_factorial (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ)
    {r t : ℝ} (hr : 0 < r) (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < 2 * r) :
    HasSum (fun n : ℕ ↦ probCentralBellPoly Y μ n x * t ^ n / (n.factorial : ℝ))
      (Real.exp (x * (mgf Y μ (t / 2) - mgf Y μ (-t / 2)))) := by
  have h0 := zero_mem_interior_of_Ioo_subset hr hY
  obtain ⟨hd_an, hd_ts⟩ := centralDiff_complexMGF_taylorSeries h0
  let dC : ℂ → ℂ := fun w ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w)
  let u : ℂ → ℂ := fun w ↦ (x : ℂ) * dC w
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_const.mul hd_an
  have hu0 : u 0 = 0 := by simp [u, dC]
  let dR : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hc0_r : PowerSeries.constantCoeff (PowerSeries.C x * dR) = 0 := by
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := dR), map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  have hu_ts : TauCeti.taylorSeries u 0 =
      PowerSeries.map Complex.ofRealHom (PowerSeries.C x * dR) := by
    change TauCeti.taylorSeries ((fun _ ↦ (x : ℂ)) * dC) 0 = _
    rw [TauCeti.taylorSeries_mul analyticAt_const hd_an, TauCeti.taylorSeries_const, hd_ts,
      map_mul, PowerSeries.map_C]
    rfl
  have hts : TauCeti.taylorSeries (fun w ↦ Complex.exp (u w)) 0 =
      PowerSeries.map Complex.ofRealHom
        (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probCentralBellPoly Y μ n x) := by
    rw [taylorSeries_comp_of_eq_zero analyticAt_cexp hu_an hu0, taylorSeries_complex_exp_zero,
      hu_ts, ← subst_exp_probCentralBellPoly Y μ x, map_ofRealHom_subst hc0_r,
      PowerSeries.map_exp Complex.ofRealHom]
  exact real_hasSum_of_complex_ball (h := fun w ↦ Complex.exp (u w))
    (fun n ↦ probCentralBellPoly Y μ n x)
    (Real.exp (x * (mgf Y μ (t / 2) - mgf Y μ (-t / 2)))) ht
    (analyticAt_cexp.comp_of_eq hu_an hu0)
    (fun z hz ↦ Complex.differentiable_exp.differentiableAt.comp_differentiableWithinAt z
      ((differentiableWithinAt_const (x : ℂ)).mul
        (differentiableOn_centralDiff_complexMGF hY z hz)))
    (fun n ↦ by
      rw [hts, PowerSeries.coeff_map, PowerSeries.coeff_mk, coe_ofRealHom]
      push_cast
      ring)
    (by
      dsimp [u, dC]
      have h1 : (1 / 2 : ℂ) * (t : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (-1 / 2 : ℂ) * (t : ℂ) = ((-t / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, complexMGF_ofReal, complexMGF_ofReal, Complex.ofReal_exp]
      congr 1
      push_cast
      rfl)

/-- Sum-equality (`tsum`) form of the exponential generating function of `probCentralBellPoly`. -/
theorem tsum_probCentralBellPoly_div_factorial (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ)
    {r t : ℝ} (hr : 0 < r) (hY : Set.Ioo (-r) r ⊆ integrableExpSet Y μ) (ht : |t| < 2 * r) :
    (∑' n : ℕ, probCentralBellPoly Y μ n x * t ^ n / (n.factorial : ℝ)) =
      Real.exp (x * (mgf Y μ (t / 2) - mgf Y μ (-t / 2))) :=
  (hasSum_probCentralBellPoly_div_factorial Y μ x hr hY ht).tsum_eq

/-- Local convergent exponential generating function of `probCentralFubiniPoly` around $t = 0$:
whenever $0 \in \mathrm{interior}(\mathrm{integrableExpSet}(Y, \mu))$, there exists $\delta > 0$
such that $\sum_{n=0}^{\infty} F_n^{(c, Y)}(x) \frac{t^n}{n!} =
\left(1 - x\left(E[e^{t Y / 2}] - E[e^{-t Y / 2}]\right)\right)^{-1}$ for all $|t| < \delta$. -/
theorem exists_hasSum_probCentralFubiniPoly_div_factorial (Y : Ω → ℝ) (μ : Measure Ω)
    (hY : (0 : ℝ) ∈ interior (integrableExpSet Y μ)) (x : ℝ) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦ probCentralFubiniPoly Y μ n x * t ^ n / (n.factorial : ℝ))
        ((1 - x * (mgf Y μ (t / 2) - mgf Y μ (-t / 2)))⁻¹) := by
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hY)
  have hIoo : Set.Ioo (-r0) r0 ⊆ integrableExpSet Y μ := fun u hu ↦ by
    apply hr0_sub
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact abs_lt.mpr hu
  obtain ⟨hd_an, hd_ts⟩ := centralDiff_complexMGF_taylorSeries hY
  let q : ℂ → ℂ := fun w ↦ 1 - (x : ℂ) *
    (complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w))
  have hq_an : AnalyticAt ℂ q 0 := analyticAt_const.sub (analyticAt_const.mul hd_an)
  have hq0 : q 0 = 1 := by simp [q]
  have hq_ne : ∀ᶠ w in 𝓝 (0 : ℂ), q w ≠ 0 :=
    hq_an.continuousAt.eventually (isOpen_ne.mem_nhds (by simp [hq0]))
  obtain ⟨ε, hε_pos, hε_ne⟩ := Metric.mem_nhds_iff.mp hq_ne
  let δ : ℝ := min (2 * r0) ε
  have hδ_pos : 0 < δ := lt_min (by positivity) hε_pos
  let f : ℂ → ℂ := fun w ↦ (q w)⁻¹
  have hf_an : AnalyticAt ℂ f 0 := hq_an.inv (by simp [hq0])
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) δ) := by
    intro z hz
    have hzn : ‖z‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hz2 : z ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hzn (min_le_right _ _)
    have hqd : DifferentiableWithinAt ℂ q (Metric.ball (0 : ℂ) δ) z :=
      (differentiableWithinAt_const 1).sub ((differentiableWithinAt_const (x : ℂ)).mul
        ((differentiableOn_centralDiff_complexMGF hIoo).mono
          (Metric.ball_subset_ball (min_le_left _ _)) z hz))
    exact hqd.inv (hε_ne hz2)
  let dR : ℝ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℝ) (mgfSeries Y μ) -
    PowerSeries.rescale (-1 / 2 : ℝ) (mgfSeries Y μ)
  have hq_ts : TauCeti.taylorSeries q 0 =
      PowerSeries.map Complex.ofRealHom (1 - PowerSeries.C x * dR) := by
    have heq : q = (fun _ ↦ (1 : ℂ)) + (fun _ ↦ -(x : ℂ)) *
        (fun w ↦ complexMGF Y μ ((1 / 2 : ℂ) * w) - complexMGF Y μ ((-1 / 2 : ℂ) * w)) :=
      funext fun _ ↦ by simp [q, sub_eq_add_neg, neg_mul]
    rw [heq, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul hd_an),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_mul analyticAt_const hd_an,
      TauCeti.taylorSeries_const, hd_ts]
    simp only [dR, map_sub, map_one, map_mul, PowerSeries.map_C, coe_ofRealHom, map_neg]
    ring
  have hprod_ev : q * f =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hq_ne] with w hw
    exact mul_inv_cancel₀ hw
  have hmul_ts : PowerSeries.map Complex.ofRealHom (1 - PowerSeries.C x * dR) *
      TauCeti.taylorSeries f 0 = 1 := by
    rw [← hq_ts, ← TauCeti.taylorSeries_mul hq_an hf_an, TauCeti.taylorSeries_congr hprod_ev,
      TauCeti.taylorSeries_const, map_one]
  have hconst_r : PowerSeries.constantCoeff (1 - PowerSeries.C x * dR) = 1 := by
    rw [map_sub, map_one, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := dR),
      map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  have hunit_r : (1 - PowerSeries.C x * dR) *
      PowerSeries.invOfUnit (1 - PowerSeries.C x * dR) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 hconst_r
  have hunit_c : PowerSeries.map Complex.ofRealHom
        (PowerSeries.invOfUnit (1 - PowerSeries.C x * dR) 1) *
      PowerSeries.map Complex.ofRealHom (1 - PowerSeries.C x * dR) = 1 := by
    rw [mul_comm, ← map_mul, hunit_r, map_one]
  have hf_ts : TauCeti.taylorSeries f 0 =
      PowerSeries.map Complex.ofRealHom
        (PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * probCentralFubiniPoly Y μ n x) := by
    rw [← invOfUnit_one_sub_centralDiff_mgfSeries Y μ x, ← one_mul (TauCeti.taylorSeries f 0),
      ← hunit_c, mul_assoc, hmul_ts, mul_one]
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  exact real_hasSum_of_complex_ball (h := f) (fun n ↦ probCentralFubiniPoly Y μ n x)
    ((1 - x * (mgf Y μ (t / 2) - mgf Y μ (-t / 2)))⁻¹) ht hf_an hf_diff
    (fun n ↦ by
      rw [hf_ts, PowerSeries.coeff_map, PowerSeries.coeff_mk, coe_ofRealHom]
      push_cast
      ring)
    (by
      dsimp [f, q]
      have h1 : (1 / 2 : ℂ) * (t : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
      have h2 : (-1 / 2 : ℂ) * (t : ℂ) = ((-t / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, complexMGF_ofReal, complexMGF_ofReal]
      push_cast
      rfl)

end ProbabilisticAnalytic

end Papers.arxiv_2403_00468
