module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.LSeries.HardyZ
public import Papers.arxiv_2411_05573.Z1Function

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Critical-Line Zero Confinement and Local Extrema Interlacing for `Z₁(s)`

Under the Riemann Hypothesis, this module establishes off-line zero confinement and finiteness in
the vertical strip `-1 ≤ Re s ≤ 2`, `0 < Im s` for the Conrey–Ghosh function `Z₁(s)`, together
with strict monotonicity of `hardyZ' / hardyZ` between critical-line zeros of `hardyZ` and the
resulting unique simple local extremum of `|ζ(1 / 2 + i t)|`.

Each result is proved conditionally as `*_of_rh` under `(hRH : RiemannHypothesis)` using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and instantiated
unconditionally as the headline theorem using `RiemannZeta.riemannHypothesis`.

## Main declarations

* `Papers.arxiv_2411_05573.Z1_re_eq_half_of_im_ge_of_rh`,
  `Papers.arxiv_2411_05573.Z1_re_eq_half_of_im_ge`.
* `Papers.arxiv_2411_05573.abs_re_sub_half_le_one_ninth_of_Z1_eq_zero_of_rh`,
  `Papers.arxiv_2411_05573.abs_re_sub_half_le_one_ninth_of_Z1_eq_zero`.
* `Papers.arxiv_2411_05573.finite_Z1_zeros_re_ne_half_strip_of_rh`,
  `Papers.arxiv_2411_05573.finite_Z1_zeros_re_ne_half_strip`.
* `Papers.arxiv_2411_05573.Z1_zeros_re_ne_half_strip_card_le_log_of_rh`,
  `Papers.arxiv_2411_05573.Z1_zeros_re_ne_half_strip_card_le_log`.
* `Papers.arxiv_2411_05573.deriv_deriv_hardyZ_div_hardyZ_neg_of_rh`,
  `Papers.arxiv_2411_05573.deriv_deriv_hardyZ_div_hardyZ_neg`.
* `Papers.arxiv_2411_05573.existsUnique_local_extremum_between_zeros_of_rh`,
  `Papers.arxiv_2411_05573.existsUnique_local_extremum_between_zeros`.

## Source correspondence

`main.tex` (Hughes–Lugmayer–Pearce-Crump): `\label{lem:CGLemma}`
(3)–(4) (`Z1_re_eq_half_of_im_ge`, `abs_re_sub_half_le_one_ninth_of_Z1_eq_zero`,
`finite_Z1_zeros_re_ne_half_strip`, `Z1_zeros_re_ne_half_strip_card_le_log`) and the
critical-line interlacing argument (`deriv_deriv_hardyZ_div_hardyZ_neg`,
`existsUnique_local_extremum_between_zeros`).

## Formalization Notes

None.
-/

public section

open Complex ComplexConjugate Filter Metric Real Set Topology
open PaperLib

namespace Papers.arxiv_2411_05573

/-! ### Internal analyticity, symmetry, and geometry helpers -/

private lemma hasDerivAt_conj_of_conj_symm {f : ℂ → ℂ} {s : ℂ}
    (hf : DifferentiableAt ℂ f (conj s)) (hsym : ∀ z : ℂ, f (conj z) = conj (f z)) :
    HasDerivAt f (conj (deriv f (conj s))) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmap : Tendsto (starRingEnd ℂ) (𝓝[≠] s) (𝓝[≠] (conj s)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_conj.tendsto s).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with z hz h; exact hz ((starRingEnd ℂ).injective h))
  refine (((Complex.continuous_conj.tendsto (deriv f (conj s))).comp
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)).comp hmap).congr fun z ↦ ?_
  simp only [Function.comp_apply, slope_def_field, hsym, ← map_sub, ← map_div₀,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma Gammaℝ_ne_zero_iff {s : ℂ} : Gammaℝ s ≠ 0 ↔ ∀ n : ℕ, s ≠ -(2 * (n : ℂ)) := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff, not_exists]
private lemma Gammaℝ_ne_zero_of_im_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 :=
  Gammaℝ_ne_zero_iff.mpr fun n hn ↦ hs (by rw [hn]; simp)
private lemma Gammaℝ_ne_zero_of_neg_two_lt_re {s : ℂ} (hs0 : s ≠ 0) (hre : -2 < s.re) :
    Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_iff.mpr fun n hn ↦ by
  rcases n with _ | m
  · exact hs0 (by simpa using hn)
  · have h := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at h
    linarith [show (1 : ℝ) ≤ (m + 1 : ℕ) by exact_mod_cast Nat.succ_pos m]
private lemma analyticAt_Gammaℝ {s : ℂ} (hGs : Gammaℝ s ≠ 0) : AnalyticAt ℂ Gammaℝ s := by
  have h := (Complex.differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hGs)
  rwa [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext fun z ↦ inv_inv _] at h
private lemma eventually_Gammaℝ_one_sub_ne_zero {s : ℂ} (hG1s : Gammaℝ (1 - s) ≠ 0) :
    ∀ᶠ z in 𝓝 s, Gammaℝ (1 - z) ≠ 0 :=
  ((analyticAt_Gammaℝ hG1s).comp (analyticAt_const.sub analyticAt_id)).continuousAt.eventually_ne
    hG1s
private lemma analyticAt_riemannZeta {s : ℂ} (hs1 : s ≠ 1) : AnalyticAt ℂ riemannZeta s :=
  (DifferentiableOn.analyticOnNhd
    (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) s hs1
private lemma half_add_I_ne_one (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h; simp at this
private lemma Gammaℝ_half_add_I_ne_zero (t : ℝ) : Gammaℝ ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
private lemma Gammaℝ_one_sub_half_add_I_ne_zero (t : ℝ) :
    Gammaℝ (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) ≠ 0 :=
  Complex.Gammaℝ_ne_zero_of_re_pos (by simp; norm_num)
private lemma hasDerivAt_comp_criticalLine {f : ℂ → ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f ((1 / 2 : ℂ) + (t : ℂ) * I)) :
    HasDerivAt (fun u : ℝ ↦ f ((1 / 2 : ℂ) + (u : ℂ) * I))
      (deriv f ((1 / 2 : ℂ) + (t : ℂ) * I) * I) t := by
  have hline : HasDerivAt (fun w : ℂ ↦ (1 / 2 : ℂ) + w * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (1 / 2 : ℂ)
  exact (hf.hasDerivAt.comp (t : ℂ) hline).comp_ofReal
private lemma digamma_conj (s : ℂ) : Complex.digamma (conj s) = conj (Complex.digamma s) := by
  by_cases hs : ∀ m : ℕ, s ≠ -(m : ℂ)
  · have hd := hasDerivAt_conj_of_conj_symm (s := conj s)
      (by simpa using Complex.differentiableAt_Gamma _ hs) Complex.Gamma_conj
    rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hd.deriv, Complex.conj_conj,
      Complex.Gamma_conj, map_div₀]
  · push Not at hs; obtain ⟨m, rfl⟩ := hs
    simp [Complex.digamma_def, logDeriv_apply, Complex.Gamma_neg_nat_eq_zero m]
private lemma analyticAt_digamma_of_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) :
    AnalyticAt ℂ Complex.digamma z :=
  (TauCeti.analyticOnNhd_logGamma.deriv z hz).congr <| by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw; exact TauCeti.deriv_logGamma hw
private lemma not_trivial_zero_of_im_pos {s : ℂ} (hs : 0 < s.im) :
    ¬∃ n : ℕ, s = -2 * (↑n + 1) := by
  rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp at this; linarith
private lemma one_sub_cos_one_fifth_pos : 0 < 1 - Real.cos (1 / 5) := by
  have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num : (0 : ℝ) < 1 / 5)
  simp only [Real.cos_zero] at this; linarith
private lemma abs_arg_le_pi_sub_one_fifth {z : ℂ} (hre : -z.re ≤ 4 * |z.im|) (him : z.im ≠ 0) :
    |z.arg| ≤ Real.pi - 1 / 5 := by
  have hz0 : z ≠ 0 := fun h ↦ him (by simp [h]); have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  by_cases hre0 : 0 ≤ z.re
  · exact (Complex.abs_arg_le_pi_div_two_iff.mpr hre0).trans (by linarith [Real.pi_gt_three])
  · push Not at hre0
    have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hsq : (-z.re) ^ 2 ≤ (49 / 50 * ‖z‖) ^ 2 := by
      nlinarith [abs_nonneg z.im, sq_abs z.im, sq_nonneg z.re]
    have hle_norm : -z.re ≤ Real.cos (1 / 5) * ‖z‖ :=
      (by nlinarith [sq_nonneg ((-z.re) - 49 / 50 * ‖z‖)] : -z.re ≤ 49 / 50 * ‖z‖).trans <|
        mul_le_mul_of_nonneg_right
          (by linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 5 : ℝ))]) hnorm_pos.le
    have hcos_le : Real.cos (Real.pi - 1 / 5) ≤ Real.cos |z.arg| := by
      rw [Real.cos_pi_sub, Real.cos_abs, Complex.cos_arg hz0, le_div_iff₀ hnorm_pos]; linarith
    by_contra hgt; push Not at hgt
    linarith [Real.strictAntiOn_cos ⟨by linarith [Real.pi_gt_three], by linarith⟩
      ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ hgt]
private lemma norm_digamma_sub_log_le_of_re_bd {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hre : -w.re ≤ 4 * |w.im|) (him : w.im ≠ 0) (hrw : r ≤ ‖w‖) :
    ‖Complex.digamma w - Complex.log w‖ ≤ (1 + 4 / (1 - Real.cos (1 / 5)) ^ 2) / r :=
  (Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := 1 / 5) (by norm_num)
    (by linarith [Real.pi_gt_three]) (abs_arg_le_pi_sub_one_fifth hre him)).trans <|
    div_le_div_of_nonneg_left (by have := one_sub_cos_one_fifth_pos; positivity) hr hrw
private lemma abs_re_sub_le_norm {w z : ℂ} {r : ℝ} (h : ‖w - z‖ ≤ r) : |w.re - z.re| ≤ r :=
  (show |w.re - z.re| ≤ ‖w - z‖ by simpa [sub_re] using Complex.abs_re_le_norm (w - z)).trans h
private lemma abs_im_sub_le_norm {w z : ℂ} {r : ℝ} (h : ‖w - z‖ ≤ r) : |w.im - z.im| ≤ r :=
  (show |w.im - z.im| ≤ ‖w - z‖ by simpa [sub_im] using Complex.abs_im_le_norm (w - z)).trans h
private lemma one_sub_criticalLine_div_two (t : ℝ) :
    (1 - ((1 / 2 : ℂ) + (t : ℂ) * I)) / 2 = conj (((1 / 2 : ℂ) + (t : ℂ) * I) / 2) := by
  apply Complex.ext; · simp [Complex.conj_ofNat]; norm_num
  · simp [Complex.conj_ofNat]
private lemma add_conj_eq_two_re (z : ℂ) : conj z + z = 2 * (z.re : ℂ) := by
  apply Complex.ext; · simp; ring
  · simp

/-! ### Off-line zero confinement under the Riemann Hypothesis -/

private lemma exists_norm_deriv_digamma_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 2 → 4 ≤ z.im → ‖deriv Complex.digamma z‖ ≤ C / z.im := by
  set C₀ : ℝ := 1 + 4 / (1 - Real.cos (1 / 5)) ^ 2
  have hC₀_pos : 0 < C₀ := by have := one_sub_cos_one_fifth_pos; dsimp [C₀]; positivity
  refine ⟨4 * C₀ / 3 + 1, by positivity, fun z hre him ↦ ?_⟩
  set g : ℂ → ℂ := fun w ↦ Complex.digamma w - Complex.log w
  have hslit_cl : ∀ w ∈ closedBall z 1, w ∈ slitPlane := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm] at hw
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inr (by linarith [(abs_le.mp (abs_im_sub_le_norm hw)).1]))
  have hdiff : DiffContOnCl ℂ g (ball z 1) := DifferentiableOn.diffContOnCl fun w hw ↦ by
    have hsl := hslit_cl w (closure_ball z one_ne_zero ▸ hw)
    exact ((analyticAt_digamma_of_mem_slitPlane hsl).differentiableAt.sub
      (Complex.differentiableAt_log hsl)).differentiableWithinAt
  have hsphere : ∀ w ∈ sphere z 1, ‖g w‖ ≤ (4 * C₀ / 3) / z.im := fun w hw ↦ by
    rw [mem_sphere_iff_norm] at hw
    have hw_re := abs_re_sub_le_norm hw.le; have hw_im := abs_im_sub_le_norm hw.le
    have him_w : 3 ≤ w.im := by linarith [(abs_le.mp hw_im).1]
    have hnorm_w : (3 / 4) * z.im ≤ ‖w‖ := by
      have h1 := Complex.abs_im_le_norm w; rw [abs_of_pos (by linarith)] at h1
      linarith [(abs_le.mp hw_im).1]
    exact (norm_digamma_sub_log_le_of_re_bd (by positivity) (by
      rw [abs_of_pos (by linarith)]; linarith [(abs_le.mp hw_re).1, (abs_le.mp hre).1])
      (by linarith) hnorm_w).trans_eq (by ring)
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdiff hsphere
  rw [div_one] at hcauchy; have hz_slit := hslit_cl z (mem_closedBall_self zero_le_one)
  have hdg := ((analyticAt_digamma_of_mem_slitPlane hz_slit).differentiableAt.hasDerivAt.fun_sub
    (Complex.hasDerivAt_log hz_slit)).deriv
  have hinv_le : ‖z⁻¹‖ ≤ 1 / z.im := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by linarith)
      (by simpa [abs_of_pos (by linarith : 0 < z.im)] using Complex.abs_im_le_norm z)
  rw [show deriv Complex.digamma z = deriv g z + z⁻¹ by rw [hdg]; ring]
  exact (norm_add_le _ _).trans ((add_le_add hcauchy hinv_le).trans_eq (by ring))

private lemma zetaZeroCount_two_mul_ge {t : ℝ} (ht : 500 ≤ t) :
    (t / 16) * Real.log t ≤ (Complex.zetaZeroCount (2 * t) : ℝ) := by
  have hback := Complex.abs_zetaZeroCount_sub_main_le (by linarith : (10 : ℝ) ≤ 2 * t)
  have he1_hi : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have he1_lo : (2.71 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog_pie : Real.log (Real.pi * Real.exp 1) ≤ 3 := by
    have h3 : (2.71 : ℝ) ^ 3 ≤ Real.exp 3 :=
      (pow_le_pow_left₀ (by norm_num) he1_lo 3).trans_eq (by rw [← Real.exp_nat_mul]; norm_num)
    exact (Real.log_le_log (by positivity)
      (by nlinarith [Real.pi_lt_d2, Real.pi_pos, Real.exp_pos 1] :
        Real.pi * Real.exp 1 ≤ Real.exp 3)).trans_eq (Real.log_exp 3)
  have hlog_t_ge : 6 ≤ Real.log t := (Real.log_exp 6).symm.trans_le <|
    Real.log_le_log (Real.exp_pos 6) <|
      ((by rw [← Real.exp_nat_mul]; norm_num : Real.exp 6 = (Real.exp 1) ^ 6).trans_le <|
        (pow_le_pow_left₀ (Real.exp_pos 1).le he1_hi 6).trans (by norm_num)).trans ht
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_log zero_lt_two (by linarith)).trans_eq (Real.log_exp 1)
  have hmain_ge : (t / 8) * Real.log t ≤ Complex.riemannVonMangoldtMain (2 * t) := by
    rw [Complex.riemannVonMangoldtMain_eq,
      show 2 * t / (2 * Real.pi) = t / Real.pi by field_simp [Real.pi_ne_zero],
      show 2 * t / (2 * Real.pi * Real.exp 1) = t / (Real.pi * Real.exp 1) by
        field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne'],
      Real.log_div (by linarith) (by positivity)]
    have hpi4 : t / 4 ≤ t / Real.pi :=
      div_le_div_of_nonneg_left (by linarith) Real.pi_pos (by linarith [Real.pi_lt_four])
    linarith [mul_le_mul hpi4
      (by linarith : (1 / 2) * Real.log t ≤ Real.log t - Real.log (Real.pi * Real.exp 1))
      (by linarith) (by positivity)]
  have herr_le : 5 * Real.log (2 * t) + 22 ≤ 10 * Real.log t := by
    rw [Real.log_mul two_ne_zero (by linarith)]; linarith
  nlinarith [(abs_le.mp hback).1]

private lemma tsum_zetaZero_ge_of_Ioo_bound {t c : ℝ} (ht : 500 ≤ t) (hc : 0 ≤ c)
    {f : Complex.ZetaZeroIdx → ℝ} (hf_sum : Summable f) (hf_nn : ∀ i, 0 ≤ f i)
    (hf_bd : ∀ i : Complex.ZetaZeroIdx,
      0 < (Complex.zetaZeroVal i).im → (Complex.zetaZeroVal i).im < 2 * t → c ≤ f i) :
    ((t / 16) * Real.log t) * c ≤ ∑' i : Complex.ZetaZeroIdx, f i := by
  set F : Finset Complex.ZetaZeroIdx := (Complex.finite_zetaZeroIdx_im_mem_Ioo 0 (2 * t)).toFinset
  have h1 : (Complex.zetaZeroCount (2 * t) : ℝ) * c ≤ ∑ i ∈ F, f i := by
    rw [Complex.zetaZeroCount_eq_card, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi ↦ by
      have him : 0 < (Complex.zetaZeroVal i).im ∧ (Complex.zetaZeroVal i).im < 2 * t := by
        simpa [F, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo] using hi
      exact hf_bd i him.1 him.2
  exact ((mul_le_mul_of_nonneg_right (zetaZeroCount_two_mul_ge ht) hc).trans h1).trans
    (hf_sum.sum_le_tsum F fun i _ ↦ hf_nn i)

private lemma zetaZeroVal_re_eq_half_of_RH (hRH : RiemannHypothesis)
    (i : Complex.ZetaZeroIdx) : (Complex.zetaZeroVal i).re = 1 / 2 := by
  have hstrip := Complex.zetaZeroVal_mem_criticalStrip i
  have hne1 : Complex.zetaZeroVal i ≠ 1 := fun h ↦ by simp [h] at hstrip
  refine hRH (Complex.zetaZeroVal i)
    ((Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hstrip.1 hne1).mp
      (Complex.zetaEntireCompletion_zetaZeroVal i)) ?_ hne1
  rintro ⟨n, hn⟩; have hre := congrArg Complex.re hn
  simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im,
    natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n, hstrip.1]

private lemma re_logDeriv_xi_ge_of_RH (hRH : RiemannHypothesis) {δ t : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 3 / 2) (ht : 500 ≤ t) :
    (1 / 64 : ℝ) * δ * Real.log t / t ≤
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion
        (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)).re := by
  set s : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := fun h0 ↦ by
    have hζ := (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
      (by simp [s]; linarith) hs1).mp h0
    have hhalf := hRH s hζ
      (by rintro ⟨n, hn⟩; have := congrArg Complex.im hn; simp [s] at this; linarith) hs1
    simp [s] at hhalf; linarith
  have hsum := Complex.summable_zetaZero_pair hξ
  have hre_eq : (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re = (1 / 2 : ℝ) *
      ∑' i : Complex.ZetaZeroIdx,
        ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re := by
    rw [Complex.logDeriv_zetaEntireCompletion_eq_half_tsum hξ,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    congr 1; simpa [Complex.reCLM_apply] using Complex.reCLM.map_tsum hsum
  have htsum_ge := tsum_zetaZero_ge_of_Ioo_bound ht (by positivity : 0 ≤ δ / (2 * t ^ 2))
    (show Summable fun i ↦ ((s - Complex.zetaZeroVal i)⁻¹ + (s - (1 - Complex.zetaZeroVal i))⁻¹).re
      from Complex.reCLM.summable hsum)
    (fun i ↦ by
      have hρ := zetaZeroVal_re_eq_half_of_RH hRH i; rw [add_re, Complex.inv_re, Complex.inv_re]
      exact add_nonneg (div_nonneg (by simp [s, hρ]; linarith) (Complex.normSq_nonneg _))
        (div_nonneg (by simp [s, hρ]; linarith) (Complex.normSq_nonneg _)))
    (fun i hlo hhi ↦ by
      have hρ := zetaZeroVal_re_eq_half_of_RH hRH i
      have hnsq_le : Complex.normSq (s - Complex.zetaZeroVal i) ≤ 2 * t ^ 2 := by
        rw [Complex.normSq_apply, show (s - Complex.zetaZeroVal i).re = δ by simp [s, hρ],
          show (s - Complex.zetaZeroVal i).im = t - (Complex.zetaZeroVal i).im by simp [s]]
        nlinarith
      have hnsq_pos : 0 < Complex.normSq (s - Complex.zetaZeroVal i) := Complex.normSq_pos.mpr
        fun h0 ↦ by have := congrArg Complex.re h0; simp [s, hρ] at this; linarith
      rw [add_re, Complex.inv_re, Complex.inv_re,
        show (s - Complex.zetaZeroVal i).re = δ by simp [s, hρ]]
      linarith [div_le_div_of_nonneg_left hδ0.le hnsq_pos hnsq_le,
        div_nonneg (show 0 ≤ (s - (1 - Complex.zetaZeroVal i)).re by simp [s, hρ]; linarith)
          (Complex.normSq_nonneg (s - (1 - Complex.zetaZeroVal i)))])
  rw [hre_eq]
  exact ((by field_simp [show t ≠ 0 by linarith]; ring : (1 / 64 : ℝ) * δ * Real.log t / t =
    (1 / 2) * (((t / 16) * Real.log t) * (δ / (2 * t ^ 2))))).trans_le
    (mul_le_mul_of_nonneg_left htsum_ge (by norm_num))

private lemma Z1_ne_zero_of_half_lt_re_le_two (hRH : RiemannHypothesis) :
    ∃ T₁ : ℝ, 500 ≤ T₁ ∧ ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 2 → T₁ ≤ s.im → Z1 s ≠ 0 := by
  obtain ⟨Cψ, hCψ, hderiv_ψ⟩ := exists_norm_deriv_digamma_le
  set T₁ : ℝ := max 500 (Real.exp (64 * (Cψ / 2 + 2)))
  refine ⟨T₁, le_max_left _ _, fun s hre_lo hre_hi him ↦ ?_⟩
  set δ : ℝ := s.re - 1 / 2; set t : ℝ := s.im
  have ht500 : 500 ≤ t := (le_max_left _ _).trans him; have ht_pos : 0 < t := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ : δ ≤ 3 / 2 := by dsimp [δ]; linarith
  have hlog_ge : 64 * (Cψ / 2 + 2) ≤ Real.log t :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans him))
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hζ : riemannZeta s ≠ 0 := fun h0 ↦ by
    linarith [hRH s h0 (not_trivial_zero_of_im_pos ht_pos) hs1]
  have hid := congrArg Complex.re (Z1_div_riemannZeta_sub_logDeriv_xi
    (Gammaℝ_ne_zero_of_im_ne_zero ht_pos.ne')
    (Gammaℝ_ne_zero_of_im_ne_zero (by simp; linarith)) hs1 hζ)
  have hxi_ge : (1 / 64 : ℝ) * δ * Real.log t / t ≤
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion s).re := by
    rw [show s = ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I by apply Complex.ext <;> simp [δ, t]]
    exact re_logDeriv_xi_ge_of_RH hRH hδ0 hδ ht500
  have hrat_le : |(s⁻¹).re + ((s - 1)⁻¹).re| ≤ 3 * δ / t ^ 2 := by
    set D₁ : ℝ := (1 / 2 + δ) ^ 2 + t ^ 2; set D₂ : ℝ := (-1 / 2 + δ) ^ 2 + t ^ 2
    have hsum_eq : (s⁻¹).re + ((s - 1)⁻¹).re = 2 * δ * (t ^ 2 + δ ^ 2 - 1 / 4) / (D₁ * D₂) := by
      rw [Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply, sub_re,
        one_re, sub_im, one_im, sub_zero, show s.re = 1 / 2 + δ by simp [δ], show s.im = t by rfl]
      dsimp only [D₁, D₂]; field_simp [show D₁ ≠ 0 by positivity, show D₂ ≠ 0 by positivity]; ring
    rw [hsum_eq, abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) (by nlinarith))
      (by positivity))]
    have hnum : 2 * δ * (t ^ 2 + δ ^ 2 - 1 / 4) ≤ 3 * δ * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left
        (by nlinarith : 2 * (t ^ 2 + δ ^ 2 - 1 / 4) ≤ 3 * t ^ 2) hδ0.le]
    exact (div_le_div₀ (by positivity) hnum (by positivity : (0 : ℝ) < t ^ 4)
      (by dsimp [D₁, D₂]; nlinarith [sq_nonneg t])).trans_eq (by field_simp [ht_pos.ne'])
  have hdig_le : |((1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re| ≤
      (Cψ / 2) * δ / t := by
    set φ : ℝ → ℂ := fun x ↦ Complex.digamma ((x : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
    have hφ_deriv : ∀ x ∈ Icc (1 / 4 - δ / 2) (1 / 4 + δ / 2),
        DifferentiableAt ℝ φ x ∧ ‖deriv φ x‖ ≤ 2 * Cψ / t := fun x hx ↦ by
      set z : ℂ := (x : ℂ) + ((t / 2 : ℝ) : ℂ) * I
      have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [z]; linarith))
      have hline : HasDerivAt (fun w : ℂ ↦ w + ((t / 2 : ℝ) : ℂ) * I) 1 (x : ℂ) := by
        simpa using (hasDerivAt_id' (x : ℂ)).add_const (((t / 2 : ℝ) : ℂ) * I)
      have hcomp : HasDerivAt φ (deriv Complex.digamma z * 1) x :=
        ((analyticAt_digamma_of_mem_slitPlane hz_slit).differentiableAt.hasDerivAt.comp
          (x : ℂ) hline).comp_ofReal
      refine ⟨hcomp.differentiableAt, ?_⟩; rw [hcomp.deriv, mul_one]
      have hbd := hderiv_ψ z (by rw [show z.re = x by simp [z], abs_le]; constructor <;>
        linarith [hx.1, hx.2]) (by simp [z]; linarith)
      exact (by simpa [z] using hbd : ‖deriv Complex.digamma z‖ ≤ Cψ / (t / 2)).trans_eq (by ring)
    have hmvt := (convex_Icc (1 / 4 - δ / 2) (1 / 4 + δ / 2)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (hφ_deriv x hx).1) (fun x hx ↦ (hφ_deriv x hx).2)
      (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
    rw [show ‖(1 / 4 - δ / 2 : ℝ) - (1 / 4 + δ / 2)‖ = δ by rw [Real.norm_eq_abs,
      show (1 / 4 - δ / 2 : ℝ) - (1 / 4 + δ / 2) = -δ by ring, abs_neg, abs_of_pos hδ0]] at hmvt
    have hconj_eq : (Complex.digamma ((1 - s) / 2)).re = (φ (1 / 4 - δ / 2)).re := by
      dsimp only [φ]
      rw [show (((1 / 4 - δ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) = conj ((1 - s) / 2) by
        apply Complex.ext; · simp [δ, Complex.conj_ofNat]; ring
        · simp [t, Complex.conj_ofNat], digamma_conj, Complex.conj_re]
    have hs2_eq : s / 2 = (((1 / 4 + δ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) := by
      apply Complex.ext; · simp [δ]; ring
      · simp [t]
    rw [show ((1 / 4 : ℂ) * (Complex.digamma ((1 - s) / 2) - Complex.digamma (s / 2))).re =
        (1 / 4 : ℝ) * (φ (1 / 4 - δ / 2) - φ (1 / 4 + δ / 2)).re by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, sub_re,
        sub_re, hconj_eq, hs2_eq], abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hmvt) (by norm_num)).trans_eq
      (by ring)
  have hrat_t : 3 * δ / t ^ 2 ≤ δ / t := by
    rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) ht_pos]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 3 * t ≤ t ^ 2) hδ0.le]
  have hre_pos : 0 < (Z1 s / riemannZeta s).re := by
    simp only [sub_re, add_re, neg_re] at hid
    have h3 : (Cψ / 2) * δ / t + 2 * (δ / t) ≤ (1 / 64 : ℝ) * δ * Real.log t / t :=
      (by ring : (Cψ / 2) * δ / t + 2 * (δ / t) = (1 / 64 : ℝ) * δ / t *
        (64 * (Cψ / 2 + 2))).trans_le ((mul_le_mul_of_nonneg_left hlog_ge
          (show 0 ≤ (1 / 64 : ℝ) * δ / t by positivity)).trans_eq (by ring))
    have hdt : 0 < δ / t := div_pos hδ0 ht_pos
    linarith [(abs_le.mp hrat_le).2, (abs_le.mp hdig_le).1]
  intro hZ1; rw [hZ1, zero_div, zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

private lemma norm_cot_le_three_of_im_ge {z : ℂ} (hz : 1 ≤ z.im) : ‖Complex.cot z‖ ≤ 3 := by
  have hn1 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have hn2 : ‖Complex.exp (-z * I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hratio : Real.exp (-z.im) ≤ (1 / 3) * Real.exp z.im := by
    have he2 : (3 : ℝ) ≤ Real.exp (2 * z.im) := (by norm_num : (3 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans <|
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9] :
        (2.71 : ℝ) ≤ Real.exp 1) 2).trans <| (by rw [← Real.exp_nat_mul]; norm_num :
          (Real.exp 1) ^ 2 = Real.exp 2).trans_le (Real.exp_le_exp.mpr (by linarith))
    linarith [mul_le_mul_of_nonneg_right he2 (Real.exp_pos (-z.im)).le,
      show Real.exp (2 * z.im) * Real.exp (-z.im) = Real.exp z.im by
        rw [← Real.exp_add]; ring_nf]
  have hnum : ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ ≤ 2 * Real.exp z.im := by
    linarith [norm_add_le (Complex.exp (z * I)) (Complex.exp (-z * I)), hn1, hn2, Real.exp_pos z.im]
  have hden : (2 / 3) * Real.exp z.im ≤ ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ := by
    linarith [norm_sub_norm_le (Complex.exp (-z * I)) (Complex.exp (z * I)), hn1, hn2]
  rw [Complex.cot, Complex.cos, Complex.sin, norm_div, norm_div, norm_div, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_ofNat,
    show ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ / 2 /
        (‖Complex.exp (-z * I) - Complex.exp (z * I)‖ / 2) =
      ‖Complex.exp (z * I) + Complex.exp (-z * I)‖ /
        ‖Complex.exp (-z * I) - Complex.exp (z * I)‖ by field_simp]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (by field_simp [(Real.exp_pos z.im).ne'])

private lemma Z1_ne_zero_of_two_le_re :
    ∃ T₂ : ℝ, 100 ≤ T₂ ∧ ∀ s : ℂ, 2 ≤ s.re → T₂ ≤ s.im → Z1 s ≠ 0 := by
  set M₂ : ℝ := max 0 (-logDeriv riemannZeta 2).re
  set T₂ : ℝ := max 100 (2 * Real.exp (2 * (M₂ + 10)))
  refine ⟨T₂, le_max_left _ _, fun s hre him ↦ ?_⟩
  have ht100 : 100 ≤ s.im := (le_max_left _ _).trans him; have ht0 : 0 < s.im := by linarith
  have hGs := Gammaℝ_ne_zero_of_im_ne_zero ht0.ne'
  have hG1s := Gammaℝ_ne_zero_of_im_ne_zero (s := 1 - s) (by simp; linarith)
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
  set w : ℂ := (1 + s) / 2
  have hrefl : Complex.digamma ((1 - s) / 2) = Complex.digamma w +
      (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) := by
    rw [show (1 - s) / 2 = 1 - w by dsimp [w]; ring]
    exact Complex.digamma_one_sub fun n hn ↦ by
      have := congrArg Complex.im hn; simp [w] at this; linarith
  have hdig_ge : ∀ z : ℂ, 0 < z.re → s.im / 2 ≤ z.im →
      Real.log (s.im / 2) - 10 / s.im ≤ (Complex.digamma z).re := fun z hzr hzi ↦ by
    have hbd := Complex.norm_digamma_sub_log_le_of_abs_arg_le (δ := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos]) (by rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
                                      exact Complex.abs_arg_le_pi_div_two_iff.mpr hzr.le)
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hbd
    have hnorm : s.im / 2 ≤ ‖z‖ := by
      have h1 := Complex.abs_im_le_norm z; rw [abs_of_pos (by linarith)] at h1; linarith
    have hre_diff : |(Complex.digamma z).re - (Complex.log z).re| ≤ 10 / s.im := by
      simpa [sub_re] using (Complex.abs_re_le_norm (Complex.digamma z - Complex.log z)).trans <|
        hbd.trans ((div_le_div_of_nonneg_left (by norm_num) (by linarith) hnorm).trans_eq
          (by ring : (1 + 4) / (s.im / 2) = 10 / s.im))
    linarith [(abs_le.mp hre_diff).1,
      (by rw [Complex.log_re]; exact Real.log_le_log (by linarith) hnorm :
        Real.log (s.im / 2) ≤ (Complex.log z).re)]
  have hd1 := hdig_ge (s / 2) (by simp; linarith) (by simp)
  have hd2 := hdig_ge w (by simp [w]; linarith) (by simp [w])
  have hcot_re : -3 ≤ (Complex.cot ((Real.pi : ℂ) * w)).re := by
    have hcot := norm_cot_le_three_of_im_ge (z := (Real.pi : ℂ) * w) (by
      simp only [w, mul_im, ofReal_re, ofReal_im, div_ofNat_im, add_im, one_im, zero_add,
        zero_mul, add_zero]; nlinarith [Real.pi_gt_three])
    linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hcot)).1]
  have hf_eq : (fAux s).re =
      (1 / 4 : ℝ) * (Complex.digamma w).re + (1 / 4 : ℝ) * (Complex.digamma (s / 2)).re +
        (Real.pi / 4) * (Complex.cot ((Real.pi : ℂ) * w)).re - (1 / 2) * Real.log Real.pi := by
    have hf_rew : -(1 / 2 : ℂ) * ((Real.log Real.pi : ℂ) - (1 / 2 : ℂ) * (Complex.digamma w +
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w)) - (1 / 2 : ℂ) * Complex.digamma (s / 2)) =
      ((1 / 4 : ℝ) : ℂ) * Complex.digamma w + ((1 / 4 : ℝ) : ℂ) * Complex.digamma (s / 2) +
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.cot ((Real.pi : ℂ) * w) -
        (((1 / 2 : ℝ) * Real.log Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [fAux_def, logDeriv_chi_eq_digamma hGs hG1s, hrefl, hf_rew]
    simp only [sub_re, add_re, Complex.re_ofReal_mul, ofReal_re]
  have hlog_pi : Real.log Real.pi ≤ 2 := (Real.log_le_log Real.pi_pos <| Real.pi_lt_four.le.trans <|
    (by norm_num : (4 : ℝ) ≤ (2.71 : ℝ) ^ 2).trans <| (pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2.71 : ℝ) ≤ Real.exp 1) 2).trans_eq
        (by rw [← Real.exp_nat_mul]; norm_num)).trans_eq (Real.log_exp 2)
  have hlog_im : 2 * (M₂ + 10) ≤ Real.log (s.im / 2) := (Real.log_exp _).symm.trans_le
    (Real.log_le_log (Real.exp_pos _) (by linarith [(le_max_right (100 : ℝ) _).trans him]))
  have hf_ge : M₂ + 1 ≤ (fAux s).re := by
    have h5 : 5 / s.im ≤ 1 := by rw [div_le_one ht0]; linarith
    have h10 : (1 / 4 : ℝ) * (10 / s.im) + (1 / 4) * (10 / s.im) = 5 / s.im := by ring
    linarith [mul_le_mul_of_nonneg_left hcot_re (show 0 ≤ Real.pi / 4 by positivity),
      Real.pi_lt_four]
  have hζ_bd : |(logDeriv riemannZeta s).re| ≤ M₂ := by
    have h1 := Complex.norm_neg_logDeriv_riemannZeta_le_of_two_le_re hre; rw [norm_neg] at h1
    exact ((Complex.abs_re_le_norm _).trans h1).trans (le_max_right 0 _)
  have hsum_pos : 0 < (logDeriv riemannZeta s + fAux s).re := by
    rw [add_re]; linarith [(abs_le.mp hζ_bd).1]
  intro hZ1; rw [show logDeriv riemannZeta s + fAux s = 0 by
    rw [Z1_eq_add_fAux] at hZ1; simpa [logDeriv_apply, add_div, mul_div_cancel_right₀ _ hζ] using
      congrArg (· / riemannZeta s) hZ1, zero_re] at hsum_pos; exact lt_irrefl 0 hsum_pos

/-- Conditional version under `(hRH : RiemannHypothesis)` of `Z1_re_eq_half_of_im_ge`: every zero
of `Z₁` with sufficiently large imaginary part lies on the critical line `Re s = 1 / 2`. -/
theorem Z1_re_eq_half_of_im_ge_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ s : ℂ, T₀ ≤ s.im → Z1 s = 0 → s.re = 1 / 2 := by
  obtain ⟨T₁, _, h1⟩ := Z1_ne_zero_of_half_lt_re_le_two hRH
  obtain ⟨T₂, hT₂, h2⟩ := Z1_ne_zero_of_two_le_re
  refine ⟨max T₁ T₂, le_trans hT₂ (le_max_right _ _), fun s him hZ1 ↦ ?_⟩
  have hgt_half : ∀ z : ℂ, 1 / 2 < z.re → max T₁ T₂ ≤ z.im → Z1 z ≠ 0 := fun z hzre hzim ↦ by
    rcases le_or_gt z.re 2 with hle | hgt
    · exact h1 z hzre hle ((le_max_left _ _).trans hzim)
    · exact h2 z hgt.le ((le_max_right _ _).trans hzim)
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · set w : ℂ := 1 - conj s; have hs_im_pos : 0 < s.im := by linarith [hT₂, le_max_right T₁ T₂]
    have hGs := Gammaℝ_ne_zero_of_im_ne_zero hs_im_pos.ne'
    have hG1s := Gammaℝ_ne_zero_of_im_ne_zero (s := 1 - s) (by simp; linarith)
    have hfe := Z1_functional_eq (fun h ↦ by simp [h] at hs_im_pos)
      (fun h ↦ by simp [h] at hs_im_pos) hGs hG1s
    rw [hZ1] at hfe
    have hZ1_1s : Z1 (1 - s) = 0 :=
      (mul_eq_zero.mp hfe.symm).resolve_left (neg_ne_zero.mpr (chi_ne_zero hGs hG1s))
    exact hgt_half w (by simp [w]; linarith) (by simpa [w] using him)
      (by rw [show w = conj (1 - s) by simp [w], Z1_conj, hZ1_1s, map_zero])
  · exact hgt_half s hgt him hZ1

/-- Unconditional headline version of `Z1_re_eq_half_of_im_ge_of_rh` using the registered
`RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: every zero of `Z₁` with
sufficiently large imaginary part lies on the critical line `Re s = 1 / 2`. -/
theorem Z1_re_eq_half_of_im_ge :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ s : ℂ, T₀ ≤ s.im → Z1 s = 0 → s.re = 1 / 2 :=
  Z1_re_eq_half_of_im_ge_of_rh RiemannZeta.riemannHypothesis

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`abs_re_sub_half_le_one_ninth_of_Z1_eq_zero`: every zero of `Z₁` with sufficiently large imaginary
part satisfies `|Re s - 1 / 2| ≤ 1 / 9`. -/
theorem abs_re_sub_half_le_one_ninth_of_Z1_eq_zero_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, ∀ s : ℂ, T₀ ≤ s.im → Z1 s = 0 → |s.re - 1 / 2| ≤ 1 / 9 := by
  obtain ⟨T₀, _, h⟩ := Z1_re_eq_half_of_im_ge_of_rh hRH
  exact ⟨T₀, fun s him hZ1 ↦ by rw [h s him hZ1]; norm_num⟩

/-- Unconditional headline version of `abs_re_sub_half_le_one_ninth_of_Z1_eq_zero_of_rh` using
the registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: every zero of `Z₁`
with sufficiently large imaginary part satisfies `|Re s - 1 / 2| ≤ 1 / 9`. -/
theorem abs_re_sub_half_le_one_ninth_of_Z1_eq_zero :
    ∃ T₀ : ℝ, ∀ s : ℂ, T₀ ≤ s.im → Z1 s = 0 → |s.re - 1 / 2| ≤ 1 / 9 :=
  abs_re_sub_half_le_one_ninth_of_Z1_eq_zero_of_rh RiemannZeta.riemannHypothesis

private lemma eventually_Z1_ne_zero_nhdsWithin_zero : ∀ᶠ s : ℂ in 𝓝[≠] 0, Z1 s ≠ 0 := by
  have hlim : Tendsto (fun s : ℂ ↦ s * Z1 s) (𝓝[≠] 0) (𝓝 (1 / 4 : ℂ)) := by
    have hζ0_c := (differentiableAt_riemannZeta zero_ne_one).continuousAt
    have hdig0 : ContinuousAt (fun s : ℂ ↦ Complex.digamma ((1 - s) / 2)) 0 :=
      ContinuousAt.comp (g := Complex.digamma) (f := fun s : ℂ ↦ (1 - s) / 2)
        (analyticAt_digamma_of_mem_slitPlane
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))).continuousAt (by fun_prop)
    have hdig1 : ContinuousAt (fun s : ℂ ↦ Complex.digamma (s / 2 + 1)) 0 :=
      ContinuousAt.comp (g := Complex.digamma) (f := fun s : ℂ ↦ s / 2 + 1)
        (analyticAt_digamma_of_mem_slitPlane
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by norm_num)))).continuousAt (by fun_prop)
    have hc : ContinuousAt (fun s : ℂ ↦ s * deriv riemannZeta s +
        s * (-(1 / 2 : ℂ) * ((Real.log Real.pi : ℂ) -
          (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)) * riemannZeta s) +
        (1 / 4 : ℂ) * (s * Complex.digamma (s / 2 + 1) - 2) * riemannZeta s) 0 :=
      ((continuousAt_id.mul (analyticAt_riemannZeta zero_ne_one).deriv.continuousAt).add
        (continuousAt_id.mul ((continuousAt_const.mul
          (continuousAt_const.sub (continuousAt_const.mul hdig0))).mul hζ0_c))).add
        ((continuousAt_const.mul ((continuousAt_id.mul hdig1).sub continuousAt_const)).mul hζ0_c)
    have htend : Tendsto (fun s : ℂ ↦ s * deriv riemannZeta s +
        s * (-(1 / 2 : ℂ) * ((Real.log Real.pi : ℂ) -
          (1 / 2 : ℂ) * Complex.digamma ((1 - s) / 2)) * riemannZeta s) +
        (1 / 4 : ℂ) * (s * Complex.digamma (s / 2 + 1) - 2) * riemannZeta s)
        (𝓝[≠] 0) (𝓝 (1 / 4 : ℂ)) := by
      convert hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)) using 2
      rw [riemannZeta_zero]; ring
    refine htend.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with s hs hs0
    have hs0' : s ≠ 0 := hs0
    have habs : |s.re| < 1 / 2 :=
      (Complex.abs_re_le_norm s).trans_lt (by simpa [mem_ball, dist_zero_right] using hs)
    have hGs := Gammaℝ_ne_zero_of_neg_two_lt_re hs0' (by linarith [(abs_lt.mp habs).1])
    have hG1s : Gammaℝ (1 - s) ≠ 0 :=
      Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith [(abs_lt.mp habs).2])
    have hrec := Complex.digamma_apply_add_one (s / 2) fun m hm ↦
      Gammaℝ_ne_zero_iff.mp hGs m (by linear_combination 2 * hm)
    have hmul_rec : s * Complex.digamma (s / 2) = s * Complex.digamma (s / 2 + 1) - 2 := by
      rw [hrec, mul_add, show s * (s / 2)⁻¹ = 2 by field_simp [hs0']]; ring
    rw [Z1_def, logDeriv_chi_eq_digamma hGs hG1s]
    linear_combination (1 / 4 : ℂ) * riemannZeta s * (-hmul_rec)
  filter_upwards [hlim.eventually_ne (by norm_num : (1 / 4 : ℂ) ≠ 0)] with s hs hZ1
  exact hs (by simp [hZ1])

private lemma eventually_Z1_ne_zero_nhdsWithin_one : ∀ᶠ s : ℂ in 𝓝[≠] 1, Z1 s ≠ 0 := by
  have hc : ContinuousAt (fun s : ℂ ↦ 1 - s) 1 := by fun_prop
  have hmap : Tendsto (fun s : ℂ ↦ 1 - s) (𝓝[≠] 1) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ)))
      (by filter_upwards [self_mem_nhdsWithin] with s hs; exact sub_ne_zero.mpr (Ne.symm hs))
  filter_upwards [hmap.eventually eventually_Z1_ne_zero_nhdsWithin_zero,
    nhdsWithin_le_nhds (ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)),
    self_mem_nhdsWithin] with s hZ1s hs hs1
  have habs : |s.re - 1| < 1 / 2 :=
    (show |s.re - 1| ≤ ‖s - 1‖ by simpa [sub_re] using Complex.abs_re_le_norm (s - 1)).trans_lt
      (by simpa [mem_ball, dist_eq_norm] using hs)
  have hGs : Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by linarith [(abs_lt.mp habs).1])
  have hG1s : Gammaℝ (1 - s) ≠ 0 := Gammaℝ_ne_zero_of_neg_two_lt_re (sub_ne_zero.mpr (Ne.symm hs1))
    (by simp; linarith [(abs_lt.mp habs).2])
  rw [Z1_functional_eq (fun h ↦ by subst h; simp at habs; norm_num at habs) hs1 hGs hG1s]
  exact mul_ne_zero (neg_ne_zero.mpr (chi_ne_zero hGs hG1s)) hZ1s

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`finite_Z1_zeros_re_ne_half_strip`: the set of zeros of `Z₁` with `Re s ≠ 1 / 2` in the
vertical strip `-1 ≤ Re s ≤ 2`, `0 < Im s` is finite in total. -/
theorem finite_Z1_zeros_re_ne_half_strip_of_rh (hRH : RiemannHypothesis) :
    {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.Finite := by
  obtain ⟨T₀, _, hconf⟩ := Z1_re_eq_half_of_im_ge_of_rh hRH
  obtain ⟨T₂, _, h2⟩ := Z1_ne_zero_of_two_le_re
  set K : Set ℂ := Icc (-1 : ℝ) 2 ×ℂ Icc (0 : ℝ) T₀
  have hsub : {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0} ⊆
      K ∩ {s : ℂ | Z1 s = 0} := fun s ⟨h1, h2', hne, him, hZ1⟩ ↦
    ⟨⟨⟨h1, h2'⟩, ⟨him.le, by by_contra hgt; push Not at hgt; exact hne (hconf s hgt.le hZ1)⟩⟩, hZ1⟩
  have hopenΩ : IsOpen {w : ℂ | w ≠ 1 ∧ Gammaℝ w ≠ 0 ∧ Gammaℝ (1 - w) ≠ 0} := by
    have h2' : IsOpen {w : ℂ | Gammaℝ w ≠ 0} :=
      (by ext w; simp : {w : ℂ | Gammaℝ w ≠ 0} = (fun w ↦ (Gammaℝ w)⁻¹) ⁻¹' {0}ᶜ) ▸
        isOpen_ne.preimage Complex.differentiable_Gammaℝ_inv.continuous
    have h3 : IsOpen {w : ℂ | Gammaℝ (1 - w) ≠ 0} :=
      (by ext w; simp : {w : ℂ | Gammaℝ (1 - w) ≠ 0} = (fun w ↦ (Gammaℝ (1 - w))⁻¹) ⁻¹' {0}ᶜ) ▸
        isOpen_ne.preimage
          (Complex.differentiable_Gammaℝ_inv.continuous.comp (continuous_const.sub continuous_id))
    exact isOpen_ne.inter (h2'.inter h3)
  have hisol : ∀ z ∈ K, ∀ᶠ w in 𝓝[≠] z, Z1 w ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0; · subst hz0; exact eventually_Z1_ne_zero_nhdsWithin_zero
    by_cases hz1 : z = 1; · subst hz1; exact eventually_Z1_ne_zero_nhdsWithin_one
    have hGs := Gammaℝ_ne_zero_of_neg_two_lt_re hz0 (by linarith [hz.1.1])
    have hG1s := Gammaℝ_ne_zero_of_neg_two_lt_re (sub_ne_zero.mpr (Ne.symm hz1))
      (by simp; linarith [hz.1.2])
    rcases (analyticAt_Z1 hz1 hGs hG1s).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
    · exfalso; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopenΩ z ⟨hz1, hGs, hG1s⟩
      set U : Set ℂ := {w : ℂ | 0 < w.im} ∪ ball z r
      have hU_an : AnalyticOnNhd ℂ Z1 U := fun w hw ↦ by
        rcases hw with him_w | hball_w
        · have hw_im : 0 < w.im := him_w
          exact analyticAt_Z1 (fun h ↦ by simp [h] at hw_im) (Gammaℝ_ne_zero_of_im_ne_zero
            hw_im.ne') (Gammaℝ_ne_zero_of_im_ne_zero (by simp; linarith))
        · obtain ⟨h1, h2', h3⟩ := hr_sub hball_w; exact analyticAt_Z1 h1 h2' h3
      have hU_conn : IsPreconnected U := IsPreconnected.union' ⟨z + ((r / 2 : ℝ) : ℂ) * I,
          by change 0 < (z + ((r / 2 : ℝ) : ℂ) * I).im; simp; linarith [hz.2.1],
          by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]; linarith⟩
        (convex_halfSpace_im_gt 0).isPreconnected (convex_ball z r).isPreconnected
      set w₀ : ℂ := (2 : ℂ) + ((max T₂ 1 : ℝ) : ℂ) * I
      exact h2 w₀ (by simp [w₀]) (by simp [w₀])
        (hU_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn
          (Or.inr (mem_ball_self hr_pos)) hzero (Or.inl (by change 0 < w₀.im; simp [w₀])))
    · exact hne
  classical
  let U : ℂ → Set ℂ := fun z ↦ if z ∈ K then {w | w ≠ z → Z1 w ≠ 0} else Set.univ
  have hU_nhds : ∀ z ∈ K, U z ∈ 𝓝 z := fun z hz ↦ by
    dsimp only [U]; simp only [hz, ↓reduceIte]; exact eventually_nhdsWithin_iff.mp (hisol z hz)
  obtain ⟨t, htK, hcover⟩ := (isCompact_Icc.reProdIm isCompact_Icc).elim_nhds_subcover U hU_nhds
  have hK_fin : (K ∩ {s : ℂ | Z1 s = 0}).Finite := t.finite_toSet.subset fun w ⟨hwK, hwZ⟩ ↦ by
    obtain ⟨z, hzt, hwUz⟩ := mem_iUnion₂.mp (hcover hwK); by_contra hwt
    have hUz : U z = {v | v ≠ z → Z1 v ≠ 0} := by
      dsimp only [U]; exact ite_eq_left_iff.mpr fun h ↦ (h (htK z hzt)).elim
    have hwUz' : w ∈ U z := hwUz; rw [hUz] at hwUz'; exact hwUz' (fun h ↦ hwt (h ▸ hzt)) hwZ
  exact hK_fin.subset hsub

/-- Unconditional headline version of `finite_Z1_zeros_re_ne_half_strip_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: the set of zeros of
`Z₁` with `Re s ≠ 1 / 2` in the vertical strip `-1 ≤ Re s ≤ 2`, `0 < Im s` is finite in total. -/
theorem finite_Z1_zeros_re_ne_half_strip :
    {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.Finite :=
  finite_Z1_zeros_re_ne_half_strip_of_rh RiemannZeta.riemannHypothesis

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`Z1_zeros_re_ne_half_strip_card_le_log`: for all sufficiently large `T`, the number of zeros
of `Z₁` with `Re s ≠ 1 / 2` in the strip `-1 ≤ Re s ≤ 2`, `0 < Im s ≤ T` is bounded by
`log T`. -/
theorem Z1_zeros_re_ne_half_strip_card_le_log_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ({s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧
      0 < s.im ∧ s.im ≤ T ∧ Z1 s = 0}.ncard : ℝ) ≤ Real.log T := by
  have hfin := finite_Z1_zeros_re_ne_half_strip_of_rh hRH
  set M : ℕ := {s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧ 0 < s.im ∧ Z1 s = 0}.ncard
  refine ⟨Real.exp (M : ℝ), Real.one_le_exp (Nat.cast_nonneg M), fun T hT ↦ ?_⟩
  have hle : ({s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧ 0 < s.im ∧ s.im ≤ T ∧
      Z1 s = 0}.ncard : ℝ) ≤ (M : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (fun _ ⟨h1, h2, h3, h4, _, h6⟩ ↦ ⟨h1, h2, h3, h4, h6⟩) hfin)
  exact hle.trans ((Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT))

/-- Unconditional headline version of `Z1_zeros_re_ne_half_strip_card_le_log_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: for all sufficiently
large `T`, the number of zeros of `Z₁` with `Re s ≠ 1 / 2` in the strip `-1 ≤ Re s ≤ 2`,
`0 < Im s ≤ T` is bounded by `log T`. -/
theorem Z1_zeros_re_ne_half_strip_card_le_log :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ({s : ℂ | -1 ≤ s.re ∧ s.re ≤ 2 ∧ s.re ≠ 1 / 2 ∧
      0 < s.im ∧ s.im ≤ T ∧ Z1 s = 0}.ncard : ℝ) ≤ Real.log T :=
  Z1_zeros_re_ne_half_strip_card_le_log_of_rh RiemannZeta.riemannHypothesis

/-! ### Critical-line interlacing and unique local extremum -/

private lemma hasDerivAt_ofReal_deriv_hardyZ (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ((deriv hardyZ u : ℝ) : ℂ))
      (I * (Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          (I * ((deriv RiemannSiegel.theta t : ℝ) : ℂ))) * Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) +
        I * Complex.exp (I * (RiemannSiegel.theta t : ℂ)) *
          (deriv Z1 ((1 / 2 : ℂ) + (t : ℂ) * I) * I)) t := by
  have hθ_d := ((RiemannSiegel.differentiable_theta t).hasDerivAt.ofReal_comp.const_mul I).cexp
  have hZ1_d := hasDerivAt_comp_criticalLine (differentiableAt_Z1 (half_add_I_ne_one t)
    (Gammaℝ_half_add_I_ne_zero t) (Gammaℝ_one_sub_half_add_I_ne_zero t))
  have hprod := (hθ_d.const_mul I).fun_mul hZ1_d
  rwa [show (fun u : ℝ ↦ I * Complex.exp (I * (RiemannSiegel.theta u : ℂ)) *
      Z1 ((1 / 2 : ℂ) + (u : ℂ) * I)) = fun u : ℝ ↦ ((deriv hardyZ u : ℝ) : ℂ) from
    funext fun u ↦ (ofReal_deriv_hardyZ u).symm] at hprod

private lemma hasSum_deriv_logDeriv_xi {s : ℂ}
    (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    HasSum (fun i : Complex.ZetaZeroIdx ↦ -(1 / 2 : ℂ) *
      (((s - Complex.zetaZeroVal i) ^ 2)⁻¹ + ((s - (1 - Complex.zetaZeroVal i)) ^ 2)⁻¹))
      (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s) := by
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
    (isOpen_ne.preimage TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous) s hs
  set r : ℝ := min (r₁ / 2) (1 / 2); have hr0 : 0 < r := lt_min (half_pos hr₁_pos) (by norm_num)
  have h2r_le : ∀ i : Complex.ZetaZeroIdx,
      2 * r ≤ ‖s - Complex.zetaZeroVal i‖ ∧ 2 * r ≤ ‖s - (1 - Complex.zetaZeroVal i)‖ := by
    have hnot : ∀ z : ℂ, TauCeti.LFunctions.zetaEntireCompletion z = 0 → 2 * r ≤ ‖s - z‖ :=
      fun z hz ↦ by by_contra hlt; push Not at hlt; exact hr₁_sub (by
        rw [mem_ball, dist_eq_norm, norm_sub_rev]; linarith [min_le_left (r₁ / 2) (1 / 2)]) hz
    exact fun i ↦ ⟨hnot _ (Complex.zetaEntireCompletion_zetaZeroVal i), hnot _
      (by rw [TauCeti.LFunctions.zetaEntireCompletion_one_sub]
          exact Complex.zetaEntireCompletion_zetaZeroVal i)⟩
  set F₀ : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_norm_le (2 * (‖s‖ + 2))).toFinset
  set F : Complex.ZetaZeroIdx → ℂ → ℂ := fun i w ↦
    (1 / 2 : ℂ) * ((w - Complex.zetaZeroVal i)⁻¹ + (w - (1 - Complex.zetaZeroVal i))⁻¹)
  set C_s : ℝ := 2 * (2 * ‖s‖ + 3)
  set u : Complex.ZetaZeroIdx → ℝ := fun i ↦
    (if i ∈ F₀ then 1 / r else 0) + C_s * (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹
  have hdist : ∀ i : Complex.ZetaZeroIdx, ∀ w ∈ ball s r,
      r ≤ ‖w - Complex.zetaZeroVal i‖ ∧ r ≤ ‖w - (1 - Complex.zetaZeroVal i)‖ := fun i w hw ↦ by
    rw [mem_ball, dist_eq_norm] at hw; obtain ⟨h1, h2⟩ := h2r_le i
    have htri : ∀ z : ℂ, ‖s - z‖ - ‖w - s‖ ≤ ‖w - z‖ := fun z ↦ by
      have := norm_sub_norm_le (s - z) (s - w)
      rw [show (s - z) - (s - w) = w - z by ring, norm_sub_rev s w] at this; linarith
    exact ⟨by linarith [htri (Complex.zetaZeroVal i), min_le_right (r₁ / 2) (1 / 2)],
      by linarith [htri (1 - Complex.zetaZeroVal i), min_le_right (r₁ / 2) (1 / 2)]⟩
  have hF_le : ∀ i : Complex.ZetaZeroIdx, ∀ w ∈ ball s r, ‖F i w‖ ≤ u i := fun i w hw ↦ by
    obtain ⟨hw1, hw2⟩ := hdist i w hw; have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    by_cases hi : i ∈ F₀
    · have hterm : ‖F i w‖ ≤ 1 / r := by
        dsimp only [F]; rw [norm_mul, hhalf]
        linarith [norm_add_le (w - Complex.zetaZeroVal i)⁻¹ (w - (1 - Complex.zetaZeroVal i))⁻¹,
          (by rw [norm_inv, one_div]; exact inv_anti₀ hr0 hw1 :
            ‖(w - Complex.zetaZeroVal i)⁻¹‖ ≤ 1 / r),
          (by rw [norm_inv, one_div]; exact inv_anti₀ hr0 hw2 :
            ‖(w - (1 - Complex.zetaZeroVal i))⁻¹‖ ≤ 1 / r)]
      dsimp only [u]; simp only [hi, ↓reduceIte]
      linarith [mul_nonneg (show 0 ≤ C_s by dsimp [C_s]; linarith [norm_nonneg s])
        (show 0 ≤ (‖Complex.zetaZeroVal i‖ ^ 2)⁻¹ by positivity)]
    · rw [mem_ball, dist_eq_norm] at hw
      have hbig : 2 * (‖s‖ + 2) < ‖Complex.zetaZeroVal i‖ := by
        by_contra hle; push Not at hle
        exact hi ((Complex.finite_zetaZeroIdx_norm_le _).mem_toFinset.mpr hle)
      have hw_le : ‖w‖ ≤ ‖s‖ + 1 := by
        linarith [norm_sub_norm_le w s, min_le_right (r₁ / 2) (1 / 2)]
      have hρ1 : ‖Complex.zetaZeroVal i‖ / 2 ≤ ‖w - Complex.zetaZeroVal i‖ := by
        have := norm_sub_norm_le (Complex.zetaZeroVal i) w; rw [norm_sub_rev] at this; linarith
      have hρ2 : ‖Complex.zetaZeroVal i‖ / 2 ≤ ‖w - (1 - Complex.zetaZeroVal i)‖ := by
        have h1 : ‖w - 1‖ ≤ ‖s‖ + 2 := (norm_sub_le w 1).trans (by simp; linarith)
        have := norm_sub_norm_le (Complex.zetaZeroVal i) (1 - w)
        rw [show Complex.zetaZeroVal i - (1 - w) = w - (1 - Complex.zetaZeroVal i) by ring,
          norm_sub_rev (1 : ℂ) w] at this; linarith
      have hpos_ρ : 0 < ‖Complex.zetaZeroVal i‖ := by linarith [norm_nonneg s]
      have hcomb : (w - Complex.zetaZeroVal i)⁻¹ + (w - (1 - Complex.zetaZeroVal i))⁻¹ =
          (2 * w - 1) / ((w - Complex.zetaZeroVal i) * (w - (1 - Complex.zetaZeroVal i))) := by
        field_simp [norm_pos_iff.mp (by linarith : 0 < ‖w - Complex.zetaZeroVal i‖),
          norm_pos_iff.mp (by linarith : 0 < ‖w - (1 - Complex.zetaZeroVal i)‖)]; ring
      have hnum_le : ‖2 * w - 1‖ ≤ 2 * ‖s‖ + 3 :=
        (norm_sub_le (2 * w) 1).trans (by rw [norm_mul, Complex.norm_ofNat, norm_one]; linarith)
      dsimp only [F, u]; simp only [hi, ↓reduceIte, zero_add]
      rw [hcomb, norm_mul, hhalf, norm_div, norm_mul]
      exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by linarith [norm_nonneg s]) hnum_le
        (by positivity : (0 : ℝ) < ‖Complex.zetaZeroVal i‖ ^ 2 / 4) (by nlinarith))
        (by norm_num)).trans_eq (by dsimp [C_s]; field_simp [hpos_ρ.ne']; ring)
  have hsum_deriv := Complex.hasSum_deriv_of_summable_norm
    ((summable_of_ne_finset_zero (s := F₀) (fun i hi ↦ by simp [hi])).add
      (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left C_s))
    (fun i w hw ↦ by
      obtain ⟨hw1, hw2⟩ := hdist i w hw
      exact (((differentiableAt_id.fun_sub (differentiableAt_const _)).fun_inv
        (norm_pos_iff.mp (by linarith))).fun_add ((differentiableAt_id.fun_sub
          (differentiableAt_const _)).fun_inv (norm_pos_iff.mp (by linarith)))).const_mul
        (1 / 2 : ℂ) |>.differentiableWithinAt) isOpen_ball hF_le (mem_ball_self hr0)
  have heq_nhds : (fun w : ℂ ↦ ∑' i : Complex.ZetaZeroIdx, F i w) =ᶠ[𝓝 s]
      logDeriv TauCeti.LFunctions.zetaEntireCompletion := by
    filter_upwards [ball_mem_nhds s hr0] with w hw
    rw [Complex.logDeriv_zetaEntireCompletion_eq_half_tsum
      (hr₁_sub (ball_subset_ball (by linarith [min_le_left (r₁ / 2) (1 / 2)]) hw)), ← tsum_mul_left]
  rw [heq_nhds.deriv_eq] at hsum_deriv; refine hsum_deriv.congr_fun fun i ↦ ?_
  obtain ⟨hs1, hs2⟩ := h2r_le i
  have hd_sub : ∀ c : ℂ, 2 * r ≤ ‖s - c‖ → HasDerivAt (fun z : ℂ ↦ (z - c)⁻¹)
      (-((s - c) ^ 2)⁻¹) s := fun c hc ↦ by simpa [neg_div, one_div] using
    ((hasDerivAt_id' s).sub_const c).fun_inv (norm_pos_iff.mp (by linarith))
  rw [(((hd_sub _ hs1).fun_add (hd_sub _ hs2)).const_mul (1 / 2 : ℂ)).deriv]; ring

private lemma re_deriv_logDeriv_xi_ge_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 500 ≤ t)
    (hξ : TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0) :
    (1 / 32 : ℝ) * Real.log t / t ≤
      (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion)
        ((1 / 2 : ℂ) + (t : ℂ) * I)).re := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hre_hs : HasSum (fun i : Complex.ZetaZeroIdx ↦ (-(1 / 2 : ℂ) *
      (((s - Complex.zetaZeroVal i) ^ 2)⁻¹ + ((s - (1 - Complex.zetaZeroVal i)) ^ 2)⁻¹)).re)
      (deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s).re := by
    simpa [Complex.reCLM_apply] using Complex.reCLM.hasSum (hasSum_deriv_logDeriv_xi hξ)
  have hterm_eq : ∀ i : Complex.ZetaZeroIdx, (-(1 / 2 : ℂ) *
      (((s - Complex.zetaZeroVal i) ^ 2)⁻¹ + ((s - (1 - Complex.zetaZeroVal i)) ^ 2)⁻¹)).re =
      (1 / 2 : ℝ) * (((t - (Complex.zetaZeroVal i).im) ^ 2)⁻¹ +
        ((t + (Complex.zetaZeroVal i).im) ^ 2)⁻¹) := fun i ↦ by
    have hρ := zetaZeroVal_re_eq_half_of_RH hRH i
    have hsq1 : (s - Complex.zetaZeroVal i) ^ 2 =
        -(((t - (Complex.zetaZeroVal i).im) ^ 2 : ℝ) : ℂ) := by
      rw [show s - Complex.zetaZeroVal i = (((t - (Complex.zetaZeroVal i).im : ℝ) : ℂ) * I) by
        apply Complex.ext <;> simp [s, hρ], mul_pow, I_sq]; push_cast; ring
    have hsq2 : (s - (1 - Complex.zetaZeroVal i)) ^ 2 =
        -(((t + (Complex.zetaZeroVal i).im) ^ 2 : ℝ) : ℂ) := by
      rw [show s - (1 - Complex.zetaZeroVal i) = (((t + (Complex.zetaZeroVal i).im : ℝ) : ℂ) * I) by
        apply Complex.ext <;> simp [s, hρ]; ring, mul_pow, I_sq]; push_cast; ring
    rw [hsq1, hsq2, inv_neg, inv_neg, ← ofReal_inv, ← ofReal_inv,
      show -(1 / 2 : ℂ) * (-(((t - (Complex.zetaZeroVal i).im) ^ 2)⁻¹ : ℝ) +
          -(((t + (Complex.zetaZeroVal i).im) ^ 2)⁻¹ : ℝ)) =
        (((1 / 2 : ℝ) * (((t - (Complex.zetaZeroVal i).im) ^ 2)⁻¹ +
          ((t + (Complex.zetaZeroVal i).im) ^ 2)⁻¹) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  rw [← hre_hs.tsum_eq]
  have hge := tsum_zetaZero_ge_of_Ioo_bound ht (by positivity : 0 ≤ (1 / 2 : ℝ) / t ^ 2)
    hre_hs.summable (fun i ↦ by rw [hterm_eq]; positivity) fun i hlo hhi ↦ by
      rw [hterm_eq]
      have hne_im : t - (Complex.zetaZeroVal i).im ≠ 0 := fun h0 ↦ hξ <|
        (by apply Complex.ext <;> simp [s, zetaZeroVal_re_eq_half_of_RH hRH i]; linarith :
          s = Complex.zetaZeroVal i) ▸ Complex.zetaEntireCompletion_zetaZeroVal i
      rw [div_eq_mul_inv]; linarith [inv_anti₀ (sq_pos_of_ne_zero hne_im)
          (by nlinarith : (t - (Complex.zetaZeroVal i).im) ^ 2 ≤ t ^ 2),
        show 0 ≤ ((t + (Complex.zetaZeroVal i).im) ^ 2)⁻¹ by positivity]
  exact (by field_simp [show t ≠ 0 by linarith]; ring :
    (1 / 32 : ℝ) * Real.log t / t = ((t / 16) * Real.log t) * ((1 / 2 : ℝ) / t ^ 2)).trans_le hge

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`deriv_deriv_hardyZ_div_hardyZ_neg`: for all sufficiently large `t` avoiding zeros of `hardyZ`,
the logarithmic derivative `Z'(t) / Z(t)` has strictly negative derivative. -/
theorem deriv_deriv_hardyZ_div_hardyZ_neg_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → hardyZ t ≠ 0 →
      deriv (fun u : ℝ ↦ deriv hardyZ u / hardyZ u) t < 0 := by
  obtain ⟨Cψ, hCψ, hderiv_ψ⟩ := exists_norm_deriv_digamma_le
  set T₀ : ℝ := max 500 (Real.exp (32 * (Cψ / 2 + 2)))
  refine ⟨T₀, by linarith [le_max_left (500 : ℝ) (Real.exp (32 * (Cψ / 2 + 2)))],
    fun t ht hZt ↦ ?_⟩
  have ht500 : 500 ≤ t := (le_max_left _ _).trans ht; have ht0 : 0 < t := by linarith
  have hlog_ge : 32 * (Cψ / 2 + 2) ≤ Real.log t :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht))
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; have hs1 := half_add_I_ne_one t
  have hGs := Gammaℝ_half_add_I_ne_zero t; have hG1s := Gammaℝ_one_sub_half_add_I_ne_zero t
  have hζs : riemannZeta s ≠ 0 := (hardyZ_eq_zero_iff t).not.mp hZt
  have hξs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero (by simp) hs1).not.mpr hζs
  set g : ℂ → ℂ := fun z ↦ Z1 z / riemannZeta z
  have hg_an : AnalyticAt ℂ g s := (analyticAt_Z1 hs1 hGs hG1s).div (analyticAt_riemannZeta hs1) hζs
  have hderiv_φ : deriv (fun u : ℝ ↦ deriv hardyZ u / hardyZ u) t = -(deriv g s).re := by
    have hφ_eq : (fun u : ℝ ↦ deriv hardyZ u / hardyZ u) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (I * g ((1 / 2 : ℂ) + (u : ℂ) * I)).re := by
      filter_upwards [continuous_hardyZ.continuousAt.eventually_ne hZt] with u hu
      have hdiv : ((deriv hardyZ u / hardyZ u : ℝ) : ℂ) = I * g ((1 / 2 : ℂ) + (u : ℂ) * I) := by
        rw [ofReal_div, ofReal_deriv_hardyZ, ← RiemannSiegel.exp_I_theta_mul_riemannZeta]
        dsimp only [g]; field_simp [Complex.exp_ne_zero _, (hardyZ_eq_zero_iff u).not.mp hu]
      simpa using congrArg Complex.re hdiv
    rw [hφ_eq.deriv_eq]
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_comp_criticalLine hg_an.differentiableAt).const_mul I)
    rw [show (⇑Complex.reCLM ∘ fun u : ℝ ↦ I * g ((1 / 2 : ℂ) + (u : ℂ) * I)) =
        fun u : ℝ ↦ (I * g ((1 / 2 : ℂ) + (u : ℂ) * I)).re from funext fun _ ↦ rfl] at hre
    rw [hre.deriv, Complex.reCLM_apply, show I * (deriv g s * I) = -deriv g s by
      calc I * (deriv g s * I) = (I * I) * deriv g s := by ring
        _ = -deriv g s := by rw [I_mul_I]; ring, neg_re]
  have hdg : deriv g s = deriv (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s + (s ^ 2)⁻¹ +
      ((s - 1) ^ 2)⁻¹ -
      (1 / 8 : ℂ) * (deriv Complex.digamma ((1 - s) / 2) + deriv Complex.digamma (s / 2)) := by
    have hg_nhds : g =ᶠ[𝓝 s] fun z : ℂ ↦
        logDeriv TauCeti.LFunctions.zetaEntireCompletion z - z⁻¹ - (z - 1)⁻¹ +
          (1 / 4 : ℂ) * (Complex.digamma ((1 - z) / 2) - Complex.digamma (z / 2)) := by
      filter_upwards [continuousAt_id.eventually_ne hs1,
        (analyticAt_Gammaℝ hGs).continuousAt.eventually_ne hGs,
        eventually_Gammaℝ_one_sub_ne_zero hG1s,
        (differentiableAt_riemannZeta hs1).continuousAt.eventually_ne hζs] with z hz1 hzG hzG1 hzζ
      dsimp only [g]; linear_combination Z1_div_riemannZeta_sub_logDeriv_xi hzG hzG1 hz1 hzζ
    rw [hg_nhds.deriv_eq]
    have hξ_an : AnalyticAt ℂ (logDeriv TauCeti.LFunctions.zetaEntireCompletion) s :=
      (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s).deriv.div
        (TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s) hξs
    have hd_inv1 : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-(s ^ 2)⁻¹) s := by
      simpa [neg_div, one_div] using (hasDerivAt_id' s).fun_inv
        (fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith)
    have hd_inv2 : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-((s - 1) ^ 2)⁻¹) s := by
      simpa [neg_div, one_div] using ((hasDerivAt_id' s).sub_const 1).fun_inv (sub_ne_zero.mpr hs1)
    have hd_dig1 : HasDerivAt (fun z : ℂ ↦ Complex.digamma ((1 - z) / 2))
        (deriv Complex.digamma ((1 - s) / 2) * (-1 / 2 : ℂ)) s :=
      (analyticAt_digamma_of_mem_slitPlane (Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simp [s]; norm_num)))).differentiableAt.hasDerivAt.comp s
        (by simpa using ((hasDerivAt_id' s).const_sub (1 : ℂ)).div_const 2)
    have hd_dig2 : HasDerivAt (fun z : ℂ ↦ Complex.digamma (z / 2))
        (deriv Complex.digamma (s / 2) * (1 / 2 : ℂ)) s :=
      (analyticAt_digamma_of_mem_slitPlane (Complex.mem_slitPlane_iff.mpr
        (Or.inl (by simp [s])))).differentiableAt.hasDerivAt.comp s
        (by simpa using (hasDerivAt_id' s).div_const 2)
    rw [(((hξ_an.differentiableAt.hasDerivAt.fun_sub hd_inv1).fun_sub hd_inv2).fun_add
      ((hd_dig1.fun_sub hd_dig2).const_mul (1 / 4 : ℂ))).deriv]; ring
  have hinv_bd : |((s ^ 2)⁻¹).re + (((s - 1) ^ 2)⁻¹).re| ≤ 2 / t ^ 2 := by
    have hs_norm : t ≤ ‖s‖ := by simpa [s, abs_of_pos ht0] using Complex.abs_im_le_norm s
    have hs1_norm : t ≤ ‖s - 1‖ := by simpa [s, abs_of_pos ht0] using Complex.abs_im_le_norm (s - 1)
    rw [← add_re]; exact ((Complex.abs_re_le_norm _).trans (norm_add_le _ _)).trans <| by
      rw [norm_inv, norm_inv, norm_pow, norm_pow]; linarith [inv_anti₀ (sq_pos_of_pos ht0)
        (pow_le_pow_left₀ ht0.le hs_norm 2), inv_anti₀ (sq_pos_of_pos ht0)
        (pow_le_pow_left₀ ht0.le hs1_norm 2), (by ring : (t ^ 2)⁻¹ + (t ^ 2)⁻¹ = 2 / t ^ 2)]
  have hdig_bd : |((1 / 8 : ℂ) * (deriv Complex.digamma ((1 - s) / 2) +
      deriv Complex.digamma (s / 2))).re| ≤ (Cψ / 2) / t := by
    have hderiv_conj : deriv Complex.digamma (conj (s / 2)) =
        conj (deriv Complex.digamma (s / 2)) := by
      simpa using (hasDerivAt_conj_of_conj_symm (s := conj (s / 2))
        (by simpa using (analyticAt_digamma_of_mem_slitPlane
          (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [s])))).differentiableAt)
        digamma_conj).deriv
    have hd_bd : ‖deriv Complex.digamma (s / 2)‖ ≤ 2 * Cψ / t := by
      have h := hderiv_ψ (s / 2) (by simp [s]; norm_num) (by simp [s]; linarith)
      exact (by simpa [s] using h : ‖deriv Complex.digamma (s / 2)‖ ≤ Cψ / (t / 2)).trans_eq
        (by ring)
    rw [show (1 / 8 : ℂ) * (deriv Complex.digamma ((1 - s) / 2) + deriv Complex.digamma (s / 2)) =
        (((1 / 4 : ℝ) * (deriv Complex.digamma (s / 2)).re : ℝ) : ℂ) by
      rw [one_sub_criticalLine_div_two t, hderiv_conj, add_conj_eq_two_re]; push_cast; ring,
      ofReal_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hd_bd)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans_eq (by ring)
  have hre := congrArg Complex.re hdg; simp only [sub_re, add_re] at hre
  have h2t : 2 / t ^ 2 ≤ 1 / t := by rw [div_le_div_iff₀ (sq_pos_of_pos ht0) ht0]; nlinarith
  have hmain : (Cψ / 2) / t + 2 * (1 / t) ≤ (1 / 32 : ℝ) * Real.log t / t :=
    (by ring : (Cψ / 2) / t + 2 * (1 / t) = (1 / 32 : ℝ) / t * (32 * (Cψ / 2 + 2))).trans_le
      ((mul_le_mul_of_nonneg_left hlog_ge (show 0 ≤ (1 / 32 : ℝ) / t by positivity)).trans_eq
        (by ring))
  have ht_inv : 0 < 1 / t := one_div_pos.mpr ht0
  have hxi_ge := re_deriv_logDeriv_xi_ge_of_RH hRH ht500 hξs
  rw [hderiv_φ]; linarith [(abs_le.mp hinv_bd).1, (abs_le.mp hdig_bd).2]

/-- Unconditional headline version of `deriv_deriv_hardyZ_div_hardyZ_neg_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: for all sufficiently
large `t` avoiding zeros of `hardyZ`, the logarithmic derivative `Z'(t) / Z(t)` has strictly
negative derivative. -/
theorem deriv_deriv_hardyZ_div_hardyZ_neg :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → hardyZ t ≠ 0 →
      deriv (fun u : ℝ ↦ deriv hardyZ u / hardyZ u) t < 0 :=
  deriv_deriv_hardyZ_div_hardyZ_neg_of_rh RiemannZeta.riemannHypothesis

/-- Conditional version under `(hRH : RiemannHypothesis)` of
`existsUnique_local_extremum_between_zeros`: between any two consecutive positive zeros `γ < γ'` of
`hardyZ` at sufficiently large height, `hardyZ'` has a unique zero `γ₁ ∈ (γ, γ')`, which is simple,
uniquely maximizes `|hardyZ t| = ‖ζ(1 / 2 + i t)‖` on `[γ, γ']`, and yields a simple zero of `Z₁`
(`analyticOrderAt Z₁ (1 / 2 + i γ₁) = 1`). -/
theorem existsUnique_local_extremum_between_zeros_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ {γ γ' : ℝ}, T₀ ≤ γ → γ < γ' →
      hardyZ γ = 0 → hardyZ γ' = 0 → (∀ t ∈ Ioo γ γ', hardyZ t ≠ 0) →
      ∃ γ₁ ∈ Ioo γ γ',
        (∀ t ∈ Ioo γ γ', deriv hardyZ t = 0 ↔ t = γ₁) ∧
        deriv (deriv hardyZ) γ₁ ≠ 0 ∧
        (∀ t ∈ Icc γ γ', t ≠ γ₁ → |hardyZ t| < |hardyZ γ₁|) ∧
        (∀ t ∈ Icc γ γ', t ≠ γ₁ → ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ <
          ‖riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * I)‖) ∧
        analyticOrderAt Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) = 1 := by
  obtain ⟨T₀, hT₀, hneg⟩ := deriv_deriv_hardyZ_div_hardyZ_neg_of_rh hRH
  refine ⟨T₀, hT₀, fun {γ γ'} hγ hlt hZγ hZγ' hnz ↦ ?_⟩
  obtain ⟨γ₁, hγ₁_mem, hZ'γ₁⟩ :=
    exists_deriv_eq_zero hlt continuous_hardyZ.continuousOn (hZγ.trans hZγ'.symm)
  set φ : ℝ → ℝ := fun u ↦ deriv hardyZ u / hardyZ u
  have hφ_anti : StrictAntiOn φ (Ioo γ γ') := strictAntiOn_of_deriv_neg (convex_Ioo γ γ')
    (fun t ht ↦ ((differentiable_deriv_hardyZ t).div (differentiable_hardyZ t)
      (hnz t ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [interior_Ioo] at ht; exact hneg t (by linarith [ht.1]) (hnz t ht))
  have hφ_γ₁ : φ γ₁ = 0 := by simp [φ, hZ'γ₁]
  have huniq : ∀ t ∈ Ioo γ γ', deriv hardyZ t = 0 ↔ t = γ₁ := fun t ht ↦
    ⟨fun hdt ↦ hφ_anti.injOn ht hγ₁_mem (by simp [φ, hdt, hZ'γ₁]), fun h ↦ h ▸ hZ'γ₁⟩
  have hsimple_real : deriv (deriv hardyZ) γ₁ ≠ 0 := by
    have hdφ := (differentiable_deriv_hardyZ γ₁).hasDerivAt.fun_div
      (differentiable_hardyZ γ₁).hasDerivAt (hnz γ₁ hγ₁_mem)
    have hlt0 := hneg γ₁ (by linarith [hγ₁_mem.1]) (hnz γ₁ hγ₁_mem)
    rw [show deriv φ γ₁ = _ from hdφ.deriv, hZ'γ₁, mul_zero, sub_zero] at hlt0
    intro h0; rw [h0, zero_mul, zero_div] at hlt0; exact lt_irrefl 0 hlt0
  have hd_sq : ∀ t ∈ Ioo γ γ', deriv (fun u : ℝ ↦ hardyZ u ^ 2) t = 2 * hardyZ t ^ 2 * φ t :=
    fun t ht ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ hardyZ u ^ 2) (2 * hardyZ t * deriv hardyZ t) t := by
        simpa [pow_one] using (differentiable_hardyZ t).hasDerivAt.fun_pow 2
      rw [hd.deriv]; dsimp only [φ]; field_simp [hnz t ht]
  have hsq_inc : StrictMonoOn (fun u : ℝ ↦ hardyZ u ^ 2) (Icc γ γ₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc γ γ₁) (continuous_hardyZ.pow 2).continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; have ht_oo : t ∈ Ioo γ γ' := ⟨ht.1, ht.2.trans hγ₁_mem.2⟩
      rw [hd_sq t ht_oo]; exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (hnz t ht_oo)))
        (by linarith [hφ_anti ht_oo hγ₁_mem ht.2, hφ_γ₁])
  have hsq_dec : StrictAntiOn (fun u : ℝ ↦ hardyZ u ^ 2) (Icc γ₁ γ') :=
    strictAntiOn_of_deriv_neg (convex_Icc γ₁ γ') (continuous_hardyZ.pow 2).continuousOn
      fun t ht ↦ by
        rw [interior_Icc] at ht; have ht_oo : t ∈ Ioo γ γ' := ⟨hγ₁_mem.1.trans ht.1, ht.2⟩
        rw [hd_sq t ht_oo]
        exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_ne_zero (hnz t ht_oo)))
          (by linarith [hφ_anti hγ₁_mem ht_oo ht.1, hφ_γ₁])
  have hmax : ∀ t ∈ Icc γ γ', t ≠ γ₁ → |hardyZ t| < |hardyZ γ₁| := fun t ht hne ↦ by
    have hsq_lt : hardyZ t ^ 2 < hardyZ γ₁ ^ 2 := by
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact hsq_inc ⟨ht.1, h1.le⟩ ⟨hγ₁_mem.1.le, le_rfl⟩ h1
      · exact hsq_dec ⟨le_rfl, hγ₁_mem.2.le⟩ ⟨h1.le, ht.2⟩ h1
    rw [← sq_abs (hardyZ t), ← sq_abs (hardyZ γ₁)] at hsq_lt
    nlinarith [abs_nonneg (hardyZ t), abs_nonneg (hardyZ γ₁)]
  have hord : analyticOrderAt Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) = 1 := by
    have hZ1_0 : Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) = 0 := (deriv_hardyZ_eq_zero_iff γ₁).mp hZ'γ₁
    have hZ1_deriv_ne : deriv Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) ≠ 0 := by
      have heq := ((differentiable_deriv_hardyZ γ₁).hasDerivAt.ofReal_comp).unique
        (hasDerivAt_ofReal_deriv_hardyZ γ₁)
      rw [hZ1_0, mul_zero, zero_add] at heq; intro hd0; rw [hd0, zero_mul, mul_zero] at heq
      exact hsimple_real (Complex.ofReal_eq_zero.mp heq)
    exact (analyticAt_Z1 (half_add_I_ne_one γ₁) (Gammaℝ_half_add_I_ne_zero γ₁)
      (Gammaℝ_one_sub_half_add_I_ne_zero γ₁)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      hZ1_0 hZ1_deriv_ne
  exact ⟨γ₁, hγ₁_mem, huniq, hsimple_real, hmax,
    fun t ht hne ↦ by simpa only [abs_hardyZ] using hmax t ht hne, hord⟩

/-- Unconditional headline version of `existsUnique_local_extremum_between_zeros_of_rh` using the
registered `RiemannHypothesis` megatheorem `RiemannZeta.riemannHypothesis`: between any two
consecutive positive zeros `γ < γ'` of `hardyZ` at sufficiently large height, `hardyZ'` has a
unique zero `γ₁ ∈ (γ, γ')`, which is simple, uniquely maximizes `|hardyZ t| = ‖ζ(1 / 2 + i t)‖` on
`[γ, γ']`, and yields a simple zero of `Z₁` (`analyticOrderAt Z₁ (1 / 2 + i γ₁) = 1`). -/
theorem existsUnique_local_extremum_between_zeros :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧ ∀ {γ γ' : ℝ}, T₀ ≤ γ → γ < γ' →
      hardyZ γ = 0 → hardyZ γ' = 0 → (∀ t ∈ Ioo γ γ', hardyZ t ≠ 0) →
      ∃ γ₁ ∈ Ioo γ γ',
        (∀ t ∈ Ioo γ γ', deriv hardyZ t = 0 ↔ t = γ₁) ∧
        deriv (deriv hardyZ) γ₁ ≠ 0 ∧
        (∀ t ∈ Icc γ γ', t ≠ γ₁ → |hardyZ t| < |hardyZ γ₁|) ∧
        (∀ t ∈ Icc γ γ', t ≠ γ₁ → ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ <
          ‖riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * I)‖) ∧
        analyticOrderAt Z1 ((1 / 2 : ℂ) + (γ₁ : ℂ) * I) = 1 :=
  existsUnique_local_extremum_between_zeros_of_rh RiemannZeta.riemannHypothesis

end Papers.arxiv_2411_05573
