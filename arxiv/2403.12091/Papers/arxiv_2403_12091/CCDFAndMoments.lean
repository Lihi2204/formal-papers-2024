module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu
   Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution
   using uniformly distributed observation time", arXiv:2403.12091 (v2),
   https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12091.Defs
public import PaperLib.Probability.Distributions.DoublePareto
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
public import Mathlib.Analysis.Calculus.LHopital

/-!
# Complementary Cumulative Distribution Function and Moments (`arXiv:2403.12091` v1)

Formalizes Sections 3 and 4 of Yamamoto, Bando, Yanagawa, and Yamazaki (`arXiv:2403.12091v2`):
absolute-value-free PDF (`uniformTimeGBMPDF_eq_no_abs`), tail integrals $I_1(x), I_2(x)$
(`integral_Ioi_erfc_log_div`, `integral_Ioi_rpow_mul_erfc_log_div`), CCDF derivative, continuity,
boundary limits, tail-integral identity, unit normalization, zero-drift limit
(`uniformTimeGBMCCDFZeroDrift`, `tendsto_uniformTimeGBMCCDF_mutildeStar_zero`), $k$-th moments
(`integral_Ioi_zero_pow_mul_uniformTimeGBMPDF`), mean/variance (`uniformTimeGBMVarianceCorrected`),
and $E[S_T^k] < S_0^k$ (`uniformTimeGBMMoment_lt_pow`), with errata witnesses for Eq. (12)
and Sec. 4.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_12091

/-! ### Auxiliary asymptotic bounds, calculus helpers, and half-line `erfc` integrals -/
private lemma hasDerivAt_linear_div (a b c w : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (a * u + b) / c) (a / c) w := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    (((hasDerivAt_id w).const_mul a).add_const b).div_const c
private lemma erfc_le_exp_neg_sq_of_one_le {z : ℝ} (hz : 1 ≤ z) :
    TauCeti.Real.erfc z ≤ Real.exp (-z ^ 2) := by
  have hlt := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 0 (zero_lt_one.trans_le hz)
  simp only [TauCeti.Real.erfcAsympSum_zero, sub_zero, TauCeti.Real.erfcAsympCoeff_zero,
    mul_zero, pow_zero, div_one, mul_one, abs_of_pos (TauCeti.Real.erfc_pos z)] at hlt
  have hpi : 1 ≤ Real.sqrt Real.pi :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  exact hlt.le.trans (div_le_self (Real.exp_pos _).le (by nlinarith))
private lemma tendsto_exp_linear_sub_sq_atTop (a : ℝ) :
    Tendsto (fun z : ℝ ↦ Real.exp (a * z - z ^ 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot)
  filter_upwards [eventually_ge_atTop (max 0 (|a| + 1))] with z hz
  have hz0 := (le_max_left _ _).trans hz; have hza := (le_max_right _ _).trans hz
  have ha := le_abs_self a; nlinarith
private lemma tendsto_mul_exp_neg_sq_atTop :
    Tendsto (fun z : ℝ ↦ z * Real.exp (-z ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_exp_linear_sub_sq_atTop 1)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg hz (Real.exp_pos _).le),
    show Real.exp (1 * z - z ^ 2) = Real.exp z * Real.exp (-z ^ 2) by rw [← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp z]) (Real.exp_pos _).le
private lemma tendsto_sq_mul_erfc_atTop :
    Tendsto (fun z : ℝ ↦ z ^ 2 * TauCeti.Real.erfc z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_exp_linear_sub_sq_atTop 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) (TauCeti.Real.erfc_pos z).le),
    show Real.exp (1 * z - z ^ 2) = Real.exp z * Real.exp (-z ^ 2) by rw [← Real.exp_add]; ring_nf]
  have hsum := Real.sum_le_exp_of_nonneg (zero_le_one.trans hz) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, zero_add] at hsum
  exact mul_le_mul (by nlinarith [sq_nonneg (z - 2)]) (erfc_le_exp_neg_sq_of_one_le hz)
    (TauCeti.Real.erfc_pos z).le (Real.exp_pos z).le
private lemma tendsto_mul_erfc_atTop :
    Tendsto (fun z : ℝ ↦ z * TauCeti.Real.erfc z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_sq_mul_erfc_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hz) (TauCeti.Real.erfc_pos z).le)]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (TauCeti.Real.erfc_pos z).le
private lemma tendsto_exp_mul_erfc_atTop (a : ℝ) :
    Tendsto (fun z : ℝ ↦ Real.exp (a * z) * TauCeti.Real.erfc z) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_exp_linear_sub_sq_atTop a)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos z).le),
    show Real.exp (a * z - z ^ 2) = Real.exp (a * z) * Real.exp (-z ^ 2) by
      rw [← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq_of_one_le hz) (Real.exp_pos _).le
private lemma integrableOn_shifted_gaussian_Ioi (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (a * w - ((w + b) / c) ^ 2)) (Set.Ioi 0) := by
  refine (((integrable_exp_neg_mul_sq (show 0 < (c ^ 2)⁻¹ by positivity)).comp_sub_right
    (a * c ^ 2 / 2 - b)).const_mul (Real.exp (a ^ 2 * c ^ 2 / 4 - a * b))).integrableOn.congr_fun
    (fun w _ ↦ ?_) measurableSet_Ioi
  dsimp only [Function.comp_def]; rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring
private lemma integral_Ioi_shifted_gaussian (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi 0, Real.exp (a * w - ((w + b) / c) ^ 2) =
      (Real.sqrt Real.pi / 2) * c * Real.exp (a ^ 2 * c ^ 2 / 4 - a * b) *
        TauCeti.Real.erfc (b / c - a * c / 2) := by
  let F : ℝ → ℝ := fun w ↦ -(Real.sqrt Real.pi / 2) * c *
    Real.exp (a ^ 2 * c ^ 2 / 4 - a * b) * TauCeti.Real.erfc ((w + b - a * c ^ 2 / 2) / c)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (Real.exp (a * w - ((w + b) / c) ^ 2)) w := by
    intro w _; have harg : HasDerivAt (fun u : ℝ ↦ (u + b - a * c ^ 2 / 2) / c) c⁻¹ w := by
      simpa [one_mul, one_div, add_sub_assoc] using hasDerivAt_linear_div 1 (b - a * c ^ 2 / 2) c w
    refine (((TauCeti.Real.hasDerivAt_erfc ((w + b - a * c ^ 2 / 2) / c)).comp w harg).const_mul
      (-(Real.sqrt Real.pi / 2) * c * Real.exp (a ^ 2 * c ^ 2 / 4 - a * b))).congr_deriv ?_
    rw [← show Real.exp (a ^ 2 * c ^ 2 / 4 - a * b) *
        Real.exp (-(((w + b - a * c ^ 2 / 2) / c) ^ 2)) = Real.exp (a * w - ((w + b) / c) ^ 2) by
      rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring]; field_simp [hpi, hc.ne']
  have harg_top : Tendsto (fun w : ℝ ↦ (w + b - a * c ^ 2 / 2) / c) atTop atTop := by
    simpa [id, add_sub_assoc] using
      (tendsto_id.atTop_add (tendsto_const_nhds (x := b - a * c ^ 2 / 2))).atTop_div_const hc
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_shifted_gaussian_Ioi a b hc)
    (by simpa [F] using ((TauCeti.Real.tendsto_erfc_atTop.comp harg_top).const_mul
      (-(Real.sqrt Real.pi / 2) * c * Real.exp (a ^ 2 * c ^ 2 / 4 - a * b))))]
  dsimp [F]
  rw [show (0 + b - a * c ^ 2 / 2) / c = b / c - a * c / 2 by field_simp [hc.ne']; ring]; ring
private lemma integrableOn_mul_of_integrableOn_exp_mul {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ w : ℝ, 0 ≤ g w)
    (hint : IntegrableOn (fun w : ℝ ↦ Real.exp w * g w) (Set.Ioi 0)) :
    IntegrableOn (fun w : ℝ ↦ w * g w) (Set.Ioi 0) := by
  refine hint.mono' (continuous_id.mul hg_cont).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  rw [Real.norm_of_nonneg (mul_nonneg hw.le (hg_nonneg w))]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp w]) (hg_nonneg w)
private lemma integrableOn_mul_shifted_gaussian_Ioi (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ w * Real.exp (a * w - ((w + b) / c) ^ 2)) (Set.Ioi 0) :=
  integrableOn_mul_of_integrableOn_exp_mul
    (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub
      (((continuous_id.add continuous_const).div_const c).pow 2))) (fun _ ↦ (Real.exp_pos _).le)
    ((integrableOn_shifted_gaussian_Ioi (a + 1) b hc).congr_fun
      (fun w _ ↦ by dsimp only [Function.comp_def]; rw [← Real.exp_add]; congr 1; ring)
      measurableSet_Ioi)
private lemma integrableOn_exp_mul_erfc_linear_Ioi (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / c)) (Set.Ioi 0) := by
  let W : ℝ := max 0 (c - b); have hW0 : 0 ≤ W := le_max_left 0 (c - b)
  have hcont : Continuous (fun w : ℝ ↦ Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / c)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (TauCeti.Real.continuous_erfc.comp ((continuous_id.add continuous_const).div_const c))
  rw [← Set.Ioc_union_Ioi_eq_Ioi hW0]
  refine (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).union
    (((integrableOn_shifted_gaussian_Ioi a b hc).mono_set (Set.Ioi_subset_Ioi hW0)).mono'
      hcont.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : W < w)
  have hz : 1 ≤ (w + b) / c :=
    (one_le_div hc).mpr (by linarith [(le_max_right 0 (c - b)).trans hw.le])
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le),
    show Real.exp (a * w - ((w + b) / c) ^ 2) =
      Real.exp (a * w) * Real.exp (-(((w + b) / c) ^ 2)) by rw [← Real.exp_add]; ring_nf]
  exact mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq_of_one_le hz) (Real.exp_pos _).le
private lemma integrableOn_mul_erfc_linear_Ioi (a : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun w : ℝ ↦ w * Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c))
      (Set.Ioi 0) := by
  let g : ℝ → ℝ := fun w ↦ Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c)
  have hcont : Continuous g := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (TauCeti.Real.continuous_erfc.comp ((continuous_id.add continuous_const).div_const c))
  refine (integrableOn_mul_of_integrableOn_exp_mul hcont
    (fun _ ↦ mul_nonneg (Real.exp_pos _).le (TauCeti.Real.erfc_pos _).le)
    ((integrableOn_exp_mul_erfc_linear_Ioi (a + 1) 0 hc).congr_fun
      (fun w _ ↦ by dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
      measurableSet_Ioi)).congr_fun (fun w _ ↦ by dsimp only [g]; ring) measurableSet_Ioi
private lemma integral_Ioi_exp_mul_erfc_linear {a : ℝ} (ha : a ≠ 0) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi 0, Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / c) =
      (1 / a) * (Real.exp (a ^ 2 * c ^ 2 / 4 - a * b) * TauCeti.Real.erfc (b / c - a * c / 2) -
        TauCeti.Real.erfc (b / c)) := by
  let F : ℝ → ℝ := fun w ↦ (1 / a) * (Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / c))
  let g : ℝ → ℝ := fun w ↦ Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / c) -
    (2 / (a * c * Real.sqrt Real.pi)) * Real.exp (a * w - ((w + b) / c) ^ 2)
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (g w) w := fun w _ ↦ by
    refine ((((hasDerivAt_id w).const_mul a).exp.mul ((TauCeti.Real.hasDerivAt_erfc
      ((w + b) / c)).comp w (((hasDerivAt_id w).add_const b).div_const c))).const_mul
      (1 / a)).congr_deriv ?_
    dsimp [g, Function.comp_def]; rw [← show Real.exp (a * w) * Real.exp (-(((w + b) / c) ^ 2)) =
        Real.exp (a * w - ((w + b) / c) ^ 2) by rw [← Real.exp_add]; ring_nf]
    field_simp [ha, hc.ne', hpi]; ring
  have harg_top : Tendsto (fun w : ℝ ↦ (w + b) / c) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hc
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 := ((tendsto_exp_mul_erfc_atTop (a * c)).comp harg_top).const_mul
      ((1 / a) * Real.exp (-a * b))
    simp only [mul_zero] at h1; refine h1.congr fun w ↦ ?_; dsimp [F, Function.comp_def]
    rw [mul_assoc (1 / a), ← mul_assoc (Real.exp (-a * b)),
      show Real.exp (-a * b) * Real.exp (a * c * ((w + b) / c)) = Real.exp (a * w) by
        rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring]
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_exp_mul_erfc_linear_Ioi a b hc).sub
      ((integrableOn_shifted_gaussian_Ioi a b hc).const_mul _)) htop
  rw [MeasureTheory.integral_sub (integrableOn_exp_mul_erfc_linear_Ioi a b hc)
      ((integrableOn_shifted_gaussian_Ioi a b hc).const_mul _),
    MeasureTheory.integral_const_mul, integral_Ioi_shifted_gaussian a b hc] at hftc
  dsimp only [F] at hftc; simp only [mul_zero, Real.exp_zero, zero_add, one_mul] at hftc
  rw [sub_eq_iff_eq_add] at hftc; rw [hftc]; field_simp [ha, hc.ne', hpi]; ring
private lemma integral_Ioi_erfc_linear (b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi 0, TauCeti.Real.erfc ((w + b) / c) =
      (c / Real.sqrt Real.pi) * Real.exp (-(b / c) ^ 2) - b * TauCeti.Real.erfc (b / c) := by
  let F : ℝ → ℝ := fun w ↦ (w + b) * TauCeti.Real.erfc ((w + b) / c) -
    (c / Real.sqrt Real.pi) * Real.exp (-(((w + b) / c) ^ 2))
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (TauCeti.Real.erfc ((w + b) / c)) w := by
    intro w _; have h1 := (hasDerivAt_id w).add_const b
    have hsq := (((h1.div_const c).pow 2).neg).congr_deriv
      (by simp : -(↑2 * ((w + b) / c) ^ (2 - 1) * (1 * c⁻¹)) = -(2 * ((w + b) / c) * c⁻¹))
    refine ((h1.mul ((TauCeti.Real.hasDerivAt_erfc ((w + b) / c)).comp w
      (h1.div_const c))).sub (hsq.exp.const_mul (c / Real.sqrt Real.pi))).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.neg_apply, Pi.pow_apply, id]; field_simp [hc.ne', hpi]; ring
  have harg_top : Tendsto (fun w : ℝ ↦ (w + b) / c) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hc
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsub := ((tendsto_mul_erfc_atTop.comp harg_top).const_mul c).sub
      (((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_pow_atTop (n := 2) (by norm_num)))).comp harg_top).const_mul
        (c / Real.sqrt Real.pi))
    simp only [mul_zero, sub_zero] at hsub
    refine hsub.congr fun w ↦ ?_; dsimp [F, Function.comp_def]; field_simp [hc.ne']
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (by simpa using integrableOn_exp_mul_erfc_linear_Ioi 0 b hc) htop]
  dsimp [F]; simp only [zero_add]; ring
private lemma integral_Ioi_mul_exp_mul_erfc_linear {a : ℝ} (ha : a ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∫ w in Set.Ioi 0, w * Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c) =
      1 / a ^ 2 + c / (a * Real.sqrt Real.pi) +
        (c / Real.sqrt Real.pi - 2 / (a ^ 2 * c * Real.sqrt Real.pi)) *
          ∫ w in Set.Ioi 0, Real.exp (a * w - ((w + 0) / c) ^ 2) := by
  let G0 : ℝ → ℝ := fun w ↦ Real.exp (a * w - ((w + 0) / c) ^ 2)
  have harg_top : Tendsto (fun w : ℝ ↦ w / c) atTop atTop := tendsto_id.atTop_div_const hc
  have hexp_top : Tendsto G0 atTop (𝓝 0) := by
    refine ((tendsto_exp_linear_sub_sq_atTop (a * c)).comp harg_top).congr fun w ↦ ?_
    dsimp [G0, Function.comp_def]; congr 1; field_simp [hc.ne']; ring
  have hgauss_mul : ∫ w in Set.Ioi 0, w * G0 w =
      c ^ 2 / 2 + (a * c ^ 2 / 2) * ∫ w in Set.Ioi 0, G0 w := by
    let G : ℝ → ℝ := fun w ↦ -(c ^ 2 / 2) * G0 w
    have hG : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt G (w * G0 w - (a * c ^ 2 / 2) * G0 w) w := by
      intro w _
      have h1 := ((hasDerivAt_id w).const_mul a).congr_deriv (by ring : a * 1 = a)
      have h2 := ((((hasDerivAt_id w).add_const 0).div_const c).pow 2).congr_deriv
        (by norm_num : (2 : ℝ) * ((w + 0) / c) ^ 1 * (1 / c) = 2 * ((w + 0) / c) * c⁻¹)
      refine ((h1.sub h2).exp.const_mul (-(c ^ 2 / 2))).congr_deriv ?_
      dsimp [G0]; simp only [add_zero]; field_simp [hc.ne']; ring
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hG
      ((integrableOn_mul_shifted_gaussian_Ioi a 0 hc).sub
        ((integrableOn_shifted_gaussian_Ioi a 0 hc).const_mul _))
      (by simpa [G, neg_mul] using hexp_top.const_mul (-(c ^ 2 / 2)))
    rw [MeasureTheory.integral_sub (integrableOn_mul_shifted_gaussian_Ioi a 0 hc)
        ((integrableOn_shifted_gaussian_Ioi a 0 hc).const_mul _),
      MeasureTheory.integral_const_mul] at hftc
    dsimp only [G, G0] at hftc; simp only [mul_zero, zero_add, zero_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.exp_zero, mul_one] at hftc
    linarith
  let F : ℝ → ℝ := fun w ↦
    (1 / a) * (w - 1 / a) * Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c)
  let g : ℝ → ℝ := fun w ↦ w * Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c) -
    (2 / (a * c * Real.sqrt Real.pi)) * (w * G0 w - (1 / a) * G0 w)
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (g w) w := by
    intro w _
    have hlin := (((hasDerivAt_id w).sub_const (1 / a)).const_mul (1 / a)).congr_deriv
      (by ring : (1 / a) * 1 = 1 / a)
    have herfc_d := (TauCeti.Real.hasDerivAt_erfc ((w + 0) / c)).comp w
      (((hasDerivAt_id w).add_const 0).div_const c)
    refine ((hlin.mul ((hasDerivAt_id w).const_mul a).exp).mul herfc_d).congr_deriv ?_
    dsimp [g, G0, Function.comp_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hexp_mul : Real.exp (a * w) * Real.exp (-(((w + 0) / c) ^ 2)) =
        Real.exp (a * w - ((w + 0) / c) ^ 2) := by rw [← Real.exp_add]; ring_nf
    rw [← hexp_mul]; field_simp [ha, hc.ne', hpi]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [Function.comp_def, mul_zero] using
      ((tendsto_exp_mul_erfc_atTop ((a + 1) * c)).comp harg_top).const_mul (2 * |1 / a| + 1))
    filter_upwards [eventually_ge_atTop (max 1 (|1 / a| + 1))] with w hw
    have hw1 : 1 ≤ w := (le_max_left _ _).trans hw; have hw0 : 0 ≤ w := zero_le_one.trans hw1
    have hwa : |1 / a| ≤ w := by linarith [(le_max_right _ _).trans hw]
    have hsub : |w - 1 / a| ≤ 2 * w := by
      have := abs_sub w (1 / a); rw [abs_of_nonneg hw0] at this; linarith
    have hpoly : |(1 / a) * (w - 1 / a)| ≤ (2 * |1 / a| + 1) * Real.exp w := by
      rw [abs_mul]; calc
        |1 / a| * |w - 1 / a| ≤ |1 / a| * (2 * w) := mul_le_mul_of_nonneg_left hsub (abs_nonneg _)
        _ ≤ (2 * |1 / a| + 1) * w := by nlinarith
        _ ≤ (2 * |1 / a| + 1) * Real.exp w :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp w]) (by positivity)
    dsimp [F]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (TauCeti.Real.erfc_pos _), add_zero,
      ← show Real.exp w * Real.exp (a * w) = Real.exp ((a + 1) * c * (w / c)) by
        rw [← Real.exp_add]; congr 1; field_simp [hc.ne']; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le)
      (TauCeti.Real.erfc_pos _).le).trans_eq (by ring)
  have hint_G0 : IntegrableOn (fun w : ℝ ↦ w * G0 w - (1 / a) * G0 w) (Set.Ioi 0) :=
    (integrableOn_mul_shifted_gaussian_Ioi a 0 hc).sub
      ((integrableOn_shifted_gaussian_Ioi a 0 hc).const_mul (1 / a))
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((integrableOn_mul_erfc_linear_Ioi a hc).sub
      (hint_G0.const_mul (2 / (a * c * Real.sqrt Real.pi)))) htop
  dsimp only [g] at hftc
  rw [MeasureTheory.integral_sub (integrableOn_mul_erfc_linear_Ioi a hc)
      (hint_G0.const_mul (2 / (a * c * Real.sqrt Real.pi))),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_mul_shifted_gaussian_Ioi a 0 hc)
      ((integrableOn_shifted_gaussian_Ioi a 0 hc).const_mul (1 / a)),
    MeasureTheory.integral_const_mul, hgauss_mul] at hftc
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'; dsimp only [F] at hftc
  simp only [mul_zero, zero_sub, Real.exp_zero, zero_add, zero_div, TauCeti.Real.erfc_zero,
    mul_one] at hftc
  set J0 : ℝ := ∫ w in Set.Ioi 0, Real.exp (a * w - ((w + 0) / c) ^ 2)
  set J1 : ℝ := ∫ w in Set.Ioi 0, w * Real.exp (a * w) * TauCeti.Real.erfc ((w + 0) / c)
  change J1 - 2 / (a * c * Real.sqrt Real.pi) * ((c ^ 2 / 2 + a * c ^ 2 / 2 * J0) - 1 / a * J0) =
    -(1 / a * -(1 / a)) at hftc
  have hlin_alg : 0 - 1 / a * -(1 / a) =
      J1 - (1 / a ^ 2 + c / (a * Real.sqrt Real.pi) +
        (c / Real.sqrt Real.pi - 2 / (a ^ 2 * c * Real.sqrt Real.pi)) * J0) + 1 / a ^ 2 := by
    rw [zero_sub, ← hftc]; field_simp [ha, hc.ne', hpi]; ring
  rw [show 0 - 1 / a * -(1 / a) = 1 / a ^ 2 by ring] at hlin_alg; linarith
private lemma hasDerivAt_log_div_const {s0 y : ℝ} (hs0 : 0 < s0) (hy : 0 < y) :
    HasDerivAt (fun u : ℝ ↦ Real.log (u / s0)) y⁻¹ y := by
  refine ((Real.hasDerivAt_log (div_pos hy hs0).ne').comp y
    ((hasDerivAt_id y).div_const s0)).congr_deriv ?_
  field_simp [hs0.ne', hy.ne']
private lemma hasDerivAt_rpow_div_const {s0 y : ℝ} (hs0 : 0 < s0) (hy : 0 < y) (p : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u / s0) ^ p) (p * (y / s0) ^ p * y⁻¹) y := by
  refine ((((hasDerivAt_log_div_const hs0 hy).mul_const p).exp).congr_of_eventuallyEq
    ?_).congr_deriv (by rw [← Real.rpow_def_of_pos (div_pos hy hs0) p]; ring)
  filter_upwards [eventually_gt_nhds hy] with u hu; exact Real.rpow_def_of_pos (div_pos hu hs0) p
private lemma erfc_log_div_sub_le_exp {s0 b sigmaStar y : ℝ} (hs0 : 0 < s0) (hσ : 0 < sigmaStar)
    (hy : s0 * Real.exp (b + Real.sqrt 2 * sigmaStar) ≤ y) :
    TauCeti.Real.erfc ((Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar)) ≤
      Real.exp (-((Real.log (y / s0) - b) ^ 2 / (2 * sigmaStar ^ 2))) := by
  have hz : 1 ≤ (Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar) := by
    rw [one_le_div (by positivity), le_sub_iff_add_le',
      ← Real.log_exp (b + Real.sqrt 2 * sigmaStar)]
    exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ hs0).mpr (by linarith))
  simpa only [show -(((Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar)) ^ 2) =
      -((Real.log (y / s0) - b) ^ 2 / (2 * sigmaStar ^ 2)) by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]] using erfc_le_exp_neg_sq_of_one_le hz
private lemma tendsto_log_div_sub_div_atTop {s0 : ℝ} (hs0 : 0 < s0) (b : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (fun y : ℝ ↦ (Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar)) atTop atTop :=
  (((Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs0)).atTop_add
    tendsto_const_nhds).atTop_div_const (by positivity))
private lemma tendsto_exp_neg_log_div_sq_atTop {s0 : ℝ} (hs0 : 0 < s0) (b : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (fun y : ℝ ↦ Real.exp (-((Real.log (y / s0) - b) ^ 2 / (2 * sigmaStar ^ 2))))
      atTop (𝓝 0) := by
  refine ((Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).comp
    (tendsto_log_div_sub_div_atTop hs0 b hσ)).congr fun y ↦ ?_
  dsimp [Function.comp_def]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]

/-! ### Absolute-value-free PDF and exact tail integrals $I_1(x)$ and $I_2(x)$ -/

/-- Absolute-value-free representation of `uniformTimeGBMPDF` for `s0 > 0`,
$\tilde{\mu}_\ast \ne 0$, and `x > 0` (`manuscript.tex`, Section 3). -/
theorem uniformTimeGBMPDF_eq_no_abs {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) {x : ℝ} (hx : 0 < x) :
    uniformTimeGBMPDF s0 mutildeStar sigmaStar x =
      let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
      (1 / (2 * mutildeStar * x)) *
        (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) +
          (1 - sgnVal) * ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) - 1)) := by
  rcases lt_trichotomy s0 x with hgt | rfl | hlt
  · rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hgt]
    simp only [hgt, ↓reduceIte, sub_self, zero_mul, add_zero]
  · rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar]
    simp only [lt_irrefl, ↓reduceIte, div_self hs0.ne', Real.log_one, Real.one_rpow, one_mul,
      zero_sub, zero_add, sub_self, mul_zero, add_zero]
    rw [show -mutildeStar / (Real.sqrt 2 * sigmaStar) =
      -(mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
    field_simp [hm, hs0.ne']; ring
  · rw [uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar hx hlt]
    simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte]
    rw [show (-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar) =
        -((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) by ring,
      show (-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar) =
        -((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) by ring,
      TauCeti.Real.erfc_neg, TauCeti.Real.erfc_neg]; ring
private lemma rpow_mul_exp_add_sq_eq {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar sigmaStar : ℝ) {y : ℝ}
    (hy : 0 < y) :
    (y / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
        Real.exp (-((Real.log (y / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) =
      Real.exp (-((Real.log (y / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) := by
  by_cases hσ : sigmaStar = 0; · simp [hσ]
  · rw [Real.rpow_def_of_pos (div_pos hy hs0), ← Real.exp_add]; congr 1; field_simp [hσ]; ring
private lemma integrableOn_rpow_mul_erfc_log_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar p b : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x)
    (hpb : ∀ y : ℝ, 0 < y →
      (y / s0) ^ p * Real.exp (-((Real.log (y / s0) - b) ^ 2 / (2 * sigmaStar ^ 2))) =
        Real.exp (-((Real.log (y / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)))) :
    IntegrableOn (fun y : ℝ ↦ (y / s0) ^ p *
        TauCeti.Real.erfc ((Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar)) / y)
      (Set.Ioi x) := by
  let X : ℝ := max x (s0 * Real.exp (b + Real.sqrt 2 * sigmaStar))
  have hX : x ≤ X := le_max_left _ _
  have hcont : ContinuousOn (fun y : ℝ ↦ (y / s0) ^ p *
      TauCeti.Real.erfc ((Real.log (y / s0) - b) / (Real.sqrt 2 * sigmaStar)) / y) (Set.Ioi 0) :=
    ((ContinuousOn.rpow_const (continuousOn_id.div_const s0) fun y hy ↦
      Or.inl (div_pos hy hs0).ne').mul (TauCeti.Real.continuous_erfc.comp_continuousOn
        (((Real.continuousOn_log.comp (continuousOn_id.div_const s0) fun y hy ↦
          (div_pos hy hs0).ne').sub continuousOn_const).div_const _))).div
      continuousOn_id fun y hy ↦ hy.ne'
  have hint_ln : IntegrableOn (fun y : ℝ ↦ (Real.sqrt (2 * Real.pi) * sigmaStar) *
      ProbabilityTheory.lognormalPDFReal (Real.log s0 + mutildeStar) sigmaStar y) (Set.Ioi 0) :=
    (ProbabilityTheory.integrableOn_lognormalPDFReal_Ioi_zero
      (Real.log s0 + mutildeStar) hσ).const_mul _
  rw [← Set.Ioc_union_Ioi_eq_Ioi hX]
  refine ((hcont.mono fun y (hy : y ∈ Set.Icc x X) ↦ hx.trans_le hy.1).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self).union ((hint_ln.mono_set
      (Set.Ioi_subset_Ioi (hx.trans_le hX).le)).mono'
      ((hcont.mono (Set.Ioi_subset_Ioi (hx.trans_le hX).le)).aestronglyMeasurable
        measurableSet_Ioi) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : X < y)
  have hy0 : 0 < y := (hx.trans_le hX).trans hy
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos hy0 hs0).le _)
      (TauCeti.Real.erfc_pos _).le) hy0.le), ProbabilityTheory.lognormalPDFReal_of_pos _ _ hy0,
    show Real.sqrt (2 * Real.pi) * sigmaStar * ((Real.sqrt (2 * Real.pi) * sigmaStar * y)⁻¹ *
        Real.exp (-((Real.log y - (Real.log s0 + mutildeStar)) ^ 2 / (2 * sigmaStar ^ 2)))) =
      (y / s0) ^ p * Real.exp (-((Real.log (y / s0) - b) ^ 2 / (2 * sigmaStar ^ 2))) / y by
      rw [hpb y hy0, Real.log_div hy0.ne' hs0.ne']; field_simp [hsqrt_ne, hσ.ne', hy0.ne']
      congr 2; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (erfc_log_div_sub_le_exp hs0 hσ ((le_max_right _ _).trans hy.le))
    (Real.rpow_nonneg (div_pos hy0 hs0).le _)) hy0.le
private lemma integrableOn_erfc_log_div_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ TauCeti.Real.erfc
      ((Real.log (y / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) / y) (Set.Ioi x) := by
  simpa using integrableOn_rpow_mul_erfc_log_Ioi hs0 mutildeStar 0 mutildeStar hσ hx (by simp)

/-- Exact evaluation of the first auxiliary tail integral $I_1(x)$ (`manuscript.tex`, Section 3). -/
theorem integral_Ioi_erfc_log_div {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    ∫ y in Set.Ioi x,
        TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) / y =
      Real.sqrt (2 / Real.pi) * sigmaStar *
          Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) -
        (Real.log (x / s0) - mutildeStar) *
          TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar
  let F : ℝ → ℝ := fun y ↦ (Real.log (y / s0) - mutildeStar) *
      TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / s2) -
    Real.sqrt (2 / Real.pi) * sigmaStar *
      Real.exp (-((Real.log (y / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)))
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hderiv : ∀ y ∈ Set.Ici x,
      HasDerivAt F (TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / s2) / y) y := by
    intro y hy; have hy0 : 0 < y := hx.trans_le hy
    have hlog := (hasDerivAt_log_div_const hs0 hy0).sub_const mutildeStar
    have hsq := (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg).congr_deriv
      (by simp : -(↑2 * (Real.log (y / s0) - mutildeStar) ^ (2 - 1) * y⁻¹ /
        (2 * sigmaStar ^ 2)) = -(2 * (Real.log (y / s0) - mutildeStar) * y⁻¹ / (2 * sigmaStar ^ 2)))
    refine ((hlog.mul ((TauCeti.Real.hasDerivAt_erfc
      ((Real.log (y / s0) - mutildeStar) / s2)).comp y (hlog.div_const s2))).sub
      (hsq.exp.const_mul (Real.sqrt (2 / Real.pi) * sigmaStar))).congr_deriv ?_
    dsimp only [Function.comp_def, Pi.neg_apply, Pi.div_apply, Pi.pow_apply, s2]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sqrt_div zero_le_two]
    field_simp [hy0.ne', hσ.ne', hpi, htwo]; rw [Real.sq_sqrt zero_le_two]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsub := ((tendsto_mul_erfc_atTop.comp
        (tendsto_log_div_sub_div_atTop hs0 mutildeStar hσ)).const_mul s2).sub
      ((tendsto_exp_neg_log_div_sq_atTop hs0 mutildeStar hσ).const_mul
        (Real.sqrt (2 / Real.pi) * sigmaStar))
    simp only [mul_zero, sub_zero] at hsub; refine hsub.congr fun y ↦ ?_
    dsimp [F, Function.comp_def, s2]; field_simp [htwo, hσ.ne']
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_erfc_log_div_Ioi hs0 mutildeStar hσ hx) htop]; dsimp [F, s2]; ring
private lemma integrableOn_rpow_mul_erfc_log_div_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    IntegrableOn (fun y : ℝ ↦ (y / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
      TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) / y)
      (Set.Ioi x) := by
  simpa only [sub_neg_eq_add] using integrableOn_rpow_mul_erfc_log_Ioi hs0 mutildeStar
    (2 * mutildeStar / sigmaStar ^ 2) (-mutildeStar) hσ hx (fun y hy ↦ by
      rw [sub_neg_eq_add]; exact rpow_mul_exp_add_sq_eq hs0 mutildeStar sigmaStar hy)
private lemma tendsto_rpow_mul_erfc_atTop {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) (c : ℝ) :
    Tendsto (fun y : ℝ ↦ c * (y / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
        TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
      atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa using (tendsto_exp_neg_log_div_sq_atTop hs0 mutildeStar hσ).const_mul |c|)
  filter_upwards [eventually_gt_atTop
    (max 0 (s0 * Real.exp (-mutildeStar + Real.sqrt 2 * sigmaStar)))] with y hy
  have hy0 : 0 < y := (le_max_left _ _).trans_lt hy
  have hbound := erfc_log_div_sub_le_exp hs0 hσ ((le_max_right _ _).trans hy.le)
  rw [sub_neg_eq_add] at hbound; rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (div_pos hy0 hs0) _), abs_of_pos (TauCeti.Real.erfc_pos _),
    ← rpow_mul_exp_add_sq_eq hs0 mutildeStar sigmaStar hy0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound
    (Real.rpow_nonneg (div_pos hy0 hs0).le _)) (abs_nonneg _)

/-- Exact evaluation of the second tail integral $I_2(x)$ (`manuscript.tex`, Section 3). -/
theorem integral_Ioi_rpow_mul_erfc_log_div {s0 mutildeStar : ℝ} (hs0 : 0 < s0)
    (hm : mutildeStar ≠ 0) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    ∫ y in Set.Ioi x, (y / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) / y =
      (sigmaStar ^ 2 / (2 * mutildeStar)) *
          TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        (sigmaStar ^ 2 / (2 * mutildeStar)) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar; let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar); let F : ℝ → ℝ := fun y ↦ c * (y / s0) ^ p *
      TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / s2) -
    c * TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / s2)
  have hderiv : ∀ y ∈ Set.Ici x, HasDerivAt F
      ((y / s0) ^ p * TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / s2) / y) y := by
    intro y hy; have hy0 : 0 < y := hx.trans_le hy; have hlog := hasDerivAt_log_div_const hs0 hy0
    refine ((((hasDerivAt_rpow_div_const hs0 hy0 p).const_mul c).mul
      ((TauCeti.Real.hasDerivAt_erfc ((Real.log (y / s0) + mutildeStar) / s2)).comp y
        ((hlog.add_const mutildeStar).div_const s2))).sub
      (((TauCeti.Real.hasDerivAt_erfc ((Real.log (y / s0) - mutildeStar) / s2)).comp y
        ((hlog.sub_const mutildeStar).div_const s2)).const_mul c)).congr_deriv ?_
    dsimp only [Function.comp_def, s2]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hexp_s2_add : -(((Real.log (y / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) =
        -((Real.log (y / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hexp_s2_sub : -(((Real.log (y / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) =
        -((Real.log (y / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    rw [hexp_s2_add, hexp_s2_sub, ← rpow_mul_exp_add_sq_eq hs0 mutildeStar sigmaStar hy0]
    dsimp [c, p]; field_simp [hm, hσ.ne', hy0.ne', hpi, htwo]; ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have h2 := ((TauCeti.Real.tendsto_erfc_atTop.comp
      (tendsto_log_div_sub_div_atTop hs0 mutildeStar hσ)).const_mul c)
    simpa [F, c, p, s2] using (tendsto_rpow_mul_erfc_atTop hs0 mutildeStar hσ c).sub h2
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_rpow_mul_erfc_log_div_Ioi hs0 mutildeStar hσ hx) htop]; dsimp [F, c, p, s2]; ring

/-! ### CCDF derivative, continuity, boundary limits, and normalization -/
private lemma hasDerivAt_uniformTimeGBMCCDFRight {s0 mutildeStar : ℝ} (hs0 : 0 < s0)
    (hm : mutildeStar ≠ 0) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ -((1 / (2 * mutildeStar)) * (Real.sqrt (2 / Real.pi) * sigmaStar *
              Real.exp (-((Real.log (y / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
            (sigmaStar ^ 2 / (2 * mutildeStar)) * (y / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
              TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
            (Real.log (y / s0) - mutildeStar + sigmaStar ^ 2 / (2 * mutildeStar)) *
              TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)))))
      ((1 / (2 * mutildeStar * x)) *
        (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc
              ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))) x := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar; let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar); have hlog := hasDerivAt_log_div_const hs0 hx
  have herfc2 := (TauCeti.Real.hasDerivAt_erfc
    ((Real.log (x / s0) - mutildeStar) / s2)).comp x ((hlog.sub_const mutildeStar).div_const s2)
  have hsq := ((((hlog.sub_const mutildeStar).pow 2).div_const (2 * sigmaStar ^ 2)).neg).congr_deriv
    (by simp : -(↑2 * (Real.log (x / s0) - mutildeStar) ^ (2 - 1) * x⁻¹ /
      (2 * sigmaStar ^ 2)) = -(2 * (Real.log (x / s0) - mutildeStar) * x⁻¹ / (2 * sigmaStar ^ 2)))
  have hlin := (hlog.sub_const mutildeStar).add_const c
  refine (((((hsq.exp.const_mul (Real.sqrt (2 / Real.pi) * sigmaStar)).add
    (((hasDerivAt_rpow_div_const hs0 hx p).const_mul c).mul
      ((TauCeti.Real.hasDerivAt_erfc ((Real.log (x / s0) + mutildeStar) / s2)).comp x
        ((hlog.add_const mutildeStar).div_const s2)))).sub
    (hlin.mul herfc2)).const_mul (1 / (2 * mutildeStar))).neg).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.neg_apply, Pi.div_apply, Pi.pow_apply, s2]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hrp : (x / s0) ^ p *
      Real.exp (-((Real.log (x / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) =
    Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) :=
    rpow_mul_exp_add_sq_eq hs0 mutildeStar sigmaStar hx
  rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sqrt_div zero_le_two,
    show (c * (x / s0) ^ p) * (-(2 / Real.sqrt Real.pi *
        Real.exp (-((Real.log (x / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)))) *
      (x⁻¹ / (Real.sqrt 2 * sigmaStar))) =
      -(2 * c / (Real.sqrt Real.pi * Real.sqrt 2 * sigmaStar * x)) *
      ((x / s0) ^ p * Real.exp (-((Real.log (x / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))))
      by ring, hrp]
  dsimp [c, p]; field_simp [hm, hσ.ne', hx.ne', hpi, htwo]; rw [Real.sq_sqrt zero_le_two]; ring

/-- Derivative of `-uniformTimeGBMCCDF` at `x > 0` (`x ≠ s0`) equals `uniformTimeGBMPDF`. -/
theorem hasDerivAt_neg_uniformTimeGBMCCDF {s0 mutildeStar : ℝ} (hs0 : 0 < s0)
    (hm : mutildeStar ≠ 0) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) (hxs : x ≠ s0) :
    HasDerivAt (fun y : ℝ ↦ -uniformTimeGBMCCDF s0 mutildeStar sigmaStar y)
      (uniformTimeGBMPDF s0 mutildeStar sigmaStar x) x := by
  rcases lt_or_gt_of_ne hxs with hlt | hgt
  · let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2; let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar)
    refine (((hasDerivAt_uniformTimeGBMCCDFRight hs0 hm hσ hx).add
      (((((hasDerivAt_rpow_div_const hs0 hx p).const_mul c).const_sub c).add
        (hasDerivAt_log_div_const hs0 hx)).const_mul (1 / mutildeStar)).neg).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds hx hlt] with y hy
          rw [uniformTimeGBMCCDF_of_lt_s0 s0 hm sigmaStar hy.1 hy.2]
          dsimp [c, p]; ring)).congr_deriv ?_
    rw [uniformTimeGBMPDF_eq_no_abs hs0 hm sigmaStar hx]
    simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte]; dsimp [c, p]
    field_simp [hm, hσ.ne', hx.ne']; ring
  · refine ((hasDerivAt_uniformTimeGBMCCDFRight hs0 hm hσ hx).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        rw [uniformTimeGBMCCDF_of_ge_s0 hs0 hm sigmaStar hy.le])).congr_deriv ?_
    rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hgt]

/-- Continuity of `uniformTimeGBMCCDF` on `(0, ∞)` (including across the kink point `x = s0`). -/
theorem continuousOn_uniformTimeGBMCCDF_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (_hσ : 0 < sigmaStar) :
    ContinuousOn (uniformTimeGBMCCDF s0 mutildeStar sigmaStar) (Set.Ioi 0) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar
  have hlog : ContinuousOn (fun x : ℝ ↦ Real.log (x / s0)) (Set.Ioi 0) :=
    Real.continuousOn_log.comp (continuousOn_id.div_const s0) fun x hx ↦ (div_pos hx hs0).ne'
  by_cases hm : mutildeStar = 0
  · subst hm; have herfc := TauCeti.Real.continuous_erfc.comp_continuousOn (hlog.div_const s2)
    exact (((herfc.div_const 2).sub (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg)))).add
      ((continuousOn_const.mul (hlog.pow 2)).mul herfc)).congr
      fun x hx ↦ uniformTimeGBMCCDF_mutildeStar_zero s0 sigmaStar hx
  · let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2; let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar)
    have hrpow : ContinuousOn (fun x : ℝ ↦ (x / s0) ^ p) (Set.Ioi 0) :=
      ContinuousOn.rpow_const (continuousOn_id.div_const s0) fun x hx ↦ Or.inl (div_pos hx hs0).ne'
    let F_R : ℝ → ℝ := fun x ↦ (1 / (2 * mutildeStar)) * (Real.sqrt (2 / Real.pi) * sigmaStar *
            Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
          c * (x / s0) ^ p * TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / s2) -
          (Real.log (x / s0) - mutildeStar + c) *
            TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / s2))
    let F_L : ℝ → ℝ := fun x ↦
      F_R x + (1 / mutildeStar) * (c - c * (x / s0) ^ p + Real.log (x / s0))
    have hcontR : ContinuousOn F_R (Set.Ioi 0) := continuousOn_const.mul
      (((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
          ((((hlog.sub continuousOn_const).pow 2).div_const (2 * sigmaStar ^ 2)).neg))).add
        ((continuousOn_const.mul hrpow).mul (TauCeti.Real.continuous_erfc.comp_continuousOn
          ((hlog.add continuousOn_const).div_const s2)))).sub
        (((hlog.sub continuousOn_const).add continuousOn_const).mul
          (TauCeti.Real.continuous_erfc.comp_continuousOn
            ((hlog.sub continuousOn_const).div_const s2))))
    have hcontL : ContinuousOn F_L (Set.Ioi 0) := hcontR.add (continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.mul hrpow)).add hlog))
    intro x hx; rcases lt_trichotomy x s0 with hlt | rfl | hgt
    · exact (((hcontL x hx).continuousAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hx hlt] with y hy
        exact uniformTimeGBMCCDF_of_lt_s0 s0 hm sigmaStar hy.1 hy.2)).continuousWithinAt
    · have h_at : uniformTimeGBMCCDF x mutildeStar sigmaStar x = F_L x := by
        rw [uniformTimeGBMCCDF_of_ge_s0 hx hm sigmaStar le_rfl]; dsimp [F_L, F_R, c, p, s2]
        simp [div_self hx.ne']
      refine (continuousAt_iff_continuous_left_right.mpr ⟨
        (((hcontL x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt).congr_of_eventuallyEq
          (by rw [eventuallyEq_nhdsWithin_iff]; filter_upwards [Ioi_mem_nhds hx] with y hy0 hy_le
              rcases lt_or_eq_of_le hy_le with hylt | rfl
              · exact uniformTimeGBMCCDF_of_lt_s0 x hm sigmaStar hy0 hylt
              · exact h_at) h_at,
        (((hcontR x hx).continuousAt (Ioi_mem_nhds hx)).continuousWithinAt).congr
          (fun y hy ↦ uniformTimeGBMCCDF_of_ge_s0 hx hm sigmaStar hy)
          (uniformTimeGBMCCDF_of_ge_s0 hx hm sigmaStar le_rfl)⟩).continuousWithinAt
    · exact (((hcontR x hx).continuousAt (Ioi_mem_nhds hx)).congr_of_eventuallyEq (by
        filter_upwards [eventually_gt_nhds hgt] with y hy
        exact uniformTimeGBMCCDF_of_ge_s0 hs0 hm sigmaStar hy.le)).continuousWithinAt

/-- Limit $\lim_{x \to +\infty} F_{\mathrm{uni}}(x) = 0$ for `s0 > 0` and $\sigma_\ast > 0$. -/
theorem tendsto_uniformTimeGBMCCDF_atTop {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (uniformTimeGBMCCDF s0 mutildeStar sigmaStar) atTop (𝓝 0) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  by_cases hm : mutildeStar = 0
  · subst hm
    have harg : Tendsto (fun x : ℝ ↦ Real.log (x / s0) / s2) atTop atTop :=
      (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs0)).atTop_div_const (by positivity)
    have hsq := (tendsto_sq_mul_erfc_atTop.comp harg).congr fun x ↦ by dsimp [Function.comp_def, s2]
    have hexp0 := tendsto_exp_neg_log_div_sq_atTop hs0 0 hσ; simp only [sub_zero] at hexp0
    have hlim := (((TauCeti.Real.tendsto_erfc_atTop.comp harg).div_const 2).sub
      (hexp0.const_mul (1 / (2 * Real.sqrt (2 * Real.pi) * sigmaStar)))).add hsq
    simp only [zero_div, mul_zero, sub_zero, add_zero] at hlim
    refine hlim.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [Function.comp_def, s2]; rw [uniformTimeGBMCCDF_mutildeStar_zero s0 sigmaStar hx,
      div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
  · let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2; let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar)
    have harg2 := tendsto_log_div_sub_div_atTop hs0 mutildeStar hσ
    have hthird := (((tendsto_mul_erfc_atTop.comp harg2).const_mul s2).add
      ((TauCeti.Real.tendsto_erfc_atTop.comp harg2).const_mul c)).congr fun x ↦ by
        dsimp [Function.comp_def, s2]
    have hlim := ((((tendsto_exp_neg_log_div_sq_atTop hs0 mutildeStar hσ).const_mul
      (Real.sqrt (2 / Real.pi) * sigmaStar)).add
      (tendsto_rpow_mul_erfc_atTop hs0 mutildeStar hσ c)).sub hthird).const_mul
      (1 / (2 * mutildeStar))
    simp only [mul_zero, add_zero, sub_zero] at hlim
    refine hlim.congr' ?_; filter_upwards [eventually_ge_atTop s0] with x hx
    rw [uniformTimeGBMCCDF_of_ge_s0 hs0 hm sigmaStar hx]
    dsimp [Function.comp_def, c, p, s2]; field_simp [hm, hσ.ne', htwo]
private lemma tendsto_log_div_nhdsGT_zero {s0 : ℝ} (hs0 : 0 < s0) :
    Tendsto (fun x : ℝ ↦ Real.log (x / s0)) (𝓝[>] 0) atBot := by
  refine (Real.tendsto_log_nhdsGT_zero.atBot_add
    (tendsto_const_nhds (x := -Real.log s0))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [Real.log_div hx.ne' hs0.ne', sub_eq_add_neg]

/-- Limit $\lim_{x \to 0^+} F_{\mathrm{uni}}(x) = 1$ for `s0 > 0`, $\tilde{\mu}_\ast \ne 0$. -/
theorem tendsto_uniformTimeGBMCCDF_nhdsGT_zero {s0 mutildeStar : ℝ} (hs0 : 0 < s0)
    (hm : mutildeStar ≠ 0) {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    Tendsto (uniformTimeGBMCCDF s0 mutildeStar sigmaStar) (𝓝[>] 0) (𝓝 1) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar; let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar)
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have harg_neg : Tendsto (fun x : ℝ ↦ (-Real.log (x / s0) + mutildeStar) / s2) (𝓝[>] 0) atTop :=
    ((tendsto_neg_atBot_atTop.comp (tendsto_log_div_nhdsGT_zero hs0)).atTop_add
      tendsto_const_nhds).atTop_div_const (by positivity)
  have hexp := ((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).comp
      harg_neg).congr fun x ↦ by dsimp [Function.comp_def, s2]
  have hmid : Tendsto (fun x : ℝ ↦ c * (x / s0) ^ p *
      (TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / s2) - 2)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hexp.const_mul |c|)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hs0 (mul_pos hs0 (Real.exp_pos (-mutildeStar - s2))))]
      with x hx
    have hz : 1 ≤ (-Real.log (x / s0) - mutildeStar) / s2 := by
      rw [one_le_div (by positivity), le_sub_iff_add_le', le_neg,
        show -(mutildeStar + s2) = -mutildeStar - s2 by ring, ← Real.log_exp (-mutildeStar - s2)]
      exact Real.log_le_log (div_pos hx.1 hs0)
        ((div_le_iff₀ hs0).mpr (by linarith [(lt_min_iff.mp hx.2).2]))
    have herfc_sub : TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / s2) - 2 =
        -TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / s2) := by
      rw [show (Real.log (x / s0) + mutildeStar) / s2 =
        -((-Real.log (x / s0) - mutildeStar) / s2) by ring, TauCeti.Real.erfc_neg]; ring
    have hprod : (x / s0) ^ p * Real.exp (-(((-Real.log (x / s0) - mutildeStar) / s2) ^ 2)) =
        Real.exp (-((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) ^ 2) := by
      dsimp [p, s2]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two,
        show -((-Real.log (x / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) =
          -((Real.log (x / s0) + mutildeStar) ^ 2 / (2 * sigmaStar ^ 2)) by ring,
        rpow_mul_exp_add_sq_eq hs0 mutildeStar sigmaStar hx.1, div_pow, mul_pow,
        Real.sq_sqrt zero_le_two]; congr 2; ring
    rw [herfc_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos (div_pos hx.1 hs0) _), abs_of_pos (TauCeti.Real.erfc_pos _),
      mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (erfc_le_exp_neg_sq_of_one_le hz)
      (Real.rpow_nonneg (div_pos hx.1 hs0).le _)) (abs_nonneg _)).trans_eq (by rw [hprod])
  have hthird := (((tendsto_mul_erfc_atTop.comp harg_neg).const_mul (-s2)).add
    ((TauCeti.Real.tendsto_erfc_atTop.comp harg_neg).const_mul c)).congr
    fun x ↦ by dsimp [Function.comp_def, s2]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((((hexp.const_mul (Real.sqrt (2 / Real.pi) * sigmaStar)).add hmid).add hthird).const_mul
      (1 / (2 * mutildeStar)))
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hs0] with x hx
  rw [uniformTimeGBMCCDF_of_lt_s0 s0 hm sigmaStar hx.1 hx.2,
    show (Real.log (x / s0) - mutildeStar) / s2 =
      -((-Real.log (x / s0) + mutildeStar) / s2) by ring, TauCeti.Real.erfc_neg]
  dsimp [c, p, s2]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
  field_simp [hm, hσ.ne', htwo]; ring

/-! ### Log-coordinate integrand identities and integrability on `(0, ∞)` -/
private lemma exp_mul_pow_mul_inv {s0 : ℝ} (hs0 : 0 < s0) (u : ℝ) (k : ℕ) :
    Real.exp (u + Real.log s0) * (Real.exp (u + Real.log s0)) ^ k *
        (Real.exp (u + Real.log s0))⁻¹ = s0 ^ k * Real.exp ((k : ℝ) * u) := by
  rw [mul_comm (Real.exp (u + Real.log s0)), mul_assoc (Real.exp (u + Real.log s0) ^ k),
    mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one, Real.exp_add, Real.exp_log hs0, mul_pow,
    ← Real.exp_nat_mul]; ring
private lemma exp_mul_pow_mul_pdf_zero {s0 sigmaStar : ℝ} (hs0 : 0 < s0) (k : ℕ) {s w : ℝ}
    (hs : s ^ 2 = 1) (hw : 0 < w) :
    Real.exp (s * w + Real.log s0) * ((Real.exp (s * w + Real.log s0)) ^ k *
          uniformTimeGBMPDF s0 0 sigmaStar (Real.exp (s * w + Real.log s0))) =
      s0 ^ k * ((2 / (Real.sqrt (2 * Real.pi) * sigmaStar)) *
          Real.exp ((k : ℝ) * (s * w) - (w / (Real.sqrt 2 * sigmaStar)) ^ 2) -
        (1 / sigmaStar ^ 2) * (w * Real.exp ((k : ℝ) * (s * w)) *
          TauCeti.Real.erfc (w / (Real.sqrt 2 * sigmaStar)))) := by
  have hdiv : Real.exp (s * w + Real.log s0) / s0 = Real.exp (s * w) := by
    rw [Real.exp_add, Real.exp_log hs0, mul_div_cancel_right₀ _ hs0.ne']
  have habs : |s * w| = w := by rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp [hw.le]
  have hinv : Real.exp (s * w + Real.log s0) * ((Real.exp (s * w + Real.log s0)) ^ k *
      (Real.exp (s * w + Real.log s0))⁻¹) = s0 ^ k * Real.exp ((k : ℝ) * s * w) := by
    rw [← mul_assoc, exp_mul_pow_mul_inv hs0 (s * w) k, mul_assoc (k : ℝ)]
  rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar (Real.exp_pos _), hdiv, Real.log_exp,
    habs, mul_pow, hs, one_mul, mul_sub, mul_sub,
    div_eq_mul_inv (2 : ℝ), mul_inv, mul_inv, div_eq_mul_inv w, mul_inv,
    ← show Real.exp ((k : ℝ) * s * w) * Real.exp (-(w ^ 2 / (2 * sigmaStar ^ 2))) =
      Real.exp ((k : ℝ) * (s * w) - (w / (Real.sqrt 2 * sigmaStar)) ^ 2) by
      rw [← Real.exp_add]; congr 1; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring]
  set G : ℝ := Real.exp (-(w ^ 2 / (2 * sigmaStar ^ 2)))
  set E : ℝ := TauCeti.Real.erfc (w / (Real.sqrt 2 * sigmaStar))
  linear_combination (norm := ring_nf)
    (2 * (Real.sqrt (2 * Real.pi))⁻¹ * sigmaStar⁻¹ * G - w * (sigmaStar ^ 2)⁻¹ * E) * hinv
private lemma exp_mul_pow_mul_pdf_sign {s0 mutildeStar : ℝ} (hs0 : 0 < s0) (hm : mutildeStar ≠ 0)
    (sigmaStar : ℝ) (k : ℕ) {s w : ℝ} (hs : s ^ 2 = 1) (hw : 0 < w) :
    Real.exp (s * w + Real.log s0) * ((Real.exp (s * w + Real.log s0)) ^ k *
          uniformTimeGBMPDF s0 mutildeStar sigmaStar (Real.exp (s * w + Real.log s0))) =
      (s0 ^ k / (2 * mutildeStar)) *
        (Real.exp (((k : ℝ) * s - (1 - s) * mutildeStar / sigmaStar ^ 2) * w) *
            TauCeti.Real.erfc ((w + -mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          Real.exp (((k : ℝ) * s + (1 + s) * mutildeStar / sigmaStar ^ 2) * w) *
            TauCeti.Real.erfc ((w + mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
  have hdiv : ∀ u : ℝ, Real.exp (u + Real.log s0) / s0 = Real.exp u := fun u ↦ by
    rw [Real.exp_add, Real.exp_log hs0, mul_div_cancel_right₀ _ hs0.ne']
  rcases sq_eq_one_iff.mp hs with rfl | rfl
  · have hx : s0 < Real.exp (1 * w + Real.log s0) := by
      rw [one_mul, Real.exp_add, Real.exp_log hs0]
      exact lt_mul_of_one_lt_left hs0 (Real.one_lt_exp_iff.mpr hw)
    have hinv : Real.exp (w + Real.log s0) * ((Real.exp (w + Real.log s0)) ^ k *
        (Real.exp (w + Real.log s0))⁻¹) = s0 ^ k * Real.exp ((k : ℝ) * w) := by
      rw [← mul_assoc, exp_mul_pow_mul_inv hs0 w k]
    rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hx, hdiv, one_mul, Real.log_exp,
      Real.rpow_def_of_pos (Real.exp_pos w), Real.log_exp, div_eq_mul_inv (1 : ℝ), mul_inv,
      one_mul, ← sub_eq_add_neg, ← show Real.exp ((k : ℝ) * w) *
          Real.exp (w * (2 * mutildeStar / sigmaStar ^ 2)) =
        Real.exp (((k : ℝ) * 1 + (1 + 1) * mutildeStar / sigmaStar ^ 2) * w) by
        rw [← Real.exp_add]; congr 1; ring]
    simp only [mul_one, sub_self, zero_mul, zero_div, sub_zero]
    linear_combination ((2 * mutildeStar)⁻¹ *
      (TauCeti.Real.erfc ((w - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        Real.exp (w * (2 * mutildeStar / sigmaStar ^ 2)) *
          TauCeti.Real.erfc ((w + mutildeStar) / (Real.sqrt 2 * sigmaStar)))) * hinv
  · have hxs : Real.exp (-1 * w + Real.log s0) < s0 := by
      rw [neg_one_mul, Real.exp_add, Real.exp_log hs0]
      exact mul_lt_of_lt_one_left hs0 (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw))
    have hinv : Real.exp (-w + Real.log s0) * ((Real.exp (-w + Real.log s0)) ^ k *
        (Real.exp (-w + Real.log s0))⁻¹) = s0 ^ k * Real.exp (-((k : ℝ) * w)) := by
      rw [← mul_assoc, exp_mul_pow_mul_inv hs0 (-w) k, mul_neg]
    rw [uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar (Real.exp_pos _) hxs, hdiv, neg_one_mul,
      Real.log_exp, neg_neg, Real.rpow_def_of_pos (Real.exp_pos (-w)), Real.log_exp,
      div_eq_mul_inv (1 : ℝ), mul_inv, one_mul, ← sub_eq_add_neg,
      ← show Real.exp (-((k : ℝ) * w)) *
          Real.exp (-(w * (2 * mutildeStar / sigmaStar ^ 2))) =
        Real.exp (((k : ℝ) * -1 - (1 - -1) * mutildeStar / sigmaStar ^ 2) * w) by
        rw [← Real.exp_add]; congr 1; ring]
    simp only [mul_neg_one, add_neg_cancel, zero_mul, zero_div, add_zero]
    rw [neg_mul, neg_mul]
    linear_combination ((2 * mutildeStar)⁻¹ *
      (Real.exp (-(w * (2 * mutildeStar / sigmaStar ^ 2))) *
          TauCeti.Real.erfc ((w - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((w + mutildeStar) / (Real.sqrt 2 * sigmaStar)))) * hinv

/-- Integrability of $x^k f_{\mathrm{uni}}(x)$ on $(0, \infty)$ for all $k \in \mathbb{N}$,
`s0 > 0`, and $\sigma_\ast > 0$ (`manuscript.tex`, Section 4). -/
theorem integrableOn_pow_mul_uniformTimeGBMPDF_Ioi_zero {s0 : ℝ} (hs0 : 0 < s0)
    (mutildeStar : ℝ) {sigmaStar : ℝ} (hσ : 0 < sigmaStar) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * uniformTimeGBMPDF s0 mutildeStar sigmaStar x)
      (Set.Ioi 0) := by
  have hshift_int : ∀ (f : ℝ → ℝ) (a : ℝ), Integrable (fun w : ℝ ↦ f (w + a)) ↔ Integrable f :=
    fun f a ↦ ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_add_right (-a),
      fun h ↦ by simpa [Function.comp_def] using h.comp_add_right a⟩
  rw [← MeasureTheory.integrable_comp_exp, ← hshift_int _ (Real.log s0),
    ← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), MeasureTheory.integrableOn_union]
  have hc : 0 < Real.sqrt 2 * sigmaStar := by positivity
  have hrefl_int : ∀ f : ℝ → ℝ,
      IntegrableOn f (Set.Iic (0 : ℝ)) ↔ IntegrableOn (fun w : ℝ ↦ f (-w)) (Set.Ioi 0) := by
    intro f; have hmp := MeasureTheory.Measure.measurePreserving_neg (volume : Measure ℝ)
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Iic,
      ← hmp.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding]
    have hcomp : (Set.Iic (0 : ℝ)).indicator f ∘ Neg.neg =
        (Set.Ici (0 : ℝ)).indicator (fun w : ℝ ↦ f (-w)) := by
      ext w; dsimp [Function.comp_def]; by_cases hw : 0 ≤ w <;> simp [hw]
    rw [hcomp, MeasureTheory.integrable_indicator_iff measurableSet_Ici,
      MeasureTheory.IntegrableOn, MeasureTheory.Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]; rfl
  rw [hrefl_int]; by_cases hm : mutildeStar = 0
  · subst hm
    have h_side : ∀ {s : ℝ}, s ^ 2 = 1 →
        IntegrableOn (fun w : ℝ ↦ Real.exp (s * w + Real.log s0) •
          ((Real.exp (s * w + Real.log s0)) ^ k *
            uniformTimeGBMPDF s0 0 sigmaStar (Real.exp (s * w + Real.log s0)))) (Set.Ioi 0) :=
      fun {s} hs ↦ IntegrableOn.congr_fun
        (((integrableOn_shifted_gaussian_Ioi (s * (k : ℝ)) 0 hc).const_mul
            (s0 ^ k * (2 / (Real.sqrt (2 * Real.pi) * sigmaStar)))).sub
          ((integrableOn_mul_erfc_linear_Ioi (s * (k : ℝ)) hc).const_mul
            (s0 ^ k * (1 / sigmaStar ^ 2))))
        (fun w hw ↦ by dsimp only [Function.comp_def, smul_eq_mul, Pi.sub_apply];
                        rw [exp_mul_pow_mul_pdf_zero hs0 k hs hw]; ring) measurableSet_Ioi
    exact ⟨by simpa only [neg_one_mul] using h_side (s := -1) (by norm_num),
      by simpa only [one_mul] using h_side (s := 1) (by norm_num)⟩
  · have h_side : ∀ {s : ℝ}, s ^ 2 = 1 →
        IntegrableOn (fun w : ℝ ↦ Real.exp (s * w + Real.log s0) •
          ((Real.exp (s * w + Real.log s0)) ^ k *
            uniformTimeGBMPDF s0 mutildeStar sigmaStar (Real.exp (s * w + Real.log s0))))
          (Set.Ioi 0) := fun {s} hs ↦
      IntegrableOn.congr_fun
        (((integrableOn_exp_mul_erfc_linear_Ioi
            ((k : ℝ) * s - (1 - s) * mutildeStar / sigmaStar ^ 2) (-mutildeStar) hc).const_mul
            (s0 ^ k / (2 * mutildeStar))).sub
          ((integrableOn_exp_mul_erfc_linear_Ioi
            ((k : ℝ) * s + (1 + s) * mutildeStar / sigmaStar ^ 2) mutildeStar hc).const_mul
            (s0 ^ k / (2 * mutildeStar))))
        (fun w hw ↦ by dsimp only [Function.comp_def, smul_eq_mul, Pi.sub_apply];
                        rw [exp_mul_pow_mul_pdf_sign hs0 hm sigmaStar k hs hw]; ring)
        measurableSet_Ioi
    exact ⟨by simpa only [neg_one_mul] using h_side (s := -1) (by norm_num),
      by simpa only [one_mul] using h_side (s := 1) (by norm_num)⟩
private lemma integrableOn_uniformTimeGBMPDF_Ioi {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    IntegrableOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioi x) :=
  (by simpa using integrableOn_pow_mul_uniformTimeGBMPDF_Ioi_zero hs0 mutildeStar hσ 0 :
    IntegrableOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioi 0)).mono_set
    (Set.Ioi_subset_Ioi hx.le)
private lemma integral_Ioi_split_s0 {f : ℝ → ℝ} {s0 x : ℝ} (hf : IntegrableOn f (Set.Ioi x))
    (hlt : x < s0) :
    ∫ y in Set.Ioi x, f y = (∫ y in Set.Ioc x s0, f y) + ∫ y in Set.Ioi s0, f y := by
  rw [← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hf.mono_set Set.Ioc_subset_Ioi_self) (hf.mono_set (Set.Ioi_subset_Ioi hlt.le)),
    Set.Ioc_union_Ioi_eq_Ioi hlt.le]

/-- Exact tail identity $\int_x^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y = F_{\mathrm{uni}}(x)$
for `s0 > 0`, $\tilde{\mu}_\ast \ne 0$, $\sigma_\ast > 0$, `x > 0` (`manuscript.tex`, Eq. (11)). -/
theorem integral_Ioi_uniformTimeGBMPDF_eq_uniformTimeGBMCCDF {s0 mutildeStar : ℝ} (hs0 : 0 < s0)
    (hm : mutildeStar ≠ 0) {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : 0 < x) :
    ∫ y in Set.Ioi x, uniformTimeGBMPDF s0 mutildeStar sigmaStar y =
      uniformTimeGBMCCDF s0 mutildeStar sigmaStar x := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar; let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let c : ℝ := sigmaStar ^ 2 / (2 * mutildeStar)
  let g₁ : ℝ → ℝ := fun y ↦ TauCeti.Real.erfc ((Real.log (y / s0) - mutildeStar) / s2) / y -
    (y / s0) ^ p * TauCeti.Real.erfc ((Real.log (y / s0) + mutildeStar) / s2) / y
  have hint1 : ∀ {z : ℝ}, 0 < z → IntegrableOn g₁ (Set.Ioi z) := fun hz ↦
    (integrableOn_erfc_log_div_Ioi hs0 mutildeStar hσ hz).sub
      (integrableOn_rpow_mul_erfc_log_div_Ioi hs0 mutildeStar hσ hz)
  have h_g1_eval : ∀ {z : ℝ} (hz : 0 < z), (1 / (2 * mutildeStar)) * (∫ y in Set.Ioi z, g₁ y) =
      (1 / (2 * mutildeStar)) * (Real.sqrt (2 / Real.pi) * sigmaStar *
            Real.exp (-((Real.log (z / s0) - mutildeStar) ^ 2 / (2 * sigmaStar ^ 2))) +
          c * (z / s0) ^ p * TauCeti.Real.erfc ((Real.log (z / s0) + mutildeStar) / s2) -
          (Real.log (z / s0) - mutildeStar + c) *
            TauCeti.Real.erfc ((Real.log (z / s0) - mutildeStar) / s2)) := by
    intro z hz; dsimp [g₁, s2, p, c]
    rw [MeasureTheory.integral_sub (integrableOn_erfc_log_div_Ioi hs0 mutildeStar hσ hz)
        (integrableOn_rpow_mul_erfc_log_div_Ioi hs0 mutildeStar hσ hz),
      integral_Ioi_erfc_log_div hs0 mutildeStar hσ hz,
      integral_Ioi_rpow_mul_erfc_log_div hs0 hm hσ hz]; ring
  have h_Ioi_ge : ∀ {z : ℝ}, 0 < z → s0 ≤ z →
      ∫ y in Set.Ioi z, uniformTimeGBMPDF s0 mutildeStar sigmaStar y =
        uniformTimeGBMCCDF s0 mutildeStar sigmaStar z := fun hz hzs ↦ by
    rw [MeasureTheory.setIntegral_congr_fun (g := fun y ↦ (1 / (2 * mutildeStar)) * g₁ y)
          measurableSet_Ioi (fun y hy ↦ by
            dsimp [g₁, s2, p]
            rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar (hzs.trans_lt hy)]; ring),
      MeasureTheory.integral_const_mul, h_g1_eval hz,
      uniformTimeGBMCCDF_of_ge_s0 hs0 hm sigmaStar hzs]
  by_cases hxs : s0 ≤ x
  · exact h_Ioi_ge hx hxs
  · have hlt : x < s0 := not_le.mp hxs; let g₂ : ℝ → ℝ := fun y ↦ (y / s0) ^ p / y - y⁻¹
    have hint2_Ioc : IntegrableOn g₂ (Set.Ioc x s0) :=
      (((ContinuousOn.rpow_const (continuousOn_id.div_const s0) fun y (hy : y ∈ Set.Icc x s0) ↦
        Or.inl (div_pos (hx.trans_le hy.1) hs0).ne').div continuousOn_id
        fun y (hy : y ∈ Set.Icc x s0) ↦ (hx.trans_le hy.1).ne').sub
        (ContinuousOn.inv₀ continuousOn_id fun y (hy : y ∈ Set.Icc x s0) ↦
          (hx.trans_le hy.1).ne')).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_Ioc_eq : ∫ y in Set.Ioc x s0, uniformTimeGBMPDF s0 mutildeStar sigmaStar y =
        (1 / (2 * mutildeStar)) * (∫ y in Set.Ioc x s0, g₁ y) +
          (1 / mutildeStar) * (∫ y in Set.Ioc x s0, g₂ y) := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun
          (g := fun y ↦ (1 / (2 * mutildeStar)) * g₁ y + (1 / mutildeStar) * g₂ y)
          measurableSet_Ioo (fun y hy ↦ by
            dsimp only [g₁, g₂, s2, p]
            rw [uniformTimeGBMPDF_eq_no_abs hs0 hm sigmaStar (hx.trans hy.1)]
            simp only [not_lt.mpr hy.2.le, hy.2, ↓reduceIte]; ring),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_add (((hint1 hx).mono_set Set.Ioc_subset_Ioi_self).const_mul
          (1 / (2 * mutildeStar))) (hint2_Ioc.const_mul (1 / mutildeStar)),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have h_g1_s0 : (1 / (2 * mutildeStar)) * (∫ y in Set.Ioi s0, g₁ y) =
        uniformTimeGBMCCDF s0 mutildeStar sigmaStar s0 := by
      rw [h_g1_eval hs0, uniformTimeGBMCCDF_of_ge_s0 hs0 hm sigmaStar le_rfl]
    have h_g2_eval : ∫ y in Set.Ioc x s0, g₂ y = c - c * (x / s0) ^ p + Real.log (x / s0) := by
      rw [← intervalIntegral.integral_of_le hlt.le]
      let G : ℝ → ℝ := fun y ↦ c * (y / s0) ^ p - Real.log (y / s0)
      have hG : ∀ y ∈ Set.uIcc x s0, HasDerivAt G (g₂ y) y := by
        intro y hy; rw [Set.uIcc_of_le hlt.le] at hy; have hy0 : 0 < y := hx.trans_le hy.1
        refine (((hasDerivAt_rpow_div_const hs0 hy0 p).const_mul c).sub
          (hasDerivAt_log_div_const hs0 hy0)).congr_deriv ?_
        dsimp [G, g₂, c, p]; field_simp [hm, hσ.ne', hy0.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr hint2_Ioc)]
      dsimp [G]; simp [div_self hs0.ne']; ring
    rw [integral_Ioi_split_s0 (integrableOn_uniformTimeGBMPDF_Ioi hs0 mutildeStar hσ hx) hlt,
      h_Ioc_eq, show ∫ y in Set.Ioc x s0, g₁ y = (∫ y in Set.Ioi x, g₁ y) - ∫ y in Set.Ioi s0, g₁ y
        by have hu := integral_Ioi_split_s0 (hint1 hx) hlt; linarith,
      mul_sub, h_g1_eval hx, h_g1_s0, h_g2_eval, h_Ioi_ge hs0 le_rfl,
      uniformTimeGBMCCDF_of_lt_s0 s0 hm sigmaStar hx hlt]; dsimp [c, p, s2]; ring

/-! ### Corrected zero-drift CCDF, $\tilde{\mu}_\ast \to 0$ limit, and unit normalization -/

/-- Corrected zero-drift CCDF $\int_x^\infty f_{\mathrm{uni}}(S_0, 0, \sigma_\ast, y)\,\mathrm{d}y$
(`manuscript.tex`, Eq. (12), restoring $\ln(x/S_0)$ and the $x < S_0$ signum term). -/
def uniformTimeGBMCCDFZeroDrift (s0 sigmaStar x : ℝ) : ℝ :=
  if 0 < x then let sgnVal : ℝ := if s0 < x then 1 else if x < s0 then -1 else 0
    (1 / 2 + (Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2)) *
        TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) -
      (Real.log (x / s0) / (Real.sqrt (2 * Real.pi) * sigmaStar)) *
        Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
      ((1 - sgnVal) / 2) * ((Real.log (x / s0)) ^ 2 / sigmaStar ^ 2)
  else 1
private lemma hasDerivAt_uniformTimeGBMCCDFZeroDriftRight {s0 sigmaStar x : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ ↦ -((1 / 2 + (Real.log (y / s0)) ^ 2 / (2 * sigmaStar ^ 2)) *
            TauCeti.Real.erfc (Real.log (y / s0) / (Real.sqrt 2 * sigmaStar)) -
          (Real.log (y / s0) / (Real.sqrt (2 * Real.pi) * sigmaStar)) *
            Real.exp (-((Real.log (y / s0)) ^ 2 / (2 * sigmaStar ^ 2)))))
      ((2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
          Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
        (Real.log (x / s0) / (sigmaStar ^ 2 * x)) *
          TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))) x := by
  have hlog := hasDerivAt_log_div_const hs0 hx
  have herfc := (TauCeti.Real.hasDerivAt_erfc
    (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))).comp x
    (hlog.div_const (Real.sqrt 2 * sigmaStar))
  have hsq := (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg).congr_deriv
    (by simp : -(↑2 * Real.log (x / s0) ^ (2 - 1) * x⁻¹ / (2 * sigmaStar ^ 2)) =
      -(2 * Real.log (x / s0) * x⁻¹ / (2 * sigmaStar ^ 2)))
  have hcoeff := (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).const_add (1 / 2)).congr_deriv
    (by simp : ↑2 * Real.log (x / s0) ^ (2 - 1) * x⁻¹ / (2 * sigmaStar ^ 2) =
      2 * Real.log (x / s0) * x⁻¹ / (2 * sigmaStar ^ 2))
  refine (((hcoeff.mul herfc).sub
    ((hlog.div_const (Real.sqrt (2 * Real.pi) * sigmaStar)).mul hsq.exp)).neg).congr_deriv ?_
  dsimp only [Function.comp_def, Pi.neg_apply, Pi.div_apply, Pi.pow_apply]
  rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sqrt_mul zero_le_two Real.pi]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    hσ.ne', hx.ne']; ring

/-- Zero-drift tail integral $\int_x^\infty f_{\mathrm{uni}}(S_0, 0, \sigma_\ast, y)\,\mathrm{d}y =
\mathrm{uniformTimeGBMCCDFZeroDrift}(S_0, \sigma_\ast, x)$ for `s0, σ_*, x > 0`. -/
theorem integral_Ioi_uniformTimeGBMPDF_mutildeStar_zero {s0 sigmaStar x : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) (hx : 0 < x) :
    ∫ y in Set.Ioi x, uniformTimeGBMPDF s0 0 sigmaStar y =
      uniformTimeGBMCCDFZeroDrift s0 sigmaStar x := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar
  let F : ℝ → ℝ := fun y ↦ -((1 / 2 + (Real.log (y / s0)) ^ 2 / (2 * sigmaStar ^ 2)) *
        TauCeti.Real.erfc (Real.log (y / s0) / s2) -
      (Real.log (y / s0) / (Real.sqrt (2 * Real.pi) * sigmaStar)) *
        Real.exp (-((Real.log (y / s0)) ^ 2 / (2 * sigmaStar ^ 2))))
  have harg_top : Tendsto (fun y : ℝ ↦ Real.log (y / s0) / s2) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs0)).atTop_div_const (by positivity)
  have htop : Tendsto F atTop (𝓝 0) := by
    have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h2 := (tendsto_sq_mul_erfc_atTop.comp harg_top).congr
      fun y ↦ by dsimp [Function.comp_def, s2]
    have h3 := ((tendsto_mul_exp_neg_sq_atTop.comp harg_top).const_mul
      (1 / Real.sqrt Real.pi)).congr fun y ↦ by dsimp [Function.comp_def, s2]
    simp only [mul_zero] at h3
    have hlim := (((TauCeti.Real.tendsto_erfc_atTop.comp harg_top).div_const 2).add h2).sub h3
    simp only [zero_div, add_zero, sub_zero] at hlim
    refine (by simpa using hlim.neg : Tendsto (fun y : ℝ ↦
        -(((TauCeti.Real.erfc (Real.log (y / s0) / s2) / 2 +
            (Real.log (y / s0) / s2) ^ 2 * TauCeti.Real.erfc (Real.log (y / s0) / s2)) -
          (1 / Real.sqrt Real.pi) *
            ((Real.log (y / s0) / s2) * Real.exp (-((Real.log (y / s0) / s2) ^ 2))))))
        atTop (𝓝 0)).congr fun y ↦ ?_
    dsimp [F, Function.comp_def, s2]
    rw [div_pow, mul_pow, Real.sqrt_mul zero_le_two Real.pi, Real.sq_sqrt zero_le_two]
    field_simp [htwo, hσ.ne']
  have hge_s0 : ∀ {z : ℝ}, s0 ≤ z →
      ∫ y in Set.Ioi z, uniformTimeGBMPDF s0 0 sigmaStar y = -F z := fun {z} hz ↦ by
    have hz0 : 0 < z := lt_of_lt_of_le hs0 hz
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (fun y hy ↦ by
          refine (hasDerivAt_uniformTimeGBMCCDFZeroDriftRight
            hs0 hσ (hz0.trans_le hy)).congr_deriv ?_
          rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar (hz0.trans_le hy),
            abs_of_nonneg (Real.log_nonneg ((one_le_div hs0).mpr (hz.trans hy)))])
      (integrableOn_uniformTimeGBMPDF_Ioi hs0 0 hσ hz0) htop]; ring
  by_cases hxs : s0 ≤ x
  · rw [hge_s0 hxs]; dsimp [F, uniformTimeGBMCCDFZeroDrift, s2]; simp only [hx, ↓reduceIte]
    rcases eq_or_lt_of_le hxs with rfl | hgt
    · simp [div_self hs0.ne']
    · simp only [hgt, ↓reduceIte, sub_self, zero_div, zero_mul, sub_zero]; ring
  · have hlt : x < s0 := not_le.mp hxs
    let F_L : ℝ → ℝ := fun y ↦ F y + (Real.log (y / s0)) ^ 2 / sigmaStar ^ 2
    have h_Ioc : ∫ y in Set.Ioc x s0, uniformTimeGBMPDF s0 0 sigmaStar y = F_L s0 - F_L x := by
      rw [← intervalIntegral.integral_of_le hlt.le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy ↦ by
          rw [Set.uIcc_of_le hlt.le] at hy; have hy0 : 0 < y := hx.trans_le hy.1
          refine ((hasDerivAt_uniformTimeGBMCCDFZeroDriftRight hs0 hσ hy0).add
            (((hasDerivAt_log_div_const hs0 hy0).pow 2).div_const (sigmaStar ^ 2))).congr_deriv ?_
          rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hy0,
            abs_of_nonpos (Real.log_nonpos (div_pos hy0 hs0).le ((div_le_one hs0).mpr hy.2)),
            show -Real.log (y / s0) / (Real.sqrt 2 * sigmaStar) =
              -(Real.log (y / s0) / (Real.sqrt 2 * sigmaStar)) by ring, TauCeti.Real.erfc_neg]
          field_simp [hσ.ne', hy0.ne']; ring)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mpr
          ((integrableOn_uniformTimeGBMPDF_Ioi hs0 0 hσ hx).mono_set Set.Ioc_subset_Ioi_self))
    rw [integral_Ioi_split_s0 (integrableOn_uniformTimeGBMPDF_Ioi hs0 0 hσ hx) hlt,
      h_Ioc, hge_s0 le_rfl]; dsimp [F_L, F, uniformTimeGBMCCDFZeroDrift, s2]
    simp only [hx, ↓reduceIte, not_lt.mpr hlt.le, hlt, div_self hs0.ne', Real.log_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]; ring
private lemma tendsto_uniformTimeGBMCCDFZeroDrift_nhdsGT_zero {s0 sigmaStar : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) : Tendsto (uniformTimeGBMCCDFZeroDrift s0 sigmaStar) (𝓝[>] 0) (𝓝 1) := by
  let s2 : ℝ := Real.sqrt 2 * sigmaStar
  have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have harg_neg : Tendsto (fun x : ℝ ↦ -Real.log (x / s0) / s2) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp (tendsto_log_div_nhdsGT_zero hs0)).atTop_div_const (by positivity)
  have hb := (tendsto_sq_mul_erfc_atTop.comp harg_neg).congr
    fun x ↦ by dsimp [Function.comp_def, s2]
  have h2 := ((tendsto_mul_exp_neg_sq_atTop.comp harg_neg).const_mul (1 / Real.sqrt Real.pi)).congr
    fun x ↦ by dsimp [Function.comp_def, s2]
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub
    (((TauCeti.Real.tendsto_erfc_atTop.comp harg_neg).div_const 2).add hb)).add h2
  simp only [zero_div, add_zero, mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_; filter_upwards [Ioo_mem_nhdsGT hs0] with x hx
  dsimp [uniformTimeGBMCCDFZeroDrift]; simp only [hx.1, ↓reduceIte, not_lt.mpr hx.2.le, hx.2]
  rw [show Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) =
    -(-Real.log (x / s0) / s2) by dsimp [s2]; ring, TauCeti.Real.erfc_neg,
    Real.sqrt_mul zero_le_two Real.pi]
  dsimp [s2]; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, neg_sq]
  field_simp [htwo, hpi, hσ.ne']; ring

/-- Erratum witness for `manuscript.tex` (`arXiv:2403.12091v2`), Section 3, Eq. (12). -/
theorem uniformTimeGBMCCDF_mutildeStar_zero_ne_tailIntegral_at_s0 {s0 sigmaStar : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) :
    uniformTimeGBMCCDF s0 0 sigmaStar s0 ≠
      ∫ y in Set.Ioi s0, uniformTimeGBMPDF s0 0 sigmaStar y := by
  rw [uniformTimeGBMCCDF_mutildeStar_zero s0 sigmaStar hs0,
    integral_Ioi_uniformTimeGBMPDF_mutildeStar_zero hs0 hσ hs0]
  dsimp [uniformTimeGBMCCDFZeroDrift]
  simp only [hs0, ↓reduceIte, div_self hs0.ne', Real.log_one, TauCeti.Real.erfc_zero, zero_div,
    neg_zero, Real.exp_zero, mul_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, lt_irrefl, sub_zero]
  have hne : 1 / (2 * Real.sqrt (2 * Real.pi) * sigmaStar) ≠ 0 := by positivity
  exact fun h ↦ hne (sub_eq_self.mp h)
private lemma tendsto_div_sq_of_hasDerivAt_zero {f f' : ℝ → ℝ} {f'' : ℝ}
    (hf : ∀ μ : ℝ, HasDerivAt f (f' μ) μ) (hf0 : f 0 = 0) (hf'0 : f' 0 = 0)
    (hf'' : HasDerivAt f' f'' 0) :
    Tendsto (fun μ : ℝ ↦ f μ / μ ^ 2) (𝓝[≠] 0) (𝓝 (f'' / 2)) :=
  HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hf)
    (Eventually.of_forall fun μ ↦ by simpa using hasDerivAt_pow 2 μ)
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun μ hμ ↦ mul_ne_zero two_ne_zero hμ))
    ((hf 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by rw [hf0]))
    ((continuous_pow 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds |>.trans (by norm_num))
    ((hf''.tendsto_slope_zero.div_const 2).congr' (by
      filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
      simp only [zero_add, smul_eq_mul, hf'0, sub_zero]; field_simp [hμ]))

/-- Zero-drift limit $\lim_{\tilde{\mu}_\ast \to 0} F_{\mathrm{uni}}(x) =
\mathrm{uniformTimeGBMCCDFZeroDrift}(S_0, \sigma_\ast, x)$ (`manuscript.tex`, Section 3). -/
theorem tendsto_uniformTimeGBMCCDF_mutildeStar_zero {s0 sigmaStar x : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) (hx : 0 < x) :
    Tendsto (fun mutildeStar : ℝ ↦ uniformTimeGBMCCDF s0 mutildeStar sigmaStar x)
      (𝓝[≠] 0) (𝓝 (uniformTimeGBMCCDFZeroDrift s0 sigmaStar x)) := by
  let L : ℝ := Real.log (x / s0); let σ : ℝ := sigmaStar; let s2 : ℝ := Real.sqrt 2 * σ
  have hσ_ne : σ ≠ 0 := hσ.ne'; have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow_exp : ∀ μ : ℝ, (x / s0) ^ (2 * μ / σ ^ 2) = Real.exp (2 * L * μ / σ ^ 2) := fun μ ↦ by
    rw [Real.rpow_def_of_pos (div_pos hx hs0)]; congr 1; dsimp [L]; ring
  have hlin_d : ∀ μ : ℝ, HasDerivAt (fun t : ℝ ↦ 2 * L * t / σ ^ 2) (2 * L / σ ^ 2) μ := fun μ ↦ by
    simpa [add_zero] using hasDerivAt_linear_div (2 * L) 0 (σ ^ 2) μ
  let A : ℝ → ℝ := fun μ ↦ Real.sqrt (2 / Real.pi) * σ * Real.exp (-((L - μ) ^ 2 / (2 * σ ^ 2))) -
    (L - μ) * TauCeti.Real.erfc ((L - μ) / s2)
  let A0 : ℝ := A 0; have hL_sub := (hasDerivAt_id (0 : ℝ)).const_sub L
  have hA_exp := (((hL_sub.pow 2).div_const (2 * σ ^ 2)).neg).congr_deriv
    (by simp : -(↑2 * (L - 0) ^ (2 - 1) * (-1) / (2 * σ ^ 2)) = -(-(2 * L) / (2 * σ ^ 2)))
  have hA0_deriv : HasDerivAt A (TauCeti.Real.erfc (L / s2)) 0 := by
    refine ((hA_exp.exp.const_mul (Real.sqrt (2 / Real.pi) * σ)).sub (hL_sub.mul
      ((TauCeti.Real.hasDerivAt_erfc ((L - 0) / s2)).comp (0 : ℝ)
        (hL_sub.div_const s2)))).congr_deriv ?_
    dsimp only [s2, Function.comp_def, Pi.neg_apply, Pi.div_apply, Pi.pow_apply, id]
    simp only [sub_zero, div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sqrt_div zero_le_two]
    field_simp [hσ_ne, htwo, hpi]; rw [Real.sq_sqrt zero_le_two]; ring
  have hlim_A : Tendsto (fun μ : ℝ ↦ (A μ - A0) / (2 * μ)) (𝓝[≠] 0)
      (𝓝 (TauCeti.Real.erfc (L / s2) / 2)) := by
    refine (hA0_deriv.tendsto_slope_zero.div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
    simp only [zero_add, smul_eq_mul, A0]; field_simp [hμ]
  let H : ℝ → ℝ := fun μ ↦ Real.exp (2 * L * μ / σ ^ 2) * TauCeti.Real.erfc ((L + μ) / s2) -
    TauCeti.Real.erfc ((L - μ) / s2) + (2 * μ / σ ^ 2) * A0
  let H' : ℝ → ℝ := fun μ ↦ (2 * L / σ ^ 2) * Real.exp (2 * L * μ / σ ^ 2) *
      TauCeti.Real.erfc ((L + μ) / s2) -
    (4 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((L - μ) ^ 2 / (2 * σ ^ 2))) + (2 / σ ^ 2) * A0
  let H'' : ℝ := (4 * L ^ 2 / σ ^ 4) * TauCeti.Real.erfc (L / s2) -
    (8 * L / (Real.sqrt (2 * Real.pi) * σ ^ 3)) * Real.exp (-(L ^ 2 / (2 * σ ^ 2)))
  have hprod_deriv : ∀ μ : ℝ, HasDerivAt
      (fun t : ℝ ↦ Real.exp (2 * L * t / σ ^ 2) * TauCeti.Real.erfc ((L + t) / s2))
      ((2 * L / σ ^ 2) * Real.exp (2 * L * μ / σ ^ 2) * TauCeti.Real.erfc ((L + μ) / s2) -
        (2 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-((L - μ) ^ 2 / (2 * σ ^ 2)))) μ := by
    intro μ; refine ((hlin_d μ).exp.mul ((TauCeti.Real.hasDerivAt_erfc ((L + μ) / s2)).comp μ
      (((hasDerivAt_id μ).const_add L).div_const s2))).congr_deriv ?_
    dsimp [s2, Function.comp_def]; rw [← show Real.exp (2 * L * μ / σ ^ 2) *
        Real.exp (-(((L + μ) / (Real.sqrt 2 * σ)) ^ 2)) =
      Real.exp (-((L - μ) ^ 2 / (2 * σ ^ 2))) by
        rw [← Real.exp_add]; congr 1; rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
        field_simp [hσ_ne]; ring, Real.sqrt_mul zero_le_two Real.pi]
    field_simp [hσ_ne, htwo, hpi]; ring
  have hH_deriv : ∀ μ : ℝ, HasDerivAt H (H' μ) μ := fun μ ↦ by
    refine (((hprod_deriv μ).sub ((TauCeti.Real.hasDerivAt_erfc ((L - μ) / s2)).comp μ
      (((hasDerivAt_id μ).const_sub L).div_const s2))).add
      ((((hasDerivAt_id μ).const_mul 2).div_const (σ ^ 2)).mul_const A0)).congr_deriv ?_
    dsimp [H', s2, Function.comp_def]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sqrt_mul zero_le_two Real.pi]
    field_simp [hσ_ne, htwo, hpi]; ring
  have hH'0 : H' 0 = 0 := by
    dsimp [H', A0, A, s2]; simp only [mul_zero, zero_div, Real.exp_zero, add_zero, sub_zero]
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two Real.pi]
    field_simp [hσ_ne, htwo, hpi]; ring_nf; rw [Real.sq_sqrt zero_le_two]; ring
  have hH'_deriv0 : HasDerivAt H' H'' 0 := by
    refine (((((hprod_deriv 0).const_mul (2 * L / σ ^ 2)).sub
      (hA_exp.exp.const_mul (4 / (Real.sqrt (2 * Real.pi) * σ)))).add_const
      ((2 / σ ^ 2) * A0)).congr_of_eventuallyEq
      (Eventually.of_forall fun μ ↦ by dsimp [H']; ring)).congr_deriv ?_
    dsimp [H'']; simp only [mul_zero, zero_div, Real.exp_zero, add_zero, sub_zero]
    field_simp [hσ_ne, hpi]; ring
  have hlim_R := hlim_A.add ((tendsto_div_sq_of_hasDerivAt_zero
    hH_deriv (by simp [H]) hH'0 hH'_deriv0).const_mul (σ ^ 2 / 4))
  rw [← show (1 / 2 + L ^ 2 / (2 * σ ^ 2)) * TauCeti.Real.erfc (L / s2) -
      (L / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(L ^ 2 / (2 * σ ^ 2))) =
      TauCeti.Real.erfc (L / s2) / 2 + (σ ^ 2 / 4) * (H'' / 2) by
    dsimp [H'']; field_simp [hσ_ne]; ring] at hlim_R
  have hccdf0 : uniformTimeGBMCCDFZeroDrift s0 sigmaStar x =
      (1 / 2 + L ^ 2 / (2 * σ ^ 2)) * TauCeti.Real.erfc (L / s2) -
        (L / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(L ^ 2 / (2 * σ ^ 2))) -
        if x < s0 then (σ ^ 2 / 2) * ((4 * L ^ 2 / σ ^ 4) / 2) else 0 := by
    dsimp [uniformTimeGBMCCDFZeroDrift, L, σ, s2]; simp only [hx, ↓reduceIte]
    rcases lt_trichotomy s0 x with hgt | rfl | hlt
    · simp only [hgt, not_lt.mpr hgt.le, ↓reduceIte, sub_self, zero_div, zero_mul, sub_zero]
    · simp [div_self hx.ne']
    · simp only [not_lt.mpr hlt.le, hlt, ↓reduceIte]; field_simp [hσ_ne]; ring
  by_cases hxs : s0 ≤ x
  · simp only [hccdf0, not_lt.mpr hxs, ↓reduceIte, sub_zero]; refine hlim_R.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
    rw [uniformTimeGBMCCDF_of_ge_s0 hs0 hμ sigmaStar hxs, hpow_exp]
    dsimp [A0, A, H, L, σ, s2]; field_simp [hμ, hσ_ne]; ring
  · have hlt : x < s0 := not_le.mp hxs
    let K : ℝ → ℝ := fun μ ↦ Real.exp (2 * L * μ / σ ^ 2) - 1 - 2 * L * μ / σ ^ 2
    let K' : ℝ → ℝ := fun μ ↦ (2 * L / σ ^ 2) * (Real.exp (2 * L * μ / σ ^ 2) - 1)
    have hK'_deriv0 : HasDerivAt K' (4 * L ^ 2 / σ ^ 4) 0 :=
      (((hlin_d 0).exp.sub_const 1).const_mul (2 * L / σ ^ 2)).congr_deriv
        (by simp [mul_zero, zero_div]; ring)
    have hlim_K := tendsto_div_sq_of_hasDerivAt_zero
      (fun μ ↦ (((hlin_d μ).exp.sub_const 1).sub (hlin_d μ)).congr_deriv (by dsimp [K']; ring))
      (by dsimp [K]; simp) (by dsimp [K']; simp) hK'_deriv0
    simp only [hccdf0, hlt, ↓reduceIte]
    refine (hlim_R.sub (hlim_K.const_mul (σ ^ 2 / 2))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : μ ≠ 0)
    rw [uniformTimeGBMCCDF_of_lt_s0 s0 hμ sigmaStar hx hlt, hpow_exp]
    dsimp [A0, A, H, K, L, σ, s2]; field_simp [hμ, hσ_ne]; ring

/-- Unit probability normalization $\int_0^\infty f_{\mathrm{uni}}(y)\,\mathrm{d}y = 1$. -/
theorem integral_Ioi_zero_uniformTimeGBMPDF {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    ∫ y in Set.Ioi 0, uniformTimeGBMPDF s0 mutildeStar sigmaStar y = 1 := by
  have hint0 : IntegrableOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_uniformTimeGBMPDF_Ioi_zero hs0 mutildeStar hσ 0
  have hcov : AECover (volume.restrict (Set.Ioi (0 : ℝ))) (𝓝[>] (0 : ℝ)) (fun x : ℝ ↦ Set.Ioi x) :=
    aecover_Ioi_of_Ioi (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have ht1 := hcov.integral_tendsto_of_countably_generated hint0
  by_cases hm : mutildeStar = 0
  · subst hm
    exact tendsto_nhds_unique ht1 ((tendsto_uniformTimeGBMCCDFZeroDrift_nhdsGT_zero hs0 hσ).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [Measure.restrict_restrict measurableSet_Ioi,
            Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.le)]
          exact (integral_Ioi_uniformTimeGBMPDF_mutildeStar_zero hs0 hσ hx).symm))
  · exact tendsto_nhds_unique ht1 ((tendsto_uniformTimeGBMCCDF_nhdsGT_zero hs0 hm hσ).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
          rw [Measure.restrict_restrict measurableSet_Ioi,
            Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi hx.le)]
          exact (integral_Ioi_uniformTimeGBMPDF_eq_uniformTimeGBMCCDF hs0 hm hσ hx).symm))
/-! ### Moments, mean, variance, and non-monotonicity (`Section 4`) -/
/-- Exact $k$-th moment $\int_0^\infty x^k f_{\mathrm{uni}}(x)\,\mathrm{d}x =
\mathrm{uniformTimeGBMMoment}(S_0, \tilde{\mu}_\ast, \sigma_\ast, k)$ (`Section 4`, Eq. (13)). -/
theorem integral_Ioi_zero_pow_mul_uniformTimeGBMPDF {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) (k : ℕ) :
    ∫ x in Set.Ioi 0, x ^ k * uniformTimeGBMPDF s0 mutildeStar sigmaStar x =
      uniformTimeGBMMoment s0 mutildeStar sigmaStar k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp [integral_Ioi_zero_uniformTimeGBMPDF hs0 mutildeStar hσ]
  · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    let s2 : ℝ := Real.sqrt 2 * sigmaStar; have hc : 0 < s2 := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have htwo : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have herfc_sym : ∀ u : ℝ, TauCeti.Real.erfc (-u) + TauCeti.Real.erfc u = 2 :=
      fun u ↦ by rw [TauCeti.Real.erfc_neg]; ring
    have hint_all : Integrable (fun w : ℝ ↦
        Real.exp (w + Real.log s0) • ((Real.exp (w + Real.log s0)) ^ k *
          uniformTimeGBMPDF s0 mutildeStar sigmaStar (Real.exp (w + Real.log s0)))) := by
      simpa [Function.comp_def] using ((MeasureTheory.integrable_comp_exp
        (fun x : ℝ ↦ x ^ k * uniformTimeGBMPDF s0 mutildeStar sigmaStar x)).mpr
        (integrableOn_pow_mul_uniformTimeGBMPDF_Ioi_zero hs0 mutildeStar hσ k)).comp_add_right
        (Real.log s0)
    rw [← MeasureTheory.integral_comp_exp,
      ← MeasureTheory.integral_add_right_eq_self _ (Real.log s0),
      ← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      show ∀ f : ℝ → ℝ, ∫ w in Set.Iic (0 : ℝ), f w = ∫ w in Set.Ioi (0 : ℝ), f (-w) by
        intro f; rw [← MeasureTheory.integral_indicator measurableSet_Iic,
          ← MeasureTheory.integral_neg_eq_self (fun w : ℝ ↦ (Set.Iic (0 : ℝ)).indicator f w),
          show (fun w : ℝ ↦ (Set.Iic (0 : ℝ)).indicator f (-w)) =
            (Set.Ici (0 : ℝ)).indicator (fun w : ℝ ↦ f (-w)) by
            ext w; by_cases hw : 0 ≤ w <;> simp [hw],
          MeasureTheory.integral_indicator measurableSet_Ici,
          MeasureTheory.integral_Ici_eq_integral_Ioi]]
    by_cases hm : mutildeStar = 0
    · subst hm
      have h_side : ∀ {s : ℝ}, s ^ 2 = 1 →
          ∫ w in Set.Ioi (0 : ℝ), Real.exp (s * w + Real.log s0) •
              ((Real.exp (s * w + Real.log s0)) ^ k *
                uniformTimeGBMPDF s0 0 sigmaStar (Real.exp (s * w + Real.log s0))) =
            s0 ^ k * ((2 / (Real.sqrt (2 * Real.pi) * sigmaStar)) * (∫ w in Set.Ioi (0 : ℝ),
                  Real.exp (((k : ℝ) * s) * w - (w / s2) ^ 2)) -
              (1 / sigmaStar ^ 2) * (∫ w in Set.Ioi (0 : ℝ), w * Real.exp (((k : ℝ) * s) * w) *
                    TauCeti.Real.erfc (w / s2))) := fun {s} hs ↦ by
        have hint_g : IntegrableOn (fun w : ℝ ↦ Real.exp (((k : ℝ) * s) * w - (w / s2) ^ 2))
            (Set.Ioi 0) := by
          simpa only [add_zero] using integrableOn_shifted_gaussian_Ioi ((k : ℝ) * s) 0 hc
        have hint_e : IntegrableOn
            (fun w : ℝ ↦ w * Real.exp (((k : ℝ) * s) * w) * TauCeti.Real.erfc (w / s2))
            (Set.Ioi 0) := by
          simpa only [add_zero] using integrableOn_mul_erfc_linear_Ioi ((k : ℝ) * s) hc
        simp only [smul_eq_mul]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
              (fun w hw ↦ by rw [exp_mul_pow_mul_pdf_zero hs0 k hs hw, ← mul_assoc (k : ℝ)]),
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (hint_g.const_mul (2 / (Real.sqrt (2 * Real.pi) * sigmaStar)))
            (hint_e.const_mul (1 / sigmaStar ^ 2)), MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul]
      have h_neg := h_side (s := -1) (by norm_num); simp only [mul_neg_one, neg_one_mul] at h_neg
      have h_pos := h_side (s := 1) (by norm_num); simp only [mul_one, one_mul] at h_pos
      have h_en := integral_Ioi_mul_exp_mul_erfc_linear (neg_ne_zero.mpr hk) hc
      have h_ep := integral_Ioi_mul_exp_mul_erfc_linear hk hc
      have h_gn := integral_Ioi_shifted_gaussian (-(k : ℝ)) 0 hc
      have h_gp := integral_Ioi_shifted_gaussian (k : ℝ) 0 hc
      simp only [add_zero] at h_en h_ep h_gn h_gp
      rw [h_neg, h_pos, h_en, h_ep, h_gn, h_gp, uniformTimeGBMMoment_def]
      simp only [show (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * 0 ≠ 0 by positivity, ↓reduceIte]
      have h_sq : ∀ x : ℝ, x ^ 2 * s2 ^ 2 / 4 - x * 0 = x ^ 2 * sigmaStar ^ 2 / 2 :=
        fun x ↦ by dsimp [s2]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
      have herfc_sum := herfc_sym (0 / s2 - (k : ℝ) * s2 / 2)
      rw [show -(0 / s2 - (k : ℝ) * s2 / 2) = 0 / s2 - -(k : ℝ) * s2 / 2 by ring] at herfc_sum
      rw [h_sq (-(k : ℝ)), h_sq (k : ℝ), neg_sq, Real.sqrt_mul zero_le_two Real.pi,
        show TauCeti.Real.erfc (0 / s2 - (k : ℝ) * s2 / 2) =
          2 - TauCeti.Real.erfc (0 / s2 - -(k : ℝ) * s2 / 2) by linarith]
      simp only [zero_div, zero_sub]; dsimp [s2]
      field_simp [hk, hσ.ne', hpi, htwo]; rw [Real.sq_sqrt zero_le_two]; ring
    · let α : ℝ := (k : ℝ) + 2 * mutildeStar / sigmaStar ^ 2
      let I : ℝ → ℝ → ℝ := fun a b ↦
        ∫ w in Set.Ioi (0 : ℝ), Real.exp (a * w) * TauCeti.Real.erfc ((w + b) / s2)
      have h_side : ∀ {s : ℝ}, s ^ 2 = 1 →
          ∫ w in Set.Ioi (0 : ℝ), Real.exp (s * w + Real.log s0) •
              ((Real.exp (s * w + Real.log s0)) ^ k *
                uniformTimeGBMPDF s0 mutildeStar sigmaStar (Real.exp (s * w + Real.log s0))) =
            (s0 ^ k / (2 * mutildeStar)) *
              (I ((k : ℝ) * s - (1 - s) * mutildeStar / sigmaStar ^ 2) (-mutildeStar) -
                I ((k : ℝ) * s + (1 + s) * mutildeStar / sigmaStar ^ 2) mutildeStar) :=
          fun {s} hs ↦ by
        simp only [smul_eq_mul]
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
              (fun w hw ↦ exp_mul_pow_mul_pdf_sign hs0 hm sigmaStar k hs hw),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_sub
            (integrableOn_exp_mul_erfc_linear_Ioi _ (-mutildeStar) hc)
            (integrableOn_exp_mul_erfc_linear_Ioi _ mutildeStar hc)]
      have h_neg := h_side (s := -1) (by norm_num); have h_pos := h_side (s := 1) (by norm_num)
      simp only [mul_neg_one, neg_one_mul, mul_one, one_mul, one_add_one_eq_two, sub_neg_eq_add,
        add_neg_cancel, sub_self, sub_zero, zero_mul, zero_div, add_zero] at h_neg h_pos
      rw [h_neg, h_pos, uniformTimeGBMMoment_def]
      have hdenom_eq : (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar =
          (k : ℝ) * sigmaStar ^ 2 * α := by dsimp [α]; field_simp [hσ.ne']
      have herfc_sub : ∀ {u v : ℝ}, u + v = 0 → TauCeti.Real.erfc u = 2 - TauCeti.Real.erfc v :=
        fun {u v} h ↦ by rw [show u = -v by linarith, TauCeti.Real.erfc_neg]
      have hα_n : -(k : ℝ) - 2 * mutildeStar / sigmaStar ^ 2 = -α := by dsimp [α]; ring
      by_cases hα : α = 0
      · have hI0 : ∀ b : ℝ, I 0 b = (s2 / Real.sqrt Real.pi) * Real.exp (-(b / s2) ^ 2) -
            b * TauCeti.Real.erfc (b / s2) :=
          fun b ↦ by simpa [I] using integral_Ioi_erfc_linear b hc
        have hm_val : mutildeStar = -(k : ℝ) * sigmaStar ^ 2 / 2 := by
          dsimp [α] at hα; field_simp [hσ.ne'] at hα; linarith
        have harg0 : ∀ s : ℝ, s * mutildeStar / s2 + s * (k : ℝ) * s2 / 2 = -s * mutildeStar / s2 :=
          fun s ↦ by
            rw [hm_val]; dsimp [s2]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring
        have h1 := harg0 1; have hm1 := harg0 (-1); simp only [one_mul, neg_one_mul] at h1 hm1
        simp only [show (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar = 0 by
          rw [hdenom_eq, hα, mul_zero], ↓reduceIte]
        rw [hα_n, show -α = 0 by simp [hα],
          show (k : ℝ) + 2 * mutildeStar / sigmaStar ^ 2 = 0 from hα,
          hI0 (-mutildeStar), hI0 mutildeStar]; dsimp [I]
        rw [integral_Ioi_exp_mul_erfc_linear (neg_ne_zero.mpr hk) mutildeStar hc,
          integral_Ioi_exp_mul_erfc_linear hk (-mutildeStar) hc,
          show mutildeStar / s2 - -(k : ℝ) * s2 / 2 = mutildeStar / s2 + (k : ℝ) * s2 / 2 by ring,
          h1, show -mutildeStar / s2 - (k : ℝ) * s2 / 2 = -mutildeStar / s2 + -(k : ℝ) * s2 / 2
            by ring, hm1, show (-mutildeStar / s2) ^ 2 = (mutildeStar / s2) ^ 2 by ring,
          show (-(k : ℝ)) ^ 2 * s2 ^ 2 / 4 - -(k : ℝ) * mutildeStar =
            (k : ℝ) ^ 2 * s2 ^ 2 / 4 - (k : ℝ) * -mutildeStar by ring,
          show Real.exp ((k : ℝ) ^ 2 * s2 ^ 2 / 4 - (k : ℝ) * -mutildeStar) = 1 by
            dsimp [s2]; rw [hm_val, mul_pow, Real.sq_sqrt zero_le_two,
              show (k : ℝ) ^ 2 * (2 * sigmaStar ^ 2) / 4 -
                (k : ℝ) * -(-(k : ℝ) * sigmaStar ^ 2 / 2) = 0 by ring, Real.exp_zero]]
        field_simp [hm, hk]; simp only [div_eq_mul_inv]
        have hsym1 := herfc_sym (mutildeStar * s2⁻¹)
        set E₁ : ℝ := TauCeti.Real.erfc (-(mutildeStar * s2⁻¹))
        set E₂ : ℝ := TauCeti.Real.erfc (mutildeStar * s2⁻¹)
        linear_combination (mutildeStar * Real.sqrt Real.pi * (k : ℝ)) * hsym1
      · have hdenom_ne : (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar ≠ 0 := by
          rw [hdenom_eq]; exact mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 hσ.ne')) hα
        simp only [hdenom_ne, ↓reduceIte]; rw [hα_n]; dsimp [I]
        have hq : ∀ {s : ℝ}, s ^ 2 = 1 →
            (s * (k : ℝ)) ^ 2 * s2 ^ 2 / 4 - (s * (k : ℝ)) * (-s * mutildeStar) =
              (k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar ∧
            (s * α) ^ 2 * s2 ^ 2 / 4 - (s * α) * (s * mutildeStar) =
              (k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar := fun {s} hs ↦
          ⟨by dsimp [s2]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
              ring_nf; simp only [hs]; ring,
           by dsimp [α, s2]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
              field_simp [hσ.ne']; ring_nf; simp only [hs]; ring⟩
        have hp := hq (s := 1) (by norm_num); have hm_q := hq (s := -1) (by norm_num)
        simp only [one_mul, neg_one_mul, neg_neg] at hp hm_q
        rw [integral_Ioi_exp_mul_erfc_linear (neg_ne_zero.mpr hα) (-mutildeStar) hc,
          integral_Ioi_exp_mul_erfc_linear (neg_ne_zero.mpr hk) mutildeStar hc,
          integral_Ioi_exp_mul_erfc_linear hk (-mutildeStar) hc,
          integral_Ioi_exp_mul_erfc_linear hα mutildeStar hc, hm_q.2, hm_q.1, hp.1, hp.2,
          show -mutildeStar / s2 - -α * s2 / 2 = mutildeStar / s2 - -(k : ℝ) * s2 / 2 by
            dsimp [α, s2]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring,
          show mutildeStar / s2 - α * s2 / 2 = -mutildeStar / s2 - (k : ℝ) * s2 / 2 by
            dsimp [α, s2]; field_simp [htwo, hσ.ne']; rw [Real.sq_sqrt zero_le_two]; ring,
          herfc_sub (by ring :
            (-mutildeStar / s2 - (k : ℝ) * s2 / 2) + (mutildeStar / s2 - -(k : ℝ) * s2 / 2) = 0),
          herfc_sub (by ring : mutildeStar / s2 + -mutildeStar / s2 = 0), hdenom_eq]
        have hden2 : (k : ℝ) * sigmaStar ^ 2 + 2 * mutildeStar ≠ 0 :=
          fun h0 ↦ hdenom_ne (by linear_combination (k : ℝ) * h0)
        dsimp [α]; field_simp [hm, hk, hσ.ne', hα, hden2]; ring

/-- First moment equals `uniformTimeGBMMean` (`manuscript.tex`, Section 4). -/
theorem uniformTimeGBMMoment_one_eq_mean (s0 muStar sigmaStar : ℝ) :
    uniformTimeGBMMoment s0 (muStar - sigmaStar ^ 2 / 2) sigmaStar 1 =
      uniformTimeGBMMean s0 muStar := by
  rw [uniformTimeGBMMoment_def, uniformTimeGBMMean_def]
  simp only [Nat.cast_one, one_pow, one_mul, mul_one, pow_one,
    show sigmaStar ^ 2 + 2 * (muStar - sigmaStar ^ 2 / 2) = 2 * muStar by ring,
    show sigmaStar ^ 2 / 2 + (muStar - sigmaStar ^ 2 / 2) = muStar by ring]
  by_cases hmu : muStar = 0; · simp [hmu]
  · simp only [hmu, ↓reduceIte, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]; field_simp [hmu]

/-- Corrected exact variance $V[S_T] = E[S_T^2] - E[S_T]^2$ (`Section 4`, lines 467, 471–473). -/
def uniformTimeGBMVarianceCorrected (s0 muStar sigmaStar : ℝ) : ℝ :=
  if muStar = 0 then if sigmaStar = 0 then 0
    else ((Real.exp (sigmaStar ^ 2) - 1) / sigmaStar ^ 2) * s0 ^ 2 - s0 ^ 2
  else if sigmaStar ^ 2 + 2 * muStar = 0 then
    s0 ^ 2 - ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2
  else ((Real.exp (sigmaStar ^ 2 + 2 * muStar) - 1) / (sigmaStar ^ 2 + 2 * muStar)) * s0 ^ 2 -
    ((Real.exp muStar - 1) ^ 2 / muStar ^ 2) * s0 ^ 2

/-- Second central moment equals `uniformTimeGBMVarianceCorrected` (`manuscript.tex`, Section 4). -/
theorem uniformTimeGBMMoment_two_sub_sq_eq_varianceCorrected (s0 muStar sigmaStar : ℝ) :
    uniformTimeGBMMoment s0 (muStar - sigmaStar ^ 2 / 2) sigmaStar 2 -
        (uniformTimeGBMMean s0 muStar) ^ 2 =
      uniformTimeGBMVarianceCorrected s0 muStar sigmaStar := by
  rw [uniformTimeGBMMoment_def, uniformTimeGBMMean_def]; dsimp [uniformTimeGBMVarianceCorrected]
  rw [show (2 : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * 2 * (muStar - sigmaStar ^ 2 / 2) =
      2 * (sigmaStar ^ 2 + 2 * muStar) by ring,
    show (2 : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + 2 * (muStar - sigmaStar ^ 2 / 2) =
      sigmaStar ^ 2 + 2 * muStar by ring]
  by_cases hmu : muStar = 0
  · subst hmu; by_cases hσ : sigmaStar = 0; · simp [hσ]
    · simp only [hσ, ↓reduceIte, mul_zero, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero,
        ne_eq, not_false_eq_true, pow_eq_zero_iff, false_or]; field_simp [hσ]
  · simp only [hmu, ↓reduceIte, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    by_cases hsum : sigmaStar ^ 2 + 2 * muStar = 0; · simp only [hsum, ↓reduceIte]; field_simp [hmu]
    · simp only [hsum, ↓reduceIte]; field_simp [hmu, hsum]

/-- At $\mu_\ast = 0$, `uniformTimeGBMVariance` agrees with $E[S_T^2] - E[S_T]^2$. -/
theorem uniformTimeGBMMoment_two_sub_sq_eq_variance_of_muStar_zero (s0 sigmaStar : ℝ) :
    uniformTimeGBMMoment s0 (0 - sigmaStar ^ 2 / 2) sigmaStar 2 - (uniformTimeGBMMean s0 0) ^ 2 =
      uniformTimeGBMVariance s0 0 sigmaStar := by
  rw [uniformTimeGBMMoment_two_sub_sq_eq_varianceCorrected]
  simp [uniformTimeGBMVarianceCorrected, uniformTimeGBMVariance_def]

/-- Erratum witness for `manuscript.tex` (`arXiv:2403.12091v2`), Section 4 (lines 467, 471–473). -/
theorem uniformTimeGBMVariance_ne_moment_two_sub_sq : uniformTimeGBMVariance 1 1 1 ≠
    uniformTimeGBMMoment 1 (1 - 1 ^ 2 / 2) 1 2 - (uniformTimeGBMMean 1 1) ^ 2 := by
  rw [uniformTimeGBMMoment_two_sub_sq_eq_varianceCorrected, uniformTimeGBMVariance_def]
  dsimp [uniformTimeGBMVarianceCorrected]; norm_num; exact fun _ ↦ by
    nlinarith [Real.exp_pos 2, Real.add_one_lt_exp one_ne_zero,
      show Real.exp 3 = Real.exp 2 * Real.exp 1 by rw [← Real.exp_add]; norm_num]

/-- Non-monotonicity (`Section 4`): $E[S_T^k] < S_0^k$ when
$k^2 \sigma_\ast^2 / 2 + k \tilde{\mu}_\ast < 0$. -/
theorem uniformTimeGBMMoment_lt_pow {s0 mutildeStar sigmaStar : ℝ} (hs0 : 0 < s0) (k : ℕ)
    (hlt : (k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar < 0) :
    uniformTimeGBMMoment s0 mutildeStar sigmaStar k < s0 ^ k := by
  rw [uniformTimeGBMMoment_def]
  set z : ℝ := (k : ℝ) ^ 2 * sigmaStar ^ 2 / 2 + (k : ℝ) * mutildeStar
  simp only [show (k : ℝ) ^ 2 * sigmaStar ^ 2 + 2 * (k : ℝ) * mutildeStar = 2 * z by
    dsimp [z]; ring, mul_eq_zero, OfNat.ofNat_ne_zero, hlt.ne, or_self, ↓reduceIte]
  exact (mul_lt_mul_of_pos_right (by
    rw [(show (2 / (2 * z)) * (Real.exp z - 1) = (Real.exp z - 1) / z by field_simp [hlt.ne]),
      div_lt_one_of_neg hlt]; linarith [Real.add_one_lt_exp hlt.ne]) (pow_pos hs0 k)).trans_eq
    (one_mul _)

end Papers.arxiv_2403_12091
