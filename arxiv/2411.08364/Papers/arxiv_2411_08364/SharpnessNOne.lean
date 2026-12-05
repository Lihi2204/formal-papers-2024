module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Roy, Kevin You, "Non-zero values of
   a family of approximations of a class of $L$-functions", arXiv:2411.08364,
   https://arxiv.org/abs/2411.08364. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund
import PaperLib.Analysis.SpecialFunctions.SectorialStirling
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaArgument
import Papers.arxiv_2411_08364.GammaRatio
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.SpecialFunctions.Gamma.Log

/-!
# Genuine-Carrier Counterexamples at $N = 1$ ($\tilde{Z}_1(s)$)

This module proves that Theorems 1.7, 1.6, and 1.2 all fail on `riemannZetaSeries`
($\tilde{Z}_1(s)$) at $N = 1$, establishing
the sharpness of the standing $N \ge 2$ hypothesis documented in `README.md#formalization-notes`
under standard Lean axioms. The remaining four counterexamples live in
`Papers.arxiv_2411_08364.Sharpness`.

## Main declarations

* `Papers.arxiv_2411_08364.errata_N_eq_one_counterexample`: counterexamples showing that
  Theorem 1.7, Theorem 1.6, and Theorem 1.2 all fail on `riemannZetaSeries` ($\tilde{Z}_1(s)$)
  at $N = 1$.

## Source correspondence

`main.tex` (`arXiv:2411.08364`):
* Section 1, Theorems 1.2, 1.6, and 1.7 (`\label{firstmainthm}`, `main.tex:171-173`, `273-279`,
  `291-295`) at $N = 1$:
  `errata_N_eq_one_counterexample`
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology

/-! ### 1. Hyperbolic, Reflection, Stirling, and Non-Vanishing Helpers -/

private lemma sinh_pos_of_pos {y : ℝ} (hy : 0 < y) : 0 < Real.sinh y := by
  rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_ne_zero_of_ne_zero {y : ℝ} (hy : y ≠ 0) : Real.sinh y ≠ 0 := by
  rw [Real.sinh_eq]
  rcases lt_or_gt_of_ne hy with h | h
  · linarith [Real.exp_lt_exp.mpr (by linarith : y < -y)]
  · linarith [Real.exp_lt_exp.mpr (by linarith : -y < y)]

private lemma sinh_le_sinh_of_le {a b : ℝ} (hab : a ≤ b) : Real.sinh a ≤ Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  linarith [Real.exp_le_exp.mpr hab, Real.exp_le_exp.mpr (neg_le_neg hab)]

private lemma abs_sinh_le_norm_sin (x y : ℝ) :
    |Real.sinh y| ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ := by
  have hsin : Complex.sin ((x : ℂ) + (y : ℂ) * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]; push_cast; ring
  have hre : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).re = Real.sin x * Real.cosh y := by
    rw [hsin]; simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]; ring
  have him : (Complex.sin ((x : ℂ) + (y : ℂ) * I)).im = Real.cos x * Real.sinh y := by
    rw [hsin]; simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  have hcosh_ge : Real.sinh y ^ 2 ≤ Real.cosh y ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq y]
  have hlo : Real.sinh y ^ 2 ≤ ‖Complex.sin ((x : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have : Real.sinh y ^ 2 = (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by
      rw [Real.sin_sq_add_cos_sq, one_mul]
    nlinarith [sq_nonneg (Real.sin x)]
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hlo

private lemma abs_log_norm_Gamma_sub_stirling_le_two {z : ℂ} (hzre : 1 ≤ z.re) :
    |Real.log ‖Complex.Gamma z‖ -
      ((z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2)| ≤
      2 := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre; linarith
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hnorm1 : 1 ≤ ‖z‖ :=
    hzre.trans (le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z))
  have harg_le : |z.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith : 0 ≤ z.re)]
  have hst := Complex.norm_logGamma_sub_stirlingApprox_le 0
    (by positivity : (0 : ℝ) < Real.pi / 2) (by linarith [Real.pi_pos]) harg_le hz0
  have hconst : Complex.stirlingSectorConst 0 (Real.pi / 2) = 2 := by
    rw [Complex.stirlingSectorConst_zero, Real.cos_pi_div_two]; norm_num
  rw [hconst, show max (0 : ℕ) 1 = 1 by rfl, pow_one] at hst
  have hre_sub : |(TauCeti.logGamma z - Complex.stirlingApprox 0 z).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (hst.trans (div_le_self zero_le_two hnorm1))
  have hre_st : (Complex.stirlingApprox 0 z).re =
      (z.re - 1 / 2) * Real.log ‖z‖ - z.im * z.arg - z.re + Real.log (2 * Real.pi) / 2 := by
    rw [Complex.stirlingApprox_zero]
    simp only [add_re, sub_re, mul_re, ofReal_re, Complex.log_re, Complex.log_im,
      div_ofNat_re, one_re]
    norm_num
  simpa only [sub_re, TauCeti.logGamma_re hslit, hre_st] using hre_sub

private lemma gamma_half_div_reflection {s : ℂ} (hs : s.im ≠ 0) :
    Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2) =
      Complex.Gamma (s / 2) * Complex.Gamma ((s + 1) / 2) *
        (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by
  have h1s : 1 - (s + 1) / 2 = (1 - s) / 2 := by ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) ≠ 0 := by
    have him_ne : ((s + 1) / 2).im ≠ 0 := by simp [hs]
    have hsplit : (Real.pi : ℂ) * ((s + 1) / 2) =
        ((Real.pi * ((s + 1) / 2).re : ℝ) : ℂ) +
          ((Real.pi * ((s + 1) / 2).im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    have hsinh_pos : 0 < |Real.sinh (Real.pi * ((s + 1) / 2).im)| :=
      abs_pos.mpr (sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_pos.ne' him_ne))
    have hbd := abs_sinh_le_norm_sin (Real.pi * ((s + 1) / 2).re) (Real.pi * ((s + 1) / 2).im)
    rw [← hsplit] at hbd
    exact norm_pos_iff.mp (lt_of_lt_of_le hsinh_pos hbd)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub ((s + 1) / 2)
  rw [h1s] at hrefl
  have hmul : Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
      (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ))) = 1 := by
    calc Complex.Gamma ((1 - s) / 2) * (Complex.Gamma ((s + 1) / 2) *
          (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)))
        = (Complex.Gamma ((s + 1) / 2) * Complex.Gamma ((1 - s) / 2)) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by ring
      _ = ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2))) *
            (Complex.sin ((Real.pi : ℂ) * ((s + 1) / 2)) / (Real.pi : ℂ)) := by rw [hrefl]
      _ = 1 := by
          rw [div_mul_div_comm, mul_comm (Real.pi : ℂ), div_self (mul_ne_zero hsin_ne hpi_ne)]
  rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hmul, mul_assoc]

private lemma re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
private lemma im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private lemma riemannZetaSeries_h_one_eq (a s : ℂ) :
    riemannZetaSeries.h 1 a s = (1 - a) + riemannZetaSeries.G s := by
  rw [GeneralDirichletSeries.h_def, GeneralDirichletSeries.zetaApprox_def,
    GeneralDirichletSeries.F_def, GeneralDirichletSeries.F_def]
  simp only [Finset.Icc_self, Finset.sum_singleton, riemannZetaSeries_a, riemannZetaSeries_lam,
    Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, mul_one]; ring

private lemma riemannZetaSeries_h_one_two_eq (s : ℂ) :
    riemannZetaSeries.h 1 2 s = riemannChi s - 1 := by
  rw [riemannZetaSeries_h_one_eq, riemannZetaSeries_G_eq]; ring

private lemma riemannZetaSeries_h_one_two_nz :
    ∃ s₀ : ℂ, 0 < s₀.im ∧ riemannZetaSeries.h 1 2 s₀ ≠ 0 := by
  obtain ⟨t_G, ht_G, hdecay⟩ := riemannZetaSeries.exists_t0_for_G_decay
  obtain ⟨σ_G, _, hG⟩ := hdecay (1 / 2) 0 0 1 1 (by norm_num) one_pos one_pos (by simp)
  let s₀ : ℂ := (σ_G : ℂ) + (t_G : ℂ) * I
  refine ⟨s₀, by simp [s₀, ht_G], fun h0 ↦ ?_⟩
  have hlt : ‖riemannZetaSeries.G s₀‖ < 1 / 2 := by
    simpa [s₀, abs_of_pos ht_G] using hG 1 le_rfl s₀ (by simp [s₀]) (by simp [s₀, abs_of_pos ht_G])
  rw [riemannZetaSeries_h_one_two_eq, ← riemannZetaSeries_G_eq, sub_eq_zero] at h0
  rw [h0, norm_one] at hlt; linarith

/-! ### 2. Counterexamples for $N = 1$ ($\tilde{Z}_1(s)$) -/

private lemma zetaTilde_one_sub_two_eq (s : ℂ) :
    zetaTilde 1 s - 2 = riemannZetaSeries.h 1 2 s := by
  rw [GeneralDirichletSeries.h_def, riemannZetaSeries_zetaApprox_eq]

private lemma errata_N_eq_one_part_a (T₀ σ_a γ : ℝ) (_hT₀ : 0 < T₀) (_hσ_a : 0 < σ_a)
    (_hγ : 0 < γ) :
    ∃ s : ℂ, T₀ ≤ s.im ∧ σ_a * (1 : ℝ) ^ γ ≤ s.re ∧
      (zetaTilde 1 s - 1) * (2 : ℂ) ^ s ∉ Metric.ball (1 : ℂ) (1 / 2) := by
  obtain ⟨t_G, ht_G, hdecay⟩ := riemannZetaSeries.exists_t0_for_G_decay
  obtain ⟨σ_G, _, hG⟩ := hdecay (1 / 4) 0 0 2 1 (by norm_num) (by norm_num) one_pos
    (by simp [riemannZetaSeries_A])
  let σ : ℝ := max (σ_a * (1 : ℝ) ^ γ) σ_G
  let t : ℝ := max T₀ t_G
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have ht_pos : 0 < t := lt_of_lt_of_le ht_G (le_max_right _ _)
  refine ⟨s, by rw [hs_im]; exact le_max_left _ _, by rw [hs_re]; exact le_max_left _ _,
    fun hball ↦ ?_⟩
  have hG_lt : ‖riemannZetaSeries.G s‖ * (2 : ℝ) ^ s.re < 1 / 4 := by
    simpa using hG 1 le_rfl s (by rw [hs_re]; simp [σ])
      (by rw [hs_im, abs_of_pos ht_pos]; exact le_max_right _ _)
  have heq : (zetaTilde 1 s - 1) * (2 : ℂ) ^ s = riemannZetaSeries.G s * (2 : ℂ) ^ s := by
    have h1 := riemannZetaSeries_h_one_eq 1 s
    rw [GeneralDirichletSeries.h_def, riemannZetaSeries_zetaApprox_eq] at h1
    rw [show zetaTilde 1 s - 1 = riemannZetaSeries.G s by linear_combination h1]
  rw [heq, Metric.mem_ball, Complex.dist_eq] at hball
  have hnorm2 : ‖(2 : ℂ) ^ s‖ = (2 : ℝ) ^ s.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2) s
  have hnorm_lt : ‖riemannZetaSeries.G s * (2 : ℂ) ^ s‖ < 1 / 4 := by rwa [norm_mul, hnorm2]
  have htri : (1 : ℝ) ≤ ‖riemannZetaSeries.G s * (2 : ℂ) ^ s‖ +
      ‖riemannZetaSeries.G s * (2 : ℂ) ^ s - 1‖ := by
    simpa using norm_sub_le (riemannZetaSeries.G s * (2 : ℂ) ^ s)
      (riemannZetaSeries.G s * (2 : ℂ) ^ s - 1)
  linarith

private lemma eq_zero_of_divisor_toNat_ne_zero_one {s : ℂ} (hs : 0 < s.im)
    (hne : (MeromorphicOn.divisor (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} s).toNat ≠ 0) :
    riemannZetaSeries.h 1 2 s = 0 := by
  by_contra hnz
  have ha : AnalyticAt ℂ (riemannZetaSeries.h 1 2) s :=
    riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 1 2 s hs
  have hm : MeromorphicOn (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} :=
    (riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 1 2).meromorphicOn
  rw [hm.divisor_eq_analyticOrderNatAt ha hs, Int.toNat_natCast,
    analyticOrderNatAt, ha.analyticOrderAt_eq_zero.mpr hnz, ENat.toNat_zero] at hne
  exact hne rfl

private lemma convex_upperHalfPlane : Convex ℝ {s : ℂ | 0 < s.im} := by
  intro x hx y hy u v hu hv huv
  simp only [Set.mem_ofPred_eq, add_im, smul_im, smul_eq_mul] at hx hy ⊢
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · have hv1 : v = 1 := by linarith
    subst hv1; simpa using hy
  · linarith [mul_nonneg hv hy.le, mul_pos hu_pos hx]

private lemma argLiftG_one_half_crossings {T U : ℝ} (hT : 1 ≤ T) (hU : 0 < U) :
    Nat.floor (|riemannZetaSeries.argLiftG (1 / 2) (T + U) -
        riemannZetaSeries.argLiftG (1 / 2) T| / (2 * Real.pi)) ≤
      riemannZetaSeries.aValueCriticalCount 1 2 T U + 1 := by
  let ϑ : ℝ → ℝ := riemannZetaSeries.argLiftG (1 / 2)
  let θ : ℝ → ℝ := fun t ↦ ϑ t + Real.pi
  let γ_line : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (t : ℂ) * I
  have hγ_inj : Function.Injective γ_line := fun _ _ hEq ↦ by
    simpa [γ_line] using congrArg Complex.im hEq
  have hT_pos : 0 < T := by linarith
  have hθ_cont : ContinuousOn θ (Set.Icc T (T + U)) :=
    ((riemannZetaSeries.continuousOn_argLiftG (1 / 2)).mono
      (fun (t : ℝ) (ht : t ∈ Set.Icc T (T + U)) ↦ lt_of_lt_of_le hT_pos ht.1)).add
      continuousOn_const
  have hmem_zero : ∀ t ∈ Set.Ioo T (T + U), Complex.exp ((θ t : ℂ) * I) = -1 →
      riemannZetaSeries.h 1 2 (γ_line t) = 0 := by
    intro t ht hexp
    have ht_pos : 0 < t := lt_trans hT_pos ht.1
    have hG : riemannZetaSeries.G (γ_line t) = Complex.exp ((ϑ t : ℂ) * I) := by
      dsimp only [ϑ, γ_line]
      convert riemannZetaSeries.G_critical_line_eq_exp_argLiftG ht_pos using 2 <;>
        norm_num [riemannZetaSeries_δ]
    have hexp1 : Complex.exp ((ϑ t : ℂ) * I) = 1 := by
      rw [show ((θ t : ℝ) : ℂ) * I = (ϑ t : ℂ) * I + (Real.pi : ℂ) * I by
        simp only [θ, Complex.ofReal_add]; ring, Complex.exp_add, Complex.exp_pi_mul_I] at hexp
      linear_combination -hexp
    rw [riemannZetaSeries_h_one_two_eq, ← riemannZetaSeries_G_eq, hG, hexp1, sub_self]
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := riemannZetaSeries_h_one_two_nz
  let K : Set ℂ := γ_line '' Set.Icc T (T + U)
  have hfin_K : {z ∈ K | riemannZetaSeries.h 1 2 z = 0}.Finite :=
    riemannZetaSeries.finite_zeros_h_of_isCompact hs₀ hs₀_ne
      (isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      (by rintro _ ⟨t, ht, rfl⟩; change 0 < (γ_line t).im; rw [show (γ_line t).im = t by
        simp [γ_line]]; exact lt_of_lt_of_le hT_pos ht.1)
  let S_t : Set ℝ := {t ∈ Set.Ioo T (T + U) | Complex.exp ((θ t : ℂ) * I) = -1}
  have hS_fin : S_t.Finite := (hfin_K.preimage hγ_inj.injOn).subset fun t ht ↦
    ⟨⟨t, ⟨ht.1.1.le, ht.1.2.le⟩, rfl⟩, hmem_zero t ht.1 ht.2⟩
  have hfloor := Complex.natFloor_div_two_pi_le_ncard_odd_pi (by linarith : T ≤ T + U)
    hθ_cont hS_fin
  rw [show |θ (T + U) - θ T| = |ϑ (T + U) - ϑ T| by dsimp [θ]; ring_nf] at hfloor
  change Nat.floor (|ϑ (T + U) - ϑ T| / (2 * Real.pi)) ≤ S_t.ncard + 1 at hfloor
  let R_crit : Set ℂ :=
    {s : ℂ | s.re = riemannZetaSeries.δ / 2 ∧ T < s.im ∧ s.im < T + U}
  have hR_fin : (R_crit ∩ Function.support
      (fun z ↦ (MeromorphicOn.divisor (riemannZetaSeries.h 1 2)
        {w : ℂ | 0 < w.im} z).toNat)).Finite :=
    hfin_K.subset fun z ⟨hzR, hzS⟩ ↦
      ⟨⟨z.im, ⟨hzR.2.1.le, hzR.2.2.le⟩, Complex.ext
        (by simp [γ_line, show z.re = 1 / 2 by simpa [riemannZetaSeries_δ] using hzR.1])
        (by simp [γ_line])⟩, eq_zero_of_divisor_toNat_ne_zero_one (lt_trans hT_pos hzR.2.1) hzS⟩
  let W : Finset ℂ := hS_fin.toFinset.image γ_line
  have hW_card : W.card = S_t.ncard := by
    rw [Finset.card_image_of_injective _ hγ_inj, ← Set.ncard_coe_finset hS_fin.toFinset]
    simp [Set.Finite.coe_toFinset]
  have hW_sub : (W : Set ℂ) ⊆ R_crit := by
    rintro _ hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨t, ht, rfl⟩ := hz
    rw [hS_fin.mem_toFinset] at ht
    exact ⟨by simp [γ_line, riemannZetaSeries_δ], by simp [γ_line, ht.1.1],
      by simp [γ_line, ht.1.2]⟩
  have hana_uhp := riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 1 2
  have hW_le : W.card ≤ riemannZetaSeries.aValueCriticalCount 1 2 T U := by
    rw [GeneralDirichletSeries.aValueCriticalCount_def]
    refine (le_trans ?_ (TauCeti.zeroCount_mono hW_sub hR_fin))
    rw [TauCeti.zeroCount_def, finsum_mem_eq_sum_of_subset _ Set.inter_subset_left Set.Subset.rfl]
    calc W.card = ∑ _z ∈ W, 1 := by simp
      _ ≤ ∑ z ∈ W, (MeromorphicOn.divisor (riemannZetaSeries.h 1 2)
            {w : ℂ | 0 < w.im} z).toNat := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [Finset.mem_image] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          rw [hS_fin.mem_toFinset] at ht
          have hz_uhp : γ_line t ∈ {w : ℂ | 0 < w.im} := by
            change 0 < (γ_line t).im; rw [show (γ_line t).im = t by simp [γ_line]]
            exact lt_trans hT_pos ht.1.1
          have hana_z := hana_uhp _ hz_uhp
          rw [hana_uhp.meromorphicOn.divisor_eq_analyticOrderNatAt hana_z hz_uhp,
            Int.toNat_natCast]
          have hne0 := hana_z.analyticOrderAt_ne_zero.mpr (hmem_zero t ht.1 ht.2)
          have hnetop : analyticOrderAt (riemannZetaSeries.h 1 2) (γ_line t) ≠ ⊤ :=
            hana_uhp.analyticOrderAt_ne_top_of_isPreconnected
              convex_upperHalfPlane.isPreconnected hs₀ hz_uhp
              (by rw [(hana_uhp s₀ hs₀).analyticOrderAt_eq_zero.mpr hs₀_ne]; simp)
          by_contra hle
          have h0 : analyticOrderNatAt (riemannZetaSeries.h 1 2) (γ_line t) = 0 := by omega
          apply hne0; rw [← Nat.cast_analyticOrderNatAt hnetop, h0, Nat.cast_zero]
  change Nat.floor (|ϑ (T + U) - ϑ T| / (2 * Real.pi)) ≤ _
  omega

private lemma errata_N_eq_one_part_b (T₀ U₀ ν C : ℝ) (_hT₀ : 0 < T₀) (_hU₀ : 0 < U₀)
    (_hν : 0 < ν) (_hC : 0 < C) :
    ∃ T U : ℝ, T₀ ≤ T ∧ U₀ * (1 : ℝ) ^ ν ≤ U ∧
      C * (U * Real.log (1 : ℝ)) < (riemannZetaSeries.aValueCriticalCount 1 2 T U : ℝ) := by
  obtain ⟨t_G, C_G, ht_G, hC_G, hG_asymp⟩ :=
    riemannZetaSeries.exists_abs_argLiftG_sub_asymptotic_le
  let c_B : ℝ := 2 * riemannZetaSeries.B - 2 * Real.log riemannZetaSeries.lamFactor
  let T : ℝ := max T₀ (max t_G (max 4 (Real.exp (|c_B| + 2 * C_G + 4 * Real.pi + 1))))
  let U : ℝ := max U₀ 1
  have hT_tG : t_G ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_4 : 4 ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT_pos : 0 < T := by linarith
  have hU_1 : 1 ≤ U := le_max_right _ _
  have hU_pos : 0 < U := by linarith
  have hlogT : |c_B| + 2 * C_G + 4 * Real.pi + 1 ≤ Real.log T := by
    calc |c_B| + 2 * C_G + 4 * Real.pi + 1
        = Real.log (Real.exp (|c_B| + 2 * C_G + 4 * Real.pi + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _)
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hasymp := hG_asymp (1 / 2) T U hT_tG (by norm_num; linarith) hU_pos.le
  rw [riemannZetaSeries_A] at hasymp
  have hdiff_ge : 4 * Real.pi ≤
      |riemannZetaSeries.argLiftG (1 / 2) (T + U) - riemannZetaSeries.argLiftG (1 / 2) T| := by
    have hlog_mono : Real.log T ≤ Real.log (T + U) := Real.log_le_log hT_pos (by linarith)
    have hmain : U * Real.log T ≤ (T + U) * Real.log (T + U) - T * Real.log T := by
      calc U * Real.log T ≤ U * Real.log (T + U) :=
            mul_le_mul_of_nonneg_left hlog_mono hU_pos.le
        _ ≤ U * Real.log (T + U) + T * (Real.log (T + U) - Real.log T) := by
            linarith [mul_nonneg hT_pos.le (sub_nonneg.mpr hlog_mono)]
        _ = (T + U) * Real.log (T + U) - T * Real.log T := by ring
    have hcB_bd : -(|c_B| * U) ≤ c_B * U := by
      have h := neg_abs_le (c_B * U); rwa [abs_mul, abs_of_pos hU_pos] at h
    have hCG_bd : C_G * (|(1 / 2 : ℝ)| + 1) ≤ 2 * C_G := by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have habs_sub := (abs_le.mp hasymp).1
    have hlin : U * (2 * C_G + 4 * Real.pi + 1) ≤ U * (Real.log T - |c_B|) :=
      mul_le_mul_of_nonneg_left (by linarith) hU_pos.le
    have hU2 : 2 * C_G + 4 * Real.pi + 1 ≤ U * (2 * C_G + 4 * Real.pi + 1) :=
      le_mul_of_one_le_left (by positivity [Real.pi_pos]) hU_1
    have hmul_eq : U * (Real.log T - |c_B|) = U * Real.log T - |c_B| * U := by ring
    have hA_eq : 2 * (1 / 2 : ℝ) * ((T + U) * Real.log (T + U) - T * Real.log T) =
        (T + U) * Real.log (T + U) - T * Real.log T := by ring
    rw [abs_sub_comm]
    exact (by linarith : 4 * Real.pi ≤ riemannZetaSeries.argLiftG (1 / 2) T -
      riemannZetaSeries.argLiftG (1 / 2) (T + U)).trans (le_abs_self _)
  have hfloor2 : 2 ≤ Nat.floor (|riemannZetaSeries.argLiftG (1 / 2) (T + U) -
      riemannZetaSeries.argLiftG (1 / 2) T| / (2 * Real.pi)) :=
    Nat.le_floor ((by rw [Nat.cast_ofNat, le_div_iff₀ (by positivity [Real.pi_pos])]; linarith))
  have hcross := argLiftG_one_half_crossings (by linarith : 1 ≤ T) hU_pos
  refine ⟨T, U, le_max_left _ _, by rw [Real.one_rpow, mul_one]; exact le_max_left _ _, ?_⟩
  simp only [Real.log_one, mul_zero]
  exact_mod_cast (by omega : 0 < riemannZetaSeries.aValueCriticalCount 1 2 T U)

private lemma riemannChi_inv_norm_ge_two_on_band {T₀ T₁ : ℝ} (hT₀ : 0 < T₀) (_hT₁ : T₀ ≤ T₁) :
    ∃ σ₁ : ℝ, 2 ≤ σ₁ ∧ ∀ σ t : ℝ, σ₁ ≤ σ → T₀ ≤ t → t ≤ T₁ →
      ‖riemannChi ((σ : ℂ) + (t : ℂ) * I)‖ < 1 / 2 := by
  have hsinh_pos : 0 < Real.sinh (Real.pi * T₀ / 2) :=
    sinh_pos_of_pos (by positivity [Real.pi_pos])
  let C_band : ℝ :=
    -(1 / 2 : ℝ) * Real.log Real.pi + (Real.log Real.pi + 2) / 2 + 1 / 2 + T₁ * Real.pi / 2 +
      4 - Real.log (2 * Real.pi) - Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi)
  let σ₁ : ℝ := max 2 (max (2 * Real.exp (Real.log Real.pi + 2)) (C_band + Real.log 2 + 1))
  refine ⟨σ₁, le_max_left _ _, fun σ t hσ ht₀ ht₁ ↦ ?_⟩
  have hσ2 : 2 ≤ σ := (le_max_left _ _).trans hσ
  have hσ_exp : 2 * Real.exp (Real.log Real.pi + 2) ≤ σ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hσ
  have hσ_C : C_band + Real.log 2 + 1 ≤ σ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hσ
  have ht_pos : 0 < t := lt_of_lt_of_le hT₀ ht₀
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := re_ofReal_add_mul_I _ _
  have hs_im : s.im = t := im_ofReal_add_mul_I _ _
  have hs_im_ne : s.im ≠ 0 := by rw [hs_im]; exact ht_pos.ne'
  let z₁ : ℂ := s / 2
  let z₂ : ℂ := (s + 1) / 2
  have hz₁_re : 1 ≤ z₁.re := by simp [z₁, hs_re]; linarith
  have hz₂_re : 1 ≤ z₂.re := by simp [z₂, hs_re]; linarith
  have hchi_ne : riemannChi s ≠ 0 := by
    rw [← riemannZetaSeries_G_eq]; exact riemannZetaSeries.G_ne_zero_of_im_ne_zero hs_im_ne
  have hinv_eq : (riemannChi s)⁻¹ =
      (Real.pi : ℂ) ^ (-(s - 1 / 2)) *
        (Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2)) := by
    rw [riemannChi_def, mul_inv, inv_div, ← Complex.cpow_neg, mul_comm]
  have hchi_inv : ‖(riemannChi s)⁻¹‖ =
      Real.pi ^ (1 / 2 - σ) *
        (‖Complex.Gamma z₁‖ * ‖Complex.Gamma z₂‖ *
          (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi)) := by
    rw [hinv_eq, gamma_half_div_reflection hs_im_ne, norm_mul, norm_mul, norm_mul, norm_div,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]; congr 1; simp [s, hs_re]
  have hsin_ge : Real.sinh (Real.pi * T₀ / 2) / Real.pi ≤
      ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi := by
    have h1 := abs_sinh_le_norm_sin (Real.pi * z₂.re) (Real.pi * z₂.im)
    have hsplit : (Real.pi : ℂ) * z₂ =
        ((Real.pi * z₂.re : ℝ) : ℂ) + ((Real.pi * z₂.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [← hsplit] at h1
    have hsinh_mono : Real.sinh (Real.pi * T₀ / 2) ≤ Real.sinh (Real.pi * z₂.im) :=
      sinh_le_sinh_of_le (by rw [show z₂.im = t / 2 by simp [z₂, hs_im]]; nlinarith [Real.pi_pos])
    exact div_le_div_of_nonneg_right (hsinh_mono.trans ((le_abs_self _).trans h1)) Real.pi_pos.le
  have hsin_pos : 0 < ‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi :=
    lt_of_lt_of_le (div_pos hsinh_pos Real.pi_pos) hsin_ge
  have hGamma1_pos : 0 < ‖Complex.Gamma z₁‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hGamma2_pos : 0 < ‖Complex.Gamma z₂‖ :=
    norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by linarith))
  have hlog_inv : Real.log ‖(riemannChi s)⁻¹‖ =
      (1 / 2 - σ) * Real.log Real.pi + Real.log ‖Complex.Gamma z₁‖ + Real.log ‖Complex.Gamma z₂‖ +
        Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) := by
    rw [hchi_inv, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hsin_pos.ne', Real.log_mul hGamma1_pos.ne' hGamma2_pos.ne',
      Real.log_rpow Real.pi_pos]; ring
  have hst1 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₁_re)).1
  have hst2 := (abs_le.mp (abs_log_norm_Gamma_sub_stirling_le_two hz₂_re)).1
  have him_arg1 : z₁.im * z₁.arg ≤ (T₁ / 2) * (Real.pi / 2) := by
    rw [show z₁.im = t / 2 by simp [z₁, hs_im]]
    exact (mul_le_mul_of_nonneg_left
      ((abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith))).2) (by linarith)).trans
      (by nlinarith [Real.pi_pos])
  have him_arg2 : z₂.im * z₂.arg ≤ (T₁ / 2) * (Real.pi / 2) := by
    rw [show z₂.im = t / 2 by simp [z₂, hs_im]]
    exact (mul_le_mul_of_nonneg_left
      ((abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr (by linarith))).2) (by linarith)).trans
      (by nlinarith [Real.pi_pos])
  have hz1_re_eq : z₁.re = σ / 2 := by simp [z₁, hs_re]
  have hz2_re_eq : z₂.re = (σ + 1) / 2 := by simp [z₂, hs_re]
  have hnorm1_ge : σ / 2 ≤ ‖z₁‖ := by
    rw [← hz1_re_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hnorm2_ge : σ / 2 ≤ ‖z₂‖ := by
    have h1 : (σ + 1) / 2 ≤ ‖z₂‖ := by
      rw [← hz2_re_eq]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
    linarith
  have hlog_σ2 : Real.log Real.pi + 2 ≤ Real.log (σ / 2) := by
    calc Real.log Real.pi + 2 = Real.log (Real.exp (Real.log Real.pi + 2)) := (Real.log_exp _).symm
      _ ≤ Real.log (σ / 2) := Real.log_le_log (Real.exp_pos _) (by linarith)
  have hlog1_mul : (σ / 2 - 1 / 2) * (Real.log Real.pi + 2) ≤
      (z₁.re - 1 / 2) * Real.log ‖z₁‖ := by
    rw [hz1_re_eq]
    exact mul_le_mul_of_nonneg_left
      (hlog_σ2.trans (Real.log_le_log (by linarith) hnorm1_ge)) (by linarith)
  have hlog2_mul : (σ / 2) * (Real.log Real.pi + 2) ≤ (z₂.re - 1 / 2) * Real.log ‖z₂‖ := by
    rw [show z₂.re - 1 / 2 = σ / 2 by rw [hz2_re_eq]; ring]
    exact mul_le_mul_of_nonneg_left
      (hlog_σ2.trans (Real.log_le_log (by linarith) hnorm2_ge)) (by linarith)
  have hlog_sin : Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) ≤
      Real.log (‖Complex.sin ((Real.pi : ℂ) * z₂)‖ / Real.pi) :=
    Real.log_le_log (div_pos hsinh_pos Real.pi_pos) hsin_ge
  have hlin_comb : (1 / 2 - σ) * Real.log Real.pi + (σ / 2 - 1 / 2) * (Real.log Real.pi + 2) +
      (σ / 2) * (Real.log Real.pi + 2) - z₁.re - z₂.re - (T₁ / 2) * (Real.pi / 2) -
      (T₁ / 2) * (Real.pi / 2) + Real.log (2 * Real.pi) / 2 + Real.log (2 * Real.pi) / 2 - 4 +
      Real.log (Real.sinh (Real.pi * T₀ / 2) / Real.pi) = σ - C_band := by
    rw [hz1_re_eq, hz2_re_eq]; dsimp [C_band]; ring
  have hlog_gt : Real.log 2 < Real.log ‖(riemannChi s)⁻¹‖ := by
    linarith [hlog_inv, hst1, hst2, him_arg1, him_arg2, hlog1_mul, hlog2_mul, hlog_sin,
      hlin_comb, hσ_C]
  have hinv_gt : 2 < ‖(riemannChi s)⁻¹‖ := by
    have hpos : 0 < ‖(riemannChi s)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hchi_ne)
    rw [← Real.exp_log two_pos, ← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hlog_gt
  rw [norm_inv] at hinv_gt
  calc ‖riemannChi s‖ = (‖riemannChi s‖⁻¹)⁻¹ := (inv_inv _).symm
    _ < 2⁻¹ := inv_strictAnti₀ two_pos hinv_gt
    _ = 1 / 2 := by norm_num

private lemma exists_sigma_bound_chi (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ∃ σ_b : ℝ, 2 ≤ σ_b ∧
      (∀ s : ℂ, T₀ ≤ s.im → σ_b ≤ s.re → ‖riemannChi s‖ < 1 / 2) ∧
      (∀ s : ℂ, T₀ ≤ s.im → s.re ≤ -σ_b → 2 < ‖riemannChi s‖) := by
  obtain ⟨t_G, ht_G, hdecay⟩ := riemannZetaSeries.exists_t0_for_G_decay
  obtain ⟨σ_G, _, hG⟩ := hdecay (1 / 2) 0 0 1 1 (by norm_num) one_pos one_pos
    (by simp [riemannZetaSeries_A])
  let T₁ : ℝ := max T₀ t_G
  obtain ⟨σ₁, _, hband⟩ := riemannChi_inv_norm_ge_two_on_band hT₀ (le_max_left T₀ t_G)
  let σ_b : ℝ := max 2 (max σ_G σ₁)
  have hright : ∀ s : ℂ, T₀ ≤ s.im → σ_b ≤ s.re → ‖riemannChi s‖ < 1 / 2 := by
    intro s hsim hsre
    have hsre_G : σ_G ≤ s.re := ((le_max_left _ _).trans (le_max_right _ _)).trans hsre
    have hsre_1 : σ₁ ≤ s.re := ((le_max_right _ _).trans (le_max_right _ _)).trans hsre
    rcases le_or_gt T₁ s.im with hhi | hlo
    · have ht_G_le : t_G ≤ |s.im| := ((le_max_right T₀ t_G).trans hhi).trans (le_abs_self _)
      rw [← riemannZetaSeries_G_eq]
      simpa using hG 1 le_rfl s (by simpa using hsre_G) ht_G_le
    · simpa [Complex.re_add_im] using hband s.re s.im hsre_1 hsim (by dsimp [T₁] at hlo ⊢; linarith)
  refine ⟨σ_b, le_max_left _ _, hright, fun s hsim hsre ↦ ?_⟩
  let w : ℂ := ((1 - s.re : ℝ) : ℂ) + (s.im : ℂ) * I
  have hchi_w : ‖riemannChi w‖ < 1 / 2 :=
    hright w (by rw [im_ofReal_add_mul_I]; exact hsim) (by rw [re_ofReal_add_mul_I]; linarith)
  have hchi_conj : riemannChi ((1 : ℂ) - s) = starRingEnd ℂ (riemannChi w) := by
    have hw_conj : starRingEnd ℂ w = (1 : ℂ) - s := by apply Complex.ext <;> simp [w]
    rw [← riemannZetaSeries_G_eq w, ← riemannZetaSeries_G_eq, ← hw_conj,
      riemannZetaSeries.G_conj]
  have hchi_1s : ‖riemannChi ((1 : ℂ) - s)‖ < 1 / 2 := by rwa [hchi_conj, Complex.norm_conj]
  have hprod : riemannChi s * riemannChi ((1 : ℂ) - s) = 1 := by
    rw [← riemannZetaSeries_G_eq, ← riemannZetaSeries_G_eq]
    simpa [riemannZetaSeries_δ] using riemannZetaSeries.G_mul_G_sub (lt_of_lt_of_le hT₀ hsim).ne'
  have hchi_1s_ne : riemannChi ((1 : ℂ) - s) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hprod; exact zero_ne_one hprod
  have hnorm_prod : ‖riemannChi s‖ * ‖riemannChi ((1 : ℂ) - s)‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  have h1s_pos : 0 < ‖riemannChi ((1 : ℂ) - s)‖ := norm_pos_iff.mpr hchi_1s_ne
  nlinarith

private lemma zeroCount_biUnion_finset_le {f : ℂ → ℂ} {U S : Set ℂ} {B : ℕ → Set ℂ} :
    ∀ n : ℕ,
      (∀ k < n, ((S ∩ B k) ∩
        Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) →
      (∀ z ∈ S, (MeromorphicOn.divisor f U z).toNat ≠ 0 → ∃ k < n, z ∈ B k) →
      TauCeti.zeroCount f U S ≤ ∑ k ∈ Finset.range n, TauCeti.zeroCount f U (S ∩ B k) := by
  intro n
  induction n generalizing S with
  | zero =>
    intro _ hcov
    simp only [Finset.range_zero, Finset.sum_empty, Nat.le_zero, TauCeti.zeroCount_def]
    refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦ ?_
    by_contra hnz; obtain ⟨k, hk, _⟩ := hcov z hz hnz; omega
  | succ n ih =>
    intro hfin hcov
    let g := fun z ↦ (MeromorphicOn.divisor f U z).toNat
    have hS_fin : (S ∩ Function.support g).Finite := by
      refine ((Finset.range (n + 1)).finite_toSet.biUnion fun k hk ↦
        hfin k (Finset.mem_range.mp hk)).subset ?_
      rintro z ⟨hzS, hzg⟩
      obtain ⟨k, hk, hzB⟩ := hcov z hzS hzg
      exact Set.mem_biUnion (Finset.mem_range.mpr hk) ⟨⟨hzS, hzB⟩, hzg⟩
    have hdiff_fin : ((S \ B n) ∩ Function.support g).Finite :=
      hS_fin.subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    have hBn_fin : ((S ∩ B n) ∩ Function.support g).Finite := hfin n (Nat.lt_succ_self n)
    have hsplit : S = (S \ B n) ∪ (S ∩ B n) := by
      ext z; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
    have hdisj : Disjoint (S \ B n) (S ∩ B n) :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ hz1.2 hz2.2
    have h_ih := ih (S := S \ B n)
      (fun k hk ↦ (hfin k (Nat.lt_succ_of_lt hk)).subset
        (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ Set.sdiff_subset)))
      (fun z hz hzg ↦ by
        obtain ⟨k, hk, hzB⟩ := hcov z hz.1 hzg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact ⟨k, hlt, hzB⟩
        · exact (hz.2 hzB).elim)
    have h_mono : ∑ k ∈ Finset.range n, TauCeti.zeroCount f U ((S \ B n) ∩ B k) ≤
        ∑ k ∈ Finset.range n, TauCeti.zeroCount f U (S ∩ B k) :=
      Finset.sum_le_sum fun k hk ↦ TauCeti.zeroCount_mono
        (Set.inter_subset_inter_left _ Set.sdiff_subset)
        (hfin k (by rw [Finset.mem_range] at hk; omega))
    conv_lhs => rw [hsplit, TauCeti.zeroCount_union hdisj hdiff_fin hBn_fin]
    rw [Finset.sum_range_succ]
    exact Nat.add_le_add_right (h_ih.trans h_mono) _

private lemma finite_zeros_zetaTilde_one_rect {σ T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    ({s ∈ Complex.Rectangle (((-σ : ℝ) : ℂ) + (T₁ : ℂ) * I) ((σ : ℂ) + (T₂ : ℂ) * I) |
      riemannZetaSeries.h 1 2 s = 0}).Finite := by
  obtain ⟨s₀, hs₀, hs₀_ne⟩ := riemannZetaSeries_h_one_two_nz
  refine riemannZetaSeries.finite_zeros_h_of_isCompact hs₀ hs₀_ne
    (isCompact_uIcc.reProdIm isCompact_uIcc) ?_
  intro s hs
  have him := hs.2
  rw [im_ofReal_add_mul_I, im_ofReal_add_mul_I, uIcc_of_le hT₁₂] at him
  exact lt_of_lt_of_le hT₁ him.1

private lemma zetaTilde_one_crit_zeroCount_lower_bound {T₀ T₁ C_G c_B T : ℝ}
    (hT₀ : 0 < T₀) (hCG_pos : 0 < C_G) (hT₁_T₀ : T₀ + 1 ≤ T₁) (hT₁_16 : 16 ≤ T₁)
    (h4T₁ : 4 * T₁ ≤ T) (hcB_T : |c_B| * (T - T₁) ≤ (1 / 4) * (T * Real.log T))
    (hCG_T : 2 * C_G + 4 * Real.pi ≤ (1 / 4) * (T * Real.log T))
    (hasymp : |riemannZetaSeries.argLiftG (1 / 2) T₁ - riemannZetaSeries.argLiftG (1 / 2) T -
      (2 * riemannZetaSeries.A * (T * Real.log T - T₁ * Real.log T₁) + c_B * (T - T₁))| ≤
      C_G * (|(1 / 2 : ℝ)| + 1)) :
    (1 / (8 * Real.pi)) * (T * Real.log T) ≤
      (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
        {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) := by
  have hT₁_pos : 0 < T₁ := by linarith
  have hT_pos : 0 < T := by linarith
  have hU : 0 < T - T₁ := by linarith
  rw [riemannZetaSeries_A] at hasymp
  have hCG_bd : C_G * (|(1 / 2 : ℝ)| + 1) ≤ 2 * C_G := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  have hcB_bd : -(|c_B| * (T - T₁)) ≤ c_B * (T - T₁) := by
    have h := neg_abs_le (c_B * (T - T₁)); rwa [abs_mul, abs_of_pos hU] at h
  have hT₁_le_T : T₁ * Real.log T₁ ≤ (1 / 4) * (T * Real.log T) := by
    have h1 : T₁ * Real.log T₁ ≤ T₁ * Real.log T :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hT₁_pos (by linarith)) hT₁_pos.le
    have h2 : T₁ * Real.log T ≤ (T / 4) * Real.log T :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))
    linarith
  have habs_sub := (abs_le.mp hasymp).1
  have hϑ_diff : (1 / 4) * (T * Real.log T) + 4 * Real.pi ≤
      |riemannZetaSeries.argLiftG (1 / 2) T - riemannZetaSeries.argLiftG (1 / 2) T₁| := by
    have hA_eq : 2 * (1 / 2 : ℝ) * (T * Real.log T - T₁ * Real.log T₁) =
        T * Real.log T - T₁ * Real.log T₁ := by ring
    rw [abs_sub_comm]
    exact (by linarith : (1 / 4) * (T * Real.log T) + 4 * Real.pi ≤
      riemannZetaSeries.argLiftG (1 / 2) T₁ - riemannZetaSeries.argLiftG (1 / 2) T).trans
      (le_abs_self _)
  have hcross := argLiftG_one_half_crossings (by linarith : 1 ≤ T₁) hU
  rw [show T₁ + (T - T₁) = T by ring] at hcross
  have hdiv_ge : (T * Real.log T) / (8 * Real.pi) + 2 ≤
      |riemannZetaSeries.argLiftG (1 / 2) T - riemannZetaSeries.argLiftG (1 / 2) T₁| /
        (2 * Real.pi) := by
    have heq : ((T * Real.log T) / (8 * Real.pi) + 2) * (2 * Real.pi) =
        (1 / 4) * (T * Real.log T) + 4 * Real.pi := by field_simp [Real.pi_ne_zero]; ring
    exact (le_div_iff₀ (by positivity [Real.pi_pos])).mpr (by linarith)
  have hfloor_lt := Nat.sub_one_lt_floor
    (|riemannZetaSeries.argLiftG (1 / 2) T - riemannZetaSeries.argLiftG (1 / 2) T₁| /
      (2 * Real.pi))
  have hcross_real : (Nat.floor (|riemannZetaSeries.argLiftG (1 / 2) T -
        riemannZetaSeries.argLiftG (1 / 2) T₁| / (2 * Real.pi)) : ℝ) ≤
      (riemannZetaSeries.aValueCriticalCount 1 2 T₁ (T - T₁) : ℝ) + 1 := by exact_mod_cast hcross
  have hmono_crit : riemannZetaSeries.aValueCriticalCount 1 2 T₁ (T - T₁) ≤
      TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
        {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} := by
    rw [GeneralDirichletSeries.aValueCriticalCount_def, riemannZetaSeries_δ]
    have hfun_eq : riemannZetaSeries.h 1 2 = fun s ↦ zetaTilde 1 s - 2 :=
      funext fun s ↦ (zetaTilde_one_sub_two_eq s).symm
    rw [hfun_eq]
    have hfin_Kc := finite_zeros_zetaTilde_one_rect (σ := 1) hT₀ (by linarith : T₀ ≤ T)
    have hfin_S : ({s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} ∩ Function.support
        (fun z ↦ (MeromorphicOn.divisor (fun s ↦ zetaTilde 1 s - 2)
          {w : ℂ | 0 < w.im} z).toNat)).Finite := by
      refine hfin_Kc.subset fun z ⟨⟨hzre, hz1, hz2⟩, hzS⟩ ↦ ?_
      rw [← hfun_eq] at hzS
      refine ⟨⟨?_, ?_⟩, eq_zero_of_divisor_toNat_ne_zero_one (lt_trans hT₀ hz1) hzS⟩
      · simp [hzre]; norm_num
      · simpa [uIcc_of_le (by linarith : T₀ ≤ T)] using And.intro hz1.le hz2.le
    exact TauCeti.zeroCount_mono (fun s ⟨hre, h1, h2⟩ ↦ ⟨hre, by linarith, by linarith⟩) hfin_S
  have hmono_real : (riemannZetaSeries.aValueCriticalCount 1 2 T₁ (T - T₁) : ℝ) ≤
      (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
        {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) := by exact_mod_cast hmono_crit
  linarith [show (T * Real.log T) / (8 * Real.pi) = (1 / (8 * Real.pi)) * (T * Real.log T) by
    ring]

private lemma zetaTilde_one_disk_zeroCount_le {T₀ σ_b t₀_G C₀ y T : ℝ} {S : Set ℂ}
    (_hT₀ : 0 < T₀) (hσ_b : 2 ≤ σ_b) (_ht₀_G : 1 ≤ t₀_G) (hC₀ : 0 < C₀)
    (hG_bd : ∀ w : ℂ, t₀_G ≤ |w.im| → 2 * |w.re| ≤ |w.im| →
      ‖riemannZetaSeries.G w‖ ≤
        Real.exp (C₀ * (|w.re| + 1)) *
          |w.im| ^ (riemannZetaSeries.A * (2 * |w.re| + |riemannZetaSeries.δ|)))
    (hchi_left : ∀ s : ℂ, T₀ ≤ s.im → s.re ≤ -σ_b → 2 < ‖riemannChi s‖)
    (hy_lo : max (T₀ + 4 * σ_b + 2) (max (t₀_G + 4 * σ_b + 2) (16 * σ_b + 8)) ≤ y)
    (hy_hi : y ≤ T) (hT_big : 4 * σ_b + 2 ≤ T) (_hT4 : 4 ≤ T)
    (hS : S ⊆ Metric.closedBall (((-σ_b : ℝ) : ℂ) + (y : ℂ) * I) (2 * σ_b + 1)) :
    (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S : ℝ) ≤
      ((Real.log (Real.exp (C₀ * (5 * σ_b + 3)) + 1) +
        (1 / 2 : ℝ) * (10 * σ_b + 5) * Real.log 2 +
        (1 / 2 : ℝ) * (10 * σ_b + 5)) / Real.log 2) * Real.log T := by
  let r : ℝ := 2 * σ_b + 1
  let R : ℝ := 2 * r
  let c : ℂ := ((-σ_b : ℝ) : ℂ) + (y : ℂ) * I
  let K_exp : ℝ := Real.exp (C₀ * (5 * σ_b + 3)) + 1
  let E_exp : ℝ := (1 / 2 : ℝ) * (10 * σ_b + 5)
  let M : ℝ := K_exp * (2 * T) ^ E_exp
  have hr_pos : 0 < r := by positivity
  have hrR : r < R := by dsimp [R]; linarith
  have hK1 : 1 ≤ K_exp := by linarith [Real.exp_pos (C₀ * (5 * σ_b + 3))]
  have h2T1 : 1 ≤ 2 * T := by linarith
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hK1 (Real.one_le_rpow h2T1 (by positivity))
  have hc_re : c.re = -σ_b := re_ofReal_add_mul_I _ _
  have hc_im : c.im = y := im_ofReal_add_mul_I _ _
  have hy_T₀ : T₀ + 4 * σ_b + 2 ≤ y := (le_max_left _ _).trans hy_lo
  have hy_tG : t₀_G + 4 * σ_b + 2 ≤ y := ((le_max_left _ _).trans (le_max_right _ _)).trans hy_lo
  have hy_16 : 16 * σ_b + 8 ≤ y := ((le_max_right _ _).trans (le_max_right _ _)).trans hy_lo
  have hf_an : AnalyticOnNhd ℂ (riemannZetaSeries.h 1 2) (Metric.closedBall c R) := by
    intro z hz
    have hdist : |z.im - y| ≤ R := by
      rw [← hc_im]
      exact (Complex.abs_im_le_norm (z - c)).trans
        (by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz)
    exact riemannZetaSeries.analyticOnNhd_h_upperHalfPlane 1 2 z
      (by change 0 < z.im; dsimp [R, r] at hdist; linarith [(abs_le.mp hdist).1])
  have hfc_ge1 : 1 ≤ ‖riemannZetaSeries.h 1 2 c‖ := by
    rw [riemannZetaSeries_h_one_two_eq]
    have h2 := hchi_left c (by rw [hc_im]; linarith) (by rw [hc_re])
    have htri := norm_add_le (riemannChi c - 1) 1
    simp only [sub_add_cancel, norm_one] at htri; linarith
  have hfc_ne : riemannZetaSeries.h 1 2 c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hbound : ∀ z ∈ Metric.sphere c R, ‖riemannZetaSeries.h 1 2 z‖ ≤ M := by
    intro z hz
    have hdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have hre_bd : |z.re| ≤ 5 * σ_b + 2 := by
      have h1 : |z.re - (-σ_b)| ≤ R := by
        rw [← hc_re]; exact (Complex.abs_re_le_norm _).trans hdist.le
      rw [abs_le] at h1 ⊢; dsimp [R, r] at h1; constructor <;> linarith
    have him_bd : |z.im - y| ≤ R := by
      rw [← hc_im]; exact (Complex.abs_im_le_norm _).trans hdist.le
    have hzim_lo : 12 * σ_b + 6 ≤ z.im := by
      dsimp [R, r] at him_bd; linarith [(abs_le.mp him_bd).1]
    have hztG : t₀_G ≤ |z.im| :=
      (by dsimp [R, r] at him_bd; linarith [(abs_le.mp him_bd).1] : t₀_G ≤ z.im).trans
        (le_abs_self _)
    have hz_2re : 2 * |z.re| ≤ |z.im| := (by linarith : 2 * |z.re| ≤ 10 * σ_b + 4).trans
      (by linarith [le_abs_self z.im])
    have hzim_hi : |z.im| ≤ 2 * T := by
      rw [abs_of_nonneg (by linarith)]; dsimp [R, r] at him_bd; linarith [(abs_le.mp him_bd).2]
    have hG_z := hG_bd z hztG hz_2re
    rw [riemannZetaSeries_G_eq, riemannZetaSeries_A, riemannZetaSeries_δ, abs_one] at hG_z
    have hexp_le : Real.exp (C₀ * (|z.re| + 1)) ≤ Real.exp (C₀ * (5 * σ_b + 3)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hC₀.le)
    have hpow_le : |z.im| ^ ((1 / 2 : ℝ) * (2 * |z.re| + 1)) ≤ (2 * T) ^ E_exp :=
      (Real.rpow_le_rpow (abs_nonneg _) hzim_hi (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le h2T1 (by dsimp [E_exp]; linarith))
    have h1_le_2T : 1 ≤ (2 * T) ^ E_exp := Real.one_le_rpow h2T1 (by positivity)
    rw [riemannZetaSeries_h_one_two_eq]
    calc ‖riemannChi z - 1‖ ≤ ‖riemannChi z‖ + 1 := by simpa using norm_sub_le (riemannChi z) 1
      _ ≤ Real.exp (C₀ * (5 * σ_b + 3)) * (2 * T) ^ E_exp + 1 * (2 * T) ^ E_exp :=
          add_le_add (hG_z.trans (mul_le_mul hexp_le hpow_le (by positivity) (by positivity)))
            (by linarith)
      _ = M := by dsimp [M, K_exp]; ring
  have hjensen := hf_an.zeroCount_le hr_pos hrR hM1 hfc_ne hbound {s : ℂ | 0 < s.im} hS
  have hdiv_eq : R / r = 2 := by dsimp [R]; rw [mul_div_cancel_right₀ _ hr_pos.ne']
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogM_div : Real.log (M / ‖riemannZetaSeries.h 1 2 c‖) ≤ Real.log M :=
    Real.log_le_log (div_pos (by linarith) (by linarith)) (div_le_self (by linarith) hfc_ge1)
  have hlogM_eq : Real.log M = Real.log K_exp + E_exp * Real.log 2 + E_exp * Real.log T := by
    dsimp [M]
    rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith), Real.log_mul two_ne_zero (by linarith)]; ring
  have hM_le : Real.log M ≤ (Real.log K_exp + E_exp * Real.log 2 + E_exp) * Real.log T := by
    have hK_nn : 0 ≤ Real.log K_exp + E_exp * Real.log 2 :=
      add_nonneg (Real.log_nonneg hK1) (by positivity)
    rw [hlogM_eq]
    linarith [le_mul_of_one_le_right hK_nn hlogT_ge1]
  rw [hdiv_eq] at hjensen
  refine hjensen.trans ((div_le_div_of_nonneg_right (hlogM_div.trans hM_le) hlog2.le).trans_eq ?_)
  dsimp [K_exp, E_exp]; ring

private lemma errata_N_eq_one_part_c (T₀ : ℝ) (hT₀ : 0 < T₀) :
    ¬ Tendsto (fun T : ℝ ↦
        (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
          {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) /
        (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
          {s : ℂ | T₀ < s.im ∧ s.im < T} : ℝ))
      atTop (𝓝 0) := by
  obtain ⟨σ_b, hσ_b, hchi_right, hchi_left⟩ := exists_sigma_bound_chi T₀ hT₀
  obtain ⟨t₀_G, C₀, ht₀_G, hC₀, hG_bd⟩ := riemannZetaSeries.exists_norm_G_le_of_im_ge
  obtain ⟨t₀_A, C_G, ht₀_A, hC_G, hG_asymp⟩ :=
    riemannZetaSeries.exists_abs_argLiftG_sub_asymptotic_le
  let T₁ : ℝ :=
    max (T₀ + 4 * σ_b + 2) (max (t₀_G + 4 * σ_b + 2) (max (16 * σ_b + 8) (max t₀_A 16)))
  have hT₁_T₀_rad : T₀ + 4 * σ_b + 2 ≤ T₁ := le_max_left _ _
  have hT₁_T₀ : T₀ + 1 ≤ T₁ := by linarith
  have hT₁_tG : t₀_G + 4 * σ_b + 2 ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hT₁_16σ : 16 * σ_b + 8 ≤ T₁ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₁_tA : t₀_A ≤ T₁ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hT₁_16 : 16 ≤ T₁ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hT₁_pos : 0 < T₁ := by linarith
  have hstrip_zero : ∀ s : ℂ, T₀ ≤ s.im → riemannZetaSeries.h 1 2 s = 0 → |s.re| < σ_b := by
    intro s hsim hs0
    rw [riemannZetaSeries_h_one_two_eq, sub_eq_zero] at hs0
    by_contra hnot; rw [not_lt] at hnot
    rcases le_abs.mp hnot with hge | hle
    · have := hchi_right s hsim hge; rw [hs0, norm_one] at this; linarith
    · have := hchi_left s hsim (by linarith); rw [hs0, norm_one] at this; linarith
  let K₀ := Complex.Rectangle (((-σ_b : ℝ) : ℂ) + (T₀ : ℂ) * I) ((σ_b : ℂ) + (T₁ : ℂ) * I)
  let M₀ : ℕ := TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} K₀
  let C_disk : ℝ :=
    (Real.log (Real.exp (C₀ * (5 * σ_b + 3)) + 1) +
      (1 / 2 : ℝ) * (10 * σ_b + 5) * Real.log 2 + (1 / 2 : ℝ) * (10 * σ_b + 5)) / Real.log 2
  have hC_disk_pos : 0 < C_disk := by
    have hlog2 := Real.log_pos one_lt_two
    have hK := Real.log_nonneg (by linarith [Real.exp_pos (C₀ * (5 * σ_b + 3))] :
      1 ≤ Real.exp (C₀ * (5 * σ_b + 3)) + 1)
    positivity
  let C_den : ℝ := (M₀ : ℝ) + C_disk
  have hC_den_pos : 0 < C_den := by positivity
  let ε : ℝ := 1 / (32 * Real.pi * C_den)
  have hε : 0 < ε := by positivity [Real.pi_pos]
  intro htend
  obtain ⟨T_lim, hT_lim⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let c_B : ℝ := 2 * riemannZetaSeries.B - 2 * Real.log riemannZetaSeries.lamFactor
  let E_T : ℝ := 4 * |c_B| + 8 * C_G + 16 * Real.pi + 4 * Real.log 2 +
    4 * T₁ + 4 * (T₁ + 1) * Real.log (T₁ + 1)
  let T : ℝ := max (max T_lim (4 * T₁)) (max (Real.exp E_T) 16)
  have hT_lim_le : T_lim ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT_4T₁ : 4 * T₁ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT_exp : Real.exp E_T ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT_16 : 16 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hT_pos : 0 < T := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogT_ge : E_T ≤ Real.log T := by
    calc E_T = Real.log (Real.exp E_T) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) hT_exp
  have hlogT_ge2 : Real.log 2 ≤ Real.log T := Real.log_le_log two_pos (by linarith)
  have hlogT_ge1 : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogT1_nn : 0 ≤ Real.log (T₁ + 1) := Real.log_nonneg (by linarith)
  have hcB_T : |c_B| * (T - T₁) ≤ (1 / 4) * (T * Real.log T) := by
    have h1 : |c_B| * (T - T₁) ≤ |c_B| * T := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h2 : 4 * |c_B| ≤ Real.log T := by
      have : 0 ≤ 8 * C_G + 16 * Real.pi + 4 * Real.log 2 + 4 * T₁ +
          4 * (T₁ + 1) * Real.log (T₁ + 1) := by positivity [Real.pi_pos]
      dsimp [E_T] at hlogT_ge; linarith
    nlinarith
  have hCG_T : 2 * C_G + 4 * Real.pi ≤ (1 / 4) * (T * Real.log T) := by
    have h1 : 8 * C_G + 16 * Real.pi ≤ Real.log T := by
      have : 0 ≤ 4 * |c_B| + 4 * Real.log 2 + 4 * T₁ +
          4 * (T₁ + 1) * Real.log (T₁ + 1) := by positivity
      dsimp [E_T] at hlogT_ge; linarith
    have h2 : Real.log T ≤ T * Real.log T :=
      le_mul_of_one_le_left (hlog2.le.trans hlogT_ge2) (by linarith)
    linarith
  have hasymp_crit := hG_asymp (1 / 2) T₁ (T - T₁) hT₁_tA (by norm_num; linarith) (by linarith)
  rw [show T₁ + (T - T₁) = T by ring] at hasymp_crit
  have hnum_ge := zetaTilde_one_crit_zeroCount_lower_bound hT₀ hC_G hT₁_T₀ hT₁_16 hT_4T₁ hcB_T
    hCG_T hasymp_crit
  have hfun_eq : (fun s ↦ zetaTilde 1 s - 2) = riemannZetaSeries.h 1 2 :=
    funext fun s ↦ zetaTilde_one_sub_two_eq s
  let S : Set ℂ := {s : ℂ | T₀ < s.im ∧ s.im < T}
  let S₁ : Set ℂ := {s : ℂ | T₀ < s.im ∧ s.im ≤ T₁}
  let S₂ : Set ℂ := {s : ℂ | T₁ < s.im ∧ s.im < T}
  let r : ℝ := 2 * σ_b + 1
  let B : ℕ → Set ℂ := fun k ↦ Metric.closedBall (((-σ_b : ℝ) : ℂ) + ((T₁ + k : ℝ) : ℂ) * I) r
  let N_d : ℕ := Nat.floor (T - T₁) + 1
  have hS_fin_all : (S ∩ Function.support (fun z ↦ (MeromorphicOn.divisor
      (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} z).toNat)).Finite := by
    refine (finite_zeros_zetaTilde_one_rect (σ := σ_b) hT₀ (by linarith : T₀ ≤ T)).subset
      fun z ⟨⟨hz1, hz2⟩, hzS⟩ ↦ ?_
    have hzero := eq_zero_of_divisor_toNat_ne_zero_one (lt_trans hT₀ hz1) hzS
    have hre := hstrip_zero z hz1.le hzero
    exact ⟨⟨by simp [uIcc_of_le (by linarith : -σ_b ≤ σ_b), (abs_lt.mp hre).1.le,
        (abs_lt.mp hre).2.le],
      by simp [uIcc_of_le (by linarith : T₀ ≤ T), hz1.le, hz2.le]⟩, hzero⟩
  have hS₁_fin : (S₁ ∩ Function.support (fun z ↦ (MeromorphicOn.divisor
      (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} z).toNat)).Finite :=
    hS_fin_all.subset (Set.inter_subset_inter_left _ fun s ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩)
  have hS₂_fin : (S₂ ∩ Function.support (fun z ↦ (MeromorphicOn.divisor
      (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} z).toNat)).Finite :=
    hS_fin_all.subset (Set.inter_subset_inter_left _ fun s ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩)
  have hK₀_fin : (K₀ ∩ Function.support (fun z ↦ (MeromorphicOn.divisor
      (riemannZetaSeries.h 1 2) {w : ℂ | 0 < w.im} z).toNat)).Finite := by
    refine (finite_zeros_zetaTilde_one_rect (σ := σ_b) hT₀ (by linarith : T₀ ≤ T₁)).subset
      fun z ⟨hzK, hzS⟩ ↦ ⟨hzK, ?_⟩
    have him := hzK.2
    rw [im_ofReal_add_mul_I, im_ofReal_add_mul_I, uIcc_of_le (by linarith : T₀ ≤ T₁)] at him
    exact eq_zero_of_divisor_toNat_ne_zero_one (lt_of_lt_of_le hT₀ him.1) hzS
  have hS₁_le_M₀ : TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₁ ≤ M₀ := by
    have hcongr : TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₁ =
        TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} (S₁ ∩ K₀) := by
      rw [TauCeti.zeroCount_def, TauCeti.zeroCount_def, finsum_mem_def, finsum_mem_def]
      congr 1; ext z
      by_cases hzS : z ∈ S₁
      · by_cases hg0 : (MeromorphicOn.divisor (riemannZetaSeries.h 1 2)
            {w : ℂ | 0 < w.im} z).toNat = 0
        · by_cases hzK : z ∈ K₀ <;> simp [Set.indicator, hzS, hzK, hg0]
        · have hre := hstrip_zero z hzS.1.le
            (eq_zero_of_divisor_toNat_ne_zero_one (lt_trans hT₀ hzS.1) hg0)
          have hzK : z ∈ K₀ := ⟨by simp [uIcc_of_le (by linarith : -σ_b ≤ σ_b),
            (abs_lt.mp hre).1.le, (abs_lt.mp hre).2.le],
            by simp [uIcc_of_le (by linarith : T₀ ≤ T₁), hzS.1.le, hzS.2]⟩
          simp [hzS, hzK]
      · simp [hzS]
    rw [hcongr]; exact TauCeti.zeroCount_mono Set.inter_subset_right hK₀_fin
  have hS₂_le_sum : TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₂ ≤
      ∑ k ∈ Finset.range N_d,
        TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} (S₂ ∩ B k) := by
    refine zeroCount_biUnion_finset_le N_d
      (fun k _ ↦ hS₂_fin.subset (Set.inter_subset_inter_left _ Set.inter_subset_left)) ?_
    intro z hz hnz
    have hre := hstrip_zero z (by linarith [hz.1])
      (eq_zero_of_divisor_toNat_ne_zero_one (lt_trans hT₁_pos hz.1) hnz)
    refine ⟨Nat.floor (z.im - T₁), Nat.lt_succ_of_le (Nat.floor_mono (by linarith [hz.2])), ?_⟩
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hfl_le : (Nat.floor (z.im - T₁) : ℝ) ≤ z.im - T₁ := Nat.floor_le (by linarith [hz.1])
    have hfl_lt : z.im - T₁ < (Nat.floor (z.im - T₁) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hre_sub : (z - (((-σ_b : ℝ) : ℂ) + ((T₁ + Nat.floor (z.im - T₁) : ℝ) : ℂ) * I)).re =
        z.re + σ_b := by simp
    have him_sub : (z - (((-σ_b : ℝ) : ℂ) + ((T₁ + Nat.floor (z.im - T₁) : ℝ) : ℂ) * I)).im =
        z.im - (T₁ + Nat.floor (z.im - T₁)) := by simp
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre_sub, him_sub, abs_of_nonneg (by linarith [(abs_lt.mp hre).1]),
      abs_of_nonneg (by linarith)]
    dsimp [r]; linarith [(abs_lt.mp hre).2]
  have hdisk_le : ∀ k < N_d,
      (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} (S₂ ∩ B k) : ℝ) ≤
        C_disk * Real.log T := by
    intro k hk
    have hk_le : (k : ℝ) ≤ T - T₁ :=
      (by exact_mod_cast Nat.le_of_lt_succ hk : (k : ℝ) ≤ (Nat.floor (T - T₁) : ℝ)).trans
        (Nat.floor_le (by linarith))
    have h_lo : max (T₀ + 4 * σ_b + 2) (max (t₀_G + 4 * σ_b + 2) (16 * σ_b + 8)) ≤ T₁ :=
      max_le hT₁_T₀_rad (max_le hT₁_tG hT₁_16σ)
    exact zetaTilde_one_disk_zeroCount_le hT₀ hσ_b ht₀_G hC₀ hG_bd hchi_left
      (h_lo.trans (le_add_of_nonneg_right (Nat.cast_nonneg k))) (by linarith) (by linarith)
      (by linarith) Set.inter_subset_right
  have hsum_le : (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₂ : ℝ) ≤
      C_disk * (T * Real.log T) := by
    have h1 : (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₂ : ℝ) ≤
        ∑ k ∈ Finset.range N_d,
          (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} (S₂ ∩ B k) : ℝ) := by
      exact_mod_cast hS₂_le_sum
    have h2 : ∑ k ∈ Finset.range N_d,
        (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} (S₂ ∩ B k) : ℝ) ≤
        (N_d : ℝ) * (C_disk * Real.log T) :=
      (Finset.sum_le_sum fun k hk ↦ hdisk_le k (Finset.mem_range.mp hk)).trans_eq (by simp)
    have hNd_le : (N_d : ℝ) ≤ T := by
      have hfl := Nat.floor_le (by linarith : 0 ≤ T - T₁); dsimp [N_d]; push_cast; linarith
    calc (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₂ : ℝ)
        ≤ (N_d : ℝ) * (C_disk * Real.log T) := h1.trans h2
      _ ≤ T * (C_disk * Real.log T) :=
          mul_le_mul_of_nonneg_right hNd_le
            (mul_nonneg hC_disk_pos.le (le_trans zero_le_one hlogT_ge1))
      _ = C_disk * (T * Real.log T) := by ring
  have hS_split : S = S₁ ∪ S₂ := by
    ext s; constructor
    · rintro ⟨h1, h2⟩; rcases le_or_gt s.im T₁ with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> refine ⟨by linarith, by linarith⟩
  have hS_disj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hTL_ge1 : 1 ≤ T * Real.log T := one_le_mul_of_one_le_of_one_le (by linarith) hlogT_ge1
  have hden_le : (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
      S : ℝ) ≤ C_den * (T * Real.log T) := by
    rw [hfun_eq, hS_split, TauCeti.zeroCount_union hS_disj hS₁_fin hS₂_fin]
    have hM0_mul : (M₀ : ℝ) ≤ (M₀ : ℝ) * (T * Real.log T) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) hTL_ge1
    have hS1_real : (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₁ : ℝ) ≤
        (M₀ : ℝ) := by exact_mod_cast hS₁_le_M₀
    push_cast
    calc (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₁ : ℝ) +
          (TauCeti.zeroCount (riemannZetaSeries.h 1 2) {s : ℂ | 0 < s.im} S₂ : ℝ)
        ≤ (M₀ : ℝ) + C_disk * (T * Real.log T) := add_le_add hS1_real hsum_le
      _ ≤ (M₀ : ℝ) * (T * Real.log T) + C_disk * (T * Real.log T) := by linarith
      _ = C_den * (T * Real.log T) := by dsimp [C_den]; ring
  have hlogT_ne : Real.log T ≠ 0 := (lt_of_lt_of_le zero_lt_one hlogT_ge1).ne'
  have hnum_pos : 0 < (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
      {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) :=
    lt_of_lt_of_le (by positivity [Real.pi_pos]) hnum_ge
  have hnum_le_den : TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
      {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} ≤
      TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im} S := by
    rw [hfun_eq]; exact TauCeti.zeroCount_mono (fun s ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩) hS_fin_all
  have hden_pos : 0 < (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
      S : ℝ) := lt_of_lt_of_le hnum_pos (by exact_mod_cast hnum_le_den)
  have h1 : ((1 / (8 * Real.pi)) * (T * Real.log T)) / (C_den * (T * Real.log T)) ≤
      (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
        {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) /
      (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im} S : ℝ) :=
    div_le_div₀ (by positivity [Real.pi_pos]) hnum_ge hden_pos hden_le
  have h2 : ((1 / (8 * Real.pi)) * (T * Real.log T)) / (C_den * (T * Real.log T)) = 4 * ε := by
    dsimp [ε]; field_simp [Real.pi_ne_zero, hC_den_pos.ne', hT_pos.ne', hlogT_ne]; ring
  have hdist := hT_lim T hT_lim_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnum_pos.le hden_pos.le)] at hdist
  linarith

/-- Counterexamples demonstrating the standing $N \ge 2$ requirement on `riemannZetaSeries`
($\tilde{Z}_N(s)$) for Theorems 1.7, 1.6, and 1.2: at $N = 1$,
(a) $(\tilde{Z}_1(s) - 1) 2^s$ leaves the disk $D(1, 1/2)$ on arbitrarily far right vertical
lines;
(b) $N_{2,0}(T, U) > 0 = C U \log 1$ on critical-line segments; and
(c) $N_{2,0}(T_0, T) / N_2(T_0, T)$ does not tend to $0$ as $T \to \infty$. -/
theorem errata_N_eq_one_counterexample :
    (∀ T₀ σ_a γ : ℝ, 0 < T₀ → 0 < σ_a → 0 < γ →
      ∃ s : ℂ, T₀ ≤ s.im ∧ σ_a * (1 : ℝ) ^ γ ≤ s.re ∧
        (zetaTilde 1 s - 1) * (2 : ℂ) ^ s ∉ Metric.ball (1 : ℂ) (1 / 2)) ∧
    (∀ T₀ U₀ ν C : ℝ, 0 < T₀ → 0 < U₀ → 0 < ν → 0 < C →
      ∃ T U : ℝ, T₀ ≤ T ∧ U₀ * (1 : ℝ) ^ ν ≤ U ∧
        C * (U * Real.log (1 : ℝ)) <
          (riemannZetaSeries.aValueCriticalCount 1 2 T U : ℝ)) ∧
    (∀ T₀ : ℝ, 0 < T₀ →
      ¬ Tendsto (fun T : ℝ ↦
          (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
            {s : ℂ | s.re = 1 / 2 ∧ T₀ < s.im ∧ s.im < T} : ℝ) /
          (TauCeti.zeroCount (fun s ↦ zetaTilde 1 s - 2) {s : ℂ | 0 < s.im}
            {s : ℂ | T₀ < s.im ∧ s.im < T} : ℝ))
        atTop (𝓝 0)) :=
  ⟨errata_N_eq_one_part_a, errata_N_eq_one_part_b, errata_N_eq_one_part_c⟩

end Papers.arxiv_2411_08364
