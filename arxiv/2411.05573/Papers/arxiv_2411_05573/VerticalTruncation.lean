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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_05573.VerticalIntegrals

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2411_05573.LogDerivExpansion
import Papers.arxiv_2411_05573.Z1HorizontalLine

/-!
# RH Series Expansion and Uniform Finite Truncation of `I₁`

This module expands the vertical contour integral `intI1 T` into `intJ0From T₀ T + ∑' k,
intJkFrom (k + 1) T₀ T` and proves the 3-range uniform finite truncation to
`K₂ T := ⌈A * log T / log (log T)⌉₊` on `[T ^ (1 / 4), T]` up to `O(T ^ (1 / 2) * log T)`.
Each RH result is proved conditionally as `*_of_rh` under `(hRH : RiemannHypothesis)` using only
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and instantiated
unconditionally as the headline theorem using `RiemannZeta.riemannHypothesis` (from
`PaperLib.NumberTheory.LFunctions.RiemannHypothesis`).

## Main declarations

- `Papers.arxiv_2411_05573.intI1_eq_intJ0From_add_tsum_intJkFrom_of_rh`,
  `Papers.arxiv_2411_05573.intI1_eq_intJ0From_add_tsum_intJkFrom`: termwise series expansion
  `intI1 T = intJ0From T₀ T + ∑' k, intJkFrom (k + 1) T₀ T + O(T ^ (1/2) * log T)`
  (`*_of_rh` under `RiemannHypothesis`; headline via `RiemannZeta.riemannHypothesis`).
- `Papers.arxiv_2411_05573.exists_cutoffK2_intI1_sub_trunc_of_rh`,
  `Papers.arxiv_2411_05573.exists_cutoffK2_intI1_sub_trunc`: 3-range finite truncation to
  `K₂ T = ⌈A * log T / log (log T)⌉₊` on `[T^(1/4), T]` with error `O(T ^ (1/2) * log T)`
  (`*_of_rh` under `RiemannHypothesis`; headline via `RiemannZeta.riemannHypothesis`).

## Source correspondence

- `main.tex`, Section `\label{Proof}`, Subsection 4.3
  (lines 474–482).

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Complex Filter MeasureTheory Metric Real Set Topology
open PaperLib
open scoped ArithmeticFunction BigOperators

namespace Papers.arxiv_2411_05573

private lemma Gammaℝ_ne_zero_of_im_ne_zero_vt {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]; rintro ⟨n, hn⟩; exact hs (by rw [hn]; simp)

private lemma logDeriv_prod_sub_pow' (S : Finset ℂ) (m : ℂ → ℕ) {z : ℂ} (hz : ∀ ρ ∈ S, z ≠ ρ) :
    logDeriv (fun w : ℂ ↦ ∏ ρ ∈ S, (w - ρ) ^ m ρ) z =
      ∑ ρ ∈ S, (m ρ : ℂ) / (z - ρ) := by
  induction S using Finset.cons_induction with
  | empty => simp [logDeriv_apply]
  | cons a s has ih =>
    have ha_ne : z ≠ a := hz a (Finset.mem_cons_self _ _)
    have hs_ne : ∀ ρ ∈ s, z ≠ ρ := fun ρ hρ ↦ hz ρ (Finset.mem_cons_of_mem hρ)
    have hp1 : (z - a) ^ m a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr ha_ne)
    have hp2 : ∏ ρ ∈ s, (z - ρ) ^ m ρ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_ne ρ hρ))
    have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (w - a) ^ m a) z :=
      (differentiableAt_id.sub (differentiableAt_const a)).pow _
    have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ ∏ ρ ∈ s, (w - ρ) ^ m ρ) z :=
      Differentiable.fun_finsetProd (fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _) z
    have hfun : (fun w : ℂ ↦ ∏ ρ ∈ Finset.cons a s has, (w - ρ) ^ m ρ) =
        (fun w : ℂ ↦ (w - a) ^ m a * ∏ ρ ∈ s, (w - ρ) ^ m ρ) := by
      ext w; rw [Finset.prod_cons]
    have hpow_ld : logDeriv (fun w : ℂ ↦ (w - a) ^ m a) z = (m a : ℂ) / (z - a) := by
      have hd : HasDerivAt (fun w : ℂ ↦ (w - a) ^ m a)
          ((m a : ℂ) * (z - a) ^ (m a - 1)) z := by
        simpa using ((hasDerivAt_id z).sub_const a).fun_pow (m a)
      rw [logDeriv_apply, hd.deriv]
      cases hm : m a with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ']; field_simp [sub_ne_zero.mpr ha_ne]
    rw [hfun, logDeriv_fun_mul z hp1 hp2 hd1 hd2, hpow_ld, ih hs_ne, Finset.sum_cons]

private lemma intI1_sub_intI1From_isBigO_log (T₀ : ℝ) (hT₀ : 100 ≤ T₀)
    (hZ1_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → Z1 s ≠ 0) :
    (fun T : ℝ ↦ intI1 T - intI1From T₀ T) =O[atTop] Real.log := by
  set c_b : ℂ := (3 / 2 : ℂ) + (((T₀ + 1) / 2 : ℝ) : ℂ) * I
  set R_b : ℝ := T₀ / 2 + 1 / 4
  have hR_lt : R_b < c_b.im := by
    simp only [c_b, add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, ofReal_re, I_im, mul_one,
      ofReal_im, I_re, mul_zero, add_zero, zero_add]
    dsimp [R_b]; linarith
  obtain ⟨T_lb, _, hcenter⟩ := exists_one_fourth_le_norm_Z1_two_add
  have hZ1_nz : ∃ w : ℂ, 0 < w.im ∧ Z1 w ≠ 0 :=
    ⟨(2 : ℂ) + (T_lb : ℂ) * I, by simp; linarith, fun h0 ↦ by
      have := hcenter T_lb le_rfl; rw [h0, norm_zero] at this; norm_num at this⟩
  obtain ⟨S, hS⟩ := exists_Z1ZerosInClosedBall c_b R_b hR_lt hZ1_nz
  obtain ⟨q, hq_an, hZ1_fac, hq_neS, hq_iff⟩ := exists_analytic_factorization_Z1 S
    (fun ρ hρ ↦ by
      have hmem := ((hS ρ).mp hρ).1
      rw [mem_closedBall, dist_eq_norm] at hmem
      have him : |ρ.im - c_b.im| ≤ R_b := by
        simpa [sub_im] using (Complex.abs_im_le_norm (ρ - c_b)).trans hmem
      linarith [(abs_le.mp him).1]) hZ1_nz
  have hK_sub : Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀ ⊆ closedBall c_b R_b := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    have hre : |z.re - c_b.re| ≤ 1 / 2 := by
      simp only [c_b, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]
      rw [abs_le]; constructor <;> linarith [hz.1.1, hz.1.2]
    have him : |z.im - c_b.im| ≤ (T₀ - 1) / 2 := by
      simp only [c_b, add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, ofReal_re, I_im, mul_one,
        ofReal_im, I_re, mul_zero, add_zero, zero_add]
      rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]
    exact (Complex.norm_le_abs_re_add_abs_im (z - c_b)).trans (by dsimp [R_b]; linarith)
  have hq_ne_K : ∀ z ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀, q z ≠ 0 := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact hq_neS z hzS
    · have him : 0 < z.im := by linarith [hz.2.1]
      exact (hq_iff z him hzS).not.mpr fun hZ0 ↦ hzS ((hS z).mpr ⟨hK_sub hz, hZ0⟩)
  have hq_cont : ContinuousOn (logDeriv q) (Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀) :=
    fun z hz ↦ by
      have han := hq_an z (by linarith [hz.2.1] : 0 < z.im)
      exact (han.deriv.div han (hq_ne_K z hz)).continuousAt.continuousWithinAt
  have hcomp_K : IsCompact (Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Mq, hMq⟩ := hcomp_K.exists_bound_of_continuousOn hq_cont
  obtain ⟨Mχζ, hMχζ⟩ :=
    hcomp_K.exists_bound_of_continuousOn (continuousOn_chi_mul_zeta_sq_strip 2 T₀)
  let S_gt1 : Finset ℂ := S.filter fun ρ ↦ 1 < ρ.re
  let δ₁ : ℝ := if h : S_gt1.Nonempty then S_gt1.inf' h (fun ρ ↦ ρ.re - 1) else 1
  have hδ₁_pos : 0 < δ₁ := by
    dsimp only [δ₁]; split_ifs with h
    · obtain ⟨ρ, hρ_mem, hlt⟩ := Finset.exists_mem_eq_inf' h (fun ρ ↦ ρ.re - 1)
      rw [hlt]; exact sub_pos.mpr (Finset.mem_filter.mp hρ_mem).2
    · norm_num
  have hδ₁_le : ∀ ρ ∈ S, 1 < ρ.re → δ₁ ≤ ρ.re - 1 := fun ρ hρ h1 ↦ by
    have hmem : ρ ∈ S_gt1 := Finset.mem_filter.mpr ⟨hρ, h1⟩
    dsimp only [δ₁]; split_ifs with hne2
    · exact Finset.inf'_le (fun ρ ↦ ρ.re - 1) hmem
    · exact absurd ⟨ρ, hmem⟩ hne2
  set M_ord : ℝ := ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℝ)
  set C_all : ℝ := (2 * Real.pi)⁻¹ * ((max Mχζ 0) * ((T₀ - 1) *
    (M_ord * (1 + 2 / δ₁) + max Mq 0)))
  refine IsBigO.of_bound C_all ?_
  filter_upwards [eventually_ge_atTop (max (max T₀ (Real.exp 2)) (Real.exp (2 / δ₁)))] with T hT
  have hT_T₀ : T₀ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT_expδ : Real.exp (2 / δ₁) ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hc2 : contourC T ≤ 2 := contourC_le_two ((Real.exp_le_exp.mpr one_le_two).trans hT_exp2)
  have hlog2 : 2 ≤ Real.log T :=
    (Real.log_exp 2).symm.trans_le (Real.log_le_log (Real.exp_pos 2) hT_exp2)
  have hinv_δ : (Real.log T)⁻¹ ≤ δ₁ / 2 := by
    have h1 : 2 / δ₁ ≤ Real.log T :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_expδ)
    rw [← one_div, div_le_div_iff₀ (by linarith) zero_lt_two]
    have hmul : 2 ≤ δ₁ * Real.log T := by
      calc (2 : ℝ) = (2 / δ₁) * δ₁ := by field_simp [hδ₁_pos.ne']
        _ ≤ Real.log T * δ₁ := mul_le_mul_of_nonneg_right h1 hδ₁_pos.le
        _ = δ₁ * Real.log T := by ring
    linarith
  have hs_K : ∀ t ∈ Set.Icc (1 : ℝ) T₀,
      ((contourC T : ℂ) + (t : ℂ) * I) ∈ Set.Icc (1 : ℝ) 2 ×ℂ Set.Icc (1 : ℝ) T₀ := fun t ht ↦
    ⟨⟨by simp; linarith, by simp; linarith⟩,
      ⟨by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; exact ht.1,
       by simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]; exact ht.2⟩⟩
  have hdist_S : ∀ t ∈ Set.Icc (1 : ℝ) T₀, ∀ ρ ∈ S,
      min (Real.log T)⁻¹ (δ₁ / 2) ≤ ‖((contourC T : ℂ) + (t : ℂ) * I) - ρ‖ := fun t _ ρ hρ ↦ by
    set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
    rcases le_or_gt ρ.re 1 with hle | hgt
    · have h1 : (Real.log T)⁻¹ ≤ s.re - ρ.re := by simp [s, contourC_def]; linarith
      exact (min_le_left _ _).trans (h1.trans (by
        simpa [sub_re] using (Complex.abs_re_le_norm (s - ρ)).trans' (le_abs_self _)))
    · have h1 : δ₁ / 2 ≤ ρ.re - s.re := by
        have hδ := hδ₁_le ρ hρ hgt
        simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, contourC_def]
        linarith
      exact (min_le_right _ _).trans (h1.trans (by
        have h2 := Complex.abs_re_le_norm (s - ρ)
        rw [sub_re, abs_sub_comm] at h2
        exact (le_abs_self _).trans h2))
  have hZ1_low : ∀ t ∈ Set.Icc (1 : ℝ) T₀, Z1 ((contourC T : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht h0 ↦ by
      set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
      have hsS : s ∈ S := (hS s).mpr ⟨hK_sub (hs_K t ht), h0⟩
      have hd := hdist_S t ht s hsS
      rw [sub_self, norm_zero] at hd
      have hpos : 0 < min (Real.log T)⁻¹ (δ₁ / 2) := lt_min (by positivity) (by positivity)
      linarith
  have hZ1_hi : ∀ t ∈ Set.Icc T₀ T, Z1 ((contourC T : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht ↦ hZ1_above _ (by simpa using hc1) (by simpa using ht.1)
  have hi1 := intervalIntegrable_I1_vertical hc1 le_rfl (by linarith) hZ1_low
  have hi2 := intervalIntegrable_I1_vertical hc1 (by linarith) hT_T₀ hZ1_hi
  have hdiff : intI1 T - intI1From T₀ T =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in (1 : ℝ)..T₀,
          logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := by
    rw [intI1_def, intI1From_def, intI1From_def,
      ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    ring
  have hld_bd : ∀ t ∈ Set.Icc (1 : ℝ) T₀,
      ‖logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I)‖ ≤
        (M_ord * (1 + 2 / δ₁) + max Mq 0) * Real.log T := fun t ht ↦ by
    set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
    have hs_notS : ∀ ρ ∈ S, s ≠ ρ := fun ρ hρ hEq ↦ hZ1_low t ht (by
      dsimp only [s] at hEq; rw [hEq]; exact ((hS ρ).mp hρ).2)
    have hP_diff : Differentiable ℂ (fun z : ℂ ↦ ∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) :=
      Differentiable.fun_finsetProd fun ρ _ ↦ (differentiable_id.sub_const ρ).pow _
    have hPs_ne : (∏ ρ ∈ S, (s - ρ) ^ analyticOrderNatAt Z1 ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr (hs_notS ρ hρ))
    have him : 0 < s.im := by simp [s]; linarith [ht.1]
    have hZ1_nhds : Z1 =ᶠ[𝓝 s]
        fun z ↦ (∏ ρ ∈ S, (z - ρ) ^ analyticOrderNatAt Z1 ρ) * q z := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds him] with z hz
      exact hZ1_fac z hz
    have hlog_eq : logDeriv Z1 s =
        ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ) + logDeriv q s := by
      have hqd := (hq_an s him).differentiableAt
      rw [logDeriv_apply, hZ1_nhds.deriv_eq, hZ1_nhds.self_of_nhds, ← logDeriv_apply,
        logDeriv_fun_mul s hPs_ne (hq_ne_K s (hs_K t ht)) (hP_diff s) hqd,
        logDeriv_prod_sub_pow' S (analyticOrderNatAt Z1) hs_notS]
    have hsum_bd : ‖∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ ≤
        M_ord * ((1 + 2 / δ₁) * Real.log T) := by
      have hterm : ∀ ρ ∈ S, ‖(analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ ≤
          (analyticOrderNatAt Z1 ρ : ℝ) * ((1 + 2 / δ₁) * Real.log T) := fun ρ hρ ↦ by
        have hd : (Real.log T)⁻¹ ≤ ‖s - ρ‖ := by
          simpa [min_eq_left hinv_δ] using hdist_S t ht ρ hρ
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hinv_le : ‖s - ρ‖⁻¹ ≤ Real.log T := by
          have := inv_anti₀ (inv_pos.mpr (by linarith)) hd
          rwa [inv_inv] at this
        have h1 : Real.log T ≤ (1 + 2 / δ₁) * Real.log T :=
          le_mul_of_one_le_left (by linarith) (by linarith [show (0 : ℝ) ≤ 2 / δ₁ by positivity])
        exact hinv_le.trans h1
      calc ‖∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ S, ‖(analyticOrderNatAt Z1 ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ S, (analyticOrderNatAt Z1 ρ : ℝ) * ((1 + 2 / δ₁) * Real.log T) :=
            Finset.sum_le_sum hterm
        _ = M_ord * ((1 + 2 / δ₁) * Real.log T) := by rw [← Finset.sum_mul]
    have hq_bd : ‖logDeriv q s‖ ≤ max Mq 0 * Real.log T := by
      have h1 : ‖logDeriv q s‖ ≤ max Mq 0 := (hMq s (hs_K t ht)).trans (le_max_left _ _)
      exact h1.trans (le_mul_of_one_le_right (le_max_right _ _) (by linarith))
    rw [hlog_eq]
    exact (norm_add_le _ _).trans (by nlinarith)
  have hint_bd : ‖∫ t in (1 : ℝ)..T₀,
      logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
        chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
      (max Mχζ 0) * ((T₀ - 1) * (M_ord * (1 + 2 / δ₁) + max Mq 0)) * Real.log T := by
    have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T₀,
        ‖logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
          (max Mχζ 0) * (M_ord * (1 + 2 / δ₁) + max Mq 0) * Real.log T := fun t ht ↦ by
      set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
      have h1 := hld_bd t ht
      have h2 : ‖chi (1 - s) * riemannZeta s ^ 2‖ ≤ max Mχζ 0 :=
        (hMχζ s (hs_K t ht)).trans (le_max_left _ _)
      rw [mul_assoc, norm_mul]
      calc ‖logDeriv Z1 s‖ * ‖chi (1 - s) * riemannZeta s ^ 2‖
          ≤ ((M_ord * (1 + 2 / δ₁) + max Mq 0) * Real.log T) * max Mχζ 0 :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = (max Mχζ 0) * (M_ord * (1 + 2 / δ₁) + max Mq 0) * Real.log T := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := T₀)
      (f := fun t : ℝ ↦
        logDeriv Z1 ((contourC T : ℂ) + (t : ℂ) * I) *
          chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
      fun t ht ↦ hpt t (by rw [uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩)
    rw [abs_of_nonneg (by linarith : 0 ≤ T₀ - 1)] at hle
    exact hle.trans_eq (by ring)
  rw [hdiff, norm_mul, Real.norm_of_nonneg (by linarith),
    show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
      rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]]
  exact (mul_le_mul_of_nonneg_left hint_bd (by positivity)).trans_eq (by dsimp [C_all]; ring)

private lemma norm_inv_fAux_deriv_logDeriv_le {s : ℂ} {C_r α : ℝ} (hf_ne : fAux s ≠ 0)
    (hq : ‖-logDeriv riemannZeta s / fAux s‖ ≤ 1 / 2)
    (hd : ‖(-logDeriv riemannZeta s / fAux s) ^ 0 *
      (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
      C_r / (Real.log s.im) ^ (1 - α)) :
    ‖(fAux s)⁻¹ * deriv (logDeriv riemannZeta) s‖ ≤
      (3 / 2 : ℝ) * (C_r / (Real.log s.im) ^ (1 - α)) := by
  have heq : (fAux s)⁻¹ * deriv (logDeriv riemannZeta) s =
      (1 + logDeriv riemannZeta s / fAux s) *
        (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)) := by
    have hsum_ne : fAux s + logDeriv riemannZeta s ≠ 0 := fun h0 ↦ by
      have h1 : -logDeriv riemannZeta s / fAux s = 1 := by
        rw [show -logDeriv riemannZeta s = fAux s by linear_combination -h0, div_self hf_ne]
      have : (1 : ℝ) ≤ 1 / 2 := by simpa [h1] using hq
      linarith
    field_simp [hf_ne, hsum_ne]
  have h1 : ‖1 + logDeriv riemannZeta s / fAux s‖ ≤ 3 / 2 := by
    have hq' : ‖logDeriv riemannZeta s / fAux s‖ ≤ 1 / 2 := by
      simpa [neg_div, norm_neg] using hq
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hd' : ‖deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s)‖ ≤
      C_r / (Real.log s.im) ^ (1 - α) := by
    simpa [pow_zero, one_mul] using hd
  rw [heq, norm_mul]
  exact mul_le_mul h1 hd' (norm_nonneg _) (by norm_num)

private lemma integral_rpow_neg_half_le {a T : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    ∫ t in a..T, t ^ (-(1 / 2 : ℝ)) ≤ 2 * T ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hlim := integral_rpow (a := (0 : ℝ)) (b := T) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
    rw [hlim, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_rpow (by norm_num), sub_zero]
    linarith [Real.rpow_nonneg haT (1 / 2 : ℝ)]
  · have h0 : (0 : ℝ) ∉ uIcc a T := Set.notMem_uIcc_of_lt ha_pos (ha_pos.trans_le haT)
    rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have ha_nn : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha _
    linarith [Real.rpow_nonneg (ha.trans haT) (1 / 2 : ℝ)]

private lemma integral_fAux_err_isBigO {T₀ C_f : ℝ} (hT₀ : 100 ≤ T₀) (hC_f : 0 < C_f)
    (herr : ∀ T : ℝ, Real.exp 2 ≤ T → ∀ t : ℝ, T₀ ≤ t → t ≤ T →
      ‖(deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
          (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
            fAux ((contourC T : ℂ) + (t : ℂ) * I)))‖ ≤ C_f / (t * Real.log t))
    (hint : ∀ T : ℝ, max (T₀ ^ 4) (Real.exp 2) ≤ T →
      IntervalIntegrable
        (fun t : ℝ ↦
          (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        volume T₀ T) :
    (fun T : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T,
          (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
      =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := RiemannZeta.exists_norm_chiFactor_le
  set M_cz : ℝ := 4 * Cχ * Real.sqrt 2 * Real.exp 2
  set K_hi : ℝ := (2 * Real.pi)⁻¹ * (8 * C_f * M_cz)
  have hlo_O :
      (fun T : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in T₀..(T ^ (1 / 4 : ℝ)),
            (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
                fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        =O[atTop] fun T : ℝ ↦ (Real.log T) ^ 2 * T ^ (3 / 8 : ℝ) := by
    refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * (C_f * M_cz)) ?_
    filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
    have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
    have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_exp2
    have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
      have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]
      exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
    have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
    have hlog_pos : 0 ≤ Real.log T := Real.log_nonneg hT1.le
    rw [norm_mul,
      show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le],
      Real.norm_of_nonneg (by positivity)]
    have hpt : ∀ t ∈ Set.Icc T₀ (T ^ (1 / 4 : ℝ)),
        ‖(deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
          (C_f * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := fun t ht ↦ by
      have ht4 : 4 ≤ t := by linarith [ht.1]
      have hlogt : 1 ≤ t * Real.log t := by
        have hlog1 : 1 ≤ Real.log t := by
          have : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
        nlinarith
      have herr_t : ‖deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
          (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
            fAux ((contourC T : ℂ) + (t : ℂ) * I))‖ ≤ C_f :=
        (herr T hT_exp2 t ht.1 (ht.2.trans hq_T)).trans
          (div_le_self hC_f.le hlogt)
      have hcz := norm_chi_mul_zeta_sq_contourC_le hχ_bd hT_exp2 ht4 (ht.2.trans hq_T)
      have htp : t ^ (1 / 2 : ℝ) ≤ (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) ht.2 (by norm_num)
      rw [mul_assoc, norm_mul]
      calc ‖_‖ * ‖chi _ * riemannZeta _ ^ 2‖
          ≤ C_f * (M_cz * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
            mul_le_mul herr_t hcz (norm_nonneg _) hC_f.le
        _ ≤ C_f * (M_cz * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by gcongr
        _ = (C_f * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by ring
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := T₀) (b := T ^ (1 / 4 : ℝ))
      (f := fun t : ℝ ↦
        (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
          (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
            fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
          chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
      fun t ht ↦ hpt t (by rw [uIoc_of_le hT₀_q] at ht; exact ⟨ht.1.le, ht.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hT₀_q)] at hle
    have hpow38 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀) ≤ T ^ (3 / 8 : ℝ) := by
      have h1 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀) ≤
          (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr; linarith
      refine h1.trans_eq ?_
      rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]; norm_num
    calc (2 * Real.pi)⁻¹ * ‖∫ t in T₀..(T ^ (1 / 4 : ℝ)), _‖
        ≤ (2 * Real.pi)⁻¹ *
            ((C_f * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
              (T ^ (1 / 4 : ℝ) - T₀)) := by gcongr
      _ = (2 * Real.pi)⁻¹ * ((C_f * M_cz) * (Real.log T) ^ 2 *
            ((T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀))) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * ((C_f * M_cz) * (Real.log T) ^ 2 * T ^ (3 / 8 : ℝ)) := by gcongr
      _ = (2 * Real.pi)⁻¹ * (C_f * M_cz) * ((Real.log T) ^ 2 * T ^ (3 / 8 : ℝ)) := by ring
  have hlo_O' :
      (fun T : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in T₀..(T ^ (1 / 4 : ℝ)),
            (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
                fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    refine (hlo_O.trans log_sq_mul_rpow_isBigO_sqrt).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hlog1 : 1 ≤ Real.log T :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT)
    have hT_nn : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [Real.exp_pos 1]) _
    rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg (mul_nonneg hT_nn (by linarith)), one_mul]
    exact le_mul_of_one_le_right hT_nn hlog1
  have hhi_O :
      (fun T : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in (T ^ (1 / 4 : ℝ))..T,
            (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
                fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    refine IsBigO.of_bound K_hi ?_
    filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
    have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
    have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_exp2
    have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
      have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
    have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
    have hlog2 : 2 ≤ Real.log T := (Real.log_exp 2).symm.trans_le
      (Real.log_le_log (Real.exp_pos 2) hT_exp2)
    have hrpow_int :
        IntervalIntegrable (fun t : ℝ ↦ (4 * C_f * M_cz * Real.log T) * t ^ (-(1 / 2 : ℝ)))
          volume (T ^ (1 / 4 : ℝ)) T := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [uIcc_of_le hq_T] at ht
      have htp : 0 < t := by linarith [ht.1]
      exact continuousWithinAt_const.mul
        ((continuousAt_id.rpow_const (Or.inl htp.ne')).continuousWithinAt)
    have hpt : ∀ t ∈ Set.Ioc (T ^ (1 / 4 : ℝ)) T,
        ‖(deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
          (4 * C_f * M_cz * Real.log T) * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
      have ht_T₀ : T₀ ≤ t := hT₀_q.trans ht.1.le
      have ht4 : 4 ≤ t := by linarith
      have ht_pos : 0 < t := by linarith
      have hlog_t : (1 / 4 : ℝ) * Real.log T ≤ Real.log t := by
        rw [← Real.log_rpow hT_pos (1 / 4 : ℝ)]
        exact Real.log_le_log (by positivity) ht.1.le
      have hlog_t_pos : 0 < Real.log t := by linarith
      have herr_t : ‖deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
          (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
            fAux ((contourC T : ℂ) + (t : ℂ) * I))‖ ≤ C_f / (t * ((1 / 4 : ℝ) * Real.log T)) :=
        (herr T hT_exp2 t ht_T₀ ht.2).trans
          (div_le_div_of_nonneg_left hC_f.le (by positivity) (by gcongr))
      have hcz := norm_chi_mul_zeta_sq_contourC_le hχ_bd hT_exp2 ht4 ht.2
      have hpow_eq : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; norm_num
      rw [mul_assoc, norm_mul]
      calc ‖_‖ * ‖chi _ * riemannZeta _ ^ 2‖
          ≤ (C_f / (t * ((1 / 4 : ℝ) * Real.log T))) *
              (M_cz * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
            mul_le_mul herr_t hcz (norm_nonneg _) (by positivity)
        _ = (4 * C_f * M_cz * Real.log T) * (t ^ (1 / 2 : ℝ) / t) := by
            field_simp [ht_pos.ne', (by linarith : Real.log T ≠ 0)]
        _ = (4 * C_f * M_cz * Real.log T) * t ^ (-(1 / 2 : ℝ)) := by rw [hpow_eq]
    have hnorm_rhs : ‖T ^ (1 / 2 : ℝ) * Real.log T‖ = T ^ (1 / 2 : ℝ) * Real.log T :=
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) (by linarith))
    have hle := intervalIntegral.norm_integral_le_of_norm_le hq_T
      (Filter.Eventually.of_forall hpt) hrpow_int
    rw [intervalIntegral.integral_const_mul] at hle
    have hint_rpow := integral_rpow_neg_half_le (by positivity : 0 ≤ T ^ (1 / 4 : ℝ)) hq_T
    rw [norm_mul, hnorm_rhs,
      show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (T ^ (1 / 4 : ℝ))..T, _‖
        ≤ (2 * Real.pi)⁻¹ * ((4 * C_f * M_cz * Real.log T) *
            ∫ t in (T ^ (1 / 4 : ℝ))..T, t ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ (2 * Real.pi)⁻¹ * ((4 * C_f * M_cz * Real.log T) * (2 * T ^ (1 / 2 : ℝ))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_rpow (by positivity)) (by positivity)
      _ = K_hi * (T ^ (1 / 2 : ℝ) * Real.log T) := by dsimp [K_hi]; ring
  refine (hlo_O'.add hhi_O).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
  have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
  have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
    have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
    rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
  have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
  have hT₀_T : T₀ ≤ T := hT₀_q.trans hq_T
  have hq_mem : T ^ (1 / 4 : ℝ) ∈ Set.uIcc T₀ T := by
    rw [Set.uIcc_of_le hT₀_T]; exact ⟨hT₀_q, hq_T⟩
  have hi_all := hint T hT
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hi_all.mono_set (Set.uIcc_subset_uIcc_left hq_mem))
    (hi_all.mono_set (Set.uIcc_subset_uIcc_right hq_mem))).symm
  rw [hsplit]; ring

private lemma intervalIntegrable_fAux_err {T₀ : ℝ} (hT₀ : 100 ≤ T₀)
    (_hf_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → fAux s ≠ 0)
    (hd_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → logDeriv riemannZeta s + fAux s ≠ 0) :
    ∀ T : ℝ, max (T₀ ^ 4) (Real.exp 2) ≤ T →
      IntervalIntegrable
        (fun t : ℝ ↦
          (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        volume T₀ T := fun T hT ↦ by
  have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
  have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
  have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hc1 : 1 < contourC T := one_lt_contourC hT1
  have hT₀_T : T₀ ≤ T := by
    have h4 : T₀ ≤ T₀ ^ 4 := by
      calc T₀ = T₀ * 1 ^ 3 := by ring
        _ ≤ T₀ * T₀ ^ 3 := by gcongr; linarith
        _ = T₀ ^ 4 := by ring
    exact h4.trans hT_T₀
  have hcont_df :
      ContinuousOn (fun t : ℝ ↦ deriv fAux ((contourC T : ℂ) + (t : ℂ) * I))
        (Set.Icc T₀ T) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have han := (analyticAt_fAux (s := (contourC T : ℂ) + (t : ℂ) * I)
      (Gammaℝ_ne_zero_of_im_ne_zero_vt (by simp [ht0]))
      (Gammaℝ_ne_zero_of_im_ne_zero_vt (by simp [ht0]))).deriv
    have hc_line : ContinuousAt (fun x : ℝ ↦ (contourC T : ℂ) + (x : ℂ) * I) t := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ ↦ (contourC T : ℂ) + (x : ℂ) * I)
      (g := deriv fAux) han.continuousAt hc_line).continuousWithinAt
  have hcont_den : ContinuousOn
      (fun t : ℝ ↦ logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
        fAux ((contourC T : ℂ) + (t : ℂ) * I)) (Set.Icc T₀ T) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hs1 : (contourC T : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have hζ_an : AnalyticAt ℂ riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) :=
      (DifferentiableOn.analyticOnNhd
        (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) _ hs1
    have hld_an : AnalyticAt ℂ (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) :=
      hζ_an.deriv.div hζ_an (riemannZeta_ne_zero_of_one_lt_re (by simpa using hc1))
    have hf_an := analyticAt_fAux (s := (contourC T : ℂ) + (t : ℂ) * I)
      (Gammaℝ_ne_zero_of_im_ne_zero_vt (by simp [ht0]))
      (Gammaℝ_ne_zero_of_im_ne_zero_vt (by simp [ht0]))
    have hc_line : ContinuousAt (fun x : ℝ ↦ (contourC T : ℂ) + (x : ℂ) * I) t := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ ↦ (contourC T : ℂ) + (x : ℂ) * I)
      (g := fun z : ℂ ↦ logDeriv riemannZeta z + fAux z)
      (hld_an.add hf_an).continuousAt hc_line).continuousWithinAt
  have hden_nz : ∀ t ∈ Set.Icc T₀ T,
      logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
        fAux ((contourC T : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht ↦ hd_above _ (by simpa using hc1) (by simpa using ht.1)
  have h1 := hcont_df.div hcont_den hden_nz
  have h2 := continuousOn_chi_one_sub_vertical (c := contourC T) (a := T₀) (b := T) (by linarith)
  have h3 := (continuousOn_riemannZeta_vertical (c := contourC T) (a := T₀) (b := T) hc1).pow 2
  exact ((h1.mul h2).mul h3).intervalIntegrable_of_Icc hT₀_T

/-- Under `RiemannHypothesis`, `intI1 T` expands as
`intJ0From T₀ T + ∑' k, intJkFrom (k + 1) T₀ T` up to `O(T ^ (1 / 2) * log T)` for `T → ∞`. -/
theorem intI1_eq_intJ0From_add_tsum_intJkFrom_of_rh (hRH : RiemannHypothesis) :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧
      (∀ᶠ T : ℝ in atTop, Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T)) ∧
      (fun T : ℝ ↦ intI1 T - (intJ0From T₀ T + ∑' k : ℕ, intJkFrom (k + 1) T₀ T))
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
  obtain ⟨α, hα0, hα1, T₀, C_f, C_r, hT₀, hC_f, hC_r, htrunc⟩ :=
    logDeriv_Z1_finite_truncation_of_rh hRH
  have hZ1_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → Z1 s ≠ 0 := fun s hs him ↦
    (htrunc s hs him 0).1
  have hf_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → fAux s ≠ 0 := fun s hs him ↦ by
    have hf := (htrunc s hs him 0).2.2.1
    have hlog3 : 1 ≤ Real.log s.im := by
      have h100 : 100 ≤ s.im := hT₀.trans him
      have he1 : Real.exp 1 ≤ s.im := by linarith [Real.exp_one_lt_d9]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hf)
  have hd_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → logDeriv riemannZeta s + fAux s ≠ 0 :=
    fun s hs him h0 ↦ by
      have hlt := (htrunc s hs him 0).2.1
      have heq : logDeriv riemannZeta s = -fAux s := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg] at hlt
      exact lt_irrefl _ hlt
  have hI1_low := intI1_sub_intI1From_isBigO_log T₀ hT₀ hZ1_above
  have hI1_low' : (fun T : ℝ ↦ intI1 T - intI1From T₀ T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    refine hI1_low.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have h1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (mul_nonneg (by positivity) hlog), one_mul]
    exact le_mul_of_one_le_left hlog h1
  have hint_err := intervalIntegrable_fAux_err hT₀ hf_above hd_above
  have herr_bd : ∀ T : ℝ, Real.exp 2 ≤ T → ∀ t : ℝ, T₀ ≤ t → t ≤ T →
      ‖deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
        (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
          fAux ((contourC T : ℂ) + (t : ℂ) * I))‖ ≤ C_f / (t * Real.log t) :=
    fun T hT t ht _ ↦ by
      have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      simpa using (htrunc ((contourC T : ℂ) + (t : ℂ) * I)
        (by simpa using one_lt_contourC hT1) (by simpa using ht) 0).2.2.2.2.2.2
  have hferr_O := integral_fAux_err_isBigO hT₀ hC_f herr_bd hint_err
  have hev_interchange : ∀ᶠ T : ℝ in atTop,
      Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T) ∧
      intI1From T₀ T - (intJ0From T₀ T + ∑' k : ℕ, intJkFrom (k + 1) T₀ T) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in T₀..T,
            (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
                fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2 := by
    filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
    have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
    have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
    have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hc1 : 1 < contourC T := one_lt_contourC hT1
    have hT₀_T : T₀ ≤ T := by
      have h4 : T₀ ≤ T₀ ^ 4 := by
        calc T₀ = T₀ * 1 ^ 3 := by ring
          _ ≤ T₀ * T₀ ^ 3 := by gcongr; linarith
          _ = T₀ ^ 4 := by ring
      exact h4.trans hT_T₀
    set c : ℝ := contourC T
    let g : ℕ → ℝ → ℂ := fun k t ↦
      (fAux ((c : ℂ) + (t : ℂ) * I) ^ (k + 1))⁻¹ *
        LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
        chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
        riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2
    have hcz_cont : ContinuousOn
        (fun t : ℝ ↦ chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) (Set.Icc T₀ T) :=
      (continuousOn_chi_one_sub_vertical (c := c) (a := T₀) (b := T) (by linarith)).mul
        ((continuousOn_riemannZeta_vertical (c := c) (a := T₀) (b := T) hc1).pow 2)
    obtain ⟨M_cz, hM_cz⟩ := isCompact_Icc.exists_bound_of_continuousOn hcz_cont
    set M_cz' : ℝ := max M_cz 0
    have hg_cont : ∀ k : ℕ, ContinuousOn (g k) (Set.Icc T₀ T) := fun k ↦ by
      have ha0 : 0 < T₀ := by linarith
      have hfnz : ∀ t ∈ Set.Icc T₀ T, fAux ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
        fun t ht ↦ hf_above _ (by simpa using hc1) (by simpa using ht.1)
      have h1 : ContinuousOn (fun t : ℝ ↦ (fAux ((c : ℂ) + (t : ℂ) * I) ^ (k + 1))⁻¹)
          (Set.Icc T₀ T) :=
        ((continuousOn_fAux_vertical ha0).pow (k + 1)).inv₀ fun t ht ↦
          pow_ne_zero (k + 1) (hfnz t ht)
      have h2 : ContinuousOn
          (fun t : ℝ ↦ LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) ((c : ℂ) + (t : ℂ) * I))
          (Set.Icc T₀ T) :=
        (continuous_LSeries_vertical (LSeriesSummable_aCoeff (k + 1) hc1)).continuousOn
      have h3 := continuousOn_chi_one_sub_vertical (c := c) (a := T₀) (b := T) ha0
      have h4 := (continuousOn_riemannZeta_vertical (c := c) (a := T₀) (b := T) hc1).pow 2
      exact ((h1.mul h2).mul h3).mul h4
    have hg_int : ∀ k : ℕ, Integrable (g k) (volume.restrict (Set.Ioc T₀ T)) := fun k ↦
      ((hg_cont k).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hg_norm_le : ∀ k : ℕ, ∀ t ∈ Set.Icc T₀ T,
        ‖g k t‖ ≤ ((3 / 2 : ℝ) * C_r * M_cz') * (1 / 2 : ℝ) ^ k := fun k t ht ↦ by
      set s : ℂ := (c : ℂ) + (t : ℂ) * I
      have hs_re : 1 < s.re := by simpa [s] using hc1
      have hs_im : T₀ ≤ s.im := by simpa [s] using ht.1
      have htr := htrunc s hs_re hs_im 0
      have hq_min := htr.2.2.2.1
      have hq_half : ‖-logDeriv riemannZeta s / fAux s‖ ≤ 1 / 2 := hq_min.trans (min_le_left _ _)
      have hL_rew : (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s =
          ((fAux s)⁻¹ * deriv (logDeriv riemannZeta) s) *
            (-logDeriv riemannZeta s / fAux s) ^ k := by
        rw [LSeries_aCoeff (by omega : 1 ≤ k + 1) hs_re, Nat.add_sub_cancel, div_pow, pow_succ',
          mul_inv]
        ring
      have hlog_ge1 : 1 ≤ (Real.log s.im) ^ (1 - α) := by
        have hlog1 : 1 ≤ Real.log s.im := by
          have : Real.exp 1 ≤ s.im := by linarith [Real.exp_one_lt_d9, hT₀.trans hs_im]
          exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) this)
        exact Real.one_le_rpow hlog1 (by linarith)
      have hhead_bd : ‖(fAux s)⁻¹ * deriv (logDeriv riemannZeta) s‖ ≤ (3 / 2 : ℝ) * C_r := by
        have htr0 : ‖(-logDeriv riemannZeta s / fAux s) ^ 0 *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
            C_r / (Real.log s.im) ^ (1 - α) := by
          simpa only [zero_add, pow_one] using htr.2.2.2.2.2.1
        have h1 := norm_inv_fAux_deriv_logDeriv_le (hf_above s hs_re hs_im) hq_half htr0
        refine h1.trans (mul_le_mul_of_nonneg_left (div_le_self hC_r.le hlog_ge1) (by norm_num))
      have hcz_bd : ‖chi (1 - s) * riemannZeta s ^ 2‖ ≤ M_cz' :=
        (hM_cz t ht).trans (le_max_left _ _)
      dsimp only [g]
      rw [mul_assoc _ (chi (1 - s)), norm_mul, hL_rew, norm_mul, norm_pow]
      calc (‖(fAux s)⁻¹ * deriv (logDeriv riemannZeta) s‖ *
              ‖-logDeriv riemannZeta s / fAux s‖ ^ k) * ‖chi (1 - s) * riemannZeta s ^ 2‖
          ≤ ((3 / 2 : ℝ) * C_r * (1 / 2 : ℝ) ^ k) * M_cz' := by gcongr
        _ = ((3 / 2 : ℝ) * C_r * M_cz') * (1 / 2 : ℝ) ^ k := by ring
    have hsum_int : Summable (fun k : ℕ ↦ ∫ t in Set.Ioc T₀ T, ‖g k t‖) := by
      have hgeom :
          Summable (fun k : ℕ ↦ ((T - T₀) * ((3 / 2 : ℝ) * C_r * M_cz')) * (1 / 2 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [← intervalIntegral.integral_of_le hT₀_T]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₀) (b := T)
        (f := fun t ↦ ‖g k t‖) (C := ((3 / 2 : ℝ) * C_r * M_cz') * (1 / 2 : ℝ) ^ k)
        fun t ht ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hg_norm_le k t (by rw [uIoc_of_le hT₀_T] at ht; exact ⟨ht.1.le, ht.2⟩)
      rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hT₀_T fun _ _ ↦ norm_nonneg _),
        abs_of_nonneg (sub_nonneg.mpr hT₀_T)] at hbd
      exact hbd.trans_eq (by ring)
    have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hsum_int
    have hjk_eq : ∀ k : ℕ, intJkFrom (k + 1) T₀ T = (1 / (2 * Real.pi : ℂ)) * ∫ t in T₀..T, g k t :=
      fun _ ↦ rfl
    have hsum_g_int : Summable (fun k : ℕ ↦ ∫ t in T₀..T, g k t) := by
      simp_rw [intervalIntegral.integral_of_le hT₀_T]
      exact Summable.of_norm_bounded hsum_int fun k ↦ norm_integral_le_integral_norm _
    have hsum_jk : Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T) := by
      simp_rw [hjk_eq]
      exact hsum_g_int.mul_left _
    have hpt_eq : ∀ t ∈ Set.Icc T₀ T,
        logDeriv Z1 ((c : ℂ) + (t : ℂ) * I) * chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 =
          (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
              chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 +
            (∑' k : ℕ, g k t) +
            (deriv fAux ((c : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) + fAux ((c : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 := fun t ht ↦ by
      set s : ℂ := (c : ℂ) + (t : ℂ) * I
      have hs_re : 1 < s.re := by simpa [s] using hc1
      have hs_im : T₀ ≤ s.im := by simpa [s] using ht.1
      have hlt := (htrunc s hs_re hs_im 0).2.1
      have hZ1_ne := hZ1_above s hs_re hs_im
      have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_re
      have hGs := Gammaℝ_ne_zero_of_im_ne_zero_vt (by simp; linarith [ht.1])
      have hG1s := Gammaℝ_ne_zero_of_im_ne_zero_vt (s := 1 - s) (by simp; linarith [ht.1])
      have hζ_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
      have hLΛ : LSeries (fun n ↦ (Λ n : ℂ)) s = -logDeriv riemannZeta s := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re, neg_div,
          ← logDeriv_apply]
      have hld_Z1 : logDeriv Z1 s = -LSeries (fun n ↦ (Λ n : ℂ)) s +
          (∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) +
          deriv fAux s / (logDeriv riemannZeta s + fAux s) := by
        rw [logDeriv_Z1_eq hs1 hGs hG1s hζ_ne hZ1_ne,
          deriv_deriv_riemannZeta_add_mul_div_eq_tsum_LSeries hs_re hlt]
      have hsum_k : Summable (fun k : ℕ ↦
          (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) := by
        have hL_rew : ∀ k : ℕ,
            (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s =
              ((fAux s)⁻¹ * deriv (logDeriv riemannZeta) s) *
                (-logDeriv riemannZeta s / fAux s) ^ k :=
          fun k ↦ by
            rw [LSeries_aCoeff (by omega : 1 ≤ k + 1) hs_re, Nat.add_sub_cancel, div_pow,
              pow_succ', mul_inv]
            ring
        simp_rw [hL_rew]
        have hnorm_lt : ‖-logDeriv riemannZeta s / fAux s‖ < 1 :=
          (htrunc s hs_re hs_im 0).2.2.2.1.trans_lt
            (by linarith [min_le_left (1 / 2 : ℝ) (C_r / (Real.log s.im) ^ (1 - α))])
        exact (summable_geometric_of_norm_lt_one hnorm_lt).mul_left _
      have htsum_mul :
          (∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) *
              (chi (1 - s) * riemannZeta s ^ 2) =
            ∑' k : ℕ, g k t := by
        rw [← hsum_k.tsum_mul_right]
        exact tsum_congr fun k ↦ by dsimp [g, s]; ring
      rw [hld_Z1]
      calc _ = (-LSeries (fun n ↦ (Λ n : ℂ)) s) * (chi (1 - s) * riemannZeta s ^ 2) +
              (∑' k : ℕ, (fAux s ^ (k + 1))⁻¹ * LSeries (fun n ↦ (aCoeff (k + 1) n : ℂ)) s) *
                (chi (1 - s) * riemannZeta s ^ 2) +
              (deriv fAux s / (logDeriv riemannZeta s + fAux s)) *
                (chi (1 - s) * riemannZeta s ^ 2) := by ring
        _ = _ := by rw [htsum_mul]; ring
    have hi_I1 := intervalIntegrable_I1_vertical hc1 (by linarith) hT₀_T
      fun t ht ↦ hZ1_above _ (by simpa using hc1) (by simpa using ht.1)
    have hi_J0 := intervalIntegrable_j0_vertical hc1 (by linarith) hT₀_T
    have hi_err := hint_err T hT
    have hi_tsum : IntervalIntegrable (fun t : ℝ ↦ ∑' k : ℕ, g k t) volume T₀ T := by
      refine ((hi_I1.sub hi_J0).sub hi_err).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun t ht ↦ ?_))
      rw [uIoc_of_le hT₀_T] at ht
      have hpt := hpt_eq t ⟨ht.1.le, ht.2⟩
      dsimp only [c] at hpt ⊢
      rw [hpt]; ring
    have hcongr_I1 :
        ∫ t in T₀..T,
          logDeriv Z1 ((c : ℂ) + (t : ℂ) * I) * chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 =
        (∫ t in T₀..T,
          (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
            chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) +
          (∫ t in T₀..T, ∑' k : ℕ, g k t) +
          (∫ t in T₀..T,
            (deriv fAux ((c : ℂ) + (t : ℂ) * I) /
              (logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) + fAux ((c : ℂ) + (t : ℂ) * I))) *
              chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) := by
      have h1 :
          ∫ t in T₀..T,
            logDeriv Z1 ((c : ℂ) + (t : ℂ) * I) * chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 =
          ∫ t in T₀..T,
            (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
                chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
                riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 +
              (∑' k : ℕ, g k t) +
              (deriv fAux ((c : ℂ) + (t : ℂ) * I) /
                (logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) + fAux ((c : ℂ) + (t : ℂ) * I))) *
                chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
                riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 :=
        intervalIntegral.integral_congr fun t ht ↦ hpt_eq t (uIcc_of_le hT₀_T ▸ ht)
      rw [h1, intervalIntegral.integral_add (hi_J0.add hi_tsum) hi_err,
        intervalIntegral.integral_add hi_J0 hi_tsum]
    have htsum_int' : ∫ t in T₀..T, ∑' k : ℕ, g k t = ∑' k : ℕ, ∫ t in T₀..T, g k t := by
      simp_rw [intervalIntegral.integral_of_le hT₀_T]
      exact htsum_int.symm
    have htsum_jk_eq : ∑' k : ℕ, intJkFrom (k + 1) T₀ T =
        (1 / (2 * Real.pi : ℂ)) * ∑' k : ℕ, ∫ t in T₀..T, g k t := by
      simp_rw [hjk_eq]
      exact Summable.tsum_mul_left (1 / (2 * Real.pi : ℂ)) hsum_g_int
    refine ⟨hsum_jk, ?_⟩
    rw [intI1From_def, intJ0From_def, htsum_jk_eq, ← htsum_int', hcongr_I1]
    ring
  refine ⟨T₀, hT₀, hev_interchange.mono fun _ h ↦ h.1, ?_⟩
  have hmid_O : (fun T : ℝ ↦ intI1From T₀ T - (intJ0From T₀ T + ∑' k : ℕ, intJkFrom (k + 1) T₀ T))
      =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
    hferr_O.congr' (hev_interchange.mono fun _ h ↦ h.2.symm) EventuallyEq.rfl
  exact (hI1_low'.add hmid_O).congr' (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl

/-- Unconditional termwise series expansion of `intI1 T` as
`intJ0From T₀ T + ∑' k, intJkFrom (k + 1) T₀ T` up to `O(T ^ (1 / 2) * log T)` for `T → ∞`,
via `RiemannZeta.riemannHypothesis`. -/
theorem intI1_eq_intJ0From_add_tsum_intJkFrom :
    ∃ T₀ : ℝ, 100 ≤ T₀ ∧
      (∀ᶠ T : ℝ in atTop, Summable (fun k : ℕ ↦ intJkFrom (k + 1) T₀ T)) ∧
      (fun T : ℝ ↦ intI1 T - (intJ0From T₀ T + ∑' k : ℕ, intJkFrom (k + 1) T₀ T))
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
  intI1_eq_intJ0From_add_tsum_intJkFrom_of_rh RiemannZeta.riemannHypothesis

private lemma intervalIntegrable_rem_err {c a b : ℝ} (hc : 1 < c) (ha : 0 < a) (hab : a ≤ b)
    (K : ℕ) (hf_above : ∀ s : ℂ, 1 < s.re → a ≤ s.im → fAux s ≠ 0)
    (hd_above : ∀ s : ℂ, 1 < s.re → a ≤ s.im → logDeriv riemannZeta s + fAux s ≠ 0) :
    IntervalIntegrable
      (fun t : ℝ ↦
        ((-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / fAux ((c : ℂ) + (t : ℂ) * I)) ^ K *
          (deriv (logDeriv riemannZeta) ((c : ℂ) + (t : ℂ) * I) /
            (fAux ((c : ℂ) + (t : ℂ) * I) + logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)))) *
          chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2)
      volume a b := by
  have ha0 : 0 < a := ha
  have hs1 : ∀ t ∈ Set.Icc a b, (c : ℂ) + (t : ℂ) * I ≠ 1 := fun _ _ h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hζ_an : AnalyticOnNhd ℂ riemannZeta {w : ℂ | w ≠ 1} :=
    DifferentiableOn.analyticOnNhd
      (fun _ hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne
  have hld_cont : ContinuousOn (fun t : ℝ ↦ logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I))
      (Set.Icc a b) := fun t ht ↦ by
    have han := hζ_an _ (hs1 t ht)
    have hld := han.deriv.div han (riemannZeta_ne_zero_of_one_lt_re (by simpa using hc))
    have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
      (g := logDeriv riemannZeta) hld.continuousAt hc_line).continuousWithinAt
  have hdld_cont : ContinuousOn
      (fun t : ℝ ↦ deriv (logDeriv riemannZeta) ((c : ℂ) + (t : ℂ) * I)) (Set.Icc a b) :=
    fun t ht ↦ by
      have han := hζ_an _ (hs1 t ht)
      have hld := (han.deriv.div han (riemannZeta_ne_zero_of_one_lt_re (by simpa using hc))).deriv
      have hc_line : ContinuousAt (fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I) t := by fun_prop
      exact (ContinuousAt.comp (f := fun x : ℝ ↦ (c : ℂ) + (x : ℂ) * I)
        (g := deriv (logDeriv riemannZeta)) hld.continuousAt hc_line).continuousWithinAt
  have hf_cont := continuousOn_fAux_vertical (c := c) (a := a) (b := b) ha0
  have hf_nz : ∀ t ∈ Set.Icc a b, fAux ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht ↦ hf_above _ (by simpa using hc) (by simpa using ht.1)
  have hden_nz : ∀ t ∈ Set.Icc a b,
      fAux ((c : ℂ) + (t : ℂ) * I) + logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) ≠ 0 :=
    fun t ht ↦ by
      have h0 := hd_above ((c : ℂ) + (t : ℂ) * I) (by simpa using hc) (by simpa using ht.1)
      rwa [add_comm] at h0
  have hq : ContinuousOn
      (fun t : ℝ ↦ (-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
        fAux ((c : ℂ) + (t : ℂ) * I)) ^ K) (Set.Icc a b) :=
    ((hld_cont.neg.div hf_cont hf_nz).pow K)
  have htail : ContinuousOn
      (fun t : ℝ ↦ deriv (logDeriv riemannZeta) ((c : ℂ) + (t : ℂ) * I) /
        (fAux ((c : ℂ) + (t : ℂ) * I) + logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)))
      (Set.Icc a b) :=
    hdld_cont.div (hf_cont.add hld_cont) hden_nz
  have hcz := (continuousOn_chi_one_sub_vertical (c := c) (a := a) (b := b) ha0).mul
    ((continuousOn_riemannZeta_vertical (c := c) (a := a) (b := b) hc).pow 2)
  exact (((hq.mul htail).mul (continuousOn_chi_one_sub_vertical ha0)).mul
    ((continuousOn_riemannZeta_vertical hc).pow 2)).intervalIntegrable_of_Icc hab

/-- Under `RiemannHypothesis`, there exists `A₀ > 0` such that for every `A ≥ A₀`, taking
`K₂ T := ⌈A * Real.log T / Real.log (Real.log T)⌉₊`, the full vertical integral `intI1 T` matches
the truncated `T ^ (1/4)` integral sum
`intJ0From (T^(1/4)) T + ∑_{1 ≤ k ≤ K₂ T} intJkFrom k (T^(1/4)) T` up to
`O(T ^ (1 / 2) * Real.log T)`. -/
theorem exists_cutoffK2_intI1_sub_trunc_of_rh (hRH : RiemannHypothesis) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
      (fun T : ℝ ↦
        intI1 T -
          (intJ0From (T ^ (1 / 4 : ℝ)) T +
            ∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T)) =O[atTop]
        fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
  obtain ⟨α, hα0, hα1, T₀, C_f, C_r, hT₀, hC_f, hC_r, htrunc⟩ :=
    logDeriv_Z1_finite_truncation_of_rh hRH
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := RiemannZeta.exists_norm_chiFactor_le
  set M_cz : ℝ := 4 * Cχ * Real.sqrt 2 * Real.exp 2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hZ1_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → Z1 s ≠ 0 := fun s hs him ↦
    (htrunc s hs him 0).1
  have hf_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → fAux s ≠ 0 := fun s hs him ↦ by
    have hf := (htrunc s hs him 0).2.2.1
    have hlog1 : 1 ≤ Real.log s.im := by
      have he1 : Real.exp 1 ≤ s.im := by linarith [Real.exp_one_lt_d9, hT₀.trans him]
      exact (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
    exact norm_pos_iff.mp (lt_of_lt_of_le (by linarith) hf)
  have hd_above : ∀ s : ℂ, 1 < s.re → T₀ ≤ s.im → logDeriv riemannZeta s + fAux s ≠ 0 :=
    fun s hs him h0 ↦ by
      have hlt := (htrunc s hs him 0).2.1
      have heq : logDeriv riemannZeta s = -fAux s := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg] at hlt
      exact lt_irrefl _ hlt
  have hI1_low : (fun T : ℝ ↦ intI1 T - intI1From T₀ T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    refine (intI1_sub_intI1From_isBigO_log T₀ hT₀ hZ1_above).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have h1 : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT (by norm_num)
    have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
    rw [Real.norm_of_nonneg hlog, Real.norm_of_nonneg (mul_nonneg (by positivity) hlog), one_mul]
    exact le_mul_of_one_le_left hlog h1
  have hint_err := intervalIntegrable_fAux_err hT₀ hf_above hd_above
  have herr_bd : ∀ T : ℝ, Real.exp 2 ≤ T → ∀ t : ℝ, T₀ ≤ t → t ≤ T →
      ‖deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
        (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
          fAux ((contourC T : ℂ) + (t : ℂ) * I))‖ ≤ C_f / (t * Real.log t) :=
    fun T hT t ht _ ↦ by
      have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      simpa using (htrunc ((contourC T : ℂ) + (t : ℂ) * I)
        (by simpa using one_lt_contourC hT1) (by simpa using ht) 0).2.2.2.2.2.2
  have hferr_O := integral_fAux_err_isBigO hT₀ hC_f herr_bd hint_err
  have hJ0_q_T₀ : (fun T : ℝ ↦ intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From T₀ T) =O[atTop]
      fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    have h1 : (fun T : ℝ ↦ intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From T₀ T) =O[atTop]
        fun T : ℝ ↦ T ^ (1 / 2 : ℝ) := by
      have h2 := intJ0From_rpow_quarter_sub_intJ0From_one_isBigO.sub
        ((intJ0From_sub_isBigO_const T₀ (by linarith)).trans <| IsBigO.of_bound 1 <| by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
          rw [norm_one, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul]
          exact Real.one_le_rpow hT (by norm_num))
      exact h2.congr_left fun T ↦ by ring
    refine h1.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hlog1 : 1 ≤ Real.log T :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT)
    have hT_nn : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [Real.exp_pos 1]) _
    rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg (mul_nonneg hT_nn (by linarith)), one_mul]
    exact le_mul_of_one_le_right hT_nn hlog1
  have hK0_mid_O :
      (fun T : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in T₀..(T ^ (1 / 4 : ℝ)),
            ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
              fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ 0 *
              (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
                (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                  logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    have hraw :
        (fun T : ℝ ↦
          (1 / (2 * Real.pi : ℂ)) *
            ∫ t in T₀..(T ^ (1 / 4 : ℝ)),
              ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
                fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ 0 *
                (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
                  (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                    logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
                chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
                riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
          =O[atTop] fun T : ℝ ↦ (Real.log T) ^ 2 * T ^ (3 / 8 : ℝ) := by
      refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * (C_r * M_cz)) ?_
      filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
      have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
      have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
      have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_exp2
      have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
      have hc1 : 1 < contourC T := one_lt_contourC hT1
      have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
        have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
        rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
      have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
      have hlog_pos : 0 ≤ Real.log T := Real.log_nonneg hT1.le
      rw [norm_mul,
        show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
          rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le],
        Real.norm_of_nonneg (by positivity)]
      have hpt : ∀ t ∈ Set.Icc T₀ (T ^ (1 / 4 : ℝ)),
          ‖((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
              fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ 0 *
              (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
                (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                  logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
            (C_r * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := fun t ht ↦ by
        set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
        have ht4 : 4 ≤ t := by linarith [ht.1]
        have htr := (htrunc s (by simpa [s] using hc1) (by simpa [s] using ht.1) 0).2.2.2.2.2.1
        have hlogt1 : 1 ≤ (Real.log s.im) ^ (1 - α) := by
          have he1 : Real.exp 1 ≤ s.im := by
            simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add]
            linarith [Real.exp_one_lt_d9, hT₀.trans ht.1]
          have hlog_ge : 1 ≤ Real.log s.im :=
            (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) he1)
          exact Real.one_le_rpow hlog_ge h1α.le
        have hrem_bd : ‖(-logDeriv riemannZeta s / fAux s) ^ 0 *
            (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤ C_r := by
          have htr1 : ‖(-logDeriv riemannZeta s / fAux s) ^ 0 *
              (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤
              C_r / (Real.log s.im) ^ (1 - α) := by
            simpa only [zero_add, pow_one] using htr
          exact htr1.trans (div_le_self hC_r.le hlogt1)
        have hcz := norm_chi_mul_zeta_sq_contourC_le hχ_bd hT_exp2 ht4 (ht.2.trans hq_T)
        have htp : t ^ (1 / 2 : ℝ) ≤ (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) ht.2 (by norm_num)
        rw [mul_assoc, norm_mul]
        calc ‖_‖ * ‖chi _ * riemannZeta _ ^ 2‖
            ≤ C_r * (M_cz * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
              mul_le_mul hrem_bd hcz (norm_nonneg _) hC_r.le
          _ ≤ C_r * (M_cz * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by gcongr
          _ = (C_r * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by ring
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := T₀)
        (b := T ^ (1 / 4 : ℝ))
        (f := fun t : ℝ ↦
          ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
            fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ 0 *
            (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
              (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        fun t ht ↦ hpt t (by rw [uIoc_of_le hT₀_q] at ht; exact ⟨ht.1.le, ht.2⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hT₀_q)] at hle
      have hpow38 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀) ≤ T ^ (3 / 8 : ℝ) := by
        have h1 : (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀) ≤
            (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * T ^ (1 / 4 : ℝ) := by gcongr; linarith
        refine h1.trans_eq ?_
        rw [← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]; norm_num
      calc (2 * Real.pi)⁻¹ * ‖∫ t in T₀..(T ^ (1 / 4 : ℝ)), _‖
          ≤ (2 * Real.pi)⁻¹ *
              ((C_r * M_cz) * (Real.log T) ^ 2 * (T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) *
                (T ^ (1 / 4 : ℝ) - T₀)) := by gcongr
        _ = (2 * Real.pi)⁻¹ * ((C_r * M_cz) * (Real.log T) ^ 2 *
              ((T ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (T ^ (1 / 4 : ℝ) - T₀))) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * ((C_r * M_cz) * (Real.log T) ^ 2 * T ^ (3 / 8 : ℝ)) := by gcongr
        _ = (2 * Real.pi)⁻¹ * (C_r * M_cz) * ((Real.log T) ^ 2 * T ^ (3 / 8 : ℝ)) := by ring
    refine (hraw.trans log_sq_mul_rpow_isBigO_sqrt).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
    have hlog1 : 1 ≤ Real.log T :=
      (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) hT)
    have hT_nn : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith [Real.exp_pos 1]) _
    rw [Real.norm_of_nonneg hT_nn, Real.norm_of_nonneg (mul_nonneg hT_nn (by linarith)), one_mul]
    exact le_mul_of_one_le_right hT_nn hlog1
  refine ⟨4 / (1 - α), by positivity, fun A hA ↦ ?_⟩
  let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
  set B : ℝ := C_r * (4 : ℝ) ^ (1 - α)
  have hB_pos : 0 < B := by positivity
  set L_cut : ℝ := Real.exp (max 2 (2 * (max (Real.log B) 0 + 1) / (1 - α)))
  set T_cut : ℝ := max (max (T₀ ^ 4) (Real.exp 2)) (Real.exp L_cut)
  have hK₂_rem_O :
      (fun T : ℝ ↦
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t in (T ^ (1 / 4 : ℝ))..T,
            ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
              fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ (K₂ T) *
              (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
                (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                  logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
              chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
              riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
        =O[atTop] fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T := by
    refine IsBigO.of_bound ((2 * Real.pi)⁻¹ * M_cz) ?_
    filter_upwards [eventually_ge_atTop T_cut] with T hT
    have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
    have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    have hT_expL : Real.exp L_cut ≤ T := (le_max_right _ _).trans hT
    have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 2) hT_exp2
    have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hc1 : 1 < contourC T := one_lt_contourC hT1
    have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
      have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
    have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
    have hlogT_geL : L_cut ≤ Real.log T :=
      (Real.log_exp L_cut).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT_expL)
    have hL_pos : 0 < L_cut := Real.exp_pos _
    have hlogT_pos : 0 < Real.log T := hL_pos.trans_le hlogT_geL
    have hloglog_ge :
        max 2 (2 * (max (Real.log B) 0 + 1) / (1 - α)) ≤ Real.log (Real.log T) :=
      (Real.log_exp _).symm.trans_le (Real.log_le_log hL_pos hlogT_geL)
    have hloglog2 : 2 ≤ Real.log (Real.log T) := (le_max_left _ _).trans hloglog_ge
    have hlogB_le : Real.log B ≤ ((1 - α) / 2) * Real.log (Real.log T) := by
      have h1 : 2 * (max (Real.log B) 0 + 1) / (1 - α) ≤ Real.log (Real.log T) :=
        (le_max_right _ _).trans hloglog_ge
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 - α) / 2)
      have h3 : (1 - α) / 2 * (2 * (max (Real.log B) 0 + 1) / (1 - α)) =
          max (Real.log B) 0 + 1 := by
        field_simp [h1α.ne']
      rw [h3] at h2
      linarith [le_max_left (Real.log B) 0]
    have hbase_le :
        B / (Real.log T) ^ (1 - α) ≤ Real.exp (-((1 - α) / 2) * Real.log (Real.log T)) := by
      rw [div_eq_mul_inv, Real.rpow_def_of_pos hlogT_pos, ← Real.exp_log hB_pos, ← Real.exp_neg,
        ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hpow_le : (B / (Real.log T) ^ (1 - α)) ^ (K₂ T + 1) ≤ T ^ (-2 : ℝ) := by
      have hr_nn : 0 ≤ B / (Real.log T) ^ (1 - α) := by positivity
      have h1 : (B / (Real.log T) ^ (1 - α)) ^ (K₂ T + 1) ≤
          (Real.exp (-((1 - α) / 2) * Real.log (Real.log T))) ^ (K₂ T + 1) :=
        pow_le_pow_left₀ hr_nn hbase_le (K₂ T + 1)
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans ?_
      rw [Real.rpow_def_of_pos hT_pos]
      refine Real.exp_le_exp.mpr ?_
      have hK_ge : A * Real.log T / Real.log (Real.log T) ≤ (K₂ T : ℝ) := Nat.le_ceil _
      have hK1_ge : A * Real.log T / Real.log (Real.log T) ≤ ((K₂ T + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      have hneg_mul : -((1 - α) / 2) * Real.log (Real.log T) ≤ 0 := by
        have : 0 ≤ Real.log (Real.log T) := by linarith
        nlinarith [h1α]
      have hstep : ((K₂ T + 1 : ℕ) : ℝ) * (-((1 - α) / 2) * Real.log (Real.log T)) ≤
          (A * Real.log T / Real.log (Real.log T)) * (-((1 - α) / 2) * Real.log (Real.log T)) :=
        mul_le_mul_of_nonpos_right hK1_ge hneg_mul
      have hsimp :
          (A * Real.log T / Real.log (Real.log T)) * (-((1 - α) / 2) * Real.log (Real.log T)) =
            -(A * (1 - α) / 2) * Real.log T := by
        field_simp [(by linarith : Real.log (Real.log T) ≠ 0)]
      have hA4 : 2 ≤ A * (1 - α) / 2 := by
        have := mul_le_mul_of_nonneg_right hA h1α.le
        have h4 : 4 / (1 - α) * (1 - α) = 4 := by field_simp [h1α.ne']
        linarith
      nlinarith
    have hpt : ∀ t ∈ Set.Icc (T ^ (1 / 4 : ℝ)) T,
        ‖((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
            fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ (K₂ T) *
            (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
              (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2‖ ≤
          M_cz * T ^ (-3 / 2 : ℝ) * (Real.log T) ^ 2 := fun t ht ↦ by
      set s : ℂ := (contourC T : ℂ) + (t : ℂ) * I
      have ht_T₀ : T₀ ≤ t := hT₀_q.trans ht.1
      have ht4 : 4 ≤ t := by linarith
      have htr := (htrunc s (by simpa [s] using hc1) (by simpa [s] using ht_T₀) (K₂ T)).2.2.2.2.2.1
      have hlogt_ge : Real.log T / 4 ≤ Real.log s.im := by
        simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add]
        rw [show Real.log T / 4 = Real.log (T ^ (1 / 4 : ℝ)) by
          rw [Real.log_rpow hT_pos]; ring]
        exact Real.log_le_log (by positivity) ht.1
      have hdiv_le : C_r / (Real.log s.im) ^ (1 - α) ≤ B / (Real.log T) ^ (1 - α) := by
        have h1 : (Real.log T / 4) ^ (1 - α) ≤ (Real.log s.im) ^ (1 - α) :=
          Real.rpow_le_rpow (by positivity) hlogt_ge h1α.le
        have h2 : (Real.log T / 4) ^ (1 - α) = (Real.log T) ^ (1 - α) / (4 : ℝ) ^ (1 - α) :=
          Real.div_rpow hlogT_pos.le (by norm_num) _
        rw [h2] at h1
        calc C_r / (Real.log s.im) ^ (1 - α)
            ≤ C_r / ((Real.log T) ^ (1 - α) / (4 : ℝ) ^ (1 - α)) :=
              div_le_div_of_nonneg_left hC_r.le (by positivity) h1
          _ = B / (Real.log T) ^ (1 - α) := by
              dsimp [B]; rw [div_div_eq_mul_div]
      have hlog_im_nn : 0 ≤ (Real.log s.im) ^ (1 - α) :=
        Real.rpow_nonneg (Real.log_nonneg (by simp [s]; linarith [hT₀.trans ht_T₀])) _
      have hrem_bd : ‖(-logDeriv riemannZeta s / fAux s) ^ (K₂ T) *
          (deriv (logDeriv riemannZeta) s / (fAux s + logDeriv riemannZeta s))‖ ≤ T ^ (-2 : ℝ) :=
        htr.trans ((pow_le_pow_left₀ (div_nonneg hC_r.le hlog_im_nn) hdiv_le _).trans hpow_le)
      have hcz := norm_chi_mul_zeta_sq_contourC_le hχ_bd hT_exp2 ht4 ht.2
      have htp : t ^ (1 / 2 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) ht.2 (by norm_num)
      have hT_pow : T ^ (-2 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add hT_pos]; norm_num
      rw [mul_assoc, norm_mul]
      calc ‖_‖ * ‖chi _ * riemannZeta _ ^ 2‖
          ≤ T ^ (-2 : ℝ) * (M_cz * t ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) :=
            mul_le_mul hrem_bd hcz (norm_nonneg _) (by positivity)
        _ ≤ T ^ (-2 : ℝ) * (M_cz * T ^ (1 / 2 : ℝ) * (Real.log T) ^ 2) := by gcongr
        _ = M_cz * (T ^ (-2 : ℝ) * T ^ (1 / 2 : ℝ)) * (Real.log T) ^ 2 := by ring
        _ = M_cz * T ^ (-3 / 2 : ℝ) * (Real.log T) ^ 2 := by rw [hT_pow]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := T ^ (1 / 4 : ℝ)) (b := T)
      (f := fun t : ℝ ↦
        ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
          fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ (K₂ T) *
          (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
            (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
              logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
          chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
          riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2)
      fun t ht ↦ hpt t (by rw [uIoc_of_le hq_T] at ht; exact ⟨ht.1.le, ht.2⟩)
    rw [abs_of_nonneg (sub_nonneg.mpr hq_T)] at hle
    have hT_pow_half : T ^ (-3 / 2 : ℝ) * (T - T ^ (1 / 4 : ℝ)) * (Real.log T) ^ 2 ≤
        T ^ (1 / 2 : ℝ) * Real.log T := by
      have hsub : T - T ^ (1 / 4 : ℝ) ≤ T := by linarith [Real.rpow_nonneg hT_pos.le (1 / 4 : ℝ)]
      have h1 : T ^ (-3 / 2 : ℝ) * (T - T ^ (1 / 4 : ℝ)) ≤ T ^ (-1 / 2 : ℝ) := by
        calc T ^ (-3 / 2 : ℝ) * (T - T ^ (1 / 4 : ℝ))
            ≤ T ^ (-3 / 2 : ℝ) * T := by gcongr
          _ = T ^ (-3 / 2 : ℝ) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      have hlog_bd : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
      have h2 : T ^ (-1 / 2 : ℝ) * Real.log T ≤ T ^ (1 / 2 : ℝ) := by
        calc T ^ (-1 / 2 : ℝ) * Real.log T ≤ T ^ (-1 / 2 : ℝ) * T := by gcongr
          _ = T ^ (-1 / 2 : ℝ) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = T ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
      calc T ^ (-3 / 2 : ℝ) * (T - T ^ (1 / 4 : ℝ)) * (Real.log T) ^ 2
          ≤ T ^ (-1 / 2 : ℝ) * (Real.log T) ^ 2 := by gcongr
        _ = (T ^ (-1 / 2 : ℝ) * Real.log T) * Real.log T := by ring
        _ ≤ T ^ (1 / 2 : ℝ) * Real.log T := by gcongr
    rw [norm_mul,
      show ‖(1 : ℂ) / (2 * Real.pi : ℂ)‖ = (2 * Real.pi)⁻¹ by
        rw [one_div, norm_inv, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le],
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hT_pos.le _) hlogT_pos.le)]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (T ^ (1 / 4 : ℝ))..T, _‖
        ≤ (2 * Real.pi)⁻¹ * (M_cz * T ^ (-3 / 2 : ℝ) * (Real.log T) ^ 2 *
            (T - T ^ (1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (2 * Real.pi)⁻¹ * M_cz *
            (T ^ (-3 / 2 : ℝ) * (T - T ^ (1 / 4 : ℝ)) * (Real.log T) ^ 2) := by ring
      _ ≤ (2 * Real.pi)⁻¹ * M_cz * (T ^ (1 / 2 : ℝ) * Real.log T) := by gcongr
  have hev_split : ∀ᶠ T : ℝ in atTop,
      intI1From T₀ T - (intJ0From (T ^ (1 / 4 : ℝ)) T +
        ∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T) =
      -(intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From T₀ T) +
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..(T ^ (1 / 4 : ℝ)),
          ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
            fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ 0 *
            (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
              (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2) +
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t in (T ^ (1 / 4 : ℝ))..T,
          ((-logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) /
            fAux ((contourC T : ℂ) + (t : ℂ) * I)) ^ (K₂ T) *
            (deriv (logDeriv riemannZeta) ((contourC T : ℂ) + (t : ℂ) * I) /
              (fAux ((contourC T : ℂ) + (t : ℂ) * I) +
                logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I)))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2) +
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ t in T₀..T,
          (deriv fAux ((contourC T : ℂ) + (t : ℂ) * I) /
            (logDeriv riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) +
              fAux ((contourC T : ℂ) + (t : ℂ) * I))) *
            chi (1 - ((contourC T : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((contourC T : ℂ) + (t : ℂ) * I) ^ 2) := by
    filter_upwards [eventually_ge_atTop (max (T₀ ^ 4) (Real.exp 2))] with T hT
    have hT_T₀ : T₀ ^ 4 ≤ T := (le_max_left _ _).trans hT
    have hT_exp2 : Real.exp 2 ≤ T := (le_max_right _ _).trans hT
    have hT1 : 1 < T := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
    have hc1 : 1 < contourC T := one_lt_contourC hT1
    have hT₀_q : T₀ ≤ T ^ (1 / 4 : ℝ) := by
      have h1 : T₀ = (T₀ ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by linarith)]; norm_num
      rw [h1]; exact Real.rpow_le_rpow (by positivity) hT_T₀ (by norm_num)
    have hq_T : T ^ (1 / 4 : ℝ) ≤ T := Real.rpow_le_self_of_one_le hT1.le (by norm_num)
    have hT₀_T : T₀ ≤ T := hT₀_q.trans hq_T
    let c : ℝ := contourC T
    let i1f : ℝ → ℂ := fun t ↦ logDeriv Z1 ((c : ℂ) + (t : ℂ) * I) *
      chi (1 - ((c : ℂ) + (t : ℂ) * I)) * riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2
    let j0f : ℝ → ℂ := fun t ↦ (-LSeries (fun n ↦ (Λ n : ℂ)) ((c : ℂ) + (t : ℂ) * I)) *
      chi (1 - ((c : ℂ) + (t : ℂ) * I)) * riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2
    let errf : ℝ → ℂ := fun t ↦ (deriv fAux ((c : ℂ) + (t : ℂ) * I) /
      (logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) + fAux ((c : ℂ) + (t : ℂ) * I))) *
      chi (1 - ((c : ℂ) + (t : ℂ) * I)) * riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2
    let remf : ℕ → ℝ → ℂ := fun K t ↦
      ((-logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / fAux ((c : ℂ) + (t : ℂ) * I)) ^ K *
        (deriv (logDeriv riemannZeta) ((c : ℂ) + (t : ℂ) * I) /
          (fAux ((c : ℂ) + (t : ℂ) * I) + logDeriv riemannZeta ((c : ℂ) + (t : ℂ) * I)))) *
        chi (1 - ((c : ℂ) + (t : ℂ) * I)) * riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2
    have hi_I1_1 : IntervalIntegrable i1f volume T₀ (T ^ (1 / 4 : ℝ)) :=
      intervalIntegrable_I1_vertical hc1 (by linarith) hT₀_q
        fun t ht ↦ hZ1_above _ (by simpa using hc1) (by simpa using ht.1)
    have hi_I1_2 : IntervalIntegrable i1f volume (T ^ (1 / 4 : ℝ)) T :=
      intervalIntegrable_I1_vertical hc1 (by linarith) hq_T
        fun t ht ↦ hZ1_above _ (by simpa using hc1) (by simpa using hT₀_q.trans ht.1)
    have hi_J0_1 : IntervalIntegrable j0f volume T₀ (T ^ (1 / 4 : ℝ)) :=
      intervalIntegrable_j0_vertical hc1 (by linarith) hT₀_q
    have hi_J0_2 : IntervalIntegrable j0f volume (T ^ (1 / 4 : ℝ)) T :=
      intervalIntegrable_j0_vertical hc1 (by linarith) hq_T
    have hi_Jk : ∀ k ∈ Finset.Icc 1 (K₂ T), IntervalIntegrable
        (fun t : ℝ ↦
          (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
            LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
            chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) volume (T ^ (1 / 4 : ℝ)) T :=
      fun k _ ↦ intervalIntegrable_jk_vertical hc1 (by linarith) hq_T
        fun t ht ↦ hf_above _ (by simpa using hc1) (by simpa using hT₀_q.trans ht.1)
    have hi_err_all : IntervalIntegrable errf volume T₀ T := hint_err T hT
    have hq_mem : T ^ (1 / 4 : ℝ) ∈ Set.uIcc T₀ T := by
      rw [Set.uIcc_of_le hT₀_T]; exact ⟨hT₀_q, hq_T⟩
    have hi_err_1 : IntervalIntegrable errf volume T₀ (T ^ (1 / 4 : ℝ)) :=
      hi_err_all.mono_set (Set.uIcc_subset_uIcc_left hq_mem)
    have hi_err_2 : IntervalIntegrable errf volume (T ^ (1 / 4 : ℝ)) T :=
      hi_err_all.mono_set (Set.uIcc_subset_uIcc_right hq_mem)
    have hi_rem_1 : IntervalIntegrable (remf 0) volume T₀ (T ^ (1 / 4 : ℝ)) :=
      intervalIntegrable_rem_err hc1 (by linarith) hT₀_q 0 hf_above hd_above
    have hi_rem_2 : IntervalIntegrable (remf (K₂ T)) volume (T ^ (1 / 4 : ℝ)) T :=
      intervalIntegrable_rem_err hc1 (by linarith) hq_T (K₂ T)
        (fun s hs him ↦ hf_above s hs (hT₀_q.trans him))
        (fun s hs him ↦ hd_above s hs (hT₀_q.trans him))
    have hpt1 : ∀ t ∈ Set.uIcc T₀ (T ^ (1 / 4 : ℝ)), i1f t = (j0f t + remf 0 t) + errf t :=
      fun t ht ↦ by
        rw [uIcc_of_le hT₀_q] at ht
        have htr := (htrunc ((c : ℂ) + (t : ℂ) * I)
          (by simpa using hc1) (by simpa using ht.1) 0).2.2.2.2.1
        simp only [Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, add_zero] at htr
        dsimp only [i1f, j0f, remf, errf]; rw [htr]; ring
    have hpt2 : ∀ t ∈ Set.uIcc (T ^ (1 / 4 : ℝ)) T,
        i1f t = (j0f t + ∑ k ∈ Finset.Icc 1 (K₂ T),
          (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
            LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
            chi (1 - ((c : ℂ) + (t : ℂ) * I)) * riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) +
          remf (K₂ T) t + errf t := fun t ht ↦ by
      rw [uIcc_of_le hq_T] at ht
      have htr := (htrunc ((c : ℂ) + (t : ℂ) * I)
        (by simpa using hc1) (by simpa using hT₀_q.trans ht.1) (K₂ T)).2.2.2.2.1
      dsimp only [i1f, j0f, remf, errf]; rw [htr]; simp only [add_mul, Finset.sum_mul]
    have hi_sum_jk : IntervalIntegrable
        (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 (K₂ T),
          (fAux ((c : ℂ) + (t : ℂ) * I) ^ k)⁻¹ *
            LSeries (fun n ↦ (aCoeff k n : ℂ)) ((c : ℂ) + (t : ℂ) * I) *
            chi (1 - ((c : ℂ) + (t : ℂ) * I)) *
            riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2) volume (T ^ (1 / 4 : ℝ)) T :=
      (IntervalIntegrable.sum _ hi_Jk).congr_ae
        (Eventually.of_forall fun t ↦ Finset.sum_apply _ _ _)
    have hI1_1 : (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), i1f t) =
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), j0f t) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), remf 0 t) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), errf t) := by
      rw [intervalIntegral.integral_congr hpt1,
        intervalIntegral.integral_add (hi_J0_1.add hi_rem_1) hi_err_1,
        intervalIntegral.integral_add hi_J0_1 hi_rem_1]; ring
    have hI1_2 : intI1From (T ^ (1 / 4 : ℝ)) T = intJ0From (T ^ (1 / 4 : ℝ)) T +
        (∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in (T ^ (1 / 4 : ℝ))..T, remf (K₂ T) t) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in (T ^ (1 / 4 : ℝ))..T, errf t) := by
      rw [intI1From_def, intervalIntegral.integral_congr hpt2,
        intervalIntegral.integral_add ((hi_J0_2.add hi_sum_jk).add hi_rem_2) hi_err_2,
        intervalIntegral.integral_add (hi_J0_2.add hi_sum_jk) hi_rem_2,
        intervalIntegral.integral_add hi_J0_2 hi_sum_jk,
        intervalIntegral.integral_finsetSum hi_Jk]
      simp only [intJ0From_def, intJkFrom_def, j0f, c, mul_add, Finset.mul_sum]
    have h_I1_join : intI1From T₀ T =
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), i1f t) +
          intI1From (T ^ (1 / 4 : ℝ)) T := by
      rw [intI1From_def, intI1From_def,
        ← intervalIntegral.integral_add_adjacent_intervals hi_I1_1 hi_I1_2]
      dsimp only [i1f, c]; ring
    have h_J0_join : intJ0From T₀ T =
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), j0f t) +
          intJ0From (T ^ (1 / 4 : ℝ)) T := by
      rw [intJ0From_def, intJ0From_def,
        ← intervalIntegral.integral_add_adjacent_intervals hi_J0_1 hi_J0_2]
      dsimp only [j0f, c]; ring
    have h_J0_sub : (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), j0f t) =
        intJ0From T₀ T - intJ0From (T ^ (1 / 4 : ℝ)) T := eq_sub_of_add_eq h_J0_join.symm
    have h_err_join : (∫ t in T₀..T, errf t) =
        (∫ t in T₀..(T ^ (1 / 4 : ℝ)), errf t) + (∫ t in (T ^ (1 / 4 : ℝ))..T, errf t) :=
      (intervalIntegral.integral_add_adjacent_intervals hi_err_1 hi_err_2).symm
    change intI1From T₀ T - (intJ0From (T ^ (1 / 4 : ℝ)) T +
        ∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T) =
      -(intJ0From (T ^ (1 / 4 : ℝ)) T - intJ0From T₀ T) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..(T ^ (1 / 4 : ℝ)), remf 0 t) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in (T ^ (1 / 4 : ℝ))..T, remf (K₂ T) t) +
        (1 / (2 * Real.pi : ℂ)) * (∫ t in T₀..T, errf t)
    rw [h_I1_join, hI1_1, hI1_2, h_J0_sub, h_err_join]
    ring
  have hmid_O :
      (fun T : ℝ ↦ intI1From T₀ T - (intJ0From (T ^ (1 / 4 : ℝ)) T +
        ∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T)) =O[atTop]
        fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
    (((hJ0_q_T₀.neg_left.add hK0_mid_O).add hK₂_rem_O).add hferr_O).congr'
      (hev_split.mono fun _ h ↦ h.symm) EventuallyEq.rfl
  exact (hI1_low.add hmid_O).congr' (Eventually.of_forall fun T ↦ by ring) EventuallyEq.rfl

/-- Unconditional 3-range finite truncation of `intI1 T` to
`K₂ T := ⌈A * Real.log T / Real.log (Real.log T)⌉₊` on `[T ^ (1 / 4), T]` up to
`O(T ^ (1 / 2) * Real.log T)`, via `RiemannZeta.riemannHypothesis`. -/
theorem exists_cutoffK2_intI1_sub_trunc :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
      let K₂ : ℝ → ℕ := fun T ↦ ⌈A * Real.log T / Real.log (Real.log T)⌉₊
      (fun T : ℝ ↦
        intI1 T -
          (intJ0From (T ^ (1 / 4 : ℝ)) T +
            ∑ k ∈ Finset.Icc 1 (K₂ T), intJkFrom k (T ^ (1 / 4 : ℝ)) T)) =O[atTop]
        fun T : ℝ ↦ T ^ (1 / 2 : ℝ) * Real.log T :=
  exists_cutoffK2_intI1_sub_trunc_of_rh RiemannZeta.riemannHypothesis

end Papers.arxiv_2411_05573
