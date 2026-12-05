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

public import Papers.arxiv_2411_08364.Defs

import PaperLib.Analysis.Complex.LittlewoodRectangle.Backlund
import PaperLib.Analysis.Complex.LittlewoodRectangle.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Papers.arxiv_2411_08364.CriticalZeroFactor
import Papers.arxiv_2411_08364.DirichletEstimates
import Papers.arxiv_2411_08364.GammaArgument
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.Rectangle
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Meromorphic.Counting.Basic
import TauCeti.Analysis.Meromorphic.Counting.Jensen
import TauCeti.Analysis.Meromorphic.Divisor

/-!
# Critical-Line Lower Bound for Zeros of $\zeta_N(s)$

This module establishes Theorem 1.5 of Roy and You (`arXiv:2411.08364`,
Section 6): for a general Dirichlet series with real coefficients, there exist $T_0, U_0, C > 0$
with $U_0 = 4$ such that for all $N \ge 2$, $T \ge T_0$, and $U \ge U_0$,
$$N_{0,0}(T, U) \ge \frac{A}{\pi}\bigl((T + U)\log(T + U) - T\log T\bigr) - C U \log N.$$

## Source correspondence & errata

* `main.tex`: Theorem 1.5 (`\label{Critical Zero}`,
  `main.tex:260-263`) and Section 6 (`main.tex:760-861`) give `critical_zero_lower_bound`.
* Erratum repair: Theorem 1.5 omits a positive lower bound on $U$ (disproved for small $U > 0$
  by `errata_critical_zero_small_U` in `Sharpness.lean`). We formalize the sharp repair $U \ge 4$
  using exact divisor factorization $F_N = Q e^L$ near $\mathrm{Re}(s) = \delta/2$, Jensen's
  bound, and Backlund's horizontal argument bound.
-/

public section

namespace Papers.arxiv_2411_08364

open Complex Filter Metric Set Topology
open scoped Interval

namespace GeneralDirichletSeries

/-! ### 1. Shared Analytic and Rectangle Utilities -/

private lemma re_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
private lemma im_ofReal_add_mul_I (x y : ℝ) : ((x : ℂ) + (y : ℂ) * I).im = y := by simp

private lemma mem_rectangle_ofReal_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {z : ℂ} :
    z ∈ Rectangle ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I) ↔
      z.re ∈ Icc a b ∧ z.im ∈ Icc c d := by
  simp [Complex.Rectangle, mem_reProdIm, uIcc_of_le hab, uIcc_of_le hcd]

private lemma finite_zeros_F_of_isCompact (d : GeneralDirichletSeries) {N : ℕ} {σ₀ : ℝ}
    (hF_ne0 : d.F N (σ₀ : ℂ) ≠ 0) {S : Set ℂ} (hS : IsCompact S) :
    {z ∈ S | d.F N z = 0}.Finite :=
  AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact (d.analyticOnNhd_F N)
    isPreconnected_univ (Set.mem_univ (σ₀ : ℂ)) hF_ne0 hS (Set.subset_univ _)

private lemma finite_inter_support_divisor {f : ℂ → ℂ} {U R : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hRU : R ⊆ U) (hfin : {z ∈ R | f z = 0}.Finite) :
    (R ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite :=
  hfin.subset fun z ⟨hzR, hnz⟩ ↦ ⟨hzR, by
    have hzu := hRU hzR
    rw [Function.mem_support, hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf z hzu) hzu,
      Int.toNat_natCast] at hnz
    exact not_not.mp fun h0 ↦
      hnz (by simp [analyticOrderNatAt, (hf z hzu).analyticOrderAt_eq_zero.mpr h0])⟩

private lemma zeroCount_coe_finset_eq {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (S : Finset ℂ) (hSU : (S : Set ℂ) ⊆ U) :
    TauCeti.zeroCount f U (S : Set ℂ) = ∑ ρ ∈ S, analyticOrderNatAt f ρ := by
  rw [TauCeti.zeroCount_def, finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun ρ hρ ↦ by
    rw [hf.meromorphicOn.divisor_eq_analyticOrderNatAt (hf ρ (hSU hρ)) (hSU hρ),
      Int.toNat_natCast]

private lemma one_le_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) {s₀ z : ℂ} (hs₀ : s₀ ∈ U) (hne : f s₀ ≠ 0)
    (hz : z ∈ U) (hz0 : f z = 0) : 1 ≤ analyticOrderNatAt f z := by
  have htop : analyticOrderAt f z ≠ ⊤ := hf.analyticOrderAt_ne_top_of_isPreconnected
    hU hs₀ hz (by rw [(hf s₀ hs₀).analyticOrderAt_eq_zero.mpr hne]; simp)
  have hne0 := mt (hf z hz).analyticOrderAt_eq_zero.mp (not_not.mpr hz0)
  exact Nat.pos_of_ne_zero fun h0 ↦ hne0 (by rw [← Nat.cast_analyticOrderNatAt htop, h0]; simp)

private lemma log_rpow_div_norm_le {C_F c₀ E w : ℝ} {N : ℕ} (hC_F : 0 < C_F) (hc₀ : 0 < c₀)
    (hN : 2 ≤ N) (hw_ge : c₀ ≤ w) :
    Real.log (((C_F + 1) * (N : ℝ) ^ E) / w) ≤
      E * Real.log (N : ℝ) + |Real.log ((C_F + 1) / c₀)| := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have hM_pos : 0 < (C_F + 1) * (N : ℝ) ^ E := by positivity
  have h1 : Real.log (((C_F + 1) * (N : ℝ) ^ E) / w) ≤
      Real.log (((C_F + 1) / c₀) * (N : ℝ) ^ E) := by
    rw [← mul_div_right_comm]
    exact Real.log_le_log (div_pos hM_pos (hc₀.trans_le hw_ge))
      (div_le_div_of_nonneg_left hM_pos.le hc₀ hw_ge)
  rw [Real.log_mul (div_pos (by positivity) hc₀).ne' (Real.rpow_pos_of_pos hN_pos _).ne',
    Real.log_rpow hN_pos] at h1
  linarith only [h1, le_abs_self (Real.log ((C_F + 1) / c₀))]

private lemma isArgLift_prod_pow_mul_exp {f L : ℂ → ℂ} {V' : Set ℂ}
    {S : Finset ℂ} {m : ℂ → ℕ} {γ : ℝ → ℂ} {a b : ℝ} (hL_diff : DifferentiableOn ℂ L V')
    (hf_eq : ∀ s ∈ V', f s = (∏ ρ ∈ S, (s - ρ) ^ m ρ) * Complex.exp (L s))
    (hγ_cont : ContinuousOn γ (Icc a b)) (hγ_V' : ∀ t ∈ Icc a b, γ t ∈ V')
    (hγ_slit : ∀ ρ ∈ S, ∀ t ∈ Icc a b, γ t - ρ ∈ Complex.slitPlane) :
    Complex.IsArgLift (f ∘ γ) a b
      (fun t ↦ (∑ ρ ∈ S, (m ρ : ℝ) * (γ t - ρ).arg) + (L (γ t)).im) :=
  ((Complex.isArgLift_prod_pow S (fun ρ t ↦ γ t - ρ) m (fun ρ t ↦ (γ t - ρ).arg) a b
      fun ρ hρ ↦ Complex.isArgLift_arg_of_mapsTo_slitPlane
        (hγ_cont.sub continuousOn_const) fun t ht ↦ hγ_slit ρ hρ t ht).mul
    (isArgLift_exp_comp (hL_diff.continuousOn.comp hγ_cont hγ_V'))).congr
    fun t ht ↦ (hf_eq (γ t) (hγ_V' t ht)).symm

/-! ### 2. Boundary-Zero-Free Subinterval Shrinking and Jensen Bound -/

private theorem exists_zeroFree_subinterval_F (d : GeneralDirichletSeries) {σ₀ : ℝ}
    (hF_nz_right : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re → d.F N s ≠ 0)
    {N : ℕ} (hN : 2 ≤ N) {T U : ℝ} (hT : 4 ≤ T) (hU : 4 ≤ U) :
    ∃ T₁ T₂ : ℝ,
      T < T₁ ∧ T₁ < T + 1 / 2 ∧ T + U - 1 / 2 < T₂ ∧ T₂ < T + U ∧
      2 ≤ T₂ - T₁ ∧ T₂ - T₁ ≤ U ∧
      (∀ σ ∈ Icc (d.δ / 2) σ₀, d.F N ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0) ∧
      (∀ σ ∈ Icc (d.δ / 2) σ₀, d.F N ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0) ∧
      ((T + U) * Real.log (T + U) - T * Real.log T) -
        (T₂ * Real.log T₂ - T₁ * Real.log T₁) ≤ 2 := by
  have hlogTU_pos : 0 < Real.log (T + U) := Real.log_pos (by linarith)
  let δ_T : ℝ := min (1 / 2) (1 / (Real.log (T + U) + 1))
  have hδ_T_pos : 0 < δ_T := lt_min (by norm_num) (by positivity)
  have hδ_T_le : δ_T ≤ 1 / 2 := min_le_left _ _
  have hF_ne0 : d.F N (σ₀ : ℂ) ≠ 0 := hF_nz_right hN (σ₀ : ℂ) (by simp)
  have hchoose : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b,
      ∀ σ ∈ Icc (d.δ / 2) σ₀, d.F N ((σ : ℂ) + (t : ℂ) * I) ≠ 0 := fun a b hab ↦ by
    have hfin := d.finite_zeros_F_of_isCompact hF_ne0 (isCompact_Icc.reProdIm isCompact_Icc)
      (S := Icc (d.δ / 2) σ₀ ×ℂ Icc a b)
    obtain ⟨t, ht_ioo, ht_nmem⟩ := ((Ioo_infinite hab).sdiff (hfin.image Complex.im)).nonempty
    exact ⟨t, ht_ioo, fun σ hσ h0 ↦ ht_nmem ⟨(σ : ℂ) + (t : ℂ) * I,
      ⟨⟨by simpa using hσ, by simpa using Ioo_subset_Icc_self ht_ioo⟩, h0⟩, by simp⟩⟩
  obtain ⟨T₁, hT₁_mem, hT₁_nz⟩ := hchoose T (T + δ_T) (by linarith)
  obtain ⟨T₂, hT₂_mem, hT₂_nz⟩ := hchoose (T + U - δ_T) (T + U) (by linarith)
  have hmvt : ∀ u v : ℝ, 4 ≤ u → u < v → v ≤ T + U → v - u ≤ δ_T →
      v * Real.log v - u * Real.log u ≤ 1 := fun u v hu huv hv_le hdiff ↦
    (mul_log_sub_mul_log_le_of_sub_le hu huv hv_le).trans
      ((mul_le_mul_of_nonneg_left (hdiff.trans (min_le_right _ _)) (by positivity)).trans_eq
        (mul_one_div_cancel (by positivity)))
  have hmvt1 := hmvt T T₁ hT hT₁_mem.1 (by linarith [hT₁_mem.2, hδ_T_le])
    (by linarith [hT₁_mem.2])
  have hmvt2 := hmvt T₂ (T + U) (by linarith [hT₂_mem.1, hδ_T_le]) hT₂_mem.2 le_rfl
    (by linarith [hT₂_mem.1])
  exact ⟨T₁, T₂, hT₁_mem.1, by linarith [hT₁_mem.2, hδ_T_le], by linarith [hT₂_mem.1, hδ_T_le],
    hT₂_mem.2, by linarith [hT₁_mem.2, hT₂_mem.1, hδ_T_le], by linarith [hT₁_mem.1, hT₂_mem.2],
    hT₁_nz, hT₂_nz, by linarith⟩

private theorem zeroCount_F_rectangle_le (d : GeneralDirichletSeries)
    {σ₀ c₀ : ℝ} (hσ₀ : d.δ / 2 + 2 ≤ σ₀) (hc₀ : 0 < c₀)
    (hc₀_bd : ∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, c₀ ≤ ‖d.F N ((σ₀ : ℂ) + (t : ℂ) * I)‖) :
    ∃ C_J : ℝ, 0 < C_J ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T₁ T₂ U : ℝ}, 4 ≤ U → T₁ ≤ T₂ → T₂ - T₁ ≤ U →
        (TauCeti.zeroCount (d.F N) Set.univ
          (Rectangle ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I) ((σ₀ : ℂ) + (T₂ : ℂ) * I)) : ℝ) ≤
          C_J * (U * Real.log (N : ℝ)) := by
  obtain ⟨C_F, μ, ν, hC_F, hμ, hν, hF⟩ := d.exists_norm_F_rpow_bound
  let K_re : ℝ := |σ₀| + 2 * (σ₀ - d.δ / 2) + 2
  have hK_re : 0 < K_re := by dsimp [K_re]; linarith [abs_nonneg σ₀]
  let K_c : ℝ := |Real.log ((C_F + 1) / c₀)|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_J : ℝ := (μ + (μ * K_re + ν) / 4 + K_c / (4 * Real.log 2)) / Real.log 2 + 1
  refine ⟨C_J, by positivity, fun {N} hN {T₁ T₂ U} hU hT₁₂ hT_diff ↦ ?_⟩
  let c : ℂ := (σ₀ : ℂ) + (((T₁ + T₂) / 2 : ℝ) : ℂ) * I
  let r₀ : ℝ := (σ₀ - d.δ / 2) + U / 2 + 1
  let R : ℝ := 2 * r₀
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  let M : ℝ := (C_F + 1) * (N : ℝ) ^ (μ * U + (μ * K_re + ν))
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hM_ge1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hN1 (by positivity))
  have hrect_sub : Rectangle ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I) ((σ₀ : ℂ) + (T₂ : ℂ) * I) ⊆
      Metric.closedBall c r₀ := fun z hz ↦ by
    obtain ⟨hre, him⟩ := (mem_rectangle_ofReal_iff (by linarith) hT₁₂).mp hz
    have htri := (Complex.re_add_im (z - c)) ▸
      norm_add_le ((z - c).re : ℂ) (((z - c).im : ℂ) * I)
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      sub_re, sub_im, re_ofReal_add_mul_I, im_ofReal_add_mul_I, c] at htri
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hdx : |z.re - σ₀| ≤ σ₀ - d.δ / 2 := abs_le.mpr ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hdy : |z.im - (T₁ + T₂) / 2| ≤ U / 2 :=
      abs_le.mpr ⟨by linarith [him.1], by linarith [him.2]⟩
    exact htri.trans (by dsimp [r₀]; linarith only [hdx, hdy])
  have hbd : ∀ z ∈ Metric.sphere c R, ‖d.F N z‖ ≤ M := fun z hz ↦ by
    have hdist : ‖z - c‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have h1 : |z.re - σ₀| ≤ R := hdist ▸ by simpa [c] using Complex.abs_re_le_norm (z - c)
    have h2 := abs_add_le σ₀ (z.re - σ₀); simp only [add_sub_cancel] at h2
    have hz_re : |z.re| ≤ K_re + U := by dsimp [K_re, R, r₀] at h1 ⊢; linarith
    have hexp : μ * |z.re| + ν ≤ μ * U + (μ * K_re + ν) := by nlinarith
    exact (hF N (by omega) z).1.trans (by dsimp [M]; gcongr; linarith)
  have hFc_ge : c₀ ≤ ‖d.F N c‖ := hc₀_bd hN ((T₁ + T₂) / 2)
  have hjen := ((d.analyticOnNhd_F N).mono (Set.subset_univ _)).zeroCount_le
    hr₀ (by linarith : r₀ < R) hM_ge1 (norm_pos_iff.mp (hc₀.trans_le hFc_ge)) hbd Set.univ hrect_sub
  rw [show R / r₀ = 2 by dsimp [R]; exact mul_div_cancel_right₀ 2 hr₀.ne'] at hjen
  have hlog_le := log_rpow_div_norm_le hC_F hc₀ hN hFc_ge (E := μ * U + (μ * K_re + ν))
  have ha := absorb_into_U_log_N hN hU (a := μ)
    (add_nonneg (mul_nonneg hμ.le hK_re.le) hν.le) (c := 0) (d := K_c) le_rfl (abs_nonneg _)
  simp only [zero_mul, add_zero, zero_div] at ha
  have hU_logN : 0 ≤ U * Real.log (N : ℝ) := mul_nonneg (by linarith) (Real.log_nonneg hN1)
  have hstep : ((μ * U + (μ * K_re + ν)) * Real.log (N : ℝ) + K_c) / Real.log 2 ≤
      ((μ + (μ * K_re + ν) / 4 + K_c / (4 * Real.log 2)) / Real.log 2) *
        (U * Real.log (N : ℝ)) := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith only [ha]) hlog2_pos.le
  refine (by simpa using hjen : (_ : ℝ) ≤ Real.log (M / ‖d.F N c‖) / Real.log 2).trans
    ((div_le_div_of_nonneg_right hlog_le hlog2_pos.le).trans (hstep.trans
      (mul_le_mul_of_nonneg_right (by dsimp [C_J]; linarith) hU_logN)))

/-! ### 3. Backlund Horizontal Bound and Divisor Factorization on $V'$ -/

private theorem abs_sub_argLift_F_horiz_le (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    {σ₀ c₀ : ℝ} (hσ₀ : d.δ / 2 + 2 ≤ σ₀) (hc₀ : 0 < c₀)
    (hc₀_bd : ∀ {N : ℕ}, 2 ≤ N → ∀ t : ℝ, c₀ ≤ ‖d.F N ((σ₀ : ℂ) + (t : ℂ) * I)‖) :
    ∃ C_B : ℝ, 0 < C_B ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {a T : ℝ}, d.δ / 2 ≤ a → a ≤ σ₀ →
        (∀ x ∈ Icc a σ₀, d.F N ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
        ∀ {θ : ℝ → ℝ}, Complex.IsArgLift (fun x ↦ d.F N ((x : ℂ) + (T : ℂ) * I)) a σ₀ θ →
        |θ σ₀ - θ a| ≤ C_B * Real.log (N : ℝ) := by
  obtain ⟨C_F, μ, ν, hC_F, hμ, hν, hF⟩ := d.exists_norm_F_rpow_bound
  let r : ℝ := σ₀ - d.δ / 2
  let R : ℝ := 2 * r
  have hr : 0 < r := by dsimp [r]; linarith
  let K_c : ℝ := |Real.log ((C_F + 1) / c₀)|
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_B : ℝ :=
    ((μ * (|σ₀| + R) + ν + K_c / Real.log 2) / Real.log 2) * Real.pi + Real.pi / Real.log 2 + 1
  refine ⟨C_B, by positivity [Real.pi_pos], fun {N} hN {a T} ha_lo ha_hi hnz {θ} hθ ↦ ?_⟩
  let z₀ : ℂ := d.F N ((σ₀ : ℂ) + (T : ℂ) * I)
  let α : ℝ := z₀.arg
  let h_ext : ℂ → ℂ := fun s ↦ (1 / 2 : ℂ) *
    (d.F N (s + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
     d.F N (s - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I))
  have hh_an : AnalyticOnNhd ℂ h_ext (Metric.closedBall (σ₀ : ℂ) R) := fun s _ ↦
    analyticAt_const.mul ((((d.analyticOnNhd_F N _ (Set.mem_univ _)).comp
        (analyticAt_id.add analyticAt_const)).mul analyticAt_const).add
      (((d.analyticOnNhd_F N _ (Set.mem_univ _)).comp
        (analyticAt_id.sub analyticAt_const)).mul analyticAt_const))
  have hmatch_all : ∀ x : ℝ, h_ext (x : ℂ) =
      ((d.F N ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)).re : ℂ) := fun x ↦ by
    have hc : starRingEnd ℂ (d.F N ((x : ℂ) + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I)) =
        d.F N ((x : ℂ) - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I) := by
      rw [map_mul, ← d.F_conj_of_isRealCoeff hreal, ← Complex.exp_conj]
      simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
    dsimp only [h_ext]; rw [← hc, Complex.add_conj]; push_cast; ring
  have hhc_norm : c₀ ≤ ‖h_ext (σ₀ : ℂ)‖ := by
    have hpol : z₀ * Complex.exp (-(α : ℂ) * I) = (‖z₀‖ : ℂ) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z₀]
      rw [mul_assoc, ← Complex.exp_add, show (α : ℂ) * I + -(α : ℂ) * I = 0 by ring,
        Complex.exp_zero, mul_one]
    rw [hmatch_all σ₀]; change c₀ ≤ ‖(((z₀ * Complex.exp (-(α : ℂ) * I)).re : ℝ) : ℂ)‖
    rw [hpol, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact hc₀_bd hN T
  let M : ℝ := (C_F + 1) * (N : ℝ) ^ (μ * (|σ₀| + R) + ν)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hM_ge1 : 1 ≤ M :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hN1 (by positivity))
  have hh_bd : ∀ z ∈ Metric.sphere (σ₀ : ℂ) R, ‖h_ext z‖ ≤ M := fun z hz ↦ by
    have hdist : ‖z - (σ₀ : ℂ)‖ = R := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
    have h1 : |z.re - σ₀| ≤ R := hdist ▸ by simpa using Complex.abs_re_le_norm (z - (σ₀ : ℂ))
    have h2 := abs_add_le σ₀ (z.re - σ₀); simp only [add_sub_cancel] at h2
    have hz_re : |z.re| ≤ |σ₀| + R := by linarith
    have hb_pm : ∀ ε α' : ℝ, ‖d.F N (z + (ε : ℂ) * I) * Complex.exp ((α' : ℂ) * I)‖ ≤
        C_F * (N : ℝ) ^ (μ * (|σ₀| + R) + ν) := fun ε α' ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      refine (hF N (by omega) _).1.trans ?_
      rw [show (z + (ε : ℂ) * I).re = z.re by simp]; gcongr
    have htri : ‖d.F N (z + (T : ℂ) * I) * Complex.exp (-(α : ℂ) * I) +
        d.F N (z - (T : ℂ) * I) * Complex.exp ((α : ℂ) * I)‖ ≤
        2 * (C_F * (N : ℝ) ^ (μ * (|σ₀| + R) + ν)) := by
      have hT1 := hb_pm T (-α); have hT2 := hb_pm (-T) α
      rw [show ((-α : ℝ) : ℂ) * I = -(α : ℂ) * I by push_cast; ring] at hT1
      rw [show z + ((-T : ℝ) : ℂ) * I = z - (T : ℂ) * I by push_cast; ring] at hT2
      exact (norm_add_le _ _).trans (by linarith)
    dsimp only [h_ext]
    rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    have hM_ge_CF : C_F * (N : ℝ) ^ (μ * (|σ₀| + R) + ν) ≤ M := by dsimp [M]; gcongr; linarith
    linarith
  have hsub : ∀ x ∈ Icc a σ₀, (x : ℂ) ∈ Metric.closedBall (σ₀ : ℂ) r := fun x hx ↦ by
    rw [Metric.mem_closedBall, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_le]; dsimp [r]; constructor <;> linarith [hx.1, hx.2]
  have hback := Complex.abs_sub_argLift_le_backlund ha_hi hr (by linarith : r < R) hM_ge1
    (fun x _ ↦ d.analyticOnNhd_F N _ (Set.mem_univ _)) hnz hθ hh_an
    (norm_pos_iff.mp (hc₀.trans_le hhc_norm)) hh_bd hsub (fun x _ ↦ hmatch_all x)
  rw [show R / r = 2 by dsimp [R]; exact mul_div_cancel_right₀ 2 hr.ne'] at hback
  have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hN)
  have hscale : ∀ x : ℝ, 0 ≤ x → x ≤ (x / Real.log 2) * Real.log (N : ℝ) := fun x hx ↦ by
    simpa [mul_div_assoc', div_mul_eq_mul_div] using
      mul_le_mul_of_nonneg_left ((one_le_div hlog2_pos).mpr hlogN_ge) hx
  have hlog_le : Real.log (M / ‖h_ext (σ₀ : ℂ)‖) ≤
      (μ * (|σ₀| + R) + ν + K_c / Real.log 2) * Real.log (N : ℝ) :=
    (log_rpow_div_norm_le hC_F hc₀ hN hhc_norm (E := μ * (|σ₀| + R) + ν)).trans
      (by linarith [hscale K_c (abs_nonneg _)])
  have h1 : (((μ * (|σ₀| + R) + ν + K_c / Real.log 2) * Real.log (N : ℝ)) /
      Real.log 2 + 1) * Real.pi ≤ C_B * Real.log (N : ℝ) := by
    have hAB : (((μ * (|σ₀| + R) + ν + K_c / Real.log 2) * Real.log (N : ℝ)) /
        Real.log 2 + 1) * Real.pi =
      C_B * Real.log (N : ℝ) - ((Real.pi / Real.log 2) * Real.log (N : ℝ) - Real.pi) -
        Real.log (N : ℝ) := by dsimp [C_B]; ring
    linarith only [hAB, hscale Real.pi Real.pi_pos.le, hlog2_pos.le.trans hlogN_ge]
  exact hback.trans ((mul_le_mul_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right hlog_le hlog2_pos.le) le_rfl)
    Real.pi_pos.le).trans h1)

private theorem exists_divisor_factorization_F (d : GeneralDirichletSeries)
    {σ₀ C_J C_B : ℝ} (hσ₀ : d.δ / 2 + 2 ≤ σ₀) (hC_B : 0 < C_B)
    (hF_nz_right : ∀ {N : ℕ}, 2 ≤ N → ∀ s : ℂ, σ₀ ≤ s.re → d.F N s ≠ 0)
    (hR_arg : ∀ {N : ℕ}, 2 ≤ N → ∀ {T₁ T₂ : ℝ}, T₁ ≤ T₂ → ∀ {θ : ℝ → ℝ},
      Complex.IsArgLift (fun t ↦ d.F N ((σ₀ : ℂ) + (t : ℂ) * I)) T₁ T₂ θ →
      |θ T₂ - θ T₁| ≤ Real.log (d.lam 2) * (T₂ - T₁) + Real.pi)
    (hJ : ∀ {N : ℕ}, 2 ≤ N → ∀ {T₁ T₂ U : ℝ}, 4 ≤ U → T₁ ≤ T₂ → T₂ - T₁ ≤ U →
      (TauCeti.zeroCount (d.F N) Set.univ
        (Rectangle ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I) ((σ₀ : ℂ) + (T₂ : ℂ) * I)) : ℝ) ≤
        C_J * (U * Real.log (N : ℝ)))
    (hB : ∀ {N : ℕ}, 2 ≤ N → ∀ {a T : ℝ}, d.δ / 2 ≤ a → a ≤ σ₀ →
      (∀ x ∈ Icc a σ₀, d.F N ((x : ℂ) + (T : ℂ) * I) ≠ 0) →
      ∀ {θ : ℝ → ℝ}, Complex.IsArgLift (fun x ↦ d.F N ((x : ℂ) + (T : ℂ) * I)) a σ₀ θ →
      |θ σ₀ - θ a| ≤ C_B * Real.log (N : ℝ))
    {N : ℕ} (hN : 2 ≤ N) {T₁ T₂ U : ℝ} (hU : 4 ≤ U) (hT₁₂ : 2 ≤ T₂ - T₁) (hT_diff : T₂ - T₁ ≤ U)
    (hT₁_nz : ∀ σ ∈ Icc (d.δ / 2) σ₀, d.F N ((σ : ℂ) + (T₁ : ℂ) * I) ≠ 0)
    (hT₂_nz : ∀ σ ∈ Icc (d.δ / 2) σ₀, d.F N ((σ : ℂ) + (T₂ : ℂ) * I) ≠ 0) :
    ∃ (S₀ : Finset ℂ) (V' : Set ℂ) (L : ℂ → ℂ),
      IsOpen V' ∧ DifferentiableOn ℂ L V' ∧
      (∃ ε' : ℝ, 0 < ε' ∧ d.δ / 2 + ε' < σ₀ ∧
        (Icc (d.δ / 2) (d.δ / 2 + ε') ×ℂ Icc T₁ T₂) ⊆ V') ∧
      (∀ ρ ∈ S₀, ρ.re = d.δ / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧ d.F N ρ = 0) ∧
      (∀ s ∈ V', d.F N s =
        (∏ ρ ∈ S₀, (s - ρ) ^ analyticOrderNatAt (d.F N) ρ) * Complex.exp (L s)) ∧
      (∀ t ∈ Ioo T₁ T₂,
        (∀ ρ ∈ S₀, ρ.im ≠ t) → d.F N ((d.δ / 2 : ℝ) + (t : ℂ) * I) ≠ 0) ∧
      ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) ≤ C_J * (U * Real.log (N : ℝ)) ∧
      -(2 * Real.pi * C_J + 2 * C_B + Real.log (d.lam 2) / Real.log 2 +
          Real.pi / (4 * Real.log 2)) * (U * Real.log (N : ℝ)) -
        Real.pi * ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) - 1 ≤
        (L ((d.δ / 2 : ℝ) + (T₂ : ℂ) * I)).im - (L ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I)).im := by
  classical
  have hT₁_lt_T₂ : T₁ < T₂ := by linarith only [hT₁₂]
  have hT₁_le_T₂ : T₁ ≤ T₂ := hT₁_lt_T₂.le
  let B_big : Set ℂ := Icc (d.δ / 2 - 1) (d.δ / 2 + 1) ×ℂ Icc (T₁ - 1 / 2) (T₂ + 1 / 2)
  have hF_ne0 : d.F N (σ₀ : ℂ) ≠ 0 := hF_nz_right hN (σ₀ : ℂ) (by simp)
  have hZ_fin := d.finite_zeros_F_of_isCompact hF_ne0 (isCompact_Icc.reProdIm isCompact_Icc)
    (S := B_big)
  let Z_box : Finset ℂ := hZ_fin.toFinset
  let S₀ : Finset ℂ := Z_box.filter (fun z ↦ z.re = d.δ / 2 ∧ T₁ < z.im ∧ z.im < T₂)
  let Z_off : Finset ℂ := Z_box \ S₀
  have hub_ε : 0 < min (1 / 2 : ℝ) ((σ₀ - d.δ / 2) / 2) :=
    lt_min (by norm_num) (by linarith only [hσ₀])
  obtain ⟨ε, hε_pos, hε_ub, hε_avoid⟩ := exists_pos_lt_and_lt_finset hub_ε
    ((Z_off.filter (fun z ↦ z.re ≠ d.δ / 2)).image (fun z ↦ |z.re - d.δ / 2| / 2))
    fun _ hx ↦ by
      obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp hx
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2))
  obtain ⟨η, hη_pos, hη_ub, hη_avoid⟩ := exists_pos_lt_and_lt_finset (by norm_num : (0 : ℝ) < 1 / 4)
    ((Z_off.filter (fun z ↦ z.im ≠ T₁ ∧ z.im ≠ T₂)).image (fun z ↦ min |z.im - T₁| |z.im - T₂|))
    fun _ hx ↦ by
      obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp hx
      exact lt_min (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2.1))
        (abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hz).2.2))
  let V' : Set ℂ := Ioo (d.δ / 2 - 2 * ε) (d.δ / 2 + 2 * ε) ×ℂ Ioo (T₁ - η) (T₂ + η)
  have hV'_open : IsOpen V' := isOpen_Ioo.reProdIm isOpen_Ioo
  have hz₁_V' : (d.δ / 2 : ℝ) + (T₁ : ℂ) * I ∈ V' := by
    simp only [V', mem_reProdIm, mem_Ioo, re_ofReal_add_mul_I, im_ofReal_add_mul_I]
    exact ⟨⟨by linarith only [hε_pos], by linarith only [hε_pos]⟩,
      ⟨by linarith only [hη_pos], by linarith only [hη_pos, hT₁_lt_T₂]⟩⟩
  have hV'_conv : Convex ℝ V' := fun _ hx _ hy _ _ ha hb hab ↦ by
    simp only [V', mem_reProdIm, add_re, smul_re, smul_eq_mul, add_im, smul_im]
    exact ⟨convex_Ioo _ _ hx.1 hy.1 ha hb hab, convex_Ioo _ _ hx.2 hy.2 ha hb hab⟩
  have hV'_B : V' ⊆ B_big := fun z hz ↦
    have h2ε : 2 * ε < 1 := by linarith only [lt_of_lt_of_le hε_ub (min_le_left _ _)]
    ⟨⟨by linarith only [hz.1.1, h2ε], by linarith only [hz.1.2, h2ε]⟩,
      ⟨by linarith only [hz.2.1, hη_ub], by linarith only [hz.2.2, hη_ub]⟩⟩
  have hV'_zeros : ∀ z ∈ V', d.F N z = 0 ↔ z ∈ S₀ := fun z hz ↦ by
    refine ⟨fun hz0 ↦ ?_, fun hzS₀ ↦ (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hzS₀).1).2⟩
    have hz_box : z ∈ Z_box := hZ_fin.mem_toFinset.mpr ⟨hV'_B hz, hz0⟩
    by_contra hnotS₀
    have hz_off : z ∈ Z_off := Finset.mem_sdiff.mpr ⟨hz_box, hnotS₀⟩
    by_cases hre : z.re = d.δ / 2
    · have hz_eq : ((d.δ / 2 : ℝ) : ℂ) + (z.im : ℂ) * I = z :=
        Complex.ext (by simp [hre]) (by simp)
      have hT₁_ne : z.im ≠ T₁ := fun h ↦
        hT₁_nz (d.δ / 2) ⟨le_rfl, by linarith only [hσ₀]⟩ (by rw [← h, hz_eq]; exact hz0)
      have hT₂_ne : z.im ≠ T₂ := fun h ↦
        hT₂_nz (d.δ / 2) ⟨le_rfl, by linarith only [hσ₀]⟩ (by rw [← h, hz_eq]; exact hz0)
      have hη_lt := hη_avoid _ (Finset.mem_image.mpr
        ⟨z, Finset.mem_filter.mpr ⟨hz_off, hT₁_ne, hT₂_ne⟩, rfl⟩)
      have hnotIoo : ¬ (T₁ < z.im ∧ z.im < T₂) :=
        fun hI ↦ hnotS₀ (Finset.mem_filter.mpr ⟨hz_box, hre, hI.1, hI.2⟩)
      rcases le_or_gt z.im T₁ with hlo | hhi
      · have h1 := lt_of_lt_of_le hη_lt (min_le_left _ _)
        rw [abs_of_nonpos (by linarith only [hlo])] at h1; linarith only [hz.2.1, h1]
      · have h1 := lt_of_lt_of_le hη_lt (min_le_right _ _)
        rw [abs_of_nonneg (by linarith only [not_lt.mp fun hlt ↦ hnotIoo ⟨hhi, hlt⟩])] at h1
        linarith only [hz.2.2, h1]
    · have hε_lt := hε_avoid _ (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz_off, hre⟩, rfl⟩)
      have habs : |z.re - d.δ / 2| < 2 * ε :=
        abs_lt.mpr ⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩
      linarith only [hε_lt, habs]
  let Q : ℂ → ℂ := fun w ↦ ∏ ρ ∈ S₀, (w - ρ) ^ analyticOrderNatAt (d.F N) ρ
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ :=
    Finset.analyticOnNhd_fun_prod S₀ fun ρ _ ↦ (analyticOnNhd_id.sub analyticOnNhd_const).pow _
  have hQ_z1_nz : Q ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ρ hρ ↦ pow_ne_zero _ (sub_ne_zero.mpr fun hEq ↦ by
      have him := congrArg Complex.im hEq
      simp at him; linarith only [him, (Finset.mem_filter.mp hρ).2.2.1])
  obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (hV'_conv.isSimplyConnected ⟨_, hz₁_V'⟩) hV'_open
    ((d.analyticOnNhd_F N).mono (Set.subset_univ _)) (hQ_an.mono (Set.subset_univ _))
    ⟨_, hz₁_V', hT₁_nz (d.δ / 2) ⟨le_rfl, by linarith only [hσ₀]⟩⟩ ⟨_, hz₁_V', hQ_z1_nz⟩
    (divisor_eq_prod_sub_pow (d.analyticOnNhd_F N) hV'_zeros)
  let σ₁ : ℝ := d.δ / 2 + ε
  have hσ₁_gt : d.δ / 2 < σ₁ := by dsimp [σ₁]; linarith only [hε_pos]
  have hσ₁_lt : σ₁ < σ₀ := by
    dsimp [σ₁]; linarith only [lt_of_lt_of_le hε_ub (min_le_right _ _), hσ₀]
  have hrect_V' : Icc (d.δ / 2) σ₁ ×ℂ Icc T₁ T₂ ⊆ V' := fun z hz ↦
    ⟨⟨by linarith only [hz.1.1, hε_pos], by dsimp [σ₁] at hz; linarith only [hz.1.2, hε_pos]⟩,
      ⟨by linarith only [hz.2.1, hη_pos], by linarith only [hz.2.2, hη_pos]⟩⟩
  have hmem_rect : ∀ σ y : ℝ, σ ∈ Icc (d.δ / 2) σ₁ → y ∈ Icc T₁ T₂ →
      (σ : ℂ) + (y : ℂ) * I ∈ V' := fun σ y hσ hy ↦
    hrect_V' ⟨by simpa [mem_preimage] using hσ, by simpa [mem_preimage] using hy⟩
  have hS₀_props : ∀ ρ ∈ S₀, ρ.re = d.δ / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧ d.F N ρ = 0 := fun ρ hρ ↦
    have h := Finset.mem_filter.mp hρ
    ⟨h.2.1, h.2.2.1, h.2.2.2, (hZ_fin.mem_toFinset.mp h.1).2⟩
  have hcrit_nz : ∀ t ∈ Ioo T₁ T₂,
      (∀ ρ ∈ S₀, ρ.im ≠ t) → d.F N ((d.δ / 2 : ℝ) + (t : ℂ) * I) ≠ 0 := fun t ht hne h0 ↦
    hne _ ((hV'_zeros _ (hmem_rect (d.δ / 2) t ⟨le_rfl, hσ₁_gt.le⟩ (Ioo_subset_Icc_self ht))).mp
      h0) (by simp)
  let R_full : Set ℂ := Rectangle ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I) ((σ₀ : ℂ) + (T₂ : ℂ) * I)
  have hR_supp_fin := finite_inter_support_divisor (R := R_full) (d.analyticOnNhd_F N)
    (Set.subset_univ _) (d.finite_zeros_F_of_isCompact hF_ne0 (S := R_full)
      (by simp only [R_full, Complex.Rectangle]; exact isCompact_uIcc.reProdIm isCompact_uIcc))
  have hS₀_sub_Rfull : (S₀ : Set ℂ) ⊆ R_full := fun ρ hρ ↦ by
    obtain ⟨hρ_re, hρ_lo, hρ_hi, _⟩ := hS₀_props ρ hρ
    exact (mem_rectangle_ofReal_iff (by linarith only [hσ₀]) hT₁_le_T₂).mpr
      ⟨⟨by linarith only [hρ_re], by linarith only [hρ_re, hσ₀]⟩, ⟨hρ_lo.le, hρ_hi.le⟩⟩
  have hsum_ord_le : ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) ≤
      C_J * (U * Real.log (N : ℝ)) := by
    have hle1 := TauCeti.zeroCount_mono hS₀_sub_Rfull hR_supp_fin
    rw [zeroCount_coe_finset_eq (d.analyticOnNhd_F N) S₀ (Set.subset_univ _)] at hle1
    exact (Nat.cast_le.mpr hle1).trans (hJ hN hU hT₁_le_T₂ hT_diff)
  have hσ₁_nz : ∀ y ∈ Icc T₁ T₂, d.F N ((σ₁ : ℂ) + (y : ℂ) * I) ≠ 0 := fun y hy h0 ↦ by
    have hre := (hS₀_props _ ((hV'_zeros _ (hmem_rect σ₁ y ⟨hσ₁_gt.le, le_rfl⟩ hy)).mp h0)).1
    rw [re_ofReal_add_mul_I] at hre; linarith only [hre, hσ₁_gt]
  have hF_cont_horiz : ∀ y a b : ℝ,
      ContinuousOn (fun x : ℝ ↦ d.F N ((x : ℂ) + (y : ℂ) * I)) (Icc a b) := fun y _ _ ↦
    (d.analyticOnNhd_F N).continuousOn.comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn (fun _ _ ↦ Set.mem_univ _)
  have hF_cont_vert : ∀ x a b : ℝ,
      ContinuousOn (fun y : ℝ ↦ d.F N ((x : ℂ) + (y : ℂ) * I)) (Icc a b) := fun x _ _ ↦
    (d.analyticOnNhd_F N).continuousOn.comp (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).continuousOn (fun _ _ ↦ Set.mem_univ _)
  obtain ⟨θ_bot, hθ_bot⟩ := Complex.exists_isArgLift (by linarith only [hσ₀])
    (hF_cont_horiz T₁ (d.δ / 2) σ₀) hT₁_nz
  obtain ⟨θ_top, hθ_top⟩ := Complex.exists_isArgLift (by linarith only [hσ₀])
    (hF_cont_horiz T₂ (d.δ / 2) σ₀) hT₂_nz
  obtain ⟨θ_right, hθ_right⟩ := Complex.exists_isArgLift hT₁_le_T₂
    (hF_cont_vert σ₀ T₁ T₂) fun y _ ↦ hF_nz_right hN _ (by simp)
  obtain ⟨θ_left, hθ_left⟩ := Complex.exists_isArgLift hT₁_le_T₂
    (hF_cont_vert σ₁ T₁ T₂) hσ₁_nz
  let R_sub : Set ℂ := Rectangle ((σ₁ : ℂ) + (T₁ : ℂ) * I) ((σ₀ : ℂ) + (T₂ : ℂ) * I)
  have hR_sub_full : R_sub ⊆ R_full := fun _ hs ↦
    have ⟨hre1, him1⟩ := (mem_rectangle_ofReal_iff hσ₁_lt.le hT₁_le_T₂).mp hs
    (mem_rectangle_ofReal_iff (by linarith only [hσ₀]) hT₁_le_T₂).mpr
      ⟨⟨by linarith only [hre1.1, hσ₁_gt], hre1.2⟩, him1⟩
  have hfr_sub : ∀ s ∈ frontier R_sub, d.F N s ≠ 0 := fun s hs ↦ by
    rw [Complex.frontier_rectangle] at hs
    simp only [re_ofReal_add_mul_I, im_ofReal_add_mul_I, uIcc_of_le hσ₁_lt.le,
      uIcc_of_le hT₁_le_T₂, mem_union, mem_reProdIm, mem_Icc, mem_insert_iff,
      mem_singleton_iff] at hs
    rcases hs with ⟨hs_re, hT | hT⟩ | ⟨hre | hre, hs_im⟩
    · exact (Complex.ext (by simp) (by simp [hT]) : s = (s.re : ℂ) + (T₁ : ℂ) * I) ▸
        hT₁_nz s.re ⟨by linarith only [hs_re.1, hσ₁_gt], hs_re.2⟩
    · exact (Complex.ext (by simp) (by simp [hT]) : s = (s.re : ℂ) + (T₂ : ℂ) * I) ▸
        hT₂_nz s.re ⟨by linarith only [hs_re.1, hσ₁_gt], hs_re.2⟩
    · exact (Complex.ext (by simp [hre]) (by simp) : s = (σ₁ : ℂ) + (s.im : ℂ) * I) ▸
        hσ₁_nz s.im hs_im
    · exact hF_nz_right hN s hre.symm.le
  have hIcc_right : Icc σ₁ σ₀ ⊆ Icc (d.δ / 2) σ₀ := Icc_subset_Icc hσ₁_gt.le le_rfl
  have hIcc_left : Icc (d.δ / 2) σ₁ ⊆ Icc (d.δ / 2) σ₀ := Icc_subset_Icc le_rfl hσ₁_lt.le
  have hAP := Complex.two_pi_mul_zeroCount_rectangle_eq
    (z := (σ₁ : ℂ) + (T₁ : ℂ) * I) (w := (σ₀ : ℂ) + (T₂ : ℂ) * I)
    (by simp [hσ₁_lt.le]) (by simp [hT₁_le_T₂]) isOpen_univ (Set.subset_univ _)
    (d.analyticOnNhd_F N) hfr_sub
    ⟨(σ₀ : ℂ) + (T₁ : ℂ) * I, ⟨by simp [hσ₁_lt.le], by simp [hT₁_le_T₂]⟩,
      hF_nz_right hN _ (by simp)⟩
    (by simpa using hθ_bot.mono hIcc_right) (by simpa using hθ_top.mono hIcc_right)
    (by simpa using hθ_right) (by simpa using hθ_left)
  simp only [re_ofReal_add_mul_I, im_ofReal_add_mul_I] at hAP
  let θ_Q : ℂ → ℝ := fun s ↦ ∑ ρ ∈ S₀, (analyticOrderNatAt (d.F N) ρ : ℝ) * (s - ρ).arg
  have hF_horiz : ∀ {y : ℝ}, y ∈ Icc T₁ T₂ → (∀ ρ ∈ S₀, ρ.im ≠ y) →
      Complex.IsArgLift (fun x ↦ d.F N ((x : ℂ) + (y : ℂ) * I)) (d.δ / 2) σ₁
        (fun x ↦ θ_Q ((x : ℂ) + (y : ℂ) * I) + (L ((x : ℂ) + (y : ℂ) * I)).im) :=
    fun {y} hy hne ↦ isArgLift_prod_pow_mul_exp hL_diff hL_eq
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx ↦ hmem_rect x y hx hy)
      fun ρ hρ x _ ↦ Complex.mem_slitPlane_iff.mpr
        (Or.inr (by simpa using sub_ne_zero.mpr (hne ρ hρ).symm))
  have hF_bot_lift := hF_horiz (left_mem_Icc.mpr hT₁_le_T₂) fun ρ hρ ↦ (hS₀_props ρ hρ).2.1.ne'
  have hF_top_lift := hF_horiz (right_mem_Icc.mpr hT₁_le_T₂) fun ρ hρ ↦ (hS₀_props ρ hρ).2.2.1.ne
  have hF_left_lift : Complex.IsArgLift (fun y ↦ d.F N ((σ₁ : ℂ) + (y : ℂ) * I)) T₁ T₂
      (fun y ↦ θ_Q ((σ₁ : ℂ) + (y : ℂ) * I) + (L ((σ₁ : ℂ) + (y : ℂ) * I)).im) :=
    isArgLift_prod_pow_mul_exp hL_diff hL_eq
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy ↦ hmem_rect σ₁ y (right_mem_Icc.mpr hσ₁_gt.le) hy)
      fun ρ hρ y _ ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by
        rw [sub_re, re_ofReal_add_mul_I]; linarith only [(hS₀_props ρ hρ).1, hσ₁_gt]))
  have hbot_eq := hF_bot_lift.sub_eq hσ₁_gt.le (fun x hx ↦ hT₁_nz x (hIcc_left hx))
    (hθ_bot.mono hIcc_left)
  have htop_eq := hF_top_lift.sub_eq hσ₁_gt.le (fun x hx ↦ hT₂_nz x (hIcc_left hx))
    (hθ_top.mono hIcc_left)
  have hleft_eq := hF_left_lift.sub_eq hT₁_le_T₂ hσ₁_nz hθ_left
  have hQ_T : ∀ {y α : ℝ}, (∀ ρ ∈ S₀, ((d.δ / 2 : ℝ) + (y : ℂ) * I - ρ).arg = α) →
      θ_Q ((d.δ / 2 : ℝ) + (y : ℂ) * I) =
        α * ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) := fun {y α} h ↦ by
    dsimp [θ_Q]; rw [Finset.sum_congr rfl fun ρ hρ ↦ congrArg _ (h ρ hρ),
      ← Finset.sum_mul, mul_comm, Nat.cast_sum]
  have hQ_T₁ := hQ_T (y := T₁) (α := -(Real.pi / 2)) fun ρ hρ ↦
    Complex.arg_eq_neg_pi_div_two_iff.mpr
      ⟨by simp [(hS₀_props ρ hρ).1], by simp; linarith only [(hS₀_props ρ hρ).2.1]⟩
  have hQ_T₂ := hQ_T (y := T₂) (α := Real.pi / 2) fun ρ hρ ↦ Complex.arg_eq_pi_div_two_iff.mpr
    ⟨by simp [(hS₀_props ρ hρ).1], by simp; linarith only [(hS₀_props ρ hρ).2.2.1]⟩
  have hL_id : (L ((d.δ / 2 : ℝ) + (T₂ : ℂ) * I)).im - (L ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I)).im =
      -2 * Real.pi * (TauCeti.zeroCount (d.F N) Set.univ R_sub : ℝ) +
        (θ_bot σ₀ - θ_bot (d.δ / 2)) - (θ_top σ₀ - θ_top (d.δ / 2)) +
        (θ_right T₂ - θ_right T₁) -
        Real.pi * ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) := by
    rw [hQ_T₁] at hbot_eq; rw [hQ_T₂] at htop_eq; linarith only [hAP, hbot_eq, htop_eq, hleft_eq]
  have hR_sub_cnt : (TauCeti.zeroCount (d.F N) Set.univ R_sub : ℝ) ≤
      C_J * (U * Real.log (N : ℝ)) :=
    (Nat.cast_le.mpr (TauCeti.zeroCount_mono hR_sub_full hR_supp_fin)).trans
      (hJ hN hU hT₁_le_T₂ hT_diff)
  have hbot_lo : -(C_B * Real.log (N : ℝ)) ≤ θ_bot σ₀ - θ_bot (d.δ / 2) :=
    neg_le_of_abs_le (hB hN le_rfl (by linarith only [hσ₀]) hT₁_nz hθ_bot)
  have htop_lo : -(C_B * Real.log (N : ℝ)) ≤ -(θ_top σ₀ - θ_top (d.δ / 2)) :=
    neg_le_neg (le_of_abs_le (hB hN le_rfl (by linarith only [hσ₀]) hT₂_nz hθ_top))
  have hright_lo : -(Real.log (d.lam 2) * U + Real.pi) ≤ θ_right T₂ - θ_right T₁ :=
    neg_le_of_abs_le ((hR_arg hN hT₁_le_T₂ hθ_right).trans
      (add_le_add (mul_le_mul_of_nonneg_left hT_diff d.log_lam_two_pos.le) le_rfl))
  have habs := absorb_into_U_log_N hN hU (a := 2 * Real.pi * C_J)
    (by positivity : 0 ≤ 2 * C_B) d.log_lam_two_pos.le Real.pi_pos.le
  have hU_logN_nn : 0 ≤ U * Real.log (N : ℝ) := mul_nonneg (by linarith only [hU])
    (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hmul_le := mul_le_mul_of_nonneg_right
    (by linarith only [hC_B] : 2 * Real.pi * C_J + (2 * C_B) / 4 +
      Real.log (d.lam 2) / Real.log 2 + Real.pi / (4 * Real.log 2) ≤
      2 * Real.pi * C_J + 2 * C_B + Real.log (d.lam 2) / Real.log 2 +
      Real.pi / (4 * Real.log 2)) hU_logN_nn
  have hR_sub_pi : -(2 * Real.pi * C_J * (U * Real.log (N : ℝ))) ≤
      -2 * Real.pi * (TauCeti.zeroCount (d.F N) Set.univ R_sub : ℝ) := by
    nlinarith [Real.pi_pos, hR_sub_cnt]
  refine ⟨S₀, V', L, hV'_open, hL_diff, ⟨ε, hε_pos, hσ₁_lt, hrect_V'⟩,
    hS₀_props, hL_eq, hcrit_nz, hsum_ord_le, ?_⟩
  rw [hL_id]; linarith only [hR_sub_pi, hbot_lo, htop_lo, hright_lo, habs, hmul_le]

private lemma zeroCount_biUnion_range (f : ℂ → ℂ) (U R : Set ℂ) (n : ℕ) (Z : ℕ → Set ℂ)
    (hZ_sub : ∀ j < n, Z j ⊆ R) (hZ_disj : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (Z i) (Z j))
    (hR_fin : (R ∩ Function.support (fun z ↦ (MeromorphicOn.divisor f U z).toNat)).Finite) :
    TauCeti.zeroCount f U (⋃ j ∈ Finset.range n, Z j) =
      ∑ j ∈ Finset.range n, TauCeti.zeroCount f U (Z j) := by
  induction n with
  | zero => simp [TauCeti.zeroCount_empty]
  | succ k ih =>
    have hsub_k : ∀ j < k, Z j ⊆ R := fun j hj ↦ hZ_sub j (Nat.lt_succ_of_lt hj)
    have hdisj : Disjoint (⋃ j ∈ Finset.range k, Z j) (Z k) := Set.disjoint_iUnion₂_left.mpr
      fun j hj ↦ hZ_disj j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)) k (Nat.lt_succ_self k)
        (Finset.mem_range.mp hj).ne
    have hfin1 := hR_fin.subset (Set.inter_subset_inter_left _
      (Set.iUnion₂_subset fun j hj ↦ hsub_k j (Finset.mem_range.mp hj)))
    have hfin2 := hR_fin.subset (Set.inter_subset_inter_left _ (hZ_sub k (Nat.lt_succ_self k)))
    rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm,
      TauCeti.zeroCount_union hdisj hfin1 hfin2, ih hsub_k fun i hi j hj hij ↦
        hZ_disj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj) hij,
      ← Finset.range_add_one, Finset.sum_range_succ]

private lemma critical_zero_phase_crossings (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff)
    {N : ℕ} (hN : 2 ≤ N) {T U T₁ T₂ : ℝ} (hT_ge4 : 4 ≤ T)
    (hT_lt_T₁ : T < T₁) (hT₂_sub_ge : 2 ≤ T₂ - T₁) (hT₂_lt_TU : T₂ < T + U)
    {s₀ : ℂ} (hF_ne0 : d.F N s₀ ≠ 0)
    {S₀ : Finset ℂ} {V' : Set ℂ} {L : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L V')
    {ε' : ℝ} (hε'_pos : 0 < ε') (hrect_V' : Icc (d.δ / 2) (d.δ / 2 + ε') ×ℂ Icc T₁ T₂ ⊆ V')
    (hS₀_props : ∀ ρ ∈ S₀, ρ.re = d.δ / 2 ∧ T₁ < ρ.im ∧ ρ.im < T₂ ∧ d.F N ρ = 0)
    (hL_eq : ∀ s ∈ V', d.F N s =
      (∏ ρ ∈ S₀, (s - ρ) ^ analyticOrderNatAt (d.F N) ρ) * Complex.exp (L s)) :
    (d.argLiftG (d.δ / 2) T₁ - d.argLiftG (d.δ / 2) T₂ +
        2 * ((L ((d.δ / 2 : ℝ) + (T₂ : ℂ) * I)).im -
          (L ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I)).im)) / (2 * Real.pi) - 1 ≤
      (d.aValueCriticalCount N 0 T U : ℝ) := by
  classical
  have hT₁_pos : 0 < T₁ := by linarith only [hT_ge4, hT_lt_T₁]
  let Y : Finset ℝ := S₀.image Complex.im
  let e : Fin Y.card ↪o ℝ := Y.orderEmbOfFin rfl
  let p : ℕ → ℝ := fun j ↦
    if hj0 : j = 0 then T₁ else if hj : j ≤ Y.card then e ⟨j - 1, by omega⟩ else T₂
  have hp0 : p 0 = T₁ := by simp [p]
  have hpm1 : p (Y.card + 1) = T₂ := by simp [p]
  have hp_lt_m : ∀ {j} (_hj0 : j ≠ 0) (_hjm : j ≤ Y.card), p j = e ⟨j - 1, by omega⟩ :=
    fun hj0 hjm ↦ by simp [p, hj0, hjm]
  have hp_succ_le : ∀ {j} (_hj1 : j + 1 ≤ Y.card), p (j + 1) = e ⟨j, by omega⟩ :=
    fun hj1 ↦ by simp [p, hj1]
  have hp_succ_gt : ∀ {j}, ¬j + 1 ≤ Y.card → p (j + 1) = T₂ := fun hj1 ↦ by simp [p, hj1]
  have he_mem : ∀ i : Fin Y.card, T₁ < e i ∧ e i < T₂ := fun i ↦ by
    obtain ⟨ρ, hρ, hρ_im⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Y rfl i)
    exact ⟨hρ_im ▸ (hS₀_props ρ hρ).2.1, hρ_im ▸ (hS₀_props ρ hρ).2.2.1⟩
  have hp_strict : ∀ j < Y.card + 1, p j < p (j + 1) := fun j hj ↦ by
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hp0]; by_cases h1m : 1 ≤ Y.card
      · rw [hp_succ_le h1m]; exact (he_mem _).1
      · rw [hp_succ_gt h1m]; linarith only [hT₂_sub_ge]
    · rw [hp_lt_m hj0 (by omega)]; by_cases hj1 : j + 1 ≤ Y.card
      · rw [hp_succ_le hj1]; exact e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      · rw [hp_succ_gt hj1]; exact (he_mem _).2
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun k ↦ if hk : k < Y.card + 1 then
    (hp_strict k hk).le else by
      simp [p, show k ≠ 0 by omega, show ¬k ≤ Y.card by omega, show ¬k + 1 ≤ Y.card by omega]
  have hp_mem_Icc : ∀ j ≤ Y.card + 1, p j ∈ Icc T₁ T₂ := fun j hj ↦
    ⟨hp0 ▸ hp_mono (Nat.zero_le j), hpm1 ▸ hp_mono hj⟩
  have hp_avoid : ∀ j < Y.card + 1, ∀ ρ ∈ S₀, ρ.im ≤ p j ∨ p (j + 1) ≤ ρ.im := fun j hj ρ hρ ↦ by
    have hρY : ρ.im ∈ (Y : Set ℝ) := Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨ρ, hρ, rfl⟩)
    rw [← Finset.range_orderEmbOfFin Y rfl] at hρY
    obtain ⟨i, hi⟩ := hρY
    by_cases hij : i.1 + 1 ≤ j
    · left; rw [← hi, hp_lt_m (by omega) (by omega)]; exact e.monotone (Fin.mk_le_mk.mpr (by omega))
    · right; rw [← hi, hp_succ_le (by omega)]; exact e.monotone (Fin.mk_le_mk.mpr (by omega))
  let sgn : ℕ → ℂ → ℝ := fun j ρ ↦ if ρ.im ≤ p j then Real.pi / 2 else -(Real.pi / 2)
  let c_Q : ℕ → ℝ := fun j ↦ ∑ ρ ∈ S₀, (analyticOrderNatAt (d.F N) ρ : ℝ) * sgn j ρ
  let Φ : ℕ → ℝ → ℝ :=
    fun j t ↦ d.argLiftG (d.δ / 2) t - 2 * (c_Q j + (L ((d.δ / 2 : ℝ) + (t : ℂ) * I)).im)
  let g : ℝ → ℝ := fun t ↦ d.argLiftG (d.δ / 2) t - 2 * (L ((d.δ / 2 : ℝ) + (t : ℂ) * I)).im
  let X : ℕ → Set ℝ := fun j ↦ {t ∈ Ioo (p j) (p (j + 1)) | Complex.exp ((Φ j t : ℂ) * I) = -1}
  let Z : ℕ → Set ℂ := fun j ↦ (fun t : ℝ ↦ (d.δ / 2 : ℝ) + (t : ℂ) * I) '' X j
  have hmem_V' : ∀ t ∈ Icc T₁ T₂, (d.δ / 2 : ℝ) + (t : ℂ) * I ∈ V' := fun t ht ↦
    hrect_V' ⟨by simp [hε'_pos.le], by simpa using ht⟩
  have hΦ_cont : ∀ j < Y.card + 1, ContinuousOn (Φ j) (Icc (p j) (p (j + 1))) := fun j hj ↦
    have hIcc := Icc_subset_Icc (hp_mem_Icc j hj.le).1 (hp_mem_Icc (j + 1) hj).2
    ((d.continuousOn_argLiftG (d.δ / 2)).mono (hIcc.trans fun _ ht ↦ hT₁_pos.trans_le ht.1)).sub
      (continuousOn_const.mul (continuousOn_const.add (Complex.continuous_im.comp_continuousOn
        (hL_diff.continuousOn.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun t ht ↦ hmem_V' t (hIcc ht)))))
  have hX_zero : ∀ j < Y.card + 1, ∀ t ∈ X j, d.h N 0 ((d.δ / 2 : ℝ) + (t : ℂ) * I) = 0 := by
    intro j hj t ⟨ht_ioo, hexp⟩
    have ht_T₁T₂ : t ∈ Icc T₁ T₂ := Ioo_subset_Icc_self
      (Ioo_subset_Ioo (hp_mem_Icc j hj.le).1 (hp_mem_Icc (j + 1) hj).2 ht_ioo)
    set s : ℂ := (d.δ / 2 : ℝ) + (t : ℂ) * I
    have ht_pos : 0 < t := hT₁_pos.trans_le ht_T₁T₂.1
    have hfac : ∀ ρ ∈ S₀, (s - ρ) ^ analyticOrderNatAt (d.F N) ρ =
        ((|t - ρ.im| ^ analyticOrderNatAt (d.F N) ρ : ℝ) : ℂ) *
          Complex.exp (((analyticOrderNatAt (d.F N) ρ : ℝ) * sgn j ρ : ℝ) * I) := fun ρ hρ ↦ by
      have hs_sub : s - ρ = ((t - ρ.im : ℝ) : ℂ) * I :=
        Complex.ext (by simp [s, (hS₀_props ρ hρ).1]) (by simp [s])
      have hpol_fac : s - ρ = ((|t - ρ.im| : ℝ) : ℂ) * Complex.exp ((sgn j ρ : ℂ) * I) := by
        rw [hs_sub]
        rcases hp_avoid j hj ρ hρ with hle | hge
        · rw [abs_of_pos (sub_pos.mpr (hle.trans_lt ht_ioo.1)),
            show sgn j ρ = Real.pi / 2 from ite_eq_left_iff.mpr fun h1 ↦ absurd hle h1]
          simpa [div_eq_mul_inv] using
            (congrArg (((t - ρ.im : ℝ) : ℂ) * ·) Complex.exp_pi_div_two_mul_I).symm
        · have hnle : ¬ ρ.im ≤ p j := not_le.mpr (ht_ioo.1.trans (ht_ioo.2.trans_le hge))
          rw [abs_of_neg (sub_neg.mpr (ht_ioo.2.trans_le hge)),
            show sgn j ρ = -(Real.pi / 2) from ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnle,
            show Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I by
              simpa [neg_div] using Complex.exp_neg_pi_div_two_mul_I]
          push_cast; ring
      rw [hpol_fac, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
    let rQ : ℝ := ∏ ρ ∈ S₀, |t - ρ.im| ^ analyticOrderNatAt (d.F N) ρ
    have hQ_eq : (∏ ρ ∈ S₀, (s - ρ) ^ analyticOrderNatAt (d.F N) ρ) =
        (rQ : ℂ) * Complex.exp ((c_Q j : ℂ) * I) := by
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Complex.ofReal_prod,
        ← Complex.exp_sum]; congr 2; dsimp [c_Q]; push_cast; rw [Finset.sum_mul]
    let r : ℝ := rQ * Real.exp (L s).re
    have hF_pol : d.F N s = (r : ℂ) * Complex.exp (((c_Q j + (L s).im : ℝ) : ℂ) * I) := by
      rw [hL_eq s (hmem_V' t ht_T₁T₂), hQ_eq]
      conv_lhs => rw [← Complex.re_add_im (L s), Complex.exp_add, ← Complex.ofReal_exp]
      rw [Complex.ofReal_mul, mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hbar : (d.δ : ℂ) - s = starRingEnd ℂ s := Complex.ext
      (by rw [sub_re, Complex.ofReal_re, Complex.conj_re]; simp [s]; ring)
      (by rw [sub_im, Complex.ofReal_im, Complex.conj_im]; simp [s])
    have hF_conj : d.F N ((d.δ : ℂ) - s) =
        (r : ℂ) * Complex.exp (((-(c_Q j + (L s).im) : ℝ) : ℂ) * I) := by
      rw [hbar, d.F_conj_of_isRealCoeff hreal, hF_pol, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 2; push_cast; ring
    have h_eq : d.h N 0 s = d.F N s * (1 + Complex.exp ((Φ j t : ℂ) * I)) := by
      rw [d.h_def, d.zetaApprox_def, sub_zero, mul_add, mul_one]; congr 1
      rw [hF_pol, d.G_critical_line_eq_exp_argLiftG ht_pos, hF_conj]; symm
      rw [mul_assoc, ← Complex.exp_add, ← mul_assoc, mul_comm (Complex.exp _) (r : ℂ),
        mul_assoc, ← Complex.exp_add]
      congr 2; dsimp [Φ, s]; push_cast; ring
    rw [h_eq, hexp, add_neg_cancel, mul_zero]
  obtain ⟨s₀_uhp, hs₀_im, hs₀_ne⟩ := d.exists_h_zero_ne_zero_upperHalfPlane hN
  have hconv_uhp : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy u v hu hv huv ↦ by
    change 0 < x.im at hx; change 0 < y.im at hy; change 0 < (u • x + v • y).im
    simp only [add_im, smul_im, smul_eq_mul]
    nlinarith [lt_min hx hy, min_le_left x.im y.im, min_le_right x.im y.im]
  have hline_inj : Function.Injective (fun t : ℝ ↦ (d.δ / 2 : ℝ) + (t : ℂ) * I) := fun _ _ h ↦
    by simpa using congrArg Complex.im h
  have hR_crit_uhp : Icc (d.δ / 2) (d.δ / 2) ×ℂ Icc T (T + U) ⊆ {z : ℂ | 0 < z.im} :=
    fun _ hz ↦ (by linarith only [hT_ge4] : 0 < T).trans_le hz.2.1
  have hK_zeros_fin : {z ∈ Icc (d.δ / 2) (d.δ / 2) ×ℂ Icc T (T + U) | d.h N 0 z = 0}.Finite :=
    d.finite_zeros_h_of_isCompact hs₀_im hs₀_ne (isCompact_Icc.reProdIm isCompact_Icc) hR_crit_uhp
  let R_crit : Set ℂ := {s : ℂ | s.re = d.δ / 2 ∧ T < s.im ∧ s.im < T + U}
  have hR_crit_sub : R_crit ⊆ Icc (d.δ / 2) (d.δ / 2) ×ℂ Icc T (T + U) := fun _ hz ↦
    ⟨⟨hz.1.ge, hz.1.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hR_crit_fin := finite_inter_support_divisor (d.analyticOnNhd_h_upperHalfPlane N 0)
    (hR_crit_sub.trans hR_crit_uhp) (hK_zeros_fin.subset fun _ hz ↦ ⟨hR_crit_sub hz.1, hz.2⟩)
  have hZ_sub : ∀ j < Y.card + 1, Z j ⊆ R_crit := by
    rintro j hj _ ⟨t, ⟨ht_ioo, _⟩, rfl⟩
    have ht := Ioo_subset_Ioo (hp_mem_Icc j hj.le).1 (hp_mem_Icc (j + 1) hj).2 ht_ioo
    exact ⟨by simp, by simpa using hT_lt_T₁.trans ht.1, by simpa using ht.2.trans hT₂_lt_TU⟩
  have hZ_fin : ∀ j < Y.card + 1, (Z j).Finite := fun j hj ↦ hK_zeros_fin.subset
    fun _ ⟨t, htX, htz⟩ ↦ htz ▸ ⟨hR_crit_sub (hZ_sub j hj ⟨t, htX, rfl⟩), hX_zero j hj t htX⟩
  have hX_fin : ∀ j < Y.card + 1, (X j).Finite := fun j hj ↦
    (hZ_fin j hj).of_finite_image hline_inj.injOn
  have h_cross : ∀ j < Y.card + 1,
      (g (p j) - g (p (j + 1))) / (2 * Real.pi) - 1 ≤ ((X j).ncard : ℝ) := fun j hj ↦ by
    have hle : g (p j) - g (p (j + 1)) ≤ |Φ j (p (j + 1)) - Φ j (p j)| := by
      rw [show Φ j (p (j + 1)) - Φ j (p j) = g (p (j + 1)) - g (p j) by dsimp [Φ, g]; ring,
        ← neg_sub]; exact neg_le_abs _
    exact (by gcongr : (g (p j) - g (p (j + 1))) / (2 * Real.pi) - 1 ≤
        |Φ j (p (j + 1)) - Φ j (p j)| / (2 * Real.pi) - 1).trans
      (abs_sub_div_two_pi_sub_one_le_ncard_odd_pi (hp_strict j hj).le (hΦ_cont j hj) (hX_fin j hj))
  have hX_le_count : ∀ j < Y.card + 1,
      (X j).ncard ≤ TauCeti.zeroCount (d.h N 0) {w : ℂ | 0 < w.im} (Z j) := fun j hj ↦ by
    let Fz := (hZ_fin j hj).toFinset
    have hZ_eq : Z j = (Fz : Set ℂ) := (hZ_fin j hj).coe_toFinset.symm
    have hFz_uhp : ∀ z ∈ Fz, z ∈ {w : ℂ | 0 < w.im} ∧ d.h N 0 z = 0 := fun z hz ↦ by
      obtain ⟨t, htX, rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
      exact ⟨hR_crit_uhp (hR_crit_sub (hZ_sub j hj ⟨t, htX, rfl⟩)), hX_zero j hj t htX⟩
    have hcard : (X j).ncard = ∑ _z ∈ Fz, 1 := by
      rw [← Set.ncard_image_of_injective (X j) hline_inj]; change (Z j).ncard = _
      rw [hZ_eq, Set.ncard_coe_finset]; simp
    rw [hcard, hZ_eq, zeroCount_coe_finset_eq (d.analyticOnNhd_h_upperHalfPlane N 0) Fz
      fun z hz ↦ (hFz_uhp z hz).1]
    exact Finset.sum_le_sum fun z hz ↦ one_le_analyticOrderNatAt hconv_uhp.isPreconnected
      (d.analyticOnNhd_h_upperHalfPlane N 0) hs₀_im hs₀_ne (hFz_uhp z hz).1 (hFz_uhp z hz).2
  have hZ_disj : ∀ i < Y.card + 1, ∀ j < Y.card + 1, i ≠ j → Disjoint (Z i) (Z j) := by
    rintro i _ j _ hij; rw [Set.disjoint_left]
    rintro _ ⟨ti, ⟨hti, _⟩, rfl⟩ ⟨tj, ⟨htj, _⟩, heq⟩
    obtain rfl : ti = tj := hline_inj heq.symm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith only [hti.2, htj.1, hp_mono (by omega : i + 1 ≤ j)]
    · linarith only [htj.2, hti.1, hp_mono (by omega : j + 1 ≤ i)]
  have hS₀_sub : (S₀ : Set ℂ) ⊆ R_crit := fun ρ hρ ↦ by
    obtain ⟨hre, hlo, hhi, _⟩ := hS₀_props ρ (Finset.mem_coe.mp hρ)
    exact ⟨hre, hT_lt_T₁.trans hlo, hhi.trans hT₂_lt_TU⟩
  have hS₀_disj : Disjoint (S₀ : Set ℂ) (⋃ j ∈ Finset.range (Y.card + 1), Z j) :=
    Set.disjoint_iUnion₂_right.mpr fun j hj ↦ Set.disjoint_left.mpr
      fun ρ hρ ⟨t, ⟨ht_ioo, _⟩, heq⟩ ↦ by
        have him : ρ.im = t := by simpa using congrArg Complex.im heq.symm
        rcases hp_avoid j (Finset.mem_range.mp hj) ρ (Finset.mem_coe.mp hρ) with h | h <;>
          linarith only [ht_ioo.1, ht_ioo.2, him, h]
  have hS₀_le_count : (∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ) ≤
      TauCeti.zeroCount (d.h N 0) {w : ℂ | 0 < w.im} (S₀ : Set ℂ) := by
    rw [zeroCount_coe_finset_eq (d.analyticOnNhd_h_upperHalfPlane N 0) S₀
      fun ρ hρ ↦ hT₁_pos.trans (hS₀_props ρ hρ).2.1]
    exact Finset.sum_le_sum fun ρ hρ ↦ d.analyticOrderNatAt_F_le_h_zero hreal hN
      (hS₀_props ρ hρ).1 (hT₁_pos.trans (hS₀_props ρ hρ).2.1)
  have hm_le_sum : Y.card ≤ ∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ := by
    refine Finset.card_image_le.trans ?_
    simpa using Finset.sum_le_sum fun ρ hρ ↦ one_le_analyticOrderNatAt isPreconnected_univ
      (d.analyticOnNhd_F N) (Set.mem_univ s₀) hF_ne0 (Set.mem_univ ρ) (hS₀_props ρ hρ).2.2.2
  have h_total_count :
      (∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ) + ∑ j ∈ Finset.range (Y.card + 1), (X j).ncard ≤
        d.aValueCriticalCount N 0 T U := by
    have hU_sub := Set.iUnion₂_subset fun j hj ↦ hZ_sub j (Finset.mem_range.mp hj)
    have h1 : TauCeti.zeroCount (d.h N 0) {w : ℂ | 0 < w.im}
          ((S₀ : Set ℂ) ∪ ⋃ j ∈ Finset.range (Y.card + 1), Z j) ≤
        d.aValueCriticalCount N 0 T U :=
      (d.aValueCriticalCount_def N 0 T U).symm ▸
        TauCeti.zeroCount_mono (Set.union_subset hS₀_sub hU_sub) hR_crit_fin
    rw [TauCeti.zeroCount_union hS₀_disj
        (hR_crit_fin.subset (Set.inter_subset_inter_left _ hS₀_sub))
        (hR_crit_fin.subset (Set.inter_subset_inter_left _ hU_sub)),
      zeroCount_biUnion_range _ _ R_crit (Y.card + 1) Z hZ_sub hZ_disj hR_crit_fin] at h1
    exact (add_le_add hS₀_le_count (Finset.sum_le_sum fun j hj ↦
      hX_le_count j (Finset.mem_range.mp hj))).trans h1
  have hsum_cross : (g T₁ - g T₂) / (2 * Real.pi) - ((Y.card : ℝ) + 1) ≤
      ∑ j ∈ Finset.range (Y.card + 1), ((X j).ncard : ℝ) := by
    have htele : ∑ j ∈ Finset.range (Y.card + 1), ((g (p j) - g (p (j + 1))) / (2 * Real.pi) - 1) =
        (g T₁ - g T₂) / (2 * Real.pi) - ((Y.card : ℝ) + 1) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_range_sub' (fun j ↦ g (p j)) (Y.card + 1), hp0, hpm1]; simp
    exact htele ▸ Finset.sum_le_sum fun j hj ↦ h_cross j (Finset.mem_range.mp hj)
  have htot_real : (Y.card : ℝ) + ∑ j ∈ Finset.range (Y.card + 1), ((X j).ncard : ℝ) ≤
      (d.aValueCriticalCount N 0 T U : ℝ) := by
    exact_mod_cast (add_le_add hm_le_sum le_rfl).trans h_total_count
  rw [show (d.argLiftG (d.δ / 2) T₁ - d.argLiftG (d.δ / 2) T₂ +
      2 * ((L ((d.δ / 2 : ℝ) + (T₂ : ℂ) * I)).im -
        (L ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I)).im)) / (2 * Real.pi) - 1 =
      (g T₁ - g T₂) / (2 * Real.pi) - 1 by dsimp [g]; ring]
  linarith only [hsum_cross, htot_real]

/-- Lower bound for the number of critical-line zeros of $\zeta_N(s)$ (with real coefficients) in
the upper half-plane strip $T < \mathrm{Im}(s) < T + U$: there exist constants $T_0, U_0, C > 0$
such that for all $N \ge 2$, $T \ge T_0$, and $U \ge U_0$,
$$N_{0,0}(T, U) \ge \frac{A}{\pi}\bigl((T + U)\log(T + U) - T\log T\bigr) - C U \log N.$$ -/
theorem critical_zero_lower_bound (d : GeneralDirichletSeries) (hreal : d.IsRealCoeff) :
    ∃ T₀ U₀ C : ℝ, 0 < T₀ ∧ 0 < U₀ ∧ 0 < C ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {T U : ℝ},
        T₀ ≤ T → U₀ ≤ U →
          (d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) -
            C * (U * Real.log (N : ℝ)) ≤
            (d.aValueCriticalCount N 0 T U : ℝ) := by
  classical
  obtain ⟨σ₀, c₀, hσ₀_abs, _, hc₀, hF_nz_right, hc₀_bd, hR_arg⟩ := d.exists_right_edge_F_bounds
  have hσ₀ : d.δ / 2 + 2 ≤ σ₀ := by linarith only [hσ₀_abs, le_abs_self d.δ]
  obtain ⟨C_J, hC_J, hJ⟩ := d.zeroCount_F_rectangle_le hσ₀ hc₀ hc₀_bd
  obtain ⟨C_B, hC_B, hB⟩ := d.abs_sub_argLift_F_horiz_le hreal hσ₀ hc₀ hc₀_bd
  obtain ⟨t₀_G, C_G, ht₀_G, hC_G, hG⟩ := d.exists_abs_argLiftG_sub_asymptotic_le
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_L : ℝ := 2 * Real.pi * C_J + 2 * C_B +
    Real.log (d.lam 2) / Real.log 2 + Real.pi / (4 * Real.log 2)
  let a_err : ℝ := K_L / Real.pi + C_J
  let c_err : ℝ := |2 * d.B - 2 * Real.log d.lamFactor| / (2 * Real.pi)
  let d_err : ℝ := (C_G * (|d.δ / 2| + 1) + 2) / (2 * Real.pi) + 2 * d.A / Real.pi + 1
  have ha_err : 0 ≤ a_err := by have := d.log_lam_two_pos; positivity
  have hd_err : 0 ≤ d_err := by dsimp [d_err]; have := d.A_pos; positivity
  let C : ℝ := a_err + c_err / Real.log 2 + d_err / (4 * Real.log 2) + 1
  let T₀ : ℝ := max 4 (max t₀_G (|d.δ| + 1))
  refine ⟨T₀, 4, C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), by norm_num,
    by dsimp [C]; positivity, fun {N} hN {T U} hT hU ↦ ?_⟩
  have hT_ge4 : 4 ≤ T := (le_max_left _ _).trans hT
  have ht₀_le : t₀_G ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hδ_lt : |d.δ| + 1 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  obtain ⟨T₁, T₂, hT_lt_T₁, _, _, hT₂_lt_TU, hT₂_sub_ge, hT₂_sub_le,
      hT₁_nz, hT₂_nz, hlog_diff⟩ :=
    d.exists_zeroFree_subinterval_F hF_nz_right hN hT_ge4 hU
  obtain ⟨S₀, V', L, _, hL_diff, ⟨ε', hε'_pos, _, hrect_V'⟩, hS₀_props, hL_eq, _,
      hsum_ord_le, hL_bd⟩ :=
    d.exists_divisor_factorization_F hσ₀ hC_B hF_nz_right hR_arg hJ hB
      hN hU hT₂_sub_ge hT₂_sub_le hT₁_nz hT₂_nz
  have hphase := d.critical_zero_phase_crossings hreal hN hT_ge4 hT_lt_T₁ hT₂_sub_ge hT₂_lt_TU
    (hF_nz_right hN (σ₀ : ℂ) (by simp)) hL_diff hε'_pos hrect_V' hS₀_props hL_eq
  have hG_spec := hG (d.δ / 2) T₁ (T₂ - T₁) (ht₀_le.trans hT_lt_T₁.le) (by
    have h2 : 2 * |d.δ / 2| = |d.δ| := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
    linarith only [h2, hδ_lt, hT_lt_T₁]) (by linarith only [hT₂_sub_ge])
  rw [show T₁ + (T₂ - T₁) = T₂ by ring] at hG_spec
  have hB_term : -(|2 * d.B - 2 * Real.log d.lamFactor| * U) ≤
      (2 * d.B - 2 * Real.log d.lamFactor) * (T₂ - T₁) := by
    nlinarith [abs_nonneg (2 * d.B - 2 * Real.log d.lamFactor),
      neg_abs_le (2 * d.B - 2 * Real.log d.lamFactor), hT₂_sub_ge, hT₂_sub_le]
  change -K_L * (U * Real.log (N : ℝ)) -
      Real.pi * ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) - 1 ≤ _ at hL_bd
  let g_diff : ℝ := d.argLiftG (d.δ / 2) T₁ - d.argLiftG (d.δ / 2) T₂ +
    2 * ((L ((d.δ / 2 : ℝ) + (T₂ : ℂ) * I)).im - (L ((d.δ / 2 : ℝ) + (T₁ : ℂ) * I)).im)
  have hdiv_2pi : (d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) - c_err * U -
      (C_G * (|d.δ / 2| + 1) + 2) / (2 * Real.pi) - (K_L / Real.pi) * (U * Real.log (N : ℝ)) -
      ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) ≤ g_diff / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have h1 : 2 * d.A * (T₂ * Real.log T₂ - T₁ * Real.log T₁) -
        |2 * d.B - 2 * Real.log d.lamFactor| * U - C_G * (|d.δ / 2| + 1) -
        2 * K_L * (U * Real.log (N : ℝ)) -
        2 * Real.pi * ((∑ ρ ∈ S₀, analyticOrderNatAt (d.F N) ρ : ℕ) : ℝ) - 2 ≤ g_diff := by
      dsimp only [g_diff]; linarith only [(abs_le.mp hG_spec).1, hB_term, hL_bd]
    refine le_trans (le_of_eq ?_) h1; dsimp [c_err]; field_simp [hpi_pos.ne']; ring
  have hmain_log : (d.A / Real.pi) * ((T + U) * Real.log (T + U) - T * Real.log T) -
      2 * d.A / Real.pi ≤ (d.A / Real.pi) * (T₂ * Real.log T₂ - T₁ * Real.log T₁) := by
    linarith only [mul_le_mul_of_nonneg_left hlog_diff (div_nonneg d.A_pos.le hpi_pos.le),
      show (d.A / Real.pi) * 2 = 2 * d.A / Real.pi by ring]
  have habs := absorb_into_U_log_N hN hU (a := a_err) (le_rfl : (0 : ℝ) ≤ 0)
    (c := c_err) (by dsimp [c_err]; positivity) hd_err
  have hC_le : (a_err + 0 / 4 + c_err / Real.log 2 + d_err / (4 * Real.log 2)) *
      (U * Real.log (N : ℝ)) ≤ C * (U * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_right
    (by dsimp [C]; linarith only)
    (mul_nonneg (by linarith only [hU]) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
  have herr_eq : a_err * (U * Real.log (N : ℝ)) + 0 * Real.log (N : ℝ) + c_err * U + d_err =
      (K_L / Real.pi) * (U * Real.log (N : ℝ)) + C_J * (U * Real.log (N : ℝ)) +
        c_err * U + (C_G * (|d.δ / 2| + 1) + 2) / (2 * Real.pi) + 2 * d.A / Real.pi + 1 := by
    dsimp [a_err, d_err]; ring
  change g_diff / (2 * Real.pi) - 1 ≤ (d.aValueCriticalCount N 0 T U : ℝ) at hphase
  linarith only [habs, hC_le, herr_eq, hmain_log, hsum_ord_le, hdiv_2pi, hphase]

end GeneralDirichletSeries

end Papers.arxiv_2411_08364
