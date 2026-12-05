module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Bi, Yue Wu, Cunqing Hua, "DoF Analysis
   for (M, N)-Channels through a Number-Filling Puzzle", arXiv:2402.02189 (v1),
   https://arxiv.org/abs/2402.02189. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02189.SymmetricChannels
public import Papers.arxiv_2402_02189.CutSetConverse
public import Papers.arxiv_2402_02189.AchievabilityCode

import Mathlib.Tactic

/-!
# Operational Theorem 1, Corollary 1, and Joint-Hypothesis Non-Vacuity Witnesses

This module assembles the complete operational proofs of Theorem 1
(`theorem1_sumDoFLb_le_sumDoF`) and Corollary 1 (`corollary1_sumDoF_ge`,
`corollary1_sumDoF_forward_ge`, `corollary1_sumDoF_self_ge`, `corollary1_sumDoF_sub_one_ge`)
of `arXiv:2402.02189v1` directly against the operational capacity region `capacityRegion` and
operational sum-DoF `sumDoF`, together with unconditional joint-hypothesis non-vacuity witnesses
(`theorem1_nonvacuity_witness`, `corollary1_nonvacuity_witness`).

## Main declarations

- `Papers.«arxiv-2402.02189».puzzleScore_mul_pow_le_sumDoF`
- `Papers.«arxiv-2402.02189».theorem1_sumDoFLb_le_sumDoF`
- `Papers.«arxiv-2402.02189».corollary1_sumDoF_ge`
- `Papers.«arxiv-2402.02189».corollary1_sumDoF_forward_ge`
- `Papers.«arxiv-2402.02189».corollary1_sumDoF_self_ge`
- `Papers.«arxiv-2402.02189».corollary1_sumDoF_sub_one_ge`
- `Papers.«arxiv-2402.02189».theorem1_nonvacuity_witness`
- `Papers.«arxiv-2402.02189».corollary1_nonvacuity_witness`

## Source correspondence

In `conference_isit_sudoku_verlong.tex` (`arXiv:2402.02189v1`):
- Section III, Theorem 1, `\label{thm:dof_lower_bound}` (lines 274–290):
  `theorem1_sumDoFLb_le_sumDoF`
- Section III-A, Corollary 1, `\label{cor:dof_lower_bounds}` (lines 306–329):
  `corollary1_sumDoF_ge`, `corollary1_sumDoF_forward_ge`, `corollary1_sumDoF_self_ge`,
  `corollary1_sumDoF_sub_one_ge`
-/

public section

namespace Papers.arxiv_2402_02189

open MeasureTheory Filter
open scoped BigOperators Topology

/-! ### 1. Auxiliary Analytic and Coding Bounds for Fixed `η` and `ε₀` -/

section Theorem1Helpers

private lemma zero_le_sumDoF {K : ℕ} (M N : Matrix (Fin K) (Fin K) ℕ)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    0 ≤ sumDoF M N μ_re := by
  have h0lim : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (nhds 0) := tendsto_const_nhds
  rw [sumDoF_def, ← h0lim.limsup_eq]
  refine limsup_le_limsup ?_ h0lim.isCoboundedUnder_le
    (isBoundedUnder_sSup_capacityRegion M N hH hsupp)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
  have hP0 : 0 ≤ P := by linarith
  have h0_mem : (0 : ℝ) ∈ normalizedSumRate M P '' capacityRegion M N μ_re P := by
    refine ⟨0, zero_mem_capacityRegion M N μ_re hP0, ?_⟩
    simp [normalizedSumRate_def]
  exact le_csSup (bddAbove_normalizedSumRate_capacityRegion M N hH hsupp hP0) h0_mem

private lemma iaStream_err_tendsto {Q_real ε₀ : ℝ} (hQ1 : 1 ≤ Q_real) (hε₀ : 0 ≤ ε₀)
    (hR_nn : 0 ≤ (1 - 5 * ε₀) * Real.logb 2 Q_real - 2) :
    let R_sub : ℝ := (1 - 5 * ε₀) * Real.logb 2 Q_real - 2
    let M_stream : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_sub))
    Tendsto (fun n : ℕ ↦
      (M_stream n : ℝ) * (2 : ℝ) ^ n * Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ))) atTop (nhds 0) := by
  intro R_sub M_stream
  have hQ_pos : 0 < Q_real := lt_of_lt_of_le zero_lt_one hQ1
  have hrpow_logb : (2 : ℝ) ^ Real.logb 2 Q_real = Q_real :=
    Real.rpow_logb two_pos (by norm_num) hQ_pos
  have hupper : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun n ↦ ?_)
    (fun n ↦ ?_)
  · positivity
  · have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R_sub) :=
      Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg n) hR_nn)
    have hM_le : (M_stream n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R_sub) := by
      have hlt : (M_stream n : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R_sub) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have h2pow : (2 : ℝ) ^ ((n : ℝ) * R_sub) =
        Q_real ^ ((1 - 5 * ε₀) * (n : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) := by
      calc (2 : ℝ) ^ ((n : ℝ) * R_sub)
          = (2 : ℝ) ^ (Real.logb 2 Q_real * ((1 - 5 * ε₀) * (n : ℝ)) +
              (-(2 : ℝ) * (n : ℝ))) := by congr 1; dsimp [R_sub]; ring
        _ = (2 : ℝ) ^ (Real.logb 2 Q_real * ((1 - 5 * ε₀) * (n : ℝ))) *
              (2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) := Real.rpow_add two_pos _ _
        _ = ((2 : ℝ) ^ Real.logb 2 Q_real) ^ ((1 - 5 * ε₀) * (n : ℝ)) *
              (2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) := by rw [Real.rpow_mul two_pos.le]
        _ = Q_real ^ ((1 - 5 * ε₀) * (n : ℝ)) * (2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) := by
              rw [hrpow_logb]
    have h2mul : (2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add two_pos,
        show -(2 : ℝ) * (n : ℝ) + (n : ℝ) = -(n : ℝ) by ring,
        Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_eq_one_div, one_div_pow]
    have hQ_le1 : Q_real ^ ((1 - 5 * ε₀) * (n : ℝ)) * Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ)) ≤ 1 := by
      rw [← Real.rpow_add hQ_pos,
        show (1 - 5 * ε₀) * (n : ℝ) + -(1 - 4 * ε₀) * (n : ℝ) = -ε₀ * (n : ℝ) by ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by nlinarith)
    calc (M_stream n : ℝ) * (2 : ℝ) ^ n * Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ))
        ≤ (2 * (2 : ℝ) ^ ((n : ℝ) * R_sub)) * (2 : ℝ) ^ n *
            Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ)) := by gcongr
      _ = 2 * ((2 : ℝ) ^ (-(2 : ℝ) * (n : ℝ)) * (2 : ℝ) ^ n) *
            (Q_real ^ ((1 - 5 * ε₀) * (n : ℝ)) * Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ))) := by
            rw [h2pow]; ring
      _ = 2 * (1 / 2 : ℝ) ^ n *
            (Q_real ^ ((1 - 5 * ε₀) * (n : ℝ)) * Q_real ^ (-(1 - 4 * ε₀) * (n : ℝ))) := by
            rw [h2mul]
      _ ≤ 2 * (1 / 2 : ℝ) ^ n * 1 := by gcongr
      _ = 2 * (1 / 2 : ℝ) ^ n := mul_one _

private lemma iaRate_card_le {K T₀ η n₀ : ℕ} {M G : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (hG : IsValidPrecodingMatrix M G) (hT₀ : 0 < T₀)
    {Q_real ε₀ : ℝ} (hε₀ : 0 < ε₀) (hn₀ : 1 / ε₀ ≤ (n₀ : ℝ))
    (hLq_nn : 0 ≤ Real.logb 2 Q_real)
    (hinner_nn : 0 ≤ (1 - 6 * ε₀) * Real.logb 2 Q_real - 2) :
    let R_sub : ℝ := (1 - 5 * ε₀) * Real.logb 2 Q_real - 2
    let R_link : ℝ := ((η ^ (K * K) : ℕ) : ℝ) / (T₀ : ℝ) *
      ((1 - 6 * ε₀) * Real.logb 2 Q_real - 2)
    let M_stream : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_sub))
    ∀ T : ℕ, n₀ * T₀ ≤ T → ∀ p q : Fin K, 0 < G p q →
      msgCard M (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) T p q ≤
        (M_stream (T / T₀)) ^ (η ^ (K * K)) := by
  intro R_sub R_link M_stream T hT p q hpq
  have hM1 : M p q = 1 := hG.msg_eq_one_of_pos hM hpq
  rw [msgCard_def, ite_eq_left hM1, Matrix.of_apply, ite_eq_left hpq, Nat.ceil_le]
  set n : ℕ := T / T₀
  have hn_ge : n₀ ≤ n := (Nat.le_div_iff_mul_le hT₀).mpr hT
  have hn_eps : 1 ≤ (n : ℝ) * ε₀ :=
    (div_le_iff₀ hε₀).mp (hn₀.trans (Nat.cast_le.mpr hn_ge))
  have hT_lt : T < (n + 1) * T₀ := by
    have hmod : T % T₀ < T₀ := Nat.mod_lt T hT₀
    have hdiv := Nat.div_add_mod T T₀
    change T₀ * n + T % T₀ = T at hdiv
    nlinarith
  have hT_div_le : (T : ℝ) / (T₀ : ℝ) ≤ (n : ℝ) + 1 := by
    have hT₀R : (0 : ℝ) < (T₀ : ℝ) := Nat.cast_pos.mpr hT₀
    rw [div_le_iff₀ hT₀R]
    exact_mod_cast hT_lt.le
  have hexp_le : (T : ℝ) * R_link ≤ ((n : ℝ) * R_sub) * ((η ^ (K * K) : ℕ) : ℝ) := by
    have h1 : (T : ℝ) * R_link =
        ((T : ℝ) / (T₀ : ℝ)) * ((1 - 6 * ε₀) * Real.logb 2 Q_real - 2) *
          ((η ^ (K * K) : ℕ) : ℝ) := by
      dsimp [R_link]; ring
    have h2 : ((T : ℝ) / (T₀ : ℝ)) * ((1 - 6 * ε₀) * Real.logb 2 Q_real - 2) ≤
        ((n : ℝ) + 1) * ((1 - 6 * ε₀) * Real.logb 2 Q_real - 2) :=
      mul_le_mul_of_nonneg_right hT_div_le hinner_nn
    have hdiff : ((n : ℝ) + 1) * ((1 - 6 * ε₀) * Real.logb 2 Q_real - 2) ≤ (n : ℝ) * R_sub := by
      dsimp [R_sub]
      have hprod : 0 ≤ ((n : ℝ) * ε₀ - 1 + 6 * ε₀) * Real.logb 2 Q_real :=
        mul_nonneg (by linarith) hLq_nn
      linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_right (h2.trans hdiff) (Nat.cast_nonneg _)
  have h2pow_le : (2 : ℝ) ^ ((T : ℝ) * R_link) ≤ ((M_stream n ^ (η ^ (K * K)) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    calc (2 : ℝ) ^ ((T : ℝ) * R_link)
        ≤ (2 : ℝ) ^ (((n : ℝ) * R_sub) * ((η ^ (K * K) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = ((2 : ℝ) ^ ((n : ℝ) * R_sub)) ^ (η ^ (K * K)) := by
          rw [Real.rpow_mul two_pos.le, Real.rpow_natCast]
      _ ≤ (M_stream n : ℝ) ^ (η ^ (K * K)) := by
          gcongr
          exact Nat.le_ceil _
  exact h2pow_le

private lemma tendsto_iaNormalizedSumRate {A_score C_pow ε₀ : ℝ} (hC : 0 < C_pow)
    {Q_of : ℝ → ℝ}
    (hQ_bnd : ∀ᶠ P in atTop, P / (4 * C_pow) ≤ Q_of P ∧ Q_of P ≤ P / C_pow) :
    Tendsto (fun P : ℝ ↦
      A_score * ((1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2) / Real.logb 2 P)
      atTop (nhds ((1 - 6 * ε₀) * A_score)) := by
  have hlog_atTop : Tendsto (fun P : ℝ ↦ Real.logb 2 P) atTop atTop := by
    simpa [Real.logb] using Real.tendsto_log_atTop.atTop_div_const (Real.log_pos one_lt_two)
  have hratio_const : ∀ c : ℝ, 0 < c →
      Tendsto (fun P : ℝ ↦ Real.logb 2 (P / c) / Real.logb 2 P) atTop (nhds 1) := by
    intro c hc
    have hlim : Tendsto (fun P : ℝ ↦ 1 - Real.logb 2 c / Real.logb 2 P) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_atTop)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    have hPpos : 0 < P := by linarith
    have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos one_lt_two (by linarith)).ne'
    rw [Real.logb_div hPpos.ne' hc.ne', sub_div, div_self hlogP]
  have hratio_Q : Tendsto (fun P : ℝ ↦ Real.logb 2 (Q_of P) / Real.logb 2 P) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hratio_const (4 * C_pow) (by positivity))
      (hratio_const C_pow hC) ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ), hQ_bnd] with P hP ⟨hQ_lo, _⟩
      have hlogP : 0 ≤ Real.logb 2 P := (Real.logb_pos one_lt_two (by linarith)).le
      have hP4C : 0 < P / (4 * C_pow) := div_pos (by linarith) (by positivity)
      exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two hP4C hQ_lo) hlogP
    · filter_upwards [eventually_ge_atTop (2 : ℝ), hQ_bnd] with P hP ⟨hQ_lo, hQ_hi⟩
      have hlogP : 0 ≤ Real.logb 2 P := (Real.logb_pos one_lt_two (by linarith)).le
      have hQpos : 0 < Q_of P := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hQ_lo
      exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le one_lt_two hQpos hQ_hi) hlogP
  have h2div : Tendsto (fun P : ℝ ↦ (2 : ℝ) / Real.logb 2 P) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hmain : Tendsto (fun P : ℝ ↦
      A_score * ((1 - 6 * ε₀) * (Real.logb 2 (Q_of P) / Real.logb 2 P) - 2 / Real.logb 2 P))
      atTop (nhds ((1 - 6 * ε₀) * A_score)) := by
    simpa [mul_comm] using
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul hratio_Q).sub h2div)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
  have hlogP : Real.logb 2 P ≠ 0 := (Real.logb_pos one_lt_two (by linarith)).ne'
  field_simp

private lemma normalizedSumRate_iaMatrix {K : ℕ} {M G : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (hG : IsValidPrecodingMatrix M G) (P R_link : ℝ) :
    normalizedSumRate M P (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) =
      (matrixL0Norm G : ℝ) * R_link / Real.logb 2 P := by
  rw [normalizedSumRate_def]
  have hrow : ∀ p : Fin K,
      (∑ q ∈ Finset.univ.filter (fun q ↦ M p q = 1),
        (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) p q / Real.logb 2 P) =
        (rowL0Norm G p : ℝ) * (R_link / Real.logb 2 P) := by
    intro p
    have hcongr : ∀ q ∈ Finset.univ.filter (fun q ↦ M p q = 1),
        (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) p q / Real.logb 2 P =
          if 0 < G p q then R_link / Real.logb 2 P else 0 := fun q _ ↦ by
      rw [Matrix.of_apply]; split_ifs <;> simp
    have hfilt : (Finset.univ.filter (fun q : Fin K ↦ M p q = 1)).filter (fun q ↦ 0 < G p q) =
        Finset.univ.filter (fun q : Fin K ↦ 0 < G p q) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG.msg_eq_one_of_pos hM h, h⟩⟩
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
      ← rowL0Norm_def]
  simp_rw [hrow, ← Finset.sum_mul, ← Nat.cast_sum, ← matrixL0Norm_eq_sum_rowL0Norm]
  ring

private lemma puzzleScore_mul_pow_eps_le_sumDoF {K η : ℕ} (hη : 1 ≤ η)
    {M N G : Matrix (Fin K) (Fin K) ℕ} (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N)
    (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G) (hGpos : 0 < matrixL0Norm G)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ 1 / 16) :
    (1 - 6 * ε₀) * (((matrixL0Norm G : ℝ) * (η : ℝ) ^ (K * K)) /
      (maxColBlockLength N G (K * K) η : ℝ)) ≤ sumDoF M N μ_re := by
  let Γ := K * K
  let T₀ := maxColBlockLength N G Γ η
  have hT₀_pos : 1 ≤ T₀ := one_le_maxColBlockLength hGpos Γ hη
  have hK_pos : 0 < K := by
    rw [matrixL0Norm_def, Finset.card_pos] at hGpos
    rcases hGpos with ⟨⟨p, _⟩, _⟩
    exact Fin.pos p
  obtain ⟨ξ, hξ_bd, hξ_ae⟩ :=
    exists_bounded_iaSeed_fullRank_ae hG (fun p ↦ le_maxColBlockLength N G Γ η p) (μ_re := μ_re)
  obtain ⟨R_zf, hR_zf, hgood⟩ := exists_goodFadingSet_measure_ge N G hsupp ξ hξ_ae hε₀
  let Δ : ℝ := Real.sqrt (4 * R_zf / ε₀)
  have hΔ : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = 4 * R_zf / ε₀ := Real.sq_sqrt (by positivity)
  have hratio : 4 * R_zf / Δ ^ 2 = ε₀ := by rw [hΔ_sq]; field_simp
  have hq2 : 2 * (ε₀ + 4 * R_zf / Δ ^ 2) ≤ 1 := by linarith
  obtain ⟨B_U, hBU_pos, hBU⟩ := exists_precoding_norm_sq_bound N G ξ hξ_bd H_max η
  let C_pow : ℝ := 2 * B_U * (K : ℝ) * ((η ^ Γ : ℕ) : ℝ) * Δ ^ 2
  have hC_pow_pos : 0 < C_pow := by positivity
  let L_of : ℝ → ℕ := fun P ↦ Nat.floor (Real.sqrt (P / C_pow))
  let Q_of : ℝ → ℝ := fun P ↦ ((L_of P * L_of P : ℕ) : ℝ)
  let A_score : ℝ := ((matrixL0Norm G : ℝ) * ((η ^ Γ : ℕ) : ℝ)) / (T₀ : ℝ)
  have hQ_bounds : ∀ P : ℝ, max 2 (16 * C_pow) ≤ P →
      4 ≤ L_of P ∧ P / (4 * C_pow) ≤ Q_of P ∧ Q_of P ≤ P / C_pow := by
    intro P hP
    have hP_ge : 16 ≤ P / C_pow := (le_div_iff₀ hC_pow_pos).mpr (le_of_max_le_right hP)
    have hsqrt4 : (4 : ℝ) ≤ Real.sqrt (P / C_pow) := by
      have h4 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h4]
      exact Real.sqrt_le_sqrt (by linarith)
    have hL4 : 4 ≤ L_of P := Nat.le_floor hsqrt4
    have hL_le_sqrt : (L_of P : ℝ) ≤ Real.sqrt (P / C_pow) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsqrt_le_2L : Real.sqrt (P / C_pow) / 2 ≤ (L_of P : ℝ) := by
      have hlt : Real.sqrt (P / C_pow) < (L_of P : ℝ) + 1 := Nat.lt_floor_add_one _
      have hL1 : (1 : ℝ) ≤ (L_of P : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_of P)
      linarith
    have hQ_eq : Q_of P = (L_of P : ℝ) ^ 2 := by dsimp [Q_of]; push_cast; ring
    have hQ_lo : P / (4 * C_pow) ≤ Q_of P := by
      rw [hQ_eq]
      calc P / (4 * C_pow) = (Real.sqrt (P / C_pow) / 2) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        _ ≤ (L_of P : ℝ) ^ 2 := by gcongr
    have hQ_hi : Q_of P ≤ P / C_pow := by
      rw [hQ_eq]
      calc (L_of P : ℝ) ^ 2 ≤ (Real.sqrt (P / C_pow)) ^ 2 := by gcongr
        _ = P / C_pow := Real.sq_sqrt (by positivity)
    exact ⟨hL4, hQ_lo, hQ_hi⟩
  have hAchieve : ∀ᶠ P in atTop,
      A_score * ((1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2) / Real.logb 2 P ≤
        sSup (normalizedSumRate M P '' capacityRegion M N μ_re P) := by
    filter_upwards [eventually_ge_atTop (max 2 (16 * C_pow))] with P hP
    obtain ⟨hL4, hQ_lo, hQ_hi⟩ := hQ_bounds P hP
    have hP2 : (2 : ℝ) ≤ P := le_of_max_le_left hP
    have hP0 : 0 ≤ P := by linarith
    have hQ16 : (16 : ℝ) ≤ Q_of P := by
      have h16 : (16 : ℕ) ≤ L_of P * L_of P := by nlinarith
      dsimp [Q_of]
      exact_mod_cast h16
    have hLq4 : 4 ≤ Real.logb 2 (Q_of P) := by
      have h4eq : (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
      rw [h4eq]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    have hRsub_nn : 0 ≤ (1 - 5 * ε₀) * Real.logb 2 (Q_of P) - 2 := by
      have h1 : (11 / 16 : ℝ) * 4 ≤ (1 - 5 * ε₀) * Real.logb 2 (Q_of P) :=
        mul_le_mul (by linarith) hLq4 (by norm_num) (by linarith)
      linarith
    have hinner_nn : 0 ≤ (1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2 := by
      have h1 : (10 / 16 : ℝ) * 4 ≤ (1 - 6 * ε₀) * Real.logb 2 (Q_of P) :=
        mul_le_mul (by linarith) hLq4 (by norm_num) (by linarith)
      linarith
    let R_sub : ℝ := (1 - 5 * ε₀) * Real.logb 2 (Q_of P) - 2
    let R_link : ℝ := ((η ^ Γ : ℕ) : ℝ) / (T₀ : ℝ) *
      ((1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2)
    let M_stream : ℕ → ℕ := fun n ↦ Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R_sub))
    let n₀ : ℕ := Nat.ceil (1 / ε₀) + 1
    have hn₀ : 1 ≤ n₀ := Nat.le_add_left 1 _
    have hn₀_eps : 1 / ε₀ ≤ (n₀ : ℝ) := by
      have h1 : 1 / ε₀ ≤ (Nat.ceil (1 / ε₀) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (1 / ε₀) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast Nat.le_succ _
      exact h1.trans h2
    have hM_stream_pos : ∀ n, n₀ ≤ n → 1 ≤ M_stream n := fun n _ ↦
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos two_pos _)).ne'
    have hR_link_nn : 0 ≤ R_link := mul_nonneg (by positivity) hinner_nn
    have hP_pow : 2 * B_U * (K : ℝ) * ((η ^ Γ : ℕ) : ℝ) * Δ ^ 2 * (L_of P : ℝ) ^ 2 ≤ P := by
      have hQ_eq : (L_of P : ℝ) ^ 2 = Q_of P := by dsimp [Q_of]; push_cast; ring
      rw [hQ_eq]
      exact (mul_le_mul_of_nonneg_left hQ_hi hC_pow_pos.le).trans_eq
        (mul_div_cancel₀ P hC_pow_pos.ne')
    have hM_card_le := iaRate_card_le (η := η) hM hG hT₀_pos hε₀ hn₀_eps (by linarith) hinner_nn
    have hErr := iaStream_err_tendsto (Q_real := Q_of P) (by linarith) hε₀.le hRsub_nn
    have hErr' : Tendsto (fun n : ℕ ↦ (M_stream n : ℝ) * (2 : ℝ) ^ n *
        ((L_of P * L_of P : ℕ) : ℝ) ^ (-(1 - 2 * (ε₀ + 4 * R_zf / Δ ^ 2)) * (n : ℝ)))
        atTop (nhds 0) := by
      simpa only [hratio, show ε₀ + ε₀ = 2 * ε₀ by ring,
        show 2 * (2 * ε₀) = 4 * ε₀ by ring] using hErr
    have hmem := iaRateMatrix_mem_capacityRegion hM hN hMN hG hGpos hη
      (fun p ↦ le_maxColBlockLength N G Γ η p) ξ hε₀ hR_zf hgood hΔ hq2
      (by omega : 2 ≤ L_of P) hBU hP_pow hR_link_nn M_stream hn₀ hM_stream_pos
      hM_card_le hErr'
    have hrate_eq : normalizedSumRate M P (Matrix.of fun p q ↦ if 0 < G p q then R_link else 0) =
        A_score * ((1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2) / Real.logb 2 P := by
      rw [normalizedSumRate_iaMatrix hM hG P R_link]
      dsimp [A_score, R_link]; ring
    rw [← hrate_eq]
    exact le_csSup (bddAbove_normalizedSumRate_capacityRegion M N hH hsupp hP0) ⟨_, hmem, rfl⟩
  have hlim : Tendsto (fun P : ℝ ↦
      A_score * ((1 - 6 * ε₀) * Real.logb 2 (Q_of P) - 2) / Real.logb 2 P)
      atTop (nhds ((1 - 6 * ε₀) * A_score)) := by
    refine tendsto_iaNormalizedSumRate hC_pow_pos ?_
    filter_upwards [eventually_ge_atTop (max 2 (16 * C_pow))] with P hP
    exact ⟨(hQ_bounds P hP).2.1, (hQ_bounds P hP).2.2⟩
  have hlimsup : (1 - 6 * ε₀) * A_score ≤ sumDoF M N μ_re := by
    rw [sumDoF_def, ← hlim.limsup_eq]
    exact limsup_le_limsup hAchieve hlim.isCoboundedUnder_le
      (isBoundedUnder_sSup_capacityRegion M N hH hsupp)
  simpa [A_score, Γ, T₀] using hlimsup

end Theorem1Helpers

/-! ### 2. Operational Theorem 1 (`\label{thm:dof_lower_bound}`) -/

section Theorem1Main

/-- Finite-$\eta$ operational achievability lower bound: for every valid precoding index matrix
$\mathbf{G}$ with $\|\mathbf{G}\|_0 > 0$ and every $\eta \ge 1$,
$\frac{\|\mathbf{G}\|_0 \, \eta^{K^2}}{\max_p (\|\mathbf{G}[p, :]\|_0 \eta^{K^2} +
  g^{(p)} (\eta + 1)^{K^2})} \le \mathrm{Sum\text{-}DoF}(\mathbf{M}, \mathbf{N})$. -/
theorem puzzleScore_mul_pow_le_sumDoF {K η : ℕ} (hη : 1 ≤ η)
    {M N G : Matrix (Fin K) (Fin K) ℕ} (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N)
    (hMN : MatrixSub M N) (hG : IsValidPrecodingMatrix M G) (hGpos : 0 < matrixL0Norm G)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ((matrixL0Norm G : ℝ) * (η : ℝ) ^ (K * K)) / (maxColBlockLength N G (K * K) η : ℝ) ≤
      sumDoF M N μ_re := by
  let A_score : ℝ :=
    ((matrixL0Norm G : ℝ) * (η : ℝ) ^ (K * K)) / (maxColBlockLength N G (K * K) η : ℝ)
  have hseq : ∀ n : ℕ,
      (1 - 6 * ((1 : ℝ) / (16 * ((n : ℝ) + 1)))) * A_score ≤ sumDoF M N μ_re := fun n ↦
    puzzleScore_mul_pow_eps_le_sumDoF hη hM hN hMN hG hGpos hH hsupp (by positivity) (by
      rw [div_le_iff₀ (by positivity)]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith)
  have hlim : Tendsto (fun n : ℕ ↦
      (1 - 6 * ((1 : ℝ) / (16 * ((n : ℝ) + 1)))) * A_score) atTop (nhds A_score) := by
    have hden : Tendsto (fun n : ℕ ↦ (16 : ℝ) * ((n : ℝ) + 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hfrac : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (16 * ((n : ℝ) + 1))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (6 : ℝ))).mul hfrac)).mul tendsto_const_nhds
  exact le_of_tendsto hlim (Eventually.of_forall hseq)

/-- **Theorem 1 (`\label{thm:dof_lower_bound}`, lines 274–290)**: For any $\{0, 1\}$-matrices
$\mathbf{M} \subseteq \mathbf{N}$ and any bounded atomless real fading component distribution
$\mu_{\mathrm{re}}$ supported on $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$,
$$\mathrm{Sum\text{-}DoF}_{\mathrm{Lb}}(\mathbf{M}, \mathbf{N}) \le
  \mathrm{Sum\text{-}DoF}(\mathbf{M}, \mathbf{N}).$$ -/
theorem theorem1_sumDoFLb_le_sumDoF {K : ℕ} {M N : Matrix (Fin K) (Fin K) ℕ}
    (hM : IsZeroOneMatrix M) (hN : IsZeroOneMatrix N) (hMN : MatrixSub M N)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    sumDoFLb M N ≤ sumDoF M N μ_re := by
  rw [sumDoFLb_le_iff]
  intro G hG
  rcases Nat.eq_zero_or_pos (matrixL0Norm G) with hG0 | hGpos
  · rw [puzzleScore_def, hG0, Nat.cast_zero, zero_div]
    exact zero_le_sumDoF M N hH hsupp
  · have hbound : ∀ᶠ η : ℕ in atTop,
        puzzleScore N G * ((η : ℝ) / ((η : ℝ) + 1)) ^ (K * K) ≤ sumDoF M N μ_re := by
      filter_upwards [eventually_ge_atTop 1] with η hη
      exact (puzzleScore_mul_pow_le_div_maxColBlockLength hGpos (K * K) hη).trans
        (puzzleScore_mul_pow_le_sumDoF hη hM hN hMN hG hGpos hH hsupp)
    have hratio : Tendsto (fun η : ℕ ↦ (η : ℝ) / ((η : ℝ) + 1)) atTop (nhds 1) := by
      have hden : Tendsto (fun η : ℕ ↦ (η : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
      have h1 : Tendsto (fun η : ℕ ↦ 1 - 1 / ((η : ℝ) + 1)) atTop (nhds 1) := by
        simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
      refine h1.congr fun η ↦ ?_
      have hne : (η : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hlim : Tendsto (fun η : ℕ ↦
        puzzleScore N G * ((η : ℝ) / ((η : ℝ) + 1)) ^ (K * K)) atTop
        (nhds (puzzleScore N G)) := by
      simpa using tendsto_const_nhds.mul (hratio.pow (K * K))
    exact le_of_tendsto hlim hbound

end Theorem1Main

/-! ### 3. Operational Corollary 1 (`\label{cor:dof_lower_bounds}`) -/

section OperationalCorollary1

/-- **Corollary 1 (`\label{cor:dof_lower_bounds}`, backward cyclic-band convention)**: For the
symmetric cyclic-band channel `cyclicBandMatrix K m` ($0 < m \le K$),
$$\mathrm{Sum\text{-}DoF} \ge \frac{K m - (K \bmod m)}{2 m - 1}.$$ -/
theorem corollary1_sumDoF_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ((K * m - K % m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤
      sumDoF (cyclicBandMatrix K m) (cyclicBandMatrix K m) μ_re :=
  (corollary1_sumDoFLb_ge hm hmK).trans
    (theorem1_sumDoFLb_le_sumDoF (isZeroOneMatrix_cyclicBandMatrix K m)
      (isZeroOneMatrix_cyclicBandMatrix K m) (MatrixSub.refl _) hH hsupp)

/-- **Corollary 1 (`\label{cor:dof_lower_bounds}`, forward cyclic-band convention,
`\label{eqn:special_case}`)**: For `cyclicBandMatrixForward K m` ($0 < m \le K$),
$$\mathrm{Sum\text{-}DoF} \ge \frac{K m - (K \bmod m)}{2 m - 1}.$$ -/
theorem corollary1_sumDoF_forward_ge {K m : ℕ} (hm : 0 < m) (hmK : m ≤ K)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ((K * m - K % m : ℕ) : ℝ) / ((2 * m - 1 : ℕ) : ℝ) ≤
      sumDoF (cyclicBandMatrixForward K m) (cyclicBandMatrixForward K m) μ_re :=
  (corollary1_sumDoFLb_forward_ge hm hmK).trans
    (theorem1_sumDoFLb_le_sumDoF (isZeroOneMatrix_cyclicBandMatrixForward K m)
      (isZeroOneMatrix_cyclicBandMatrixForward K m) (MatrixSub.refl _) hH hsupp)

/-- **Corollary 1 special case $m = K$ (Section III-A, line 326)**: Full $K \times K$ X-channel
satisfies $\mathrm{Sum\text{-}DoF} \ge \frac{K^2}{2 K - 1}$. -/
theorem corollary1_sumDoF_self_ge {K : ℕ} (hK : 0 < K)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ((K * K : ℕ) : ℝ) / ((2 * K - 1 : ℕ) : ℝ) ≤
      sumDoF (cyclicBandMatrix K K) (cyclicBandMatrix K K) μ_re := by
  have h := corollary1_sumDoF_ge (K := K) (m := K) hK le_rfl hH hsupp
  rwa [Nat.mod_self, Nat.sub_zero] at h

/-- **Corollary 1 special case $m = K - 1$ (Section III-A, line 328)**: Partially connected
$K$-user X-channel ($K \ge 3$) satisfies
$\mathrm{Sum\text{-}DoF} \ge \frac{K (K - 1) - 1}{2 K - 3}$. -/
theorem corollary1_sumDoF_sub_one_ge {K : ℕ} (hK : 3 ≤ K)
    {μ_re : Measure ℝ} [IsProbabilityMeasure μ_re] [NullSingletonClass μ_re]
    {H_max : ℝ} (hH : 0 < H_max) (hsupp : ∀ᵐ x ∂μ_re, |x| ≤ H_max) :
    ((K * (K - 1) - 1 : ℕ) : ℝ) / ((2 * K - 3 : ℕ) : ℝ) ≤
      sumDoF (cyclicBandMatrix K (K - 1)) (cyclicBandMatrix K (K - 1)) μ_re := by
  have h := corollary1_sumDoF_ge (K := K) (m := K - 1) (by omega) (by omega) hH hsupp
  rwa [Nat.mod_eq_sub_mod (by omega), show K - (K - 1) = 1 by omega,
    Nat.mod_eq_of_lt (by omega), show 2 * (K - 1) - 1 = 2 * K - 3 by omega] at h

end OperationalCorollary1

/-! ### 4. Unconditional Joint-Hypothesis Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Unconditional joint-hypothesis non-vacuity witness for `theorem1_sumDoFLb_le_sumDoF`,
instantiated on the $3$-user interference channel (`example1M`, `example1N`) and the uniform
atomless fading distribution `unitUniformMeasure` on `[-1, 1]`. -/
theorem theorem1_nonvacuity_witness :
    IsZeroOneMatrix example1M ∧ IsZeroOneMatrix example1N ∧ MatrixSub example1M example1N ∧
      IsProbabilityMeasure unitUniformMeasure ∧ NullSingletonClass unitUniformMeasure ∧
      (0 : ℝ) < 1 ∧ (∀ᵐ x ∂unitUniformMeasure, |x| ≤ 1) ∧
      (3 / 2 : ℝ) ≤ sumDoFLb example1M example1N ∧
      sumDoFLb example1M example1N ≤ sumDoF example1M example1N unitUniformMeasure := by
  have hM : IsZeroOneMatrix example1M := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> decide
  have hN : IsZeroOneMatrix example1N := fun _ _ ↦ Or.inr rfl
  have hMN : MatrixSub example1M example1N := fun p q ↦ by
    fin_cases p <;> fin_cases q <;> decide
  have hlb : (3 / 2 : ℝ) ≤ sumDoFLb example1M example1N := by
    have h1 := example1_scores
    rw [← h1.2.2.2.2.2.2.1]
    exact puzzleScore_le_sumDoFLb h1.1
  exact ⟨hM, hN, hMN, inferInstance, inferInstance, one_pos,
    ae_abs_le_one_unitUniformMeasure, hlb,
    theorem1_sumDoFLb_le_sumDoF hM hN hMN one_pos ae_abs_le_one_unitUniformMeasure⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `corollary1_sumDoF_ge`,
instantiated on the Section IV cyclic-band channel (`K = 5, m = 2`) and the uniform atomless
fading distribution `unitUniformMeasure` on `[-1, 1]`. -/
theorem corollary1_nonvacuity_witness :
    0 < (2 : ℕ) ∧ (2 : ℕ) ≤ 5 ∧
      IsProbabilityMeasure unitUniformMeasure ∧ NullSingletonClass unitUniformMeasure ∧
      (0 : ℝ) < 1 ∧ (∀ᵐ x ∂unitUniformMeasure, |x| ≤ 1) ∧
      (3 : ℝ) ≤ sumDoF (cyclicBandMatrix 5 2) (cyclicBandMatrix 5 2) unitUniformMeasure := by
  have h := corollary1_sumDoF_ge (K := 5) (m := 2) (by decide) (by decide)
    one_pos ae_abs_le_one_unitUniformMeasure
  norm_num at h
  exact ⟨by decide, by decide, inferInstance, inferInstance, one_pos,
    ae_abs_le_one_unitUniformMeasure, h⟩

end NonVacuityWitnesses

end Papers.arxiv_2402_02189
