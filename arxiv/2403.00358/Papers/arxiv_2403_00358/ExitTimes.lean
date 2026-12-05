module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.RadialRecurrence

import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Finite-Horizon Radial Exit Times

Finite-horizon exit time counts `exitTime` and `revExitTime` for the discrete concentric
recurrences `T_op` and `revT_op`, monotonicity, superadditivity (`\eqref{masuzu}`), logarithmic
divergence (`lem:0815`), uniform upper exit-time bounds (`lem:1109`), and uniform lower exit-time
bounds (`lem:seqconti`, `lem:4`) for Kuniyasu Misu, *"A game-theoretic approach to the asymptotic
behavior of solutions to an obstacle problem for the mean curvature flow equation"*
(`arXiv:2403.00358`), under standard Lean axioms.

## Main declarations

* `exitTime`, `exitTime_superadd`, `lem_0815`, `lem_1109`, `lem_seqconti`.
* `revExitTime`, `lem_4`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Finite-Horizon Exit Times (`\eqref{eqdef:exittime}`, `lem:0815`–`lem:4`) -/

/-- Exit time `t_ε(a, b) = ε² |{n ∈ ℕ | T_{ε²}^n(a) < b}|` (`\eqref{eqdef:exittime}`). -/
def exitTime (ν ε a b : ℝ) : ℝ :=
  ε ^ 2 * (Nat.card {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} : ℝ)

theorem exitTime_def (ν ε a b : ℝ) :
    exitTime ν ε a b = ε ^ 2 * (Nat.card {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} : ℝ) := by
  rw [exitTime]

theorem exitTime_nonneg (ν ε a b : ℝ) : 0 ≤ exitTime ν ε a b := by rw [exitTime_def]; positivity

theorem exitTime_eq_ncard (ν ε a b : ℝ) :
    exitTime ν ε a b = ε ^ 2 * ({n : ℕ | (T_op ν (ε ^ 2))^[n] a < b}.ncard : ℝ) := by
  rw [exitTime_def, Nat.card_coe_set_eq]

theorem finite_exitSet {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) (a : ℝ) {b : ℝ}
    (hb : b < ν⁻¹ + ν / 2 * ε ^ 2) :
    {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b}.Finite := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_T_op_iterate hν hε a).eventually (Ioi_mem_nhds hb))
  refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  exact (not_lt.mpr (hN n (not_lt.mp hge)).le) hn

theorem exitTime_mono_right {ν ε a b₁ b₂ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hb : b₁ ≤ b₂) (hb₂ : b₂ < ν⁻¹ + ν / 2 * ε ^ 2) :
    exitTime ν ε a b₁ ≤ exitTime ν ε a b₂ := by
  rw [exitTime_eq_ncard, exitTime_eq_ncard]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  exact_mod_cast Set.ncard_le_ncard (fun _ hn ↦ lt_of_lt_of_le hn hb) (finite_exitSet hν hε a hb₂)

theorem exitTime_mono_left {ν ε a₁ a₂ b : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹) (ha : ν * ε ^ 2 ≤ a₁) (haa : a₁ ≤ a₂)
    (hb : b < ν⁻¹ + ν / 2 * ε ^ 2) :
    exitTime ν ε a₂ b ≤ exitTime ν ε a₁ b := by
  have hε2 := sq_mul_le_two_of_le hν hε.le hε_bd
  have hiter : ∀ n : ℕ, ν * ε ^ 2 ≤ (T_op ν (ε ^ 2))^[n] a₁ ∧
      (T_op ν (ε ^ 2))^[n] a₁ ≤ (T_op ν (ε ^ 2))^[n] a₂ := by
    intro n; induction n with
    | zero => simpa using ⟨ha, haa⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2 _, T_op_mono (sq_nonneg ε) ih.1 ih.2⟩
  rw [exitTime_eq_ncard, exitTime_eq_ncard]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  exact_mod_cast Set.ncard_le_ncard (fun n hn ↦ (hiter n).2.trans_lt hn)
    (finite_exitSet hν hε a₁ hb)

private lemma exitSet_eq_range_of_strictMono {f : ℕ → ℝ} {b : ℝ}
    (hf : StrictMono f) (hex : ∃ n : ℕ, b ≤ f n) :
    ∃ m : ℕ, {n : ℕ | f n < b} = (Finset.range m : Set ℕ) ∧ b ≤ f m ∧ ∀ k < m, f k < b := by
  classical
  let m : ℕ := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex, fun k hk ↦ not_le.mp (Nat.find_min hex hk)⟩
  ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun hn ↦ by by_contra hge; exact (not_lt.mpr ((Nat.find_spec hex).trans
    (hf.monotone (not_lt.mp hge)))) hn, fun hn ↦ not_le.mp (Nat.find_min hex hn)⟩

private lemma exitSet_eq_range {ν ε a b : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (ha : ν * ε ^ 2 ≤ a) (hab : a ≤ b) (hb : b < ν⁻¹ + ν / 2 * ε ^ 2) :
    ∃ m : ℕ, {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} = (Finset.range m : Set ℕ) ∧
      exitTime ν ε a b = ε ^ 2 * (m : ℝ) ∧ b ≤ (T_op ν (ε ^ 2))^[m] a ∧
      ∀ k < m, (T_op ν (ε ^ 2))^[k] a < b := by
  obtain ⟨_, hmono⟩ := T_op_iterate_lt_monotone hν hε ha (hab.trans_lt hb)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp ((tendsto_T_op_iterate hν hε a).eventually (Ioi_mem_nhds hb))
  obtain ⟨m, hset, hm_ge, hm_lt⟩ := exitSet_eq_range_of_strictMono hmono ⟨N, (hN N le_rfl).le⟩
  exact ⟨m, hset, by rw [exitTime_eq_ncard, hset, Set.ncard_coe_finset, Finset.card_range],
    hm_ge, hm_lt⟩

private lemma exitTime_ge_of_step_ub {ν ε a b : ℝ} (step : ℝ) (hν : 0 < ν) (hε : 0 < ε)
    (ha : ν * ε ^ 2 ≤ a) (hab : a ≤ b) (hb : b < ν⁻¹ + ν / 2 * ε ^ 2) (hstep : 0 < step)
    (hub : ∀ R ∈ Ico a b, T_op ν (ε ^ 2) R - R ≤ step) :
    (b - a) * ε ^ 2 / step ≤ exitTime ν ε a b := by
  obtain ⟨m, _, htm, hm_ge, hm_lt⟩ := exitSet_eq_range hν hε ha hab hb
  obtain ⟨_, hmono⟩ := T_op_iterate_lt_monotone hν hε ha (hab.trans_lt hb)
  have hsum : (T_op ν (ε ^ 2))^[m] a - a =
      ∑ j ∈ Finset.range m, ((T_op ν (ε ^ 2))^[j + 1] a - (T_op ν (ε ^ 2))^[j] a) := by
    simpa using (Finset.sum_range_sub (fun j ↦ (T_op ν (ε ^ 2))^[j] a) m).symm
  have hsum_le : ∑ j ∈ Finset.range m,
      ((T_op ν (ε ^ 2))^[j + 1] a - (T_op ν (ε ^ 2))^[j] a) ≤ (m : ℝ) * step := by
    calc _ ≤ ∑ _j ∈ Finset.range m, step := Finset.sum_le_sum fun j hj ↦ by
            rw [Function.iterate_succ_apply']
            exact hub _ ⟨by simpa using hmono.monotone (Nat.zero_le j),
              hm_lt j (Finset.mem_range.mp hj)⟩
      _ = (m : ℝ) * step := by simp
  rw [htm, div_le_iff₀ hstep]; nlinarith [sq_nonneg ε]

theorem exitTime_eq_zero_of_le {ν ε a b : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (ha : ν * ε ^ 2 ≤ a) (hba : b ≤ a) (ha_lt : a < ν⁻¹ + ν / 2 * ε ^ 2) :
    exitTime ν ε a b = 0 := by
  obtain ⟨_, hmono⟩ := T_op_iterate_lt_monotone hν hε ha ha_lt
  have hset : {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} = ∅ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hba.trans (by simpa using hmono.monotone (Nat.zero_le n))
  rw [exitTime_eq_ncard, hset, Set.ncard_empty, Nat.cast_zero, mul_zero]

/-- Superadditivity of exit time (`\eqref{masuzu}`). -/
theorem exitTime_superadd {ν ε a b c : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (ha : ν * ε ^ 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c < ν⁻¹ + ν / 2 * ε ^ 2) :
    exitTime ν ε a b + exitTime ν ε b c - ε ^ 2 ≤ exitTime ν ε a c := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [exitTime_eq_zero_of_le hν hε ha le_rfl (hbc.trans_lt hc), zero_add]
    linarith [sq_nonneg ε]
  · have hac_lt : a < c := lt_of_lt_of_le hab_lt hbc
    have hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹ := by
      apply le_sqrt_two_inv_of_sq_lt hν hε.le
      have hlt : ν * ε ^ 2 < ν⁻¹ + ν / 2 * ε ^ 2 := ha.trans_lt (lt_trans hac_lt hc)
      calc ε ^ 2 = (2 / ν) * (ν / 2 * ε ^ 2) := by field_simp [hν.ne']
        _ < (2 / ν) * ν⁻¹ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = 2 * (ν⁻¹) ^ 2 := by ring
    obtain ⟨n0, hset_n0, htab, _, hlt_n0⟩ :=
      exitSet_eq_range hν hε ha hab_lt.le (hbc.trans_lt hc)
    obtain ⟨m0, _, htac, hm0_ge, hlt_m0⟩ := exitSet_eq_range hν hε ha hac_lt.le hc
    have hn0_pos : 1 ≤ n0 := by
      by_contra h0; have hn0 : n0 = 0 := by omega
      have h0r : 0 ∈ Finset.range n0 := by rw [← Finset.mem_coe, ← hset_n0]; simpa using hab_lt
      rw [hn0, Finset.mem_range] at h0r; omega
    set d : ℝ := (T_op ν (ε ^ 2))^[n0 - 1] a
    have hd_lt : d < b := hlt_n0 (n0 - 1) (by omega)
    obtain ⟨_, hmono⟩ := T_op_iterate_lt_monotone hν hε ha (lt_trans hac_lt hc)
    have hd_ge : ν * ε ^ 2 ≤ d := ha.trans (by simpa using hmono.monotone (Nat.zero_le (n0 - 1)))
    have hn0_le_m0 : n0 ≤ m0 := by by_contra hgt; linarith [hlt_n0 m0 (lt_of_not_ge hgt)]
    have htdc : exitTime ν ε d c = exitTime ν ε a c - exitTime ν ε a b + ε ^ 2 := by
      have hset_dc : {k : ℕ | (T_op ν (ε ^ 2))^[k] d < c} =
          (Finset.range (m0 - (n0 - 1)) : Set ℕ) := by
        ext k; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
        rw [show (T_op ν (ε ^ 2))^[k] d = (T_op ν (ε ^ 2))^[k + (n0 - 1)] a by
          simp only [d, ← Function.iterate_add_apply]]
        exact ⟨fun hk ↦ by by_contra hge; exact (not_lt.mpr (hm0_ge.trans
          (hmono.monotone (by omega)))) hk, fun hk ↦ hlt_m0 _ (by omega)⟩
      rw [exitTime_eq_ncard, hset_dc, Set.ncard_coe_finset, Finset.card_range, htac, htab]
      rw [Nat.cast_sub ((Nat.sub_le n0 1).trans hn0_le_m0), Nat.cast_sub hn0_pos, Nat.cast_one]
      ring
    linarith [exitTime_mono_left hν hε hε_bd hd_ge hd_lt.le hc]

/-- Logarithmic exit time lower bound in the proof of `lem:0815` (`0_main.tex:911-955`). -/
private lemma exitTime_sub_eps_ge_logb {ν : ℝ} (hν : 0 < ν) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, C * Real.logb 2 ε⁻¹ ≤ exitTime ν ε (ν⁻¹ - ε) ν⁻¹ := by
  set C : ℝ := (4 * ν ^ 2 * (2 + ν))⁻¹; have hC_pos : 0 < C := by positivity
  set ε₀ : ℝ := min (min (1 / (2 * ν)) (1 / 2)) (Real.sqrt C)
  refine ⟨C, hC_pos, ε₀, by positivity, fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  simp only [ε₀, lt_min_iff] at hε1; rcases hε1 with ⟨⟨hε_nu, hε_half⟩, hε_sqrt⟩
  have hε_sq_lt : ε ^ 2 < C := by nlinarith [Real.sq_sqrt hC_pos.le]
  have hC_sub : C ≤ (2 * ν ^ 2 * (2 + ν))⁻¹ - ε ^ 2 := by
    have h2C : 2 * C = (2 * ν ^ 2 * (2 + ν))⁻¹ := by
      simp only [C]; field_simp [show ν ^ 2 * (2 + ν) ≠ 0 by positivity]; norm_num
    linarith
  have hε_le_2nu : ε ≤ (2 * ν)⁻¹ := by simpa [one_div] using hε_nu.le
  have hν_ε_le : ν * ε ^ 2 ≤ ν⁻¹ - ε := by
    have h1 : 2 * ν * ε ≤ 1 := by calc 2 * ν * ε ≤ 2 * ν * (2 * ν)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
    have h2 : ε / 2 ≤ 1 / (4 * ν) := by calc ε / 2 ≤ (2 * ν)⁻¹ / 2 := by linarith
      _ = 1 / (4 * ν) := by field_simp [hν.ne']; norm_num
    have h4 : ν⁻¹ - (2 * ν)⁻¹ = 1 / (2 * ν) := by field_simp [hν.ne']; norm_num
    have h5 : 1 / (4 * ν) ≤ 1 / (2 * ν) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith
  have hinv_gt : (2 : ℝ) < ε⁻¹ := by
    rw [lt_inv_comm₀ (by positivity) hε0]; simpa [one_div] using hε_half
  have hex_pow : ∃ m : ℕ, ε⁻¹ < (2 : ℝ) ^ m := pow_unbounded_of_one_lt ε⁻¹ (by norm_num)
  classical
  let m0 : ℕ := Nat.find hex_pow
  have hm0_gt : ε⁻¹ < (2 : ℝ) ^ m0 := Nat.find_spec hex_pow
  have hm0_pos : 1 ≤ m0 := by
    by_contra h0; have hm0 : m0 = 0 := by omega
    rw [hm0, pow_zero] at hm0_gt; linarith
  have hm0_min : ∀ k < m0, (2 : ℝ) ^ k ≤ ε⁻¹ := fun k hk ↦ not_lt.mp (Nat.find_min hex_pow hk)
  let a : ℕ → ℝ := fun k ↦ ν⁻¹ - ((2 : ℝ) ^ k)⁻¹ * ε
  have ha_step : ∀ k < m0, (2 * ν ^ 2 * (2 + ν))⁻¹ ≤ exitTime ν ε (a k) (a (k + 1)) := by
    intro k hk
    have hpk_le : ((2 : ℝ) ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have ha_ge_nu : ν * ε ^ 2 ≤ a k := hν_ε_le.trans (by simp only [a]; nlinarith)
    have ha_lt_next : a k ≤ a (k + 1) := by
      simp only [a]; have hpow : ((2 : ℝ) ^ (k + 1))⁻¹ ≤ ((2 : ℝ) ^ k)⁻¹ := inv_anti₀
        (by positivity) (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])
      nlinarith
    have ha_next_lt : a (k + 1) < ν⁻¹ + ν / 2 * ε ^ 2 := by
      simp only [a]; linarith [show 0 < ((2 : ℝ) ^ (k + 1))⁻¹ * ε by positivity,
        show 0 < ν / 2 * ε ^ 2 by positivity]
    have ha_k_pos : ν⁻¹ / 2 ≤ a k := by
      have h3 : ν⁻¹ - (2 * ν)⁻¹ = ν⁻¹ / 2 := by field_simp [hν.ne']; norm_num
      simp only [a]; nlinarith
    have ha_k_pos0 : 0 < a k := lt_of_lt_of_le (by positivity) ha_k_pos
    set spd := ν ^ 2 * ε ^ 3 * (2 * ((2 : ℝ) ^ k)⁻¹ + ν * ε)
    have hge_spd := exitTime_ge_of_step_ub spd hν hε0 ha_ge_nu ha_lt_next ha_next_lt
      (by positivity) (fun R ⟨hRa, _⟩ ↦ by
        have h1 := T_op_sub_le ν ε (ha_k_pos0.trans_le hRa)
        have h2a := div_le_div_of_nonneg_left (sq_nonneg ε) ha_k_pos0 hRa
        have h2b := div_le_div_of_nonneg_left (show 0 ≤ ν ^ 2 * ε ^ 4 by positivity)
          (show 0 < 2 * a k by positivity) (show 2 * a k ≤ 2 * R by linarith)
        have h3 : ε ^ 2 / a k - ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * a k) =
            (2 * ((2 : ℝ) ^ k)⁻¹ * ν * ε ^ 3 + ν ^ 2 * ε ^ 4) / (2 * a k) := by
          field_simp [ha_k_pos0.ne', hν.ne']; simp only [a]; field_simp [hν.ne']; ring
        have h4 : (2 * ((2 : ℝ) ^ k)⁻¹ * ν * ε ^ 3 + ν ^ 2 * ε ^ 4) / (2 * a k) ≤ spd := by
          calc _ ≤ (2 * ((2 : ℝ) ^ k)⁻¹ * ν * ε ^ 3 + ν ^ 2 * ε ^ 4) / ν⁻¹ :=
                div_le_div_of_nonneg_left (by positivity) (inv_pos.mpr hν) (by linarith)
            _ = spd := by simp only [spd]; field_simp [hν.ne']
        linarith)
    have hdiff_a : a (k + 1) - a k = ((2 : ℝ) ^ k)⁻¹ * ε / 2 := by
      simp only [a]; rw [pow_succ]; ring
    have hsimp : (a (k + 1) - a k) * ε ^ 2 / spd =
        (2 * ν ^ 2 * (2 + ν * ε * (2 : ℝ) ^ k))⁻¹ := by
      rw [hdiff_a]; simp only [spd]
      field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity, hε0.ne', hν.ne']
    have h2k_le : ε * (2 : ℝ) ^ k ≤ 1 := by
      calc ε * (2 : ℝ) ^ k ≤ ε * ε⁻¹ := mul_le_mul_of_nonneg_left (hm0_min k hk) hε0.le
        _ = 1 := mul_inv_cancel₀ hε0.ne'
    have hden_le : 2 * ν ^ 2 * (2 + ν * ε * (2 : ℝ) ^ k) ≤ 2 * ν ^ 2 * (2 + ν) := by
      have : ν * ε * (2 : ℝ) ^ k ≤ ν := by
        calc _ = ν * (ε * (2 : ℝ) ^ k) := by ring
          _ ≤ ν * 1 := mul_le_mul_of_nonneg_left h2k_le hν.le
          _ = ν := mul_one _
      nlinarith [sq_nonneg ν]
    linarith [inv_anti₀ (show 0 < 2 * ν ^ 2 * (2 + ν * ε * (2 : ℝ) ^ k) by positivity) hden_le]
  have htele_exit : ∀ j : ℕ, 1 ≤ j → j ≤ m0 →
      ∑ k ∈ Finset.range j, (exitTime ν ε (a k) (a (k + 1)) - ε ^ 2) ≤
        exitTime ν ε (a 0) (a j) - ε ^ 2 := by
    intro j hj1 hj2; induction j with
    | zero => omega
    | succ j ih =>
      rcases j with _ | j
      · simp
      · have ihj := ih (by omega) (by omega); rw [Finset.sum_range_succ]
        have hpow_le : ((2 : ℝ) ^ (j + 1))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        have hpow_anti : ((2 : ℝ) ^ (j + 2))⁻¹ ≤ ((2 : ℝ) ^ (j + 1))⁻¹ :=
          inv_anti₀ (by positivity) (by
            rw [pow_succ (2 : ℝ) (j + 1)]
            linarith [show (0 : ℝ) < (2 : ℝ) ^ (j + 1) by positivity])
        have hsup := exitTime_superadd hν hε0 (show ν * ε ^ 2 ≤ a 0 by simpa [a] using hν_ε_le)
          (show a 0 ≤ a (j + 1) by simp only [a]; nlinarith)
          (show a (j + 1) ≤ a (j + 2) by simp only [a]; nlinarith)
          (show a (j + 2) < ν⁻¹ + ν / 2 * ε ^ 2 by
            simp only [a]; linarith [show 0 < ((2 : ℝ) ^ (j + 2))⁻¹ * ε by positivity,
              show 0 < ν / 2 * ε ^ 2 by positivity])
        linarith
  have hsum_ge : (m0 : ℝ) * C ≤ exitTime ν ε (ν⁻¹ - ε) ν⁻¹ := by
    have h1 := htele_exit m0 hm0_pos le_rfl
    have h2 : (m0 : ℝ) * C ≤ ∑ k ∈ Finset.range m0, (exitTime ν ε (a k) (a (k + 1)) - ε ^ 2) := by
      calc (m0 : ℝ) * C = ∑ _k ∈ Finset.range m0, C := by simp
        _ ≤ _ := Finset.sum_le_sum fun k hk ↦ by linarith [ha_step k (Finset.mem_range.mp hk)]
    have hmono_r : exitTime ν ε (a 0) (a m0) ≤ exitTime ν ε (a 0) ν⁻¹ :=
      exitTime_mono_right hν hε0
        (by simp only [a]; linarith [show 0 ≤ ((2 : ℝ) ^ m0)⁻¹ * ε by positivity])
        (by linarith [show 0 < ν / 2 * ε ^ 2 by positivity])
    rw [show a 0 = ν⁻¹ - ε by simp [a]] at h1 hmono_r; linarith [sq_pos_of_pos hε0]
  have hlog_lt : Real.logb 2 ε⁻¹ < (m0 : ℝ) := by
    have h1 := Real.logb_lt_logb (b := 2) (by norm_num) (inv_pos.mpr hε0) hm0_gt
    rwa [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at h1
  exact (mul_le_mul_of_nonneg_left hlog_lt.le hC_pos.le).trans (by rw [mul_comm]; exact hsum_ge)

/-- Finite-horizon persistence inside `(0, ν⁻¹)` for small `ε > 0` (`lem:0815`). -/
theorem lem_0815 {ν t R : ℝ} (hν : 0 < ν) (ht : 0 < t) (hR0 : 0 < R) (hR1 : R < ν⁻¹) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, (T_op ν (ε ^ 2))^[numRounds t ε] R < ν⁻¹ := by
  obtain ⟨C, hC_pos, ε₁, hε₁_pos, hlog⟩ := exitTime_sub_eps_ge_logb hν
  set K : ℝ := (t + 1) / C; set ε₂ : ℝ := (2 : ℝ) ^ (-K)
  have hε₂_pos : 0 < ε₂ := Real.rpow_pos_of_pos (by norm_num) _
  set ε₀ : ℝ := min (min ε₁ 1) (min (min (ν⁻¹ - R) (Real.sqrt (R / ν))) ε₂)
  refine ⟨ε₀, lt_min (lt_min hε₁_pos one_pos)
    (lt_min (lt_min (sub_pos.mpr hR1) (Real.sqrt_pos.mpr (div_pos hR0 hν))) hε₂_pos),
    fun ε ⟨hε0, hε1⟩ ↦ ?_⟩
  simp only [ε₀, lt_min_iff] at hε1
  rcases hε1 with ⟨⟨hε_lt_ε₁, hε_lt_1⟩, ⟨⟨hε_le_gap, hε_le_sqrt⟩, hε_lt_ε₂⟩⟩
  have hnu_ε_le_R : ν * ε ^ 2 ≤ R := by
    have hsq : ε ^ 2 ≤ R / ν := by nlinarith [Real.sq_sqrt (div_nonneg hR0.le hν.le)]
    calc ν * ε ^ 2 ≤ ν * (R / ν) := mul_le_mul_of_nonneg_left hsq hν.le
      _ = R := mul_div_cancel₀ R hν.ne'
  have hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹ := by
    apply le_sqrt_two_inv_of_sq_lt hν hε0.le
    calc ε ^ 2 ≤ R / ν := (le_div_iff₀' hν).mpr hnu_ε_le_R
      _ < (2 * ν⁻¹) / ν := div_lt_div_of_pos_right (by linarith [inv_pos.mpr hν]) hν
      _ = 2 * (ν⁻¹) ^ 2 := by ring
  have hlog_gt : t + ε ^ 2 < C * Real.logb 2 ε⁻¹ := by
    have hinv_gt : (2 : ℝ) ^ K < ε⁻¹ := by
      rw [show (2 : ℝ) ^ K = ε₂⁻¹ by simp only [ε₂, Real.rpow_neg zero_le_two, inv_inv]]
      exact (inv_lt_inv₀ hε₂_pos hε0).mpr hε_lt_ε₂
    have hlb : K < Real.logb 2 ε⁻¹ := by
      have h1 := Real.logb_lt_logb (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) K) hinv_gt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have hCK : C * K = t + 1 := by simp only [K]; field_simp [hC_pos.ne']
    have hsq1 : ε ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hlb hC_pos]
  have hnu_lt : ν⁻¹ < ν⁻¹ + ν / 2 * ε ^ 2 := by linarith [show 0 < ν / 2 * ε ^ 2 by positivity]
  have hexit_gt : t + ε ^ 2 < exitTime ν ε R ν⁻¹ := by
    linarith [hlog ε ⟨hε0, hε_lt_ε₁⟩,
      exitTime_mono_left hν hε0 hε_bd hnu_ε_le_R (by linarith : R ≤ ν⁻¹ - ε) hnu_lt]
  obtain ⟨m, _, htm, _, hlt_m⟩ := exitSet_eq_range hν hε0 hnu_ε_le_R hR1.le hnu_lt
  have hnum_lt : (numRounds t ε : ℝ) * ε ^ 2 < (m : ℝ) * ε ^ 2 := by
    linarith [numRounds_mul_sq_lt ht.le hε0, htm]
  exact hlt_m (numRounds t ε) (by exact_mod_cast lt_of_mul_lt_mul_right hnum_lt (sq_nonneg ε))

/-- Uniform finite exit time bound inside `[0, ν⁻¹ - δ]` (`lem:1109`). -/
theorem lem_1109 {ν δ : ℝ} (hν : 0 < ν) (hδ0 : 0 < δ) (hδ1 : δ ≤ ν⁻¹) :
    ∃ ε₀ > 0, ∃ M > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ a ∈ Icc 0 (ν⁻¹ - δ),
      exitTime ν ε a (ν⁻¹ - δ) ≤ M := by
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt
  · refine ⟨1, one_pos, 1, one_pos, fun ε ⟨hε0, _⟩ a ⟨ha0, ha1⟩ ↦ ?_⟩
    have ha : a = 0 := le_antisymm (by simpa using ha1) ha0; subst ha
    have hset : {n : ℕ | (T_op ν (ε ^ 2))^[n] 0 < ν⁻¹ - ν⁻¹} = ∅ := by
      ext n; simp only [sub_self, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rcases n with _ | n
      · simp
      · rw [Function.iterate_succ_apply']; exact (T_op_pos ν (sq_pos_of_pos hε0) _).le
    rw [exitTime_eq_ncard, hset, Set.ncard_empty, Nat.cast_zero, mul_zero]; exact zero_le_one
  · set b := ν⁻¹ - δ; have hb_pos : 0 < b := sub_pos.mpr hδ_lt
    have hden_pos : 0 < 2 - δ * ν := by
      have : δ * ν < 1 := by calc δ * ν < ν⁻¹ * ν := by gcongr
        _ = 1 := inv_mul_cancel₀ hν.ne'
      linarith
    set step := δ * ν ^ 2 / (2 - δ * ν); have hstep_pos : 0 < step := by positivity
    set M := max 1 ((ν⁻¹ - δ / 2) / step); have hM_pos : 0 < M := by positivity
    set gap := (ν⁻¹ - δ / 2) ^ 2 - b ^ 2
    have hgap_pos : 0 < gap := by
      rw [show gap = δ * (b + δ / 4) by simp only [gap, b]; ring]; positivity
    set ε₀ : ℝ := min (min (Real.sqrt (b / (2 * ν))) (Real.sqrt 2 * ν⁻¹))
      (min (min (Real.sqrt (gap / (ν ^ 2 + 2))) (Real.sqrt 2 / (step + ν))) 1)
    refine ⟨ε₀, by positivity, M, hM_pos, fun ε ⟨hε0, hε1⟩ a ⟨ha0, ha1⟩ ↦ ?_⟩
    simp only [ε₀, lt_min_iff] at hε1
    rcases hε1 with ⟨⟨hε_sq_r, hε_bd⟩, ⟨⟨hε_gap_r, hε_step⟩, hε_lt1⟩⟩
    have hε_sq_b : ε ^ 2 < b / (2 * ν) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ b / (2 * ν) by positivity)]
    have hν_ε_lt : ν * ε ^ 2 < b / 2 := by
      calc ν * ε ^ 2 < ν * (b / (2 * ν)) := mul_lt_mul_of_pos_left hε_sq_b hν
        _ = b / 2 := by field_simp [hν.ne']
    have hε2 := sq_mul_le_two_of_le hν hε0.le hε_bd.le
    have hε_gap : ε ^ 2 < gap / (ν ^ 2 + 2) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ gap / (ν ^ 2 + 2) by positivity)]
    have h0_step : step * ε ^ 2 ≤ Real.sqrt 2 * ε - ν * ε ^ 2 := by
      have h1 : ε * (step + ν) ≤ Real.sqrt 2 := ((lt_div_iff₀ (by positivity)).mp hε_step).le
      nlinarith [mul_le_mul_of_nonneg_right h1 hε0.le]
    have hb_lt_eq : b < ν⁻¹ + ν / 2 * ε ^ 2 := by
      simp only [b]; linarith [show 0 < ν / 2 * ε ^ 2 by positivity]
    have hT_bd : ∀ x ∈ Icc 0 b, T_op ν (ε ^ 2) x ≤ ν⁻¹ - δ / 2 := fun x ⟨hx0, hx1⟩ ↦ by
      rw [T_op_def, Real.sqrt_le_iff]; refine ⟨by simp only [b] at *; linarith, ?_⟩
      have hsq_x : (x - ν * ε ^ 2) ^ 2 ≤ b ^ 2 := by
        nlinarith [show -b ≤ x - ν * ε ^ 2 by linarith,
          show x - ν * ε ^ 2 ≤ b by linarith [mul_nonneg hν.le (sq_nonneg ε)]]
      have h1 : ε ^ 2 * (ν ^ 2 + 2) < gap := (lt_div_iff₀ (by positivity)).mp hε_gap
      calc (x - ν * ε ^ 2) ^ 2 + 2 * ε ^ 2 ≤ b ^ 2 + ε ^ 2 * (ν ^ 2 + 2) := by
            nlinarith [sq_nonneg ν, sq_nonneg ε]
        _ ≤ b ^ 2 + gap := by linarith
        _ = (ν⁻¹ - δ / 2) ^ 2 := by simp only [gap]; ring
    rcases eq_or_lt_of_le ha1 with rfl | ha_lt
    · rw [exitTime_eq_zero_of_le hν hε0 (by linarith) le_rfl hb_lt_eq]; exact hM_pos.le
    · set R₁ := T_op ν (ε ^ 2) a
      have hR₁_ge : ν * ε ^ 2 ≤ R₁ := T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2 a
      have hstep_ge : ∀ x, 0 ≤ x → x < b → step * ε ^ 2 ≤ T_op ν (ε ^ 2) x - x := by
        intro x hx0 hxb; by_cases hxu : x < ν * ε ^ 2
        · have hT_ge : Real.sqrt 2 * ε ≤ T_op ν (ε ^ 2) x := by
            rw [T_op_def]
            calc Real.sqrt 2 * ε = Real.sqrt (2 * ε ^ 2) := by
                  rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hε0.le]
              _ ≤ Real.sqrt ((x - ν * ε ^ 2) ^ 2 + 2 * ε ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - ν * ε ^ 2)])
          linarith
        · have hTx_ge : x ≤ T_op ν (ε ^ 2) x :=
            ((self_lt_T_op_iff hν hε0).mpr (hxb.trans hb_lt_eq)).le
          have hTx_pos : 0 < T_op ν (ε ^ 2) x := T_op_pos ν (sq_pos_of_pos hε0) x
          have h1 := le_T_op_sub hν.le hTx_ge
          have h2 := div_le_div_of_nonneg_left (sq_nonneg ε) hTx_pos (hT_bd x ⟨hx0, hxb.le⟩)
          have h3 : 0 ≤ ν ^ 2 * ε ^ 4 / (2 * T_op ν (ε ^ 2) x) :=
            div_nonneg (by positivity) (by linarith)
          have h4 : ε ^ 2 / (ν⁻¹ - δ / 2) - ν * ε ^ 2 = step * ε ^ 2 := by
            rw [show ν⁻¹ - δ / 2 = (2 - δ * ν) / (2 * ν) by field_simp [hν.ne']]
            simp only [step]; field_simp [hν.ne', hden_pos.ne']; ring
          linarith
      rcases le_or_gt b R₁ with hbR₁ | hR₁b
      · have hge_b : ∀ n : ℕ, 1 ≤ n → b ≤ (T_op ν (ε ^ 2))^[n] a := by
          intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
          rw [Function.iterate_succ_apply]
          rcases lt_trichotomy R₁ (ν⁻¹ + ν / 2 * ε ^ 2) with hlt | heq | hgt
          · exact hbR₁.trans (by simpa using
              (T_op_iterate_lt_monotone hν hε0 hR₁_ge hlt).2.monotone (Nat.zero_le k))
          · change b ≤ (T_op ν (ε ^ 2))^[k] R₁
            rw [heq, T_op_iterate_fixed hν ε k]; exact hb_lt_eq.le
          · exact hb_lt_eq.le.trans ((T_op_iterate_gt_antitone hν hε0 hε_bd.le hgt).1 k).le
        have hset : {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} = (Finset.range 1 : Set ℕ) := by
          ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
          exact ⟨fun hn ↦ by by_contra hge; exact (not_lt.mpr (hge_b n (not_lt.mp hge))) hn,
            fun hn ↦ by rcases Nat.lt_one_iff.mp hn with rfl; simpa using ha_lt⟩
        rw [exitTime_eq_ncard, hset, Set.ncard_coe_finset, Finset.card_range, Nat.cast_one, mul_one]
        exact (show ε ^ 2 ≤ 1 by nlinarith).trans (le_max_left _ _)
      · obtain ⟨m₁, hset₁, _, _, _⟩ := exitSet_eq_range hν hε0 hR₁_ge hR₁b.le hb_lt_eq
        set m := m₁ + 1
        have hset : {n : ℕ | (T_op ν (ε ^ 2))^[n] a < b} = (Finset.range m : Set ℕ) := by
          ext n; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
          rcases n with _ | n
          · simpa [m] using ha_lt
          · rw [Function.iterate_succ_apply]
            have hiff : (T_op ν (ε ^ 2))^[n] R₁ < b ↔ n ∈ (Finset.range m₁ : Set ℕ) := by
              rw [← hset₁]; rfl
            rw [Finset.mem_coe, Finset.mem_range] at hiff; rw [hiff]; omega
        have hm_lt : ∀ j < m, (T_op ν (ε ^ 2))^[j] a < b := fun j hj ↦ by
          have hjr : j ∈ (Finset.range m : Set ℕ) := Finset.mem_range.mpr hj
          rw [← hset] at hjr; exact hjr
        have hge0 : ∀ j : ℕ, 0 ≤ (T_op ν (ε ^ 2))^[j] a := fun j ↦ by
          rcases j with _ | j
          · simpa using ha0
          · rw [Function.iterate_succ_apply']; exact T_op_nonneg _ _ _
        have hRm_le : (T_op ν (ε ^ 2))^[m] a ≤ ν⁻¹ - δ / 2 := by
          rw [show m = m₁ + 1 from rfl, Function.iterate_succ_apply']
          exact hT_bd _ ⟨hge0 m₁, (hm_lt m₁ (by omega)).le⟩
        have hsum : (T_op ν (ε ^ 2))^[m] a - a =
            ∑ j ∈ Finset.range m, ((T_op ν (ε ^ 2))^[j + 1] a - (T_op ν (ε ^ 2))^[j] a) := by
          simpa using (Finset.sum_range_sub (fun j ↦ (T_op ν (ε ^ 2))^[j] a) m).symm
        have hsum_le : (m : ℝ) * (step * ε ^ 2) ≤
            ∑ j ∈ Finset.range m, ((T_op ν (ε ^ 2))^[j + 1] a - (T_op ν (ε ^ 2))^[j] a) := by
          calc (m : ℝ) * (step * ε ^ 2) = ∑ _j ∈ Finset.range m, (step * ε ^ 2) := by simp
            _ ≤ _ := Finset.sum_le_sum fun j hj ↦ by
                rw [Function.iterate_succ_apply']
                exact hstep_ge _ (hge0 j) (hm_lt j (Finset.mem_range.mp hj))
        rw [exitTime_eq_ncard, hset, Set.ncard_coe_finset, Finset.card_range]
        have hle_M : ε ^ 2 * (m : ℝ) ≤ (ν⁻¹ - δ / 2) / step := by
          rw [le_div_iff₀ hstep_pos]
          linarith [show ε ^ 2 * (m : ℝ) * step = (m : ℝ) * (step * ε ^ 2) by ring]
        exact hle_M.trans (le_max_right _ _)

/-- Uniform lower exit time bound on `[r₁, r₂]` for `0 ≤ r₁ ≤ δ ≤ r₂ ≤ ν⁻¹` (`lem:seqconti`). -/
theorem lem_seqconti {ν δ : ℝ} (hν : 0 < ν) (hδ : δ ∈ Ioc 0 ν⁻¹) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ r₁ r₂ : ℝ,
      0 ≤ r₁ → r₁ ≤ δ → δ ≤ r₂ → r₂ ≤ ν⁻¹ →
      (r₂ - δ) / (δ⁻¹ - ν / 2) ≤ exitTime ν ε r₁ r₂ := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hden_pos : 0 < δ⁻¹ - ν / 2 := by have := (le_inv_comm₀ hδ0 hν).mp hδ1; linarith
  set ε₀ : ℝ := min (δ / 2) (Real.sqrt (δ / (2 * ν)))
  refine ⟨ε₀, by positivity, fun ε ⟨hε0, hε1⟩ r₁ r₂ hr₁0 hr₁δ hδr₂ hr₂ν ↦ ?_⟩
  simp only [ε₀, lt_min_iff] at hε1; rcases hε1 with ⟨hε_half, hε_sqrt⟩
  have hε_sq : ε ^ 2 < δ / (2 * ν) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ δ / (2 * ν) by positivity)]
  have hν_ε_lt : ν * ε ^ 2 < δ / 2 := by
    calc ν * ε ^ 2 < ν * (δ / (2 * ν)) := mul_lt_mul_of_pos_left hε_sq hν
      _ = δ / 2 := by field_simp [hν.ne']
  have hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹ := by
    apply le_sqrt_two_inv_of_sq_lt hν hε0.le
    calc ε ^ 2 < δ / (2 * ν) := hε_sq
      _ ≤ ν⁻¹ / (2 * ν) := div_le_div_of_nonneg_right hδ1 (by positivity)
      _ < 2 * (ν⁻¹) ^ 2 := by
        rw [div_eq_mul_inv, ← mul_inv, show (ν * (2 * ν))⁻¹ = (1 / 2) * (ν⁻¹) ^ 2 by ring]
        nlinarith [inv_pos.mpr hν]
  have hε2 := sq_mul_le_two_of_le hν hε0.le hε_bd
  have hr₂_lt : r₂ < ν⁻¹ + ν / 2 * ε ^ 2 := by linarith [show 0 < ν / 2 * ε ^ 2 by positivity]
  have hdelta_le_r1 : exitTime ν ε δ r₂ ≤ exitTime ν ε r₁ r₂ := by
    by_cases hr₁_lt : r₁ < ν * ε ^ 2
    · have hT1_le : T_op ν (ε ^ 2) r₁ ≤ δ := by
        rw [T_op_def, Real.sqrt_le_iff]; refine ⟨hδ0.le, ?_⟩
        have hsq_r : (r₁ - ν * ε ^ 2) ^ 2 ≤ (ν * ε ^ 2) ^ 2 := by
          nlinarith [show -(ν * ε ^ 2) ≤ r₁ - ν * ε ^ 2 by linarith,
            show r₁ - ν * ε ^ 2 ≤ ν * ε ^ 2 by linarith]
        nlinarith [mul_nonneg hν.le (sq_nonneg ε)]
      have hT1_ge := T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2 r₁
      have hiter : ∀ k : ℕ, ν * ε ^ 2 ≤ (T_op ν (ε ^ 2))^[k + 1] r₁ ∧
          (T_op ν (ε ^ 2))^[k + 1] r₁ ≤ (T_op ν (ε ^ 2))^[k] δ := by
        intro k; induction k with
        | zero => simpa using ⟨hT1_ge, hT1_le⟩
        | succ k ih =>
          rw [Function.iterate_succ_apply' (T_op ν (ε ^ 2)) (k + 1) r₁,
            Function.iterate_succ_apply' (T_op ν (ε ^ 2)) k δ]
          exact ⟨T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2 _, T_op_mono (sq_nonneg ε) ih.1 ih.2⟩
      rw [exitTime_eq_ncard, exitTime_eq_ncard]; refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
      exact_mod_cast Set.ncard_le_ncard_of_injOn Nat.succ
        (fun k hk ↦ by simp only [Set.mem_ofPred_eq] at hk ⊢; exact (hiter k).2.trans_lt hk)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (finite_exitSet hν hε0 r₁ hr₂_lt)
    · exact exitTime_mono_left hν hε0 hε_bd (not_lt.mp hr₁_lt) hr₁δ hr₂_lt
  have hge := exitTime_ge_of_step_ub ((δ⁻¹ - ν / 2) * ε ^ 2) hν hε0
    (by linarith : ν * ε ^ 2 ≤ δ) hδr₂ hr₂_lt (by positivity) (fun R ⟨hRδ, _⟩ ↦ by
      have h1 := T_op_sub_le ν ε (hδ0.trans_le hRδ)
      have h2 := div_le_div_of_nonneg_left (sq_nonneg ε) hδ0 hRδ
      have h3 := div_le_div_of_nonneg_left (show 0 ≤ ν ^ 2 * ε ^ 4 by positivity)
        (show 0 < 2 * δ by positivity) (show 2 * δ ≤ 2 * R by linarith)
      have h4 : ν ^ 2 * ε ^ 4 / (2 * δ) ≤ (ν / 2) * ε ^ 2 := by
        rw [show ν ^ 2 * ε ^ 4 / (2 * δ) = (ν / 2) * ε ^ 2 * (ν * ε ^ 2 / δ) by
          field_simp [hδ0.ne']]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hδ0).mpr (by linarith))
      have h5 : ε ^ 2 / δ - ν * ε ^ 2 + ν / 2 * ε ^ 2 = (δ⁻¹ - ν / 2) * ε ^ 2 := by
        field_simp [hδ0.ne']; ring
      linarith)
  have hdiv_eq : (r₂ - δ) * ε ^ 2 / ((δ⁻¹ - ν / 2) * ε ^ 2) = (r₂ - δ) / (δ⁻¹ - ν / 2) := by
    field_simp [hε0.ne', hden_pos.ne']
  linarith

/-- Reversed concentric exit time `ε² |{n ∈ ℕ | revT_{ε²}^n(a) < b}|` (`0_main.tex:2109`). -/
def revExitTime (ν ε a b : ℝ) : ℝ :=
  ε ^ 2 * (Nat.card {n : ℕ | (revT_op ν (ε ^ 2))^[n] a < b} : ℝ)

theorem revExitTime_def (ν ε a b : ℝ) :
    revExitTime ν ε a b = ε ^ 2 * (Nat.card {n : ℕ | (revT_op ν (ε ^ 2))^[n] a < b} : ℝ) := by
  rw [revExitTime]

theorem revExitTime_nonneg (ν ε a b : ℝ) : 0 ≤ revExitTime ν ε a b := by
  rw [revExitTime_def]; positivity

theorem revExitTime_eq_ncard (ν ε a b : ℝ) :
    revExitTime ν ε a b = ε ^ 2 * ({n : ℕ | (revT_op ν (ε ^ 2))^[n] a < b}.ncard : ℝ) := by
  rw [revExitTime_def, Nat.card_coe_set_eq]

theorem revT_op_iterate_ge_sq {ν ε : ℝ} (hν : 0 ≤ ν) (a : ℝ) :
    ∀ n : ℕ, 1 ≤ n → 2 * ((n - 1 : ℕ) : ℝ) * ε ^ 2 ≤ ((revT_op ν (ε ^ 2))^[n] a) ^ 2 := by
  intro n hn; induction n with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases n with _ | n
    · norm_num; exact sq_nonneg _
    · have hnonneg : 0 ≤ (revT_op ν (ε ^ 2))^[n + 1] a := by
        rw [Function.iterate_succ_apply']; exact revT_op_nonneg _ _ _
      rw [revT_op_sq ν (sq_nonneg ε)]
      have hcross : 0 ≤ 2 * ((revT_op ν (ε ^ 2))^[n + 1] a) * (ν * ε ^ 2) := by
        have := sq_nonneg ε; positivity
      rw [show (((n + 1 + 1 - 1 : ℕ) : ℝ)) = ((n + 1 - 1 : ℕ) : ℝ) + 1 by
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]]
      nlinarith [ih (by omega), sq_nonneg (ν * ε ^ 2)]

theorem finite_revExitSet {ν ε : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε) (a b : ℝ) :
    {n : ℕ | (revT_op ν (ε ^ 2))^[n] a < b}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 b ^ 2 / (2 * ε ^ 2) + 1)
  refine (Finset.finite_toSet (Finset.range (N + 1))).subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have hge' : N + 1 ≤ n := not_lt.mp hge
  have hsq_ge := revT_op_iterate_ge_sq (ε := ε) hν a n (by omega)
  have hcast : max 0 b ^ 2 / (2 * ε ^ 2) < ((n - 1 : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega); linarith
  have hmul : max 0 b ^ 2 < 2 * ((n - 1 : ℕ) : ℝ) * ε ^ 2 := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * ε ^ 2)).mp hcast]
  have hRn_nonneg : 0 ≤ (revT_op ν (ε ^ 2))^[n] a := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply']; exact revT_op_nonneg _ _ _
  have hlt_max : (revT_op ν (ε ^ 2))^[n] a < max 0 b := lt_of_lt_of_le hn (le_max_right _ _)
  linarith [show ((revT_op ν (ε ^ 2))^[n] a) ^ 2 < max 0 b ^ 2 by nlinarith]

theorem revExitTime_mono_left {ν ε a₁ a₂ b : ℝ} (hν : 0 ≤ ν) (hε : 0 < ε)
    (ha : 0 ≤ a₁) (haa : a₁ ≤ a₂) :
    revExitTime ν ε a₂ b ≤ revExitTime ν ε a₁ b := by
  have hiter : ∀ n : ℕ, 0 ≤ (revT_op ν (ε ^ 2))^[n] a₁ ∧
      (revT_op ν (ε ^ 2))^[n] a₁ ≤ (revT_op ν (ε ^ 2))^[n] a₂ := by
    intro n; induction n with
    | zero => simpa using ⟨ha, haa⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨revT_op_nonneg _ _ _, revT_op_mono hν (sq_nonneg ε) ih.1 ih.2⟩
  rw [revExitTime_eq_ncard, revExitTime_eq_ncard]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
  exact_mod_cast Set.ncard_le_ncard (fun n hn ↦ (hiter n).2.trans_lt hn)
    (finite_revExitSet hν hε a₁ b)

/-- Uniform lower exit time bound for reversed concentric dynamics (`lem:4`). -/
theorem lem_4 {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ r₁ r₂ : ℝ,
      0 ≤ r₁ → r₁ ≤ δ → δ ≤ r₂ →
      (r₂ - δ) / (δ⁻¹ + ν + 1) ≤ revExitTime ν ε r₁ r₂ := by
  refine ⟨Real.sqrt (2 * δ) / ν, by positivity, fun ε ⟨hε0, hε1⟩ r₁ r₂ hr₁0 hr₁δ hδr₂ ↦ ?_⟩
  have hν_ε_sq : ν ^ 2 * ε ^ 2 < 2 * δ := by
    have h1 := (lt_div_iff₀ hν).mp hε1
    have h2 : (ν * ε) ^ 2 < 2 * δ := by
      calc (ν * ε) ^ 2 < (Real.sqrt (2 * δ)) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (2 * δ), mul_nonneg hν.le hε0.le]
        _ = 2 * δ := Real.sq_sqrt (by positivity)
    linarith [show ν ^ 2 * ε ^ 2 = (ν * ε) ^ 2 by ring]
  have hstrict : StrictMono (fun n : ℕ ↦ (revT_op ν (ε ^ 2))^[n] δ) := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_; rw [Function.iterate_succ_apply']
    set Pn := (revT_op ν (ε ^ 2))^[n] δ
    have hPn_pos : 0 < Pn := by
      rcases n with _ | n
      · simpa [Pn] using hδ
      · simp only [Pn, Function.iterate_succ_apply']; exact revT_op_pos ν (sq_pos_of_pos hε0) _
    have hsq_lt : Pn ^ 2 < revT_op ν (ε ^ 2) Pn ^ 2 := by
      rw [revT_op_sq ν (sq_nonneg ε)]
      nlinarith [show 0 ≤ ν * ε ^ 2 by positivity, show 0 < 2 * ε ^ 2 by positivity]
    nlinarith [revT_op_nonneg ν (ε ^ 2) Pn]
  have hex : ∃ n : ℕ, r₂ ≤ (revT_op ν (ε ^ 2))^[n] δ := by
    obtain ⟨N, hN⟩ := (finite_revExitSet hν.le hε0 δ r₂).bddAbove
    by_contra hnone; push Not at hnone; have := hN (hnone (N + 1)); omega
  obtain ⟨m, hset, _, _⟩ := exitSet_eq_range_of_strictMono hstrict hex
  have hstep_ub : ∀ j : ℕ,
      (revT_op ν (ε ^ 2))^[j + 1] δ - (revT_op ν (ε ^ 2))^[j] δ ≤ (δ⁻¹ + ν + 1) * ε ^ 2 := by
    intro j; rw [Function.iterate_succ_apply']
    set Pj := (revT_op ν (ε ^ 2))^[j] δ; set P1 := revT_op ν (ε ^ 2) Pj
    have hPj_ge : δ ≤ Pj := by simpa [Pj] using hstrict.monotone (Nat.zero_le j)
    have hPj_pos : 0 < Pj := hδ.trans_le hPj_ge
    have h1 : 2 * Pj * (P1 - Pj) ≤ P1 ^ 2 - Pj ^ 2 := by nlinarith [sq_nonneg (P1 - Pj)]
    have h2 : P1 ^ 2 - Pj ^ 2 = 2 * ε ^ 2 + 2 * ν * ε ^ 2 * Pj + ν ^ 2 * ε ^ 4 := by
      simp only [P1]; rw [revT_op_sq ν (sq_nonneg ε)]; ring
    have h3 : P1 - Pj ≤ ε ^ 2 / Pj + ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * Pj) := by
      have hdiv := div_le_div_of_nonneg_right (h2 ▸ h1) (show (0 : ℝ) ≤ 2 * Pj by positivity)
      calc P1 - Pj = 2 * Pj * (P1 - Pj) / (2 * Pj) := by field_simp [hPj_pos.ne']
        _ ≤ (2 * ε ^ 2 + 2 * ν * ε ^ 2 * Pj + ν ^ 2 * ε ^ 4) / (2 * Pj) := hdiv
        _ = ε ^ 2 / Pj + ν * ε ^ 2 + ν ^ 2 * ε ^ 4 / (2 * Pj) := by field_simp [hPj_pos.ne']
    have h4 : ε ^ 2 / Pj ≤ ε ^ 2 / δ := div_le_div_of_nonneg_left (sq_nonneg ε) hδ hPj_ge
    have h5 : ν ^ 2 * ε ^ 4 / (2 * Pj) ≤ ε ^ 2 := by
      calc ν ^ 2 * ε ^ 4 / (2 * Pj) ≤ ν ^ 2 * ε ^ 4 / (2 * δ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = (ν ^ 2 * ε ^ 2 / (2 * δ)) * ε ^ 2 := by ring
        _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hν_ε_sq.le)
            (sq_nonneg ε)
        _ = ε ^ 2 := one_mul _
    have h6 : ε ^ 2 / δ + ν * ε ^ 2 + ε ^ 2 = (δ⁻¹ + ν + 1) * ε ^ 2 := by field_simp [hδ.ne']
    linarith
  have hsum : (revT_op ν (ε ^ 2))^[m] δ - δ =
      ∑ j ∈ Finset.range m, ((revT_op ν (ε ^ 2))^[j + 1] δ - (revT_op ν (ε ^ 2))^[j] δ) := by
    simpa using (Finset.sum_range_sub (fun j ↦ (revT_op ν (ε ^ 2))^[j] δ) m).symm
  have hsum_le : ∑ j ∈ Finset.range m,
      ((revT_op ν (ε ^ 2))^[j + 1] δ - (revT_op ν (ε ^ 2))^[j] δ) ≤
      (m : ℝ) * ((δ⁻¹ + ν + 1) * ε ^ 2) := by
    calc _ ≤ ∑ _j ∈ Finset.range m, ((δ⁻¹ + ν + 1) * ε ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hstep_ub j
      _ = (m : ℝ) * ((δ⁻¹ + ν + 1) * ε ^ 2) := by simp
  have hrev_delta : (r₂ - δ) / (δ⁻¹ + ν + 1) ≤ revExitTime ν ε δ r₂ := by
    rw [revExitTime_eq_ncard, hset, Set.ncard_coe_finset, Finset.card_range,
      div_le_iff₀ (by positivity)]
    linarith [show ε ^ 2 * (m : ℝ) * (δ⁻¹ + ν + 1) = (m : ℝ) * ((δ⁻¹ + ν + 1) * ε ^ 2) by ring]
  exact hrev_delta.trans (revExitTime_mono_left hν.le hε0 hr₁0 hr₁δ)

end Papers.arxiv_2403_00358
