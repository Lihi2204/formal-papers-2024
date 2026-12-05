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

public import Papers.arxiv_2411_05573.StationaryPhaseSingle

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Finite-Range Majorant Summation for Multi-Term Stationary Phase

This module bounds the finite-range excess error sum over `1 ≤ m ≤ ⌊T / π⌋₊` arising from the
single-term stationary phase error envelope `Papers.arxiv_2411_05573.stationaryPhaseSingleErr` in
`namespace Papers.arxiv_2411_05573`, supporting `Papers.arxiv_2411_05573.StationaryPhase`.

## Main declarations

- `Papers.arxiv_2411_05573.spMajTerm`: explicit majorant for the non-tail part of the `m`-th
  single-term
  stationary phase error.
- `Papers.arxiv_2411_05573.spFinPiece_le_spMajTerm`: pointwise majorant bound for `1 ≤ m ≤ ⌊T /
  π⌋₊`.
- `Papers.arxiv_2411_05573.sum_spMajTerm_le`: finite-sum bound
  `∑ m ∈ Finset.Icc 1 ⌊T / π⌋₊, spMajTerm B C₁ T₀ T B_max k m ≤
    8 * C₁ * K_p * B_max * (T₀ + √T * (1 + log T)) * (log T) ^ k.toNat`.

## Source correspondence

- `main.tex`, Lemma: summation of
  stationary phase error terms over `1 ≤ m ≤ T / π`.

## Formalization Notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Finite-range majorant bounds for multi-term summation -/

private lemma sum_inv_sqrt_Icc_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hrp : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow, one_div]
    have hstep : 1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt n) := by
      rw [div_le_iff₀ hpos]
      have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt n ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]; ring
      nlinarith [Real.sqrt_nonneg (n : ℝ),
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ n) : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
    rw [hrp]; linarith

private lemma harmonic_sum_Icc_le (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / (j : ℝ) ≤ 1 + Real.log (max N 1 : ℕ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_succ : 1 ≤ k + 1 := by omega
      rw [Finset.sum_Icc_succ_top hk_succ]
      rw [max_eq_left hk1] at ih
      rw [max_eq_left hk_succ]
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr hk_succ
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_one]; field_simp [hk1_pos.ne']; ring
      linarith

private lemma zpow_log_le_of_mem {T x : ℝ} (k : ℤ) (hx_lo : Real.log 2 ≤ Real.log x)
    (hx_hi : Real.log x ≤ Real.log T) (hlogT_nn : 0 ≤ Real.log T) :
    (Real.log x) ^ k ≤ (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat := by
  have hx_pos : (1 / 2 : ℝ) < Real.log x := log_two_gt_half.trans_le hx_lo
  cases k with
  | ofNat n =>
    have h1 := pow_le_pow_left₀ (by linarith) hx_hi n
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [Int.ofNat_eq_natCast, zpow_natCast, Int.natAbs_natCast, Int.toNat_natCast]
    nlinarith [pow_nonneg hlogT_nn n]
  | negSucc n =>
    rw [zpow_negSucc, Int.natAbs_negSucc, Int.toNat_negSucc, pow_zero, mul_one,
      Nat.succ_eq_add_one]
    have hpow := pow_le_pow_left₀ (by norm_num) hx_pos.le (n + 1)
    have hinv := inv_anti₀ (by positivity) hpow
    simpa only [one_div, inv_pow, inv_inv] using hinv

/-- Explicit majorant for the non-tail part of the `m`-th single-term stationary phase error. -/
noncomputable def spMajTerm (B C₁ T₀ T B_max : ℝ) (k : ℤ) (m : ℕ) : ℝ :=
  let t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  let m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
  let K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
  C₁ * K_p * B_max * (Real.log T) ^ k.toNat * (
    (if t₀ < (4 / 3) * T₀ then (1 : ℝ) else 0) +
    (if T₀ ≤ t₀ ∧ t₀ ≤ T then (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) +
    (if (3 / 4) * T < t₀ ∧ t₀ ≤ T then
      Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) +
    (if T < t₀ then
      Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0))

/-- Definitional unfolding of `spMajTerm`. -/
lemma spMajTerm_def (B C₁ T₀ T B_max : ℝ) (k : ℤ) (m : ℕ) :
    spMajTerm B C₁ T₀ T B_max k m =
      let t₀ : ℝ := 2 * Real.pi * (m : ℝ)
      let m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
      let K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
      C₁ * K_p * B_max * (Real.log T) ^ k.toNat * (
        (if t₀ < (4 / 3) * T₀ then (1 : ℝ) else 0) +
        (if T₀ ≤ t₀ ∧ t₀ ≤ T then (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) +
        (if (3 / 4) * T < t₀ ∧ t₀ ≤ T then
          Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) +
        (if T < t₀ then
          Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0)) :=
  rfl

private lemma spFinPiece_le_spMajTerm_gt_T {B C₁ T₀ T c B_max : ℝ} {k : ℤ} {m : ℕ}
    (hB : 2 ≤ B) (hC₁ : 0 < C₁) (hT₀ : 4 * Real.pi ≤ T₀) (hT : 2 * T₀ ≤ T)
    (hc : c ∈ Set.Ioc (1 : ℝ) B) (hB_max : 0 ≤ B_max) {bm : ℂ} (hbm : ‖bm‖ ≤ B_max)
    (hm1 : 1 ≤ m) (ht₀_gt : T < 2 * Real.pi * (m : ℝ))
    (ht₀_lt_2T : 2 * Real.pi * (m : ℝ) < 2 * T) :
    (‖bm‖ / (m : ℝ) ^ c) *
        (C₁ * stationaryPhaseSingleErr c k T₀ T m - C₁ * spWeight c k T) ≤
      spMajTerm B C₁ T₀ T B_max k m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT_pos : 0 < T := by linarith [Real.pi_pos]
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hT_gt_e : Real.exp 1 ≤ T := by linarith [Real.two_le_pi, Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_gt_e
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have hterm_le : ‖bm‖ / (m : ℝ) ^ c ≤ B_max * (m : ℝ) ^ (-c) := by
    rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hbm (by positivity)
  set m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
  set K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
  have hKp_base : (2 : ℝ) ^ k.natAbs ≤ K_p := by
    dsimp only [K_p]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ B := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    have h13 : (1 : ℝ) ≤ (4 : ℝ) ^ B * Real.sqrt (2 * Real.pi) :=
      one_le_mul_of_one_le_of_one_le h1 h3
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k.natAbs]
  have herr : stationaryPhaseSingleErr c k T₀ T m =
      spWeight c k T + spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)) := by
    rw [stationaryPhaseSingleErr_def]; dsimp only
    have hn1 : ¬(2 * Real.pi * (m : ℝ) ≤ T₀ / 2 ∨ 2 * T ≤ 2 * Real.pi * (m : ℝ)) := by
      push Not; exact ⟨by linarith, ht₀_lt_2T⟩
    have hn2 : ¬(2 * Real.pi * (m : ℝ) < T₀) := by linarith
    have hn3 : ¬(2 * Real.pi * (m : ℝ) ≤ T) := by linarith
    simp only [hn1, hn2, hn3, ↓reduceIte]
  have hmaj : spMajTerm B C₁ T₀ T B_max k m =
      C₁ * K_p * B_max * (Real.log T) ^ k.toNat *
        (Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ))) := by
    rw [spMajTerm_def]; dsimp only
    have hn_lo : ¬(2 * Real.pi * (m : ℝ) < (4 / 3) * T₀) := by linarith
    have hn_le : ¬(2 * Real.pi * (m : ℝ) ≤ T) := by linarith
    simp only [hn_lo, hn_le, ht₀_gt, and_false, ↓reduceIte, zero_add]
    rfl
  rw [herr, hmaj, ← mul_sub, add_sub_cancel_left]
  have hm_gt_mhi : m_hi + 1 ≤ m := by
    by_contra hle
    have hm_le : (m : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr (by omega)
    have hfl : (m_hi : ℝ) ≤ T / (2 * Real.pi) := Nat.floor_le (div_nonneg hT_pos.le h2pi_pos.le)
    have := (le_div_iff₀ h2pi_pos).mp (hm_le.trans hfl)
    linarith
  have hwT_mc : (m : ℝ) ^ (-c) * spWeight c k T ≤
      (T / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) := by
    rw [spWeight_def]
    have hrp : (m : ℝ) ^ (-c) * (T / (2 * Real.pi)) ^ (c - 1 / 2) ≤
        (T / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
      have hsplit_r : (T / (2 * Real.pi)) ^ (c - 1 / 2) =
          (T / (2 * Real.pi)) ^ c * (T / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf
      rw [hsplit_r, ← mul_assoc, Real.rpow_neg hm_pos.le,
        mul_comm ((m : ℝ) ^ c)⁻¹, ← div_eq_mul_inv,
        ← Real.div_rpow (by positivity) hm_pos.le]
      have hle1 : (T / (2 * Real.pi)) / (m : ℝ) ≤ 1 :=
        (div_le_one hm_pos).mpr ((div_le_iff₀ h2pi_pos).mpr (by linarith))
      exact mul_le_of_le_one_left (by positivity)
        (Real.rpow_le_one (by positivity) hle1 (by linarith [hc.1]))
    have hlg : (Real.log (T / (2 * Real.pi))) ^ k ≤
        (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat := by
      refine zpow_log_le_of_mem k (log_div_two_pi_ge_log_two (by linarith)) ?_ hlogT_nn
      exact Real.log_le_log (by positivity) (div_le_self hT_pos.le (by linarith [Real.two_le_pi]))
    calc (m : ℝ) ^ (-c) * ((T / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (T / (2 * Real.pi))) ^ k)
        = ((m : ℝ) ^ (-c) * (T / (2 * Real.pi)) ^ (c - 1 / 2)) *
            (Real.log (T / (2 * Real.pi))) ^ k := by ring
      _ ≤ (T / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) :=
          mul_le_mul hrp hlg (zpow_nonneg (lt_of_lt_of_le (by linarith [log_two_gt_half])
            (log_div_two_pi_ge_log_two (by linarith))).le k) (by positivity)
  have hinv_rpow : (T / (2 * Real.pi)) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt (2 * Real.pi) / Real.sqrt T := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div hT_pos.le, inv_div]
  have hwT_nn : 0 ≤ spWeight c k T := (spWeight_pos (by linarith)).le
  have hmin_nn : 0 ≤ min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)) :=
    le_min (Real.sqrt_nonneg _) (div_nonneg hT_pos.le (by linarith))
  have hstep1 : (‖bm‖ / (m : ℝ) ^ c) *
        (C₁ * (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)))) ≤
      C₁ * B_max * ((m : ℝ) ^ (-c) *
        (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)))) :=
    (mul_le_mul_of_nonneg_right hterm_le
      (mul_nonneg hC₁.le (mul_nonneg hwT_nn hmin_nn))).trans_eq (by ring)
  refine hstep1.trans ?_
  by_cases hm_eq1 : m = m_hi + 1
  · simp only [hm_eq1, ↓reduceIte, mul_one]
    have hmin_le : min (Real.sqrt T) (T / (2 * Real.pi * ((m_hi + 1 : ℕ) : ℝ) - T)) ≤
        Real.sqrt T := min_le_left _ _
    have hwT_mc' : ((m_hi + 1 : ℕ) : ℝ) ^ (-c) * spWeight c k T ≤
        (Real.sqrt (2 * Real.pi) / Real.sqrt T) *
          ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) := by
      simpa only [hm_eq1, hinv_rpow] using hwT_mc
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ B := Real.one_le_rpow (by norm_num) (by linarith)
    have hsT : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    have h2' : (1 : ℝ) ≤ (4 : ℝ) ^ B * Real.sqrt T := one_le_mul_of_one_le_of_one_le h1 hsT
    have hprod_le : ((m_hi + 1 : ℕ) : ℝ) ^ (-c) *
        (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * ((m_hi + 1 : ℕ) : ℝ) - T))) ≤
        K_p * (Real.log T) ^ k.toNat * Real.sqrt T := by
      calc ((m_hi + 1 : ℕ) : ℝ) ^ (-c) *
            (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * ((m_hi + 1 : ℕ) : ℝ) - T)))
          ≤ ((m_hi + 1 : ℕ) : ℝ) ^ (-c) * (spWeight c k T * Real.sqrt T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hwT_nn) (by positivity)
        _ = (((m_hi + 1 : ℕ) : ℝ) ^ (-c) * spWeight c k T) * Real.sqrt T := by ring
        _ ≤ ((Real.sqrt (2 * Real.pi) / Real.sqrt T) *
              ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat)) * Real.sqrt T :=
            mul_le_mul_of_nonneg_right hwT_mc' (Real.sqrt_nonneg T)
        _ = 1 * (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) := by
            field_simp [(Real.sqrt_pos.mpr hT_pos).ne']
        _ ≤ ((4 : ℝ) ^ B * Real.sqrt T) *
              (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) :=
            mul_le_mul_of_nonneg_right h2' (by positivity)
        _ = K_p * (Real.log T) ^ k.toNat * Real.sqrt T := by dsimp only [K_p]; ring
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)
  · simp only [hm_eq1, ↓reduceIte]
    have hm_gt1 : m_hi + 1 < m := by omega
    have hmhi1_gt : T < 2 * Real.pi * ((m_hi + 1 : ℕ) : ℝ) := by
      rw [mul_comm, ← div_lt_iff₀ h2pi_pos, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one (T / (2 * Real.pi))
    have hgap : 2 * Real.pi * ((m - (m_hi + 1) : ℕ) : ℝ) ≤ 2 * Real.pi * (m : ℝ) - T := by
      rw [Nat.cast_sub hm_gt1.le]; linarith
    have hmin_le : min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)) ≤
        T / (2 * Real.pi * ((m - (m_hi + 1) : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left hT_pos.le
        (mul_pos h2pi_pos (Nat.cast_pos.mpr (by omega))) hgap)
    have hprod_le : (m : ℝ) ^ (-c) *
        (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T))) ≤
        K_p * (Real.log T) ^ k.toNat * (Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ))) := by
      calc (m : ℝ) ^ (-c) * (spWeight c k T * min (Real.sqrt T) (T / (2 * Real.pi * (m : ℝ) - T)))
          ≤ (m : ℝ) ^ (-c) * (spWeight c k T * (T / (2 * Real.pi * ((m - (m_hi + 1) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hwT_nn) (by positivity)
        _ = ((m : ℝ) ^ (-c) * spWeight c k T) *
              (T / (2 * Real.pi)) * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) := by ring
        _ ≤ ((Real.sqrt (2 * Real.pi) / Real.sqrt T) *
              ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat)) *
              (T / (2 * Real.pi)) * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
              (by positivity)) (by positivity)
            rwa [hinv_rpow] at hwT_mc
        _ = (Real.sqrt T / Real.sqrt (2 * Real.pi)) *
              (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat *
              (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) := by
            have hratio_eq : (Real.sqrt (2 * Real.pi) / Real.sqrt T) * (T / (2 * Real.pi)) =
                Real.sqrt T / Real.sqrt (2 * Real.pi) := by
              field_simp [(Real.sqrt_pos.mpr hT_pos).ne', (Real.sqrt_pos.mpr h2pi_pos).ne']
              rw [Real.sq_sqrt hT_pos.le, Real.sq_sqrt h2pi_pos.le]
            linear_combination (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat *
              (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) * hratio_eq
        _ ≤ Real.sqrt T * (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat *
              (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) := by
            have hdiv1 : Real.sqrt T / Real.sqrt (2 * Real.pi) ≤ Real.sqrt T :=
              div_le_self (Real.sqrt_nonneg T) (by rw [Real.one_le_sqrt]; linarith [Real.two_le_pi])
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdiv1 (by positivity)) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ k.natAbs * ((Real.log T) ^ k.toNat *
              (Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)))) := by ring
        _ ≤ K_p * ((Real.log T) ^ k.toNat *
              (Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right hKp_base (by positivity)
        _ = K_p * (Real.log T) ^ k.toNat *
              (Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ))) := by ring
    exact (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans_eq (by ring)

/-- Pointwise bound on the `m`-th excess stationary phase error for `1 ≤ m ≤ ⌊T / π⌋₊`. -/
theorem spFinPiece_le_spMajTerm {B C₁ T₀ T c B_max : ℝ} {k : ℤ} {m : ℕ}
    (hB : 2 ≤ B) (hC₁ : 0 < C₁) (hT₀ : 4 * Real.pi ≤ T₀) (hT : 2 * T₀ ≤ T)
    (hc : c ∈ Set.Ioc (1 : ℝ) B) (hB_max : 0 ≤ B_max)
    (hm_mem : m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊) {bm : ℂ} (hbm : ‖bm‖ ≤ B_max) :
    (‖bm‖ / (m : ℝ) ^ c) *
        (C₁ * stationaryPhaseSingleErr c k T₀ T m - C₁ * spWeight c k T) ≤
      spMajTerm B C₁ T₀ T B_max k m := by
  rcases Finset.mem_Icc.mp hm_mem with ⟨hm1, _⟩
  by_cases hgt_case : T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) < 2 * T
  · exact spFinPiece_le_spMajTerm_gt_T hB hC₁ hT₀ hT hc hB_max hbm hm1 hgt_case.1 hgt_case.2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hT₀_pos : 0 < T₀ := by linarith [Real.pi_pos]
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hT_gt_e : Real.exp 1 ≤ T := by linarith [Real.two_le_pi, Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_gt_e
  have hlogT_nn : 0 ≤ Real.log T := by linarith
  have hterm_le : ‖bm‖ / (m : ℝ) ^ c ≤ B_max * (m : ℝ) ^ (-c) := by
    rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hbm (by positivity)
  set t₀ : ℝ := 2 * Real.pi * (m : ℝ)
  set m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
  set K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
  have hKp_base : (2 : ℝ) ^ k.natAbs ≤ K_p := by
    dsimp only [K_p]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ B := Real.one_le_rpow (by norm_num) (by linarith)
    have h3 : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
    have h13 : (1 : ℝ) ≤ (4 : ℝ) ^ B * Real.sqrt (2 * Real.pi) :=
      one_le_mul_of_one_le_of_one_le h1 h3
    nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k.natAbs]
  dsimp only [spMajTerm]
  rw [← mul_sub, stationaryPhaseSingleErr_def]; dsimp only
  by_cases h1 : t₀ ≤ T₀ / 2 ∨ 2 * T ≤ t₀
  · simp only [t₀] at h1 ⊢
    simp only [h1, ↓reduceIte, sub_self, mul_zero]
    have h1a : 0 ≤ (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    have h2a : 0 ≤ (if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
        (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) := by split_ifs <;> positivity
    have h3a : 0 ≤ (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
        Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) := by
      split_ifs <;> positivity
    have h4a : 0 ≤ (if T < 2 * Real.pi * (m : ℝ) then
        Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0) := by
      split_ifs <;> positivity
    exact mul_nonneg (by positivity) (by linarith)
  · push Not at h1
    rcases h1 with ⟨ht₀_gt_half, ht₀_lt_2T⟩
    have hnot1 : ¬(2 * Real.pi * (m : ℝ) ≤ T₀ / 2 ∨ 2 * T ≤ 2 * Real.pi * (m : ℝ)) := by
      push Not; exact ⟨ht₀_gt_half, ht₀_lt_2T⟩
    simp only [t₀] at ht₀_gt_half ht₀_lt_2T
    by_cases h2 : 2 * Real.pi * (m : ℝ) < T₀
    · have hlt43 : 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ := by linarith
      have hn2 : ¬(T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) :=
        fun ⟨hlo, _⟩ ↦ by linarith
      have hn3 : ¬((3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T) :=
        fun ⟨hlo, _⟩ ↦ by linarith
      have hn4 : ¬(T < 2 * Real.pi * (m : ℝ)) := by linarith
      simp only [hnot1, h2, hlt43, hn2, hn3, hn4, ↓reduceIte, add_zero, add_sub_cancel_left]
      have hr_le : (m : ℝ) ^ (-c) * (Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)) ≤
          K_p * (Real.log T) ^ k.toNat := by
        rw [spWeight_def]
        have hratio : 2 * T₀ / (2 * Real.pi) ≤ 4 * (m : ℝ) := by
          rw [div_le_iff₀ h2pi_pos]; linarith
        have hrpow : (m : ℝ) ^ (-c) * (2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
            Real.sqrt (2 * T₀) ≤ (4 : ℝ) ^ B * Real.sqrt (2 * Real.pi) := by
          have hsq : Real.sqrt (2 * T₀) =
              Real.sqrt (2 * Real.pi) * (2 * T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul h2pi_pos.le, mul_div_cancel₀ _ h2pi_pos.ne']
          rw [hsq]
          have hprod : (2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
              (2 * T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ) = (2 * T₀ / (2 * Real.pi)) ^ c := by
            rw [← Real.rpow_add (by positivity)]; ring_nf
          calc (m : ℝ) ^ (-c) * (2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
                (Real.sqrt (2 * Real.pi) * (2 * T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ))
              = (m : ℝ) ^ (-c) * ((2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) *
                  (2 * T₀ / (2 * Real.pi)) ^ (1 / 2 : ℝ)) * Real.sqrt (2 * Real.pi) := by ring
            _ = ((2 * T₀ / (2 * Real.pi)) / (m : ℝ)) ^ c * Real.sqrt (2 * Real.pi) := by
                rw [hprod, Real.rpow_neg hm_pos.le, mul_comm ((m : ℝ) ^ c)⁻¹,
                  ← div_eq_mul_inv, Real.div_rpow (by positivity) hm_pos.le]
            _ ≤ (4 : ℝ) ^ c * Real.sqrt (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
                  ((div_le_iff₀ hm_pos).mpr hratio) (by linarith [hc.1])) (by positivity)
            _ ≤ (4 : ℝ) ^ B * Real.sqrt (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc.2) (by positivity)
        have hlg : (Real.log (2 * T₀ / (2 * Real.pi))) ^ k ≤
            (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat := by
          refine zpow_log_le_of_mem k (log_div_two_pi_ge_log_two (by linarith)) ?_ hlogT_nn
          exact Real.log_le_log (by positivity)
            (by rw [div_le_iff₀ h2pi_pos]; nlinarith [Real.two_le_pi])
        calc (m : ℝ) ^ (-c) * (Real.sqrt (2 * T₀) *
              ((2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) * (Real.log (2 * T₀ / (2 * Real.pi))) ^ k))
            = ((m : ℝ) ^ (-c) * (2 * T₀ / (2 * Real.pi)) ^ (c - 1 / 2) * Real.sqrt (2 * T₀)) *
                (Real.log (2 * T₀ / (2 * Real.pi))) ^ k := by ring
          _ ≤ ((4 : ℝ) ^ B * Real.sqrt (2 * Real.pi)) *
                ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) :=
              mul_le_mul hrpow hlg (zpow_nonneg (lt_of_lt_of_le (by linarith [log_two_gt_half])
                (log_div_two_pi_ge_log_two (by linarith))).le k) (by positivity)
          _ = K_p * (Real.log T) ^ k.toNat := by dsimp only [K_p]; ring
      calc (‖bm‖ / (m : ℝ) ^ c) * (C₁ * (Real.sqrt (2 * T₀) * spWeight c k (2 * T₀)))
          ≤ (B_max * (m : ℝ) ^ (-c)) * (C₁ * (Real.sqrt (2 * T₀) * spWeight c k (2 * T₀))) :=
            mul_le_mul_of_nonneg_right hterm_le (mul_nonneg hC₁.le
              (mul_nonneg (Real.sqrt_nonneg _) (spWeight_pos (by linarith)).le))
        _ = C₁ * B_max * ((m : ℝ) ^ (-c) * (Real.sqrt (2 * T₀) * spWeight c k (2 * T₀))) := by ring
        _ ≤ C₁ * B_max * (K_p * (Real.log T) ^ k.toNat) :=
            mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = C₁ * K_p * B_max * (Real.log T) ^ k.toNat * 1 := by ring
    · by_cases h3 : 2 * Real.pi * (m : ℝ) ≤ T
      · have ht₀_ge : T₀ ≤ 2 * Real.pi * (m : ℝ) := not_lt.mp h2
        have hm_ge2 : (2 : ℝ) ≤ m := by nlinarith [Real.pi_pos]
        have hlogm_bd : (Real.log (m : ℝ)) ^ k ≤
            (2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat := by
          refine zpow_log_le_of_mem k (Real.log_le_log zero_lt_two hm_ge2) ?_ hlogT_nn
          exact Real.log_le_log hm_pos (by nlinarith [Real.two_le_pi])
        have hm_half : (m : ℝ) ^ (-c) * (m : ℝ) ^ (c - 1 / 2) = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← Real.rpow_add hm_pos]; ring_nf
        have hn4 : ¬(T < 2 * Real.pi * (m : ℝ)) := not_lt.mpr h3
        have hy2 : T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T := ⟨ht₀_ge, h3⟩
        simp only [hnot1, h2, h3, hy2, hn4, and_self, ↓reduceIte, add_zero]
        have hsub_eq : spWeight c k T + (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k +
              (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  (if 2 * Real.pi * (m : ℝ) < T then
                    min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
              else 0) +
              (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  Real.sqrt (2 * Real.pi * (m : ℝ)) else 0) - spWeight c k T =
            (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k +
              (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  (if 2 * Real.pi * (m : ℝ) < T then
                    min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
              else 0) +
              (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  Real.sqrt (2 * Real.pi * (m : ℝ)) else 0) := by ring
        rw [hsub_eq]
        have hp_mid : (m : ℝ) ^ (-c) * ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k) ≤
            K_p * (Real.log T) ^ k.toNat * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← mul_assoc, hm_half, mul_comm ((m : ℝ) ^ (-(1 / 2 : ℝ)))]
          refine mul_le_mul_of_nonneg_right (hlogm_bd.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hKp_base (by positivity)
        have hp_lo : (m : ℝ) ^ (-c) * (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                Real.sqrt (2 * Real.pi * (m : ℝ)) else 0) ≤
            K_p * (Real.log T) ^ k.toNat *
              (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then (1 : ℝ) else 0) := by
          split_ifs with hlo_c
          · rw [mul_one, Real.sqrt_mul h2pi_pos.le, Real.sqrt_eq_rpow]
            have hcancel : (m : ℝ) ^ (-c) * ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                (Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (1 / 2 : ℝ))) =
                Real.sqrt (2 * Real.pi) * (Real.log (m : ℝ)) ^ k := by
              have h1 : (m : ℝ) ^ (-c) * (m : ℝ) ^ (c - 1 / 2) * (m : ℝ) ^ (1 / 2 : ℝ) = 1 := by
                rw [hm_half, ← Real.rpow_add hm_pos, neg_add_cancel, Real.rpow_zero]
              linear_combination (Real.log (m : ℝ)) ^ k * Real.sqrt (2 * Real.pi) * h1
            have hsqrt_eq : (2 * Real.pi) ^ (1 / 2 : ℝ) * Real.sqrt (m : ℝ) =
                Real.sqrt (2 * Real.pi) * (m : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
            rw [hsqrt_eq, hcancel]
            calc Real.sqrt (2 * Real.pi) * (Real.log (m : ℝ)) ^ k
                ≤ Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) :=
                  mul_le_mul_of_nonneg_left hlogm_bd (by positivity)
              _ = 1 * ((2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi) * (Real.log T) ^ k.toNat) := by
                  ring
              _ ≤ (4 : ℝ) ^ B * ((2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi) *
                    (Real.log T) ^ k.toNat) :=
                  mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num) (by linarith))
                    (by positivity)
              _ = K_p * (Real.log T) ^ k.toNat := by dsimp only [K_p]; ring
          · simp
        have hp_hi : (m : ℝ) ^ (-c) * (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                (if 2 * Real.pi * (m : ℝ) < T then
                  min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
            else 0) ≤
            K_p * (Real.log T) ^ k.toNat *
              (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
                Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) := by
          by_cases hhi_c : (3 / 4) * T < 2 * Real.pi * (m : ℝ)
          · have hand : (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T :=
              ⟨hhi_c, h3⟩
            simp only [hhi_c, hand, and_self, ↓reduceIte]
            have hm_le_mhi : m ≤ m_hi :=
              (Nat.le_floor_iff (div_nonneg hT_pos.le h2pi_pos.le)).mpr
                ((le_div_iff₀ h2pi_pos).mpr (by linarith))
            have hm_half_le : (m : ℝ) ^ (-(1 / 2 : ℝ)) ≤
                2 * Real.sqrt (2 * Real.pi) / Real.sqrt T := by
              rw [Real.rpow_neg hm_pos.le, ← Real.sqrt_eq_rpow, ← one_div,
                one_div_le (Real.sqrt_pos.mpr hm_pos)
                  (div_pos (by positivity) (Real.sqrt_pos.mpr hT_pos)), one_div_div]
              have h14 : T / (8 * Real.pi) ≤ (m : ℝ) := by
                rw [div_le_iff₀ (by positivity)]; linarith
              calc Real.sqrt T / (2 * Real.sqrt (2 * Real.pi))
                  = Real.sqrt (T / (8 * Real.pi)) := by
                    rw [Real.sqrt_div hT_pos.le]
                    congr 1
                    calc 2 * Real.sqrt (2 * Real.pi) = Real.sqrt 4 * Real.sqrt (2 * Real.pi) := by
                          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
                      _ = Real.sqrt (8 * Real.pi) := by
                          rw [← Real.sqrt_mul (by norm_num)]; ring_nf
                _ ≤ Real.sqrt m := Real.sqrt_le_sqrt h14
            by_cases hm_eq : m = m_hi
            · simp only [hm_eq, ↓reduceIte, mul_one]
              have hmin_le : (if 2 * Real.pi * (m_hi : ℝ) < T then
                  min (Real.sqrt T) (T / (T - 2 * Real.pi * (m_hi : ℝ))) else Real.sqrt T) ≤
                  Real.sqrt T := by
                split_ifs
                · exact min_le_left _ _
                · exact le_rfl
              have hm_half' : (m_hi : ℝ) ^ (-c) * (m_hi : ℝ) ^ (c - 1 / 2) =
                  (m_hi : ℝ) ^ (-(1 / 2 : ℝ)) := hm_eq ▸ hm_half
              have h4B : (4 : ℝ) ≤ (4 : ℝ) ^ B := by
                calc (4 : ℝ) = (4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 4).symm
                  _ ≤ (4 : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              have hsT : 1 ≤ Real.sqrt T := by
                rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
              have h2le : (2 : ℝ) ≤ (4 : ℝ) ^ B * Real.sqrt T := by nlinarith
              have hw0 : 0 ≤ (m_hi : ℝ) ^ (c - 1 / 2) * (Real.log (m_hi : ℝ)) ^ k :=
                mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (zpow_nonneg (Real.log_nonneg (by linarith [hm_eq ▸ hm_ge2])) k)
              calc (m_hi : ℝ) ^ (-c) * ((m_hi : ℝ) ^ (c - 1 / 2) * (Real.log (m_hi : ℝ)) ^ k * _)
                  ≤ (m_hi : ℝ) ^ (-c) * ((m_hi : ℝ) ^ (c - 1 / 2) * (Real.log (m_hi : ℝ)) ^ k *
                      Real.sqrt T) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin_le hw0)
                      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                _ = ((m_hi : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt T) * (Real.log (m_hi : ℝ)) ^ k := by
                    rw [← mul_assoc, ← mul_assoc, hm_half']; ring
                _ ≤ (2 * Real.sqrt (2 * Real.pi)) *
                      ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) := by
                    have h1 : (m_hi : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt T ≤
                        2 * Real.sqrt (2 * Real.pi) := by
                      have := mul_le_mul_of_nonneg_right (hm_eq ▸ hm_half_le) (Real.sqrt_nonneg T)
                      rwa [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hT_pos).ne'] at this
                    exact mul_le_mul h1 (hm_eq ▸ hlogm_bd)
                      (zpow_nonneg (Real.log_nonneg (by linarith [hm_eq ▸ hm_ge2])) k)
                      (by positivity)
                _ = 2 * ((2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi) * (Real.log T) ^ k.toNat) :=
                    by ring
                _ ≤ ((4 : ℝ) ^ B * Real.sqrt T) *
                      ((2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi) * (Real.log T) ^ k.toNat) :=
                    mul_le_mul_of_nonneg_right h2le (by positivity)
                _ = K_p * (Real.log T) ^ k.toNat * Real.sqrt T := by dsimp only [K_p]; ring
            · have hm_lt_mhi : m < m_hi := by omega
              have hmhi_le : 2 * Real.pi * (m_hi : ℝ) ≤ T := by
                rw [mul_comm, ← le_div_iff₀ h2pi_pos]
                exact Nat.floor_le (div_nonneg hT_pos.le h2pi_pos.le)
              have hgap : 2 * Real.pi * ((m_hi - m : ℕ) : ℝ) ≤ T - 2 * Real.pi * (m : ℝ) := by
                rw [Nat.cast_sub hm_lt_mhi.le]; linarith
              have hlt_T : 2 * Real.pi * (m : ℝ) < T := by
                have : (0 : ℝ) < (m_hi - m : ℕ) := Nat.cast_pos.mpr (by omega)
                nlinarith
              simp only [hm_eq, hlt_T, ↓reduceIte]
              have hdiv_le : min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) ≤
                  T / (2 * Real.pi * ((m_hi - m : ℕ) : ℝ)) :=
                (min_le_right _ _).trans (div_le_div_of_nonneg_left hT_pos.le
                  (mul_pos h2pi_pos (Nat.cast_pos.mpr (by omega))) hgap)
              have hw0 : 0 ≤ (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k :=
                mul_nonneg (by positivity) (zpow_nonneg (Real.log_nonneg (by linarith)) k)
              calc (m : ℝ) ^ (-c) * ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                    min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))))
                  ≤ (m : ℝ) ^ (-c) * ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                      (T / (2 * Real.pi * ((m_hi - m : ℕ) : ℝ)))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_le hw0)
                      (by positivity)
                _ = ((m : ℝ) ^ (-(1 / 2 : ℝ)) * (T / (2 * Real.pi))) *
                      (Real.log (m : ℝ)) ^ k * (1 / ((m_hi - m : ℕ) : ℝ)) := by
                    rw [← mul_assoc, ← mul_assoc, hm_half]; ring
                _ ≤ (Real.sqrt T) * ((2 : ℝ) ^ k.natAbs * (Real.log T) ^ k.toNat) *
                      (1 / ((m_hi - m : ℕ) : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    have h1 : (m : ℝ) ^ (-(1 / 2 : ℝ)) * (T / (2 * Real.pi)) ≤ Real.sqrt T := by
                      calc (m : ℝ) ^ (-(1 / 2 : ℝ)) * (T / (2 * Real.pi))
                          ≤ (2 * Real.sqrt (2 * Real.pi) / Real.sqrt T) * (T / (2 * Real.pi)) :=
                            mul_le_mul_of_nonneg_right hm_half_le (by positivity)
                        _ = 2 * Real.sqrt T / Real.sqrt (2 * Real.pi) := by
                            field_simp [(Real.sqrt_pos.mpr hT_pos).ne',
                              (Real.sqrt_pos.mpr h2pi_pos).ne']
                            rw [Real.sq_sqrt hT_pos.le, Real.sq_sqrt h2pi_pos.le]
                        _ ≤ Real.sqrt T := by
                            have hs2 : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
                              rw [Real.le_sqrt zero_le_two (by positivity)]
                              linarith [Real.two_le_pi]
                            rw [div_le_iff₀ (Real.sqrt_pos.mpr h2pi_pos), mul_comm]
                            exact mul_le_mul_of_nonneg_left hs2 (Real.sqrt_nonneg T)
                    exact mul_le_mul h1 hlogm_bd
                      (zpow_nonneg (Real.log_nonneg (by linarith)) k) (Real.sqrt_nonneg T)
                _ = (2 : ℝ) ^ k.natAbs *
                      ((Real.log T) ^ k.toNat * (Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ)))) := by
                    ring
                _ ≤ K_p * ((Real.log T) ^ k.toNat *
                      (Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ)))) :=
                    mul_le_mul_of_nonneg_right hKp_base (by positivity)
                _ = K_p * (Real.log T) ^ k.toNat *
                      (Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ))) := by ring
          · simp [hhi_c]
        have hnn_rhs : 0 ≤ (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k +
            (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                (if 2 * Real.pi * (m : ℝ) < T then
                  min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
            else 0) +
            (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                Real.sqrt (2 * Real.pi * (m : ℝ)) else 0) := by
          have hw0 : 0 ≤ (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k :=
            mul_nonneg (by positivity) (zpow_nonneg (Real.log_nonneg (by linarith)) k)
          have ha : 0 ≤ if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                (if 2 * Real.pi * (m : ℝ) < T then
                  min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
              else 0 := by
            split_ifs with c1 c2
            · exact mul_nonneg hw0
                (le_min (Real.sqrt_nonneg _) (div_nonneg hT_pos.le (by linarith)))
            · exact mul_nonneg hw0 (Real.sqrt_nonneg _)
            · exact le_rfl
          have hb : 0 ≤ if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                Real.sqrt (2 * Real.pi * (m : ℝ)) else 0 := by
            split_ifs
            · exact mul_nonneg hw0 (Real.sqrt_nonneg _)
            · exact le_rfl
          linarith
        have hp_hi' : (m : ℝ) ^ (-c) * (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
              (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                (if 2 * Real.pi * (m : ℝ) < T then
                  min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
            else 0) ≤
            K_p * (Real.log T) ^ k.toNat *
              (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ True then
                Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) := by
          simpa only [h3, and_true] using hp_hi
        have hstep1 := mul_le_mul_of_nonneg_right hterm_le (mul_nonneg hC₁.le hnn_rhs)
        have hstep2 := mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hp_mid hp_hi') hp_lo)
          (by positivity : 0 ≤ C₁ * B_max)
        have heq1 : (B_max * (m : ℝ) ^ (-c)) * (C₁ *
              ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k +
                (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
                  (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                    (if 2 * Real.pi * (m : ℝ) < T then
                      min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
                else 0) +
                (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
                  (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                    Real.sqrt (2 * Real.pi * (m : ℝ)) else 0))) =
            C₁ * B_max * ((m : ℝ) ^ (-c) * ((m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k) +
              (m : ℝ) ^ (-c) * (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  (if 2 * Real.pi * (m : ℝ) < T then
                    min (Real.sqrt T) (T / (T - 2 * Real.pi * (m : ℝ))) else Real.sqrt T)
              else 0) +
              (m : ℝ) ^ (-c) * (if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then
                (m : ℝ) ^ (c - 1 / 2) * (Real.log (m : ℝ)) ^ k *
                  Real.sqrt (2 * Real.pi * (m : ℝ)) else 0)) := by ring
        refine (hstep1.trans_eq heq1).trans (hstep2.trans_eq ?_)
        dsimp only [m_hi, K_p]
        ring
      · exact (hgt_case ⟨not_le.mp h3, ht₀_lt_2T⟩).elim

/-- Finite-sum bound on `∑ m ∈ Finset.Icc 1 ⌊T / π⌋₊, spMajTerm B C₁ T₀ T B_max k m`. -/
theorem sum_spMajTerm_le {B C₁ T₀ T B_max : ℝ} {k : ℤ}
    (hC₁ : 0 < C₁) (hT₀ : 4 * Real.pi ≤ T₀) (hT : 2 * T₀ ≤ T) (hB_max : 0 ≤ B_max) :
    ∑ m ∈ Finset.Icc 1 ⌊T / Real.pi⌋₊, spMajTerm B C₁ T₀ T B_max k m ≤
      8 * C₁ * ((4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)) * B_max *
        (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat := by
  set N₁ : ℕ := ⌊T / Real.pi⌋₊
  set m_hi : ℕ := ⌊T / (2 * Real.pi)⌋₊
  set K_p : ℝ := (4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hT₀_pos : 0 < T₀ := by linarith
  have hT_pos : 0 < T := by linarith
  have hlogT_ge1 : 1 ≤ Real.log T := by
    have hT_gt_e : Real.exp 1 ≤ T := by linarith [Real.two_le_pi, Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hT_gt_e
  have hpull : ∑ m ∈ Finset.Icc 1 N₁, spMajTerm B C₁ T₀ T B_max k m =
      C₁ * K_p * B_max * (Real.log T) ^ k.toNat * (
        (∑ m ∈ Finset.Icc 1 N₁, if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then (1 : ℝ) else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
            (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
            Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if T < 2 * Real.pi * (m : ℝ) then
            Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ))
          else 0)) := by
    dsimp only [spMajTerm, m_hi, K_p]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hS1 : (∑ m ∈ Finset.Icc 1 N₁,
      if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then (1 : ℝ) else 0) ≤ T₀ := by
    have hsub : (Finset.Icc 1 N₁).filter (fun m : ℕ ↦ 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀) ⊆
        Finset.Icc 1 ⌊T₀⌋₊ := by
      intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hlt⟩
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, Nat.le_floor ?_⟩
      nlinarith [Real.two_le_pi]
    rw [← Finset.sum_filter]
    calc ∑ _m ∈ (Finset.Icc 1 N₁).filter _, (1 : ℝ)
        ≤ ∑ _m ∈ Finset.Icc 1 ⌊T₀⌋₊, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zero_le_one
      _ = (⌊T₀⌋₊ : ℝ) := by simp
      _ ≤ T₀ := Nat.floor_le hT₀_pos.le
  have hS2 : (∑ m ∈ Finset.Icc 1 N₁,
      if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
        (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) ≤ 2 * Real.sqrt T := by
    have hle1 : (∑ m ∈ Finset.Icc 1 N₁,
        if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
          (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) ≤
        ∑ m ∈ Finset.Icc 1 m_hi, (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun _ _ _ ↦ by positivity
      rcases Finset.mem_filter.mp hm with ⟨hmI, _, hhi⟩
      refine Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hmI).1, ?_⟩
      exact (Nat.le_floor_iff (div_nonneg hT_pos.le h2pi_pos.le)).mpr
        ((le_div_iff₀ h2pi_pos).mpr (by linarith))
    calc _ ≤ ∑ m ∈ Finset.Icc 1 m_hi, (m : ℝ) ^ (-(1 / 2 : ℝ)) := hle1
      _ ≤ 2 * Real.sqrt m_hi := sum_inv_sqrt_Icc_le m_hi
      _ ≤ 2 * Real.sqrt T := by
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two
          exact (Nat.floor_le (div_nonneg hT_pos.le h2pi_pos.le)).trans
            (div_le_self hT_pos.le (by linarith [Real.two_le_pi]))
  have hN₁_le_T : (max N₁ 1 : ℕ) ≤ T := by
    rcases le_or_gt 1 N₁ with h1N | h1N
    · rw [max_eq_left h1N]
      exact (Nat.floor_le (div_nonneg hT_pos.le hpi_pos.le)).trans
        (div_le_self hT_pos.le (by linarith [Real.two_le_pi]))
    · have h0 : N₁ = 0 := by omega
      rw [h0]; norm_num; linarith [Real.two_le_pi]
  have hlog_maxN₁ : Real.log (max N₁ 1 : ℕ) ≤ Real.log T :=
    Real.log_le_log (Nat.cast_pos.mpr (by positivity)) hN₁_le_T
  have hS3 : (∑ m ∈ Finset.Icc 1 N₁,
      if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
        Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) ≤
      2 * Real.sqrt T * (1 + Real.log T) := by
    have hmhi_le_N₁ : m_hi ≤ N₁ :=
      Nat.floor_mono (div_le_div_of_nonneg_left hT_pos.le hpi_pos (by linarith))
    have h1 : ∀ m ∈ Finset.Icc 1 N₁,
        (if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
          Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) ≤
        (if m = m_hi then Real.sqrt T else 0) +
          (if m < m_hi then Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ)) else 0) := by
      intro m _
      by_cases hc3 : (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T
      · have hm_le : m ≤ m_hi :=
          (Nat.le_floor_iff (div_nonneg hT_pos.le h2pi_pos.le)).mpr
            ((le_div_iff₀ h2pi_pos).mpr (by linarith [hc3.2]))
        by_cases hmeq : m = m_hi
        · subst hmeq; simp [hc3]
        · have hmlt : m < m_hi := by omega
          simp [hc3, hmeq, hmlt]
      · simp only [hc3, ↓reduceIte]; positivity
    have hinj : ∑ m ∈ (Finset.Icc 1 N₁).filter (· < m_hi), (1 : ℝ) / ((m_hi - m : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_le_sum_of_injOn (fun m : ℕ ↦ m_hi - m) ?_ ?_ ?_
        fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
      · intro a ha b hb heq
        have ha_lt : a < m_hi := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb_lt : b < m_hi := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at heq; omega
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmI, hlt⟩
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hmI).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _; exact le_rfl
    have hsplit3 : (∑ m ∈ Finset.Icc 1 N₁,
        if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
          Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) ≤
        Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
      have hfil : ∑ m ∈ Finset.Icc 1 N₁,
            (if m < m_hi then Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ)) else 0) =
          Real.sqrt T * ∑ m ∈ (Finset.Icc 1 N₁).filter (· < m_hi),
            (1 : ℝ) / ((m_hi - m : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N₁, ((if m = m_hi then Real.sqrt T else 0) +
                (if m < m_hi then Real.sqrt T * (1 / ((m_hi - m : ℕ) : ℝ)) else 0)) :=
            Finset.sum_le_sum h1
        _ = (∑ m ∈ Finset.Icc 1 N₁, if m = m_hi then Real.sqrt T else 0) +
              Real.sqrt T * ∑ m ∈ (Finset.Icc 1 N₁).filter (· < m_hi),
                (1 : ℝ) / ((m_hi - m : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, hfil]
        _ ≤ Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hinj (Real.sqrt_nonneg T))
            rw [Finset.sum_ite_eq']
            split_ifs <;> linarith [Real.sqrt_nonneg T]
    calc _ ≤ Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := hsplit3
      _ ≤ Real.sqrt T + Real.sqrt T * (1 + Real.log (max N₁ 1 : ℕ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le N₁)
            (Real.sqrt_nonneg T)) _
      _ ≤ Real.sqrt T + Real.sqrt T * (1 + Real.log T) := by gcongr
      _ ≤ 2 * Real.sqrt T * (1 + Real.log T) := by nlinarith [Real.sqrt_nonneg T]
  have hS4 : (∑ m ∈ Finset.Icc 1 N₁,
      if T < 2 * Real.pi * (m : ℝ) then
        Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ))
      else 0) ≤ 2 * Real.sqrt T * (1 + Real.log T) := by
    have h1 : ∀ m ∈ Finset.Icc 1 N₁,
        (if T < 2 * Real.pi * (m : ℝ) then
          Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0) ≤
        (if m = m_hi + 1 then Real.sqrt T else 0) +
          (if m_hi + 1 < m then Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0) := by
      intro m _
      by_cases hc4 : T < 2 * Real.pi * (m : ℝ)
      · have hm_ge : m_hi + 1 ≤ m :=
          Nat.succ_le_of_lt ((Nat.floor_lt (div_nonneg hT_pos.le h2pi_pos.le)).mpr
            ((div_lt_iff₀ h2pi_pos).mpr (by linarith)))
        by_cases hmeq : m = m_hi + 1
        · subst hmeq
          simp only [hc4, lt_self_iff_false, ↓reduceIte, mul_one, add_zero, le_rfl]
        · have hmgt : m_hi + 1 < m := by omega
          simp only [hc4, hmeq, hmgt, ↓reduceIte, zero_add, le_rfl]
      · simp only [hc4, ↓reduceIte]; positivity
    have hinj : ∑ m ∈ (Finset.Icc 1 N₁).filter (m_hi + 1 < ·),
        (1 : ℝ) / ((m - (m_hi + 1) : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
      refine Finset.sum_le_sum_of_injOn (fun m : ℕ ↦ m - (m_hi + 1)) ?_ ?_ ?_
        fun _ _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)
      · intro a ha b hb heq
        have ha_gt : m_hi + 1 < a := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb_gt : m_hi + 1 < b := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        dsimp only at heq; omega
      · intro j hj
        rcases Finset.mem_image.mp hj with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmI, hgt⟩
        have hmN : m ≤ N₁ := (Finset.mem_Icc.mp hmI).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _; exact le_rfl
    have hsplit4 : (∑ m ∈ Finset.Icc 1 N₁,
        if T < 2 * Real.pi * (m : ℝ) then
          Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ))
        else 0) ≤
        Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
      have hfil : ∑ m ∈ Finset.Icc 1 N₁,
            (if m_hi + 1 < m then Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0) =
          Real.sqrt T * ∑ m ∈ (Finset.Icc 1 N₁).filter (m_hi + 1 < ·),
            (1 : ℝ) / ((m - (m_hi + 1) : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
      calc _ ≤ ∑ m ∈ Finset.Icc 1 N₁, ((if m = m_hi + 1 then Real.sqrt T else 0) +
                (if m_hi + 1 < m then Real.sqrt T * (1 / ((m - (m_hi + 1) : ℕ) : ℝ)) else 0)) :=
            Finset.sum_le_sum h1
        _ = (∑ m ∈ Finset.Icc 1 N₁, if m = m_hi + 1 then Real.sqrt T else 0) +
              Real.sqrt T * ∑ m ∈ (Finset.Icc 1 N₁).filter (m_hi + 1 < ·),
                (1 : ℝ) / ((m - (m_hi + 1) : ℕ) : ℝ) := by
            rw [Finset.sum_add_distrib, hfil]
        _ ≤ Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hinj (Real.sqrt_nonneg T))
            rw [Finset.sum_ite_eq']
            split_ifs <;> linarith [Real.sqrt_nonneg T]
    calc _ ≤ Real.sqrt T + Real.sqrt T * ∑ j ∈ Finset.Icc 1 N₁, (1 : ℝ) / (j : ℝ) := hsplit4
      _ ≤ Real.sqrt T + Real.sqrt T * (1 + Real.log (max N₁ 1 : ℕ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (harmonic_sum_Icc_le N₁)
            (Real.sqrt_nonneg T)) _
      _ ≤ Real.sqrt T + Real.sqrt T * (1 + Real.log T) := by gcongr
      _ ≤ 2 * Real.sqrt T * (1 + Real.log T) := by nlinarith [Real.sqrt_nonneg T]
  rw [hpull]
  have hsum4 : (∑ m ∈ Finset.Icc 1 N₁, if 2 * Real.pi * (m : ℝ) < (4 / 3) * T₀ then 1 else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if T₀ ≤ 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
            (m : ℝ) ^ (-(1 / 2 : ℝ)) else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if (3 / 4) * T < 2 * Real.pi * (m : ℝ) ∧ 2 * Real.pi * (m : ℝ) ≤ T then
            Real.sqrt T * (if m = m_hi then 1 else 1 / ((m_hi - m : ℕ) : ℝ)) else 0) +
        (∑ m ∈ Finset.Icc 1 N₁,
          if T < 2 * Real.pi * (m : ℝ) then
            Real.sqrt T * (if m = m_hi + 1 then 1 else 1 / ((m - (m_hi + 1) : ℕ) : ℝ))
          else 0) ≤
      8 * (T₀ + Real.sqrt T * (1 + Real.log T)) := by
    calc _ ≤ T₀ + 2 * Real.sqrt T + 2 * Real.sqrt T * (1 + Real.log T) +
            2 * Real.sqrt T * (1 + Real.log T) :=
          add_le_add (add_le_add (add_le_add hS1 hS2) hS3) hS4
      _ ≤ 8 * (T₀ + Real.sqrt T * (1 + Real.log T)) := by
          nlinarith [Real.sqrt_nonneg T, hT₀_pos]
  calc C₁ * K_p * B_max * (Real.log T) ^ k.toNat * _
      ≤ C₁ * K_p * B_max * (Real.log T) ^ k.toNat * (8 * (T₀ + Real.sqrt T * (1 + Real.log T))) :=
        mul_le_mul_of_nonneg_left hsum4 (by positivity)
    _ = 8 * C₁ * ((4 : ℝ) ^ B * (2 : ℝ) ^ k.natAbs * Real.sqrt (2 * Real.pi)) * B_max *
          (T₀ + Real.sqrt T * (1 + Real.log T)) * (Real.log T) ^ k.toNat := by
        dsimp only [K_p]; ring

end Papers.arxiv_2411_05573
