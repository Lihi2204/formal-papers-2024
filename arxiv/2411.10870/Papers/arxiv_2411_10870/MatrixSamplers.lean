module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyang Xun, David Zuckerman, "Near-Optimal
   Averaging Samplers and Matrix Samplers", arXiv:2411.10870, https://arxiv.org/abs/2411.10870.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10870.AveragingSamplers
public import Papers.arxiv_2411_10870.MatrixConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Near-Optimal Matrix Samplers

This module proves all explicit matrix-sampler constructions of `arXiv:2411.10870` (Section 4):

- `ours_based_matrix_sampler` (`lem:ours_based_matrix_sampler`): entrywise union-bound matrix
  sampler derived from `domain_sampler` (`cor:domain_sampler`).
- `matrix_sample_size_reduction` (`lem:matrix_sample_size_reduction`): one-step sample-complexity
  reduction via `wrapToPowTwo`, `matrix_ell_wise_sampler`, and `matrix_composition`.
- `polydSampler` (`thm:polydSampler`, Main Theorem 4): randomness-optimal matrix sampler breaking
  the `d²` sample-complexity barrier.
- `induction_lemma` (`lem:induction_lemma`): `O(log log d)`-round iterated composition eliminating
  polynomial dependence on `d` in the sample complexity.
- `sampler_without_replacement` (`lem:sampler_without_replacement`): `m + O(log(d/δ) log log d)`
  random bits and `O(((1/ε²) log(d/δ))^(1 + α))` samples.
- `sampler_with_replacement` (`thm:sampler_with_replacement`, Main Theorem 3): seed-sampling
  composition achieving `m + O(log(1/δ) + log(d/ε) log log d)` random bits and
  `O(((1/ε²) log(d/δ))^(1 + α))` samples.
-/

public section

namespace Papers.arxiv_2411_10870

open Cslib Cslib.BitString Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator

/-! ### Elementary Real / Logarithm Helpers -/

private lemma logb_two_le_id {u : ℝ} (hu : 1 ≤ u) : Real.logb 2 u ≤ u := by
  have hln := Real.log_le_sub_one_of_pos (show 0 < u / 2 by positivity)
  have hrew : Real.log u = Real.log 2 + Real.log (u / 2) := by
    rw [← Real.log_mul two_ne_zero (by positivity)]; congr 1; ring
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, div_le_iff₀ (by linarith), hrew]; nlinarith

private lemma logb_two_le_mul_rpow {β : ℝ} (hβ : 0 < β) {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ (2 / β) * x ^ β := by
  have hx_pos : 0 < x := by linarith
  have hxb_pos : 0 < x ^ β := Real.rpow_pos_of_pos hx_pos β
  have hln_xb : Real.log (x ^ β) ≤ x ^ β := by
    linarith [Real.log_le_sub_one_of_pos hxb_pos]
  rw [Real.log_rpow hx_pos] at hln_xb
  have hln_x : Real.log x ≤ (1 / β) * x ^ β := by
    rw [one_div_mul_eq_div, le_div_iff₀ hβ]
    linarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, div_le_iff₀ (by linarith)]
  calc Real.log x ≤ (1 / β) * x ^ β := hln_x
    _ = (2 / β) * x ^ β * (1 / 2) := by ring
    _ ≤ (2 / β) * x ^ β * Real.log 2 := mul_le_mul_of_nonneg_left hlog2 (by positivity)

private lemma logb_two_le_half_of_ge_four {x : ℝ} (hx : 4 ≤ x) :
    Real.logb 2 x ≤ x / 2 := by
  have h1 : Real.log (x / 4) ≤ x / 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hrew : Real.log x = 2 * Real.log 2 + Real.log (x / 4) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) * (x / 4) = x := by norm_num; ring
    conv_lhs => rw [← h4]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb, div_le_iff₀ (by linarith), hrew]
  nlinarith

private lemma logb_two_double_log_ge_one {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ Real.logb 2 (Real.logb 2 (d : ℝ) + 2) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_d_nn : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  linarith

/-! ### Entrywise Union-Bound Matrix Sampler (`lem:ours_based_matrix_sampler`) -/

/-- **Union-Bound Matrix Sampler (`lem:ours_based_matrix_sampler`)**: for every constant `α > 0`,
there exist constants `C_r, C_t > 0` such that for all `m ≥ 1`, `d ≥ 1`, and `0 < δ ≤ ε < 1`,
there exists a `d`-dimensional `(δ, ε)` matrix sampler for domain `BitString m` using
`n ≤ m + C_r * max 1 (log₂(d / δ))` random bits and
`t ≤ C_t * ((d² / ε²) * max 1 (log₂(1 / δ))) ^ (1 + α)` samples. -/
theorem ours_based_matrix_sampler {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (((d : ℝ) ^ 2 / ε ^ 2) * max 1 (Real.logb 2 (1 / δ))) ^ (1 + α) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 ((d : ℝ) / δ)) ∧
          IsMatrixSampler d samp δ ε := by
  set α' : ℝ := α / 2
  have hα' : 0 < α' := by positivity
  obtain ⟨Cr0, Ct0, hCr0, hCt0, hdom⟩ := domain_sampler hα'
  set β : ℝ := α / (1 + α')
  have hβ : 0 < β := by positivity
  set K : ℝ := (16 * (3 + 4 / β)) ^ (1 + α')
  have hK : 0 < K := by positivity
  refine ⟨4 * Cr0, Ct0 * K, by positivity, by positivity, ?_⟩
  intro m d hm hd δ ε hδ hδε hε1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  set δ' : ℝ := δ / (4 * (d : ℝ) ^ 2)
  set ε' : ℝ := ε / (4 * (d : ℝ))
  have hδ'_pos : 0 < δ' := by positivity
  have hδ'ε' : δ' ≤ ε' := by
    dsimp only [δ', ε']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hε'_lt1 : ε' < 1 := by
    dsimp only [ε']
    rw [div_lt_one (by positivity)]
    linarith
  obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ := hdom hm hδ'_pos hδ'ε' hε'_lt1
  have hmat : IsMatrixSampler d samp δ ε := by
    have h4 := sampler_implies_matrix_sampler_four (Nat.ne_of_gt ht1) d (by positivity)
      (hsamp.isAveragingSampler (Nat.ne_of_gt ht1))
    refine h4.mono ?_ ?_
    · dsimp only [δ']
      have heq : 2 * (d : ℝ) ^ 2 * (δ / (4 * (d : ℝ) ^ 2)) = δ / 2 := by
        field_simp [hd_pos.ne']; ring
      linarith
    · dsimp only [ε']
      have heq : 4 * (d : ℝ) * (ε / (4 * (d : ℝ))) = ε := by field_simp [hd_pos.ne']
      linarith
  have hlog_δ' : Real.logb 2 (1 / δ') = 2 + 2 * Real.logb 2 (d : ℝ) + Real.logb 2 (1 / δ) := by
    dsimp only [δ']
    have hrew : 1 / (δ / (4 * (d : ℝ) ^ 2)) = (4 * (d : ℝ) ^ 2) * (1 / δ) := by
      field_simp [hδ.ne', hd_pos.ne']
    rw [hrew, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    push_cast; ring
  have hlog_d_nn : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
  have hlog_δ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hδ).mpr hδ1.le)
  have hlog_dδ_eq : Real.logb 2 ((d : ℝ) / δ) = Real.logb 2 (d : ℝ) + Real.logb 2 (1 / δ) := by
    rw [show (d : ℝ) / δ = (d : ℝ) * (1 / δ) by ring,
      Real.logb_mul hd_pos.ne' (by positivity)]
  refine ⟨n, t, samp, ht1, ?_, ?_, hmat⟩
  · -- Sample bound: absorb `log₂ d` into `d ^ α` via `logb_two_le_mul_rpow`.
    set L : ℝ := max 1 (Real.logb 2 (1 / δ))
    have hL1 : 1 ≤ L := le_max_left _ _
    have hL_ge : Real.logb 2 (1 / δ) ≤ L := le_max_right _ _
    have hlog_d_bd : Real.logb 2 (d : ℝ) ≤ (2 / β) * (d : ℝ) ^ β := logb_two_le_mul_rpow hβ hd1
    have hdβ_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ β := Real.one_le_rpow hd1 hβ.le
    have hmax_bd : max 1 (Real.logb 2 (1 / δ')) ≤ (3 + 4 / β) * (d : ℝ) ^ β * L := by
      rw [hlog_δ']
      refine max_le ?_ ?_
      · have h3 : (1 : ℝ) ≤ 3 + 4 / β := by linarith only [show (0 : ℝ) < 4 / β by positivity]
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (3 + 4 / β) * (d : ℝ) ^ β * L := by gcongr
      · have h1 : 2 + Real.logb 2 (1 / δ) ≤ 3 * L := by linarith only [hL1, hL_ge]
        have h2 : 3 * L ≤ 3 * (d : ℝ) ^ β * L := by nlinarith only [hdβ_ge1, hL1]
        have h2d : 2 * Real.logb 2 (d : ℝ) ≤ (4 / β) * (d : ℝ) ^ β :=
          (mul_le_mul_of_nonneg_left hlog_d_bd zero_le_two).trans_eq (by ring)
        have h3 : 2 * Real.logb 2 (d : ℝ) ≤ (4 / β) * (d : ℝ) ^ β * L := by
          nlinarith only [h2d, hL1, show (0 : ℝ) ≤ (4 / β) * (d : ℝ) ^ β by positivity]
        linarith only [h1, h2, h3]
    have hε'_inv : 1 / ε' ^ 2 = 16 * ((d : ℝ) ^ 2 / ε ^ 2) := by
      dsimp only [ε']; field_simp [hε.ne', hd_pos.ne']; ring
    set B : ℝ := ((d : ℝ) ^ 2 / ε ^ 2) * L
    have hB_gt1 : 1 < B := by
      have h1 : 1 < (d : ℝ) ^ 2 / ε ^ 2 := by
        rw [one_lt_div (by positivity)]
        have : ε ^ 2 < 1 := by nlinarith
        have : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
        linarith
      nlinarith
    have hB_pos : 0 < B := by linarith
    have hprod_le :
        (1 / ε' ^ 2) * max 1 (Real.logb 2 (1 / δ')) ≤ (16 * (3 + 4 / β)) * (B * (d : ℝ) ^ β) := by
      rw [hε'_inv]
      have hmul := mul_le_mul_of_nonneg_left hmax_bd (show 0 ≤
        16 * ((d : ℝ) ^ 2 / ε ^ 2) by positivity)
      refine hmul.trans_eq ?_
      dsimp only [B]; ring
    have hrpow_le :
        ((1 / ε' ^ 2) * max 1 (Real.logb 2 (1 / δ'))) ^ (1 + α') ≤
          K * (B ^ (1 + α') * (d : ℝ) ^ α) := by
      calc ((1 / ε' ^ 2) * max 1 (Real.logb 2 (1 / δ'))) ^ (1 + α')
          ≤ ((16 * (3 + 4 / β)) * (B * (d : ℝ) ^ β)) ^ (1 + α') :=
            Real.rpow_le_rpow (by positivity) hprod_le (by positivity)
        _ = K * (B * (d : ℝ) ^ β) ^ (1 + α') := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ = K * (B ^ (1 + α') * ((d : ℝ) ^ β) ^ (1 + α')) := by
            rw [Real.mul_rpow hB_pos.le (by positivity)]
        _ = K * (B ^ (1 + α') * (d : ℝ) ^ α) := by
            rw [← Real.rpow_mul hd_pos.le]
            have hβα : β * (1 + α') = α := by
              dsimp only [β]; field_simp [show (1 + α' : ℝ) ≠ 0 by positivity]
            rw [hβα]
    have hdα_le : (d : ℝ) ^ α ≤ B ^ α' := by
      have hd2_le_B : (d : ℝ) ^ 2 ≤ B := by
        dsimp only [B]
        have hε_inv : 1 ≤ 1 / ε ^ 2 := by
          rw [one_le_div (by positivity)]; nlinarith only [hε, hε1]
        have h1 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 / ε ^ 2 := by
          rw [div_eq_mul_inv, ← one_div]
          exact le_mul_of_one_le_right (by positivity) hε_inv
        nlinarith only [h1, hL1, show 0 ≤ (d : ℝ) ^ 2 / ε ^ 2 by positivity]
      calc (d : ℝ) ^ α = ((d : ℝ) ^ 2) ^ α' := by
            rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul hd_pos.le]
            dsimp only [α']; congr 1; push_cast; ring
        _ ≤ B ^ α' := Real.rpow_le_rpow (by positivity) hd2_le_B hα'.le
    have hB_comb : B ^ (1 + α') * (d : ℝ) ^ α ≤ B ^ (1 + α) := by
      calc B ^ (1 + α') * (d : ℝ) ^ α ≤ B ^ (1 + α') * B ^ α' :=
            mul_le_mul_of_nonneg_left hdα_le (by positivity)
        _ = B ^ (1 + α' + α') := (Real.rpow_add hB_pos _ _).symm
        _ = B ^ (1 + α) := by dsimp only [α']; congr 1; ring
    calc (t : ℝ) ≤ Ct0 * ((1 / ε' ^ 2) * max 1 (Real.logb 2 (1 / δ'))) ^ (1 + α') := ht_le
      _ ≤ Ct0 * (K * (B ^ (1 + α') * (d : ℝ) ^ α)) := mul_le_mul_of_nonneg_left hrpow_le hCt0.le
      _ ≤ Ct0 * (K * B ^ (1 + α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB_comb hK.le) hCt0.le
      _ = (Ct0 * K) * B ^ (1 + α) := by ring
  · -- Randomness bound: `max 1 (log₂(1 / δ')) ≤ 4 * max 1 (log₂(d / δ))`.
    have hmax_le : max 1 (Real.logb 2 (1 / δ')) ≤ 4 * max 1 (Real.logb 2 ((d : ℝ) / δ)) := by
      rw [hlog_δ']
      have h1 : 1 ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) := le_max_left _ _
      have h2 : Real.logb 2 (d : ℝ) + Real.logb 2 (1 / δ) ≤
          max 1 (Real.logb 2 ((d : ℝ) / δ)) := by
        rw [← hlog_dδ_eq]; exact le_max_right _ _
      refine max_le (by linarith) ?_
      linarith
    nlinarith

/-! ### One-Step Matrix Sample Size Reduction (`lem:matrix_sample_size_reduction`) -/

/-- **Matrix Sample Size Reduction (`lem:matrix_sample_size_reduction`)**: for every constant
`α > 0`, there exist constants `C_r, C_t > 0` such that given any `d`-dimensional `(δ₁, ε₁)` matrix
sampler `sampOut` for domain `BitString m` with `t ≥ 1` samples using `n` random bits, and any
`0 < δ₂ < 1`, `0 < ε₂ < 1` with `δ₂ ≤ d * ε₂` and `(t / ε₂) ^ α ≤ d / δ₂`, there exists a
`d`-dimensional `(δ₁ + δ₂, ε₁ + ε₂)` matrix sampler for `BitString m` with
`t' ≤ C_t * (t ^ α / ε₂ ^ (2 + α)) * max 1 (log₂(d / δ₂))` samples using
`n' ≤ n + C_r * max 1 (log₂(d / δ₂))` random bits. -/
theorem matrix_sample_size_reduction {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {n m t d : ℕ}, 1 ≤ t → 1 ≤ d →
        ∀ {sampOut : BitString n → Fin t → BitString m} {δ₁ ε₁ δ₂ ε₂ : ℝ},
          IsMatrixSampler d sampOut δ₁ ε₁ →
          0 < δ₂ → δ₂ < 1 → 0 < ε₂ → ε₂ < 1 → δ₂ ≤ (d : ℝ) * ε₂ →
          ((t : ℝ) / ε₂) ^ α ≤ (d : ℝ) / δ₂ →
          ∃ (n' t' : ℕ) (samp : BitString n' → Fin t' → BitString m),
            1 ≤ t' ∧
            (t' : ℝ) ≤ C_t * ((t : ℝ) ^ α / ε₂ ^ (2 + α)) * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) ∧
            (n' : ℝ) ≤ (n : ℝ) + C_r * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) ∧
            IsMatrixSampler d samp (δ₁ + δ₂) (ε₁ + ε₂) := by
  obtain ⟨Ct0, Cn0, hCt0, hCn0, hell⟩ := matrix_ell_wise_sampler
  refine ⟨2 * Cn0 * (2 / α + 6), 16 * Ct0, by positivity, by positivity, ?_⟩
  intro n m t d ht hd sampOut δ₁ ε₁ δ₂ ε₂ hsampOut hδ₂ hδ₂1 hε₂ hε₂1 hδ₂ε₂ hcond
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1R : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  -- Wrap `sampOut` to `2 ^ k` samples with wrap error `≤ ε₂ / 2`.
  set q : ℕ := ⌈4 * (t : ℝ) / ε₂⌉₊
  set k : ℕ := max 1 (Nat.clog 2 q)
  have hk1 : 1 ≤ k := le_max_left _ _
  have hq_gt4 : (4 : ℝ) < 4 * (t : ℝ) / ε₂ := by
    rw [lt_div_iff₀ hε₂]; nlinarith
  have hq_ge5 : 5 ≤ q := by
    have : (4 : ℝ) < (q : ℝ) := lt_of_lt_of_le hq_gt4 (Nat.le_ceil _)
    have hnat : 4 < q := by exact_mod_cast this
    omega
  have h2k_ge : 4 * (t : ℝ) / ε₂ ≤ (2 : ℝ) ^ k := by
    have h1 : 4 * (t : ℝ) / ε₂ ≤ (q : ℝ) := Nat.le_ceil _
    have h2 : q ≤ 2 ^ k := (Nat.le_pow_clog (by omega) q).trans
      (Nat.pow_le_pow_right (by omega) (le_max_right 1 _))
    exact h1.trans (by exact_mod_cast h2)
  have hk_le : (k : ℝ) ≤ Real.logb 2 ((t : ℝ) / ε₂) + 4 := by
    have hclog_pos : 1 ≤ Nat.clog 2 q := by
      by_contra h0
      have hc0 : Nat.clog 2 q = 0 := by omega
      have hle := Nat.le_pow_clog (by omega : 1 < 2) q
      rw [hc0] at hle; omega
    have hk_eq : k = Nat.clog 2 q := max_eq_right hclog_pos
    have hpred : 2 ^ (k - 1) < q := by
      rw [hk_eq]; exact Nat.pow_pred_clog_lt_self 2 (by omega)
    have h2k_le : (2 : ℝ) ^ k ≤ 16 * ((t : ℝ) / ε₂) := by
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel hk1]
      have hnat : 2 ^ k ≤ 2 * q := by rw [hpow]; omega
      have hq_le : (q : ℝ) ≤ 4 * (t : ℝ) / ε₂ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hreal : (2 : ℝ) ^ k ≤ 2 * (q : ℝ) := by exact_mod_cast hnat
      have hrew : 4 * (t : ℝ) / ε₂ = 4 * ((t : ℝ) / ε₂) := by ring
      linarith only [hreal, hq_le, hq_gt4, hrew]
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Real.logb_mul (by norm_num) (by positivity), show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
    push_cast at hlog; linarith
  have hwrap : IsMatrixSampler d (wrapToPowTwo (Nat.ne_of_gt ht) k sampOut) δ₁ (ε₁ + ε₂ / 2) := by
    refine (wrapToPowTwo_isMatrixSampler (Nat.ne_of_gt ht) k hsampOut).mono le_rfl ?_
    have herr : 2 * (t : ℝ) / (2 : ℝ) ^ k ≤ ε₂ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ hε₂).mp h2k_ge
      linarith
    linarith
  -- Apply `matrix_ell_wise_sampler` with `s = max 2 ((t / ε₂) ^ α)` at `(δ₂ / 2, ε₂ / 2)`.
  set s : ℝ := max 2 (((t : ℝ) / ε₂) ^ α)
  have hs2 : 2 ≤ s := le_max_left _ _
  have hdδ_gt1 : 1 < (d : ℝ) / δ₂ := by rw [one_lt_div hδ₂]; linarith
  have hs_lt : s < (d : ℝ) / (δ₂ / 2) := by
    have hrew : (d : ℝ) / (δ₂ / 2) = 2 * ((d : ℝ) / δ₂) := by ring
    rw [hrew]
    refine max_lt (by linarith) (by linarith)
  obtain ⟨nIn, t', sampIn, ht'1, ht'_le, hnIn_le, hsampIn⟩ :=
    hell hk1 hd (δ := δ₂ / 2) (ε := ε₂ / 2) (s := s)
      (by positivity) (by linarith) (by positivity) (by linarith)
      (by linarith) hs2 hs_lt
  have hcomp : IsMatrixSampler d
      (strongCompose (wrapToPowTwo (Nat.ne_of_gt ht) k sampOut) sampIn)
      (δ₁ + δ₂) (ε₁ + ε₂) := by
    refine (matrix_composition hwrap hsampIn).mono (by linarith) (by linarith)
  have hlog_half_dδ : Real.logb 2 ((d : ℝ) / (δ₂ / 2)) ≤
    2 * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := by
    have hrew : (d : ℝ) / (δ₂ / 2) = 2 * ((d : ℝ) / δ₂) := by ring
    rw [hrew, Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    have h1 : 1 ≤ max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := le_max_left _ _
    have h2 : Real.logb 2 ((d : ℝ) / δ₂) ≤ max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := le_max_right _ _
    linarith
  have htε_gt1 : 1 < (t : ℝ) / ε₂ := by rw [one_lt_div hε₂]; linarith
  have hs_le : s ≤ 2 * ((t : ℝ) / ε₂) ^ α := by
    have h1 : 1 ≤ ((t : ℝ) / ε₂) ^ α := Real.one_le_rpow htε_gt1.le hα.le
    exact max_le (by linarith) (by linarith)
  refine ⟨n + nIn, t', strongCompose (wrapToPowTwo (Nat.ne_of_gt ht) k sampOut) sampIn,
    ht'1, ?_, ?_, hcomp⟩
  · -- Sample bound: `t' ≤ 16 * Ct0 * (t ^ α / ε₂ ^ (2 + α)) * max 1 (log₂(d / δ₂))`.
    have hpow_div : ((t : ℝ) / ε₂) ^ α / (ε₂ / 2) ^ 2 = 4 * ((t : ℝ) ^ α / ε₂ ^ (2 + α)) := by
      rw [Real.div_rpow (by positivity) hε₂.le, Real.rpow_add hε₂, Real.rpow_two]
      field_simp [hε₂.ne', (Real.rpow_pos_of_pos hε₂ α).ne']
      ring
    have hlog_pos : 0 ≤ Real.logb 2 ((d : ℝ) / (δ₂ / 2)) :=
      Real.logb_nonneg (by norm_num) (by linarith [hs2.trans_lt hs_lt])
    calc (t' : ℝ) ≤ Ct0 * (s / (ε₂ / 2) ^ 2) * Real.logb 2 ((d : ℝ) / (δ₂ / 2)) := ht'_le
      _ ≤ Ct0 * ((2 * ((t : ℝ) / ε₂) ^ α) / (ε₂ / 2) ^ 2) *
            (2 * max 1 (Real.logb 2 ((d : ℝ) / δ₂))) := by
          gcongr
      _ = 16 * Ct0 * ((t : ℝ) ^ α / ε₂ ^ (2 + α)) * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := by
          rw [mul_div_assoc, hpow_div]; ring
  · -- Randomness bound: `(k + log₂(2 / ε₂)) / log₂ s ≤ 2 / α + 5`.
    have hlog_s_ge1 : 1 ≤ Real.logb 2 s := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact hs2
    have hlog_s_pos : 0 < Real.logb 2 s := by linarith
    have hlog_s_ge_α : α * Real.logb 2 ((t : ℝ) / ε₂) ≤ Real.logb 2 s := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num)
        (Real.rpow_pos_of_pos (by positivity) α) (le_max_right 2 (((t : ℝ) / ε₂) ^ α))
      rwa [Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at h1
    have hlog_ε₂_le : Real.logb 2 (1 / (ε₂ / 2)) ≤ Real.logb 2 ((t : ℝ) / ε₂) + 1 := by
      rw [show 1 / (ε₂ / 2) = 2 * (1 / ε₂) by ring,
        Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
      have h1 : Real.logb 2 (1 / ε₂) ≤ Real.logb 2 ((t : ℝ) / ε₂) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (div_le_div_of_nonneg_right ht1R hε₂.le)
      linarith
    have hnum_le : ((k : ℝ) + Real.logb 2 (1 / (ε₂ / 2))) / Real.logb 2 s ≤ 2 / α + 5 := by
      rw [div_le_iff₀ hlog_s_pos]
      have h1 : 2 * Real.logb 2 ((t : ℝ) / ε₂) ≤ (2 / α) * Real.logb 2 s := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
      linarith
    have hlog_half_nn : 0 ≤ Real.logb 2 ((d : ℝ) / (δ₂ / 2)) :=
      Real.logb_nonneg (by norm_num) (by linarith [hs2.trans_lt hs_lt])
    have hnIn_bd : (nIn : ℝ) ≤ 2 * Cn0 * (2 / α + 6) * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := by
      have h1 : (((k : ℝ) + Real.logb 2 (1 / (ε₂ / 2))) / Real.logb 2 s) *
            Real.logb 2 ((d : ℝ) / (δ₂ / 2)) + Real.logb 2 ((d : ℝ) / (δ₂ / 2)) ≤
          (2 / α + 6) * Real.logb 2 ((d : ℝ) / (δ₂ / 2)) := by
        have hm1 := mul_le_mul_of_nonneg_right hnum_le hlog_half_nn
        linarith
      calc (nIn : ℝ) ≤ Cn0 * ((((k : ℝ) + Real.logb 2 (1 / (ε₂ / 2))) / Real.logb 2 s) *
              Real.logb 2 ((d : ℝ) / (δ₂ / 2)) + Real.logb 2 ((d : ℝ) / (δ₂ / 2))) := hnIn_le
        _ ≤ Cn0 * ((2 / α + 6) * Real.logb 2 ((d : ℝ) / (δ₂ / 2))) :=
            mul_le_mul_of_nonneg_left h1 hCn0.le
        _ ≤ Cn0 * ((2 / α + 6) * (2 * max 1 (Real.logb 2 ((d : ℝ) / δ₂)))) := by
            gcongr
        _ = 2 * Cn0 * (2 / α + 6) * max 1 (Real.logb 2 ((d : ℝ) / δ₂)) := by ring
    push_cast; linarith

/-! ### Main Theorem 4: Randomness-Optimal Matrix Sampler (`thm:polydSampler`) -/

/-- Auxiliary `rpow` threshold bound: if `0 ≤ x ≤ K * Q ^ p`, `p * α₁ ≤ 1 / 2`, and
`K ^ (2 * α₁) ≤ Q` with `Q ≥ 1`, then `x ^ α₁ ≤ 2 * Q`. -/
private lemma rpow_cond_of_poly_bound {x K Q α₁ : ℝ} {p : ℕ}
    (hx0 : 0 ≤ x) (hK : 0 < K) (hQ1 : 1 ≤ Q) (hα₁ : 0 < α₁)
    (hp : (p : ℝ) * α₁ ≤ 1 / 2) (hbig : K ^ (2 * α₁) ≤ Q) (hfrac : x ≤ K * Q ^ p) :
    x ^ α₁ ≤ 2 * Q := by
  have hQpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  calc x ^ α₁ ≤ (K * Q ^ p) ^ α₁ := Real.rpow_le_rpow hx0 hfrac hα₁.le
    _ = K ^ α₁ * Q ^ ((p : ℝ) * α₁) := by
        rw [Real.mul_rpow hK.le (by positivity), ← Real.rpow_natCast Q p,
          ← Real.rpow_mul hQpos.le]
    _ ≤ K ^ α₁ * Q ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ Q ^ (1 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) := by
        have hsq := Real.rpow_le_rpow (by positivity) hbig (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        rw [← Real.rpow_mul hK.le, show 2 * α₁ * (1 / 2 : ℝ) = α₁ by ring] at hsq
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = Q := by
        rw [← Real.rpow_add hQpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    _ ≤ 2 * Q := by linarith

/-- **Main Theorem 4 (`thm:polydSampler`)**: for every constant `α > 0`, there exist constants
`C_r, C_t > 0` such that for all `m ≥ 1`, `d ≥ 1`, and `0 < δ ≤ ε < 1`, there exists a
`d`-dimensional `(δ, ε)` matrix sampler for domain `BitString m` using
`n ≤ m + C_r * max 1 (log₂(d / δ))` random bits and
`t ≤ C_t * ((d ^ α / ε ^ (2 + α)) * (max 1 (log₂(1 / δ))) ^ (1 + α))` samples. -/
theorem polydSampler {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (((d : ℝ) ^ α / ε ^ (2 + α)) *
              (max 1 (Real.logb 2 (1 / δ))) ^ (1 + α)) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 ((d : ℝ) / δ)) ∧
          IsMatrixSampler d samp δ ε := by
  obtain ⟨Cr1, Ct1, hCr1, hCt1, hours⟩ := ours_based_matrix_sampler (α := 1) zero_lt_one
  set α₁ : ℝ := min (α / 6) (1 / 22)
  have hα₁ : 0 < α₁ := by positivity
  have hα₁_le_α : 6 * α₁ ≤ α := by linarith [min_le_left (α / 6) (1 / 22)]
  have hα₁_le_22 : 22 * α₁ ≤ 1 := by linarith [min_le_right (α / 6) (1 / 22)]
  obtain ⟨Cr2, Ct2, hCr2, hCt2, hred⟩ := matrix_sample_size_reduction hα₁
  set K₁ : ℝ := 64 * Ct1
  have hK₁ : 0 < K₁ := by positivity
  set M : ℝ := max 1 ((8 * K₁) ^ (2 * α₁))
  have hM1 : 1 ≤ M := le_max_left _ _
  set β : ℝ := α / 6
  have hβ : 0 < β := by positivity
  set Ct_big : ℝ := Ct2 * K₁ ^ α₁ * (2 ^ (2 + α₁)) * (4 + 4 / β)
  set Ct_small : ℝ := K₁ * M ^ 10
  refine ⟨2 * Cr1 + 2 * Cr2, max Ct_big Ct_small, by positivity, by positivity, ?_⟩
  intro m d hm hd δ ε hδ hδε hε1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hδ1 : δ < 1 := lt_of_le_of_lt hδε hε1
  set L : ℝ := max 1 (Real.logb 2 (1 / δ))
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL_ge : Real.logb 2 (1 / δ) ≤ L := le_max_right _ _
  obtain ⟨n1, t1, samp1, ht1, ht1_le, hn1_le, hsamp1⟩ :=
    hours hm hd (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith)
  have hL_half : max 1 (Real.logb 2 (1 / (δ / 2))) ≤ 2 * L := by
    rw [show 1 / (δ / 2) = 2 * (1 / δ) by ring,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    exact max_le (by linarith) (by linarith)
  have hLD_half : max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤
      2 * max 1 (Real.logb 2 ((d : ℝ) / δ)) := by
    rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    have h1 : 1 ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) := le_max_left _ _
    have h2 : Real.logb 2 ((d : ℝ) / δ) ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have ht1_bd : (t1 : ℝ) ≤ K₁ * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2 := by
    have hbase : ((d : ℝ) ^ 2 / (ε / 2) ^ 2) * max 1 (Real.logb 2 (1 / (δ / 2))) ≤
        8 * (((d : ℝ) ^ 2 / ε ^ 2) * L) := by
      have h1 : (d : ℝ) ^ 2 / (ε / 2) ^ 2 = 4 * ((d : ℝ) ^ 2 / ε ^ 2) := by ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL_half (show 0 ≤
        4 * ((d : ℝ) ^ 2 / ε ^ 2) by positivity)
      linarith
    have hsq : (((d : ℝ) ^ 2 / (ε / 2) ^ 2) * max 1 (Real.logb 2 (1 / (δ / 2)))) ^ ((1 : ℝ) + 1) ≤
        64 * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2 := by
      have h2eq : ((1 : ℝ) + 1) = ((2 : ℕ) : ℝ) := by norm_num
      rw [h2eq, Real.rpow_natCast]
      calc (((d : ℝ) ^ 2 / (ε / 2) ^ 2) * max 1 (Real.logb 2 (1 / (δ / 2)))) ^ 2
          ≤ (8 * (((d : ℝ) ^ 2 / ε ^ 2) * L)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbase 2
        _ = 64 * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2 := by ring
    calc (t1 : ℝ) ≤ Ct1 * (((d : ℝ) ^ 2 / (ε / 2) ^ 2) *
            max 1 (Real.logb 2 (1 / (δ / 2)))) ^ ((1 : ℝ) + 1) := ht1_le
      _ ≤ Ct1 * (64 * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2) := mul_le_mul_of_nonneg_left hsq hCt1.le
      _ = K₁ * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2 := by dsimp only [K₁]; ring
  have hdδ_gt1 : 1 < (d : ℝ) / δ := by rw [one_lt_div hδ]; linarith
  by_cases hbig : M ≤ (d : ℝ) / δ
  · -- Large `d / δ` regime: apply `matrix_sample_size_reduction`!
    have hcond : ((t1 : ℝ) / (ε / 2)) ^ α₁ ≤ (d : ℝ) / (δ / 2) := by
      have h1ε_le : 1 / ε ≤ (d : ℝ) / δ := by
        rw [div_le_div_iff₀ hε hδ]; nlinarith
      have hd_le : (d : ℝ) ≤ (d : ℝ) / δ := by
        rw [le_div_iff₀ hδ]; nlinarith
      have hL_le : L ≤ 2 * ((d : ℝ) / δ) := by
        refine max_le (by linarith) ?_
        have h1 : Real.logb 2 (1 / δ) ≤ 1 / δ := logb_two_le_id ((one_le_div hδ).mpr hδ1.le)
        have h2 : 1 / δ ≤ (d : ℝ) / δ := div_le_div_of_nonneg_right hd1 hδ.le
        linarith
      have hfrac : (t1 : ℝ) / (ε / 2) ≤ (8 * K₁) * ((d : ℝ) / δ) ^ 11 := by
        have h1 : (t1 : ℝ) / (ε / 2) ≤ 2 * K₁ * (d : ℝ) ^ 4 * (1 / ε) ^ 5 * L ^ 2 := by
          have := div_le_div_of_nonneg_right ht1_bd (show 0 ≤ ε / 2 by positivity)
          refine this.trans_eq ?_; ring
        have h2 : (d : ℝ) ^ 4 ≤ ((d : ℝ) / δ) ^ 4 := pow_le_pow_left₀ (by positivity) hd_le 4
        have h3 : (1 / ε) ^ 5 ≤ ((d : ℝ) / δ) ^ 5 := pow_le_pow_left₀ (by positivity) h1ε_le 5
        have h4 : L ^ 2 ≤ 4 * ((d : ℝ) / δ) ^ 2 := by
          calc L ^ 2 ≤ (2 * ((d : ℝ) / δ)) ^ 2 := pow_le_pow_left₀ (by positivity) hL_le 2
            _ = 4 * ((d : ℝ) / δ) ^ 2 := by ring
        calc (t1 : ℝ) / (ε / 2) ≤ 2 * K₁ * (d : ℝ) ^ 4 * (1 / ε) ^ 5 * L ^ 2 := h1
          _ ≤ 2 * K₁ * ((d : ℝ) / δ) ^ 4 * ((d : ℝ) / δ) ^ 5 * (4 * ((d : ℝ) / δ) ^ 2) := by
              gcongr
          _ = (8 * K₁) * ((d : ℝ) / δ) ^ 11 := by ring
      rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring]
      exact rpow_cond_of_poly_bound (p := 11) (by positivity) (by positivity) hdδ_gt1.le hα₁
        (by push_cast; linarith) ((le_max_right _ _).trans hbig) hfrac
    obtain ⟨n2, t2, samp2, ht2, ht2_le, hn2_le, hsamp2⟩ :=
      hred ht1 hd hsamp1 (δ₂ := δ / 2) (ε₂ := ε / 2)
        (by positivity) (by linarith) (by positivity) (by linarith) (by nlinarith) hcond
    refine ⟨n2, t2, samp2, ht2, ?_, ?_, by simpa [add_halves] using hsamp2⟩
    · -- Sample complexity bound.
      have hlog_d_bd : Real.logb 2 (d : ℝ) ≤ (2 / β) * (d : ℝ) ^ β := logb_two_le_mul_rpow hβ hd1
      have hdβ1 : (1 : ℝ) ≤ (d : ℝ) ^ β := Real.one_le_rpow hd1 hβ.le
      have hLD_bd : max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤ (4 + 4 / β) * (d : ℝ) ^ β * L := by
        have h1 : Real.logb 2 ((d : ℝ) / δ) = Real.logb 2 (d : ℝ) + Real.logb 2 (1 / δ) := by
          rw [show (d : ℝ) / δ = (d : ℝ) * (1 / δ) by ring,
            Real.logb_mul (by positivity) (by positivity)]
        have h2 : max 1 (Real.logb 2 ((d : ℝ) / δ)) ≤ (2 + 2 / β) * (d : ℝ) ^ β * L := by
          rw [h1]
          refine max_le ?_ ?_
          · have h2β : (1 : ℝ) ≤ 2 + 2 / β := by linarith only [show (0 : ℝ) < 2 / β by positivity]
            calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
              _ ≤ (2 + 2 / β) * (d : ℝ) ^ β * L := by gcongr
          · have hL_bd : Real.logb 2 (1 / δ) ≤ 2 * (d : ℝ) ^ β * L := by
              nlinarith only [hL_ge, hdβ1, hL1]
            have hd_bd : Real.logb 2 (d : ℝ) ≤ (2 / β) * (d : ℝ) ^ β * L := by
              nlinarith only [hlog_d_bd, hL1, show 0 ≤ (2 / β) * (d : ℝ) ^ β by positivity]
            linarith only [hL_bd, hd_bd]
        have hmul := mul_le_mul_of_nonneg_left h2 zero_le_two
        exact hLD_half.trans (hmul.trans_eq (by ring))
      have ht1_pow : (t1 : ℝ) ^ α₁ ≤ K₁ ^ α₁ * (d : ℝ) ^ (4 * α₁) *
          (1 / ε) ^ (4 * α₁) * L ^ (2 * α₁) := by
        have hrew : K₁ * ((d : ℝ) ^ 4 / ε ^ 4) * L ^ 2 =
            K₁ * ((d : ℝ) ^ 4 * (1 / ε) ^ 4 * L ^ 2) := by ring
        rw [hrew] at ht1_bd
        calc (t1 : ℝ) ^ α₁ ≤ (K₁ * ((d : ℝ) ^ 4 * (1 / ε) ^ 4 * L ^ 2)) ^ α₁ :=
              Real.rpow_le_rpow (by positivity) ht1_bd hα₁.le
          _ = K₁ ^ α₁ * ((d : ℝ) ^ 4 * (1 / ε) ^ 4 * L ^ 2) ^ α₁ :=
              Real.mul_rpow hK₁.le (by positivity)
          _ = K₁ ^ α₁ * (((d : ℝ) ^ 4) ^ α₁ * ((1 / ε) ^ 4) ^ α₁ * (L ^ 2) ^ α₁) := by
              congr 1
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
          _ = K₁ ^ α₁ * (d : ℝ) ^ (4 * α₁) * (1 / ε) ^ (4 * α₁) * L ^ (2 * α₁) := by
              rw [← Real.rpow_natCast (d : ℝ) 4, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast (1 / ε) 4, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast L 2, ← Real.rpow_mul (by positivity)]
              push_cast; ring
      have hε_half : 1 / (ε / 2) ^ (2 + α₁) = (2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁) := by
        rw [Real.div_rpow hε.le zero_le_two, Real.div_rpow zero_le_one hε.le, Real.one_rpow]
        field_simp [(Real.rpow_pos_of_pos hε (2 + α₁)).ne']
      have hd_comb : (d : ℝ) ^ (4 * α₁) * (d : ℝ) ^ β ≤ (d : ℝ) ^ α := by
        rw [← Real.rpow_add (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hd1 (by dsimp only [β]; linarith only [hα₁_le_α,
          hα₁])
      have hε_comb : (1 / ε) ^ (4 * α₁) * (1 / ε) ^ (2 + α₁) ≤ 1 / ε ^ (2 + α) := by
        rw [← Real.rpow_add (by positivity),
          show (1 : ℝ) / ε ^ (2 + α) = (1 / ε) ^ (2 + α) by
            rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hε).mpr hε1.le)
          (by linarith only [hα₁_le_α, hα₁])
      have hL_comb : L ^ (2 * α₁) * L ≤ L ^ (1 + α) := by
        calc L ^ (2 * α₁) * L = L ^ (2 * α₁) * L ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = L ^ (2 * α₁ + 1) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ L ^ (1 + α) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hα₁_le_α, hα₁])
      have hct : Ct_big ≤ max Ct_big Ct_small := le_max_left _ _
      calc (t2 : ℝ) ≤ Ct2 * ((t1 : ℝ) ^ α₁ / (ε / 2) ^ (2 + α₁)) *
              max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) := ht2_le
        _ = Ct2 * ((t1 : ℝ) ^ α₁ * (1 / (ε / 2) ^ (2 + α₁))) *
              max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) := by ring
        _ ≤ Ct2 * ((K₁ ^ α₁ * (d : ℝ) ^ (4 * α₁) * (1 / ε) ^ (4 * α₁) * L ^ (2 * α₁)) *
              ((2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁))) *
              ((4 + 4 / β) * (d : ℝ) ^ β * L) := by
            rw [← hε_half]; gcongr
        _ = Ct_big * (((d : ℝ) ^ (4 * α₁) * (d : ℝ) ^ β) *
              ((1 / ε) ^ (4 * α₁) * (1 / ε) ^ (2 + α₁)) * (L ^ (2 * α₁) * L)) := by
            dsimp only [Ct_big]; ring
        _ ≤ Ct_big * ((d : ℝ) ^ α * (1 / ε ^ (2 + α)) * L ^ (1 + α)) := by
            gcongr
        _ ≤ max Ct_big Ct_small * (((d : ℝ) ^ α / ε ^ (2 + α)) * L ^ (1 + α)) := by
            rw [show (d : ℝ) ^ α * (1 / ε ^ (2 + α)) = (d : ℝ) ^ α / ε ^ (2 + α) by ring]
            gcongr
    · -- Randomness bound.
      nlinarith only [hn2_le, hn1_le, hLD_half, hCr1, hCr2,
        show (0 : ℝ) ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) by positivity]
  · -- Bounded `d / δ < M` regime: `samp1` already satisfies the target bounds!
    push Not at hbig
    refine ⟨n1, t1, samp1, ht1, ?_, ?_, hsamp1.mono (by linarith) (by linarith)⟩
    · have hd_lt : (d : ℝ) ≤ M := by
        have h1 : (d : ℝ) ≤ (d : ℝ) / δ := by rw [le_div_iff₀ hδ]; nlinarith only [hδ, hδ1, hd1]
        linarith only [h1, hbig]
      have h1ε_lt : 1 / ε ≤ M := by
        have h1 : 1 / ε ≤ (d : ℝ) / δ := by
          rw [div_le_div_iff₀ hε hδ]; nlinarith only [hδε, hd1, hε]
        linarith only [h1, hbig]
      have hL_lt : L ≤ M := by
        refine max_le hM1 ?_
        have h1 : Real.logb 2 (1 / δ) ≤ 1 / δ := logb_two_le_id ((one_le_div hδ).mpr hδ1.le)
        have h2 : 1 / δ ≤ (d : ℝ) / δ := div_le_div_of_nonneg_right hd1 hδ.le
        linarith
      have ht1_const : (t1 : ℝ) ≤ Ct_small := by
        have h1 : (d : ℝ) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by positivity) hd_lt 4
        have h2 : (1 / ε) ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (by positivity) h1ε_lt 4
        have h3 : L ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by positivity) hL_lt 2
        calc (t1 : ℝ) ≤ K₁ * ((d : ℝ) ^ 4 * (1 / ε) ^ 4) * L ^ 2 := by
              refine ht1_bd.trans_eq ?_; ring
          _ ≤ K₁ * (M ^ 4 * M ^ 4) * M ^ 2 := by gcongr
          _ = Ct_small := by dsimp only [Ct_small]; ring
      have htarget_ge1 : 1 ≤ ((d : ℝ) ^ α / ε ^ (2 + α)) * L ^ (1 + α) := by
        have h1 : 1 ≤ (d : ℝ) ^ α := Real.one_le_rpow hd1 hα.le
        have h2 : 1 ≤ 1 / ε ^ (2 + α) := by
          rw [show (1 : ℝ) / ε ^ (2 + α) = (1 / ε) ^ (2 + α) by
            rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]]
          exact Real.one_le_rpow ((one_le_div hε).mpr hε1.le) (by positivity)
        have h3 : 1 ≤ L ^ (1 + α) := Real.one_le_rpow hL1 (by positivity)
        rw [show (d : ℝ) ^ α / ε ^ (2 + α) = (d : ℝ) ^ α * (1 / ε ^ (2 + α)) by ring]
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ (d : ℝ) ^ α * (1 / ε ^ (2 + α)) * L ^ (1 + α) := by gcongr
      have hct : Ct_small ≤ max Ct_big Ct_small := le_max_right _ _
      have hcs_pos : 0 < Ct_small := by positivity
      nlinarith only [ht1_const, htarget_ge1, hct, hcs_pos]
    · nlinarith only [hn1_le, hLD_half, hCr1, hCr2, show (0 : ℝ) ≤
      max 1 (Real.logb 2 ((d : ℝ) / δ)) by positivity]

/-! ### Iterated Composition (`lem:induction_lemma`, `lem:sampler_without_replacement`) -/

/-- Basic parameter inequalities shared by the iterated matrix-sampler constructions. -/
private lemma matrix_param_bounds {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ ≤ ε) (hε1 : ε < 1) :
    (1 : ℝ) ≤ (d : ℝ) ∧ 0 < ε ∧ δ < 1 ∧
      1 ≤ Real.logb 2 (Real.logb 2 (d : ℝ) + 2) ∧
      1 ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) ∧
      Real.logb 2 ((d : ℝ) / δ) ≤ max 1 (Real.logb 2 ((d : ℝ) / δ)) :=
  ⟨by exact_mod_cast hd, lt_of_lt_of_le hδ hδε, lt_of_le_of_lt hδε hε1,
    logb_two_double_log_ge_one hd, le_max_left _ _, le_max_right _ _⟩

/-- **Iterated Composition (`lem:induction_lemma`)**: there exist universal constants `C_r, C_t > 0`
such that for all `m ≥ 1`, `d ≥ 1`, and `0 < δ ≤ ε < 1`, there exists a `d`-dimensional `(δ, ε)`
matrix sampler for domain `BitString m` using
`n ≤ m + C_r * max 1 (log₂(d / δ)) * log₂(log₂ d + 2)` random bits and
`t ≤ C_t * (log₂(log₂ d + 2) / ε) ^ 5 * (max 1 (log₂(d / δ))) ^ 2` samples. -/
theorem induction_lemma :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * (Real.logb 2 (Real.logb 2 (d : ℝ) + 2) / ε) ^ 5 *
              (max 1 (Real.logb 2 ((d : ℝ) / δ))) ^ 2 ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 ((d : ℝ) / δ)) *
              Real.logb 2 (Real.logb 2 (d : ℝ) + 2) ∧
          IsMatrixSampler d samp δ ε := by
  obtain ⟨Cr1, Ct1, hCr1, hCt1, hours⟩ := ours_based_matrix_sampler (α := 1 / 2) (by norm_num)
  obtain ⟨Cr4, Ct4, hCr4, hCt4, hred⟩ := matrix_sample_size_reduction (α := 1 / 16) (by norm_num)
  obtain ⟨Crp, Ctp, hCrp, hCtp, hpoly⟩ := polydSampler (α := 1 / 2) (by norm_num)
  set C_ind : ℝ := max 1 (max Ct1 ((2 * Ct4) ^ 2))
  have hC_ind1 : 1 ≤ C_ind := le_max_left _ _
  have hC_ind_Ct1 : Ct1 ≤ C_ind := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ind_Ct4 : (2 * Ct4) ^ 2 ≤ C_ind := (le_max_right _ _).trans (le_max_right _ _)
  set C_step : ℝ := max (2 * Cr1) (2 * Cr4)
  have hC_step : 0 < C_step := by positivity
  set D₀ : ℕ := max 16 ⌈C_ind⌉₊
  have hD₀_16 : 16 ≤ D₀ := le_max_left _ _
  have hD₀_C : C_ind ≤ (D₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 _)
  refine ⟨max (4 * C_step) Crp, max (4096 * C_ind) (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ)),
    by positivity, by positivity, ?_⟩
  intro m d hm hd δ ε hδ hδε hε1
  set LL : ℝ := Real.logb 2 (Real.logb 2 (d : ℝ) + 2)
  set LD : ℝ := max 1 (Real.logb 2 ((d : ℝ) / δ))
  obtain ⟨hd1, hε, hδ1, hLL1, hLD1, hLD_ge⟩ := matrix_param_bounds hd hδ hδε hε1
  by_cases hd_small : d ≤ D₀
  · -- Small dimension `d ≤ D₀`: `polydSampler (α = 1/2)` already meets the target bounds!
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ := hpoly hm hd hδ hδε hε1
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · have hd_rpow : (d : ℝ) ^ (1 / 2 : ℝ) ≤ (D₀ : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hd_small) (by norm_num)
      have h1ε_gt1 : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1.le
      have hε_pow : 1 / ε ^ (2 + (1 / 2 : ℝ)) ≤ (LL / ε) ^ 5 := by
        have h1 : 1 / ε ^ (2 + (1 / 2 : ℝ)) = (1 / ε) ^ (2 + (1 / 2 : ℝ)) := by
          rw [Real.div_rpow zero_le_one hε.le, Real.one_rpow]
        rw [h1]
        have h2 : (1 / ε) ^ (2 + (1 / 2 : ℝ)) ≤ (1 / ε) ^ ((5 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1ε_gt1 (by norm_num)
        rw [Real.rpow_natCast] at h2
        have h3 : (1 / ε) ^ 5 ≤ (LL / ε) ^ 5 :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hLL1 hε.le) 5
        exact h2.trans h3
      have hL_le_LD : max 1 (Real.logb 2 (1 / δ)) ≤ LD := by
        refine max_le hLD1 ?_
        exact (Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (div_le_div_of_nonneg_right hd1 hδ.le)).trans hLD_ge
      have hL_pow : (max 1 (Real.logb 2 (1 / δ))) ^ (1 + (1 / 2 : ℝ)) ≤ LD ^ 2 := by
        have h1 : (max 1 (Real.logb 2 (1 / δ))) ^ (1 + (1 / 2 : ℝ)) ≤ LD ^ (1 + (1 / 2 : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hL_le_LD (by positivity)
        have h2 : LD ^ (1 + (1 / 2 : ℝ)) ≤ LD ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hLD1 (by norm_num)
        rw [Real.rpow_natCast] at h2
        exact h1.trans h2
      have hmax := le_max_right (4096 * C_ind) (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ))
      calc (t : ℝ) ≤ Ctp * (((d : ℝ) ^ (1 / 2 : ℝ) * (1 / ε ^ (2 + (1 / 2 : ℝ)))) *
              (max 1 (Real.logb 2 (1 / δ))) ^ (1 + (1 / 2 : ℝ))) := by
            refine ht_le.trans_eq ?_; ring
        _ ≤ Ctp * (((D₀ : ℝ) ^ (1 / 2 : ℝ) * (LL / ε) ^ 5) * LD ^ 2) := by gcongr
        _ = (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ)) * (LL / ε) ^ 5 * LD ^ 2 := by ring
        _ ≤ max (4096 * C_ind) (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ)) * (LL / ε) ^ 5 * LD ^ 2 := by
            gcongr
    · have hmax := le_max_right (4 * C_step) Crp
      have h1 : Crp * LD ≤ Crp * LD * LL := by nlinarith [show 0 ≤ Crp * LD by positivity]
      have h2 : Crp * LD * LL ≤ max (4 * C_step) Crp * LD * LL := by gcongr
      linarith
  · -- Large dimension `d > D₀ ≥ 16`: run `r`-step induction!
    push Not at hd_small
    have hd16 : 16 ≤ d := by omega
    have hd_ge_C : C_ind ≤ (d : ℝ) := hD₀_C.trans (by exact_mod_cast hd_small.le)
    have hlog_d_ge4 : 4 ≤ Real.logb 2 (d : ℝ) := by
      have : (2 : ℝ) ^ (4 : ℕ) ≤ (d : ℝ) := by norm_num; exact_mod_cast hd16
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) this
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    set r : ℕ := ⌈LL⌉₊ + 2
    have hr3 : 3 ≤ r := by
      have : 1 ≤ ⌈LL⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        have := Nat.le_ceil LL
        rw [h0] at this; norm_num at this; linarith)
      omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr_le_4LL : (r : ℝ) ≤ 4 * LL := by
      have hceil : (⌈LL⌉₊ : ℝ) ≤ LL + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      push_cast [r]; linarith
    have hr_le_d : (r : ℝ) ≤ (d : ℝ) := by
      have hlog_d_le : Real.logb 2 (d : ℝ) ≤ (d : ℝ) / 2 :=
        logb_two_le_half_of_ge_four (by exact_mod_cast (by omega : 4 ≤ d))
      have hLL_le : LL ≤ Real.logb 2 (d : ℝ) := by
        dsimp only [LL]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      have hceil : (⌈LL⌉₊ : ℝ) ≤ LL + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      have hd16R : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
      push_cast [r]; linarith
    have hlog_dδ_ge4 : 4 ≤ Real.logb 2 ((d : ℝ) / δ) := by
      have hd_le : (d : ℝ) ≤ (d : ℝ) / δ := by rw [le_div_iff₀ hδ]; nlinarith
      exact hlog_d_ge4.trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) hd_le)
    have hLD_eq : LD = Real.logb 2 ((d : ℝ) / δ) := max_eq_right (by linarith)
    have hLD_r : max 1 (Real.logb 2 ((d : ℝ) / (δ / (r : ℝ)))) ≤ 2 * LD := by
      have hrew : (d : ℝ) / (δ / (r : ℝ)) = (r : ℝ) * ((d : ℝ) / δ) := by field_simp [hδ.ne']
      rw [hrew, Real.logb_mul hr_pos.ne' (by positivity)]
      have hlog_r_le : Real.logb 2 (r : ℝ) ≤ LD := by
        rw [hLD_eq]
        have h1 : (r : ℝ) ≤ (d : ℝ) / δ := hr_le_d.trans (by rw [le_div_iff₀ hδ]; nlinarith)
        exact Real.logb_le_logb_of_le (by norm_num) hr_pos h1
      exact max_le (by linarith) (by linarith)
    -- Induction invariant for `j = 0, 1, ..., r - 1` (representing `i = j + 1 ∈ {1, ..., r}`).
    have hind : ∀ j : ℕ, j < r →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_ind * (d : ℝ) ^ (4 / (2 : ℝ) ^ j) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 ∧
          (n : ℝ) ≤ (m : ℝ) + ((j + 1 : ℕ) : ℝ) * C_step * LD ∧
          IsMatrixSampler d samp (((j + 1 : ℕ) : ℝ) * (δ / (r : ℝ)))
            (((j + 1 : ℕ) : ℝ) * (ε / (r : ℝ))) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hεr_lt1 : ε / (r : ℝ) < 1 := by
          rw [div_lt_one hr_pos]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          linarith only [hε1, hr1]
        obtain ⟨n1, t1, samp1, ht1, ht1_le, hn1_le, hsamp1⟩ :=
          hours hm hd (δ := δ / (r : ℝ)) (ε := ε / (r : ℝ))
            (by positivity) (div_le_div_of_nonneg_right hδε hr_pos.le) hεr_lt1
        refine ⟨n1, t1, samp1, ht1, ?_, ?_, by simpa using hsamp1⟩
        · have hlog_rδ_le : max 1 (Real.logb 2 (1 / (δ / (r : ℝ)))) ≤ LD := by
            have hrew : 1 / (δ / (r : ℝ)) = (r : ℝ) / δ := by field_simp [hδ.ne']
            rw [hrew]
            refine max_le hLD1 ?_
            rw [hLD_eq]
            exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
              (div_le_div_of_nonneg_right hr_le_d hδ.le)
          have hbase_le :
              (((d : ℝ) ^ 2 / (ε / (r : ℝ)) ^ 2) * max 1 (Real.logb 2 (1 / (δ / (r : ℝ))))) ^
                  (1 + (1 / 2 : ℝ)) ≤
                (d : ℝ) ^ (4 / (2 : ℝ) ^ (0 : ℕ)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 := by
            have hrew : (d : ℝ) ^ 2 / (ε / (r : ℝ)) ^ 2 = (d : ℝ) ^ 2 * ((r : ℝ) / ε) ^ 2 := by
              field_simp [hε.ne', hr_pos.ne']
            rw [hrew]
            calc ((d : ℝ) ^ 2 * ((r : ℝ) / ε) ^ 2 * max 1 (Real.logb 2 (1 / (δ / (r : ℝ))))) ^
                    (1 + (1 / 2 : ℝ))
                ≤ ((d : ℝ) ^ 2 * ((r : ℝ) / ε) ^ 2 * LD) ^ (1 + (1 / 2 : ℝ)) := by gcongr
              _ = ((d : ℝ) ^ 2) ^ (3 / 2 : ℝ) * (((r : ℝ) / ε) ^ 2) ^ (3 / 2 : ℝ) *
                    LD ^ (3 / 2 : ℝ) := by
                  rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
                    Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity)]
              _ = (d : ℝ) ^ (3 : ℝ) * ((r : ℝ) / ε) ^ (3 : ℝ) * LD ^ (3 / 2 : ℝ) := by
                  rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_mul (by positivity),
                    ← Real.rpow_natCast ((r : ℝ) / ε) 2, ← Real.rpow_mul (by positivity)]
                  push_cast; norm_num
              _ ≤ (d : ℝ) ^ (4 : ℝ) * ((r : ℝ) / ε) ^ ((5 : ℕ) : ℝ) * LD ^ ((2 : ℕ) : ℝ) := by
                  have hrε1 : 1 ≤ (r : ℝ) / ε := by
                    rw [one_le_div hε]
                    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
                    linarith
                  refine mul_le_mul (mul_le_mul ?_ ?_ (by positivity) (by positivity)) ?_
                    (by positivity) (by positivity)
                  · exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
                  · exact Real.rpow_le_rpow_of_exponent_le hrε1 (by norm_num)
                  · exact Real.rpow_le_rpow_of_exponent_le hLD1 (by norm_num)
              _ = (d : ℝ) ^ (4 / (2 : ℝ) ^ (0 : ℕ)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 := by
                  rw [Real.rpow_natCast, Real.rpow_natCast]; norm_num
          calc (t1 : ℝ) ≤ Ct1 * (((d : ℝ) ^ 2 / (ε / (r : ℝ)) ^ 2) *
                  max 1 (Real.logb 2 (1 / (δ / (r : ℝ))))) ^ (1 + (1 / 2 : ℝ)) := ht1_le
            _ ≤ C_ind * ((d : ℝ) ^ (4 / (2 : ℝ) ^ (0 : ℕ)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2) := by
                gcongr
            _ = C_ind * (d : ℝ) ^ (4 / (2 : ℝ) ^ (0 : ℕ)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 := by ring
        · have hC1 : 2 * Cr1 ≤ C_step := le_max_left _ _
          have h1 : Cr1 * max 1 (Real.logb 2 ((d : ℝ) / (δ / (r : ℝ)))) ≤ Cr1 * (2 * LD) :=
            mul_le_mul_of_nonneg_left hLD_r hCr1.le
          push_cast; nlinarith
      | succ j ih =>
        intro hj_lt
        obtain ⟨nj, tj, sampj, htj1, htj_le, hnj_le, hsampj⟩ := ih (by omega)
        set e : ℝ := 4 / (2 : ℝ) ^ j
        have he_nn : 0 ≤ e := by positivity
        have he_le4 : e ≤ 4 := by
          dsimp only [e]
          exact div_le_self (by norm_num) (one_le_pow₀ one_le_two)
        have hcond : ((tj : ℝ) / (ε / (r : ℝ))) ^ (1 / 16 : ℝ) ≤ (d : ℝ) / (δ / (r : ℝ)) := by
          set Q : ℝ := (r : ℝ) * (d : ℝ) / δ
          have hQ_eq : (d : ℝ) / (δ / (r : ℝ)) = Q := by dsimp only [Q]; field_simp [hδ.ne']
          rw [hQ_eq]
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
          have hd_le_Q : (d : ℝ) ≤ Q := by
            dsimp only [Q]; rw [le_div_iff₀ hδ]; nlinarith only [hr1, hd1, hδ, hδ1]
          have hQ1 : 1 ≤ Q := hd1.trans hd_le_Q
          have hrε_le_Q : (r : ℝ) / ε ≤ Q := by
            dsimp only [Q]; rw [div_le_div_iff₀ hε hδ]
            have h1 : δ ≤ (d : ℝ) * ε := by nlinarith only [hd1, hδε, hε]
            nlinarith only [h1, hr_pos]
          have hLD_le_Q : LD ≤ Q := by
            rw [hLD_eq]
            have h1 : Real.logb 2 ((d : ℝ) / δ) ≤ (d : ℝ) / δ :=
              logb_two_le_id (by rw [one_le_div hδ]; linarith only [hd1, hδ1])
            have h2 : (d : ℝ) / δ ≤ Q := by
              dsimp only [Q]; rw [div_le_div_iff₀ hδ hδ]
              have hdδ : 0 ≤ (d : ℝ) * δ := by positivity
              nlinarith only [hr1, hdδ]
            exact h1.trans h2
          have hde_le : (d : ℝ) ^ e ≤ Q ^ 4 := by
            calc (d : ℝ) ^ e ≤ (d : ℝ) ^ ((4 : ℕ) : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num; exact he_le4)
              _ = (d : ℝ) ^ 4 := Real.rpow_natCast _ _
              _ ≤ Q ^ 4 := pow_le_pow_left₀ (by positivity) hd_le_Q 4
          have hfrac : (tj : ℝ) / (ε / (r : ℝ)) ≤ Q ^ 16 := by
            have h1 : (tj : ℝ) / (ε / (r : ℝ)) ≤
              C_ind * (d : ℝ) ^ e * ((r : ℝ) / ε) ^ 6 * LD ^ 2 := by
              have := div_le_div_of_nonneg_right htj_le (show 0 ≤ ε / (r : ℝ) by positivity)
              refine this.trans_eq ?_; field_simp [hε.ne', hr_pos.ne']
            have hC_le_Q : C_ind ≤ Q := hd_ge_C.trans hd_le_Q
            have h2 : ((r : ℝ) / ε) ^ 6 ≤ Q ^ 6 := pow_le_pow_left₀ (by positivity) hrε_le_Q 6
            have h3 : LD ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) hLD_le_Q 2
            have h13 : Q ^ 13 ≤ Q ^ 16 := pow_le_pow_right₀ hQ1 (by omega)
            calc (tj : ℝ) / (ε / (r : ℝ)) ≤ C_ind * (d : ℝ) ^ e * ((r : ℝ) / ε) ^ 6 * LD ^ 2 := h1
              _ ≤ Q * Q ^ 4 * Q ^ 6 * Q ^ 2 := by gcongr
              _ = Q ^ 13 := by ring
              _ ≤ Q ^ 16 := h13
          calc ((tj : ℝ) / (ε / (r : ℝ))) ^ (1 / 16 : ℝ)
              ≤ (Q ^ (16 : ℕ)) ^ (1 / 16 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hfrac (by norm_num)
            _ = Q := by
                rw [← Real.rpow_natCast Q 16, ← Real.rpow_mul (by positivity)]
                norm_num
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        have hδr_lt1 : δ / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith only [hδ1, hr1])
        have hεr_lt1 : ε / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith only [hε1, hr1])
        have hδr_le : δ / (r : ℝ) ≤ (d : ℝ) * (ε / (r : ℝ)) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by nlinarith only [hδε, hd1, hε]) hr_pos.le
        obtain ⟨n', t', samp', ht'1, ht'_le, hn'_le, hsamp'⟩ :=
          hred htj1 hd hsampj (δ₂ := δ / (r : ℝ)) (ε₂ := ε / (r : ℝ))
            (by positivity) hδr_lt1 (by positivity) hεr_lt1 hδr_le hcond
        refine ⟨n', t', samp', ht'1, ?_, ?_, ?_⟩
        · -- Sample bound: `t' ≤ C_ind * d ^ (e / 2) * (r / ε) ^ 5 * LD ^ 2`.
          have htj_pow : (tj : ℝ) ^ (1 / 16 : ℝ) ≤
              C_ind ^ (1 / 16 : ℝ) * (d : ℝ) ^ (e / 16) * ((r : ℝ) / ε) ^ (5 / 16 : ℝ) *
                LD ^ (2 / 16 : ℝ) := by
            calc (tj : ℝ) ^ (1 / 16 : ℝ)
                ≤ (C_ind * (d : ℝ) ^ e * ((r : ℝ) / ε) ^ 5 * LD ^ 2) ^ (1 / 16 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) htj_le (by norm_num)
              _ = C_ind ^ (1 / 16 : ℝ) * ((d : ℝ) ^ e) ^ (1 / 16 : ℝ) *
                    (((r : ℝ) / ε) ^ 5) ^ (1 / 16 : ℝ) * (LD ^ 2) ^ (1 / 16 : ℝ) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow (by positivity) (by positivity)]
              _ = C_ind ^ (1 / 16 : ℝ) * (d : ℝ) ^ (e / 16) * ((r : ℝ) / ε) ^ (5 / 16 : ℝ) *
                    LD ^ (2 / 16 : ℝ) := by
                  rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((r : ℝ) / ε) 5,
                    ← Real.rpow_mul (by positivity), ← Real.rpow_natCast LD 2,
                    ← Real.rpow_mul (by positivity), show e * (1 / 16 : ℝ) = e / 16 by ring]
                  norm_num
          have hC_step_bd : 2 * Ct4 * C_ind ^ (1 / 16 : ℝ) ≤ C_ind := by
            have h1 : C_ind ^ (1 / 16 : ℝ) ≤ C_ind ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hC_ind1 (by norm_num)
            have h2 : 2 * Ct4 ≤ C_ind ^ (1 / 2 : ℝ) := by
              have := Real.rpow_le_rpow (by positivity) hC_ind_Ct4 (show (0 : ℝ) ≤
                1 / 2 by norm_num)
              rw [← Real.rpow_natCast (2 * Ct4) 2, ← Real.rpow_mul (by positivity)] at this
              norm_num at this; exact this
            calc 2 * Ct4 * C_ind ^ (1 / 16 : ℝ)
                ≤ C_ind ^ (1 / 2 : ℝ) * C_ind ^ (1 / 2 : ℝ) :=
                  mul_le_mul h2 h1 (by positivity) (by positivity)
              _ = C_ind := by
                  rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
                    Real.rpow_one]
          have hd_pow_le : (d : ℝ) ^ (e / 16) ≤ (d : ℝ) ^ (4 / (2 : ℝ) ^ (j + 1)) := by
            refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
            dsimp only [e]; rw [pow_succ, div_div]
            have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h2j]
          have hrε1 : 1 ≤ (r : ℝ) / ε := by
            rw [one_le_div hε]; linarith only [hr1, hε1]
          have hε_pow_le :
              ((r : ℝ) / ε) ^ (5 / 16 : ℝ) * (1 / (ε / (r : ℝ)) ^ (2 + (1 / 16 : ℝ))) ≤
                ((r : ℝ) / ε) ^ 5 := by
            have hrew : 1 / (ε / (r : ℝ)) ^ (2 + (1 / 16 : ℝ)) =
                ((r : ℝ) / ε) ^ (2 + (1 / 16 : ℝ)) := by
              rw [Real.div_rpow hε.le hr_pos.le, Real.div_rpow hr_pos.le hε.le, one_div_div]
            rw [hrew, ← Real.rpow_add (by positivity)]
            have h1 := Real.rpow_le_rpow_of_exponent_le hrε1
              (show (5 / 16 : ℝ) + (2 + 1 / 16) ≤ ((5 : ℕ) : ℝ) by norm_num)
            rwa [Real.rpow_natCast] at h1
          have hLD_pow_le : LD ^ (2 / 16 : ℝ) * LD ≤ LD ^ 2 := by
            calc LD ^ (2 / 16 : ℝ) * LD = LD ^ (2 / 16 : ℝ) * LD ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = LD ^ ((2 / 16 : ℝ) + 1) := (Real.rpow_add (by positivity) _ _).symm
              _ ≤ LD ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hLD1 (by norm_num)
              _ = LD ^ 2 := Real.rpow_natCast _ _
          calc (t' : ℝ) ≤
            Ct4 * ((tj : ℝ) ^ (1 / 16 : ℝ) * (1 / (ε / (r : ℝ)) ^ (2 + (1 / 16 : ℝ)))) *
                  max 1 (Real.logb 2 ((d : ℝ) / (δ / (r : ℝ)))) := by
                refine ht'_le.trans_eq ?_; ring
            _ ≤ Ct4 * ((C_ind ^ (1 / 16 : ℝ) * (d : ℝ) ^ (e / 16) *
                  ((r : ℝ) / ε) ^ (5 / 16 : ℝ) * LD ^ (2 / 16 : ℝ)) *
                  (1 / (ε / (r : ℝ)) ^ (2 + (1 / 16 : ℝ)))) * (2 * LD) := by
                gcongr
            _ = (2 * Ct4 * C_ind ^ (1 / 16 : ℝ)) * (d : ℝ) ^ (e / 16) *
                  (((r : ℝ) / ε) ^ (5 / 16 : ℝ) * (1 / (ε / (r : ℝ)) ^ (2 + (1 / 16 : ℝ)))) *
                  (LD ^ (2 / 16 : ℝ) * LD) := by ring
            _ ≤ C_ind * (d : ℝ) ^ (4 / (2 : ℝ) ^ (j + 1)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 := by
                gcongr
        · -- Randomness bound.
          have hC4 : 2 * Cr4 ≤ C_step := le_max_right _ _
          have h1 : Cr4 * max 1 (Real.logb 2 ((d : ℝ) / (δ / (r : ℝ)))) ≤ Cr4 * (2 * LD) :=
            mul_le_mul_of_nonneg_left hLD_r hCr4.le
          have hLD0 : 0 ≤ LD := by positivity
          push_cast at hnj_le ⊢; nlinarith only [hn'_le, hnj_le, h1, hC4, hLD0]
        · -- Sampler error `(j + 2) * (δ / r), (j + 2) * (ε / r)`.
          refine hsamp'.mono ?_ ?_ <;> (push_cast; ring_nf; exact le_rfl)
    -- Instantiate induction at `j = r - 1`!
    obtain ⟨n, t, samp, ht1, ht_le, hn_le, hsamp⟩ := hind (r - 1) (by omega)
    have hrm1 : r - 1 + 1 = r := by omega
    rw [hrm1] at hn_le hsamp
    have hδ_eq : (r : ℝ) * (δ / (r : ℝ)) = δ := mul_div_cancel₀ δ hr_pos.ne'
    have hε_eq : (r : ℝ) * (ε / (r : ℝ)) = ε := mul_div_cancel₀ ε hr_pos.ne'
    rw [hδ_eq, hε_eq] at hsamp
    refine ⟨n, t, samp, ht1, ?_, ?_, hsamp⟩
    · -- `d ^ (4 / 2 ^ (r - 1)) ≤ 4` and `(r / ε) ^ 5 ≤ 1024 * (LL / ε) ^ 5`.
      have h2r : 2 * Real.logb 2 (d : ℝ) ≤ (2 : ℝ) ^ (r - 1) := by
        have hr_sub : r - 1 = ⌈LL⌉₊ + 1 := by omega
        rw [hr_sub, pow_succ]
        have h1 : Real.logb 2 (d : ℝ) + 2 ≤ (2 : ℝ) ^ ⌈LL⌉₊ := by
          have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤
            2) (Nat.le_ceil LL)
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
            Real.rpow_natCast] at hrpow
        linarith only [h1, hlog_d_ge4]
      have hd_pow4 : (d : ℝ) ^ (4 / (2 : ℝ) ^ (r - 1)) ≤ 4 := by
        have hexp : 4 / (2 : ℝ) ^ (r - 1) ≤ 2 / Real.logb 2 (d : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith only [hlog_d_ge4])]; linarith only [h2r]
        calc (d : ℝ) ^ (4 / (2 : ℝ) ^ (r - 1))
            ≤ (d : ℝ) ^ (2 / Real.logb 2 (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hd1 hexp
          _ = ((2 : ℝ) ^ Real.logb 2 (d : ℝ)) ^ (2 / Real.logb 2 (d : ℝ)) := by
              rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
          _ = (2 : ℝ) ^ (2 : ℝ) := by
              rw [← Real.rpow_mul zero_le_two]
              congr 1; field_simp [(by linarith only [hlog_d_ge4] : Real.logb 2 (d : ℝ) ≠ 0)]
          _ = 4 := by norm_num
      have hrε_pow : ((r : ℝ) / ε) ^ 5 ≤ 1024 * (LL / ε) ^ 5 := by
        calc ((r : ℝ) / ε) ^ 5 ≤ (4 * (LL / ε)) ^ 5 := by
              refine pow_le_pow_left₀ (by positivity) ?_ 5
              rw [show 4 * (LL / ε) = (4 * LL) / ε by ring]
              exact div_le_div_of_nonneg_right hr_le_4LL hε.le
          _ = 1024 * (LL / ε) ^ 5 := by ring
      have hmax := le_max_left (4096 * C_ind) (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ))
      calc (t : ℝ) ≤ C_ind * (d : ℝ) ^ (4 / (2 : ℝ) ^ (r - 1)) * ((r : ℝ) / ε) ^ 5 * LD ^ 2 := ht_le
        _ ≤ C_ind * 4 * (1024 * (LL / ε) ^ 5) * LD ^ 2 := by gcongr
        _ = (4096 * C_ind) * (LL / ε) ^ 5 * LD ^ 2 := by ring
        _ ≤ max (4096 * C_ind) (Ctp * (D₀ : ℝ) ^ (1 / 2 : ℝ)) * (LL / ε) ^ 5 * LD ^ 2 := by gcongr
    · have hmax := le_max_left (4 * C_step) Crp
      have h1 : (r : ℝ) * C_step * LD ≤ 4 * C_step * LD * LL := by
        have := mul_le_mul_of_nonneg_right hr_le_4LL (show 0 ≤ C_step * LD by positivity)
        linarith only [this]
      have h2 : 4 * C_step * LD * LL ≤ max (4 * C_step) Crp * LD * LL := by gcongr
      linarith only [hn_le, h1, h2]

/-- **Near-Optimal Matrix Sampler via Iterated Composition (`lem:sampler_without_replacement`)**:
for every constant `α > 0`, there exist constants `C_r, C_t > 0` such that for all `m ≥ 1`,
`d ≥ 1`, and `0 < δ ≤ ε < 1`, there exists a `d`-dimensional `(δ, ε)` matrix sampler for domain
`BitString m` using `n ≤ m + C_r * max 1 (log₂(d / δ)) * log₂(log₂ d + 2)` random bits and
`t ≤ C_t * ((1 / ε²) * max 1 (log₂(d / δ))) ^ (1 + α)` samples. -/
theorem sampler_without_replacement {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * ((1 / ε ^ 2) * max 1 (Real.logb 2 ((d : ℝ) / δ))) ^ (1 + α) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * max 1 (Real.logb 2 ((d : ℝ) / δ)) *
              Real.logb 2 (Real.logb 2 (d : ℝ) + 2) ∧
          IsMatrixSampler d samp δ ε := by
  obtain ⟨Cr1, Ct1, hCr1, hCt1, hind⟩ := induction_lemma
  set α₁ : ℝ := min (α / 7) (1 / 26)
  have hα₁ : 0 < α₁ := by positivity
  have h7α₁ : 7 * α₁ ≤ α := by linarith [min_le_left (α / 7) (1 / 26)]
  have h26α₁ : 26 * α₁ ≤ 1 := by linarith [min_le_right (α / 7) (1 / 26)]
  obtain ⟨Cr2, Ct2, hCr2, hCt2, hred⟩ := matrix_sample_size_reduction hα₁
  set K₁ : ℝ := 31104 * Ct1
  have hK₁ : 0 < K₁ := by positivity
  set M : ℝ := max 1 ((2 * K₁) ^ (2 * α₁))
  have hM1 : 1 ≤ M := le_max_left _ _
  set Ct_big : ℝ := 2 * Ct2 * K₁ ^ α₁ * (2 : ℝ) ^ (2 + α₁)
  set Ct_small : ℝ := K₁ * M ^ 12
  refine ⟨2 * Cr1 + 2 * Cr2, max Ct_big Ct_small, by positivity, by positivity, ?_⟩
  intro m d hm hd δ ε hδ hδε hε1
  set LL : ℝ := Real.logb 2 (Real.logb 2 (d : ℝ) + 2)
  set LD : ℝ := max 1 (Real.logb 2 ((d : ℝ) / δ))
  obtain ⟨hd1, hε, hδ1, hLL1, hLD1, hLD_ge⟩ := matrix_param_bounds hd hδ hδε hε1
  have hLD_half : max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤ 2 * LD := by
    rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    exact max_le (by linarith) (by linarith)
  have hLL_le_3LD : LL ≤ 3 * LD := by
    have hlog_d_le : Real.logb 2 (d : ℝ) ≤ LD :=
      (Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by rw [le_div_iff₀ hδ]; nlinarith)).trans hLD_ge
    have h1 : Real.logb 2 (d : ℝ) + 2 ≤ 3 * LD := by linarith
    have hlog_d_nn : 0 ≤ Real.logb 2 (d : ℝ) := Real.logb_nonneg (by norm_num) hd1
    calc LL ≤ Real.logb 2 (3 * LD) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith only [hlog_d_nn]) h1
      _ ≤ 3 * LD := logb_two_le_id (by linarith only [hLD1])
  obtain ⟨n1, t1, samp1, ht1, ht1_le, hn1_le, hsamp1⟩ :=
    hind hm hd (δ := δ / 2) (ε := ε / 2) (by positivity) (by linarith) (by linarith)
  have ht1_bd : (t1 : ℝ) ≤ K₁ * (1 / ε) ^ 5 * LD ^ 7 := by
    have h1 : (LL / (ε / 2)) ^ 5 ≤ 7776 * (LD / ε) ^ 5 := by
      calc (LL / (ε / 2)) ^ 5 ≤ (6 * (LD / ε)) ^ 5 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 5
            rw [show 6 * (LD / ε) = (3 * LD) / (ε / 2) by ring]
            exact div_le_div_of_nonneg_right hLL_le_3LD (by positivity)
        _ = 7776 * (LD / ε) ^ 5 := by ring
    have h2 : (max 1 (Real.logb 2 ((d : ℝ) / (δ / 2)))) ^ 2 ≤ 4 * LD ^ 2 := by
      calc (max 1 (Real.logb 2 ((d : ℝ) / (δ / 2)))) ^ 2 ≤ (2 * LD) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hLD_half 2
        _ = 4 * LD ^ 2 := by ring
    calc (t1 : ℝ) ≤ Ct1 * (LL / (ε / 2)) ^ 5 *
            (max 1 (Real.logb 2 ((d : ℝ) / (δ / 2)))) ^ 2 := ht1_le
      _ ≤ Ct1 * (7776 * (LD / ε) ^ 5) * (4 * LD ^ 2) := by gcongr
      _ = K₁ * (1 / ε) ^ 5 * LD ^ 7 := by dsimp only [K₁]; ring
  have hdδ_gt1 : 1 < (d : ℝ) / δ := by rw [one_lt_div hδ]; linarith
  by_cases hbig : M ≤ (d : ℝ) / δ
  · -- Large `d / δ` regime: apply `matrix_sample_size_reduction`!
    have hcond : ((t1 : ℝ) / (ε / 2)) ^ α₁ ≤ (d : ℝ) / (δ / 2) := by
      have h1ε_le : 1 / ε ≤ (d : ℝ) / δ := by rw [div_le_div_iff₀ hε hδ]; nlinarith
      have hLD_le : LD ≤ (d : ℝ) / δ :=
        max_le hdδ_gt1.le (logb_two_le_id hdδ_gt1.le)
      have hfrac : (t1 : ℝ) / (ε / 2) ≤ (2 * K₁) * ((d : ℝ) / δ) ^ 13 := by
        have h1 : (t1 : ℝ) / (ε / 2) ≤ (2 * K₁) * (1 / ε) ^ 6 * LD ^ 7 := by
          have := div_le_div_of_nonneg_right ht1_bd (show 0 ≤ ε / 2 by positivity)
          refine this.trans_eq ?_; ring
        have h2 : (1 / ε) ^ 6 ≤ ((d : ℝ) / δ) ^ 6 := pow_le_pow_left₀ (by positivity) h1ε_le 6
        have h3 : LD ^ 7 ≤ ((d : ℝ) / δ) ^ 7 := pow_le_pow_left₀ (by positivity) hLD_le 7
        calc (t1 : ℝ) / (ε / 2) ≤ (2 * K₁) * (1 / ε) ^ 6 * LD ^ 7 := h1
          _ ≤ (2 * K₁) * ((d : ℝ) / δ) ^ 6 * ((d : ℝ) / δ) ^ 7 := by gcongr
          _ = (2 * K₁) * ((d : ℝ) / δ) ^ 13 := by ring
      rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring]
      exact rpow_cond_of_poly_bound (p := 13) (by positivity) (by positivity) hdδ_gt1.le hα₁
        (by push_cast; linarith) ((le_max_right _ _).trans hbig) hfrac
    obtain ⟨n2, t2, samp2, ht2, ht2_le, hn2_le, hsamp2⟩ :=
      hred ht1 hd hsamp1 (δ₂ := δ / 2) (ε₂ := ε / 2)
        (by positivity) (by linarith) (by positivity) (by linarith) (by nlinarith) hcond
    refine ⟨n2, t2, samp2, ht2, ?_, ?_, by simpa [add_halves] using hsamp2⟩
    · have ht1_pow : (t1 : ℝ) ^ α₁ ≤ K₁ ^ α₁ * (1 / ε) ^ (5 * α₁) * LD ^ (7 * α₁) := by
        calc (t1 : ℝ) ^ α₁ ≤ (K₁ * (1 / ε) ^ 5 * LD ^ 7) ^ α₁ :=
              Real.rpow_le_rpow (by positivity) ht1_bd hα₁.le
          _ = K₁ ^ α₁ * ((1 / ε) ^ 5) ^ α₁ * (LD ^ 7) ^ α₁ := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hK₁.le (by positivity)]
          _ = K₁ ^ α₁ * (1 / ε) ^ (5 * α₁) * LD ^ (7 * α₁) := by
              rw [← Real.rpow_natCast (1 / ε) 5, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast LD 7, ← Real.rpow_mul (by positivity)]
              push_cast; rfl
      have hε_half : 1 / (ε / 2) ^ (2 + α₁) = (2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁) := by
        rw [Real.div_rpow hε.le zero_le_two, Real.div_rpow zero_le_one hε.le, Real.one_rpow]
        field_simp [(Real.rpow_pos_of_pos hε (2 + α₁)).ne']
      have hε_comb : (1 / ε) ^ (5 * α₁) * (1 / ε) ^ (2 + α₁) ≤ (1 / ε ^ 2) ^ (1 + α) := by
        rw [← Real.rpow_add (by positivity), ← one_div_pow, ← Real.rpow_natCast (1 / ε) 2,
          ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hε).mpr hε1.le) (by push_cast; linarith)
      have hLD_comb : LD ^ (7 * α₁) * LD ≤ LD ^ (1 + α) := by
        calc LD ^ (7 * α₁) * LD = LD ^ (7 * α₁) * LD ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = LD ^ (7 * α₁ + 1) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ LD ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le hLD1 (by linarith only [h7α₁])
      have hct : Ct_big ≤ max Ct_big Ct_small := le_max_left _ _
      calc (t2 : ℝ) ≤ Ct2 * ((t1 : ℝ) ^ α₁ * (1 / (ε / 2) ^ (2 + α₁))) *
              max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) := by
            refine ht2_le.trans_eq ?_; ring
        _ ≤ Ct2 * ((K₁ ^ α₁ * (1 / ε) ^ (5 * α₁) * LD ^ (7 * α₁)) *
              ((2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁))) * (2 * LD) := by
            rw [← hε_half]; gcongr
        _ = Ct_big * (((1 / ε) ^ (5 * α₁) * (1 / ε) ^ (2 + α₁)) * (LD ^ (7 * α₁) * LD)) := by
            dsimp only [Ct_big]; ring
        _ ≤ Ct_big * ((1 / ε ^ 2) ^ (1 + α) * LD ^ (1 + α)) := by gcongr
        _ = Ct_big * ((1 / ε ^ 2) * LD) ^ (1 + α) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ max Ct_big Ct_small * ((1 / ε ^ 2) * LD) ^ (1 + α) := by gcongr
    · have h1 : Cr1 * max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) * LL ≤ 2 * Cr1 * LD * LL := by
        have := mul_le_mul_of_nonneg_left hLD_half hCr1.le
        nlinarith [show 0 ≤ LL by positivity]
      have h2 : Cr2 * max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤ 2 * Cr2 * LD * LL := by
        have := mul_le_mul_of_nonneg_left hLD_half hCr2.le
        nlinarith [show 0 ≤ Cr2 * LD by positivity]
      linarith
  · -- Bounded `d / δ < M` regime: `samp1` already satisfies the target bounds!
    push Not at hbig
    refine ⟨n1, t1, samp1, ht1, ?_, ?_, hsamp1.mono (by linarith) (by linarith)⟩
    · have h1ε_lt : 1 / ε ≤ M := by
        have h1 : 1 / ε ≤ (d : ℝ) / δ := by
          rw [div_le_div_iff₀ hε hδ]; nlinarith only [hd1, hδε, hε]
        linarith only [h1, hbig]
      have hLD_lt : LD ≤ M :=
        max_le hM1 ((logb_two_le_id hdδ_gt1.le).trans hbig.le)
      have ht1_const : (t1 : ℝ) ≤ Ct_small := by
        have h1 : (1 / ε) ^ 5 ≤ M ^ 5 := pow_le_pow_left₀ (by positivity) h1ε_lt 5
        have h2 : LD ^ 7 ≤ M ^ 7 := pow_le_pow_left₀ (by positivity) hLD_lt 7
        calc (t1 : ℝ) ≤ K₁ * (1 / ε) ^ 5 * LD ^ 7 := ht1_bd
          _ ≤ K₁ * M ^ 5 * M ^ 7 := by gcongr
          _ = Ct_small := by dsimp only [Ct_small]; ring
      have htarget_ge1 : 1 ≤ ((1 / ε ^ 2) * LD) ^ (1 + α) := by
        have h1 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith only [hε, hε1]
        exact Real.one_le_rpow (by nlinarith only [h1, hLD1]) (by positivity)
      have hct : Ct_small ≤ max Ct_big Ct_small := le_max_right _ _
      have hcs_pos : 0 < Ct_small := by positivity
      nlinarith only [ht1_const, htarget_ge1, hct, hcs_pos]
    · have h1 : Cr1 * max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) * LL ≤ 2 * Cr1 * LD * LL := by
        have := mul_le_mul_of_nonneg_left hLD_half hCr1.le
        nlinarith [show 0 ≤ LL by positivity]
      have h2 : (0 : ℝ) ≤ 2 * Cr2 * LD * LL := by positivity
      linarith

/-! ### Main Theorem 3: Near-Optimal Matrix Sampler (`thm:sampler_with_replacement`) -/

/-- **Main Theorem 3 (`thm:sampler_with_replacement`)**: for every constant `α > 0`, there exist
constants `C_r, C_t > 0` such that for all `m ≥ 1`, `d ≥ 1`, and `0 < δ ≤ ε < 1`, there exists a
`d`-dimensional `(δ, ε)` matrix sampler for domain `BitString m` using
`n ≤ m + C_r * (max 1 (log₂(1 / δ)) + max 1 (log₂(d / ε)) * log₂(log₂ d + 2))` random bits and
`t ≤ C_t * ((1 / ε²) * max 1 (log₂(d / δ))) ^ (1 + α)` samples. -/
theorem sampler_with_replacement {α : ℝ} (hα : 0 < α) :
    ∃ (C_r C_t : ℝ), 0 < C_r ∧ 0 < C_t ∧
      ∀ {m d : ℕ}, 1 ≤ m → 1 ≤ d → ∀ {δ ε : ℝ}, 0 < δ → δ ≤ ε → ε < 1 →
        ∃ (n t : ℕ) (samp : BitString n → Fin t → BitString m),
          1 ≤ t ∧
          (t : ℝ) ≤ C_t * ((1 / ε ^ 2) * max 1 (Real.logb 2 ((d : ℝ) / δ))) ^ (1 + α) ∧
          (n : ℝ) ≤ (m : ℝ) + C_r * (max 1 (Real.logb 2 (1 / δ)) +
              max 1 (Real.logb 2 ((d : ℝ) / ε)) * Real.logb 2 (Real.logb 2 (d : ℝ) + 2)) ∧
          IsMatrixSampler d samp δ ε := by
  obtain ⟨Cr1, Ct1, hCr1, hCt1, hwor⟩ := sampler_without_replacement (α := 1 / 2) (by norm_num)
  obtain ⟨Cr2, Ct2, hCr2, hCt2, hdom⟩ := domain_sampler (α := 1 / 2) (by norm_num)
  set α₁ : ℝ := min (α / 7) (1 / 20)
  have hα₁ : 0 < α₁ := by positivity
  have h7α₁ : 7 * α₁ ≤ α := by linarith [min_le_left (α / 7) (1 / 20)]
  have h20α₁ : 20 * α₁ ≤ 1 := by linarith [min_le_right (α / 7) (1 / 20)]
  obtain ⟨Cr3, Ct3, hCr3, hCt3, hred⟩ := matrix_sample_size_reduction hα₁
  set K_mid : ℝ := Ct1 * Ct2 * 1000000 * 125
  have hK_mid : 0 < K_mid := by positivity
  set M : ℝ := max 1 ((2 * K_mid) ^ (2 * α₁))
  have hM1 : 1 ≤ M := le_max_left _ _
  set Ct_big : ℝ := 2 * Ct3 * K_mid ^ α₁ * (2 : ℝ) ^ (2 + α₁)
  set Ct_small : ℝ := K_mid * M ^ 9
  set Cr_tot : ℝ := 5 * Cr1 + 1 + 5 * Cr2 + 4 * Cr3
  refine ⟨Cr_tot, max Ct_big Ct_small, by positivity, by positivity, ?_⟩
  intro m d hm hd δ ε hδ hδε hε1
  set LL : ℝ := Real.logb 2 (Real.logb 2 (d : ℝ) + 2)
  set LD : ℝ := max 1 (Real.logb 2 ((d : ℝ) / δ))
  obtain ⟨hd1, hε, hδ1, hLL1, hLD1, hLD_ge⟩ := matrix_param_bounds hd hδ hδε hε1
  set Lδ : ℝ := max 1 (Real.logb 2 (1 / δ))
  have hLδ1 : 1 ≤ Lδ := le_max_left _ _
  have hLδ_ge : Real.logb 2 (1 / δ) ≤ Lδ := le_max_right _ _
  set Lde : ℝ := max 1 (Real.logb 2 ((d : ℝ) / ε))
  have hLde1 : 1 ≤ Lde := le_max_left _ _
  have hLde_ge : Real.logb 2 ((d : ℝ) / ε) ≤ Lde := le_max_right _ _
  -- Outer matrix sampler `sampOut` at `(ε / 10, ε / 10)` via `sampler_without_replacement`.
  obtain ⟨n1, t1, samp1, ht1, ht1_le, hn1_le, hsamp1⟩ :=
    hwor hm hd (δ := ε / 10) (ε := ε / 10) (by positivity) le_rfl (by linarith)
  -- Pad seed to `n1' = n1 + 1 ≥ 1` so `domain_sampler` applies cleanly.
  let sampOut : BitString (n1 + 1) → Fin t1 → BitString m := fun x => samp1 (fstBits x)
  have hsampOut : IsMatrixSampler d sampOut (ε / 10) (ε / 10) := by
    intro f hf
    have h1 := hsamp1 f hf
    refine h1.trans_eq ?_
    rw [uniformProb_append_eq_avg]
    have hconst (x₁ : BitString n1) :
        uniformProb {x₂ : BitString 1 |
            Fin.append x₁ x₂ ∈ {y : BitString (n1 + 1) |
              ‖avgMatrix (fun i => f (sampOut y i)) - expectUniformMatrix f‖ ≤ ε / 10}} =
          if ‖avgMatrix (fun i => f (samp1 x₁ i)) - expectUniformMatrix f‖ ≤
            ε / 10 then 1 else 0 := by
      simp only [Set.mem_ofPred_eq, sampOut, fstBits_append]
      split_ifs with hgood
      · have : {x₂ : BitString 1 |
            ‖avgMatrix (fun i => f (samp1 x₁ i)) - expectUniformMatrix f‖ ≤ ε / 10} = Set.univ := by
          ext; simp [hgood]
        rw [this, uniformProb_univ]
      · have : {x₂ : BitString 1 |
            ‖avgMatrix (fun i => f (samp1 x₁ i)) - expectUniformMatrix f‖ ≤ ε / 10} = ∅ := by
          ext; simp [hgood]
        rw [this, uniformProb_empty]
    simp_rw [hconst]
    classical
    rw [uniformProb_eq_card_div]
    congr 1
    simp [Finset.sum_boole]
  -- Inner averaging sampler `sampIn` on domain `BitString (n1 + 1)` at
  -- `(δ₂ = min (δ / 2) (ε / 10), ε / 10)`.
  set δ₂ : ℝ := min (δ / 2) (ε / 10)
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₂_le_δ : δ₂ ≤ δ / 2 := min_le_left _ _
  have hδ₂_le_ε : δ₂ ≤ ε / 10 := min_le_right _ _
  obtain ⟨n2, t2, sampIn, ht2, ht2_le, hn2_le, hsampIn⟩ :=
    hdom (show 1 ≤ n1 + 1 by omega) hδ₂_pos hδ₂_le_ε (by linarith)
  -- Seed-sampling composition `sampMid` is a `(δ / 2, ε / 2)` matrix sampler!
  let sampMid : BitString n2 → Fin (t2 * t1) → BitString m := seedCompose sampOut sampIn
  have htmid1 : 1 ≤ t2 * t1 := Nat.mul_pos ht2 ht1
  have hsampMid : IsMatrixSampler d sampMid (δ / 2) (ε / 2) := by
    have hcomp := seed_matrix_composition (Nat.ne_of_gt ht1) (Nat.ne_of_gt ht2) (by positivity)
      hsampOut (hsampIn.isAveragingSampler (Nat.ne_of_gt ht2))
    refine hcomp.mono hδ₂_le_δ ?_
    linarith
  -- Randomness bound on `n2`.
  have hlog_10de : max 1 (Real.logb 2 ((d : ℝ) / (ε / 10))) ≤ 5 * Lde := by
    have hrew : (d : ℝ) / (ε / 10) = 10 * ((d : ℝ) / ε) := by ring
    rw [hrew, Real.logb_mul (by norm_num) (by positivity)]
    have h10 : Real.logb 2 (10 : ℝ) ≤ 4 := by
      have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (show (10 : ℝ) ≤ 2 ^ (4 : ℕ) by norm_num)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    exact max_le (by linarith) (by linarith)
  have hlog_δ₂ : max 1 (Real.logb 2 (1 / δ₂)) ≤ 5 * Lδ := by
    have hinv_le : 1 / δ₂ ≤ 10 / δ := by
      rw [div_le_div_iff₀ hδ₂_pos hδ]
      dsimp only [δ₂]
      rcases le_total (δ / 2) (ε / 10) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hlog_10δ : Real.logb 2 (10 / δ) ≤ Real.logb 2 (1 / δ) + 4 := by
      rw [show (10 : ℝ) / δ = 10 * (1 / δ) by ring,
        Real.logb_mul (by norm_num) (by positivity)]
      have h10 : Real.logb 2 (10 : ℝ) ≤ 4 := by
        have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
          (show (10 : ℝ) ≤ 2 ^ (4 : ℕ) by norm_num)
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
      linarith
    have h1 : Real.logb 2 (1 / δ₂) ≤ Real.logb 2 (10 / δ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hinv_le
    exact max_le (by linarith) (by linarith)
  have hn2_bd : (n2 : ℝ) ≤ (m : ℝ) + (5 * Cr1 + 1) * Lde * LL + 5 * Cr2 * Lδ := by
    have h1 : Cr1 * max 1 (Real.logb 2 ((d : ℝ) / (ε / 10))) * LL ≤ 5 * Cr1 * Lde * LL := by
      have := mul_le_mul_of_nonneg_left hlog_10de hCr1.le
      nlinarith [show 0 ≤ LL by positivity]
    have h2 : Cr2 * max 1 (Real.logb 2 (1 / δ₂)) ≤ 5 * Cr2 * Lδ :=
      (mul_le_mul_of_nonneg_left hlog_δ₂ hCr2.le).trans_eq (by ring)
    have h3 : (1 : ℝ) ≤ Lde * LL := by nlinarith
    push_cast at hn2_le
    linarith
  -- Sample bound on `t2 * t1 ≤ K_mid * (1 / ε) ^ 6 * LD ^ 3`.
  have hLde_le_LD : Lde ≤ LD := by
    refine max_le hLD1 ?_
    exact (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hδ hδε)).trans hLD_ge
  have hLδ_le_LD : Lδ ≤ LD := by
    refine max_le hLD1 ?_
    exact (Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_right hd1 hδ.le)).trans hLD_ge
  have htmid_bd : ((t2 * t1 : ℕ) : ℝ) ≤ K_mid * (1 / ε) ^ 6 * LD ^ 3 := by
    have hpow_step (C x : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) (hx_le : x ≤ 5 * LD) :
        C * ((1 / (ε / 10) ^ 2) * x) ^ (1 + (1 / 2 : ℝ)) ≤
          C * 1000 * (5 : ℝ) ^ (3 / 2 : ℝ) * (1 / ε) ^ 3 * LD ^ (3 / 2 : ℝ) := by
      have hbase : (1 / (ε / 10) ^ 2) * x ≤ (100 * 5) * ((1 / ε ^ 2) * LD) := by
        rw [show (1 : ℝ) / (ε / 10) ^ 2 = 100 * (1 / ε ^ 2) by ring]
        exact (mul_le_mul_of_nonneg_left hx_le (by positivity)).trans_eq (by ring)
      have h100p : (100 : ℝ) ^ (3 / 2 : ℝ) = 1000 := by
        rw [show (100 : ℝ) = 10 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (10 : ℝ) 2,
          ← Real.rpow_mul (by norm_num)]; norm_num
      have hεp : (1 / ε ^ 2) ^ (3 / 2 : ℝ) = (1 / ε) ^ 3 := by
        rw [← one_div_pow, ← Real.rpow_natCast (1 / ε) 2, ← Real.rpow_mul (by positivity)]
        norm_num
      calc C * ((1 / (ε / 10) ^ 2) * x) ^ (1 + (1 / 2 : ℝ))
          ≤ C * ((100 * 5) * ((1 / ε ^ 2) * LD)) ^ (1 + (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hbase (by positivity)) hC
        _ = C * ((100 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (3 / 2 : ℝ) *
              ((1 / ε ^ 2) ^ (3 / 2 : ℝ) * LD ^ (3 / 2 : ℝ))) := by
            rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num,
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity)]
        _ = C * 1000 * (5 : ℝ) ^ (3 / 2 : ℝ) * (1 / ε) ^ 3 * LD ^ (3 / 2 : ℝ) := by
            rw [h100p, hεp]; ring
    have h1 := ht1_le.trans (hpow_step Ct1 _ hCt1.le (by positivity)
      (hlog_10de.trans (mul_le_mul_of_nonneg_left hLde_le_LD (by norm_num))))
    have h2 := ht2_le.trans (hpow_step Ct2 _ hCt2.le (by positivity)
      (hlog_δ₂.trans (mul_le_mul_of_nonneg_left hLδ_le_LD (by norm_num))))
    push_cast
    calc (t2 : ℝ) * (t1 : ℝ)
        ≤ (Ct2 * 1000 * (5 : ℝ) ^ (3 / 2 : ℝ) * (1 / ε) ^ 3 * LD ^ (3 / 2 : ℝ)) *
            (Ct1 * 1000 * (5 : ℝ) ^ (3 / 2 : ℝ) * (1 / ε) ^ 3 * LD ^ (3 / 2 : ℝ)) :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = Ct1 * Ct2 * 1000000 * ((5 : ℝ) ^ (3 / 2 : ℝ) * (5 : ℝ) ^ (3 / 2 : ℝ)) *
            (1 / ε) ^ 6 * (LD ^ (3 / 2 : ℝ) * LD ^ (3 / 2 : ℝ)) := by ring
      _ = K_mid * (1 / ε) ^ 6 * LD ^ 3 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 5),
            ← Real.rpow_add (by positivity : 0 < LD)]
          have h3 : (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) := by norm_num
          rw [h3, Real.rpow_natCast, Real.rpow_natCast]
          dsimp only [K_mid]; norm_num
  have hLD_half : max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤ 2 * LD := by
    rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring,
      Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one (by norm_num)]
    exact max_le (by linarith only [hLD1]) (by linarith only [hLD1, hLD_ge])
  have hLD_split : LD ≤ Lδ + Lde * LL := by
    have hlog_eq : Real.logb 2 ((d : ℝ) / δ) = Real.logb 2 ((d : ℝ) / ε) + Real.logb 2 (ε / δ) := by
      rw [show (d : ℝ) / δ = ((d : ℝ) / ε) * (ε / δ) by field_simp [hε.ne', hδ.ne'],
        Real.logb_mul (by positivity) (by positivity)]
    have hlog_εδ : Real.logb 2 (ε / δ) ≤ Lδ := by
      have h1 : ε / δ ≤ 1 / δ := div_le_div_of_nonneg_right hε1.le hδ.le
      exact (Real.logb_le_logb_of_le (by norm_num) (by positivity) h1).trans hLδ_ge
    have h1 : Lde ≤ Lde * LL := le_mul_of_one_le_right (by positivity) hLL1
    refine max_le (by linarith only [hLδ1, h1, hLde1]) ?_
    rw [hlog_eq]; linarith only [hlog_εδ, h1, hLde_ge]
  have hdδ_gt1 : 1 < (d : ℝ) / δ := by rw [one_lt_div hδ]; linarith
  by_cases hbig : M ≤ (d : ℝ) / δ
  · -- Large `d / δ`: apply `matrix_sample_size_reduction`!
    have hcond : (((t2 * t1 : ℕ) : ℝ) / (ε / 2)) ^ α₁ ≤ (d : ℝ) / (δ / 2) := by
      have h1ε_le : 1 / ε ≤ (d : ℝ) / δ := by
        rw [div_le_div_iff₀ hε hδ]; nlinarith only [hd1, hδε, hε]
      have hLD_le : LD ≤ (d : ℝ) / δ := max_le hdδ_gt1.le (logb_two_le_id hdδ_gt1.le)
      have hfrac : ((t2 * t1 : ℕ) : ℝ) / (ε / 2) ≤ (2 * K_mid) * ((d : ℝ) / δ) ^ 10 := by
        have h1 : ((t2 * t1 : ℕ) : ℝ) / (ε / 2) ≤ (2 * K_mid) * (1 / ε) ^ 7 * LD ^ 3 := by
          have := div_le_div_of_nonneg_right htmid_bd (show 0 ≤ ε / 2 by positivity)
          refine this.trans_eq ?_; ring
        have h2 : (1 / ε) ^ 7 ≤ ((d : ℝ) / δ) ^ 7 := pow_le_pow_left₀ (by positivity) h1ε_le 7
        have h3 : LD ^ 3 ≤ ((d : ℝ) / δ) ^ 3 := pow_le_pow_left₀ (by positivity) hLD_le 3
        calc ((t2 * t1 : ℕ) : ℝ) / (ε / 2) ≤ (2 * K_mid) * (1 / ε) ^ 7 * LD ^ 3 := h1
          _ ≤ (2 * K_mid) * ((d : ℝ) / δ) ^ 7 * ((d : ℝ) / δ) ^ 3 := by gcongr
          _ = (2 * K_mid) * ((d : ℝ) / δ) ^ 10 := by ring
      rw [show (d : ℝ) / (δ / 2) = 2 * ((d : ℝ) / δ) by ring]
      exact rpow_cond_of_poly_bound (p := 10) (by positivity) (by positivity) hdδ_gt1.le hα₁
        (by push_cast; linarith) ((le_max_right _ _).trans hbig) hfrac
    obtain ⟨n3, t3, samp3, ht3, ht3_le, hn3_le, hsamp3⟩ :=
      hred htmid1 hd hsampMid (δ₂ := δ / 2) (ε₂ := ε / 2)
        (by positivity) (by linarith only [hδ1]) (by positivity) (by linarith only [hε1])
        (by nlinarith only [hd1, hδε, hε]) hcond
    refine ⟨n3, t3, samp3, ht3, ?_, ?_, by simpa [add_halves] using hsamp3⟩
    · have htmid_pow : ((t2 * t1 : ℕ) : ℝ) ^ α₁ ≤
          K_mid ^ α₁ * (1 / ε) ^ (6 * α₁) * LD ^ (3 * α₁) := by
        calc ((t2 * t1 : ℕ) : ℝ) ^ α₁ ≤ (K_mid * (1 / ε) ^ 6 * LD ^ 3) ^ α₁ :=
              Real.rpow_le_rpow (by positivity) htmid_bd hα₁.le
          _ = K_mid ^ α₁ * ((1 / ε) ^ 6) ^ α₁ * (LD ^ 3) ^ α₁ := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow hK_mid.le (by positivity)]
          _ = K_mid ^ α₁ * (1 / ε) ^ (6 * α₁) * LD ^ (3 * α₁) := by
              rw [← Real.rpow_natCast (1 / ε) 6, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast LD 3, ← Real.rpow_mul (by positivity)]
              push_cast; rfl
      have hε_half : 1 / (ε / 2) ^ (2 + α₁) = (2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁) := by
        rw [Real.div_rpow hε.le zero_le_two, Real.div_rpow zero_le_one hε.le, Real.one_rpow]
        field_simp [(Real.rpow_pos_of_pos hε (2 + α₁)).ne']
      have hε_comb : (1 / ε) ^ (6 * α₁) * (1 / ε) ^ (2 + α₁) ≤ (1 / ε ^ 2) ^ (1 + α) := by
        rw [← Real.rpow_add (by positivity), ← one_div_pow, ← Real.rpow_natCast (1 / ε) 2,
          ← Real.rpow_mul (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hε).mpr hε1.le)
          (by push_cast; linarith only [h7α₁, hα₁])
      have hLD_comb : LD ^ (3 * α₁) * LD ≤ LD ^ (1 + α) := by
        calc LD ^ (3 * α₁) * LD = LD ^ (3 * α₁) * LD ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = LD ^ (3 * α₁ + 1) := (Real.rpow_add (by positivity) _ _).symm
          _ ≤ LD ^ (1 + α) := Real.rpow_le_rpow_of_exponent_le hLD1 (by linarith only [h7α₁, hα₁])
      have hct : Ct_big ≤ max Ct_big Ct_small := le_max_left _ _
      calc (t3 : ℝ) ≤ Ct3 * (((t2 * t1 : ℕ) : ℝ) ^ α₁ * (1 / (ε / 2) ^ (2 + α₁))) *
              max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) := by
            refine ht3_le.trans_eq ?_; ring
        _ ≤ Ct3 * ((K_mid ^ α₁ * (1 / ε) ^ (6 * α₁) * LD ^ (3 * α₁)) *
              ((2 : ℝ) ^ (2 + α₁) * (1 / ε) ^ (2 + α₁))) * (2 * LD) := by
            rw [← hε_half]; gcongr
        _ = Ct_big * (((1 / ε) ^ (6 * α₁) * (1 / ε) ^ (2 + α₁)) * (LD ^ (3 * α₁) * LD)) := by
            dsimp only [Ct_big]; ring
        _ ≤ Ct_big * ((1 / ε ^ 2) ^ (1 + α) * LD ^ (1 + α)) := by gcongr
        _ = Ct_big * ((1 / ε ^ 2) * LD) ^ (1 + α) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ max Ct_big Ct_small * ((1 / ε ^ 2) * LD) ^ (1 + α) := by gcongr
    · have h3 : Cr3 * max 1 (Real.logb 2 ((d : ℝ) / (δ / 2))) ≤ 2 * Cr3 * (Lδ + Lde * LL) := by
        have h1 := mul_le_mul_of_nonneg_left hLD_half hCr3.le
        have h2 := mul_le_mul_of_nonneg_left hLD_split (show 0 ≤ 2 * Cr3 by positivity)
        linarith only [h1, h2]
      dsimp only [Cr_tot]
      have hnn1 : 0 ≤ Lδ := by positivity
      have hnn2 : 0 ≤ Lde * LL := by positivity
      nlinarith only [hn3_le, hn2_bd, h3, hCr1, hCr2, hCr3, hnn1, hnn2]
  · -- Bounded `d / δ < M`: `sampMid` already satisfies the target bounds!
    push Not at hbig
    refine ⟨n2, t2 * t1, sampMid, htmid1, ?_, ?_, hsampMid.mono (by linarith) (by linarith)⟩
    · have h1ε_lt : 1 / ε ≤ M := by
        have h1 : 1 / ε ≤ (d : ℝ) / δ := by
          rw [div_le_div_iff₀ hε hδ]; nlinarith only [hd1, hδε, hε]
        linarith only [h1, hbig]
      have hLD_lt : LD ≤ M := max_le hM1 ((logb_two_le_id hdδ_gt1.le).trans hbig.le)
      have ht_const : ((t2 * t1 : ℕ) : ℝ) ≤ Ct_small := by
        have h1 : (1 / ε) ^ 6 ≤ M ^ 6 := pow_le_pow_left₀ (by positivity) h1ε_lt 6
        have h2 : LD ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hLD_lt 3
        calc ((t2 * t1 : ℕ) : ℝ) ≤ K_mid * (1 / ε) ^ 6 * LD ^ 3 := htmid_bd
          _ ≤ K_mid * M ^ 6 * M ^ 3 := by gcongr
          _ = Ct_small := by dsimp only [Ct_small]; ring
      have htarget_ge1 : 1 ≤ ((1 / ε ^ 2) * LD) ^ (1 + α) := by
        have h1 : 1 ≤ 1 / ε ^ 2 := by rw [one_le_div (by positivity)]; nlinarith only [hε, hε1]
        exact Real.one_le_rpow (by nlinarith only [h1, hLD1]) (by positivity)
      have hct : Ct_small ≤ max Ct_big Ct_small := le_max_right _ _
      have hcs_pos : 0 < Ct_small := by positivity
      nlinarith only [ht_const, htarget_ge1, hct, hcs_pos]
    · dsimp only [Cr_tot]
      have hnn1 : 0 ≤ Lδ := by positivity
      have hnn2 : 0 ≤ Lde * LL := by positivity
      nlinarith only [hn2_bd, hCr1, hCr2, hCr3, hnn1, hnn2]

end Papers.arxiv_2411_10870
