module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changxiao Cai and Jiacheng Zhang, "Minimax-optimal trust-aware multi-armed bandits",
arXiv:2410.03651 (v1), https://arxiv.org/abs/2410.03651. Original paper copyright (c) 2024
Changxiao Cai and Jiacheng Zhang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_03651.TrustAwareUCB

/-!
# Stage 1 Trust-Set Identification Guarantee for Algorithm 1

This module proves the high-probability Stage 1 trust-set identification guarantee in Appendix B
(`\label{sec:proof-ub}`, `proof-ub.tex:32–233`) of Changxiao Cai and
Jiacheng Zhang, *"Minimax-optimal trust-aware multi-armed bandits"* (`arXiv:2410.03651v1`), under
standard Lean axioms:

1. **Arm `0` ($k = 1$ in 1-indexed notation) identification (`proof-ub.tex:34–74`)**:
   comparing $Y_1^{(1)} + Y_1^{(2)}$ against $1 / 2$ identifies whether $0 \in \mathcal{T}$ with
   failure probability at most $1 / H$.
2. **Symmetric drift, variance, and Freedman identification for arms $k > 0$
   (`proof-ub.tex:78–220`)**:
   comparing $\delta_k = Y_k^{(2)} - Y_k^{(1)}$ against $\lambda_k(\widehat{\mathcal{T}})$ across
   the three boundary/interior regimes ($S_{k-1} = 0$, $S_{k-1} = k - 1$, and
   $0 < S_{k-1} < k - 1$) identifies whether $k \in \mathcal{T}$ with conditional failure
   probability at most $1 / H$.
3. **Sequential union bound (`\label{eq:ts-event-prob}`, `proof-ub.tex:223–233`)**:
   `Papers.arxiv_2410_03651.prob_estimatedTrustSet_ne_le` establishes
   $\mathbb{P}(\widehat{\mathcal{T}} \ne \mathcal{T}) \le K / H$ for all $K \ge 2$, $H \ge 2$ with
   `stage1Horizon K H ≤ H`.

## Main declarations

* `Papers.arxiv_2410_03651.prob_estimatedTrustSet_ne_le`: Stage 1 trust-set identification
  failure bound $\mathbb{P}(\widehat{\mathcal{T}} \ne \mathcal{T}) \le K / H$.

## Source correspondence

* Appendix B Stage 1 high-probability identification (`\label{eq:ts-event-prob}`,
  `proof-ub.tex:32–233`):
  `Papers.arxiv_2410_03651.prob_estimatedTrustSet_ne_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_03651

/-! ### Stage 1 high-probability trust-set identification (`proof-ub.tex:34–233`) -/

section Stage1Identification

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    div_two_le_log_one_add ⟨(zero_le_one : (0 : ℝ) ≤ 1), le_rfl⟩

private lemma stage1RoundLen_ge_of_le_horizon {K H : ℕ} (hK : 2 ≤ K) (hH : 2 ≤ H)
    (hH₀ : stage1Horizon K H ≤ H) :
    120 ≤ stage1RoundLen K H ∧ 480 ≤ H ∧ (3 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
  have hlog_half : (1 / 2 : ℝ) ≤ Real.log (H : ℝ) :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hH))
  have hm_real : (120 : ℝ) ≤ (stage1RoundLen K H : ℝ) := by
    calc (120 : ℝ) = 30 * 8 * (1 / 2) := by norm_num
      _ ≤ 30 * (K : ℝ) ^ 3 * Real.log (H : ℝ) := by nlinarith
      _ ≤ (stage1RoundLen K H : ℝ) := le_cast_stage1RoundLen K H
  have hm120 : 120 ≤ stage1RoundLen K H := by exact_mod_cast hm_real
  have hH480 : 480 ≤ H := by rw [stage1Horizon_def] at hH₀; nlinarith
  have hlog8 : (3 / 2 : ℝ) ≤ Real.log (H : ℝ) := by
    have h8H : (8 : ℝ) ≤ H := by exact_mod_cast (by omega : 8 ≤ H)
    have hlog_8 : (3 / 2 : ℝ) ≤ Real.log 8 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      linarith [half_le_log_two]
    exact hlog_8.trans (Real.log_le_log (by norm_num) h8H)
  exact ⟨hm120, hH480, hlog8⟩

private lemma sum_range_one_div_add_two_le {m : ℕ} (hm : 30 ≤ m) :
    ∑ j ∈ Finset.range (2 * m), (1 / ((j : ℝ) + 2)) ≤ (m : ℝ) / 3 := by
  rw [show 2 * m = 10 + (2 * m - 10) by omega, Finset.sum_range_add]
  have h1 : ∑ j ∈ Finset.range 10, (1 / ((j : ℝ) + 2)) ≤ 5 := by
    calc ∑ j ∈ Finset.range 10, (1 / ((j : ℝ) + 2))
        ≤ ∑ _j ∈ Finset.range 10, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le (by norm_num)
            (by linarith [Nat.cast_nonneg (α := ℝ) j])
      _ = 5 := by norm_num
  have h2 : ∑ i ∈ Finset.range (2 * m - 10), (1 / (((10 + i : ℕ) : ℝ) + 2)) ≤ (m : ℝ) / 6 := by
    calc ∑ i ∈ Finset.range (2 * m - 10), (1 / (((10 + i : ℕ) : ℝ) + 2))
        ≤ ∑ _i ∈ Finset.range (2 * m - 10), (1 / 12 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ one_div_le_one_div_of_le (by norm_num)
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i])
      _ = ((2 * m - 10 : ℕ) : ℝ) * (1 / 12 : ℝ) := by simp
      _ ≤ (m : ℝ) / 6 := by
          have hle : ((2 * m - 10 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
          push_cast at hle; linarith
  have hm_real : (30 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

private def stage1ThrVal (k0 B : ℕ) : ℝ :=
  if B = 0 then 1 / (5 * ((k0 : ℝ) + 1))
  else if B = k0 then -1 / (5 * ((k0 : ℝ) + 1))
  else 0

private def stage1DriftLB (k0 B m : ℕ) : ℝ :=
  (1 + 2 * (B : ℝ) * (m : ℝ)) / (2 * (k0 : ℝ) + 1) ^ 2

private def stage1VarUB (k0 B m : ℕ) : ℝ :=
  (1 + 2 * (B : ℝ) * (m : ℝ)) * (((k0 + 1 - B : ℕ) : ℝ) * (4 * (k0 : ℝ) + 1)) /
    (2 * (k0 : ℝ) * ((k0 : ℝ) + 1) * (2 * (k0 : ℝ) + 1))

private def stage1Tau (k0 B m : ℕ) : ℝ :=
  (31 / 32 : ℝ) * ((m : ℝ) * stage1ThrVal k0 B + stage1DriftLB k0 B m)

private lemma stage1Threshold_eq_stage1ThrVal {K : ℕ} (k : Fin K) (T_hat : Finset (Fin K)) :
    stage1Threshold k T_hat = stage1ThrVal k.1 T_hat.card := by
  rw [stage1Threshold_def, stage1ThrVal]

private lemma stage1ThrVal_sub {k0 B : ℕ} (hk0 : 1 ≤ k0) (hB : B ≤ k0) :
    stage1ThrVal k0 (k0 - B) = -stage1ThrVal k0 B := by
  unfold stage1ThrVal
  by_cases hB0 : B = 0
  · rw [hB0, Nat.sub_zero]
    have hk0_ne : k0 ≠ 0 := by omega
    simp only [↓reduceIte, hk0_ne]
    ring
  · by_cases hBk : B = k0
    · rw [hBk, Nat.sub_self]
      have hk0_ne : k0 ≠ 0 := by omega
      simp only [↓reduceIte, hk0_ne]
      ring
    · have hsub0 : k0 - B ≠ 0 := by omega
      have hsubk : k0 - B ≠ k0 := by omega
      simp only [hB0, hBk, hsub0, hsubk, ↓reduceIte, neg_zero]

private lemma stage1_drift_sum_ge {K m k0 B : ℕ} (hK : 2 ≤ K) (hk0 : 1 ≤ k0) (hkK : k0 < K)
    (hm : 30 * (K : ℝ) ^ 3 ≤ (m : ℝ)) :
    stage1DriftLB k0 B m ≤
      ∑ j ∈ Finset.range m,
        ((1 + 2 * (B : ℝ) * (m : ℝ)) * (m : ℝ)) /
          ((2 + 2 * (k0 : ℝ) * (m : ℝ) + (j : ℝ)) *
            (2 + 2 * (k0 : ℝ) * (m : ℝ) + (m : ℝ) + (j : ℝ))) := by
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0_real : (1 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have hkK_real : (k0 : ℝ) + 1 ≤ K := by exact_mod_cast hkK
  have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
  have hm_pos_real : (240 : ℝ) ≤ m := by linarith
  have hm_pos : 1 ≤ m := by exact_mod_cast (by linarith : (1 : ℝ) ≤ m)
  set A : ℝ := 2 + 2 * (k0 : ℝ) * (m : ℝ)
  set y : ℝ := A + ((m : ℝ) - 1) / 2
  let f : ℕ → ℝ := fun j ↦ 1 / ((A + (j : ℝ)) * (A + (m : ℝ) + (j : ℝ)))
  have hy_pos : 0 < y := by dsimp [y, A]; nlinarith
  have hym_pos : 0 < y + (m : ℝ) := by linarith
  have hpair : ∀ j ∈ Finset.range m, 2 / (y * (y + (m : ℝ))) ≤ f j + f (m - 1 - j) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_cast : ((m - 1 - j : ℕ) : ℝ) = (m : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ m - 1), Nat.cast_sub hm_pos, Nat.cast_one]
    dsimp only [f]; rw [hj_cast]
    set d : ℝ := (j : ℝ) - ((m : ℝ) - 1) / 2
    have h1 : A + (j : ℝ) = y + d := by dsimp [y, d]; ring
    have h2 : A + (m : ℝ) + (j : ℝ) = y + (m : ℝ) + d := by dsimp [y, d]; ring
    have h3 : A + ((m : ℝ) - 1 - (j : ℝ)) = y - d := by dsimp [y, d]; ring
    have h4 : A + (m : ℝ) + ((m : ℝ) - 1 - (j : ℝ)) = y + (m : ℝ) - d := by dsimp [y, d]; ring
    have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg (α := ℝ) j
    have hj_le : (j : ℝ) ≤ (m : ℝ) - 1 := by
      have : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj_lt
      linarith
    have hd_abs : |d| ≤ ((m : ℝ) - 1) / 2 := abs_le.mpr ⟨by dsimp [d]; linarith,
      by dsimp [d]; linarith⟩
    have hd_lt_y : d ^ 2 ≤ y ^ 2 := by
      have h_le : |d| ≤ y := hd_abs.trans (by dsimp [y, A]; nlinarith)
      nlinarith [abs_nonneg d, sq_abs d]
    have hp1 : 0 < y + d := by rw [← h1]; dsimp [A]; nlinarith
    have hp2 : 0 < y + (m : ℝ) + d := by rw [← h2]; dsimp [A]; nlinarith
    have hp3 : 0 < y - d := by rw [← h3]; dsimp [A]; nlinarith
    have hp4 : 0 < y + (m : ℝ) - d := by linarith
    rw [h1, h2, h3, h4, div_add_div _ _ (mul_pos hp1 hp2).ne' (mul_pos hp3 hp4).ne',
      div_le_div_iff₀ (mul_pos hy_pos hym_pos) (by positivity)]
    have hpoly : (1 * ((y - d) * (y + (m : ℝ) - d)) + (y + d) * (y + (m : ℝ) + d) * 1) *
        (y * (y + (m : ℝ))) - 2 * ((y + d) * (y + (m : ℝ) + d) * ((y - d) * (y + (m : ℝ) - d))) =
        d ^ 2 * (6 * y ^ 2 - 2 * d ^ 2 + 6 * y * (m : ℝ) + 2 * (m : ℝ) ^ 2) := by ring
    have hnn : 0 ≤ d ^ 2 * (6 * y ^ 2 - 2 * d ^ 2 + 6 * y * (m : ℝ) + 2 * (m : ℝ) ^ 2) :=
      mul_nonneg (sq_nonneg d) (by nlinarith [sq_nonneg (m : ℝ)])
    linarith
  have hsum_f : (m : ℝ) / (y * (y + (m : ℝ))) ≤ ∑ j ∈ Finset.range m, f j := by
    have hsum2 := Finset.sum_le_sum hpair
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect f m, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum2
    linarith [show (m : ℝ) * (2 / (y * (y + (m : ℝ)))) = 2 * ((m : ℝ) / (y * (y + (m : ℝ))))
      by ring]
  have hyy_le : y * (y + (m : ℝ)) ≤ (2 * (k0 : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 := by
    have hdiff : 4 * ((2 * (k0 : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2 - y * (y + (m : ℝ))) =
        (m : ℝ) ^ 2 - (24 * (k0 : ℝ) + 12) * (m : ℝ) - 9 := by dsimp [y, A]; ring
    have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hm_ge_k : 120 * (K : ℝ) ≤ (m : ℝ) := by
      nlinarith [show (K : ℝ) ^ 3 = (K : ℝ) ^ 2 * (K : ℝ) by ring]
    nlinarith
  have hrat : 1 / (2 * (k0 : ℝ) + 1) ^ 2 ≤ (m : ℝ) * ((m : ℝ) / (y * (y + (m : ℝ)))) := by
    have h1 := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (mul_pos hy_pos hym_pos) hyy_le) (sq_nonneg (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hs1 : (m : ℝ) ^ 2 * (1 / ((2 * (k0 : ℝ) + 1) ^ 2 * (m : ℝ) ^ 2)) =
        1 / (2 * (k0 : ℝ) + 1) ^ 2 := by field_simp [hm_ne]
    linarith [show (m : ℝ) ^ 2 * (1 / (y * (y + (m : ℝ)))) =
      (m : ℝ) * ((m : ℝ) / (y * (y + (m : ℝ)))) by ring]
  rw [stage1DriftLB, show (1 + 2 * (B : ℝ) * (m : ℝ)) / (2 * (k0 : ℝ) + 1) ^ 2 =
    (1 + 2 * (B : ℝ) * (m : ℝ)) * (1 / (2 * (k0 : ℝ) + 1) ^ 2) by ring]
  refine (mul_le_mul_of_nonneg_left
    (hrat.trans (mul_le_mul_of_nonneg_left hsum_f (by positivity))) (by positivity)).trans_eq ?_
  rw [← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f, A]; ring

private lemma stage1_var_sum_le {m k0 B : ℕ} (hm : 1 ≤ m) (hk0 : 1 ≤ k0) (hB : B ≤ k0) :
    ∑ j ∈ Finset.range (2 * m),
        ((1 + 2 * (B : ℝ) * (m : ℝ)) *
          (1 + 2 * ((k0 - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ))) /
          (2 + 2 * (k0 : ℝ) * (m : ℝ) + (j : ℝ)) ^ 2 ≤
      stage1VarUB k0 B m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk0_pos : (0 : ℝ) < k0 := Nat.cast_pos.mpr hk0
  set A : ℝ := 2 + 2 * (k0 : ℝ) * (m : ℝ)
  set W : ℝ := 1 + 2 * (B : ℝ) * (m : ℝ)
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have hpt : ∀ j ∈ Finset.range (2 * m),
      (1 + 2 * ((k0 - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ)) / (A + (j : ℝ)) ≤
        ((k0 + 1 - B : ℕ) : ℝ) / ((k0 : ℝ) + 1) := by
    intro j hj
    have hj_le : (j : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hAj_pos : 0 < A + (j : ℝ) := by dsimp [A]; positivity
    rw [Nat.cast_sub hB, Nat.cast_sub (by omega : B ≤ k0 + 1), Nat.cast_add, Nat.cast_one,
      div_le_div_iff₀ hAj_pos (by positivity)]
    have hdiff : ((k0 : ℝ) + 1 - (B : ℝ)) * (A + (j : ℝ)) -
        (1 + 2 * ((k0 : ℝ) - (B : ℝ)) * (m : ℝ) + (j : ℝ)) * ((k0 : ℝ) + 1) =
        ((k0 : ℝ) + 1 - (B : ℝ)) + (B : ℝ) * (2 * (m : ℝ) - 1 - (j : ℝ)) := by
      dsimp [A]; ring
    have hB_le_real : (B : ℝ) ≤ k0 := by exact_mod_cast hB
    have hmul_nn : 0 ≤ (B : ℝ) * (2 * (m : ℝ) - 1 - (j : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg B) (by linarith)
    linarith
  have hstep1 : ∑ j ∈ Finset.range (2 * m),
      (W * (1 + 2 * ((k0 - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ))) / (A + (j : ℝ)) ^ 2 ≤
      W * (((k0 + 1 - B : ℕ) : ℝ) / ((k0 : ℝ) + 1)) *
        ∑ j ∈ Finset.range (2 * m), (1 / (A + (j : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hAj_pos : 0 < A + (j : ℝ) := by dsimp [A]; positivity
    rw [show (W * (1 + 2 * ((k0 - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ))) / (A + (j : ℝ)) ^ 2 =
      W * ((1 + 2 * ((k0 - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ)) / (A + (j : ℝ))) *
        (1 / (A + (j : ℝ))) by field_simp [hAj_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpt j hj) hW_nn) (by positivity)
  have hharm : ∑ j ∈ Finset.range (2 * m), (1 / (A + (j : ℝ))) ≤
      (4 * (k0 : ℝ) + 1) / (2 * (k0 : ℝ) * (2 * (k0 : ℝ) + 1)) := by
    rw [Nat.two_mul m, Finset.sum_range_add]
    have hb1 : ∑ j ∈ Finset.range m, (1 / (A + (j : ℝ))) ≤ 1 / (2 * (k0 : ℝ)) := by
      calc ∑ j ∈ Finset.range m, (1 / (A + (j : ℝ)))
          ≤ ∑ _j ∈ Finset.range m, (1 / (2 * (k0 : ℝ) * (m : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le (by positivity)
              (by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = (m : ℝ) / (2 * (k0 : ℝ) * (m : ℝ)) := by simp [div_eq_mul_inv]
        _ = 1 / (2 * (k0 : ℝ)) := by field_simp [hm_pos.ne', hk0_pos.ne']
    have hb2 : ∑ j ∈ Finset.range m, (1 / (A + ((m + j : ℕ) : ℝ))) ≤
        1 / (2 * (k0 : ℝ) + 1) := by
      calc ∑ j ∈ Finset.range m, (1 / (A + ((m + j : ℕ) : ℝ)))
          ≤ ∑ _j ∈ Finset.range m, (1 / ((2 * (k0 : ℝ) + 1) * (m : ℝ))) :=
            Finset.sum_le_sum fun j _ ↦ one_div_le_one_div_of_le (by positivity)
              (by dsimp [A]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
        _ = (m : ℝ) / ((2 * (k0 : ℝ) + 1) * (m : ℝ)) := by simp [div_eq_mul_inv]
        _ = 1 / (2 * (k0 : ℝ) + 1) := by field_simp [hm_pos.ne']
    linarith [show 1 / (2 * (k0 : ℝ)) + 1 / (2 * (k0 : ℝ) + 1) =
      (4 * (k0 : ℝ) + 1) / (2 * (k0 : ℝ) * (2 * (k0 : ℝ) + 1)) by
      field_simp [hk0_pos.ne']; ring]
  refine (hstep1.trans (mul_le_mul_of_nonneg_left hharm (by positivity))).trans_eq ?_
  dsimp [stage1VarUB, W]; field_simp [hk0_pos.ne']

private lemma stage1_exponent_ge_log {K m k0 B : ℕ} {L : ℝ}
    (hK : 2 ≤ K) (hk0 : 1 ≤ k0) (hkK : k0 < K) (hB : B ≤ k0)
    (hL : (3 / 2 : ℝ) ≤ L) (hm : 30 * (K : ℝ) ^ 3 * L ≤ (m : ℝ)) :
    0 < stage1Tau k0 B m ∧
      stage1Tau k0 B m < (m : ℝ) * stage1ThrVal k0 B + stage1DriftLB k0 B m ∧
      0 < stage1VarUB k0 B m ∧
      L ≤ (stage1Tau k0 B m) ^ 2 / (2 * (stage1VarUB k0 B m + stage1Tau k0 B m / 3)) := by
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hk0_real : (1 : ℝ) ≤ k0 := by exact_mod_cast hk0
  have hkK_real : (k0 : ℝ) + 1 ≤ K := by exact_mod_cast hkK
  have hK2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
    simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
  have hm_ge : 360 ≤ (m : ℝ) := by nlinarith
  have hm_ge_KL : 30 * (K : ℝ) ^ 2 * ((k0 : ℝ) + 1) * L ≤ (m : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hkK_real (sq_nonneg (K : ℝ))
    nlinarith [show (K : ℝ) ^ 2 * (K : ℝ) = (K : ℝ) ^ 3 by ring]
  have hm_div : 120 * L ≤ (m : ℝ) / ((k0 : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hk1_pos : (0 : ℝ) < (k0 + 1 - B : ℕ) := Nat.cast_pos.mpr (by omega)
  have hvar_pos : 0 < stage1VarUB k0 B m := by unfold stage1VarUB; positivity
  suffices hmain : 0 < (m : ℝ) * stage1ThrVal k0 B + stage1DriftLB k0 B m ∧
      (16 / 3 : ℝ) * L ≤ stage1Tau k0 B m ∧
      (16 / 7 : ℝ) * stage1VarUB k0 B m * L ≤ (stage1Tau k0 B m) ^ 2 by
    rcases hmain with ⟨hraw_pos, hτL, hvL⟩
    have hτ_pos : 0 < stage1Tau k0 B m := by unfold stage1Tau; linarith
    have hτ_lt : stage1Tau k0 B m < (m : ℝ) * stage1ThrVal k0 B + stage1DriftLB k0 B m := by
      unfold stage1Tau; linarith
    refine ⟨hτ_pos, hτ_lt, hvar_pos, ?_⟩
    rw [le_div_iff₀ (by positivity)]
    have h1 : (2 / 3 : ℝ) * stage1Tau k0 B m * L ≤ (1 / 8 : ℝ) * (stage1Tau k0 B m) ^ 2 := by
      nlinarith
    linarith
  by_cases hB0 : B = 0
  · rw [hB0]
    have hthr : stage1ThrVal k0 0 = 1 / (5 * ((k0 : ℝ) + 1)) := by simp [stage1ThrVal]
    have hdr_pos : 0 < stage1DriftLB k0 0 m := by unfold stage1DriftLB; positivity
    have hdiv5 : (m : ℝ) / (5 * ((k0 : ℝ) + 1)) =
        (1 / 5 : ℝ) * ((m : ℝ) / ((k0 : ℝ) + 1)) := by
      have hk1_ne : (k0 : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1_ne]
    have hraw_ge : (m : ℝ) / (5 * ((k0 : ℝ) + 1)) ≤
        (m : ℝ) * stage1ThrVal k0 0 + stage1DriftLB k0 0 m := by
      rw [hthr]; ring_nf; linarith
    have hτ_ge : 23 * L ≤ stage1Tau k0 0 m := by unfold stage1Tau; linarith
    have hv_le : stage1VarUB k0 0 m ≤ 1 := by
      unfold stage1VarUB
      simp only [Nat.sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add,
        Nat.cast_one]
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg ((k0 : ℝ) - 1)]
    have hm_div_pos : 0 < (m : ℝ) / (5 * ((k0 : ℝ) + 1)) := by positivity
    exact ⟨by linarith, by linarith, by nlinarith⟩
  · by_cases hBk : B = k0
    · rw [hBk]
      have hk0_ne : k0 ≠ 0 := by omega
      have hthr : stage1ThrVal k0 k0 = -1 / (5 * ((k0 : ℝ) + 1)) := by
        simp [stage1ThrVal, hk0_ne]
      have hdr_ge : 2 * (k0 : ℝ) * (m : ℝ) / (2 * (k0 : ℝ) + 1) ^ 2 ≤
          stage1DriftLB k0 k0 m := by
        unfold stage1DriftLB
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hrat_gap : 11 / (45 * ((k0 : ℝ) + 1)) ≤
          2 * (k0 : ℝ) / (2 * (k0 : ℝ) + 1) ^ 2 - 1 / (5 * ((k0 : ℝ) + 1)) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hpoly : (2 * (k0 : ℝ) * (5 * ((k0 : ℝ) + 1)) - (2 * (k0 : ℝ) + 1) ^ 2 * 1) *
            (45 * ((k0 : ℝ) + 1)) -
            11 * ((2 * (k0 : ℝ) + 1) ^ 2 * (5 * ((k0 : ℝ) + 1))) =
            50 * ((k0 : ℝ) + 1) * ((k0 : ℝ) - 1) * ((k0 : ℝ) + 2) := by ring
        have hnn : 0 ≤ 50 * ((k0 : ℝ) + 1) * ((k0 : ℝ) - 1) * ((k0 : ℝ) + 2) :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
        linarith
      have hgap : 11 * (m : ℝ) / (45 * ((k0 : ℝ) + 1)) ≤
          2 * (k0 : ℝ) * (m : ℝ) / (2 * (k0 : ℝ) + 1) ^ 2 -
            (m : ℝ) / (5 * ((k0 : ℝ) + 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hrat_gap (Nat.cast_nonneg m)
        linarith [show (m : ℝ) * (11 / (45 * ((k0 : ℝ) + 1))) =
            11 * (m : ℝ) / (45 * ((k0 : ℝ) + 1)) by ring,
          show (m : ℝ) * (2 * (k0 : ℝ) / (2 * (k0 : ℝ) + 1) ^ 2 -
            1 / (5 * ((k0 : ℝ) + 1))) =
            2 * (k0 : ℝ) * (m : ℝ) / (2 * (k0 : ℝ) + 1) ^ 2 -
              (m : ℝ) / (5 * ((k0 : ℝ) + 1)) by ring]
      have hraw_ge : 11 * (m : ℝ) / (45 * ((k0 : ℝ) + 1)) ≤
          (m : ℝ) * stage1ThrVal k0 k0 + stage1DriftLB k0 k0 m := by
        have hrew : (m : ℝ) * (-1 / (5 * ((k0 : ℝ) + 1))) =
            -((m : ℝ) / (5 * ((k0 : ℝ) + 1))) := by ring
        rw [hthr, hrew]
        linarith
      set Q : ℝ := (m : ℝ) / ((k0 : ℝ) + 1)
      have hQ_ge : 120 * L ≤ Q := hm_div
      have h11Q : 11 * (m : ℝ) / (45 * ((k0 : ℝ) + 1)) = (11 / 45 : ℝ) * Q := by
        dsimp [Q]
        have hk1_ne : (k0 : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1_ne]
      have hτ_ge : (341 / 1440 : ℝ) * Q ≤ stage1Tau k0 k0 m := by
        unfold stage1Tau
        linarith
      have hv_le : stage1VarUB k0 k0 m ≤ (21 / 10 : ℝ) * Q := by
        unfold stage1VarUB
        rw [show k0 + 1 - k0 = 1 by omega, Nat.cast_one, one_mul, div_le_iff₀ (by positivity)]
        have hrhs : (21 / 10 : ℝ) * Q *
            (2 * (k0 : ℝ) * ((k0 : ℝ) + 1) * (2 * (k0 : ℝ) + 1)) =
            (21 / 10 : ℝ) * (m : ℝ) * (2 * (k0 : ℝ) * (2 * (k0 : ℝ) + 1)) := by
          dsimp [Q]; have hk1_ne : (k0 : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hk1_ne]
        rw [hrhs]; nlinarith
      have hraw_pos : 0 < (m : ℝ) * stage1ThrVal k0 k0 + stage1DriftLB k0 k0 m := by
        have : 0 < 11 * (m : ℝ) / (45 * ((k0 : ℝ) + 1)) := by positivity
        linarith
      exact ⟨hraw_pos, by linarith, by nlinarith⟩
    · have hB1 : 1 ≤ B := by omega
      have hB_real : (1 : ℝ) ≤ B := by exact_mod_cast hB1
      have hthr : stage1ThrVal k0 B = 0 := by simp [stage1ThrVal, hB0, hBk]
      obtain ⟨W, hW_def⟩ : ∃ W : ℝ, W = 1 + 2 * (B : ℝ) * (m : ℝ) := ⟨_, rfl⟩
      obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = 2 * (k0 : ℝ) + 1 := ⟨_, rfl⟩
      have hW_pos : 0 < W := by rw [hW_def]; positivity
      have hD_pos : 0 < D := by rw [hD_def]; positivity
      have hW_gt : 2 * (B : ℝ) * (m : ℝ) ≤ W := by linarith [hW_def]
      have hraw_eq : (m : ℝ) * stage1ThrVal k0 B + stage1DriftLB k0 B m = W / D ^ 2 := by
        rw [hthr, mul_zero, zero_add, stage1DriftLB, ← hW_def, ← hD_def]
      have hτ_eq : stage1Tau k0 B m = (31 / 32 : ℝ) * (W / D ^ 2) := by
        rw [stage1Tau, hraw_eq]
      have hD_le_2K : D ≤ 2 * (K : ℝ) := by linarith [hD_def]
      have hτ_ge_L : (16 / 3 : ℝ) * L ≤ stage1Tau k0 B m := by
        rw [hτ_eq]
        have hden_le : D ^ 2 ≤ 4 * (K : ℝ) ^ 2 := by nlinarith [hD_pos, hD_le_2K]
        have h1 : W / (4 * (K : ℝ) ^ 2) ≤ W / D ^ 2 :=
          div_le_div_of_nonneg_left hW_pos.le (by positivity) hden_le
        have h2 : 30 * L ≤ W / (4 * (K : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [hW_def, hB_real, show (K : ℝ) ^ 3 = (K : ℝ) * (K : ℝ) ^ 2 by ring]
        linarith
      have hv_le_W2 : stage1VarUB k0 B m ≤ W ^ 2 / (D * (m : ℝ)) := by
        rw [stage1VarUB, ← hW_def, ← hD_def, div_le_div_iff₀ (by positivity) (by positivity)]
        have hnum_le : ((k0 + 1 - B : ℕ) : ℝ) * (4 * (k0 : ℝ) + 1) ≤
            4 * (B : ℝ) * (k0 : ℝ) * ((k0 : ℝ) + 1) := by
          rw [Nat.cast_sub (by omega : B ≤ k0 + 1), Nat.cast_add, Nat.cast_one, ← sub_nonneg,
            show 4 * (B : ℝ) * (k0 : ℝ) * ((k0 : ℝ) + 1) -
              ((k0 : ℝ) + 1 - (B : ℝ)) * (4 * (k0 : ℝ) + 1) =
              ((B : ℝ) - 1) * (4 * (k0 : ℝ) ^ 2 + 8 * (k0 : ℝ) + 1) + 3 * (k0 : ℝ) by ring]
          exact add_nonneg (mul_nonneg (sub_nonneg.mpr hB_real) (by positivity)) (by positivity)
        have hstep_a :
            W * (((k0 + 1 - B : ℕ) : ℝ) * (4 * (k0 : ℝ) + 1)) * (D * (m : ℝ)) ≤
              W * (4 * (B : ℝ) * (k0 : ℝ) * ((k0 : ℝ) + 1)) * (D * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hW_pos.le) (by positivity)
        have hstep_b :
            W * (4 * (B : ℝ) * (k0 : ℝ) * ((k0 : ℝ) + 1)) * (D * (m : ℝ)) =
              (2 * (B : ℝ) * (m : ℝ) * W) * (2 * (k0 : ℝ) * ((k0 : ℝ) + 1) * D) := by ring
        have hstep_c : 2 * (B : ℝ) * (m : ℝ) * W ≤ W ^ 2 := by
          simpa only [sq] using mul_le_mul_of_nonneg_right hW_gt hW_pos.le
        exact hstep_a.trans (hstep_b.le.trans
          (mul_le_mul_of_nonneg_right hstep_c (by positivity)))
      refine ⟨by rw [hraw_eq]; positivity, hτ_ge_L, ?_⟩
      rw [hτ_eq]
      have hL_pos : 0 < L := by linarith
      have hvL_le : (16 / 7 : ℝ) * stage1VarUB k0 B m * L ≤
          (16 / 7 : ℝ) * L * W ^ 2 / (D * (m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hv_le_W2 (by norm_num : (0 : ℝ) ≤ 16 / 7)) hL_pos.le
        exact hmul.trans_eq (by ring)
      have hcube_le : D ^ 3 ≤ 8 * (K : ℝ) ^ 3 := by
        simpa only [show (2 * (K : ℝ)) ^ 3 = 8 * (K : ℝ) ^ 3 by ring] using
          pow_le_pow_left₀ hD_pos.le hD_le_2K 3
      have h16384 : (16 / 7 : ℝ) * L * D ^ 3 ≤ (961 / 1024 : ℝ) * (m : ℝ) := by
        have h1 : (16 / 7 : ℝ) * L * D ^ 3 ≤ (128 / 7 : ℝ) * ((K : ℝ) ^ 3 * L) :=
          (mul_le_mul_of_nonneg_left hcube_le (by positivity)).trans_eq (by ring)
        have h2 : (128 / 7 : ℝ) * ((K : ℝ) ^ 3 * L) ≤
            (961 * 30 / 1024 : ℝ) * ((K : ℝ) ^ 3 * L) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        have h3 : (961 * 30 / 1024 : ℝ) * ((K : ℝ) ^ 3 * L) ≤
            (961 / 1024 : ℝ) * (m : ℝ) := by
          rw [show (961 * 30 / 1024 : ℝ) * ((K : ℝ) ^ 3 * L) =
            (961 / 1024 : ℝ) * (30 * (K : ℝ) ^ 3 * L) by ring]
          exact mul_le_mul_of_nonneg_left hm (by norm_num)
        exact h1.trans (h2.trans h3)
      have hm_pos : (0 : ℝ) < m := by linarith
      have hsq : ((31 / 32 : ℝ) * (W / D ^ 2)) ^ 2 =
          (961 / 1024 : ℝ) * W ^ 2 / D ^ 4 := by
        field_simp [hD_pos.ne']; ring
      refine hvL_le.trans ?_
      rw [hsq, div_le_div_iff₀ (mul_pos hD_pos hm_pos) (pow_pos hD_pos 4)]
      calc (16 / 7 : ℝ) * L * W ^ 2 * D ^ 4
          = W ^ 2 * D * ((16 / 7 : ℝ) * L * D ^ 3) := by ring
        _ ≤ W ^ 2 * D * ((961 / 1024 : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h16384 (by positivity)
        _ = (961 / 1024 : ℝ) * W ^ 2 * (D * (m : ℝ)) := by ring

section TrajectoryIdentification

variable {K : ℕ} [NeZero K]

private lemma stage1Y_sum_zero_obsPrefix {H : ℕ} (hm : 1 ≤ stage1RoundLen K H)
    (hH₀ : stage1Horizon K H ≤ H) (ω : BanditHist K H) :
    (stage1RoundLen K H : ℝ) *
        (stage1Y1 (stage1RoundLen K H) (obsPrefix (prefixProj H H le_rfl ω)) 0 +
          stage1Y2 (stage1RoundLen K H) (obsPrefix (prefixProj H H le_rfl ω)) 0) =
      ∑ j ∈ Finset.range (2 * stage1RoundLen K H), complianceBit (trajChi H (j + 1) ω) := by
  set m := stage1RoundLen K H
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m_le : 2 * m ≤ H := by
    rw [stage1Horizon_def] at hH₀
    simpa only [mul_one] using (Nat.mul_le_mul_left (2 * m) (NeZero.one_le : 1 ≤ K)).trans hH₀
  rw [stage1Y1_def, stage1Y2_def]
  have hy1 : (∑ j ∈ Finset.range m,
      if h : 2 * m * (0 : Fin K).1 + j < H then
        complianceBit (obsPrefix (prefixProj H H le_rfl ω) ⟨_, h⟩).2.1 else 0) =
      ∑ j ∈ Finset.range m, complianceBit (trajChi H (j + 1) ω) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    simp only [Fin.val_zero, mul_zero, zero_add]
    have hlt : j < H := by omega
    simp only [hlt, ↓reduceDIte]
    exact congrArg complianceBit (congrArg Prod.fst (congrArg Prod.snd
      (obsPrefix_prefixProj_apply (le_rfl : H ≤ H) ω ⟨j, hlt⟩)))
  have hy2 : (∑ j ∈ Finset.range m,
      if h : 2 * m * (0 : Fin K).1 + m + j < H then
        complianceBit (obsPrefix (prefixProj H H le_rfl ω) ⟨_, h⟩).2.1 else 0) =
      ∑ j ∈ Finset.range m, complianceBit (trajChi H (m + j + 1) ω) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    simp only [Fin.val_zero, mul_zero, zero_add]
    have hlt : m + j < H := by omega
    simp only [hlt, ↓reduceDIte]
    exact congrArg complianceBit (congrArg Prod.fst (congrArg Prod.snd
      (obsPrefix_prefixProj_apply (le_rfl : H ≤ H) ω ⟨m + j, hlt⟩)))
  rw [hy1, hy2, Nat.two_mul m, Finset.sum_range_add]
  field_simp [hm_ne]

private lemma stage1Delta_obsPrefix {H : ℕ} (hm : 1 ≤ stage1RoundLen K H)
    (hH₀ : stage1Horizon K H ≤ H) (k : Fin K) (ω : BanditHist K H) :
    (stage1RoundLen K H : ℝ) *
        stage1Delta (stage1RoundLen K H) (obsPrefix (prefixProj H H le_rfl ω)) k =
      (∑ j ∈ Finset.range (stage1RoundLen K H),
          complianceBit (trajChi H (2 * stage1RoundLen K H * k.1 + stage1RoundLen K H + j + 1) ω)) -
        ∑ j ∈ Finset.range (stage1RoundLen K H),
          complianceBit (trajChi H (2 * stage1RoundLen K H * k.1 + j + 1) ω) := by
  set m := stage1RoundLen K H
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hblk_le : 2 * m * (k.1 + 1) ≤ H := by
    rw [stage1Horizon_def] at hH₀
    exact (Nat.mul_le_mul_left (2 * m) k.isLt).trans hH₀
  rw [stage1Delta_def, stage1Y2_def, stage1Y1_def]
  have hy1 : (∑ j ∈ Finset.range m,
      if h : 2 * m * k.1 + j < H then
        complianceBit (obsPrefix (prefixProj H H le_rfl ω) ⟨_, h⟩).2.1 else 0) =
      ∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * k.1 + j + 1) ω) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hlt : 2 * m * k.1 + j < H := by nlinarith
    simp only [hlt, ↓reduceDIte]
    exact congrArg complianceBit (congrArg Prod.fst (congrArg Prod.snd
      (obsPrefix_prefixProj_apply (le_rfl : H ≤ H) ω ⟨_, hlt⟩)))
  have hy2 : (∑ j ∈ Finset.range m,
      if h : 2 * m * k.1 + m + j < H then
        complianceBit (obsPrefix (prefixProj H H le_rfl ω) ⟨_, h⟩).2.1 else 0) =
      ∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * k.1 + m + j + 1) ω) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hlt : 2 * m * k.1 + m + j < H := by nlinarith
    simp only [hlt, ↓reduceDIte]
    exact congrArg complianceBit (congrArg Prod.fst (congrArg Prod.snd
      (obsPrefix_prefixProj_apply (le_rfl : H ≤ H) ω ⟨_, hlt⟩)))
  rw [hy1, hy2]; field_simp [hm_ne]

private lemma prob_stage1_round0_fail_le (E : TrustAwareBanditEnv K) (hK : 2 ≤ K)
    {H : ℕ} (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) :
    let m := stage1RoundLen K H
    let obs := fun ω : BanditHist K H ↦ obsPrefix (prefixProj H H le_rfl ω)
    (banditTrajMeasure E (trustAwareUCBPolicy K H) H).real {ω |
        (∀ s < 2 * m * K, trajPm H (s + 1) ω = stage1Arm m s) ∧
        estTrustSetPrefix m (obs ω) 1 ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < 1)} ≤
      1 / (H : ℝ) := by
  intro m obs
  obtain ⟨hm120, hH480, hlog8⟩ := stage1RoundLen_ge_of_le_horizon hK hH hH₀
  have hm1 : 1 ≤ m := by omega
  have hm30 : 30 ≤ m := by omega
  have h2m_pos : 1 ≤ 2 * m := by omega
  have h2m_le : 2 * m ≤ H := by rw [stage1Horizon_def] at hH₀; nlinarith
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  let pol := trustAwareUCBPolicy K H
  let μ := banditTrajMeasure E pol H
  let sgn : ℝ := if (0 : Fin K) ∈ E.trustSet then -1 else 1
  let c : ℕ → ℝ := fun s ↦ if s < 2 * m then sgn else 0
  have hc_bdd : ∀ s < H, |c s| ≤ 1 := fun s _ ↦ by dsimp [c, sgn]; split_ifs <;> norm_num
  have hv_pos : (0 : ℝ) < (m : ℝ) / 3 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr hm1; positivity
  have hfr := prob_det_weighted_compliance_sum_gt_and_sum_le_exp E pol c hc_bdd h2m_pos h2m_le
    (by positivity : (0 : ℝ) ≤ (m : ℝ) / 7) hv_pos
  have hsub :
      {ω : BanditHist K H |
        (∀ s < 2 * m * K, trajPm H (s + 1) ω = stage1Arm m s) ∧
        estTrustSetPrefix m (obs ω) 1 ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < 1)} ⊆
      {ω | (m : ℝ) / 7 < ∑ s ∈ Finset.range (2 * m),
            c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
          ∑ s ∈ Finset.range (2 * m),
            (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤
              (m : ℝ) / 3} := by
    rintro ω ⟨hsched, hne⟩
    have hK_pos : 0 < K := by omega
    have hk0_eq : (⟨0, hK_pos⟩ : Fin K) = 0 := rfl
    have hstep0 := estTrustSetPrefix_succ_of_lt m (obs ω) hK_pos
    simp only [estTrustSetPrefix_zero, ↓reduceIte, hk0_eq] at hstep0
    have hfilt0 : (E.trustSet.filter fun a : Fin K ↦ a.1 < 1) =
        if (0 : Fin K) ∈ E.trustSet then insert 0 ∅ else ∅ := by
      have hf := filter_val_lt_succ E.trustSet hK_pos
      simpa only [zero_add, hk0_eq, Finset.filter_false_of_mem (fun _ _ ↦ Nat.not_lt_zero _)]
        using hf
    have hsum_chi : (m : ℝ) * (stage1Y1 m (obs ω) 0 + stage1Y2 m (obs ω) 0) =
        ∑ j ∈ Finset.range (2 * m), complianceBit (trajChi H (j + 1) ω) :=
      stage1Y_sum_zero_obsPrefix hm1 hH₀ ω
    have hharm := sum_range_one_div_add_two_le hm30
    have ht_eq : ∀ j ∈ Finset.range (2 * m), trajTrust E H (j + 1) ω =
        if (0 : Fin K) ∈ E.trustSet then ((j : ℝ) + 1) / ((j : ℝ) + 2)
        else 1 / ((j : ℝ) + 2) := by
      intro j hj
      rw [trajTrust_def]
      have h1 := stage1_trustLevel_eq E.trustSet (a_pm := fun t ↦ trajPm H t ω) hm1 hsched 0
        (Finset.mem_range.mp hj)
      simpa only [Fin.val_zero, mul_zero, zero_add, add_zero, trustPrefixCount_zero, Nat.cast_zero,
        show (2 : ℝ) + (j : ℝ) = (j : ℝ) + 2 by ring,
        show (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 by ring] using h1
    have hvar : ∑ s ∈ Finset.range (2 * m),
        (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤ (m : ℝ) / 3 := by
      refine (Finset.sum_le_sum fun s hs ↦ ?_).trans hharm
      have hs_lt : s < 2 * m := Finset.mem_range.mp hs
      have hc2 : (c s) ^ 2 = 1 := by dsimp [c, sgn]; simp only [hs_lt, ↓reduceIte]; split_ifs <;>
        norm_num
      rw [hc2, one_mul, ht_eq s hs]
      have hs2_pos : (0 : ℝ) < (s : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) s]
      split_ifs
      · rw [show 1 - ((s : ℝ) + 1) / ((s : ℝ) + 2) = 1 / ((s : ℝ) + 2) by
          field_simp [hs2_pos.ne']; ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hs2_pos).mpr (by linarith))
      · exact mul_le_of_le_one_right (by positivity)
          (by linarith [show (0 : ℝ) ≤ 1 / ((s : ℝ) + 2) by positivity])
    refine ⟨?_, hvar⟩
    have hm_real : (120 : ℝ) ≤ m := by exact_mod_cast hm120
    by_cases h0T : (0 : Fin K) ∈ E.trustSet
    · have hcond_false : ¬ ((1 / 2 : ℝ) ≤ stage1Y1 m (obs ω) 0 + stage1Y2 m (obs ω) 0) := by
        intro hge
        rw [hstep0, hfilt0] at hne
        simp only [hge, h0T, ↓reduceIte] at hne
        exact hne rfl
      push Not at hcond_false
      have hchi_lt :
          ∑ j ∈ Finset.range (2 * m), complianceBit (trajChi H (j + 1) ω) < (m : ℝ) / 2 := by
        have hmul := mul_lt_mul_of_pos_left hcond_false (by linarith : (0 : ℝ) < m)
        linarith
      have hsum_t :
          (5 / 3 : ℝ) * (m : ℝ) ≤ ∑ j ∈ Finset.range (2 * m), trajTrust E H (j + 1) ω := by
        have hteq : ∑ j ∈ Finset.range (2 * m), trajTrust E H (j + 1) ω =
            ∑ j ∈ Finset.range (2 * m), (1 - 1 / ((j : ℝ) + 2)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [ht_eq j hj]
            simp only [h0T, ↓reduceIte]
            have hj2 : (j : ℝ) + 2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j]
            field_simp [hj2]; ring
        rw [hteq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one, Nat.cast_mul, Nat.cast_ofNat]
        linarith
      have hc_eq : ∑ s ∈ Finset.range (2 * m),
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) =
          (∑ s ∈ Finset.range (2 * m), trajTrust E H (s + 1) ω) -
            ∑ s ∈ Finset.range (2 * m), complianceBit (trajChi H (s + 1) ω) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ by
          simp [c, sgn, Finset.mem_range.mp hs, h0T]
      rw [hc_eq]; linarith
    · have hcond_true : (1 / 2 : ℝ) ≤ stage1Y1 m (obs ω) 0 + stage1Y2 m (obs ω) 0 := by
        by_contra hlt
        rw [hstep0, hfilt0] at hne
        simp only [hlt, h0T, ↓reduceIte] at hne
        exact hne rfl
      have hchi_ge :
          (m : ℝ) / 2 ≤ ∑ j ∈ Finset.range (2 * m), complianceBit (trajChi H (j + 1) ω) := by
        have hmul := mul_le_mul_of_nonneg_left hcond_true (by linarith : (0 : ℝ) ≤ m)
        linarith
      have hsum_t :
          ∑ j ∈ Finset.range (2 * m), trajTrust E H (j + 1) ω ≤ (m : ℝ) / 3 := by
        have hteq : ∑ j ∈ Finset.range (2 * m), trajTrust E H (j + 1) ω =
            ∑ j ∈ Finset.range (2 * m), (1 / ((j : ℝ) + 2)) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [ht_eq j hj]; simp only [h0T, ↓reduceIte]
        rw [hteq]
        exact hharm
      have hc_eq : ∑ s ∈ Finset.range (2 * m),
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) =
          (∑ s ∈ Finset.range (2 * m), complianceBit (trajChi H (s + 1) ω)) -
            ∑ s ∈ Finset.range (2 * m), trajTrust E H (s + 1) ω := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s hs ↦ by
          simp [c, sgn, Finset.mem_range.mp hs, h0T]
      rw [hc_eq]; linarith
  have hexp_le :
      Real.exp (-((m : ℝ) / 7) ^ 2 / (2 * ((m : ℝ) / 3 + ((m : ℝ) / 7) / 3))) ≤
        1 / (H : ℝ) := by
    have hm_ge_log : 240 * Real.log (H : ℝ) ≤ (m : ℝ) := by
      have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
      have hK3 : (8 : ℝ) ≤ (K : ℝ) ^ 3 := by
        simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hK_real 3
      nlinarith [le_cast_stage1RoundLen K H]
    have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
    have hquot : Real.log (H : ℝ) ≤
        ((m : ℝ) / 7) ^ 2 / (2 * ((m : ℝ) / 3 + ((m : ℝ) / 7) / 3)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc Real.exp (-((m : ℝ) / 7) ^ 2 / (2 * ((m : ℝ) / 3 + ((m : ℝ) / 7) / 3)))
        ≤ Real.exp (-Real.log (H : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hquot)
      _ = 1 / (H : ℝ) := by rw [Real.exp_neg, Real.exp_log hH_pos, one_div]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hfr.trans hexp_le)

private lemma prob_stage1_round_pos_fail_le (E : TrustAwareBanditEnv K) (hK : 2 ≤ K)
    {H : ℕ} (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) {r : ℕ} (hr0 : 1 ≤ r) (hrK : r < K) :
    let m := stage1RoundLen K H
    let obs := fun ω : BanditHist K H ↦ obsPrefix (prefixProj H H le_rfl ω)
    (banditTrajMeasure E (trustAwareUCBPolicy K H) H).real {ω |
        (∀ s < 2 * m * K, trajPm H (s + 1) ω = stage1Arm m s) ∧
        estTrustSetPrefix m (obs ω) r = (E.trustSet.filter fun a : Fin K ↦ a.1 < r) ∧
        estTrustSetPrefix m (obs ω) (r + 1) ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < r + 1)} ≤
      1 / (H : ℝ) := by
  intro m obs
  obtain ⟨hm120, hH480, hlog8⟩ := stage1RoundLen_ge_of_le_horizon hK hH hH₀
  have hm1 : 1 ≤ m := by omega
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  let k : Fin K := ⟨r, hrK⟩
  let S_k : ℕ := trustPrefixCount E.trustSet k
  have hSk_le : S_k ≤ r := trustPrefixCount_le E.trustSet k
  let B : ℕ := if k ∈ E.trustSet then r - S_k else S_k
  have hB_le : B ≤ r := by dsimp [B]; split_ifs <;> omega
  have hm_ge_log : 30 * (K : ℝ) ^ 3 * Real.log (H : ℝ) ≤ (m : ℝ) := le_cast_stage1RoundLen K H
  have hm_ge_30K3 : 30 * (K : ℝ) ^ 3 ≤ (m : ℝ) := by
    have : 0 ≤ (K : ℝ) ^ 3 := by positivity
    nlinarith
  obtain ⟨hτ_pos, hτ_lt, hv_pos, hexp_ge⟩ :=
    stage1_exponent_ge_log hK hr0 hrK hB_le hlog8 hm_ge_log
  let pol := trustAwareUCBPolicy K H
  let μ := banditTrajMeasure E pol H
  let sgn : ℝ := if k ∈ E.trustSet then -1 else 1
  let c : ℕ → ℝ := fun s ↦
    if 2 * m * r ≤ s ∧ s < 2 * m * r + m then -sgn
    else if 2 * m * r + m ≤ s ∧ s < 2 * m * r + 2 * m then sgn
    else 0
  have hc_bdd : ∀ s < H, |c s| ≤ 1 := fun s _ ↦ by dsimp [c, sgn]; split_ifs <;> norm_num
  have hn_end : 2 * m * r + 2 * m ≤ H := by
    rw [stage1Horizon_def] at hH₀
    calc 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
      _ ≤ 2 * m * K := Nat.mul_le_mul_left (2 * m) hrK
      _ ≤ H := hH₀
  have hn_pos : 1 ≤ 2 * m * r + 2 * m := by omega
  have hfr := prob_det_weighted_compliance_sum_gt_and_sum_le_exp E pol c hc_bdd hn_pos hn_end
    hτ_pos.le hv_pos
  have hsub :
      {ω : BanditHist K H |
        (∀ s < 2 * m * K, trajPm H (s + 1) ω = stage1Arm m s) ∧
        estTrustSetPrefix m (obs ω) r = (E.trustSet.filter fun a : Fin K ↦ a.1 < r) ∧
        estTrustSetPrefix m (obs ω) (r + 1) ≠
          (E.trustSet.filter fun a : Fin K ↦ a.1 < r + 1)} ⊆
      {ω | stage1Tau r B m < ∑ s ∈ Finset.range (2 * m * r + 2 * m),
            c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) ∧
          ∑ s ∈ Finset.range (2 * m * r + 2 * m),
            (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤
              stage1VarUB r B m} := by
    rintro ω ⟨hsched, hprev, hne⟩
    have hstep := estTrustSetPrefix_succ_of_lt m (obs ω) hrK
    have hr_ne0 : r ≠ 0 := by omega
    simp only [hr_ne0, ↓reduceIte, hprev] at hstep
    have hthr_eq : stage1Threshold k (E.trustSet.filter fun a : Fin K ↦ a.1 < r) =
        stage1ThrVal r S_k := by
      rw [stage1Threshold_eq_stage1ThrVal]
      have hcard : (E.trustSet.filter fun a : Fin K ↦ a.1 < r).card = S_k :=
        (trustPrefixCount_def E.trustSet k).symm
      rw [hcard]
    have hdelta_eq : (m : ℝ) * stage1Delta m (obs ω) k =
        (∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * r + m + j + 1) ω)) -
          ∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * r + j + 1) ω) :=
      stage1Delta_obsPrefix hm1 hH₀ k ω
    have ht_block : ∀ j < 2 * m, trajTrust E H (2 * m * r + j + 1) ω =
        if k ∈ E.trustSet then
          (1 + 2 * (m : ℝ) * (S_k : ℝ) + (j : ℝ)) / (2 + 2 * (r : ℝ) * (m : ℝ) + (j : ℝ))
        else
          (1 + 2 * (m : ℝ) * (S_k : ℝ)) / (2 + 2 * (r : ℝ) * (m : ℝ) + (j : ℝ)) := by
      intro j hj; rw [trajTrust_def]
      simpa only [show (k.1 : ℝ) = r from rfl, show 2 * (m : ℝ) * (r : ℝ) =
        2 * (r : ℝ) * (m : ℝ) by ring] using
        stage1_trustLevel_eq E.trustSet (a_pm := fun t ↦ trajPm H t ω) hm1 hsched k hj
    have hvar_split : ∑ s ∈ Finset.range (2 * m * r + 2 * m),
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) =
        ∑ j ∈ Finset.range (2 * m),
          ((1 + 2 * (B : ℝ) * (m : ℝ)) * (1 + 2 * ((r - B : ℕ) : ℝ) * (m : ℝ) + (j : ℝ))) /
            (2 + 2 * (r : ℝ) * (m : ℝ) + (j : ℝ)) ^ 2 := by
      rw [Finset.sum_range_add]
      have hzero : ∑ s ∈ Finset.range (2 * m * r),
          (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hs_lt : s < 2 * m * r := Finset.mem_range.mp hs
          have h1 : ¬ (2 * m * r ≤ s) := by linarith
          have h2 : ¬ (2 * m * r + m ≤ s) := by linarith
          simp [c, h1, h2]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 * m := Finset.mem_range.mp hj
      have hc2 : (c (2 * m * r + j)) ^ 2 = 1 := by
        dsimp [c, sgn]
        by_cases hjm : j < m
        · have h1 : 2 * m * r ≤ 2 * m * r + j ∧ 2 * m * r + j < 2 * m * r + m := by omega
          simp only [h1, and_self, ↓reduceIte]; split_ifs <;> norm_num
        · have h1 : ¬ (2 * m * r ≤ 2 * m * r + j ∧ 2 * m * r + j < 2 * m * r + m) := by omega
          have h2 : 2 * m * r + m ≤ 2 * m * r + j ∧ 2 * m * r + j < 2 * m * r + 2 * m := by omega
          simp only [h1, ↓reduceIte, h2, and_self]; split_ifs <;> norm_num
      rw [hc2, one_mul, ht_block j hj_lt]
      have hden_pos : (0 : ℝ) < 2 + 2 * (r : ℝ) * (m : ℝ) + (j : ℝ) := by positivity
      by_cases hkT : k ∈ E.trustSet
      · have hB_eq : B = r - S_k := by simp [B, hkT]
        have hrB : r - B = S_k := by omega
        simp only [hkT, ↓reduceIte, hrB]
        rw [hB_eq, Nat.cast_sub hSk_le]; field_simp [hden_pos.ne']; ring
      · have hB_eq : B = S_k := by simp [B, hkT]
        simp only [hkT, ↓reduceIte]
        rw [hB_eq, Nat.cast_sub hSk_le]; field_simp [hden_pos.ne']; ring
    have hvar_le : ∑ s ∈ Finset.range (2 * m * r + 2 * m),
        (c s) ^ 2 * (trajTrust E H (s + 1) ω * (1 - trajTrust E H (s + 1) ω)) ≤
          stage1VarUB r B m := by
      rw [hvar_split]; exact stage1_var_sum_le hm1 hr0 hB_le
    have hsum_split : ∑ s ∈ Finset.range (2 * m * r + 2 * m),
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) =
        sgn * ((m : ℝ) * stage1Delta m (obs ω) k -
          ((∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + m + j + 1) ω) -
            ∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + j + 1) ω)) := by
      rw [show 2 * m * r + 2 * m = (2 * m * r + m) + m by ring, Finset.sum_range_add,
        Finset.sum_range_add]
      have h0 : ∑ s ∈ Finset.range (2 * m * r),
          c s * (complianceBit (trajChi H (s + 1) ω) - trajTrust E H (s + 1) ω) = 0 :=
        Finset.sum_eq_zero fun s hs ↦ by
          have hs_lt : s < 2 * m * r := Finset.mem_range.mp hs
          have hn1 : ¬ (2 * m * r ≤ s) := by linarith
          have hn2 : ¬ (2 * m * r + m ≤ s) := by linarith
          simp [c, hn1, hn2]
      have h1 : ∑ j ∈ Finset.range m, c (2 * m * r + j) *
            (complianceBit (trajChi H (2 * m * r + j + 1) ω) -
              trajTrust E H (2 * m * r + j + 1) ω) =
          (-sgn) * ((∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * r + j + 1) ω)) -
            ∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + j + 1) ω) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hcond : 2 * m * r ≤ 2 * m * r + j ∧ 2 * m * r + j < 2 * m * r + m := by omega
        simp [c, hcond]
      have h2 : ∑ j ∈ Finset.range m, c (2 * m * r + m + j) *
            (complianceBit (trajChi H (2 * m * r + m + j + 1) ω) -
              trajTrust E H (2 * m * r + m + j + 1) ω) =
          sgn * ((∑ j ∈ Finset.range m, complianceBit (trajChi H (2 * m * r + m + j + 1) ω)) -
            ∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + m + j + 1) ω) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hcond1 : ¬ (2 * m * r + m + j < 2 * m * r + m) := by omega
        have hcond2 : 2 * m * r + m ≤ 2 * m * r + m + j ∧
            2 * m * r + m + j < 2 * m * r + 2 * m := by omega
        simp [c, hcond1, hcond2]
      rw [h0, zero_add, h1, h2]
      have := congrArg (sgn * ·) hdelta_eq
      linarith
    have hdrift_ge : stage1DriftLB r B m ≤
        (-sgn) * ((∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + m + j + 1) ω) -
          ∑ j ∈ Finset.range m, trajTrust E H (2 * m * r + j + 1) ω) := by
      refine (stage1_drift_sum_ge hK hr0 hrK hm_ge_30K3).trans_eq ?_
      symm
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < m := Finset.mem_range.mp hj
      have ht1 := ht_block j (by omega)
      have ht2 := ht_block (m + j) (by omega)
      rw [show 2 * m * r + (m + j) + 1 = 2 * m * r + m + j + 1 by omega, Nat.cast_add,
        show 2 + 2 * (r : ℝ) * (m : ℝ) + ((m : ℝ) + (j : ℝ)) =
          2 + 2 * (r : ℝ) * (m : ℝ) + (m : ℝ) + (j : ℝ) by ring] at ht2
      rw [ht1, ht2]
      have hd1 : (0 : ℝ) < 2 + 2 * (r : ℝ) * (m : ℝ) + (j : ℝ) := by positivity
      have hd2 : (0 : ℝ) < 2 + 2 * (r : ℝ) * (m : ℝ) + (m : ℝ) + (j : ℝ) := by positivity
      by_cases hkT : k ∈ E.trustSet
      · have hB_eq : B = r - S_k := by simp [B, hkT]
        simp only [sgn, hkT, ↓reduceIte, neg_neg, one_mul]
        rw [hB_eq, Nat.cast_sub hSk_le]; field_simp [hd1.ne', hd2.ne']; ring
      · have hB_eq : B = S_k := by simp [B, hkT]
        simp only [sgn, hkT, ↓reduceIte]
        rw [hB_eq]; field_simp [hd1.ne', hd2.ne']; ring
    refine ⟨?_, hvar_le⟩
    rw [hsum_split]
    have hfilt_succ := filter_val_lt_succ E.trustSet hrK
    change (E.trustSet.filter fun a : Fin K ↦ a.1 < r + 1) =
      if k ∈ E.trustSet then insert k (E.trustSet.filter fun a : Fin K ↦ a.1 < r)
      else E.trustSet.filter fun a : Fin K ↦ a.1 < r at hfilt_succ
    change estTrustSetPrefix m (obs ω) (r + 1) =
      if stage1Threshold k (E.trustSet.filter fun a : Fin K ↦ a.1 < r) ≤ stage1Delta m (obs ω) k
      then insert k (E.trustSet.filter fun a : Fin K ↦ a.1 < r)
      else E.trustSet.filter fun a : Fin K ↦ a.1 < r at hstep
    by_cases hkT : k ∈ E.trustSet
    · have hcond_false : ¬ (stage1ThrVal r S_k ≤ stage1Delta m (obs ω) k) := by
        intro hge
        rw [hstep, hthr_eq, hfilt_succ] at hne
        simp only [hge, hkT, ↓reduceIte] at hne
        exact hne rfl
      push Not at hcond_false
      have hB_sub : r - B = S_k := by dsimp [B]; simp only [hkT, ↓reduceIte]; omega
      rw [← hB_sub, stage1ThrVal_sub hr0 hB_le] at hcond_false
      have hmul := mul_lt_mul_of_pos_left hcond_false (Nat.cast_pos.mpr hm1 : (0 : ℝ) < m)
      have hsgn_eq : sgn = -1 := by simp [sgn, hkT]
      rw [hsgn_eq] at hdrift_ge ⊢
      linarith
    · have hcond_true : stage1ThrVal r S_k ≤ stage1Delta m (obs ω) k := by
        by_contra hlt
        rw [hstep, hthr_eq, hfilt_succ] at hne
        simp only [hlt, hkT, ↓reduceIte] at hne
        exact hne rfl
      have hB_eq : S_k = B := by simp [B, hkT]
      rw [hB_eq] at hcond_true
      have hmul := mul_le_mul_of_nonneg_left hcond_true (by positivity : (0 : ℝ) ≤ m)
      have hsgn_eq : sgn = 1 := by simp [sgn, hkT]
      rw [hsgn_eq] at hdrift_ge ⊢
      linarith
  have hexp_le :
      Real.exp (-(stage1Tau r B m) ^ 2 / (2 * (stage1VarUB r B m + stage1Tau r B m / 3))) ≤
        1 / (H : ℝ) := by
    calc Real.exp (-(stage1Tau r B m) ^ 2 / (2 * (stage1VarUB r B m + stage1Tau r B m / 3)))
        ≤ Real.exp (-Real.log (H : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hexp_ge)
      _ = 1 / (H : ℝ) := by rw [Real.exp_neg, Real.exp_log hH_pos, one_div]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hfr.trans hexp_le)

/-- **Stage 1 trust-set identification failure bound (Eq. (33),
`proof-ub.tex:226–231`)**: for every $K \ge 2$, $H \ge 2$, and `stage1Horizon K H ≤ H`, the
estimated trust set $\widehat{\mathcal{T}}$ produced by Stage 1 of Algorithm 1 equals the true
trust set $\mathcal{T}$ outside an event of probability at most $K / H$. -/
theorem prob_estimatedTrustSet_ne_le (E : TrustAwareBanditEnv K) (hK : 2 ≤ K)
    {H : ℕ} (hH : 2 ≤ H) (hH₀ : stage1Horizon K H ≤ H) :
    (banditTrajMeasure E (trustAwareUCBPolicy K H) H).real {ω |
        estTrustSet H (obsPrefix (prefixProj H H le_rfl ω)) ≠ E.trustSet} ≤
      (K : ℝ) / (H : ℝ) := by
  let m := stage1RoundLen K H
  let obs := fun ω : BanditHist K H ↦ obsPrefix (prefixProj H H le_rfl ω)
  let μ := banditTrajMeasure E (trustAwareUCBPolicy K H) H
  let schedSet : Set (BanditHist K H) :=
    {ω | ∀ s < 2 * m * K, trajPm H (s + 1) ω = stage1Arm m s}
  let roundFail : ℕ → Set (BanditHist K H) := fun r ↦
    {ω | ω ∈ schedSet ∧
      estTrustSetPrefix m (obs ω) r = (E.trustSet.filter fun a : Fin K ↦ a.1 < r) ∧
      estTrustSetPrefix m (obs ω) (r + 1) ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < r + 1)}
  have hH₀' : 2 * m * K ≤ H := (stage1Horizon_def K H) ▸ hH₀
  have hsched_ae : ∀ᵐ ω ∂μ, ω ∈ schedSet := by
    filter_upwards [ae_forall_stage1_trajPm_eq E H] with ω hω s hs
    exact hω s (hs.trans_le hH₀') ((stage1Horizon_def K H).symm ▸ hs)
  have hsched_compl_zero : μ.real schedSetᶜ = 0 := by
    have h0 : μ schedSetᶜ = 0 := ae_iff.mp hsched_ae
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  have hsub :
      {ω : BanditHist K H | estTrustSet H (obs ω) ≠ E.trustSet} ⊆
        schedSetᶜ ∪ ⋃ r ∈ Finset.range K, roundFail r := by
    intro ω hne
    by_cases hsch : ω ∈ schedSet
    · refine Or.inr ?_
      have hne_pref : estTrustSetPrefix m (obs ω) K ≠ E.trustSet := by
        have hmem : estTrustSet H (obs ω) ≠ E.trustSet := hne
        rwa [estTrustSet_def] at hmem
      have hexists : ∃ r ≤ K,
          estTrustSetPrefix m (obs ω) r ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < r) := by
        refine ⟨K, le_rfl, ?_⟩
        rwa [Finset.filter_eq_self.mpr fun a _ ↦ a.isLt]
      classical
      have hr₀_spec := Nat.find_spec hexists
      have hr₀_pos : 0 < Nat.find hexists := by
        by_contra h0
        have hr0 : Nat.find hexists = 0 := by omega
        have h2 := hr₀_spec.2
        rw [hr0] at h2
        simp at h2
      let r := Nat.find hexists - 1
      have hr_lt : r < K := by have := hr₀_spec.1; omega
      have hr_min := Nat.find_min hexists (m := r) (by omega)
      push Not at hr_min
      have hprev : estTrustSetPrefix m (obs ω) r =
          (E.trustSet.filter fun a : Fin K ↦ a.1 < r) := hr_min (by omega)
      have hr_succ : r + 1 = Nat.find hexists := by omega
      exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_range.mpr hr_lt,
        ⟨hsch, hprev, hr_succ ▸ hr₀_spec.2⟩⟩
    · exact Or.inl hsch
  calc μ.real {ω : BanditHist K H | estTrustSet H (obs ω) ≠ E.trustSet}
      ≤ μ.real (schedSetᶜ ∪ ⋃ r ∈ Finset.range K, roundFail r) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ μ.real schedSetᶜ + μ.real (⋃ r ∈ Finset.range K, roundFail r) :=
        measureReal_union_le _ _
    _ = μ.real (⋃ r ∈ Finset.range K, roundFail r) := by rw [hsched_compl_zero, zero_add]
    _ ≤ ∑ r ∈ Finset.range K, μ.real (roundFail r) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _r ∈ Finset.range K, (1 / (H : ℝ)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_lt : r < K := Finset.mem_range.mp hr
        rcases Nat.eq_zero_or_pos r with rfl | hr_pos
        · have hsub0 : roundFail 0 ⊆
              {ω | ω ∈ schedSet ∧
                estTrustSetPrefix m (obs ω) 1 ≠ (E.trustSet.filter fun a : Fin K ↦ a.1 < 1)} :=
            fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
          exact (measureReal_mono hsub0 (measure_ne_top μ _)).trans
            (prob_stage1_round0_fail_le E hK hH hH₀)
        · exact prob_stage1_round_pos_fail_le E hK hH hH₀ hr_pos hr_lt
    _ = (K : ℝ) / (H : ℝ) := by simp [div_eq_mul_inv]

end TrajectoryIdentification

end Stage1Identification

end Papers.arxiv_2410_03651

end
