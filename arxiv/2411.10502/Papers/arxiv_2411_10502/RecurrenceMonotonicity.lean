module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Andrews, "Strategies in a misère
   two-player tree search game", arXiv:2411.10502, https://arxiv.org/abs/2411.10502. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10502.RecurrenceConvergence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotonicity and Limits of the Path Recurrence Sequences

Proves Proposition 3.4 (`strictMonoOn_pathFirstSeq` and `strictMonoOn_pathSecondSeq` on `[9, ∞)`),
the inductive strategy-comparison error bound `one_sub_two_mul_limitConst_gt` for `k ≥ 10` (together
with sharpness counterexamples at `k = 3` and `k = 4` showing where the bound fails), and
Proposition 3.6 (`tendsto_pathFirstSeq` and `tendsto_pathSecondSeq` converging to `2 * limitConst`).

## Main declarations

- `two_sub_six_mul_limitConst_gt`, `pathFirstSeq_lt_succ`: repaired inductive error bound and
  strict monotonicity step for `(p_k)`.
- `two_sided_q_error_lt`, `pathSecondSeq_lt_succ`: repaired two-sided inductive error bound and
  strict monotonicity step for `(q_k)`.
- `strictMonoOn_pathFirstSeq`, `strictMonoOn_pathSecondSeq`: strict monotonicity of `(p_n)` and
  `(q_n)` for `n ≥ 9`.
- `one_sub_two_mul_limitConst_gt`, `one_sub_two_mul_limitConst_le_three`,
  `one_sub_two_mul_limitConst_le_four`: strategy-comparison error bound for `k ≥ 10` and its
  failure at `k = 3, 4`.
- `tendsto_pathFirstSeq`, `tendsto_pathSecondSeq`: limits `lim_{n → ∞} p_n = lim_{n → ∞} q_n = 2a`.

## Source correspondence

Formalizes Propositions 3.4 and 3.6 and the asymptotic error estimates in the proof of Proposition
3.5 of Ben Andrews, *Strategies in a misère two-player tree search game* (`arXiv:2411.10502`).

## Formalization Notes

- In Proposition 3.4 (`p_k` monotonicity), the paper omits the `1 / k` divisor in the
  `A_k - A_{k-1}` difference bound and drops the `p_{k+1}` error term, and writes
  `k^2 + 9k + 14` for `(k+2)^2 + 7(k+2) + 6` instead of `k^2 + 11k + 24`;
  `two_sub_six_mul_limitConst_gt` and `pathFirstSeq_lt_succ` prove the repaired two-sided
  inequality.
- In Proposition 3.4 (`q_k` monotonicity), the paper omits the `q_{k+1}` error term;
  `two_sided_q_error_lt` and `pathSecondSeq_lt_succ` prove the repaired two-sided inequality.
- In Proposition 3.5 (`F(2) - F(1)`), the paper miscomputes `A_{k-1}/k - A_{k-2}/(k-1)` as `a - 4`
  instead of `a` (giving `1 - 2(a - 4) ≈ 8.4` rather than `1 - 2a ≈ 0.40111`) and states
  `b_2 = 1 / 120` rather than `b_2 = 1 / 72`; the true inequality
  `1 - 2a > 2(b_{k-2}(k+5) + b_{k-3}(k+4))` fails at `k = 3` and `k = 4`
  (`one_sub_two_mul_limitConst_le_three`, `one_sub_two_mul_limitConst_le_four`) and holds for all
  `k ≥ 10` (`one_sub_two_mul_limitConst_gt`).
-/

@[expose] public section

namespace Papers.arxiv_2411_10502

open Filter Finset
open scoped Nat Topology

/-- Asymptotic quadratic approximation `a(k^2 + 7k + 6) - 2(k + 1)` to `pathWeightedSum k`. -/
noncomputable def approxSum (k : ℕ) : ℝ :=
  limitConst * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1)

/-- Definitional formula for `approxSum`. -/
theorem approxSum_def (k : ℕ) :
    approxSum k = limitConst * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1) := rfl

/-- Error bound `|pathWeightedSum k - approxSum k| ≤ b_{k-1}(k^2 + 7k + 6)` for `k ≥ 1`. -/
theorem abs_pathWeightedSum_sub_approxSum {k : ℕ} (hk : 1 ≤ k) :
    |pathWeightedSum k - approxSum k| ≤ bSeq (k - 1) * ((k : ℝ) ^ 2 + 7 * k + 6) := by
  rw [pathWeightedSum_def, pathWeightedSumRat_eq_aSeqRat k]
  have hcast : ((aSeqRat k * ((k : ℚ) ^ 2 + 7 * k + 6) - 2 * (k + 1 : ℚ) : ℚ) : ℝ) =
      aSeq k * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1) := by
    rw [aSeq_def]
    push_cast
    ring
  rw [hcast, approxSum]
  have hdiff : aSeq k * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1) -
      (limitConst * ((k : ℝ) ^ 2 + 7 * k + 6) - 2 * ((k : ℝ) + 1)) =
      -(limitConst - aSeq k) * ((k : ℝ) ^ 2 + 7 * k + 6) := by ring
  have hnonneg : (0 : ℝ) ≤ (k : ℝ) ^ 2 + 7 * k + 6 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    positivity
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hnonneg]
  exact mul_le_mul_of_nonneg_right (abs_limitConst_sub_aSeq_le_pred hk) hnonneg

/-- Shifted error bound `|pathWeightedSum (k - 1) - approxSum (k - 1)| ≤ b_{k-2}(k^2 + 5k)`
for `k ≥ 2`. -/
theorem abs_pathWeightedSum_pred_sub_approxSum {k : ℕ} (hk : 2 ≤ k) :
    |pathWeightedSum (k - 1) - approxSum (k - 1)| ≤ bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) := by
  have h := abs_pathWeightedSum_sub_approxSum (by omega : 1 ≤ k - 1)
  rw [show k - 1 - 1 = k - 2 by omega] at h
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [hcast] at h
  rwa [show ((k : ℝ) - 1) ^ 2 + 7 * ((k : ℝ) - 1) + 6 = (k : ℝ) ^ 2 + 5 * k by ring] at h

/-- First difference `approxSum k - approxSum (k - 1) = 2ak + (6a - 2)` for `k ≥ 1`. -/
theorem approxSum_sub_pred {k : ℕ} (hk : 1 ≤ k) :
    approxSum k - approxSum (k - 1) = 2 * limitConst * k + (6 * limitConst - 2) := by
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
  simp only [approxSum, hcast]
  ring

private lemma weighted_step_le {a b c d e : ℝ}
    (ha : a ≤ c * b) (hc : c * d ≤ e) (hb : 0 ≤ b) (hd : 0 ≤ d) : a * d ≤ b * e :=
  (mul_le_mul_of_nonneg_right ha hd).trans
    ((by ring : (c * b) * d = b * (c * d)).le.trans (mul_le_mul_of_nonneg_left hc hb))

/-- Two-step ratio bound `b_{m+2} ≤ (4 / (m + 4)) b_m`. -/
theorem bSeq_step_le (m : ℕ) : bSeq (m + 2) ≤ (4 / ((m : ℝ) + 4)) * bSeq m := by
  have h := bSeq_rec (by omega : 3 ≤ m + 3)
  rw [show m + 3 - 1 = m + 2 by rfl, show m + 3 - 3 = m by rfl] at h
  convert h using 2
  push_cast
  ring

private lemma bSeq_pred_step_le {k : ℕ} (hk : 2 ≤ k) :
    bSeq k ≤ (4 / ((k : ℝ) + 2)) * bSeq (k - 2) := by
  have h := bSeq_step_le (k - 2)
  rw [show k - 2 + 2 = k by omega, Nat.cast_sub hk] at h
  convert h using 2
  norm_num
  ring

private lemma bSeq_succ_pred_step_le {k : ℕ} (hk : 1 ≤ k) :
    bSeq (k + 1) ≤ (4 / ((k : ℝ) + 3)) * bSeq (k - 1) := by
  have h := bSeq_pred_step_le (by omega : 2 ≤ k + 1)
  rw [show k + 1 - 2 = k - 1 by omega] at h
  convert h using 2
  push_cast
  ring

private lemma two_step_bound {f : ℕ → ℝ} {N : ℕ} {B : ℝ}
    (h0 : f N < B) (h1 : f (N + 1) < B) (hstep : ∀ k, N ≤ k → f (k + 2) ≤ f k) :
    ∀ k, N ≤ k → f k < B := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases le_or_gt k (N + 1) with hle | hgt
    · obtain rfl | rfl : k = N ∨ k = N + 1 := by omega
      exacts [h0, h1]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, (Nat.sub_add_cancel (by omega)).symm⟩
      exact (hstep m (by omega)).trans_lt (ih m (by omega) (by omega))

private lemma pError_step {k : ℕ} (hk : 22 ≤ k) :
    (bSeq (k + 1) * (((k + 2 : ℕ) : ℝ) ^ 2 + 7 * (k + 2 : ℕ) + 6) +
        bSeq k * (((k + 2 : ℕ) : ℝ) ^ 2 + 5 * (k + 2 : ℕ))) *
      (((k + 2 : ℕ) : ℝ) ^ 2 + (k + 2 : ℕ)) ≤
      (bSeq (k - 1) * ((k : ℝ) ^ 2 + 7 * k + 6) + bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k)) *
        ((k : ℝ) ^ 2 + k) := by
  have hb1 := bSeq_succ_pred_step_le (by omega : 1 ≤ k)
  have hb2 := bSeq_pred_step_le (by omega : 2 ≤ k)
  have hnn1 : 0 ≤ bSeq (k - 1) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 1)
  have hnn2 : 0 ≤ bSeq (k - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 2)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 22 := ⟨k - 22, (Nat.sub_add_cancel hk).symm⟩
  have hpoly1 : (4 / (((t + 22 : ℕ) : ℝ) + 3)) *
      ((((t + 22 + 2 : ℕ) : ℝ) ^ 2 + 7 * (t + 22 + 2 : ℕ) + 6) *
        (((t + 22 + 2 : ℕ) : ℝ) ^ 2 + (t + 22 + 2 : ℕ))) ≤
      (((t + 22 : ℕ) : ℝ) ^ 2 + 7 * (t + 22 : ℕ) + 6) *
        (((t + 22 : ℕ) : ℝ) ^ 2 + (t + 22 : ℕ)) := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have hpoly2 : (4 / (((t + 22 : ℕ) : ℝ) + 2)) *
      ((((t + 22 + 2 : ℕ) : ℝ) ^ 2 + 5 * (t + 22 + 2 : ℕ)) *
        (((t + 22 + 2 : ℕ) : ℝ) ^ 2 + (t + 22 + 2 : ℕ))) ≤
      (((t + 22 : ℕ) : ℝ) ^ 2 + 5 * (t + 22 : ℕ)) *
        (((t + 22 : ℕ) : ℝ) ^ 2 + (t + 22 : ℕ)) := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  linarith [weighted_step_le hb1 hpoly1 hnn1 (by positivity),
    weighted_step_le hb2 hpoly2 hnn2 (by positivity)]

private lemma aSeq_20_val :
    aSeq 20 = 16355734846471 / 54620250676992 := by
  have ha := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 20
    12154177102087 100037089152 (by decide) (by rw [st20_eq]; rfl))
  norm_num at ha
  exact ha

private lemma aSeq_21_val :
    aSeq 21 = 1207422969279517 / 4032209243462400 := by
  have ha := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 21
    908740803097117 6788231049600 (by decide) (by rw [st21_eq]; rfl))
  norm_num at ha
  exact ha

private lemma aSeq_22_val :
    aSeq 22 = 91634052945804163 / 306013455715968000 := by
  have ha := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 22
    69775948966092163 475176173472000 (by decide) (by rw [st22_eq]; rfl))
  norm_num at ha
  exact ha

private lemma aSeq_23_val :
    aSeq 23 = 2079694592903361923 / 6945174951466752000 := by
  have ha := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 23
    1600717010043585923 9978699642912000 (by decide) (by rw [st23_eq]; rfl))
  norm_num at ha
  exact ha

private lemma aSeq_24_val :
    aSeq 24 = 1896273252829067011 / 6332636311848000000 := by
  have ha := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 24
    1474097498705867011 8443515082464000 (by decide) (by rw [st24_eq]; rfl))
  norm_num at ha
  exact ha

private lemma bSeq_20_val :
    bSeq 20 = 137876777 / 1284258644042774400 := by
  have hb := bSeq_eq_of_a aSeq_20_val aSeq_21_val aSeq_22_val
  norm_num at hb
  exact hb

private lemma bSeq_21_val :
    bSeq 21 = 8036802821 / 229190773398402816000 := by
  have hb := bSeq_eq_of_a aSeq_21_val aSeq_22_val aSeq_23_val
  norm_num at hb
  exact hb

private lemma bSeq_22_val :
    bSeq 22 = 932448857 / 159739023883735296000 := by
  have hb := bSeq_eq_of_a aSeq_22_val aSeq_23_val aSeq_24_val
  norm_num at hb
  exact hb

/-- Repaired inductive error bound ensuring `p_k < p_{k+1}` for all `k ≥ 22`. -/
theorem two_sub_six_mul_limitConst_gt {k : ℕ} (hk : 22 ≤ k) :
    bSeq (k - 1) * ((k : ℝ) ^ 2 + 7 * k + 6) + bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) <
      (2 - 6 * limitConst) / ((k : ℝ) ^ 2 + k) := by
  have hk22 : (22 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ 2 + k := by positivity
  rw [lt_div_iff₀ hk_pos]
  have h26 : (1 / 5 : ℝ) < 2 - 6 * limitConst := by linarith [limitConst_bounds.2]
  let f : ℕ → ℝ := fun m ↦
    (bSeq (m - 1) * ((m : ℝ) ^ 2 + 7 * m + 6) + bSeq (m - 2) * ((m : ℝ) ^ 2 + 5 * m)) *
      ((m : ℝ) ^ 2 + m)
  have h0 : f 22 < 1 / 5 := by dsimp [f]; rw [bSeq_21_val, bSeq_20_val]; norm_num
  have h1 : f 23 < 1 / 5 := by dsimp [f]; rw [bSeq_22_val, bSeq_21_val]; norm_num
  have hstep : ∀ m, 22 ≤ m → f (m + 2) ≤ f m := fun m hm ↦ by
    have hs := pError_step hm
    dsimp [f]
    rw [show m + 2 - 2 = m by rfl]
    exact hs
  exact (two_step_bound h0 h1 hstep k hk).trans h26

private lemma first_mono_real {k a skm1 sk skp1 pk pk1 : ℝ}
    (hk : 22 ≤ k) (ha : 6 * a < 2)
    (hpk : pk = (sk - skm1) / k) (hpk1 : pk1 = (skp1 - sk) / (k + 1))
    (hk1 : |(sk - skm1) - (2 * a * k + (6 * a - 2))| < (2 - 6 * a) / (k ^ 2 + k))
    (hk2 : |(skp1 - sk) - (2 * a * (k + 1) + (6 * a - 2))| <
      (2 - 6 * a) / ((k + 1) ^ 2 + (k + 1))) :
    pk < pk1 := by
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have hk2_pos : 0 < k ^ 2 + k := by positivity
  have hk3_pos : 0 < (k + 1) ^ 2 + (k + 1) := by positivity
  rw [abs_lt] at hk1 hk2
  set δ := 2 - 6 * a
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hup : pk < 2 * a + (6 * a - 2) / k + δ / (k * (k ^ 2 + k)) := by
    rw [hpk, div_lt_iff₀ hk_pos]
    have hm : (2 * a + (6 * a - 2) / k + δ / (k * (k ^ 2 + k))) * k =
        2 * a * k + (6 * a - 2) + δ / (k ^ 2 + k) := by field_simp
    linarith [hk1.2]
  have hdn : 2 * a + (6 * a - 2) / (k + 1) - δ / ((k + 1) * ((k + 1) ^ 2 + (k + 1))) < pk1 := by
    rw [hpk1, lt_div_iff₀ hk1_pos]
    have hm : (2 * a + (6 * a - 2) / (k + 1) - δ / ((k + 1) * ((k + 1) ^ 2 + (k + 1)))) * (k + 1) =
        2 * a * (k + 1) + (6 * a - 2) - δ / ((k + 1) ^ 2 + (k + 1)) := by field_simp
    linarith [hk2.1]
  have hgap : 2 * a + (6 * a - 2) / k + δ / (k * (k ^ 2 + k)) <
      2 * a + (6 * a - 2) / (k + 1) - δ / ((k + 1) * ((k + 1) ^ 2 + (k + 1))) := by
    rw [← sub_pos]
    have hid :
        (2 * a + (6 * a - 2) / (k + 1) - δ / ((k + 1) * ((k + 1) ^ 2 + (k + 1)))) -
        (2 * a + (6 * a - 2) / k + δ / (k * (k ^ 2 + k))) =
        δ * ((k - 22) ^ 3 + 67 * (k - 22) ^ 2 + 1495 * (k - 22) + 11108) /
          (k ^ 2 * (k + 1) ^ 2 * (k + 2)) := by dsimp [δ]; field_simp; ring
    have hk_sub : 0 ≤ k - 22 := by linarith
    rw [hid]
    positivity
  exact hup.trans (hgap.trans hdn)

/-- Strict monotonicity step `p_k < p_{k + 1}` for `k ≥ 22`. -/
theorem pathFirstSeq_lt_succ {k : ℕ} (hk : 22 ≤ k) :
    pathFirstSeq k < pathFirstSeq (k + 1) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k := by omega
  have hpk : pathFirstSeq k = (pathWeightedSum k - pathWeightedSum (k - 1)) / k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
    rw [pathWeightedSum_succ m, Nat.add_sub_cancel]
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hpk1 : pathFirstSeq (k + 1) =
      (pathWeightedSum (k + 1) - pathWeightedSum k) / ((k : ℝ) + 1) := by
    rw [pathWeightedSum_succ k]
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have herr_k : |(pathWeightedSum k - pathWeightedSum (k - 1)) -
      (2 * limitConst * k + (6 * limitConst - 2))| <
      (2 - 6 * limitConst) / ((k : ℝ) ^ 2 + k) := by
    rw [← approxSum_sub_pred hk1]
    have htri : |(pathWeightedSum k - pathWeightedSum (k - 1)) -
        (approxSum k - approxSum (k - 1))| ≤
        |pathWeightedSum k - approxSum k| + |pathWeightedSum (k - 1) - approxSum (k - 1)| := by
      rw [show pathWeightedSum k - pathWeightedSum (k - 1) - (approxSum k - approxSum (k - 1)) =
        (pathWeightedSum k - approxSum k) - (pathWeightedSum (k - 1) - approxSum (k - 1)) by ring]
      exact abs_sub _ _
    exact (htri.trans (add_le_add (abs_pathWeightedSum_sub_approxSum hk1)
      (abs_pathWeightedSum_pred_sub_approxSum hk2))).trans_lt (two_sub_six_mul_limitConst_gt hk)
  have herr_k1 : |(pathWeightedSum (k + 1) - pathWeightedSum k) -
      (2 * limitConst * ((k : ℝ) + 1) + (6 * limitConst - 2))| <
      (2 - 6 * limitConst) / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1)) := by
    have hadj := approxSum_sub_pred (by omega : 1 ≤ k + 1)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hadj
    rw [← hadj]
    have htri : |(pathWeightedSum (k + 1) - pathWeightedSum k) -
        (approxSum (k + 1) - approxSum k)| ≤
        |pathWeightedSum (k + 1) - approxSum (k + 1)| + |pathWeightedSum k - approxSum k| := by
      rw [show pathWeightedSum (k + 1) - pathWeightedSum k - (approxSum (k + 1) - approxSum k) =
        (pathWeightedSum (k + 1) - approxSum (k + 1)) - (pathWeightedSum k - approxSum k) by ring]
      exact abs_sub _ _
    have hb1 := abs_pathWeightedSum_sub_approxSum (by omega : 1 ≤ k + 1)
    have hb2 := abs_pathWeightedSum_pred_sub_approxSum (by omega : 2 ≤ k + 1)
    rw [Nat.add_sub_cancel] at hb1
    rw [show k + 1 - 2 = k - 1 by omega] at hb2
    simp only [Nat.cast_add, Nat.cast_one] at hb1 hb2
    have hgt := two_sub_six_mul_limitConst_gt (by omega : 22 ≤ k + 1)
    rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hgt
    simp only [Nat.cast_add, Nat.cast_one] at hgt
    exact (htri.trans (add_le_add hb1 hb2)).trans_lt hgt
  exact first_mono_real (by exact_mod_cast hk) (by linarith [limitConst_bounds.2])
    hpk hpk1 herr_k herr_k1

private lemma qError_step {k : ℕ} (hk : 22 ≤ k) :
    ((2 / ((k + 2 : ℕ) : ℝ) ^ 2) * bSeq k * (((k + 2 : ℕ) : ℝ) ^ 2 + 5 * (k + 2 : ℕ)) +
        (2 / (((k + 2 : ℕ) : ℝ) + 1) ^ 2) * bSeq (k + 1) *
          ((((k + 2 : ℕ) : ℝ) + 1) ^ 2 + 5 * (((k + 2 : ℕ) : ℝ) + 1))) *
      (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) ≤
      ((2 / (k : ℝ) ^ 2) * bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) +
        (2 / ((k : ℝ) + 1) ^ 2) * bSeq (k - 1) * (((k : ℝ) + 1) ^ 2 + 5 * ((k : ℝ) + 1))) *
        ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk22 : (22 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3_ne : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [show ((2 / ((k + 2 : ℕ) : ℝ) ^ 2) * bSeq k *
      (((k + 2 : ℕ) : ℝ) ^ 2 + 5 * (k + 2 : ℕ)) +
      (2 / (((k + 2 : ℕ) : ℝ) + 1) ^ 2) * bSeq (k + 1) *
        ((((k + 2 : ℕ) : ℝ) + 1) ^ 2 + 5 * (((k + 2 : ℕ) : ℝ) + 1))) *
      (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1)) =
      bSeq k * (2 * ((k : ℝ) + 7) * ((k : ℝ) + 3)) +
        bSeq (k + 1) * (2 * ((k : ℝ) + 8) * ((k : ℝ) + 2)) by push_cast; field_simp; ring,
    show ((2 / (k : ℝ) ^ 2) * bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) +
      (2 / ((k : ℝ) + 1) ^ 2) * bSeq (k - 1) * (((k : ℝ) + 1) ^ 2 + 5 * ((k : ℝ) + 1))) *
      ((k : ℝ) * ((k : ℝ) + 1)) =
      bSeq (k - 2) * (2 * ((k : ℝ) + 5) * ((k : ℝ) + 1)) +
        bSeq (k - 1) * (2 * ((k : ℝ) + 6) * k) by field_simp; ring]
  have hb1 := bSeq_pred_step_le (by omega : 2 ≤ k)
  have hb2 := bSeq_succ_pred_step_le (by omega : 1 ≤ k)
  have hnn1 : 0 ≤ bSeq (k - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 2)
  have hnn2 : 0 ≤ bSeq (k - 1) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 1)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 22 := ⟨k - 22, (Nat.sub_add_cancel hk).symm⟩
  have hp1 : (4 / (((t + 22 : ℕ) : ℝ) + 2)) * (2 * (((t + 22 : ℕ) : ℝ) + 7) *
      (((t + 22 : ℕ) : ℝ) + 3)) ≤
      2 * (((t + 22 : ℕ) : ℝ) + 5) * (((t + 22 : ℕ) : ℝ) + 1) := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have hp2 : (4 / (((t + 22 : ℕ) : ℝ) + 3)) * (2 * (((t + 22 : ℕ) : ℝ) + 8) *
      (((t + 22 : ℕ) : ℝ) + 2)) ≤
      2 * (((t + 22 : ℕ) : ℝ) + 6) * ((t + 22 : ℕ) : ℝ) := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  linarith [weighted_step_le hb1 hp1 hnn1 (by positivity),
    weighted_step_le hb2 hp2 hnn2 (by positivity)]

/-- Repaired two-sided `q`-error inductive bound ensuring `q_k < q_{k+1}` for all `k ≥ 22`. -/
theorem two_sided_q_error_lt {k : ℕ} (hk : 22 ≤ k) :
    (2 / (k : ℝ) ^ 2) * bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) +
      (2 / ((k : ℝ) + 1) ^ 2) * bSeq (k - 1) * (((k : ℝ) + 1) ^ 2 + 5 * ((k : ℝ) + 1)) <
      (3 - 10 * limitConst) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  have hk22 : (22 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  rw [lt_div_iff₀ hk_pos]
  have h310 : (1 / 200 : ℝ) < 3 - 10 * limitConst := by linarith [limitConst_bounds.2]
  let f : ℕ → ℝ := fun m ↦
    ((2 / (m : ℝ) ^ 2) * bSeq (m - 2) * ((m : ℝ) ^ 2 + 5 * m) +
      (2 / ((m : ℝ) + 1) ^ 2) * bSeq (m - 1) * (((m : ℝ) + 1) ^ 2 + 5 * ((m : ℝ) + 1))) *
      ((m : ℝ) * ((m : ℝ) + 1))
  have h0 : f 22 < 1 / 200 := by dsimp [f]; rw [bSeq_20_val, bSeq_21_val]; norm_num
  have h1 : f 23 < 1 / 200 := by dsimp [f]; rw [bSeq_21_val, bSeq_22_val]; norm_num
  have hstep : ∀ m, 22 ≤ m → f (m + 2) ≤ f m := fun m hm ↦ by dsimp [f]; exact qError_step hm
  exact (two_step_bound h0 h1 hstep k hk).trans h310

private lemma pathSecondSeq_approx_diff {m : ℕ} (hm : 2 ≤ m) :
    |pathSecondSeq m - (2 * limitConst + (10 * limitConst - 3) / m)| ≤
      (2 / (m : ℝ) ^ 2) * bSeq (m - 2) * ((m : ℝ) ^ 2 + 5 * m) := by
  have hm1 : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [pathSecondSeq_of_one_le hm1]
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; norm_num
  have happrox_eq : (1 / (m : ℝ)) * (1 + (2 / (m : ℝ)) * approxSum (m - 1)) =
      2 * limitConst + (10 * limitConst - 3) / m := by
    simp only [approxSum, hcast]
    field_simp
    ring
  rw [← happrox_eq]
  have hdiff : (1 / (m : ℝ)) * (1 + (2 / (m : ℝ)) * pathWeightedSum (m - 1)) -
      (1 / (m : ℝ)) * (1 + (2 / (m : ℝ)) * approxSum (m - 1)) =
      (2 / (m : ℝ) ^ 2) * (pathWeightedSum (m - 1) - approxSum (m - 1)) := by
    field_simp
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_pathWeightedSum_pred_sub_approxSum hm) (by positivity)

/-- Strict monotonicity step `q_k < q_{k + 1}` for `k ≥ 22`. -/
theorem pathSecondSeq_lt_succ {k : ℕ} (hk : 22 ≤ k) :
    pathSecondSeq k < pathSecondSeq (k + 1) := by
  have h1 := abs_le.mp (pathSecondSeq_approx_diff (by omega : 2 ≤ k))
  have h2 := abs_le.mp (pathSecondSeq_approx_diff (by omega : 2 ≤ k + 1))
  rw [show k + 1 - 2 = k - 1 by omega] at h2
  simp only [Nat.cast_add, Nat.cast_one] at h2
  have herr := two_sided_q_error_lt hk
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hgap : (2 * limitConst + (10 * limitConst - 3) / ((k : ℝ) + 1)) -
      (2 * limitConst + (10 * limitConst - 3) / k) =
      (3 - 10 * limitConst) / ((k : ℝ) * ((k : ℝ) + 1)) := by field_simp; ring
  linarith

private lemma strictMonoOn_Ici_nine {f : ℕ → ℝ} (hstep : ∀ k, 9 ≤ k → f k < f (k + 1)) :
    StrictMonoOn f (Set.Ici 9) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
  induction d with
  | zero => exact hstep a ha
  | succ d ih => exact (ih (by omega) (by omega)).trans (hstep (a + (d + 1)) (by omega))

private def stepLtBoth (i base : ℕ) (st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)) : Bool :=
  let s0 := pathPairLoop i base st
  let s1 := pathPairLoop (i + 1) base st
  pairLt s0.1 s1.1 && pairLt s0.2.1 s1.2.1

private lemma both_lt_9_11 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 9 st9Val) = true := rfl
private lemma both_lt_11_13 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 11 st11Val) = true := rfl
private lemma both_lt_13_15 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 13 st13Val) = true := rfl
private lemma both_lt_15_17 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 15 st15Val) = true := rfl
private lemma both_lt_17_19 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 17 st17Val) = true := rfl
private lemma both_lt_19_21 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 19 st19Val) = true := rfl
private lemma both_lt_20_22 : (List.range' 0 2).all (fun i ↦ stepLtBoth i 20 st20Val) = true := rfl

private lemma lt_both_of_shift {base len k : ℕ}
    {st : (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ) × (ℤ × ℕ)}
    (hst : pathPairLoop base 0 ((0, 1), (0, 1), (0, 1), (0, 1)) = st)
    (hall : (List.range' 0 len).all (fun i ↦ stepLtBoth i base st) = true)
    (hk1 : base ≤ k) (hk2 : k < base + len) :
    pathFirstSeq k < pathFirstSeq (k + 1) ∧ pathSecondSeq k < pathSecondSeq (k + 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = base + i := ⟨k - base, by omega⟩
  have hmem : i ∈ List.range' 0 len := List.mem_range'.mpr ⟨i, by omega, by omega⟩
  have hltb := List.all_eq_true.mp hall i hmem
  dsimp [stepLtBoth] at hltb
  have hloop : ∀ m, pathPairLoop m base st =
      pathPairLoop (base + m) 0 ((0, 1), (0, 1), (0, 1), (0, 1)) :=
    fun m ↦ by rw [pathPairLoop_add, Nat.zero_add, hst]
  rw [hloop i, hloop (i + 1), show base + (i + 1) = (base + i) + 1 by omega,
    Bool.and_eq_true] at hltb
  have hrat1 := (pairLt_iff (pathPairLoop_den_ne_zero (base + i)).1
    (pathPairLoop_den_ne_zero ((base + i) + 1)).1).mp hltb.1
  have hrat2 := (pairLt_iff (pathPairLoop_den_ne_zero (base + i)).2.1
    (pathPairLoop_den_ne_zero ((base + i) + 1)).2.1).mp hltb.2
  rw [pathFirstSeq_def, pathFirstSeq_def, pathSecondSeq_def, pathSecondSeq_def]
  exact ⟨by exact_mod_cast hrat1, by exact_mod_cast hrat2⟩

private lemma lt_both_small {k : ℕ} (hk9 : 9 ≤ k) (hk22 : k < 22) :
    pathFirstSeq k < pathFirstSeq (k + 1) ∧ pathSecondSeq k < pathSecondSeq (k + 1) := by
  rcases lt_or_ge k 11 with h11 | h11
  · exact lt_both_of_shift st9_eq both_lt_9_11 hk9 h11
  · rcases lt_or_ge k 13 with h13 | h13
    · exact lt_both_of_shift st11_eq both_lt_11_13 h11 h13
    · rcases lt_or_ge k 15 with h15 | h15
      · exact lt_both_of_shift st13_eq both_lt_13_15 h13 h15
      · rcases lt_or_ge k 17 with h17 | h17
        · exact lt_both_of_shift st15_eq both_lt_15_17 h15 h17
        · rcases lt_or_ge k 19 with h19 | h19
          · exact lt_both_of_shift st17_eq both_lt_17_19 h17 h19
          · rcases lt_or_ge k 21 with h21 | h21
            · exact lt_both_of_shift st19_eq both_lt_19_21 h19 h21
            · exact lt_both_of_shift st20_eq both_lt_20_22 (by omega) hk22

/-- The first-player win probability sequence `(p_n)` is strictly increasing on `[9, ∞)`. -/
theorem strictMonoOn_pathFirstSeq : StrictMonoOn pathFirstSeq (Set.Ici 9) := by
  refine strictMonoOn_Ici_nine fun k hk ↦ ?_
  rcases lt_or_ge k 22 with hlt | hge
  · exact (lt_both_small hk hlt).1
  · exact pathFirstSeq_lt_succ hge

/-- The second-player win probability sequence `(q_n)` is strictly increasing on `[9, ∞)`. -/
theorem strictMonoOn_pathSecondSeq : StrictMonoOn pathSecondSeq (Set.Ici 9) := by
  refine strictMonoOn_Ici_nine fun k hk ↦ ?_
  rcases lt_or_ge k 22 with hlt | hge
  · exact (lt_both_small hk hlt).2
  · exact pathSecondSeq_lt_succ hge

private lemma fError_step {k : ℕ} (hk : 10 ≤ k) :
    2 * (bSeq k * ((k : ℝ) + 7) + bSeq (k - 1) * ((k : ℝ) + 6)) ≤
      2 * (bSeq (k - 2) * ((k : ℝ) + 5) + bSeq (k - 3) * ((k : ℝ) + 4)) := by
  have hb1 := bSeq_pred_step_le (by omega : 2 ≤ k)
  have hb2 : bSeq (k - 1) ≤ (4 / ((k : ℝ) + 1)) * bSeq (k - 3) := bSeq_rec (by omega : 3 ≤ k)
  have hnn1 : 0 ≤ bSeq (k - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 2)
  have hnn2 : 0 ≤ bSeq (k - 3) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 3)
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 10 := ⟨k - 10, (Nat.sub_add_cancel hk).symm⟩
  have hp1 : (4 / (((t + 10 : ℕ) : ℝ) + 2)) * (((t + 10 : ℕ) : ℝ) + 7) ≤
      ((t + 10 : ℕ) : ℝ) + 5 := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  have hp2 : (4 / (((t + 10 : ℕ) : ℝ) + 1)) * (((t + 10 : ℕ) : ℝ) + 6) ≤
      ((t + 10 : ℕ) : ℝ) + 4 := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
    ring_nf
    positivity
  linarith [weighted_step_le hb1 hp1 hnn1 (by positivity),
    weighted_step_le hb2 hp2 hnn2 (by positivity)]

/-- Inductive error inequality showing that guessing `2` outperforms guessing `1` for
all `k ≥ 10`. -/
theorem one_sub_two_mul_limitConst_gt {k : ℕ} (hk : 10 ≤ k) :
    2 * (bSeq (k - 2) * ((k : ℝ) + 5) + bSeq (k - 3) * ((k : ℝ) + 4)) < 1 - 2 * limitConst := by
  have ha7 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 7 91 6 (by decide)
    (by rw [st7_eq]; rfl))
  have ha8 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 8 355 18 (by decide)
    (by rw [st8_eq]; rfl))
  have ha9 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 9 3139 126 (by decide)
    (by rw [st9_eq]; rfl))
  have ha10 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 10 15475 504 (by decide)
    (by rw [st10_eq]; rfl))
  have ha11 := aSeq_eq_of_sum (pathWeightedSum_of_pairEq 11 168227 4536 (by decide)
    (by rw [st11_eq]; rfl))
  have hb7 := bSeq_eq_of_a ha7 ha8 ha9
  have hb8 := bSeq_eq_of_a ha8 ha9 ha10
  have hb9 := bSeq_eq_of_a ha9 ha10 ha11
  have h12 : (1 / 5 : ℝ) < 1 - 2 * limitConst := by linarith [limitConst_bounds.2]
  let f : ℕ → ℝ := fun m ↦ 2 * (bSeq (m - 2) * ((m : ℝ) + 5) + bSeq (m - 3) * ((m : ℝ) + 4))
  have h0 : f 10 < 1 / 5 := by dsimp [f]; rw [hb8, hb7]; norm_num
  have h1 : f 11 < 1 / 5 := by dsimp [f]; rw [hb9, hb8]; norm_num
  have hstep : ∀ m, 10 ≤ m → f (m + 2) ≤ f m := fun m hm ↦ by
    have hs := fError_step hm
    dsimp [f]
    rw [show m + 2 - 2 = m by rfl, show m + 2 - 3 = m - 1 by omega]
    convert hs using 2
    · push_cast
      ring
  exact (two_step_bound h0 h1 hstep k hk).trans h12

/-- Sharpness check at `k = 3`: the strategy-comparison error bound fails at `k = 3`. -/
theorem one_sub_two_mul_limitConst_le_three :
    1 - 2 * limitConst ≤ 2 * (bSeq (3 - 2) * (3 + 5) + bSeq (3 - 3) * (3 + 4)) := by
  simp only [show 3 - 2 = 1 by rfl, show 3 - 3 = 0 by rfl, bSeq_1_val, bSeq_0_val]
  linarith [limitConst_bounds.1]

/-- Sharpness check at `k = 4`: the strategy-comparison error bound fails at `k = 4`. -/
theorem one_sub_two_mul_limitConst_le_four :
    1 - 2 * limitConst ≤ 2 * (bSeq (4 - 2) * (4 + 5) + bSeq (4 - 3) * (4 + 4)) := by
  simp only [show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl, bSeq_2_val, bSeq_1_val]
  linarith [limitConst_bounds.1]

/-- Exact value `b_2 = 1 / 72`, which is distinct from `1 / 120`. -/
theorem bSeq_two_eq_and_ne : bSeq 2 = 1 / 72 ∧ bSeq 2 ≠ 1 / 120 := by
  rw [bSeq_2_val]
  norm_num

/-- Even without the factor of `2`, `1 - 2a < 8 b_1 + 7 b_0 = 31 / 63` at `k = 3`. -/
theorem one_sub_two_mul_limitConst_lt_three_single :
    1 - 2 * limitConst < 8 * bSeq 1 + 7 * bSeq 0 := by
  rw [bSeq_1_val, bSeq_0_val]
  linarith [limitConst_bounds.1]

/-- With `(k + 2)^2 + 7(k + 2) + 6 = k^2 + 11k + 24`, the two-step polynomial ratio at `k = 6`
equals `8 / 7 > 1`. -/
theorem pError_step_ratio_at_six :
    (4 * (((6 : ℝ) + 2) ^ 2 + 7 * ((6 : ℝ) + 2) + 6) * ((6 : ℝ) ^ 2 + 5 * 6 + 6)) /
      (((6 : ℝ) + 3) * ((6 : ℝ) ^ 2 + 7 * 6 + 6) * ((6 : ℝ) ^ 2 + 6)) = 8 / 7 := by
  norm_num

/-- The first-player win probability sequence `(p_n)` converges to `2 * limitConst`. -/
theorem tendsto_pathFirstSeq :
    Filter.Tendsto pathFirstSeq Filter.atTop (nhds (2 * limitConst)) := by
  have hshift1 : Filter.Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) ^ 2 * bSeq (k - 1))
      Filter.atTop (nhds 0) := tendsto_sq_mul_bSeq_zero.comp (tendsto_sub_atTop_nat 1)
  have hshift2 : Filter.Tendsto (fun k : ℕ ↦ ((k - 2 : ℕ) : ℝ) ^ 2 * bSeq (k - 2))
      Filter.atTop (nhds 0) := tendsto_sq_mul_bSeq_zero.comp (tendsto_sub_atTop_nat 2)
  let M : ℕ → ℝ := fun k ↦
    16 * (((k - 1 : ℕ) : ℝ) ^ 2 * bSeq (k - 1)) + 16 * (((k - 2 : ℕ) : ℝ) ^ 2 * bSeq (k - 2))
  have hM : Filter.Tendsto M Filter.atTop (nhds 0) := by
    simpa [M] using (tendsto_const_nhds.mul hshift1).add (tendsto_const_nhds.mul hshift2)
  have herr_le : ∀ᶠ k : ℕ in Filter.atTop,
      |pathFirstSeq k - (2 * limitConst + (6 * limitConst - 2) / k)| ≤ M k := by
    refine eventually_atTop.mpr ⟨3, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hpk : pathFirstSeq k = (pathWeightedSum k - pathWeightedSum (k - 1)) / k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
      rw [pathWeightedSum_succ m, Nat.add_sub_cancel]
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have hadj : 2 * limitConst + (6 * limitConst - 2) / k =
        (approxSum k - approxSum (k - 1)) / k := by
      rw [approxSum_sub_pred hk1]
      field_simp
    have hdiff : pathFirstSeq k - (2 * limitConst + (6 * limitConst - 2) / k) =
        ((pathWeightedSum k - approxSum k) -
          (pathWeightedSum (k - 1) - approxSum (k - 1))) / k := by
      rw [hpk, hadj]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
    have htri : |(pathWeightedSum k - approxSum k) -
        (pathWeightedSum (k - 1) - approxSum (k - 1))| ≤
        bSeq (k - 1) * ((k : ℝ) ^ 2 + 7 * k + 6) + bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) :=
      (abs_sub _ _).trans (add_le_add (abs_pathWeightedSum_sub_approxSum hk1)
        (abs_pathWeightedSum_pred_sub_approxSum hk2))
    have hnn1 : 0 ≤ bSeq (k - 1) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 1)
    have hnn2 : 0 ≤ bSeq (k - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 2)
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, (Nat.sub_add_cancel hk).symm⟩
    have hpoly1 : ((t + 3 : ℕ) : ℝ) ^ 2 + 7 * (t + 3 : ℕ) + 6 ≤
        16 * ((t + 3 - 1 : ℕ) : ℝ) ^ 2 * (t + 3 : ℕ) := by
      rw [show t + 3 - 1 = t + 2 by rfl]
      push_cast
      rw [← sub_nonneg]
      ring_nf
      positivity
    have hpoly2 : ((t + 3 : ℕ) : ℝ) ^ 2 + 5 * (t + 3 : ℕ) ≤
        16 * ((t + 3 - 2 : ℕ) : ℝ) ^ 2 * (t + 3 : ℕ) := by
      rw [show t + 3 - 2 = t + 1 by rfl]
      push_cast
      rw [← sub_nonneg]
      ring_nf
      positivity
    calc |(pathWeightedSum (t + 3) - approxSum (t + 3)) -
          (pathWeightedSum (t + 3 - 1) - approxSum (t + 3 - 1))|
        ≤ bSeq (t + 3 - 1) * (((t + 3 : ℕ) : ℝ) ^ 2 + 7 * (t + 3 : ℕ) + 6) +
            bSeq (t + 3 - 2) * (((t + 3 : ℕ) : ℝ) ^ 2 + 5 * (t + 3 : ℕ)) := htri
      _ ≤ bSeq (t + 3 - 1) * (16 * ((t + 3 - 1 : ℕ) : ℝ) ^ 2 * (t + 3 : ℕ)) +
            bSeq (t + 3 - 2) * (16 * ((t + 3 - 2 : ℕ) : ℝ) ^ 2 * (t + 3 : ℕ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hpoly1 hnn1)
            (mul_le_mul_of_nonneg_left hpoly2 hnn2)
      _ = M (t + 3) * (t + 3 : ℕ) := by dsimp [M]; ring
  have herr_zero : Filter.Tendsto
      (fun k : ℕ ↦ pathFirstSeq k - (2 * limitConst + (6 * limitConst - 2) / k))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hM.neg) hM
      (herr_le.mono fun k hk ↦ (abs_le.mp hk).1) (herr_le.mono fun k hk ↦ (abs_le.mp hk).2)
  have hmain : Filter.Tendsto (fun k : ℕ ↦ 2 * limitConst + (6 * limitConst - 2) / k)
      Filter.atTop (nhds (2 * limitConst)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (6 * limitConst - 2))
  simpa using herr_zero.add hmain

/-- The second-player win probability sequence `(q_n)` converges to `2 * limitConst`. -/
theorem tendsto_pathSecondSeq :
    Filter.Tendsto pathSecondSeq Filter.atTop (nhds (2 * limitConst)) := by
  have hshift2 : Filter.Tendsto (fun k : ℕ ↦ 14 * bSeq (k - 2)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_bSeq_zero.comp (tendsto_sub_atTop_nat 2))
  have herr_le : ∀ᶠ k : ℕ in Filter.atTop,
      |pathSecondSeq k - (2 * limitConst + (10 * limitConst - 3) / k)| ≤ 14 * bSeq (k - 2) := by
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    have hnn2 : 0 ≤ bSeq (k - 2) := by rw [bSeq_def]; exact_mod_cast bSeqRat_nonneg (k - 2)
    have hdiv : (2 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 + 5 * k) ≤ 14 := by
      obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, (Nat.sub_add_cancel hk).symm⟩
      push_cast
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← sub_nonneg]
      ring_nf
      positivity
    calc |pathSecondSeq k - (2 * limitConst + (10 * limitConst - 3) / k)|
        ≤ (2 / (k : ℝ) ^ 2) * bSeq (k - 2) * ((k : ℝ) ^ 2 + 5 * k) :=
          pathSecondSeq_approx_diff hk
      _ = ((2 / (k : ℝ) ^ 2) * ((k : ℝ) ^ 2 + 5 * k)) * bSeq (k - 2) := by ring
      _ ≤ 14 * bSeq (k - 2) := mul_le_mul_of_nonneg_right hdiv hnn2
  have herr_zero : Filter.Tendsto
      (fun k : ℕ ↦ pathSecondSeq k - (2 * limitConst + (10 * limitConst - 3) / k))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hshift2.neg) hshift2
      (herr_le.mono fun k hk ↦ (abs_le.mp hk).1) (herr_le.mono fun k hk ↦ (abs_le.mp hk).2)
  have hmain : Filter.Tendsto (fun k : ℕ ↦ 2 * limitConst + (10 * limitConst - 3) / k)
      Filter.atTop (nhds (2 * limitConst)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (10 * limitConst - 3))
  simpa using herr_zero.add hmain

end Papers.arxiv_2411_10502
