module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2410_01951.CoinGame

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Suboptimality of the Spencer-Winkler Protocol for List Size Three

This module constructs and analyzes Eve's six-stage parity-selection attack against the
Spencer-Winkler (`SW`) feedback protocol, showing that for every `ε > 0` and every blocklength
schedule `n : ℕ → ℕ`, the Spencer-Winkler code fails to be `(3, 31 / 67 + ε)`-list decodable (even
asymptotically for large `k`, and under any list-decoding map). At list size `ℓ = 3`, the `SW`
threshold `31 / 67` is strictly smaller than the general upper-bound radius `7 / 15`.

## Main declarations

* `Papers.arxiv_2410_01951.eveSixStageMoveOdd`: Eve's six-stage parity-selection schedule.
* `Papers.arxiv_2410_01951.posc_zero_swStep_false`,
  `Papers.arxiv_2410_01951.posc_zero_swTrajectory_false`: preservation of `posc_m(1)` under even
  coin selections.
* `Papers.arxiv_2410_01951.sum_posc_swTrajectory`, `Papers.arxiv_2410_01951.lem_12_bound`,
  `Papers.arxiv_2410_01951.lem_12_bound_uniform`: total-position identity and `m / 2 + εq` bound
  on `posc_m(6)`.
* `Papers.arxiv_2410_01951.clm_swTrajectory_one_per_step`,
  `Papers.arxiv_2410_01951.posc_swStep_succ_le_max`, `Papers.arxiv_2410_01951.clm_nocatchup`:
  `t' - t` increment and parity no-catch-up bounds along `swTrajectory`.
* `Papers.arxiv_2410_01951.clm_even_window_62q`: half-rate bound on `posc(5)` over `[62q, 64q]`.
* `Papers.arxiv_2410_01951.SWTableBounds`, `Papers.arxiv_2410_01951.sw_attack_table_bounds`,
  `Papers.arxiv_2410_01951.posc_three_eveSixStage_67q_le`: checkpoint bounds across all 7 stages.
* `Papers.arxiv_2410_01951.posc_swTrajectory_false_zero`,
  `Papers.arxiv_2410_01951.sw_not_three_list_decodable_eventually`,
  `Papers.arxiv_2410_01951.thm_counterexample_asymptotic`,
  `Papers.arxiv_2410_01951.thm_counterexample`,
  `Papers.arxiv_2410_01951.counterexample_radius_lt_seven_fifteenths`: failure of
  `(3, 31 / 67 + ε)`-list decodability for `SW` under every blocklength schedule `n(k)`.

## Source correspondence

* `SW-large.tex:13-24` (Eve's Procedure against `SW`) → `eveSixStageMoveOdd`
* `SW-large.tex:30-55` (Figure 3 checkpoint table) → `SWTableBounds`, `sw_attack_table_bounds`,
  `posc_three_eveSixStage_67q_le`
* `SW-large.tex:59` (`\blacktriangle` bound) → `posc_zero_swStep_false`,
  `posc_zero_swTrajectory_false`
* `SW-large.tex:63-81` → `card_swOddRankedCoins`,
  `sum_posc_swTrajectory`, `mul_posc_five_le_half_mul`, `lem_12_bound`, `lem_12_bound_uniform`
* `SW-large.tex:85-91` → `clm_swTrajectory_one_per_step`
* `SW-large.tex:95-101` → `posc_swStep_succ_le_max`, `clm_nocatchup`
* `SW-large.tex:105-117` (`\clubsuit` window `[62q, 64q]`) → `clm_even_window_62q`
* `introduction.tex:41-44` & `SW-large.tex:5` →
  `posc_swTrajectory_false_zero`, `sw_not_three_list_decodable_eventually`,
  `thm_counterexample_asymptotic`, `thm_counterexample`, `counterexample_radius_lt_seven_fifteenths`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Eve's Six-Stage Parity Schedule -/

/-- Eve's six-stage parity-selection schedule over `67q` rounds against the Spencer-Winkler
protocol (`false` selects 1-indexed even-ranked coins; `true` selects 1-indexed odd-ranked coins):
`32q` even, `16q` odd, `8q` even, `4q` odd, `4q` even, and `3q` odd rounds. -/
def eveSixStageMoveOdd (q t : ℕ) : Bool :=
  if t < 32 * q then false
  else if t < 48 * q then true
  else if t < 56 * q then false
  else if t < 60 * q then true
  else if t < 64 * q then false
  else true

theorem eveSixStageMoveOdd_def (q t : ℕ) :
    eveSixStageMoveOdd q t =
      if t < 32 * q then false
      else if t < 48 * q then true
      else if t < 56 * q then false
      else if t < 60 * q then true
      else if t < 64 * q then false
      else true := by rfl

private lemma eveSixStageMoveOdd_stage1 {q t : ℕ} (ht : t < 32 * q) :
    eveSixStageMoveOdd q t = false := by simp [eveSixStageMoveOdd, ht]

private lemma eveSixStageMoveOdd_stage2 {q t : ℕ} (h1 : 32 * q ≤ t) (h2 : t < 48 * q) :
    eveSixStageMoveOdd q t = true := by unfold eveSixStageMoveOdd; split_ifs <;> first | rfl | omega

private lemma eveSixStageMoveOdd_stage3 {q t : ℕ} (h1 : 48 * q ≤ t) (h2 : t < 56 * q) :
    eveSixStageMoveOdd q t = false := by
  unfold eveSixStageMoveOdd; split_ifs <;> first | rfl | omega

private lemma eveSixStageMoveOdd_stage4 {q t : ℕ} (h1 : 56 * q ≤ t) (h2 : t < 60 * q) :
    eveSixStageMoveOdd q t = true := by unfold eveSixStageMoveOdd; split_ifs <;> first | rfl | omega

private lemma eveSixStageMoveOdd_stage5 {q t : ℕ} (h1 : 60 * q ≤ t) (h2 : t < 64 * q) :
    eveSixStageMoveOdd q t = false := by
  unfold eveSixStageMoveOdd; split_ifs <;> first | rfl | omega

private lemma eveSixStageMoveOdd_stage6 {q t : ℕ} (h1 : 64 * q ≤ t) :
    eveSixStageMoveOdd q t = true := by unfold eveSixStageMoveOdd; split_ifs <;> first | rfl | omega

/-- `swTrajectory` depends only on the move schedule values prior to round `m`. -/
theorem swTrajectory_congr {K : ℕ} {f g : ℕ → Bool} {m : ℕ} (hfg : ∀ s < m, f s = g s) :
    swTrajectory K f m = swTrajectory K g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [swTrajectory_succ, swTrajectory_succ, ih fun s hs ↦ hfg s (Nat.lt_succ_of_lt hs),
      hfg m (Nat.lt_succ_self m)]

/-! ### Section 2: Supporting Order-Statistic Claims for `swTrajectory` -/

/-- Selecting the 1-indexed even-ranked coins (`moveOdd = false`) preserves the minimum coin
position `posc pos ⟨0, hK⟩`. -/
theorem posc_zero_swStep_false {K : ℕ} (hK : 1 ≤ K) (pos : Fin K → ℕ) :
    posc (swStep pos false) ⟨0, hK⟩ = posc pos ⟨0, hK⟩ := by
  apply le_antisymm
  · refine posc_le_of_subset_le (T := {coinAt pos ⟨0, hK⟩}) (fun x hx ↦ ?_) (by simp)
    rw [mem_singleton.mp hx, swStep_coinAt_false]; simp
  · rw [swStep_def]
    exact (claim_posc pos (swOddRankedCoins pos) false ⟨0, hK⟩).1

/-- Across any interval `[t, t')` in which Eve always selects the 1-indexed even-ranked coins
(`moveOdd s = false`), the minimum coin position `posc _ ⟨0, hK⟩` remains unchanged. -/
theorem posc_zero_swTrajectory_false {K : ℕ} (hK : 1 ≤ K) (moveOdd : ℕ → Bool) {t t' : ℕ}
    (htt' : t ≤ t') (heven : ∀ s, t ≤ s → s < t' → moveOdd s = false) :
    posc (swTrajectory K moveOdd t') ⟨0, hK⟩ = posc (swTrajectory K moveOdd t) ⟨0, hK⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, swTrajectory_succ, heven (t + d) (by omega) (by omega),
      posc_zero_swStep_false hK, ih fun s hs1 hs2 ↦ heven s hs1 (by omega)]

/-- When `K` is even, exactly `K / 2` coins have odd 1-indexed rank on any board `pos`. -/
theorem card_swOddRankedCoins {K : ℕ} (hEven : Even K) (pos : Fin K → ℕ) :
    (swOddRankedCoins pos).card = K / 2 := by
  obtain ⟨c, rfl⟩ := hEven
  rw [show (c + c) / 2 = c by omega]
  have heq : swOddRankedCoins pos =
      (univ.filter fun j : Fin (c + c) ↦ Even j.val).image (coinAt pos) := by
    ext x
    simp only [mem_swOddRankedCoins, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨(coinAt pos).symm x, hx, Equiv.apply_symm_apply _ _⟩,
      fun ⟨j, hj, hjx⟩ ↦ hjx ▸ by simpa using hj⟩
  rw [heq, card_image_of_injective _ (coinAt pos).injective]
  have hbij : (univ.filter fun j : Fin (c + c) ↦ Even j.val).card =
      (univ : Finset (Fin c)).card := by
    symm
    refine card_bij (fun r _ ↦ ⟨r.val + r.val, by omega⟩)
      (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, ⟨r.val, rfl⟩⟩)
      (fun a _ b _ hab ↦ Fin.ext (by have := congr_arg Fin.val hab; dsimp at this; omega))
      fun j hj ↦ ?_
    obtain ⟨r, hr⟩ := (mem_filter.mp hj).2
    exact ⟨⟨r, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
  simpa using hbij

private lemma sum_swStep {K : ℕ} (hEven : Even K) (pos : Fin K → ℕ) (b : Bool) :
    ∑ x : Fin K, swStep pos b x = (∑ x : Fin K, pos x) + K / 2 := by
  rw [swStep_def]
  have hcard := card_swOddRankedCoins hEven pos
  obtain ⟨c, rfl⟩ := hEven
  cases b
  · rw [sum_stepPos_false, hcard]; omega
  · rw [sum_stepPos_true, hcard]

/-- When `K` is even, each Spencer-Winkler step advances `K / 2` coins by `1`, so after `m` rounds
the sum of all sorted coin positions equals `(K / 2) * m`. -/
theorem sum_posc_swTrajectory {K : ℕ} (hEven : Even K) (moveOdd : ℕ → Bool) (m : ℕ) :
    ∑ i : Fin K, posc (swTrajectory K moveOdd m) i = (K / 2) * m := by
  rw [sum_posc]
  induction m with
  | zero => simp
  | succ m ih => rw [swTrajectory_succ, sum_swStep hEven, ih, Nat.mul_succ]

/-- For any even `K ≥ 6`, the tail sum over 0-indexed coins `5..K - 1` bounds the sixth sorted coin
position by `(K - 5) * posc_m(6) ≤ (K / 2) * m`. -/
theorem mul_posc_five_le_half_mul {K : ℕ} (hK : 6 ≤ K) (hEven : Even K) (moveOdd : ℕ → Bool)
    (m : ℕ) :
    (K - 5) * posc (swTrajectory K moveOdd m) ⟨5, hK⟩ ≤ (K / 2) * m := by
  let T : Finset (Fin K) := univ.filter fun i : Fin K ↦ 5 ≤ i.val
  have hTcard : T.card = K - 5 := by
    have hbij : T.card = (univ : Finset (Fin (K - 5))).card := by
      symm
      refine card_bij (fun r _ ↦ ⟨r.val + 5, by omega⟩)
        (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ hab ↦ Fin.ext (by have := congr_arg Fin.val hab; dsimp at this; omega))
        fun j hj ↦ ⟨⟨j.val - 5, by have := (mem_filter.mp hj).2; omega⟩,
          mem_univ _, Fin.ext (by have := (mem_filter.mp hj).2; dsimp; omega)⟩
    simpa using hbij
  calc
    (K - 5) * posc (swTrajectory K moveOdd m) ⟨5, hK⟩
        = ∑ _ ∈ T, posc (swTrajectory K moveOdd m) ⟨5, hK⟩ := by rw [sum_const, smul_eq_mul, hTcard]
    _ ≤ ∑ i ∈ T, posc (swTrajectory K moveOdd m) i :=
          sum_le_sum fun i hi ↦ posc_monotone _ (Fin.le_def.mpr (mem_filter.mp hi).2)
    _ ≤ ∑ i : Fin K, posc (swTrajectory K moveOdd m) i :=
          sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = (K / 2) * m := sum_posc_swTrajectory hEven moveOdd m

private lemma posc_five_cast_lt_of_bound {k m q : ℕ} {ε : ℝ} (hk : 3 ≤ k)
    (hm_lt : (5 : ℝ) * (m : ℝ) < 2 * ((2 ^ k : ℝ) - 5) * (ε * (q : ℝ))) (moveOdd : ℕ → Bool) :
    (posc (swTrajectory (2 ^ k) moveOdd m)
      ⟨5, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) <
      (m : ℝ) / 2 + ε * (q : ℝ) := by
  have hk6 : 6 ≤ 2 ^ k :=
    Nat.le_trans (by decide : 6 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hEven : Even (2 ^ k) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (by decide : 1 ≤ 3) hk)
    rw [Nat.add_comm 1 d, Nat.pow_succ]; exact ⟨2 ^ d, by omega⟩
  have hreal : (((2 ^ k - 5 : ℕ) : ℝ)) *
      (posc (swTrajectory (2 ^ k) moveOdd m) ⟨5, hk6⟩ : ℝ) ≤
      (((2 ^ k / 2 : ℕ) : ℝ)) * (m : ℝ) := by
    exact_mod_cast mul_posc_five_le_half_mul hk6 hEven moveOdd m
  have hsub : ((2 ^ k - 5 : ℕ) : ℝ) = (2 ^ k : ℝ) - 5 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hdiv : ((2 ^ k / 2 : ℕ) : ℝ) = (2 ^ k : ℝ) / 2 := by
    obtain ⟨c, hc⟩ := hEven
    have h2 : ((2 ^ k : ℕ) : ℝ) = (c : ℝ) + (c : ℝ) := by exact_mod_cast hc
    push_cast at h2; rw [show (2 ^ k : ℕ) / 2 = c by omega, h2]; linarith
  rw [hsub, hdiv] at hreal
  have hK5_pos : 0 < (2 ^ k : ℝ) - 5 := by
    have : (8 : ℝ) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hk : 2 ^ 3 ≤ 2 ^ k)
    linarith
  exact lt_of_mul_lt_mul_left (a := (2 ^ k : ℝ) - 5) (by linarith) hK5_pos.le

/-- Quantitative uniform sixth-coin bound: if `k ≥ 3`, `q ≥ 1`, `m ≤ 67 * q`, `ε > 0`, and
`5 + 335 / (2 * ε) < 2^k`, then `posc_m(6) < m / 2 + ε * q` for every move schedule `moveOdd`. -/
theorem lem_12_bound_uniform {k m q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) (hm : m ≤ 67 * q)
    {ε : ℝ} (hε : 0 < ε) (hK : 5 + 335 / (2 * ε) < (2 ^ k : ℝ)) (moveOdd : ℕ → Bool) :
    (posc (swTrajectory (2 ^ k) moveOdd m)
      ⟨5, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) <
      (m : ℝ) / 2 + ε * (q : ℝ) := by
  apply posc_five_cast_lt_of_bound hk _ moveOdd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hm_real : (m : ℝ) ≤ 67 * (q : ℝ) := by exact_mod_cast hm
  have h335 : (335 : ℝ) < ((2 ^ k : ℝ) - 5) * (2 * ε) :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp (by linarith)
  have h335q := mul_lt_mul_of_pos_right h335 hq_pos
  linarith

/-- For any round `m`, positive slack parameter `ε > 0`, and `q ≥ 1`, for all sufficiently large
`k` and every move schedule `moveOdd`, the sixth sorted coin position on `2^k` coins satisfies
`posc_m(6) < m / 2 + ε * q`. -/
theorem lem_12_bound (m : ℕ) {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℕ) (hk₀ : 3 ≤ k₀), ∀ (k : ℕ) (hk : k₀ ≤ k) (moveOdd : ℕ → Bool),
      (posc (swTrajectory (2 ^ k) moveOdd m)
        ⟨5, Nat.lt_of_lt_of_le (by decide : 5 < 2 ^ 3)
          (Nat.pow_le_pow_right (by decide) (hk₀.trans hk))⟩ : ℝ) <
        (m : ℝ) / 2 + ε * (q : ℝ) := by
  let k₀ : ℕ := max 3 (⌈5 + (5 * (m : ℝ)) / (2 * ε * (q : ℝ))⌉₊ + 1)
  refine ⟨k₀, le_max_left _ _, fun k hk moveOdd ↦ ?_⟩
  have hk3 : 3 ≤ k := (le_max_left _ _).trans hk
  apply posc_five_cast_lt_of_bound hk3 _ moveOdd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hden_pos : (0 : ℝ) < 2 * ε * (q : ℝ) := by positivity
  have hnat_lt : ⌈5 + (5 * (m : ℝ)) / (2 * ε * (q : ℝ))⌉₊ < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_succ_self _)
      (le_trans (le_trans (le_max_right _ _) hk) k.lt_two_pow_self.le)
  have hceil_lt : (⌈5 + (5 * (m : ℝ)) / (2 * ε * (q : ℝ))⌉₊ : ℝ) < (2 ^ k : ℝ) := by
    exact_mod_cast hnat_lt
  have hle_ceil := Nat.le_ceil (5 + (5 * (m : ℝ)) / (2 * ε * (q : ℝ)))
  have hmul := (div_lt_iff₀ hden_pos).mp (by linarith :
    (5 * (m : ℝ)) / (2 * ε * (q : ℝ)) < (2 ^ k : ℝ) - 5)
  linarith

/-- Between rounds `t` and `t'` (`t ≤ t'`), every sorted coin position along `swTrajectory`
increases by at most `t' - t`. -/
theorem clm_swTrajectory_one_per_step {K : ℕ} (moveOdd : ℕ → Bool) {t t' : ℕ} (htt' : t ≤ t')
    (i : Fin K) :
    posc (swTrajectory K moveOdd t') i ≤ posc (swTrajectory K moveOdd t) i + (t' - t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, swTrajectory_succ]
    have hstep := (claim_posc (swTrajectory K moveOdd (t + d))
      (swOddRankedCoins (swTrajectory K moveOdd (t + d))) (moveOdd (t + d)) i).2
    rw [← swStep_def] at hstep; omega

/-- Single-step no-catch-up bound: if the parity class containing the `(i + 2)`-th sorted coin
(0-indexed `i.val + 1`) is not selected in `swStep pos b`, then its new sorted position is at most
`max (posc pos (i + 1)) (posc pos i + 1)`. -/
theorem posc_swStep_succ_le_max {K : ℕ} (pos : Fin K → ℕ) {i : Fin K} (hi : i.val + 1 < K)
    (b : Bool) (hb : (decide (Even (i.val + 1)) == b) = false) :
    posc (swStep pos b) ⟨i.val + 1, hi⟩ ≤ max (posc pos ⟨i.val + 1, hi⟩) (posc pos i + 1) := by
  let I : Finset (Fin K) := univ.filter fun j : Fin K ↦ j.val ≤ i.val + 1
  let T : Finset (Fin K) := I.image (coinAt pos)
  have hIcard : I.card = i.val + 2 := by
    have hbij : I.card = (univ : Finset (Fin (i.val + 2))).card := by
      symm
      refine card_bij (fun r _ ↦ ⟨r.val, by omega⟩)
        (fun r _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
        (fun a _ b _ hab ↦ Fin.ext (by simpa using congr_arg Fin.val hab))
        fun j hj ↦ ⟨⟨j.val, by have := (mem_filter.mp hj).2; omega⟩, mem_univ _, rfl⟩
    simpa using hbij
  have hTcard : i.val + 1 < T.card := by
    rw [card_image_of_injective _ (coinAt pos).injective, hIcard]; omega
  refine posc_le_of_subset_le (fun x hx ↦ ?_) hTcard
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  rcases Nat.lt_or_eq_of_le (mem_filter.mp hj).2 with hjlt | hjeq
  · have hmono : posc pos j ≤ posc pos i := posc_monotone pos (Fin.le_def.mpr (by omega))
    have hstep : swStep pos b (coinAt pos j) ≤ posc pos j + 1 := by
      rw [swStep_def, ← pos_coinAt]
      exact stepPos_le_succ pos (swOddRankedCoins pos) b (coinAt pos j)
    omega
  · have hj_eq : j = ⟨i.val + 1, hi⟩ := Fin.ext hjeq
    subst hj_eq
    cases b
    · have hev : Even (i.val + 1) := of_decide_eq_true (by simpa using hb)
      rw [swStep_coinAt_false]; simp [hev]
    · have hnev : ¬ Even (i.val + 1) := of_decide_eq_false (by simpa using hb)
      rw [swStep_coinAt_true]; simp [hnev]

/-- Multi-step no-catch-up bound: if the parity class of the `(i + 2)`-th sorted coin (0-indexed
`i.val + 1`) is never selected during `[t, t')`, then its sorted position at round `t'` is at most
`max (posc_t(i + 1)) (posc_t(i) + (t' - t))`. -/
theorem clm_nocatchup {K : ℕ} (moveOdd : ℕ → Bool) {i : Fin K} (hi : i.val + 1 < K)
    {t t' : ℕ} (htt' : t ≤ t')
    (hpar : ∀ s, t ≤ s → s < t' → (decide (Even (i.val + 1)) == moveOdd s) = false) :
    posc (swTrajectory K moveOdd t') ⟨i.val + 1, hi⟩ ≤
      max (posc (swTrajectory K moveOdd t) ⟨i.val + 1, hi⟩)
        (posc (swTrajectory K moveOdd t) i + (t' - t)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  clear htt'; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, swTrajectory_succ]
    have h1 := posc_swStep_succ_le_max (swTrajectory K moveOdd (t + d)) hi (moveOdd (t + d))
      (hpar (t + d) (by omega) (by omega))
    have h2 := ih fun s hs1 hs2 ↦ hpar s hs1 (by omega)
    have h3 := clm_swTrajectory_one_per_step moveOdd (Nat.le_add_right t d) i
    rw [Nat.add_sub_cancel_left] at h3; omega

/-! ### Section 3: Even-Coin Window `[62q, 64q]` and Full Checkpoint Table -/

/-- Discrete induction bound on `[62q, 64q]`: if at round `62q` the third and fifth sorted coins
satisfy `posc(3) ≤ 28q + B` and `posc(5) ≤ 30q + B` with `q ≥ 1`, then after `2s` further even-coin
rounds (`s ≤ q`), `posc(5) ≤ 30q + s + B`. -/
private lemma clm_even_window_62q_nat {K q B : ℕ} (hK : 5 ≤ K) (hq : 1 ≤ q)
    (h2 : posc (swTrajectory K (eveSixStageMoveOdd q) (62 * q)) ⟨2, by omega⟩ ≤ 28 * q + B)
    (h4 : posc (swTrajectory K (eveSixStageMoveOdd q) (62 * q)) ⟨4, hK⟩ ≤ 30 * q + B)
    {s : ℕ} (hs : s ≤ q) :
    posc (swTrajectory K (eveSixStageMoveOdd q) (62 * q + 2 * s)) ⟨4, hK⟩ ≤ 30 * q + s + B := by
  induction s with
  | zero => simpa using h4
  | succ s ih =>
    let cur := swTrajectory K (eveSixStageMoveOdd q) (62 * q + 2 * s)
    have hprev : posc cur ⟨4, hK⟩ ≤ 30 * q + s + B := ih (Nat.le_of_succ_le hs)
    rw [show 62 * q + 2 * (s + 1) = (62 * q + 2 * s) + 2 by omega]
    have ht2 : posc cur ⟨2, by omega⟩ + 2 ≤ 30 * q + s + B := by
      have hstep2 := clm_swTrajectory_one_per_step (eveSixStageMoveOdd q)
        (Nat.le_add_right (62 * q) (2 * s)) (⟨2, by omega⟩ : Fin K)
      rw [Nat.add_sub_cancel_left] at hstep2; change posc cur _ ≤ _ at hstep2; omega
    have hstep_t : swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 1) =
        swStep cur false := by
      rw [swTrajectory_succ, eveSixStageMoveOdd_stage5 (by omega) (by omega)]
    have ht1_3 : posc (swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 1))
        ⟨3, by omega⟩ ≤ 30 * q + s + B := by
      rw [hstep_t]
      let J : Finset (Fin K) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, hK⟩}
      have hTcard : (⟨3, by omega⟩ : Fin K).val < (J.image (coinAt cur)).card := by
        rw [card_image_of_injective _ (coinAt cur).injective,
          show J.card = 4 by simp [J, Fin.ext_iff]]
        simp
      have hsmall : ∀ j : Fin K, j.val ≤ 2 → swStep cur false (coinAt cur j) ≤ 30 * q + s + B := by
        intro j hj2
        have hj_le := posc_monotone cur (Fin.le_def.mpr hj2 : j ≤ ⟨2, by omega⟩)
        have hst := stepPos_le_succ cur (swOddRankedCoins cur) false (coinAt cur j)
        rw [← swStep_def, pos_coinAt cur] at hst; omega
      refine posc_le_of_subset_le (fun x hx ↦ ?_) hTcard
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      simp only [J, mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact hsmall _ (by simp)
      · exact hsmall _ (by simp)
      · exact hsmall _ (by simp)
      · rw [swStep_coinAt_false]
        have hev4 : Even (⟨4, hK⟩ : Fin K).val := ⟨2, rfl⟩
        simp only [hev4, not_true_eq_false, ↓reduceIte, add_zero]; exact hprev
    have ht1_4 : posc (swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 1)) ⟨4, hK⟩ ≤
        (30 * q + s + B) + 1 := by
      rw [hstep_t]
      have hst := (claim_posc cur (swOddRankedCoins cur) false ⟨4, hK⟩).2
      rw [← swStep_def] at hst; omega
    have hstep_t1 : swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 2) =
        swStep (swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 1)) false := by
      change swTrajectory K (eveSixStageMoveOdd q) (((62 * q + 2 * s) + 1) + 1) = _
      rw [swTrajectory_succ, eveSixStageMoveOdd_stage5 (by omega) (by omega)]
    rw [hstep_t1]
    have hnc := posc_swStep_succ_le_max
      (swTrajectory K (eveSixStageMoveOdd q) ((62 * q + 2 * s) + 1))
      (i := ⟨3, by omega⟩) hK false (by simp [Nat.even_iff])
    change posc _ ⟨4, hK⟩ ≤ max (posc _ ⟨4, hK⟩) _ at hnc
    omega

/-- Checkpoint upper bounds on the first five sorted coin positions at rounds `32q`, `48q`, `56q`,
`60q`, `62q`, `64q`, and `67q` under `eveSixStageMoveOdd`. For integer multiples of `q`, the real
additive slack `+ ε * q` on natural-number positions is equivalent to `+ ⌊ε * q⌋₊`. -/
structure SWTableBounds (K q : ℕ) (hK : 5 ≤ K) (ε : ℝ) : Prop where
  /-- Bounds at round `32q`: coin `1` is at `0`, and coins `2..5` are at most `16q + ⌊εq⌋₊`. -/
  row32q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (32 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ = 0 ∧ posc p ⟨1, by omega⟩ ≤ 16 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 16 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 16 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 16 * q + b
  /-- Bounds at round `48q`: coins `1, 2` are `≤ 16q + ⌊εq⌋₊`; coins `3..5` are `≤ 24q + ⌊εq⌋₊`. -/
  row48q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (48 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 16 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 16 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 24 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 24 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 24 * q + b
  /-- Bounds at round `56q`: `(16q, 24q, 24q, 28q, 28q) + ⌊εq⌋₊`. -/
  row56q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (56 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 16 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 24 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 24 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 28 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 28 * q + b
  /-- Bounds at round `60q`: `(20q, 24q, 28q, 28q, 30q) + ⌊εq⌋₊`. -/
  row60q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (60 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 20 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 24 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 28 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 28 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 30 * q + b
  /-- Bounds at round `62q`: `(20q, 26q, 28q, 30q, 30q) + ⌊εq⌋₊`. -/
  row62q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (62 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 20 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 26 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 28 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 30 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 30 * q + b
  /-- Bounds at round `64q`: `(20q, 28q, 28q, 31q, 31q) + ⌊εq⌋₊`. -/
  row64q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (64 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 20 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 28 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 28 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 31 * q + b ∧
      posc p ⟨4, hK⟩ ≤ 31 * q + b
  /-- Bounds at round `67q`: `(23q, 28q, 31q, 31q) + ⌊εq⌋₊` and `posc(5) < (67 / 2)q + εq`. -/
  row67q :
    let p := swTrajectory K (eveSixStageMoveOdd q) (67 * q); let b := ⌊ε * (q : ℝ)⌋₊
    posc p ⟨0, by omega⟩ ≤ 23 * q + b ∧ posc p ⟨1, by omega⟩ ≤ 28 * q + b ∧
      posc p ⟨2, by omega⟩ ≤ 31 * q + b ∧ posc p ⟨3, by omega⟩ ≤ 31 * q + b ∧
      (posc p ⟨4, hK⟩ : ℝ) < (67 / 2 : ℝ) * (q : ℝ) + ε * (q : ℝ)

private lemma nat_le_add_floor_of_cast_lt {x M : ℕ} {y : ℝ} (hlt : (x : ℝ) < (M : ℝ) + y) :
    x ≤ M + ⌊y⌋₊ := by
  by_contra! hgt
  have h2 : (M : ℝ) + ((⌊y⌋₊ : ℝ) + 1) ≤ (x : ℝ) := by
    exact_mod_cast (by omega : M + (⌊y⌋₊ + 1) ≤ x)
  linarith [Nat.lt_floor_add_one y]

private lemma bullet_bound_even {k h q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) (hh : 2 * h ≤ 67 * q)
    {ε : ℝ} (hε : 0 < ε) (hK : 5 + 335 / (2 * ε) < (2 ^ k : ℝ))
    {j : Fin (2 ^ k)} (hj : j.val ≤ 5) :
    posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (2 * h)) j ≤ h + ⌊ε * (q : ℝ)⌋₊ := by
  have h5 := lem_12_bound_uniform hk hq hh hε hK (eveSixStageMoveOdd q)
  rw [show ((2 * h : ℕ) : ℝ) / 2 = (h : ℝ) by push_cast; linarith] at h5
  exact (posc_monotone _ (Fin.le_def.mpr hj)).trans (nat_le_add_floor_of_cast_lt h5)

private lemma step_add_bound {K : ℕ} {f : ℕ → Bool} {t t' A C b : ℕ} {j : Fin K}
    (hj : posc (swTrajectory K f t) j ≤ A + b) (htt' : t ≤ t') (hd : A + (t' - t) ≤ C) :
    posc (swTrajectory K f t') j ≤ C + b := by
  have hst := clm_swTrajectory_one_per_step f htt' j
  omega

private lemma diamond_max_bound {K : ℕ} {f : ℕ → Bool} {t t' A M b : ℕ} {j1 j2 : Fin K}
    (hj12 : j2.val = j1.val + 1) (htt' : t ≤ t')
    (hpar : ∀ s, t ≤ s → s < t' → (decide (Even j2.val) == f s) = false)
    (h2 : posc (swTrajectory K f t) j2 ≤ M + b)
    (h1 : posc (swTrajectory K f t) j1 ≤ A + b) (hd : A + (t' - t) ≤ M) :
    posc (swTrajectory K f t') j2 ≤ M + b := by
  have heq : j2 = ⟨j1.val + 1, hj12 ▸ j2.isLt⟩ := Fin.ext hj12
  have hnc := clm_nocatchup f (hj12 ▸ j2.isLt) htt' (hj12 ▸ hpar)
  rw [← heq] at hnc
  omega

/-- All seven checkpoint rows of Eve's six-stage attack hold whenever `k ≥ 3`, `q ≥ 1`, `ε > 0`,
and `5 + 335 / (2 * ε) < 2^k`. -/
theorem sw_attack_table_bounds {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hK : 5 + 335 / (2 * ε) < (2 ^ k : ℝ)) :
    SWTableBounds (2 ^ k) q
      (Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)) ε := by
  have hK5 : 5 ≤ 2 ^ k :=
    Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hK1 : 1 ≤ 2 ^ k := by omega
  let i0 : Fin (2 ^ k) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ k) := ⟨1, by omega⟩
  let i2 : Fin (2 ^ k) := ⟨2, by omega⟩
  let i3 : Fin (2 ^ k) := ⟨3, by omega⟩
  let i4 : Fin (2 ^ k) := ⟨4, hK5⟩
  -- Row 32q
  have h32_0 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (32 * q)) i0 = 0 := by
    simpa [i0] using posc_zero_swTrajectory_false hK1 (eveSixStageMoveOdd q)
      (Nat.zero_le (32 * q)) fun s _ hs ↦ eveSixStageMoveOdd_stage1 hs
  have h32_b : ∀ j : Fin (2 ^ k), j.val ≤ 5 →
      posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (32 * q)) j ≤
        16 * q + ⌊ε * (q : ℝ)⌋₊ := fun j hj ↦ by
    rw [show 32 * q = 2 * (16 * q) by omega]; exact bullet_bound_even hk hq (by omega) hε hK hj
  -- Row 48q
  have h48_0 := step_add_bound (f := eveSixStageMoveOdd q) (t := 32 * q) (t' := 48 * q) (A := 0)
    (C := 16 * q) (b := ⌊ε * (q : ℝ)⌋₊) (j := i0) (by rw [h32_0]; omega) (by omega) (by omega)
  have h48_1 := diamond_max_bound (j1 := i0) (j2 := i1) (t := 32 * q) (t' := 48 * q) (A := 0)
    (M := 16 * q) (by simp [i0, i1]) (by omega)
    (fun s h1 h2 ↦ by simp [i1, Nat.even_iff, eveSixStageMoveOdd_stage2 h1 h2])
    (h32_b i1 (by simp [i1])) (by rw [h32_0]; omega) (by omega)
  have h48_b : ∀ j : Fin (2 ^ k), j.val ≤ 5 →
      posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (48 * q)) j ≤
        24 * q + ⌊ε * (q : ℝ)⌋₊ := fun j hj ↦ by
    rw [show 48 * q = 2 * (24 * q) by omega]; exact bullet_bound_even hk hq (by omega) hε hK hj
  -- Row 56q
  have h56_0 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (56 * q)) i0 ≤
      16 * q + ⌊ε * (q : ℝ)⌋₊ :=
    (posc_zero_swTrajectory_false hK1 (eveSixStageMoveOdd q) (t := 48 * q) (t' := 56 * q)
      (by omega) fun s h1 h2 ↦ eveSixStageMoveOdd_stage3 h1 h2).le.trans h48_0
  have h56_1 := step_add_bound (t' := 56 * q) (C := 24 * q) h48_1 (by omega) (by omega)
  have h56_2 := diamond_max_bound (j1 := i1) (j2 := i2) (t := 48 * q) (t' := 56 * q) (A := 16 * q)
    (M := 24 * q) (by simp [i1, i2]) (by omega)
    (fun s h1 h2 ↦ by simp [i2, eveSixStageMoveOdd_stage3 h1 h2])
    (h48_b i2 (by simp [i2])) h48_1 (by omega)
  have h56_b : ∀ j : Fin (2 ^ k), j.val ≤ 5 →
      posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (56 * q)) j ≤
        28 * q + ⌊ε * (q : ℝ)⌋₊ := fun j hj ↦ by
    rw [show 56 * q = 2 * (28 * q) by omega]; exact bullet_bound_even hk hq (by omega) hε hK hj
  -- Row 60q
  have h60_0 := step_add_bound (t' := 60 * q) (C := 20 * q) h56_0 (by omega) (by omega)
  have h60_1 := diamond_max_bound (j1 := i0) (j2 := i1) (t := 56 * q) (t' := 60 * q) (A := 16 * q)
    (M := 24 * q) (by simp [i0, i1]) (by omega)
    (fun s h1 h2 ↦ by simp [i1, Nat.even_iff, eveSixStageMoveOdd_stage4 h1 h2])
    h56_1 h56_0 (by omega)
  have h60_2 := step_add_bound (t' := 60 * q) (C := 28 * q) h56_2 (by omega) (by omega)
  have h60_3 := diamond_max_bound (j1 := i2) (j2 := i3) (t := 56 * q) (t' := 60 * q) (A := 24 * q)
    (M := 28 * q) (by simp [i2, i3]) (by omega)
    (fun s h1 h2 ↦ by simp [i3, Nat.even_iff, eveSixStageMoveOdd_stage4 h1 h2])
    (h56_b i3 (by simp [i3])) h56_2 (by omega)
  have h60_4 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (60 * q)) i4 ≤
      30 * q + ⌊ε * (q : ℝ)⌋₊ := by
    rw [show 60 * q = 2 * (30 * q) by omega]
    exact bullet_bound_even hk hq (by omega) hε hK (by simp [i4])
  -- Row 62q
  have h62_0 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (62 * q)) i0 ≤
      20 * q + ⌊ε * (q : ℝ)⌋₊ :=
    (posc_zero_swTrajectory_false hK1 (eveSixStageMoveOdd q) (t := 60 * q) (t' := 62 * q)
      (by omega) fun s h1 h2 ↦ eveSixStageMoveOdd_stage5 h1 (by omega)).le.trans h60_0
  have h62_1 := step_add_bound (t' := 62 * q) (C := 26 * q) h60_1 (by omega) (by omega)
  have h62_2 := diamond_max_bound (j1 := i1) (j2 := i2) (t := 60 * q) (t' := 62 * q) (A := 24 * q)
    (M := 28 * q) (by simp [i1, i2]) (by omega)
    (fun s h1 h2 ↦ by simp [i2, eveSixStageMoveOdd_stage5 h1 (by omega)])
    h60_2 h60_1 (by omega)
  have h62_3 := step_add_bound (t' := 62 * q) (C := 30 * q) h60_3 (by omega) (by omega)
  have h62_4 := diamond_max_bound (j1 := i3) (j2 := i4) (t := 60 * q) (t' := 62 * q) (A := 28 * q)
    (M := 30 * q) (by simp [i3, i4]) (by omega)
    (fun s h1 h2 ↦ by simp [i4, Nat.even_iff, eveSixStageMoveOdd_stage5 h1 (by omega)])
    h60_4 h60_3 (by omega)
  -- Row 64q
  have h64_0 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (64 * q)) i0 ≤
      20 * q + ⌊ε * (q : ℝ)⌋₊ :=
    (posc_zero_swTrajectory_false hK1 (eveSixStageMoveOdd q) (t := 62 * q) (t' := 64 * q)
      (by omega) fun s h1 h2 ↦ eveSixStageMoveOdd_stage5 (by omega) h2).le.trans h62_0
  have h64_1 := step_add_bound (t' := 64 * q) (C := 28 * q) h62_1 (by omega) (by omega)
  have h64_2 := diamond_max_bound (j1 := i1) (j2 := i2) (t := 62 * q) (t' := 64 * q) (A := 26 * q)
    (M := 28 * q) (by simp [i1, i2]) (by omega)
    (fun s h1 h2 ↦ by simp [i2, eveSixStageMoveOdd_stage5 (by omega) h2])
    h62_2 h62_1 (by omega)
  have h64_4 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (64 * q)) i4 ≤
      31 * q + ⌊ε * (q : ℝ)⌋₊ := by
    have hew := clm_even_window_62q_nat hK5 hq h62_2 h62_4 (le_refl q)
    rw [show 62 * q + 2 * q = 64 * q by omega] at hew; exact le_trans hew (by omega)
  have h64_3 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (64 * q)) i3 ≤
      31 * q + ⌊ε * (q : ℝ)⌋₊ :=
    (posc_monotone _ (Fin.le_def.mpr (by simp [i3, i4]))).trans h64_4
  -- Row 67q
  have h67_0 := step_add_bound (t' := 67 * q) (C := 23 * q) h64_0 (by omega) (by omega)
  have h67_1 := diamond_max_bound (j1 := i0) (j2 := i1) (t := 64 * q) (t' := 67 * q) (A := 20 * q)
    (M := 28 * q) (by simp [i0, i1]) (by omega)
    (fun s h1 _ ↦ by simp [i1, Nat.even_iff, eveSixStageMoveOdd_stage6 h1])
    h64_1 h64_0 (by omega)
  have h67_2 := step_add_bound (t' := 67 * q) (C := 31 * q) h64_2 (by omega) (by omega)
  have h67_3 := diamond_max_bound (j1 := i2) (j2 := i3) (t := 64 * q) (t' := 67 * q) (A := 28 * q)
    (M := 31 * q) (by simp [i2, i3]) (by omega)
    (fun s h1 _ ↦ by simp [i3, Nat.even_iff, eveSixStageMoveOdd_stage6 h1])
    h64_3 h64_2 (by omega)
  have h67_4 : (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q)) i4 : ℝ) <
      (67 / 2 : ℝ) * (q : ℝ) + ε * (q : ℝ) := by
    have h5 := lem_12_bound_uniform hk hq (le_refl (67 * q)) hε hK (eveSixStageMoveOdd q)
    have hle45 : posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q)) i4 ≤
        posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q))
          ⟨5, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ :=
      posc_monotone _ (Fin.le_def.mpr (by simp [i4]))
    have hle_real : (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q)) i4 : ℝ) ≤
        (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q))
          ⟨5, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) := by
      exact_mod_cast hle45
    have hcast : ((67 * q : ℕ) : ℝ) / 2 = (67 / 2 : ℝ) * (q : ℝ) := by push_cast; linarith
    linarith
  exact ⟨⟨h32_0, h32_b i1 (by simp [i1]), h32_b i2 (by simp [i2]), h32_b i3 (by simp [i3]),
      h32_b i4 (by simp [i4])⟩,
    ⟨h48_0, h48_1, h48_b i2 (by simp [i2]), h48_b i3 (by simp [i3]), h48_b i4 (by simp [i4])⟩,
    ⟨h56_0, h56_1, h56_2, h56_b i3 (by simp [i3]), h56_b i4 (by simp [i4])⟩,
    ⟨h60_0, h60_1, h60_2, h60_3, h60_4⟩,
    ⟨h62_0, h62_1, h62_2, h62_3, h62_4⟩,
    ⟨h64_0, h64_1, h64_2, h64_3, h64_4⟩,
    ⟨h67_0, h67_1, h67_2, h67_3, h67_4⟩⟩

/-- Half-rate fifth-coin bound on `[62q, 64q]` under Eve's six-stage schedule: for `k ≥ 3`,
`q ≥ 1`, `ε > 0`, `5 + 335 / (2 * ε) < 2^k`, and any even `d ≤ 2q`, after round `62q + d` it holds
that `posc_{62q + d}(5) ≤ 30q + d / 2 + εq`. -/
theorem clm_even_window_62q {k q d : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hK : 5 + 335 / (2 * ε) < (2 ^ k : ℝ)) (hd_even : Even d) (hd_le : d ≤ 2 * q) :
    (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (62 * q + d))
      ⟨4, Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) ≤
      30 * (q : ℝ) + (d : ℝ) / 2 + ε * (q : ℝ) := by
  have htab := sw_attack_table_bounds hk hq hε hK
  obtain ⟨s, rfl⟩ := hd_even
  rw [show 62 * q + (s + s) = 62 * q + 2 * s by omega]
  have hK5 : 5 ≤ 2 ^ k :=
    Nat.le_trans (by decide : 5 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hcast : (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (62 * q + 2 * s))
      ⟨4, hK5⟩ : ℝ) ≤ 30 * (q : ℝ) + (s : ℝ) + (⌊ε * (q : ℝ)⌋₊ : ℝ) := by
    exact_mod_cast clm_even_window_62q_nat hK5 hq htab.row62q.2.2.1 htab.row62q.2.2.2.2 (by omega)
  have hfl : (⌊ε * (q : ℝ)⌋₊ : ℝ) ≤ ε * (q : ℝ) := Nat.floor_le (by positivity)
  rw [show ((s + s : ℕ) : ℝ) = (s : ℝ) + (s : ℝ) by push_cast; rfl]
  linarith

/-- After `67q` rounds of `eveSixStageMoveOdd q` on `2^k` coins (`k ≥ 3`, `q ≥ 1`, `ε > 0`, and
`5 + 335 / (2 * ε) < 2^k`), the fourth sorted coin position is at most `(31 + ε) * q`. -/
theorem posc_three_eveSixStage_67q_le {k q : ℕ} (hk : 3 ≤ k) (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε)
    (hK : 5 + 335 / (2 * ε) < (2 ^ k : ℝ)) :
    (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q))
      ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) ≤
      (31 + ε) * (q : ℝ) := by
  have h67 := (sw_attack_table_bounds hk hq hε hK).row67q.2.2.2.1
  have hcast : (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q))
      ⟨3, Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)⟩ : ℝ) ≤
      31 * (q : ℝ) + (⌊ε * (q : ℝ)⌋₊ : ℝ) := by exact_mod_cast h67
  linarith [Nat.floor_le (by positivity : 0 ≤ ε * (q : ℝ))]

/-! ### Section 4: Counterexample for Arbitrary Blocklength Schedules -/

private lemma card_zero_swStep_false {K c : ℕ} {pos : Fin K → ℕ}
    (hc : 2 * c ≤ #{x : Fin K | pos x = 0}) :
    c ≤ #{x : Fin K | swStep pos false x = 0} := by
  have hcK : 2 * c ≤ K :=
    hc.trans (by simpa using (univ.filter fun x : Fin K ↦ pos x = 0).card_le_univ)
  let emb : Fin c → Fin K := fun r ↦ coinAt pos ⟨2 * r.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦ by
    have hval := congr_arg Fin.val ((coinAt pos).injective hab)
    dsimp at hval; exact Fin.ext (by omega)
  calc
    c = (univ.image emb).card := by rw [card_image_of_injective _ hemb_inj]; simp
    _ ≤ #{x : Fin K | swStep pos false x = 0} := by
      refine card_le_card fun x hx ↦ ?_
      obtain ⟨r, _, rfl⟩ := mem_image.mp hx
      simp only [mem_filter, mem_univ, true_and, emb]
      let j : Fin K := ⟨2 * r.val, by omega⟩
      have hj_zero : posc pos j = 0 := by
        have hlt : j.val < #{x : Fin K | pos x ≤ 0} := by
          rw [show (univ.filter fun x : Fin K ↦ pos x ≤ 0) =
            (univ.filter fun x : Fin K ↦ pos x = 0) by ext y; simp]
          exact lt_of_lt_of_le (by dsimp [j]; omega) hc
        have hle := (posc_le_iff_lt_card_filter pos j 0).mpr hlt
        omega
      change swStep pos false (coinAt pos j) = 0
      rw [swStep_coinAt_false, hj_zero]
      have hev : Even j.val := ⟨r.val, by dsimp [j]; omega⟩
      simp [hev]

private lemma card_zero_swTrajectory_false {K m : ℕ} :
    ∀ {c : ℕ}, c * 2 ^ m ≤ K → c ≤ #{x : Fin K | swTrajectory K (fun _ ↦ false) m x = 0} := by
  induction m with
  | zero =>
    intro c hc
    have hcard : #{x : Fin K | swTrajectory K (fun _ ↦ false) 0 x = 0} = K := by simp
    omega
  | succ m ih =>
    intro c hc
    rw [swTrajectory_succ]
    exact card_zero_swStep_false (ih (by rw [Nat.pow_succ] at hc; linarith))

/-- If `K ≥ 4 * 2^m`, selecting the 1-indexed even-ranked coins (`moveOdd = false`) for `m` rounds
leaves at least four coins at position `0`, so `posc_m(4) = 0`. -/
theorem posc_swTrajectory_false_zero {K m : ℕ} (hK : 4 * 2 ^ m ≤ K) :
    posc (swTrajectory K (fun _ ↦ false) m) ⟨3, by have := Nat.one_le_two_pow (n := m); omega⟩ =
      0 := by
  have hcard := card_zero_swTrajectory_false hK
  have hlt : (⟨3, by have := Nat.one_le_two_pow (n := m); omega⟩ : Fin K).val <
      #{x : Fin K | swTrajectory K (fun _ ↦ false) m x ≤ 0} := by
    rw [show (univ.filter fun x : Fin K ↦ swTrajectory K (fun _ ↦ false) m x ≤ 0) =
      (univ.filter fun x : Fin K ↦ swTrajectory K (fun _ ↦ false) m x = 0) by ext y; simp]
    exact lt_of_lt_of_le (by simp) hcard
  exact Nat.eq_zero_of_le_zero ((posc_le_iff_lt_card_filter _ _ 0).mpr hlt)

/-- For every `ε > 0` and every blocklength schedule `n : ℕ → ℕ`, for all sufficiently large
message lengths `k`, no list-decoding map `decode` makes the Spencer-Winkler encoder
`swEncoder k (n k)` into a `(3, 31 / 67 + ε)`-list decodable feedback protocol. -/
theorem sw_not_three_list_decodable_eventually {ε : ℝ} (hε : 0 < ε) (n : ℕ → ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      ¬ ∃ decode, IsListDecodableProtocol 3 (31 / 67 + ε) ⟨swEncoder k (n k), decode⟩ := by
  let Q₀ : ℕ := ⌈2 / ε⌉₊ + 1
  let k₀ : ℕ := max (67 * Q₀ + 2) (⌈5 + 335 / ε⌉₊ + 3)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [exists_decoder_isListDecodable_iff_bobWinsCoinGame, not_bobWinsCoinGame_iff,
    eveWinsCoinGame_def, encoderToBobStrategy_swEncoder]
  change ∃ choices : Fin (n k) → Bool,
    EveWinsAtEnd 3 (31 / 67 + ε) (n k)
      (playCoinGame (swBobStrategy (2 ^ k) (n k)) choices (Fin.last (n k)))
  have hk3 : 3 ≤ k :=
    le_trans (by omega : 3 ≤ ⌈5 + 335 / ε⌉₊ + 3) (le_trans (le_max_right _ _) hk)
  have h3lt : 3 < 2 ^ k :=
    Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have htraj_play : ∀ f : ℕ → Bool,
      playCoinGame (swBobStrategy (2 ^ k) (n k)) (fun t ↦ f t.val) (Fin.last (n k)) =
        swTrajectory (2 ^ k) f (n k) := fun f ↦ by
    rw [playCoinGame_swBobStrategy, Fin.val_last]
    exact swTrajectory_congr fun s hs ↦ by simp [hs]
  by_cases hsmall : n k / 67 < Q₀
  · refine ⟨fun _ ↦ false, ?_⟩
    rw [htraj_play (fun _ ↦ false), eveWinsAtEnd_iff_posc_le h3lt]
    have hnk_le : n k + 2 ≤ k := by
      have h1 : 67 * Q₀ + 2 ≤ k := le_trans (le_max_left _ _) hk
      have hdiv := Nat.div_add_mod (n k) 67
      have hmod := Nat.mod_lt (n k) (by decide : 0 < 67)
      omega
    have hpow : 4 * 2 ^ (n k) ≤ 2 ^ k := by
      rw [show 4 * 2 ^ (n k) = 2 ^ (n k + 2) by ring]
      exact Nat.pow_le_pow_right (by decide) hnk_le
    rw [posc_swTrajectory_false_zero hpow]
    push_cast; positivity
  · push Not at hsmall
    let q : ℕ := n k / 67
    let r : ℕ := n k % 67
    have hq_ge : Q₀ ≤ q := hsmall
    have hq1 : 1 ≤ q := by dsimp [Q₀] at hq_ge; omega
    refine ⟨fun t ↦ eveSixStageMoveOdd q t.val, ?_⟩
    rw [htraj_play (eveSixStageMoveOdd q), eveWinsAtEnd_iff_posc_le h3lt]
    have hε2 : 0 < ε / 2 := by linarith
    have hK_large : 5 + 335 / (2 * (ε / 2)) < (2 ^ k : ℝ) := by
      rw [show 2 * (ε / 2) = ε by ring]
      have hk_ceil : ⌈5 + 335 / ε⌉₊ + 3 ≤ k := le_trans (le_max_right _ _) hk
      have hnat_lt : ⌈5 + 335 / ε⌉₊ < 2 ^ k := by have := k.lt_two_pow_self; omega
      have hcast_lt : (⌈5 + 335 / ε⌉₊ : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast hnat_lt
      exact (Nat.le_ceil (5 + 335 / ε)).trans_lt hcast_lt
    have h67q := posc_three_eveSixStage_67q_le hk3 hq1 hε2 hK_large
    have hdiv : 67 * q + r = n k := Nat.div_add_mod (n k) 67
    have hr_lt : r < 67 := Nat.mod_lt (n k) (by decide)
    have hrem := clm_swTrajectory_one_per_step (eveSixStageMoveOdd q)
      (t := 67 * q) (t' := n k) (by omega) ⟨3, h3lt⟩
    rw [show n k - 67 * q = r by omega] at hrem
    have hrem_real : (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (n k)) ⟨3, h3lt⟩ : ℝ) ≤
        (posc (swTrajectory (2 ^ k) (eveSixStageMoveOdd q) (67 * q)) ⟨3, h3lt⟩ : ℝ) + (r : ℝ) := by
      exact_mod_cast hrem
    have hr_le : (r : ℝ) ≤ 66 := by exact_mod_cast (by omega : r ≤ 66)
    have hεq_gt : 2 < ε * (q : ℝ) := by
      have hq_real : (⌈2 / ε⌉₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_ge
      have h2div : 2 / ε < (q : ℝ) := lt_of_le_of_lt (Nat.le_ceil (2 / ε)) (by linarith)
      linarith [(div_lt_iff₀ hε).mp h2div]
    rw [show (n k : ℝ) = 67 * (q : ℝ) + (r : ℝ) by exact_mod_cast hdiv.symm]
    linarith [show 0 ≤ ε * (r : ℝ) by positivity, Nat.cast_nonneg (α := ℝ) r]

/-- For every `ε > 0` and every blocklength schedule `n : ℕ → ℕ`, the Spencer-Winkler feedback code
`swFeedbackCode 3 n` is not asymptotically `(3, 31 / 67 + ε)`-list decodable. -/
theorem thm_counterexample_asymptotic {ε : ℝ} (hε : 0 < ε) (n : ℕ → ℕ) :
    ¬ IsAsymptoticListFeedbackCode 3 (31 / 67 + ε) (swFeedbackCode 3 n) := by
  rw [isAsymptoticListFeedbackCode_iff]
  rintro ⟨k₁, hk₁⟩
  obtain ⟨k₀, hk₀⟩ := sw_not_three_list_decodable_eventually hε n
  let k := max k₀ k₁
  exact hk₀ k (le_max_left _ _)
    ⟨topCoinsDecoder 3 (swEncoder k (n k)), hk₁ k (le_max_right _ _)⟩

/-- For every `ε > 0` and every blocklength schedule `n : ℕ → ℕ`, the Spencer-Winkler feedback code
`swFeedbackCode 3 n` is not a `(3, 31 / 67 + ε)`-list feedback code. -/
theorem thm_counterexample {ε : ℝ} (hε : 0 < ε) (n : ℕ → ℕ) :
    ¬ IsListFeedbackCode 3 (31 / 67 + ε) (swFeedbackCode 3 n) :=
  fun h ↦ thm_counterexample_asymptotic hε n h.toAsymptotic

/-- The Spencer-Winkler three-list corruption threshold `31 / 67` is strictly below the general
three-list upper-bound radius `7 / 15 = 1 / 2 - 1 / (2 ^ (3 + 2) - 2)`. -/
theorem counterexample_radius_lt_seven_fifteenths :
    (31 : ℝ) / 67 < 7 / 15 ∧ (7 : ℝ) / 15 = 1 / 2 - 1 / (2 ^ (3 + 2) - 2) := by
  norm_num

end Papers.arxiv_2410_01951
