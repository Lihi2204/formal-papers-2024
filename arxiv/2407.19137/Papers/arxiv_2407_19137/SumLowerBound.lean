module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew J. Young, "Completely greedy coin
   sets", arXiv:2407.19137, https://arxiv.org/abs/2407.19137v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Papers.arxiv_2407_19137.CompleteGreediness
public import Papers.arxiv_2407_19137.CostBounds
public import Papers.arxiv_2407_19137.Defs
public import Papers.arxiv_2407_19137.ProductSum

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Cumulative Cost Lower Bound for Infinite Completely Greedy Coin Sets

This module formalizes the modified ratio sequence `b_n`, its partial sums `s_n`, the lower bound
`s_n ≥ max { n, log₂ c_{n+1} - 1 }`, and the cumulative cost lower bound
`cost(c_{n+1} - 1 ; C) ≥ (s_n / 2) * c_{n+1} + o(n * c_{n+1})` from Lemma 9 of Andrew J. Young,
*"Completely greedy coin sets"* (`arXiv:2407.19137`).

## Main declarations

* `Papers.arxiv_2407_19137.seqB`, `Papers.arxiv_2407_19137.seqS`: modified ratio sequence
  `b_n` and its partial sum `s_n = ∑ k ∈ Icc 1 n, (b_k - 1)`.
* `Papers.arxiv_2407_19137.le_seqS`, `Papers.arxiv_2407_19137.seqS_le_ceilSum`,
  `Papers.arxiv_2407_19137.log_coin_sub_one_le_seqS`,
  `Papers.arxiv_2407_19137.max_le_seqS`: linear and logarithmic lower bounds on `seqS C n`.
* `Papers.arxiv_2407_19137.lemma_sum_lb`, `Papers.arxiv_2407_19137.lemma_sum_lb_seqS`,
  `Papers.arxiv_2407_19137.lemma_sum_lb_eps`: cumulative cost lower bound at
  `coin C (n + 1) - 1`.

## Source correspondence

* Section 4, Lemma 9 (`lemma_sum_lb`): `seqB`, `seqS`, `le_seqS`, `seqS_le_ceilSum`,
  `log_coin_sub_one_le_seqS`, `max_le_seqS`, `lemma_sum_lb`, `lemma_sum_lb_seqS`,
  `lemma_sum_lb_eps`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2407_19137

open Finset Filter

/-! ### Modified ratio sequence and logarithmic lower bound -/

private noncomputable def seqPairRec (C : Set ℕ) (n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0)
    (fun k ih ↦
      if k = 0 then (ceilRatio C 1, ceilRatio C 1 - 1)
      else
        let q := coin C (k + 2) / coin C (k + 1)
        let b := if q ≤ ih.2 then ceilRatio C (k + 1) else q
        (b, ih.2 + (b - 1))) n

/-- Modified ratio sequence `b_n` used in the cumulative cost lower bound. -/
noncomputable def seqB (C : Set ℕ) (n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0)
    (fun k ih ↦
      if k = 0 then (ceilRatio C 1, ceilRatio C 1 - 1)
      else
        let q := coin C (k + 2) / coin C (k + 1)
        let b := if q ≤ ih.2 then ceilRatio C (k + 1) else q
        (b, ih.2 + (b - 1))) n).1

/-- Prefix sum `s_n = ∑ k ∈ Icc 1 n, (seqB C k - 1)`. -/
noncomputable def seqS (C : Set ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (seqB C k - 1)

private theorem seqPairRec_step {C : Set ℕ} {n : ℕ} (hn0 : n ≠ 0) :
    seqPairRec C (n + 1) =
      (let q := coin C (n + 2) / coin C (n + 1)
       let b := if q ≤ (seqPairRec C n).2 then ceilRatio C (n + 1) else q
       (b, (seqPairRec C n).2 + (b - 1))) := by
  change (if n = 0 then (ceilRatio C 1, ceilRatio C 1 - 1)
    else let q := coin C (n + 2) / coin C (n + 1)
      let b := if q ≤ (seqPairRec C n).2 then ceilRatio C (n + 1) else q
      (b, (seqPairRec C n).2 + (b - 1))) = _
  exact ite_eq_right hn0

private theorem seqPairRec_snd (C : Set ℕ) (n : ℕ) : (seqPairRec C n).2 = seqS C n := by
  induction n with
  | zero => simp [seqPairRec, seqS]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [seqPairRec, seqS, seqB]
    · rw [seqS, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← seqS, ← ih]
      have h2 : (seqPairRec C (n + 1)).1 = seqB C (n + 1) := rfl
      rw [← h2, seqPairRec_step hn0]

/-- Initial value `seqB C 1 = ceilRatio C 1`. -/
theorem seqB_one (C : Set ℕ) : seqB C 1 = ceilRatio C 1 := rfl

/-- Recurrence for `seqB C (n + 1)` when `n ≥ 1`. -/
theorem seqB_succ {C : Set ℕ} {n : ℕ} (hn : 1 ≤ n) :
    seqB C (n + 1) =
      if coin C (n + 2) / coin C (n + 1) ≤ seqS C n then ceilRatio C (n + 1)
      else coin C (n + 2) / coin C (n + 1) := by
  have hsnd := seqPairRec_snd C n
  have h1 : seqB C (n + 1) = (seqPairRec C (n + 1)).1 := rfl
  rw [h1, seqPairRec_step (by omega : n ≠ 0), hsnd]

/-- Definitional unfolding lemma for `seqS`. -/
theorem seqS_def (C : Set ℕ) (n : ℕ) :
    seqS C n = ∑ k ∈ Finset.Icc 1 n, (seqB C k - 1) := rfl

/-- `seqS C 0 = 0`. -/
@[simp]
theorem seqS_zero (C : Set ℕ) : seqS C 0 = 0 := by simp [seqS]

/-- One-step recurrence for `seqS`. -/
theorem seqS_succ (C : Set ℕ) (n : ℕ) :
    seqS C (n + 1) = seqS C n + (seqB C (n + 1) - 1) := by
  rw [seqS, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ← seqS]

private theorem le_seqS_and_two_le_seqB {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (n : ℕ) : n ≤ seqS C n ∧ (1 ≤ n → 2 ≤ seqB C n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih_s, ih_b⟩
    rcases n with _ | m
    · have h2 := two_le_ceilRatio hC hinf le_rfl
      rw [seqS_succ, seqS_zero, zero_add, seqB_one]
      omega
    · have ih_b' := ih_b (by omega)
      have hceil := two_le_ceilRatio hC hinf (by omega : 1 ≤ m + 2)
      have hsb : seqB C (m + 2) =
          if coin C (m + 3) / coin C (m + 2) ≤ seqS C (m + 1) then ceilRatio C (m + 2)
          else coin C (m + 3) / coin C (m + 2) :=
        seqB_succ (by omega : 1 ≤ m + 1)
      rw [show m + 1 + 1 = m + 2 from rfl, seqS_succ, hsb]
      by_cases hq : coin C (m + 3) / coin C (m + 2) ≤ seqS C (m + 1)
      · rw [ite_eq_left hq]
        exact ⟨by omega, fun _ ↦ hceil⟩
      · rw [ite_eq_right hq]
        have hnot : seqS C (m + 1) + 1 ≤ coin C (m + 3) / coin C (m + 2) := by omega
        exact ⟨by omega, fun _ ↦ by omega⟩

/-- Linear lower bound `n ≤ seqS C n`. -/
theorem le_seqS {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) (n : ℕ) :
    n ≤ seqS C n :=
  (le_seqS_and_two_le_seqB hC hinf n).1

private theorem seqB_le_ceilRatio {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    {n : ℕ} (hn : 1 ≤ n) : seqB C n ≤ ceilRatio C n := by
  rcases n with _ | _ | m
  · omega
  · rw [seqB_one]
  · rw [seqB_succ (by omega : 1 ≤ m + 1)]
    split_ifs
    · exact le_rfl
    · have hpos : 1 ≤ coin C (m + 2) := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
      have heq1 : m + 1 + 2 = m + 3 := by omega
      have heq2 : m + 2 + 1 = m + 3 := by omega
      have heq3 : m + 1 + 1 = m + 2 := by omega
      rw [ceilRatio_def, heq1, heq2, heq3]
      exact Nat.div_le_div_right (by omega)

/-- Upper bound `seqS C n ≤ ceilSum C n`. -/
theorem seqS_le_ceilSum {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) (n : ℕ) :
    seqS C n ≤ ceilSum C n := by
  rw [seqS_def, ceilSum_def]
  exact Finset.sum_le_sum fun k hk ↦
    Nat.sub_le_sub_right (seqB_le_ceilRatio hC hinf (Finset.mem_Icc.mp hk).1) 1

private theorem self_le_two_pow_sub_one {a : ℕ} (ha : 1 ≤ a) : a ≤ 2 ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases a with _ | b
    · decide
    · have ih' := ih (by omega)
      have hpos : 1 ≤ 2 ^ (b + 1 - 1) := Nat.one_le_two_pow
      have hpow : 2 ^ (b + 1 + 1 - 1) = 2 * 2 ^ (b + 1 - 1) := by
        rw [show b + 1 + 1 - 1 = (b + 1 - 1) + 1 by omega, pow_succ']
      omega

private theorem add_one_le_two_pow_sub_one {a : ℕ} (ha : 3 ≤ a) : a + 1 ≤ 2 ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases lt_or_ge a 3 with ha3 | ha3
    · interval_cases a
      · omega
      · omega
      · decide
    · have ih' := ih ha3
      rw [show a + 1 - 1 = (a - 1) + 1 by omega, pow_succ']
      omega

private theorem coin_succ_le_two_pow_seqS_add_one {C : Set ℕ} (hC : IsCoinSet C)
    (hinf : C.Infinite) (n : ℕ) : coin C (n + 1) ≤ 2 ^ (seqS C n + 1) := by
  induction n with
  | zero => rw [coin_one hC, seqS_zero]; decide
  | succ n ih =>
    rcases n with _ | m
    · have h2 : 1 ≤ coin C (1 + 1) := coin_pos hC (by decide) (fun hf ↦ absurd hf hinf)
      have hs1 : seqS C 1 + 1 = coin C (1 + 1) := by
        rw [seqS_succ, seqS_zero, zero_add, seqB_one, ceilRatio_def, coin_one hC,
          Nat.add_sub_cancel, Nat.div_one]
        omega
      rw [hs1]
      exact Nat.lt_two_pow_self.le
    · have hk_pos : 0 < coin C (m + 2) := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
      have hb2 : 2 ≤ seqB C (m + 2) := (le_seqS_and_two_le_seqB hC hinf (m + 2)).2 (by omega)
      have hexp : seqS C (m + 2) + 1 = (seqB C (m + 2) - 1) + (seqS C (m + 1) + 1) := by
        rw [show m + 2 = (m + 1) + 1 from rfl, seqS_succ]; omega
      set q := coin C (m + 3) / coin C (m + 2)
      set r := coin C (m + 3) % coin C (m + 2)
      have hdiv_mod : q * coin C (m + 2) + r = coin C (m + 3) := by
        rw [mul_comm]; exact Nat.div_add_mod (coin C (m + 3)) (coin C (m + 2))
      have hr_lt : r < coin C (m + 2) := Nat.mod_lt _ hk_pos
      have hsb_eq : seqB C (m + 2) = if q ≤ seqS C (m + 1) then ceilRatio C (m + 2) else q := by
        simpa [q] using seqB_succ (C := C) (n := m + 1) (by omega)
      by_cases hq : q ≤ seqS C (m + 1)
      · have hceil2 : 2 ≤ ceilRatio C (m + 2) := two_le_ceilRatio hC hinf (by omega)
        have hsb : seqB C (m + 2) = ceilRatio C (m + 2) := hsb_eq.trans (ite_eq_left hq)
        have hceil_mul : coin C (m + 3) ≤ ceilRatio C (m + 2) * coin C (m + 2) := by
          have hdm := Nat.div_add_mod (coin C (m + 3) + coin C (m + 2) - 1) (coin C (m + 2))
          have hmod := Nat.mod_lt (coin C (m + 3) + coin C (m + 2) - 1) hk_pos
          rw [ceilRatio_def, show m + 2 + 1 = m + 3 from rfl, mul_comm]; omega
        have hstep : coin C (m + 3) ≤ 2 ^ (seqB C (m + 2) - 1) * coin C (m + 2) := by
          rw [hsb]
          exact hceil_mul.trans (Nat.mul_le_mul_right _ (self_le_two_pow_sub_one (by omega)))
        rw [show m + 2 + 1 = m + 3 from rfl, hexp, pow_add]
        exact hstep.trans (Nat.mul_le_mul_left _ ih)
      · have hsb : seqB C (m + 2) = q := hsb_eq.trans (ite_eq_right hq)
        have hsk : m + 1 ≤ seqS C (m + 1) := le_seqS hC hinf (m + 1)
        rcases lt_or_ge q 3 with hq3 | hq3
        · obtain rfl : m = 0 := by omega
          simp only [zero_add] at hsk hq hq3 hdiv_mod hr_lt hsb hb2
          have hq_ge2 : 2 ≤ q := by
            have h1 : seqB C 2 = q := hsb
            have h2 : 2 ≤ seqB C 2 := hb2
            omega
          have hq2 : q = 2 := by omega
          have hs1_eq : seqS C 1 = 1 := by
            have h1 : ¬ (2 ≤ seqS C 1) := by rwa [hq2] at hq
            omega
          have hc2_eq : coin C 2 = 2 := by
            have hs1_def : seqS C 1 = coin C 2 - 1 := by
              rw [show (1 : ℕ) = 0 + 1 from rfl, seqS_succ, seqS_zero, zero_add, seqB_one,
                ceilRatio_def, coin_one hC, Nat.add_sub_cancel, Nat.div_one]
            have hc2_pos : 1 ≤ coin C 2 := coin_pos hC (by decide) (fun hf ↦ absurd hf hinf)
            omega
          have hs2_eq : seqS C 2 = 2 := by
            rw [show (2 : ℕ) = 1 + 1 from rfl, seqS_succ, hs1_eq, hsb, hq2]
          have hc3_le : coin C 3 ≤ 5 := by
            have h1 : q * coin C 2 + r = coin C 3 := hdiv_mod
            have h2 : r < coin C 2 := hr_lt
            rw [hq2] at h1
            rw [hc2_eq] at h1 h2
            omega
          rw [show 0 + 2 + 1 = 3 from rfl, show 0 + 2 = 2 from rfl, hs2_eq]
          omega
        · have hlt_mul : coin C (m + 3) ≤ (q + 1) * coin C (m + 2) := by
            rw [← hdiv_mod, Nat.add_one_mul]; omega
          have hstep : coin C (m + 3) ≤ 2 ^ (seqB C (m + 2) - 1) * coin C (m + 2) := by
            rw [hsb]
            exact hlt_mul.trans (Nat.mul_le_mul_right _ (add_one_le_two_pow_sub_one hq3))
          rw [show m + 2 + 1 = m + 3 from rfl, hexp, pow_add]
          exact hstep.trans (Nat.mul_le_mul_left _ ih)

/-- Logarithmic lower bound `Real.log (coin C (n + 1)) / Real.log 2 - 1 ≤ seqS C n`. -/
theorem log_coin_sub_one_le_seqS {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (n : ℕ) : Real.log (coin C (n + 1)) / Real.log 2 - 1 ≤ seqS C n := by
  have hpos : (0 : ℝ) < coin C (n + 1) :=
    Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hleR : (coin C (n + 1) : ℝ) ≤ (2 : ℝ) ^ (seqS C n + 1) := by
    exact_mod_cast coin_succ_le_two_pow_seqS_add_one hC hinf n
  have hlog_le : Real.log (coin C (n + 1)) ≤ ((seqS C n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log hpos hleR
  push_cast at hlog_le
  rw [sub_le_iff_le_add, div_le_iff₀ hlog2]
  linarith

/-- Combined lower bound `max (n : ℝ) (Real.log (coin C (n + 1)) / Real.log 2 - 1) ≤ seqS C n`. -/
theorem max_le_seqS {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) (n : ℕ) :
    max (n : ℝ) (Real.log (coin C (n + 1)) / Real.log 2 - 1) ≤ seqS C n :=
  max_le (Nat.cast_le.mpr (le_seqS hC hinf n)) (log_coin_sub_one_le_seqS hC hinf n)

/-! ### Error recursion and cumulative cost lower bound -/

private theorem ceilRatio_eq_add_one {a b q r : ℕ} (hb : 0 < b) (hr0 : 0 < r) (hrb : r < b)
    (h : q * b + r = a) : (a + b - 1) / b = q + 1 := by
  have hmul : b * (q + 1) = q * b + b := by ring
  have heq : a + b - 1 = (r - 1) + b * (q + 1) := by omega
  rw [heq, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]

private theorem ceilRatio_eq_of_mod_zero {a b q : ℕ} (hb : 0 < b) (h : q * b = a) :
    (a + b - 1) / b = q := by
  rcases q with _ | q
  · rw [zero_mul] at h; subst h; exact Nat.div_eq_of_lt (by omega)
  · have hmul : (q + 1) * b = q * b + b := Nat.add_one_mul q b
    have hcomm : b * (q + 1) = (q + 1) * b := mul_comm _ _
    have heq : a + b - 1 = (b - 1) + b * (q + 1) := by omega
    rw [heq, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]

private theorem prefixCoinSet_eq_of_lt {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite) (k : ℕ) :
    ∀ x ≤ coin C (k + 1) - 1, x ∈ prefixCoinSet C k ↔ x ∈ C := by
  intro x hx
  have hc_pos : 1 ≤ coin C (k + 1) := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
  refine ⟨fun h ↦ h.1, fun hxC ↦ ⟨hxC, ?_⟩⟩
  obtain ⟨j, hj1, _, rfl⟩ := exists_coin_eq hxC
  refine ⟨j, hj1, ?_, rfl⟩
  by_contra hj
  have hj_ge : k + 1 ≤ j := by omega
  have hle : coin C (k + 1) ≤ coin C j := coin_le_coin_of_infinite hinf (by omega) hj_ge
  omega

private theorem prefixCoinSet_succ_sdiff {C : Set ℕ} (hinf : C.Infinite) (k : ℕ) :
    prefixCoinSet C (k + 1) \ {coin C (k + 1)} = prefixCoinSet C k := by
  rw [prefixCoinSet_succ k (fun hf ↦ absurd hf hinf)]
  ext x
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun heq ↦ absurd heq hne) id,
    fun hx ↦ ⟨Or.inr hx, ne_of_lt (mem_prefixCoinSet_lt_succ (fun hf ↦ absurd hf hinf) hx)⟩⟩

private noncomputable def stepDelta (C : Set ℕ) (n : ℕ) : ℝ :=
  let q := coin C (n + 1) / coin C n
  let m := min q (coin C n - 1)
  ∑ i ∈ Finset.range m, (grdCost C (coin C n - 1 - i) : ℝ)

private noncomputable def errSeq (C : Set ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if _ : n = 0 then 0
    else
      let m := n + 1
      let q := coin C (m + 1) / coin C m
      let r := coin C (m + 1) % coin C m
      if 0 < r ∧ q ≤ seqS C n then
        ((q + 1 : ℕ) : ℝ) * errSeq C n + stepDelta C m
      else
        (q : ℝ) * errSeq C n

private theorem errSeq_nonneg (C : Set ℕ) (n : ℕ) : 0 ≤ errSeq C n := by
  induction n with
  | zero => simp [errSeq]
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [errSeq]
    · rw [errSeq, dite_eq_right (fun h ↦ absurd h hn0)]
      dsimp only
      split_ifs
      · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ih)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) ih

private theorem totalCost_coin_succ_sub_one_ge {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {n : ℕ} (hn : 1 ≤ n) :
    (seqS C n : ℝ) / 2 * coin C (n + 1) - errSeq C n ≤ totalCost C (coin C (n + 1) - 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | k
    · have hC1 : IsCoinSet (prefixCoinSet C 1) := isCoinSet_prefixCoinSet hC le_rfl
      have hg1 : IsGreedy (prefixCoinSet C 1) := hcg _ (isSubCoinSet_prefixCoinSet hC le_rfl)
      have hmax1 : ∀ c ∈ prefixCoinSet C 1, c ≤ 1 := fun c hc ↦
        (coin_one hC) ▸ le_coin_of_mem_prefixCoinSet (fun hf ↦ absurd hf hinf) hc
      have hc2_pos : 1 ≤ coin C 2 := coin_pos hC (by decide : 1 ≤ 2) (fun hf ↦ absurd hf hinf)
      have hquad := eq_greedy_quadratic_mul_sub_one hC1 hg1 hC1.1 hmax1 hc2_pos
      have hsdiff : prefixCoinSet C 1 \ {1} = ∅ := by
        have h := prefixCoinSet_succ_sdiff hinf 0
        rw [coin_one hC] at h
        rwa [prefixCoinSet_zero] at h
      rw [hsdiff, mul_one, totalCost_zero, mul_zero, add_zero] at hquad
      have htc : totalCost C (coin C 2 - 1) = totalCost (prefixCoinSet C 1) (coin C 2 - 1) :=
        (totalCost_eq_of_le _ (prefixCoinSet_eq_of_lt hC hinf 1)).symm
      have hs1 : (seqS C 1 : ℝ) = (coin C 2 : ℝ) - 1 := by
        have hs_nat : seqS C 1 = coin C 2 - 1 := by
          rw [seqS_succ, seqS_zero, zero_add, seqB_one, ceilRatio_def, coin_one hC,
            Nat.add_sub_cancel, Nat.div_one]
        rw [hs_nat, Nat.cast_sub hc2_pos, Nat.cast_one]
      have hquadR : (2 * totalCost (prefixCoinSet C 1) (coin C 2 - 1) : ℝ) =
          ((coin C 2 * (coin C 2 - 1) * 1 : ℕ) : ℝ) := by
        exact_mod_cast hquad
      push_cast at hquadR
      rw [Nat.cast_sub hc2_pos, Nat.cast_one] at hquadR
      have herr1 : errSeq C 1 = 0 := by simp [errSeq]
      rw [htc, hs1, herr1]
      nlinarith
    · have ih' := ih (by omega)
      set m := k + 2
      have hm_pos : 0 < coin C m := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
      have hcnp1_pos : 1 ≤ coin C (m + 1) := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
      set q := coin C (m + 1) / coin C m
      set r := coin C (m + 1) % coin C m
      have hdiv_mod : q * coin C m + r = coin C (m + 1) := by
        rw [mul_comm]; exact Nat.div_add_mod (coin C (m + 1)) (coin C m)
      have hr_lt : r < coin C m := Nat.mod_lt _ hm_pos
      have hC' : IsCoinSet (prefixCoinSet C m) := isCoinSet_prefixCoinSet hC (by omega)
      have hg' : IsGreedy (prefixCoinSet C m) := hcg _ (isSubCoinSet_prefixCoinSet hC (by omega))
      have hm_mem : coin C m ∈ prefixCoinSet C m :=
        ⟨coin_mem_of_infinite hinf (by omega), m, by omega, le_rfl, rfl⟩
      have hmax' : ∀ c ∈ prefixCoinSet C m, c ≤ coin C m := fun c hc ↦
        le_coin_of_mem_prefixCoinSet (fun hf ↦ absurd hf hinf) hc
      have hquad := eq_greedy_quadratic hC' hg' hm_mem hmax' q hr_lt
      have hsdiff : prefixCoinSet C m \ {coin C m} = prefixCoinSet C (k + 1) :=
        prefixCoinSet_succ_sdiff hinf (k + 1)
      have hint_lhs : intTotalCost (prefixCoinSet C m) ((q : ℤ) * coin C m + r - 1) =
          totalCost C (coin C (m + 1) - 1) := by
        have hint : ((q : ℤ) * coin C m + r - 1) = ((coin C (m + 1) - 1 : ℕ) : ℤ) := by omega
        rw [hint, intTotalCost_ofNat]
        exact totalCost_eq_of_le _ (prefixCoinSet_eq_of_lt hC hinf m)
      have htc_prev : totalCost (prefixCoinSet C (k + 1)) (coin C m - 1) =
          totalCost C (coin C m - 1) :=
        totalCost_eq_of_le _ (prefixCoinSet_eq_of_lt hC hinf (k + 1))
      rw [hsdiff, hint_lhs, htc_prev] at hquad
      have hcnp1R : (coin C (m + 1) : ℝ) = (q : ℝ) * coin C m + r := by
        exact_mod_cast hdiv_mod.symm
      have hquad_lb : (totalCost C (coin C (m + 1) - 1) : ℝ) ≥
          (q : ℝ) * ((q : ℝ) - 1) / 2 * coin C m +
            (q : ℝ) * ((seqS C (k + 1) : ℝ) / 2 * coin C m - errSeq C (k + 1)) +
            (q : ℝ) * r + (intTotalCost (prefixCoinSet C (k + 1)) ((r : ℤ) - 1) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left ih' (Nat.cast_nonneg q)
        linarith
      have herr_eq : errSeq C m =
          if 0 < r ∧ q ≤ seqS C (k + 1) then
            ((q + 1 : ℕ) : ℝ) * errSeq C (k + 1) + stepDelta C m
          else
            (q : ℝ) * errSeq C (k + 1) := by
        rw [show m = (k + 1) + 1 by rfl, errSeq,
          dite_eq_right (fun h ↦ absurd h (by omega))]
      rw [herr_eq]
      split_ifs with hcond
      · rcases hcond with ⟨hr_pos, hq_le⟩
        have hceil_eq : ceilRatio C m = q + 1 := by
          rw [ceilRatio_def]
          exact ceilRatio_eq_add_one hm_pos hr_pos hr_lt hdiv_mod
        have hb_eq : seqB C m = q + 1 := by
          rw [show m = (k + 1) + 1 by rfl, seqB_succ (by omega : 1 ≤ k + 1),
            ite_eq_left hq_le, hceil_eq]
        have hs_cast : (seqS C m : ℝ) = (seqS C (k + 1) : ℝ) + (q : ℝ) := by
          have hs_nat : seqS C m = seqS C (k + 1) + q := by
            rw [show m = (k + 1) + 1 by rfl, seqS_succ, hb_eq, Nat.add_sub_cancel]
          exact_mod_cast hs_nat
        have hcor := coin_succ_ge_ceilRatio_mul hC hinf hcg (by omega : 2 ≤ m)
        rw [hceil_eq] at hcor
        have hr_lb_nat : coin C m - q ≤ r := by
          have hmul_sub : (q + 1) * (coin C m - 1) + 1 = q * coin C m + coin C m - q := by
            rw [Nat.add_one_mul, Nat.mul_sub_left_distrib, mul_one]
            have hle1 : q ≤ q * coin C m := Nat.le_mul_of_pos_right q hm_pos
            omega
          omega
        set d := min q (coin C m - 1)
        have hd_le_cm : d ≤ coin C m - 1 := min_le_right _ _
        have hcm_sub_le : coin C m - 1 - d ≤ r - 1 := by omega
        have hsplit : Finset.Icc 1 (coin C m - 1) =
            Finset.Icc 1 (coin C m - 1 - d) ∪ Finset.Icc (coin C m - d) (coin C m - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (coin C m - 1 - d))
            (Finset.Icc (coin C m - d) (coin C m - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
        have himg : Finset.Icc (coin C m - d) (coin C m - 1) =
            (Finset.range d).image (fun i ↦ coin C m - 1 - i) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hx
            exact ⟨coin C m - 1 - x, by omega, Nat.sub_sub_self (by omega)⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨by omega, Nat.sub_le _ _⟩
        have hinj : Set.InjOn (fun i ↦ coin C m - 1 - i) (Finset.range d : Set ℕ) := by
          intro i hi j hj hij
          rw [Finset.mem_coe, Finset.mem_range] at hi hj
          change coin C m - 1 - i = coin C m - 1 - j at hij
          omega
        have hsum_eq :
            totalCost (prefixCoinSet C (k + 1)) (coin C m - 1) =
              totalCost (prefixCoinSet C (k + 1)) (coin C m - 1 - d) +
                ∑ i ∈ Finset.range d, grdCost C (coin C m - 1 - i) := by
          rw [totalCost_def, hsplit, Finset.sum_union hdisj, ← totalCost_def, himg,
            Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hle_cm1 : coin C m - 1 - i ≤ coin C (k + 2) - 1 :=
            Nat.sub_le (coin C m - 1) i
          rw [optCost_eq_of_le _ fun x hx ↦
              prefixCoinSet_eq_of_lt hC hinf (k + 1) x (hx.trans hle_cm1),
            ← (hcg.isGreedy hC).grdCost_eq_optCost]
        have htc_mono : totalCost (prefixCoinSet C (k + 1)) (coin C m - 1 - d) ≤
            totalCost (prefixCoinSet C (k + 1)) (r - 1) :=
          totalCost_mono (prefixCoinSet C (k + 1)) hcm_sub_le
        have hr_int : intTotalCost (prefixCoinSet C (k + 1)) ((r : ℤ) - 1) =
            totalCost (prefixCoinSet C (k + 1)) (r - 1) := by
          have hint : ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) := by omega
          rw [hint, intTotalCost_ofNat]
        have hr_real_lb : (totalCost (prefixCoinSet C (k + 1)) (r - 1) : ℝ) ≥
            (seqS C (k + 1) : ℝ) / 2 * coin C m - errSeq C (k + 1) - stepDelta C m := by
          have hcast : (totalCost C (coin C m - 1) : ℝ) ≤
              (totalCost (prefixCoinSet C (k + 1)) (r - 1) : ℝ) + stepDelta C m := by
            have hnat : totalCost C (coin C m - 1) ≤
                totalCost (prefixCoinSet C (k + 1)) (r - 1) +
                  ∑ i ∈ Finset.range d, grdCost C (coin C m - 1 - i) := by
              rw [← htc_prev, hsum_eq]; exact Nat.add_le_add_right htc_mono _
            change (totalCost C (coin C m - 1) : ℝ) ≤
              (totalCost (prefixCoinSet C (k + 1)) (r - 1) : ℝ) +
                ∑ i ∈ Finset.range d, (grdCost C (coin C m - 1 - i) : ℝ)
            exact_mod_cast hnat
          linarith
        have hsq_nonneg : 0 ≤ ((seqS C (k + 1) : ℝ) - (q : ℝ)) * ((coin C m : ℝ) - (r : ℝ)) :=
          mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hq_le))
            (sub_nonneg.mpr (Nat.cast_le.mpr hr_lt.le))
        rw [hr_int] at hquad_lb
        rw [hs_cast, hcnp1R]
        push_cast
        linarith
      · have hb_eq : seqB C m = q := by
          rw [show m = (k + 1) + 1 by rfl, seqB_succ (by omega : 1 ≤ k + 1)]
          rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
          · have hdiv_eq : q * coin C m = coin C (m + 1) := by omega
            have hceil_eq : ceilRatio C m = q := by
              rw [ceilRatio_def]
              exact ceilRatio_eq_of_mod_zero hm_pos hdiv_eq
            change (if q ≤ seqS C (k + 1) then ceilRatio C m else q) = q
            rw [hceil_eq]
            split_ifs <;> rfl
          · have hnot : ¬ (q ≤ seqS C (k + 1)) := fun hle ↦ hcond ⟨hr_pos, hle⟩
            exact ite_eq_right hnot
        have hq1 : 1 ≤ q := by
          have hb2 := (le_seqS_and_two_le_seqB hC hinf m).2 (by omega)
          omega
        have hs_cast : (seqS C m : ℝ) = (seqS C (k + 1) : ℝ) + ((q : ℝ) - 1) := by
          have hs_nat : seqS C m = seqS C (k + 1) + (q - 1) := by
            rw [show m = (k + 1) + 1 by rfl, seqS_succ, hb_eq]
          rw [hs_nat, Nat.cast_add, Nat.cast_sub hq1, Nat.cast_one]
        have hrem_nonneg : 0 ≤ ((q : ℝ) + 1 - (seqS C (k + 1) : ℝ)) * (r : ℝ) := by
          rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
          · rw [hr0]
            simp
          · have hnot : seqS C (k + 1) + 1 ≤ q := by
              by_contra hle
              exact hcond ⟨hr_pos, by omega⟩
            have h1 : (0 : ℝ) ≤ (q : ℝ) + 1 - (seqS C (k + 1) : ℝ) := by
              have hcast : (seqS C (k + 1) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hnot
              linarith
            exact mul_nonneg h1 (Nat.cast_nonneg r)
        have hint_nonneg : (0 : ℝ) ≤ (intTotalCost (prefixCoinSet C (k + 1)) ((r : ℤ) - 1) : ℝ) :=
          Nat.cast_nonneg _
        rw [hs_cast, hcnp1R]
        linarith

private theorem mul_two_pow_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    b * 2 ^ a ≤ a * 2 ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hab'
    · exact le_rfl
    · have ih' := ih (by omega)
      rw [pow_succ']
      calc (b + 1) * 2 ^ a ≤ (2 * b) * 2 ^ a := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * (b * 2 ^ a) := by ring
        _ ≤ 2 * (a * 2 ^ b) := Nat.mul_le_mul_left 2 ih'
        _ = a * (2 * 2 ^ b) := by ring

private theorem stepDelta_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {n : ℕ} (hn8 : 8 ≤ n)
    (hprod : n * ceilSum C (n - 1) ≤ coin C n)
    (hq_le : coin C (n + 1) / coin C n ≤ seqS C (n - 1)) :
    stepDelta C n ≤ (8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) *
      (((coin C (n + 1) / coin C n : ℕ) : ℝ) * coin C n) := by
  set q := coin C (n + 1) / coin C n
  have hq_bound : 8 * q ≤ coin C n := by
    have h1 : q ≤ ceilSum C (n - 1) := hq_le.trans (seqS_le_ceilSum hC hinf (n - 1))
    have h2 : 8 * ceilSum C (n - 1) ≤ n * ceilSum C (n - 1) := Nat.mul_le_mul_right _ hn8
    omega
  have h4cm2 : 4 * (coin C (n - 2) - 1) ≤ coin C n - 1 := by
    have s1 := two_mul_coin_sub_one_le_coin_succ hC hinf hcg (by omega : 1 ≤ n - 2)
    have s2 := two_mul_coin_sub_one_le_coin_succ hC hinf hcg (by omega : 1 ≤ n - 1)
    rw [show n - 2 + 1 = n - 1 by omega] at s1
    rw [show n - 1 + 1 = n by omega] at s2
    omega
  have hpow_cm2 : 16 ≤ coin C (n - 2) := by
    have hp := two_pow_sub_two_le_coin_of_infinite hC hinf hcg (by omega : 1 ≤ n - 2)
    have h16 : 16 ≤ 2 ^ (n - 2 - 2) := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (n - 2 - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h3cm2 : 3 * coin C (n - 2) ≤ coin C n := by omega
  have hterm : ∀ i ∈ Finset.range (min q (coin C n - 1)),
      (grdCost C (coin C n - 1 - i) : ℝ) ≤
        (8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) * coin C n := by
    intro i hi
    rw [Finset.mem_range] at hi
    set m := coin C n - 1 - i
    have hm_ge : coin C (n - 2) ≤ m := by omega
    have hm_pos : 1 ≤ m := by omega
    have hcnt_ge : n - 2 ≤ coinCount C m := by
      have hmono := coinCount_mono C hm_ge
      have heq : coinCount C (coin C (n - 2)) = n - 2 :=
        (coinCount_eq_iff_of_infinite hC hinf (by omega : 1 ≤ n - 2)).mpr
          ⟨le_rfl, coin_lt_coin_of_infinite hinf (by omega) (Nat.lt_succ_self _)⟩
      omega
    have hpow_cmp : coinCount C m * 2 ^ (n - 2) ≤ (n - 2) * 2 ^ coinCount C m :=
      mul_two_pow_le_of_le (by omega) hcnt_ge
    have hgrd := two_pow_mul_grdCost_le hC hinf hcg hm_pos
    have hnat_bound : 2 ^ (n - 2) * grdCost C m ≤ 8 * (n - 2) * coin C n := by
      have hcnt_pos : 0 < coinCount C m := by omega
      have hmul : coinCount C m * (2 ^ (n - 2) * grdCost C m) ≤
          coinCount C m * (8 * (n - 2) * coin C n) := by
        calc coinCount C m * (2 ^ (n - 2) * grdCost C m)
            = (coinCount C m * 2 ^ (n - 2)) * grdCost C m := by ring
          _ ≤ ((n - 2) * 2 ^ coinCount C m) * grdCost C m := Nat.mul_le_mul_right _ hpow_cmp
          _ = (n - 2) * (2 ^ coinCount C m * grdCost C m) := by ring
          _ ≤ (n - 2) * (8 * coinCount C m * m) := Nat.mul_le_mul_left _ hgrd
          _ ≤ (n - 2) * (8 * coinCount C m * coin C n) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = coinCount C m * (8 * (n - 2) * coin C n) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hcnt_pos
    have hR : ((2 ^ (n - 2) * grdCost C m : ℕ) : ℝ) ≤ ((8 * (n - 2) * coin C n : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat_bound
    push_cast at hR
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  dsimp [stepDelta]
  calc ∑ i ∈ Finset.range (min q (coin C n - 1)), (grdCost C (coin C n - 1 - i) : ℝ)
      ≤ ∑ _i ∈ Finset.range (min q (coin C n - 1)),
          (8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) * coin C n := Finset.sum_le_sum hterm
    _ = ((min q (coin C n - 1) : ℕ) : ℝ) *
          ((8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) * coin C n) := by simp
    _ ≤ (q : ℝ) * ((8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) * coin C n) := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) (by positivity)
    _ = (8 * ((n - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (n - 2)) * ((q : ℝ) * coin C n) := by ring

private noncomputable def shiftedAuxT (C : Set ℕ) (N₁ : ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    if n + 1 ≤ N₁ then 0
    else
      let m := n + 1
      let q := coin C (m + 1) / coin C m
      let r := coin C (m + 1) % coin C m
      if 0 < r ∧ q ≤ seqS C n then
        ((q + 1 : ℕ) : ℝ) * shiftedAuxT C N₁ n + (q : ℝ) * coin C m
      else
        (q : ℝ) * shiftedAuxT C N₁ n

private theorem shiftedAuxT_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {N₀ N₁ : ℕ} (hN₀ : 2 ≤ N₀) (_ : N₀ ≤ N₁)
    (hprod : ∀ m ≥ N₀, m * ceilSum C (m - 1) ≤ coin C m) (n : ℕ) :
    shiftedAuxT C N₁ n ≤ (n : ℝ) * coin C (n + 1) := by
  induction n with
  | zero => simp [shiftedAuxT]
  | succ n ih =>
    dsimp [shiftedAuxT]
    split_ifs with hle hcond
    · positivity
    · set m := n + 1
      have hm_ge : N₀ ≤ m := by omega
      have hm2 : 2 ≤ m := by omega
      set q := coin C (m + 1) / coin C m
      set r := coin C (m + 1) % coin C m
      have hm_pos : 0 < coin C m := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
      have hdiv_mod : q * coin C m + r = coin C (m + 1) := by
        rw [mul_comm]; exact Nat.div_add_mod (coin C (m + 1)) (coin C m)
      have hr_lt : r < coin C m := Nat.mod_lt _ hm_pos
      have hceil_eq : ceilRatio C m = q + 1 := by
        rw [ceilRatio_def]
        exact ceilRatio_eq_add_one hm_pos hcond.1 hr_lt hdiv_mod
      have hcor := coin_succ_ge_ceilRatio_mul hC hinf hcg hm2
      rw [hceil_eq] at hcor
      have hr_lb : coin C m - q ≤ r := by
        have hmul_sub : (q + 1) * (coin C m - 1) + 1 = q * coin C m + coin C m - q := by
          rw [Nat.add_one_mul, Nat.mul_sub_left_distrib, mul_one]
          have hle1 : q ≤ q * coin C m := Nat.le_mul_of_pos_right q hm_pos
          omega
        omega
      have hmq_le : m * q ≤ coin C m := by
        have h1 : q ≤ ceilSum C n := hcond.2.trans (seqS_le_ceilSum hC hinf n)
        have h2 := hprod m hm_ge
        rw [show m - 1 = n by omega] at h2
        exact (Nat.mul_le_mul_left m h1).trans h2
      have hmr_ge : n * coin C m ≤ m * r := by
        have h1 : n * coin C m = m * coin C m - coin C m := by
          rw [show m = n + 1 by rfl, Nat.add_one_mul]; omega
        have h2 : m * coin C m - m * q ≤ m * r := by
          rw [← Nat.mul_sub_left_distrib]
          exact Nat.mul_le_mul_left m hr_lb
        omega
      have hmrR : (n : ℝ) * coin C m ≤ (m : ℝ) * r := by exact_mod_cast hmr_ge
      have hcnp1R : (coin C (m + 1) : ℝ) = (q : ℝ) * coin C m + r := by
        exact_mod_cast hdiv_mod.symm
      have hmR : (m : ℝ) = (n : ℝ) + 1 := by exact_mod_cast (rfl : m = n + 1)
      have hmul_ih := mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ))
      push_cast at hmul_ih ⊢
      rw [hmR] at hmrR
      have hs1 : ((q : ℝ) + 1) * shiftedAuxT C N₁ n + (q : ℝ) * coin C m ≤
          ((q : ℝ) + 1) * ((n : ℝ) * coin C m) + (q : ℝ) * coin C m := by linarith
      have hs2 : ((q : ℝ) + 1) * ((n : ℝ) * coin C m) + (q : ℝ) * coin C m =
          (q : ℝ) * (n : ℝ) * coin C m + (n : ℝ) * coin C m + (q : ℝ) * coin C m := by ring
      have hs3 : (q : ℝ) * (n : ℝ) * coin C m + (n : ℝ) * coin C m + (q : ℝ) * coin C m ≤
          (q : ℝ) * (n : ℝ) * coin C m + ((n : ℝ) + 1) * r + (q : ℝ) * coin C m := by linarith
      have hs4 : (q : ℝ) * (n : ℝ) * coin C m + ((n : ℝ) + 1) * r + (q : ℝ) * coin C m =
          ((n : ℝ) + 1) * ((q : ℝ) * coin C m + r) := by ring
      rw [hmR, hcnp1R]
      linarith
    · set m := n + 1
      set q := coin C (m + 1) / coin C m
      have hqm_le : q * coin C m ≤ coin C (m + 1) :=
        Nat.div_mul_le_self (coin C (m + 1)) (coin C m)
      have hqmR : (q : ℝ) * coin C m ≤ coin C (m + 1) := by exact_mod_cast hqm_le
      have hmul_ih := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg q)
      have hn_le : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : n ≤ m)
      calc (q : ℝ) * shiftedAuxT C N₁ n
          ≤ (q : ℝ) * ((n : ℝ) * coin C m) := hmul_ih
        _ = (n : ℝ) * ((q : ℝ) * coin C m) := by ring
        _ ≤ (m : ℝ) * coin C (m + 1) :=
            mul_le_mul hn_le hqmR (by positivity) (Nat.cast_nonneg m)

private noncomputable def errMul (C : Set ℕ) (m : ℕ) : ℝ :=
  let q := coin C (m + 1) / coin C m
  let r := coin C (m + 1) % coin C m
  if 0 < r ∧ q ≤ seqS C (m - 1) then ((q + 1 : ℕ) : ℝ) else (q : ℝ)

private theorem errMul_nonneg (C : Set ℕ) (m : ℕ) : 0 ≤ errMul C m := by
  dsimp [errMul]; split_ifs <;> positivity

private theorem Icc_succ_right_insert {a b : ℕ} (hab : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  constructor
  · intro hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨hx.1, by omega⟩
  · rintro (rfl | hx) <;> omega

private theorem notMem_Icc_succ (a b : ℕ) : b + 1 ∉ Finset.Icc a b := by
  simp only [Finset.mem_Icc]; omega

private theorem errSeq_le_prod_add_shifted {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {N₀ N₁ : ℕ} (hN₀ : 8 ≤ N₀) (hN₁ : N₀ ≤ N₁)
    (hprod : ∀ m ≥ N₀, m * ceilSum C (m - 1) ≤ coin C m) {δ : ℝ} (_ : 0 ≤ δ)
    (heta : ∀ m ≥ N₁, 8 * ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m - 2) ≤ δ)
    {m : ℕ} (hm : N₁ ≤ m) :
    errSeq C m ≤ (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * errSeq C N₁ +
      δ * shiftedAuxT C N₁ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with rfl | hm'
    · have h0 : shiftedAuxT C (m + 1) (m + 1) = 0 := by simp [shiftedAuxT]
      rw [h0]
      simp
    · have ih' := ih (by omega)
      have hnot : ¬ (m + 1 ≤ N₁) := by omega
      have herr_eq : errSeq C (m + 1) =
          errMul C (m + 1) * errSeq C m +
            if 0 < coin C (m + 2) % coin C (m + 1) ∧
                coin C (m + 2) / coin C (m + 1) ≤ seqS C m
            then stepDelta C (m + 1) else 0 := by
        rw [errSeq, dite_eq_right (fun h ↦ absurd h (by omega))]
        dsimp [errMul]
        split_ifs <;> ring
      have hshift_eq : shiftedAuxT C N₁ (m + 1) =
          errMul C (m + 1) * shiftedAuxT C N₁ m +
            if 0 < coin C (m + 2) % coin C (m + 1) ∧
                coin C (m + 2) / coin C (m + 1) ≤ seqS C m
            then ((coin C (m + 2) / coin C (m + 1) : ℕ) : ℝ) * coin C (m + 1) else 0 := by
        rw [shiftedAuxT, ite_eq_right hnot]
        dsimp [errMul]
        split_ifs <;> ring
      have hdelta_le :
          (if 0 < coin C (m + 2) % coin C (m + 1) ∧
              coin C (m + 2) / coin C (m + 1) ≤ seqS C m
            then stepDelta C (m + 1) else 0) ≤
          δ * (if 0 < coin C (m + 2) % coin C (m + 1) ∧
              coin C (m + 2) / coin C (m + 1) ≤ seqS C m
            then ((coin C (m + 2) / coin C (m + 1) : ℕ) : ℝ) * coin C (m + 1) else 0) := by
        split_ifs with hcond
        · have hs1 := stepDelta_le hC hinf hcg (by omega : 8 ≤ m + 1)
            (hprod (m + 1) (by omega)) hcond.2
          have hs2 := heta (m + 1) (by omega)
          exact hs1.trans (mul_le_mul_of_nonneg_right hs2 (by positivity))
        · simp
      have hprod_eq : ∏ k ∈ Finset.Icc (N₁ + 1) (m + 1), errMul C k =
          errMul C (m + 1) * ∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k := by
        rw [Icc_succ_right_insert (by omega : N₁ + 1 ≤ m + 1),
          Finset.prod_insert (notMem_Icc_succ (N₁ + 1) m)]
      have hmul_ih := mul_le_mul_of_nonneg_left ih' (errMul_nonneg C (m + 1))
      rw [herr_eq, hshift_eq, hprod_eq]
      linarith

private theorem sum_half_pow_le (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ m, ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k ≤ 2 - (1 / 2 : ℝ) ^ (m - 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rcases m with _ | k
      · norm_num
      · simp only [Nat.add_sub_cancel] at ih ⊢; rw [pow_succ']; linarith
  have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n - 1) := by positivity
  linarith [h n]

private theorem prod_errMul_le {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {N₁ m : ℕ} (hN₁ : 2 ≤ N₁) (hm : N₁ ≤ m) :
    ∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k ≤
      Real.exp 2 * (coin C (m + 1) / coin C (N₁ + 1)) := by
  have hk_step : ∀ k ≥ 3,
      errMul C k * (coin C k : ℝ) ≤ Real.exp ((1 / 2 : ℝ) ^ (k - 2)) * coin C (k + 1) := by
    intro k hk
    have hk_pos : 0 < coin C k := coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)
    set q := coin C (k + 1) / coin C k
    set r := coin C (k + 1) % coin C k
    have hdiv_mod : q * coin C k + r = coin C (k + 1) := by
      rw [mul_comm]; exact Nat.div_add_mod (coin C (k + 1)) (coin C k)
    have hr_lt : r < coin C k := Nat.mod_lt _ hk_pos
    have hexp : (1 : ℝ) + (1 / 2 : ℝ) ^ (k - 2) ≤ Real.exp ((1 / 2 : ℝ) ^ (k - 2)) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (k - 2))]
    have hmul_exp : (1 + (1 / 2 : ℝ) ^ (k - 2)) * coin C (k + 1) ≤
        Real.exp ((1 / 2 : ℝ) ^ (k - 2)) * coin C (k + 1) :=
      mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _)
    dsimp [errMul]
    split_ifs with hcond
    · have hceil_eq : ceilRatio C k = q + 1 := by
        rw [ceilRatio_def]
        exact ceilRatio_eq_add_one hk_pos hcond.1 hr_lt hdiv_mod
      have hcor := coin_succ_ge_ceilRatio_mul hC hinf hcg (by omega : 2 ≤ k)
      rw [hceil_eq] at hcor
      have h1 : (q + 1) * coin C k ≤ coin C (k + 1) + q := by
        have hmul_sub : (q + 1) * (coin C k - 1) + 1 = q * coin C k + coin C k - q := by
          rw [Nat.add_one_mul, Nat.mul_sub_left_distrib, mul_one]
          have hle1 : q ≤ q * coin C k := Nat.le_mul_of_pos_right q hk_pos
          omega
        have hsub_le : q * coin C k + coin C k - q ≤ coin C (k + 1) := by
          rw [← hmul_sub]; exact hcor
        have hle_sum : q * coin C k + coin C k ≤ coin C (k + 1) + q := by omega
        rw [Nat.add_one_mul]; exact hle_sum
      have h2 : q * 2 ^ (k - 2) ≤ coin C (k + 1) := by
        have hpow := two_pow_sub_two_le_coin_of_infinite hC hinf hcg (by omega : 1 ≤ k)
        calc q * 2 ^ (k - 2) ≤ q * coin C k := Nat.mul_le_mul_left q hpow
          _ ≤ coin C (k + 1) := by omega
      have h1R : ((q : ℝ) + 1) * coin C k ≤ coin C (k + 1) + q := by exact_mod_cast h1
      have h2R : (q : ℝ) * (2 : ℝ) ^ (k - 2) ≤ coin C (k + 1) := by exact_mod_cast h2
      have hqR : (q : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 2) * coin C (k + 1) := by
        rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact h2R
      push_cast
      linarith
    · have hqm : q * coin C k ≤ coin C (k + 1) :=
        Nat.div_mul_le_self (coin C (k + 1)) (coin C k)
      have hqmR : (q : ℝ) * coin C k ≤ coin C (k + 1) := by exact_mod_cast hqm
      have h1_le : (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ (k - 2) :=
        le_add_of_nonneg_right (by positivity)
      have hq_exp : (q : ℝ) * coin C k ≤ (1 + (1 / 2 : ℝ) ^ (k - 2)) * coin C (k + 1) := by
        calc (q : ℝ) * coin C k ≤ coin C (k + 1) := hqmR
          _ = 1 * coin C (k + 1) := (one_mul _).symm
          _ ≤ (1 + (1 / 2 : ℝ) ^ (k - 2)) * coin C (k + 1) :=
              mul_le_mul_of_nonneg_right h1_le (Nat.cast_nonneg _)
      exact hq_exp.trans hmul_exp
  have htele :
      (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * (coin C (N₁ + 1) : ℝ) ≤
        Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) * coin C (m + 1) := by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hm with rfl | hm'
      · simp
      · have ih' := ih (by omega)
        have hstep := hk_step (m + 1) (by omega)
        rw [Icc_succ_right_insert (by omega : N₁ + 1 ≤ m + 1),
          Finset.prod_insert (notMem_Icc_succ (N₁ + 1) m),
          Finset.sum_insert (notMem_Icc_succ (N₁ + 1) m), Real.exp_add]
        calc errMul C (m + 1) * (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) *
              (coin C (N₁ + 1) : ℝ)
            = errMul C (m + 1) *
                ((∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * (coin C (N₁ + 1) : ℝ)) := by ring
          _ ≤ errMul C (m + 1) *
                (Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) *
                  coin C (m + 1)) :=
              mul_le_mul_of_nonneg_left ih' (errMul_nonneg C (m + 1))
          _ = Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) *
                (errMul C (m + 1) * coin C (m + 1)) := by ring
          _ ≤ Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) *
                (Real.exp ((1 / 2 : ℝ) ^ (m + 1 - 2)) * coin C (m + 2)) :=
              mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
          _ = Real.exp ((1 / 2 : ℝ) ^ (m + 1 - 2)) *
                Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) *
                coin C (m + 2) := by ring
  have hexp_le :
      Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) ≤ Real.exp 2 := by
    refine Real.exp_le_exp.mpr ?_
    have hinj : Set.InjOn (fun k : ℕ ↦ k - 2) (Finset.Icc (N₁ + 1) m : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
      change a - 2 = b - 2 at hab
      omega
    have hsub : (Finset.Icc (N₁ + 1) m).image (fun k ↦ k - 2) ⊆ Finset.range m := by
      intro j hj
      rw [Finset.mem_image] at hj
      rcases hj with ⟨k, hk, hkj⟩
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    calc ∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)
        = ∑ j ∈ (Finset.Icc (N₁ + 1) m).image (fun k ↦ k - 2), (1 / 2 : ℝ) ^ j := by
          rw [Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)]
      _ ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 := sum_half_pow_le m
  have hcN1_pos : (0 : ℝ) < coin C (N₁ + 1) :=
    Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf))
  rw [mul_div_assoc', le_div_iff₀ hcN1_pos]
  calc (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * (coin C (N₁ + 1) : ℝ)
      ≤ Real.exp (∑ k ∈ Finset.Icc (N₁ + 1) m, (1 / 2 : ℝ) ^ (k - 2)) * coin C (m + 1) := htele
    _ ≤ Real.exp 2 * coin C (m + 1) :=
        mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)

/-- Cumulative cost lower bound with an explicit `o(n * c_{n+1})` error term for infinite
completely greedy coin sets. -/
theorem lemma_sum_lb {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    ∃ E : ℕ → ℝ,
      (∀ n, 0 ≤ E n) ∧
      Filter.Tendsto (fun n ↦ E n / (n * coin C (n + 1))) Filter.atTop (nhds 0) ∧
      (∀ n ≥ 1,
        (seqS C n : ℝ) / 2 * coin C (n + 1) - E n ≤ totalCost C (coin C (n + 1) - 1)) := by
  have heta_zero : Filter.Tendsto
      (fun m : ℕ ↦ 8 * ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m - 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ 8 * (k : ℝ) / (2 : ℝ) ^ k) Filter.atTop (nhds 0) := by
      have hlim : Filter.Tendsto (fun k : ℕ ↦ (32 : ℝ) * (1 / (k : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (32 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (by filter_upwards with k; positivity) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsq : ((k ^ 2 : ℕ) : ℝ) ≤ ((4 * 2 ^ k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (sq_le_four_mul_two_pow k)
      push_cast at hsq
      have hle : 8 * (k : ℝ) / (2 : ℝ) ^ k ≤ 32 * (1 / (k : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) hkR]
        calc 8 * (k : ℝ) * (k : ℝ) = 8 * (k : ℝ) ^ 2 := by ring
          _ ≤ 8 * (4 * (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 32 * (2 : ℝ) ^ k := by ring
      exact hle
    exact h1.comp (Filter.tendsto_sub_atTop_nat 2)
  have htend :
      Filter.Tendsto (fun n ↦ errSeq C n / (n * coin C (n + 1))) Filter.atTop (nhds 0) := by
    obtain ⟨n₀, hn₀⟩ := lemma_prod_sum_lb hC hinf hcg
    set N₀ := max n₀ 8
    have hN₀_prod : ∀ m ≥ N₀, m * ceilSum C (m - 1) ≤ coin C m := fun m hm ↦ hn₀ m (by omega)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp heta_zero) (ε / 2) (by positivity)
    set N₁ := max N₀ M₁
    have heta_le : ∀ m ≥ N₁, 8 * ((m - 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m - 2) ≤ ε / 2 := by
      intro m hm
      have hdist := hM₁ m (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    set K := Real.exp 2 * errSeq C N₁ / coin C (N₁ + 1)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * K / ε)
    refine ⟨max (N₁ + 1) M₂, fun m hm ↦ ?_⟩
    have hm_pos : 0 < m := by omega
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hcm1R : (0 : ℝ) < coin C (m + 1) :=
      Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf))
    have hden_pos : (0 : ℝ) < (m : ℝ) * coin C (m + 1) := mul_pos hmR hcm1R
    have herr_le : errSeq C m ≤
        (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * errSeq C N₁ +
          (ε / 2) * shiftedAuxT C N₁ m :=
      errSeq_le_prod_add_shifted hC hinf hcg (by omega : 8 ≤ N₀)
        (le_max_left _ _) hN₀_prod (by positivity) heta_le (by omega : N₁ ≤ m)
    have hprod_le : ∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k ≤
        Real.exp 2 * (coin C (m + 1) / coin C (N₁ + 1)) :=
      prod_errMul_le hC hinf hcg (by omega : 2 ≤ N₁) (by omega : N₁ ≤ m)
    have hshift_le : shiftedAuxT C N₁ m ≤ (m : ℝ) * coin C (m + 1) :=
      shiftedAuxT_le hC hinf hcg (by omega : 2 ≤ N₀) (le_max_left _ _) hN₀_prod m
    have herr_bound :
        errSeq C m ≤ K * coin C (m + 1) + (ε / 2) * ((m : ℝ) * coin C (m + 1)) := by
      calc errSeq C m
          ≤ (∏ k ∈ Finset.Icc (N₁ + 1) m, errMul C k) * errSeq C N₁ +
              (ε / 2) * shiftedAuxT C N₁ m := herr_le
        _ ≤ (Real.exp 2 * (coin C (m + 1) / coin C (N₁ + 1))) * errSeq C N₁ +
              (ε / 2) * ((m : ℝ) * coin C (m + 1)) :=
            add_le_add (mul_le_mul_of_nonneg_right hprod_le (errSeq_nonneg C N₁))
              (mul_le_mul_of_nonneg_left hshift_le (by positivity))
        _ = K * coin C (m + 1) + (ε / 2) * ((m : ℝ) * coin C (m + 1)) := by
            dsimp [K]; ring
    have hdiv_le : errSeq C m / ((m : ℝ) * coin C (m + 1)) ≤ K / (m : ℝ) + ε / 2 := by
      rw [div_le_iff₀ hden_pos]
      calc errSeq C m
          ≤ K * coin C (m + 1) + (ε / 2) * ((m : ℝ) * coin C (m + 1)) := herr_bound
        _ = (K / (m : ℝ) + ε / 2) * ((m : ℝ) * coin C (m + 1)) := by
            field_simp [hmR.ne', hcm1R.ne']
    have hKm : K / (m : ℝ) < ε / 2 := by
      have hm_gt : 2 * K / ε < (m : ℝ) := lt_of_lt_of_le hM₂ (Nat.cast_le.mpr (by omega))
      rw [div_lt_iff₀ hmR]
      rw [div_lt_iff₀ hε] at hm_gt
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (errSeq_nonneg C m) hden_pos.le)]
    linarith
  exact ⟨errSeq C, errSeq_nonneg C, htend, fun n hn ↦ totalCost_coin_succ_sub_one_ge hC hinf hcg hn⟩

/-- Cumulative cost lower bound with `M * n * c_{n+1}` error bound. -/
theorem lemma_sum_lb_seqS {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) :
    ∃ T : ℕ → ℝ,
      (∀ n, 0 ≤ T n) ∧
      (∃ M : ℝ, 0 < M ∧ ∃ n₀, ∀ n ≥ n₀, T n ≤ M * n * coin C (n + 1)) ∧
      (∀ n ≥ 1, (seqS C n : ℝ) / 2 * coin C (n + 1) - T n ≤ totalCost C (coin C (n + 1) - 1)) := by
  obtain ⟨E, hE0, hEtend, hElb⟩ := lemma_sum_lb hC hinf hcg
  refine ⟨E, hE0, ⟨1, one_pos, ?_⟩, hElb⟩
  obtain ⟨n₀, hn₀⟩ := (Metric.tendsto_atTop.mp hEtend) 1 one_pos
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hdist := hn₀ n (by omega)
  have hden : (0 : ℝ) < (n : ℝ) * coin C (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hE0 n) hden.le), div_lt_one hden] at hdist
  linarith

/-- Epsilon form of the cumulative cost lower bound for infinite completely greedy coin sets. -/
theorem lemma_sum_lb_eps {C : Set ℕ} (hC : IsCoinSet C) (hinf : C.Infinite)
    (hcg : IsCompletelyGreedy C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀, ∀ n ≥ n₀,
      ((seqS C n : ℝ) / 2 - ε * n) * coin C (n + 1) ≤ totalCost C (coin C (n + 1) - 1) := by
  obtain ⟨E, hE0, hEtend, hElb⟩ := lemma_sum_lb hC hinf hcg
  obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.mp hEtend) ε hε
  refine ⟨max n₁ 1, fun n hn ↦ ?_⟩
  have hden : (0 : ℝ) < (n : ℝ) * coin C (n + 1) :=
    mul_pos (Nat.cast_pos.mpr (by omega))
      (Nat.cast_pos.mpr (coin_pos hC (by omega) (fun hf ↦ absurd hf hinf)))
  have hdist := hn₁ n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hE0 n) hden.le), div_lt_iff₀ hden] at hdist
  have hElb' := hElb n (by omega)
  have hEn_le : E n ≤ ε * ((n : ℝ) * coin C (n + 1)) := hdist.le
  have h1 : ((seqS C n : ℝ) / 2 - ε * n) * coin C (n + 1) =
      (seqS C n : ℝ) / 2 * coin C (n + 1) - ε * ((n : ℝ) * coin C (n + 1)) := by ring
  rw [h1]
  linarith

end Papers.arxiv_2407_19137
