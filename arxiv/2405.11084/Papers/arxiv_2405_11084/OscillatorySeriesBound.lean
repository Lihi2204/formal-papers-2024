module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Shifting the ordinates
   of zeros of the Riemann zeta function", arXiv:2405.11084, https://arxiv.org/abs/2405.11084,
   DOI: https://doi.org/10.1515/forum-2024-0095. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Papers.arxiv_2405_11084.DirichletCoeffs

/-!
# Oscillatory-Denominator Series Bound

This module formalizes the oscillatory-denominator series estimate from W. D. Banks,
*Shifting the ordinates of zeros of the Riemann zeta function* (`arXiv:2405.11084v2`, Lemma 2.4).

## Main declarations

* `technical_oscillatory_denom_bound`: the oscillatory-denominator estimate for
  $\sum_{n \ge 2} \log n / (n^c (|t - 2\pi n x| + t^{1/2}))$ when $t \ge 10x \ge 100$ and
  $c = 1 + 1/\log x$.
* `technical_oscillatory_denom_bound_counterexample`: counterexample showing that omitting the
  $(\log^2 x)/t$ contribution fails for fixed $x = 10$ as $t \to \infty$.

## Source correspondence

* `\label{lem:technical bound}` (`\eqref{eq:puzzle}`): `technical_oscillatory_denom_bound`

## Formalization Notes

* `\label{lem:technical bound}` (`\eqref{eq:puzzle}`, `arXiv:2405.11084v2`): In bounding the
  region $S_2 = \{n \ge 2 : Y < |n - X| \le 2X\}$, the proof replaces $n^{-c}$ by $X^{-c}$
  using $n \ll X$, overlooking the range $2 \le n \le X/2$ where $n$ is small. For fixed
  $x = 10$ as $t \to \infty$, the $n = 2$ term decays like $t^{-1}$ while the stated right-hand
  side decays like $t^{-c}\log^2 t = o(t^{-1})$ since $c = 1 + 1/\log 10 > 1$.
  `technical_oscillatory_denom_bound` includes the missing $(\log^2 x)/t$ contribution, and
  `technical_oscillatory_denom_bound_counterexample` refutes the unadjusted right-hand side.
-/

@[expose] public section

namespace Papers.arxiv_2405_11084

open Filter Finset Topology

/-! ### Lemma 2.4: Oscillatory-denominator series bound -/

private lemma tail_block_sum_le {c : ℝ} (hc : 1 < c) {B : ℕ} (hB : 1 ≤ B) (k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B), Real.log n / (n : ℝ) ^ (c + 1) ≤
      ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
  have hterm_le : ∀ n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B),
      Real.log n / (n : ℝ) ^ (c + 1) ≤
        ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) /
          ((2 ^ k * B : ℕ) : ℝ) := by
    intro n hn; rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos k) hB) hn.1)
    have hlog_le : Real.log n ≤ (k + 1 : ℝ) * (Real.log 2 + Real.log B) := by
      calc
        Real.log n ≤ Real.log ((2 ^ (k + 1) * B : ℕ) : ℝ) :=
          Real.log_le_log hn_pos (Nat.cast_le.mpr hn.2.le)
        _ = (k + 1 : ℝ) * Real.log 2 + Real.log B := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
              Real.log_mul (by positivity) hB_pos.ne', Real.log_pow]
            push_cast; ring
        _ ≤ (k + 1 : ℝ) * (Real.log 2 + Real.log B) := by
            nlinarith [Real.log_natCast_nonneg B]
    have hpow_ge : (2 : ℝ) ^ k * (B : ℝ) ^ c * ((2 ^ k * B : ℕ) : ℝ) ≤ (n : ℝ) ^ (c + 1) := by
      have hrpow := Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr hn.1 : ((2 ^ k * B : ℕ) : ℝ) ≤ (n : ℝ)) (by linarith : (0 : ℝ) ≤ c + 1)
      have hmul : ((2 ^ k * B : ℕ) : ℝ) ^ c = ((2 : ℝ) ^ k) ^ c * (B : ℝ) ^ c := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by positivity) hB_pos.le]
      have h2kc : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ c := by
        simpa using Real.rpow_le_rpow_of_exponent_le
          (by exact_mod_cast Nat.one_le_two_pow : (1 : ℝ) ≤ (2 : ℝ) ^ k) hc.le
      calc
        (2 : ℝ) ^ k * (B : ℝ) ^ c * ((2 ^ k * B : ℕ) : ℝ)
          ≤ ((2 ^ k * B : ℕ) : ℝ) ^ c * ((2 ^ k * B : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (hmul ▸ mul_le_mul_of_nonneg_right h2kc (Real.rpow_nonneg hB_pos.le _))
              (by positivity)
        _ = ((2 ^ k * B : ℕ) : ℝ) ^ (c + 1) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
        _ ≤ (n : ℝ) ^ (c + 1) := hrpow
    calc
      Real.log n / (n : ℝ) ^ (c + 1)
        ≤ ((k + 1 : ℝ) * (Real.log 2 + Real.log B)) /
            ((2 : ℝ) ^ k * (B : ℝ) ^ c * ((2 ^ k * B : ℕ) : ℝ)) :=
          div_le_div₀ (by positivity) hlog_le (by positivity) hpow_ge
      _ = ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) /
            ((2 ^ k * B : ℕ) : ℝ) := by
          rw [one_div_pow 2 k]; field_simp
  calc
    ∑ n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B), Real.log n / (n : ℝ) ^ (c + 1)
      ≤ ∑ _n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B),
          ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) /
            ((2 ^ k * B : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) := by
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (k + 1) * B - 2 ^ k * B = 2 ^ k * B by rw [pow_succ]; ring_nf; omega,
          nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

private lemma tail_series_summable_and_bound {c : ℝ} (hc : 1 < c) {B : ℕ} (hB : 1 ≤ B) :
    Summable (fun n : ℕ ↦ if n < B then 0 else Real.log n / (n : ℝ) ^ (c + 1)) ∧
      ∑' n : ℕ, (if n < B then 0 else Real.log n / (n : ℝ) ^ (c + 1)) ≤
        4 * ((Real.log 2 + Real.log B) / (B : ℝ) ^ c) := by
  let a : ℕ → ℝ := fun n ↦ if n < B then 0 else Real.log n / (n : ℝ) ^ (c + 1)
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦ by dsimp [a]; split_ifs <;> positivity
  let M : ℝ := (Real.log 2 + Real.log B) / (B : ℝ) ^ c
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]; exact div_nonneg
      (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg B))
      (Real.rpow_nonneg (Nat.cast_nonneg B) _)
  have hgeom1 : Summable (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).summable
  have hgeom0 : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_tsum : ∑' k : ℕ, (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k = 4 := by
    have hadd : (fun k : ℕ ↦ (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) =
        (fun k : ℕ ↦ (k : ℝ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k) := by ext k; ring
    rw [hadd, hgeom1.tsum_add hgeom0,
      tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1),
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hrange : ∀ N : ℕ, ∑ n ∈ Finset.range N, a n ≤ 4 * M := by
    intro N
    have hN_le : N ≤ 2 ^ (N + 1) * B := by
      have h1 : N ≤ 2 ^ (N + 1) := le_trans (Nat.le_succ N) (Nat.le_of_lt Nat.lt_two_pow_self)
      nlinarith
    have hsplit_B : ∑ n ∈ Finset.range (2 ^ (N + 1) * B), a n =
        ∑ n ∈ Finset.Ico B (2 ^ (N + 1) * B), Real.log n / (n : ℝ) ^ (c + 1) := by
      rw [← Finset.sum_range_add_sum_Ico a (Nat.le_mul_of_pos_left B (by positivity)),
        Finset.sum_eq_zero fun n hn ↦ ite_eq_left (Finset.mem_range.mp hn), zero_add]
      exact Finset.sum_congr rfl fun n hn ↦ ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hn).1)
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.Ico B (2 ^ (N + 1) * B), Real.log n / (n : ℝ) ^ (c + 1) =
        ∑ k ∈ Finset.range (N + 1),
          ∑ n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B), Real.log n / (n : ℝ) ^ (c + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [← Finset.sum_Ico_consecutive _ (Nat.le_mul_of_pos_left B (by positivity))
          (Nat.mul_le_mul_right B
            (Nat.pow_le_pow_right (by norm_num) (by omega : N + 1 ≤ N + 1 + 1))), ih]
        conv_rhs => rw [Finset.sum_range_succ]
    calc
      ∑ n ∈ Finset.range N, a n ≤ ∑ n ∈ Finset.range (2 ^ (N + 1) * B), a n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le) (fun _ _ _ ↦ ha_nonneg _)
      _ = ∑ k ∈ Finset.range (N + 1),
            ∑ n ∈ Finset.Ico (2 ^ k * B) (2 ^ (k + 1) * B), Real.log n / (n : ℝ) ^ (c + 1) := by
          rw [hsplit_B, hpart N]
      _ ≤ ∑ k ∈ Finset.range (N + 1), M * ((k + 1 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ ↦ tail_block_sum_le hc hB k
      _ = M * ∑ k ∈ Finset.range (N + 1), (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ M * ∑' k : ℕ, (k + 1 : ℝ) * (1 / 2 : ℝ) ^ k := by
          gcongr; exact (hgeom1.add hgeom0).congr (fun k ↦ by ring) |>.sum_le_tsum
            (Finset.range (N + 1)) (fun _ _ ↦ by positivity)
      _ = 4 * M := by rw [hgeom_tsum]; ring
  have hsum : Summable a := summable_of_sum_range_le ha_nonneg hrange
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hrange⟩

private lemma interval_card_bound {a b : ℝ} (hab : a ≤ b) :
    ((Finset.Icc ⌈a⌉₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  by_cases hle : ⌈a⌉₊ ≤ ⌊b⌋₊
  · rw [Nat.card_Icc]
    have ha : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
    by_cases hb0 : 0 ≤ b
    · have hb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
      have hsub : ((⌊b⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) = (⌊b⌋₊ : ℝ) + 1 - (⌈a⌉₊ : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    · push Not at hb0
      rw [Nat.ceil_eq_zero.mpr (by linarith), Nat.floor_of_nonpos hb0.le]; push_cast; linarith
  · rw [Finset.Icc_eq_empty hle, Finset.card_empty, CharP.cast_eq_zero]; linarith

private lemma near_X_left_recip_sum_le {X Y t : ℝ} (hX : 1 < X) (hY : 0 < Y) (hXt : X ≤ t)
    (ht : 100 ≤ t) :
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) ≤
        1 / Y + 2 * Real.log t := by
  classical
  let M : ℕ := ⌊X⌋₊
  have hM_pos : 1 ≤ M := Nat.le_floor (by exact_mod_cast hX.le : ((1 : ℕ) : ℝ) ≤ X)
  have hlogt : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  have hsplit : ∀ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) ≤
        (if n = M then 1 / Y else 0) +
        (if X / 2 < (n : ℝ) ∧ n < M then 1 / ((M - n : ℕ) : ℝ) else 0) := by
    intro n _
    by_cases hn : X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y
    · rw [ite_eq_left hn, abs_of_neg (by linarith [hn.2]), neg_sub]
      rcases eq_or_lt_of_le (Nat.le_floor (by linarith [hn.2] : (n : ℝ) ≤ X)) with rfl | hlt
      · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
        exact div_le_div_of_nonneg_left zero_le_one hY (by linarith)
      · rw [ite_eq_right hlt.ne, ite_eq_left ⟨hn.1, hlt⟩, zero_add]
        have hM_le : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
        exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (by omega))
          (by rw [Nat.cast_sub hlt.le]; linarith)
    · rw [ite_eq_right hn]; positivity
  have hM_term : ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, (if n = M then 1 / Y else 0) ≤ 1 / Y := by
    rw [Finset.sum_ite_eq']; split_ifs with h
    · exact le_rfl
    · exact div_nonneg zero_le_one hY.le
  have hother_terms : ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X / 2 < (n : ℝ) ∧ n < M then 1 / ((M - n : ℕ) : ℝ) else 0) ≤ 2 * Real.log t := by
    rw [← Finset.sum_filter]
    have hrec := sum_recip_sub_le
      (s := (Finset.Icc 2 ⌊3 * X⌋₊).filter (fun n ↦ X / 2 < (n : ℝ) ∧ n < M))
      (f := fun n ↦ M - n) hM_pos
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hn₁).2.2; have h2 := (Finset.mem_filter.mp hn₂).2.2
        dsimp only at heq; omega)
      (fun n hn ↦ by have h1 := (Finset.mem_filter.mp hn).2.2; rw [Finset.mem_Icc]; omega)
    have hlogM : Real.log M ≤ Real.log t :=
      Real.log_le_log (Nat.cast_pos.mpr hM_pos) (le_trans (Nat.floor_le (by linarith)) hXt)
    linarith
  calc
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
        (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0)
      ≤ ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, ((if n = M then 1 / Y else 0) +
          (if X / 2 < (n : ℝ) ∧ n < M then 1 / ((M - n : ℕ) : ℝ) else 0)) :=
        Finset.sum_le_sum hsplit
    _ = ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, (if n = M then 1 / Y else 0) +
        ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
          (if X / 2 < (n : ℝ) ∧ n < M then 1 / ((M - n : ℕ) : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 / Y + 2 * Real.log t := by linarith

private lemma near_X_right_recip_sum_le {X Y t : ℝ} (hX : 1 < X) (hY : 0 < Y) (h3Xt : 3 * X ≤ t)
    (ht : 100 ≤ t) :
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0) ≤
        1 / Y + 2 * Real.log t := by
  classical
  let M : ℕ := ⌈X⌉₊
  let T : ℕ := max 1 ⌊3 * X⌋₊
  have hT_pos : 1 ≤ T := le_max_left _ _
  have hT_le_t : (T : ℝ) ≤ t := by
    dsimp [T]; rcases le_total (1 : ℕ) ⌊3 * X⌋₊ with h | h
    · rw [max_eq_right h]; exact le_trans (Nat.floor_le (by linarith)) h3Xt
    · rw [max_eq_left h]; push_cast; linarith
  have hlogt : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  have hsplit : ∀ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0) ≤
        (if n = M then 1 / Y else 0) +
        (if M < n ∧ n ≤ ⌊3 * X⌋₊ then 1 / ((n - M : ℕ) : ℝ) else 0) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    by_cases hn' : X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X
    · rw [ite_eq_left hn', abs_of_nonneg (by linarith [hn'.1])]
      rcases eq_or_lt_of_le (Nat.ceil_le.mpr (by linarith [hn'.1] : X ≤ (n : ℝ))) with rfl | hlt
      · rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero]
        exact div_le_div_of_nonneg_left zero_le_one hY (by linarith)
      · rw [ite_eq_right hlt.ne', ite_eq_left ⟨hlt, hn.2⟩, zero_add]
        have hM_ge : X ≤ (M : ℝ) := Nat.le_ceil X
        exact div_le_div_of_nonneg_left zero_le_one (Nat.cast_pos.mpr (by omega))
          (by rw [Nat.cast_sub hlt.le]; linarith)
    · rw [ite_eq_right hn']; positivity
  have hM_term : ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, (if n = M then 1 / Y else 0) ≤ 1 / Y := by
    rw [Finset.sum_ite_eq']; split_ifs with h
    · exact le_rfl
    · exact div_nonneg zero_le_one hY.le
  have hother_terms : ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if M < n ∧ n ≤ ⌊3 * X⌋₊ then 1 / ((n - M : ℕ) : ℝ) else 0) ≤ 2 * Real.log t := by
    rw [← Finset.sum_filter]
    have hrec := sum_recip_sub_le
      (s := (Finset.Icc 2 ⌊3 * X⌋₊).filter (fun n ↦ M < n ∧ n ≤ ⌊3 * X⌋₊))
      (f := fun n ↦ n - M) hT_pos
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have h1 := (Finset.mem_filter.mp hn₁).2.1; have h2 := (Finset.mem_filter.mp hn₂).2.1
        dsimp only at heq; omega)
      (fun n hn ↦ by
        have h1 := (Finset.mem_filter.mp hn).2; rw [Finset.mem_Icc]
        exact ⟨by omega, le_trans (by omega : n - M ≤ ⌊3 * X⌋₊) (le_max_right _ _)⟩)
    have hlogT : Real.log T ≤ Real.log t := Real.log_le_log (Nat.cast_pos.mpr hT_pos) hT_le_t
    linarith
  calc
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
        (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0)
      ≤ ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, ((if n = M then 1 / Y else 0) +
          (if M < n ∧ n ≤ ⌊3 * X⌋₊ then 1 / ((n - M : ℕ) : ℝ) else 0)) :=
        Finset.sum_le_sum hsplit
    _ = ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, (if n = M then 1 / Y else 0) +
        ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
          (if M < n ∧ n ≤ ⌊3 * X⌋₊ then 1 / ((n - M : ℕ) : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ 1 / Y + 2 * Real.log t := by linarith

private noncomputable def oscTerm (x t c : ℝ) (n : ℕ) : ℝ :=
  if n < 2 then 0 else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))

private lemma osc_inv_xXc_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    let c := 1 + 1 / Real.log x
    let X := t / (2 * Real.pi * x)
    1 / (2 * Real.pi * x * X ^ c) ≤ 200 / t ^ c := by
  dsimp only
  have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  have hc2 : 1 + 1 / Real.log x < 2 := by
    have : 1 / Real.log x < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h2pi_c : (2 * Real.pi) ^ (1 + 1 / Real.log x) ≤ 64 :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hc2.le) (by norm_num; nlinarith)
  have hxc : x ^ (1 + 1 / Real.log x) = x * Real.exp 1 := by
    rw [Real.rpow_add (by linarith), Real.rpow_one, Real.rpow_def_of_pos (by linarith),
      mul_one_div_cancel (by linarith : Real.log x ≠ 0)]
  have hexp1 : Real.exp 1 ≤ 4 := by
    have h1 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
      rw [show (1 : ℝ) = (4 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) exp_quarter_le 4
    linarith [show ((4 / 3 : ℝ) ^ 4) < 4 by norm_num]
  have h2pix_c : (2 * Real.pi * x) ^ (1 + 1 / Real.log x) ≤ 200 * (2 * Real.pi * x) := by
    rw [Real.mul_rpow (by positivity) (by linarith), hxc]
    have : (2 * Real.pi) ^ (1 + 1 / Real.log x) * (x * Real.exp 1) ≤ 64 * (x * 4) :=
      mul_le_mul h2pi_c (mul_le_mul_of_nonneg_left hexp1 (by linarith))
        (by positivity) (by norm_num)
    nlinarith
  have hxXc : t ^ (1 + 1 / Real.log x) / 200 ≤
      2 * Real.pi * x * (t / (2 * Real.pi * x)) ^ (1 + 1 / Real.log x) := by
    rw [Real.div_rpow (by linarith) h2pix_pos.le]
    calc
      t ^ (1 + 1 / Real.log x) / 200
        = (2 * Real.pi * x) * (t ^ (1 + 1 / Real.log x) / (200 * (2 * Real.pi * x))) := by
          field_simp
      _ ≤ 2 * Real.pi * x *
            (t ^ (1 + 1 / Real.log x) / (2 * Real.pi * x) ^ (1 + 1 / Real.log x)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by positivity) h2pix_c)
            h2pix_pos.le
  calc
    1 / (2 * Real.pi * x * (t / (2 * Real.pi * x)) ^ (1 + 1 / Real.log x))
      ≤ 1 / (t ^ (1 + 1 / Real.log x) / 200) :=
        div_le_div_of_nonneg_left zero_le_one
          (div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)) hxXc
    _ = 200 / t ^ (1 + 1 / Real.log x) := by ring

private lemma osc_piece1_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    let c := 1 + 1 / Real.log x
    let X := t / (2 * Real.pi * x)
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊, (if (n : ℝ) ≤ X / 2 then oscTerm x t c n else 0) ≤
      (16 / Real.log 2) * ((Real.log x) ^ 2 / t) := by
  dsimp only
  have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx
  have heps0 : 0 < 1 / Real.log x := by positivity
  have heps1 : 1 / Real.log x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  obtain ⟨hbase_sum, hbase_le⟩ := log_div_rpow_summable_and_bound heps0 heps1
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  have h2t_pos : 0 < 2 / t := div_pos (by norm_num) (by linarith)
  let I : Finset ℕ := Finset.Icc 2 ⌊3 * (t / (2 * Real.pi * x))⌋₊
  have hpt : ∀ n ∈ I,
      (if (n : ℝ) ≤ t / (2 * Real.pi * x) / 2 then oscTerm x t (1 + 1 / Real.log x) n else 0) ≤
        (2 / t) * (Real.log n / (n : ℝ) ^ (1 + 1 / Real.log x)) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    by_cases h1 : (n : ℝ) ≤ t / (2 * Real.pi * x) / 2
    · rw [ite_eq_left h1]; dsimp [oscTerm]; rw [ite_eq_right (not_lt.mpr hn.1)]
      have hden : t / 2 ≤ |t - 2 * Real.pi * n * x| + Real.sqrt t := by
        have hsub : t / 2 ≤ t - 2 * Real.pi * n * x := by
          have : 2 * Real.pi * x * ((n : ℝ) * 2) ≤ t := by
            rw [le_div_iff₀ (by norm_num), le_div_iff₀ h2pix_pos] at h1; linarith
          linarith
        linarith [le_abs_self (t - 2 * Real.pi * n * x), Real.sqrt_nonneg t]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      calc
        Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log x) * (|t - 2 * Real.pi * n * x| + Real.sqrt t))
          ≤ Real.log n / ((n : ℝ) ^ (1 + 1 / Real.log x) * (t / 2)) :=
            div_le_div_of_nonneg_left (Real.log_natCast_nonneg n)
              (mul_pos (Real.rpow_pos_of_pos hn_pos _) (by linarith))
              (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hn_pos.le _))
        _ = (2 / t) * (Real.log n / (n : ℝ) ^ (1 + 1 / Real.log x)) := by ring
    · rw [ite_eq_right h1]
      exact mul_nonneg h2t_pos.le
        (div_nonneg (Real.log_natCast_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  calc
    ∑ n ∈ I, (if (n : ℝ) ≤ t / (2 * Real.pi * x) / 2 then oscTerm x t (1 + 1 / Real.log x) n else 0)
      ≤ ∑ n ∈ I, (2 / t) * (Real.log n / (n : ℝ) ^ (1 + 1 / Real.log x)) := Finset.sum_le_sum hpt
    _ = (2 / t) * ∑ n ∈ I, Real.log n / (n : ℝ) ^ (1 + 1 / Real.log x) := by rw [← Finset.mul_sum]
    _ ≤ (2 / t) * ∑' (n : ℕ), Real.log n / (n : ℝ) ^ (1 + 1 / Real.log x) :=
        mul_le_mul_of_nonneg_left (hbase_sum.sum_le_tsum I fun k _ ↦
          div_nonneg (Real.log_natCast_nonneg k) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
          h2t_pos.le
    _ ≤ (2 / t) * (8 / (Real.log 2 * (1 / Real.log x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hbase_le h2t_pos.le
    _ = (16 / Real.log 2) * ((Real.log x) ^ 2 / t) := by field_simp; ring

private lemma osc_three_mul_X_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    3 * (t / (2 * Real.pi * x)) ≤ t := by
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  rw [mul_div_assoc', div_le_iff₀ h2pix_pos]
  have h6 : 6 ≤ 2 * Real.pi * x := by nlinarith
  nlinarith

private lemma osc_inv_Y_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    1 / (Real.sqrt t / (2 * Real.pi * x)) ≤ 8 * (x / Real.sqrt t) := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  rw [one_div_div, show 8 * (x / Real.sqrt t) = (8 * x) / Real.sqrt t by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) hsq.le

private lemma osc_one_lt_X {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    1 < t / (2 * Real.pi * x) := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  rw [one_lt_div h2pix_pos]
  nlinarith

private lemma osc_piece2_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    let c := 1 + 1 / Real.log x
    let X := t / (2 * Real.pi * x)
    let Y := Real.sqrt t / (2 * Real.pi * x)
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0) ≤
        2400 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by
  dsimp only
  have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx
  have hlogt : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  let c : ℝ := 1 + 1 / Real.log x
  let X : ℝ := t / (2 * Real.pi * x)
  let Y : ℝ := Real.sqrt t / (2 * Real.pi * x)
  have hc2 : c < 2 := by
    have : 1 / Real.log x < 1 := by rw [div_lt_one (by linarith)]; linarith
    dsimp [c]; linarith
  have hX_gt : 1 < X := osc_one_lt_X hx hxt
  have hY_pos : 0 < Y := by dsimp [Y]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) h2pix_pos
  have hYX : Y ≤ X / 10 := by
    dsimp [X, Y]; rw [div_div, div_le_div_iff₀ h2pix_pos (by positivity)]
    have h10 : (10 : ℝ) ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hsq : Real.sqrt t * 10 ≤ t := by nlinarith [Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ t)]
    convert mul_le_mul_of_nonneg_right hsq h2pix_pos.le using 1; ring
  have h3Xt : 3 * X ≤ t := osc_three_mul_X_le hx hxt
  have hinv := osc_inv_xXc_le hx hxt
  dsimp only at hinv
  have h1Y : 1 / Y ≤ 8 * (x / Real.sqrt t) := osc_inv_Y_le hx hxt
  let I : Finset ℕ := Finset.Icc 2 ⌊3 * X⌋₊
  let J : Finset ℕ := Finset.Icc ⌈X - Y⌉₊ ⌊X + Y⌋₊
  let K : ℝ := Real.log t / (((81 / 100 : ℝ) * X ^ c) * (2 * Real.pi * x * Y))
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hpt : ∀ n ∈ I,
      (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0) ≤
        if n ∈ J then K else 0 := by
    intro n hn; rw [Finset.mem_Icc] at hn
    by_cases h2 : X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y
    · rw [ite_eq_left h2]
      have habs := abs_sub_le_iff.mp h2.2
      have hmemJ : n ∈ J :=
        Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
      rw [ite_eq_left hmemJ]; dsimp [oscTerm]; rw [ite_eq_right (not_lt.mpr hn.1)]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hpow_ge : (81 / 100 : ℝ) * X ^ c ≤ (n : ℝ) ^ c := by
        have hrpow := Real.rpow_le_rpow (by positivity) (by linarith : (9 / 10 : ℝ) * X ≤ n) hc0
        rw [Real.mul_rpow (by norm_num) (by linarith)] at hrpow
        have h910 : (81 / 100 : ℝ) ≤ (9 / 10 : ℝ) ^ c :=
          le_trans (by norm_num : (81 / 100 : ℝ) ≤ (9 / 10 : ℝ) ^ (2 : ℝ))
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc2.le)
        exact le_trans (mul_le_mul_of_nonneg_right h910 (Real.rpow_nonneg (by linarith) _)) hrpow
      have hden_ge : 2 * Real.pi * x * Y ≤ |t - 2 * Real.pi * n * x| + Real.sqrt t := by
        have hsq : Real.sqrt t = 2 * Real.pi * x * Y := by dsimp [Y]; field_simp
        have ht_eq : t = 2 * Real.pi * x * X := by dsimp [X]; field_simp
        rw [hsq, ht_eq,
          show 2 * Real.pi * x * X - 2 * Real.pi * n * x = 2 * Real.pi * x * (X - n) by ring,
          abs_mul, abs_of_pos h2pix_pos]
        nlinarith [abs_nonneg (X - (n : ℝ))]
      exact div_le_div₀ (by positivity) (Real.log_le_log hn_pos (by linarith)) (by positivity)
        (mul_le_mul hpow_ge hden_ge (by positivity) (Real.rpow_nonneg hn_pos.le _))
    · rw [ite_eq_right h2]; split_ifs <;> positivity
  calc
    ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0)
      ≤ ∑ n ∈ I, (if n ∈ J then K else 0) := Finset.sum_le_sum hpt
    _ ≤ ∑ _n ∈ J, K := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ ↦ by positivity)
    _ = (J.card : ℝ) * K := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Y + 1) * K := by
        gcongr; have := interval_card_bound (by linarith : X - Y ≤ X + Y); dsimp [J]; linarith
    _ = (2 + 1 / Y) * (Real.log t / ((81 / 100 : ℝ) * (2 * Real.pi * x * X ^ c))) := by
        dsimp [K]; field_simp
    _ ≤ (8 * (x / Real.sqrt t + Real.log t)) * ((100 / 81 : ℝ) * (200 / t ^ c) * Real.log t) := by
        have hr : Real.log t / ((81 / 100 : ℝ) * (2 * Real.pi * x * X ^ c)) ≤
            (100 / 81 : ℝ) * (200 / t ^ c) * Real.log t := by
          calc
            Real.log t / ((81 / 100 : ℝ) * (2 * Real.pi * x * X ^ c))
              = (100 / 81 : ℝ) * (1 / (2 * Real.pi * x * X ^ c)) * Real.log t := by ring
            _ ≤ (100 / 81 : ℝ) * (200 / t ^ c) * Real.log t := by gcongr
        exact mul_le_mul (by linarith) hr (by positivity) (by positivity)
    _ ≤ 2400 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by
        have heq : (8 * (x / Real.sqrt t + Real.log t)) *
              ((100 / 81 : ℝ) * (200 / t ^ c) * Real.log t) =
            (160000 / 81 : ℝ) * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by ring
        have hpos_term : 0 ≤ (x / Real.sqrt t + Real.log t) * Real.log t / t ^ c :=
          div_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
        linarith

private lemma osc_piece3_le {x t : ℝ} (hx : 10 ≤ x) (hxt : 10 * x ≤ t) :
    let c := 1 + 1 / Real.log x
    let X := t / (2 * Real.pi * x)
    let Y := Real.sqrt t / (2 * Real.pi * x)
    ∑ n ∈ Finset.Icc 2 ⌊3 * X⌋₊,
      (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0) ≤
        12800 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by
  dsimp only
  have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx
  have hlogt : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  have hlogt_pos : 0 < Real.log t := by linarith
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  let c : ℝ := 1 + 1 / Real.log x
  let X : ℝ := t / (2 * Real.pi * x)
  let Y : ℝ := Real.sqrt t / (2 * Real.pi * x)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hc2 : c < 2 := by
    have : 1 / Real.log x < 1 := by rw [div_lt_one (by linarith)]; linarith
    dsimp [c]; linarith
  have hX_gt : 1 < X := osc_one_lt_X hx hxt
  have hY_pos : 0 < Y := by dsimp [Y]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) h2pix_pos
  have h3Xt : 3 * X ≤ t := osc_three_mul_X_le hx hxt
  have hinv := osc_inv_xXc_le hx hxt
  dsimp only at hinv
  have h1Y : 1 / Y ≤ 8 * (x / Real.sqrt t) := osc_inv_Y_le hx hxt
  let I : Finset ℕ := Finset.Icc 2 ⌊3 * X⌋₊
  let F : ℝ := Real.log t / (((1 / 4 : ℝ) * X ^ c) * (2 * Real.pi * x))
  have hpt : ∀ n ∈ I,
      (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0) ≤
        F * ((if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) +
             (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0)) := by
    intro n hn; rw [Finset.mem_Icc] at hn
    by_cases h3 : X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X|
    · rw [ite_eq_left h3]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn_le_3X : (n : ℝ) ≤ 3 * X :=
        (Nat.cast_le.mpr hn.2).trans (Nat.floor_le (by positivity))
      have hpow_ge : (1 / 4 : ℝ) * X ^ c ≤ (n : ℝ) ^ c := by
        have hX0 : 0 ≤ X := by dsimp [X]; positivity
        have hrpow := Real.rpow_le_rpow (div_nonneg hX0 (by norm_num)) h3.1.le hc0
        rw [div_eq_mul_inv, Real.mul_rpow hX0 (by norm_num), mul_comm] at hrpow
        have h12 : (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ ^ c :=
          le_trans (by norm_num : (1 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (2 : ℝ))
            (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hc2.le)
        exact le_trans (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hX0 _)) hrpow
      have hden_eq : |t - 2 * Real.pi * n * x| + Real.sqrt t =
          2 * Real.pi * x * (|(n : ℝ) - X| + Y) := by
        have hsq : Real.sqrt t = 2 * Real.pi * x * Y := by dsimp [Y]; field_simp
        have ht_eq : t = 2 * Real.pi * x * X := by dsimp [X]; field_simp
        rw [hsq, ht_eq,
          show 2 * Real.pi * x * X - 2 * Real.pi * n * x = 2 * Real.pi * x * (X - n) by ring,
          abs_mul, abs_of_pos h2pix_pos, abs_sub_comm]; ring
      have hside : (X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y) ∨ (X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X) := by
        have h3' := h3.2
        rcases lt_or_ge (n : ℝ) X with hlt | hge
        · left; rw [abs_of_neg (by linarith), neg_sub] at h3'; exact ⟨h3.1, by linarith⟩
        · right; rw [abs_of_nonneg (by linarith)] at h3'; exact ⟨by linarith, hn_le_3X⟩
      have hrecips : 1 / (|(n : ℝ) - X| + Y) ≤
          (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) +
          (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0) := by
        rcases hside with hL | hR
        · rw [ite_eq_left hL]; linarith [show 0 ≤ (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X
            then 1 / (|(n : ℝ) - X| + Y) else 0) by split_ifs <;> positivity]
        · rw [ite_eq_left hR]; linarith [show 0 ≤ (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y
            then 1 / (|(n : ℝ) - X| + Y) else 0) by split_ifs <;> positivity]
      dsimp [oscTerm]; rw [ite_eq_right (not_lt.mpr hn.1), hden_eq]
      calc
        Real.log n / ((n : ℝ) ^ c * (2 * Real.pi * x * (|(n : ℝ) - X| + Y)))
          ≤ Real.log t / (((1 / 4 : ℝ) * X ^ c) * (2 * Real.pi * x * (|(n : ℝ) - X| + Y))) :=
            div_le_div₀ (by positivity) (Real.log_le_log hn_pos (le_trans hn_le_3X h3Xt))
              (by positivity) (mul_le_mul_of_nonneg_right hpow_ge (by positivity))
        _ = F * (1 / (|(n : ℝ) - X| + Y)) := by dsimp [F]; field_simp
        _ ≤ F * ((if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) +
              (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0)) :=
            mul_le_mul_of_nonneg_left hrecips (by positivity)
    · rw [ite_eq_right h3]
      refine mul_nonneg (by positivity) (add_nonneg ?_ ?_) <;> split_ifs <;> positivity
  have hsum_nonneg : 0 ≤
      (∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0)) +
      ∑ n ∈ I, (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0) :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
  have htc_nonneg : 0 ≤ t ^ c := Real.rpow_nonneg (by linarith) _
  calc
    ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0)
      ≤ ∑ n ∈ I, F * ((if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) +
          (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0)) :=
        Finset.sum_le_sum hpt
    _ = F * (∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ (n : ℝ) < X - Y then 1 / (|(n : ℝ) - X| + Y) else 0) +
          ∑ n ∈ I, (if X + Y < (n : ℝ) ∧ (n : ℝ) ≤ 3 * X then 1 / (|(n : ℝ) - X| + Y) else 0)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 * (200 / t ^ c) * Real.log t) *
          ((1 / Y + 2 * Real.log t) + (1 / Y + 2 * Real.log t)) := by
        have hF : F ≤ 4 * (200 / t ^ c) * Real.log t := by
          calc
            F = 4 * (1 / (2 * Real.pi * x * X ^ c)) * Real.log t := by dsimp [F]; ring
            _ ≤ 4 * (200 / t ^ c) * Real.log t := by gcongr
        exact mul_le_mul hF
          (add_le_add (near_X_left_recip_sum_le hX_gt hY_pos (by linarith) (by linarith))
            (near_X_right_recip_sum_le hX_gt hY_pos h3Xt (by linarith)))
          hsum_nonneg (by positivity)
    _ ≤ (800 * Real.log t / t ^ c) * (16 * (x / Real.sqrt t + Real.log t)) := by
        rw [show 4 * (200 / t ^ c) * Real.log t = 800 * Real.log t / t ^ c by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 12800 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by ring

/-- Oscillatory-denominator series bound for $t \ge 10x \ge 100$ and $c = 1 + 1/\log x$:
$\sum_{n \ge 2} \log n / (n^c (|t - 2\pi n x| + t^{1/2})) \ll
((x + t^{1/2}\log t)\log t)/t^{c+1/2} + (\log^2 x)/t$. -/
theorem technical_oscillatory_denom_bound :
    ∃ C > 0, ∀ (x t : ℝ), 10 ≤ x → 10 * x ≤ t →
      let c := 1 + 1 / Real.log x
      Summable (fun n : ℕ ↦
        if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ∧
      ∑' n : ℕ,
        (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ≤
          C * ((x + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) +
            (Real.log x) ^ 2 / t) := by
  refine ⟨16 / Real.log 2 + 16400, by positivity, fun x t hx hxt ↦ ?_⟩
  dsimp only
  have hlogx : 2 < Real.log x := two_lt_log_of_ten_le hx
  have hlogt : 2 < Real.log t := two_lt_log_of_ten_le (by linarith)
  have h2pix_pos : 0 < 2 * Real.pi * x := by positivity
  let c : ℝ := 1 + 1 / Real.log x
  let X : ℝ := t / (2 * Real.pi * x)
  let Y : ℝ := Real.sqrt t / (2 * Real.pi * x)
  have hc1 : 1 < c := by dsimp [c]; linarith [show 0 < 1 / Real.log x by positivity]
  have hX_gt : 1 < X := osc_one_lt_X hx hxt
  have h3Xt : 3 * X ≤ t := osc_three_mul_X_le hx hxt
  have hinv := osc_inv_xXc_le hx hxt
  dsimp only at hinv
  let RHS : ℝ :=
    (x + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) + (Real.log x) ^ 2 / t
  have hRHS_core : (x / Real.sqrt t + Real.log t) * Real.log t / t ^ c ≤ RHS := by
    dsimp [RHS]
    have h1 : (x / Real.sqrt t + Real.log t) * Real.log t / t ^ c =
        (x + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2) := by
      conv_rhs => rw [Real.rpow_add (by linarith : (0 : ℝ) < t), ← Real.sqrt_eq_rpow]
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      field_simp
    linarith [div_nonneg (sq_nonneg (Real.log x)) (by linarith : (0 : ℝ) ≤ t)]
  change Summable (oscTerm x t c) ∧ ∑' n, oscTerm x t c n ≤ (16 / Real.log 2 + 16400) * RHS
  let B : ℕ := ⌊3 * X⌋₊ + 1
  have hB_ge : 4 ≤ B := by have : 3 ≤ ⌊3 * X⌋₊ := Nat.le_floor (by push_cast; linarith); omega
  let I : Finset ℕ := Finset.Icc 2 ⌊3 * X⌋₊
  let hMid : ℕ → ℝ := fun n ↦ if n ∈ I then oscTerm x t c n else 0
  let hTail : ℕ → ℝ := fun n ↦
    if n < B then 0 else (3 / (4 * Real.pi * x)) * (Real.log n / (n : ℝ) ^ (c + 1))
  have hpt : ∀ n, oscTerm x t c n ≤ hMid n + hTail n := by
    intro n
    rcases lt_or_ge n 2 with hn2 | hn2
    · dsimp [oscTerm, hMid, hTail, I]
      rw [ite_eq_left hn2, ite_eq_right (by rw [Finset.mem_Icc]; omega),
        ite_eq_left (by omega : n < B), add_zero]
    by_cases hn_le : n ≤ ⌊3 * X⌋₊
    · dsimp [hMid, hTail, I]
      rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hn2, hn_le⟩),
        ite_eq_left (by dsimp [B]; omega), add_zero]
    · have h3X_lt : 3 * X < (n : ℝ) := by by_contra! hle; exact hn_le (Nat.le_floor hle)
      have hden_ge : 2 * Real.pi * x * ((2 / 3 : ℝ) * n) ≤
          |t - 2 * Real.pi * n * x| + Real.sqrt t := by
        have ht_eq : t = 2 * Real.pi * x * X := by dsimp [X]; field_simp
        have h1 : 2 * Real.pi * x * ((2 / 3 : ℝ) * n) ≤ 2 * Real.pi * n * x - t := by
          rw [ht_eq]; nlinarith
        linarith [le_abs_self (2 * Real.pi * n * x - t),
          abs_sub_comm t (2 * Real.pi * n * x), Real.sqrt_nonneg t]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hpow_eq : (n : ℝ) ^ c * (2 * Real.pi * x * ((2 / 3 : ℝ) * n)) =
          ((4 * Real.pi * x) / 3) * (n : ℝ) ^ (c + 1) := by
        conv_rhs => rw [Real.rpow_add hn_pos, Real.rpow_one]
        ring
      dsimp [oscTerm, hMid, hTail, I]
      rw [ite_eq_right (not_lt.mpr hn2), ite_eq_right (by rw [Finset.mem_Icc]; omega),
        ite_eq_right (by dsimp [B]; omega), zero_add]
      calc
        Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))
          ≤ Real.log n / ((n : ℝ) ^ c * (2 * Real.pi * x * ((2 / 3 : ℝ) * n))) :=
            div_le_div_of_nonneg_left (Real.log_natCast_nonneg n) (by positivity)
              (mul_le_mul_of_nonneg_left hden_ge (Real.rpow_nonneg hn_pos.le _))
        _ = (3 / (4 * Real.pi * x)) * (Real.log n / (n : ℝ) ^ (c + 1)) := by
            rw [hpow_eq]; field_simp
  have hMid_supp : ∀ n ∉ I, hMid n = 0 := fun _ hn ↦ ite_eq_right hn
  have hMid_sum : Summable hMid := summable_of_ne_finset_zero hMid_supp
  obtain ⟨htail_base_sum, htail_base_le⟩ := tail_series_summable_and_bound hc1 (by omega : 1 ≤ B)
  have hTail_eq : hTail = fun n ↦ (3 / (4 * Real.pi * x)) *
      (if n < B then 0 else Real.log n / (n : ℝ) ^ (c + 1)) := by
    ext n; dsimp [hTail]; split_ifs <;> ring
  have hTail_sum : Summable hTail := hTail_eq ▸ htail_base_sum.mul_left _
  have hg_sum : Summable (oscTerm x t c) :=
    (hMid_sum.add hTail_sum).of_nonneg_of_le
      (fun n ↦ by dsimp [oscTerm]; split_ifs <;> positivity) hpt
  refine ⟨hg_sum, ?_⟩
  have hTail_tsum : ∑' n, hTail n ≤ 1200 * RHS := by
    have hB_gt : 3 * X < (B : ℝ) := by
      dsimp [B]; push_cast; linarith [Nat.lt_floor_add_one (3 * X)]
    have h3X_half : 3 * X ≤ t / 2 := by
      have hpi_gt : 3 < Real.pi := Real.pi_gt_three
      dsimp [X]; rw [mul_div_assoc', div_le_iff₀ h2pix_pos]
      have h12 : 12 ≤ 2 * Real.pi * x := by nlinarith
      nlinarith
    have hB_le_t : (B : ℝ) ≤ t := by
      dsimp [B]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 3 * X)]
    have hlogB : Real.log 2 + Real.log B ≤ 2 * Real.log t := by
      linarith [Real.log_le_log (by positivity) hB_le_t,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hBc : X ^ c ≤ (B : ℝ) ^ c :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by linarith : (0 : ℝ) ≤ c)
    have htc_pos : 0 < t ^ c := Real.rpow_pos_of_pos (by linarith) _
    rw [hTail_eq, tsum_mul_left]
    calc
      (3 / (4 * Real.pi * x)) * ∑' n, (if n < B then 0 else Real.log n / (n : ℝ) ^ (c + 1))
        ≤ (3 / (4 * Real.pi * x)) * (4 * ((Real.log 2 + Real.log B) / (B : ℝ) ^ c)) :=
          mul_le_mul_of_nonneg_left htail_base_le (by positivity)
      _ ≤ (3 / (4 * Real.pi * x)) * (4 * ((2 * Real.log t) / X ^ c)) := by gcongr
      _ = 12 * Real.log t * (1 / (2 * Real.pi * x * X ^ c)) := by ring
      _ ≤ 12 * Real.log t * (200 / t ^ c) := by gcongr
      _ = 200 * (12 * Real.log t / t ^ c) := by ring
      _ ≤ 200 * (6 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c)) := by
          have h12 : 12 * Real.log t ≤ 6 * ((x / Real.sqrt t + Real.log t) * Real.log t) := by
            have : 0 ≤ x / Real.sqrt t := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left
            (by rw [mul_div_assoc']; exact div_le_div_of_nonneg_right h12 htc_pos.le) (by norm_num)
      _ = 1200 * ((x / Real.sqrt t + Real.log t) * Real.log t / t ^ c) := by ring
      _ ≤ 1200 * RHS := mul_le_mul_of_nonneg_left hRHS_core (by norm_num)
  have hMid_tsum : ∑' n, hMid n ≤ (16 / Real.log 2 + 15200) * RHS := by
    rw [tsum_eq_sum hMid_supp, Finset.sum_congr rfl fun n hn ↦ ite_eq_left hn]
    have hsplit : ∀ n ∈ I, oscTerm x t c n ≤
        (if (n : ℝ) ≤ X / 2 then oscTerm x t c n else 0) +
        (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0) +
        (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0) := by
      intro n _
      by_cases h1 : (n : ℝ) ≤ X / 2
      · rw [ite_eq_left h1, ite_eq_right (by rintro ⟨h, _⟩; linarith),
          ite_eq_right (by rintro ⟨h, _⟩; linarith), add_zero, add_zero]
      · push Not at h1
        by_cases h2 : |(n : ℝ) - X| ≤ Y
        · rw [ite_eq_right (not_le.mpr h1), ite_eq_left ⟨h1, h2⟩,
            ite_eq_right (by rintro ⟨_, h⟩; linarith), zero_add, add_zero]
        · push Not at h2
          rw [ite_eq_right (not_le.mpr h1), ite_eq_right (by rintro ⟨_, h⟩; linarith),
            ite_eq_left ⟨h1, h2⟩, zero_add, zero_add]
    have hp1 : ∑ n ∈ I, (if (n : ℝ) ≤ X / 2 then oscTerm x t c n else 0) ≤
        (16 / Real.log 2) * RHS := by
      have h := osc_piece1_le hx hxt; dsimp only at h
      have hsub : (Real.log x) ^ 2 / t ≤ RHS := by
        dsimp [RHS]; linarith [div_nonneg
          (by positivity : 0 ≤ (x + Real.sqrt t * Real.log t) * Real.log t)
          (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (c + 1 / 2))]
      exact le_trans h (mul_le_mul_of_nonneg_left hsub (by positivity))
    have hp2 : ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0) ≤
        2400 * RHS :=
      le_trans (osc_piece2_le hx hxt) (mul_le_mul_of_nonneg_left hRHS_core (by norm_num))
    have hp3 : ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0) ≤
        12800 * RHS :=
      le_trans (osc_piece3_le hx hxt) (mul_le_mul_of_nonneg_left hRHS_core (by norm_num))
    calc
      ∑ n ∈ I, oscTerm x t c n
        ≤ ∑ n ∈ I, ((if (n : ℝ) ≤ X / 2 then oscTerm x t c n else 0) +
            (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0) +
            (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0)) :=
          Finset.sum_le_sum hsplit
      _ = (∑ n ∈ I, (if (n : ℝ) ≤ X / 2 then oscTerm x t c n else 0) +
            ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ |(n : ℝ) - X| ≤ Y then oscTerm x t c n else 0)) +
            ∑ n ∈ I, (if X / 2 < (n : ℝ) ∧ Y < |(n : ℝ) - X| then oscTerm x t c n else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ ((16 / Real.log 2) * RHS + 2400 * RHS) + 12800 * RHS := by linarith
      _ = (16 / Real.log 2 + 15200) * RHS := by ring
  calc
    ∑' n, oscTerm x t c n ≤ ∑' n, (hMid n + hTail n) :=
      hg_sum.tsum_le_tsum hpt (hMid_sum.add hTail_sum)
    _ = ∑' n, hMid n + ∑' n, hTail n := hMid_sum.tsum_add hTail_sum
    _ ≤ (16 / Real.log 2 + 15200) * RHS + 1200 * RHS := by linarith
    _ = (16 / Real.log 2 + 16400) * RHS := by ring

/-- Counterexample showing that omitting the $(\log^2 x)/t$ term fails for fixed $x = 10$ as
$t \to \infty$. -/
theorem technical_oscillatory_denom_bound_counterexample :
    ¬ ∃ C > 0, ∀ (x t : ℝ), 10 ≤ x → 10 * x ≤ t →
      let c := 1 + 1 / Real.log x
      Summable (fun n : ℕ ↦
        if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ∧
      ∑' n : ℕ,
        (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * x| + Real.sqrt t))) ≤
          C * ((x + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2)) := by
  rintro ⟨C, hC, h⟩
  have hlog10 : 2 < Real.log 10 := two_lt_log_of_ten_le le_rfl
  let eps : ℝ := 1 / Real.log 10
  have heps0 : 0 < eps := by positivity
  have heps1 : eps < 1 := by dsimp [eps]; rw [div_lt_one (by linarith)]; linarith
  let c : ℝ := 1 + eps
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := 16 * C / Real.log 2
  have hK_pos : 0 < K := by positivity
  let M : ℝ := max (10 * eps) (6 * (K / eps ^ 2 + 1))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let t : ℝ := Real.exp (M / eps)
  have ht200 : 200 ≤ t := by
    have hMd : 10 ≤ M / eps := by rw [le_div_iff₀ heps0]; exact le_max_left _ _
    have hexp10 : 200 ≤ Real.exp 10 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 10) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
      norm_num at hsum; linarith
    exact le_trans hexp10 (Real.exp_le_exp.mpr hMd)
  obtain ⟨hsum, hle⟩ := h 10 t le_rfl (by linarith)
  have hterm2 : Real.log 2 / ((2 : ℝ) ^ c * (|t - 2 * Real.pi * 2 * 10| + Real.sqrt t)) ≤
      ∑' n : ℕ, (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * 10| + Real.sqrt t))) := by
    simpa [c, eps] using hsum.le_tsum 2 (fun n _ ↦ by split_ifs <;> positivity)
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hden2 : (2 : ℝ) ^ c * (|t - 2 * Real.pi * 2 * 10| + Real.sqrt t) ≤ 8 * t := by
    have hc_le : c ≤ 2 := by dsimp [c]; linarith
    have h2c : (2 : ℝ) ^ c ≤ 4 :=
      le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hc_le) (by norm_num)
    have habs_le : |t - 2 * Real.pi * 2 * 10| ≤ t := by
      rw [abs_of_nonneg (by nlinarith [Real.pi_pos])]; nlinarith [Real.pi_pos]
    have hsqrt_le : Real.sqrt t ≤ t := by
      have : Real.sqrt t ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq (by linarith)] at this
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) c]
  have hLHS : Real.log 2 / (8 * t) ≤
      Real.log 2 / ((2 : ℝ) ^ c * (|t - 2 * Real.pi * 2 * 10| + Real.sqrt t)) :=
    div_le_div_of_nonneg_left hlog2_pos.le (by positivity) hden2
  have hRHS : C * ((10 + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2)) ≤
      2 * C * (Real.log t) ^ 2 / (t * t ^ eps) := by
    have hsqrt10 : 10 ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hlogt1 : 1 ≤ Real.log t :=
      by linarith [two_lt_log_of_ten_le (by linarith : (10 : ℝ) ≤ t)]
    have hnum : (10 + Real.sqrt t * Real.log t) * Real.log t ≤
        2 * Real.sqrt t * (Real.log t) ^ 2 := by
      nlinarith
    have hden_eq : t ^ (c + 1 / 2) = Real.sqrt t * (t * t ^ eps) := by
      dsimp [c]
      rw [show 1 + eps + 1 / 2 = 1 / 2 + (1 + eps) by ring,
        Real.rpow_add (by linarith), Real.rpow_add (by linarith), Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hden_eq]
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    calc
      C * ((10 + Real.sqrt t * Real.log t) * Real.log t / (Real.sqrt t * (t * t ^ eps)))
        ≤ C * ((2 * Real.sqrt t * (Real.log t) ^ 2) / (Real.sqrt t * (t * t ^ eps))) := by gcongr
      _ = 2 * C * (Real.log t) ^ 2 / (t * t ^ eps) := by field_simp
  have hcomb : Real.log 2 / (8 * t) ≤ 2 * C * (Real.log t) ^ 2 / (t * t ^ eps) := by
    have hle' : ∑' n : ℕ, (if n < 2 then 0
        else Real.log n / ((n : ℝ) ^ c * (|t - 2 * Real.pi * n * 10| + Real.sqrt t))) ≤
          C * ((10 + Real.sqrt t * Real.log t) * Real.log t / t ^ (c + 1 / 2)) := by
      simpa [c, eps] using hle
    linarith
  have ht_pos : 0 < t := by linarith
  have htd_pos : 0 < t ^ eps := Real.rpow_pos_of_pos ht_pos eps
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcomb
  have htd_le : t ^ eps ≤ K * (Real.log t) ^ 2 := by
    dsimp [K]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; nlinarith
  have htd_val : t ^ eps = Real.exp M := by
    dsimp [t]; rw [← Real.exp_mul, div_mul_cancel₀ _ heps0.ne']
  have hlogt_val : Real.log t = M / eps := Real.log_exp _
  rw [htd_val, hlogt_val] at htd_le
  have hexp_ge : M ^ 3 / 6 ≤ Real.exp M := by
    have hsum := Real.sum_le_exp_of_nonneg hM_pos.le 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    have h0 : 0 ≤ 1 + M + M ^ 2 / 2 := by positivity
    linarith
  have hM_big : 6 * (K / eps ^ 2 + 1) ≤ M := le_max_right _ _
  have hcontra : K * (M / eps) ^ 2 < M ^ 3 / 6 := by
    rw [show K * (M / eps) ^ 2 = (K / eps ^ 2) * M ^ 2 by ring]
    have h2 : (K / eps ^ 2 + 1) * M ^ 2 ≤ M ^ 3 / 6 := by nlinarith [sq_nonneg M]
    nlinarith [sq_pos_of_pos hM_pos]
  linarith

end Papers.arxiv_2405_11084
