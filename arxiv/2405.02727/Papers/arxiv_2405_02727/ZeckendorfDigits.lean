module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Barnoff, Curtis Bright, Jeffrey
   Shallit, "Using finite automata to compute the base-$b$ representation of the golden ratio
   and other quadratic irrationals", arXiv:2405.02727 (v1), https://arxiv.org/abs/2405.02727,
   DOI: https://doi.org/10.1007/978-3-031-71112-1_3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2405_02727.Defs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Base-`b` Digit Extraction, Zeckendorf Binary Words, and the Golden-Ratio Shift Identity

This module formalizes the foundational numeration-system and digit-extraction theorems from
Sections 2 and 3 of Aaron Barnoff, Curtis Bright, and Jeffrey Shallit, *"Using finite automata to
compute the base-`b` representation of the golden ratio and other quadratic irrationals"*
(`arXiv:2405.02727v1`), under standard Lean axioms, building on the shared definitions in
`Papers.arxiv_2405_02727.Defs`:

1. **Base-`b` fractional digit extraction and radix series convergence**:
   `D_b(x, n) = ⌊b^{n+1} x⌋ - b ⌊b^n x⌋ ∈ {0, 1, ..., b - 1}`, telescoping partial sums
   `⌊x⌋ + ∑_{k < N} D_b(x, k) / b^{k + 1} = ⌊b^N x⌋ / b^N`, infinite radix series convergence
   `∑_{n ≥ 0} D_b(x, n) / b^{n + 1} = x - ⌊x⌋` for `2 ≤ b`, and golden-ratio specialization.
2. **Most-significant-digit-first Zeckendorf binary words `(n)_F`**:
   MSB-first evaluation `zeckWordEval` and shifted evaluation `zeckWordShiftEval` on `List (Fin 2)`,
   explicit Fibonacci sum and suffix decomposition formulas, canonical word equivalence
   `zeckWordEquiv : ℕ ≃ {w : List (Fin 2) // IsCanonicalZeckWord w}`, right-zero-append shift
   `zeckWordEval (w ++ [0]) = Nat.fibSuccShift (zeckWordEval w)`, and Table 1 verification.
3. **The 5-state Zeckendorf parity automaton, Binet error bounds, and Beatty shift identity**:
   Binet conjugate residual `zeckBinetError w = zeckWordShiftEval w - zeckWordEval w * φ`, its
   recurrence `zeckBinetError (w ++ [a]) = ψ * zeckBinetError w + a * ψ^2`, the 5-state automaton
   `zeckParityDFA` / `zeckParityDFAO`, state-interval bounds, exact floor formula, and the Beatty
   shift identity `⌊n φ⌋₊ = [(n - 1)_F 0]_F + 1` for all `1 ≤ n`.

## Main declarations

* `Papers.arxiv_2405_02727.baseBDigitInt_nonneg`, `Papers.arxiv_2405_02727.baseBDigit_lt`,
  `Papers.arxiv_2405_02727.floor_add_sum_baseBDigit_div`,
  `Papers.arxiv_2405_02727.tendsto_floor_add_sum_baseBDigit_div`,
  `Papers.arxiv_2405_02727.hasSum_baseBDigit_div`,
  `Papers.arxiv_2405_02727.phiDigitDiff_pow`, `Papers.arxiv_2405_02727.phiDigitDiff_lt`
* `Papers.arxiv_2405_02727.zeckWordEval_eq_sum`, `Papers.arxiv_2405_02727.zeckWordEval_append`,
  `Papers.arxiv_2405_02727.zeckWordEval_lt_fib_of_isValidZeckWord`,
  `Papers.arxiv_2405_02727.zeckWordEquiv`,
  `Papers.arxiv_2405_02727.zeckWordEval_append_zero_eq_fibSuccShift`
* `Papers.arxiv_2405_02727.zeckBinetError_append_singleton`,
  `Papers.arxiv_2405_02727.mem_accepts_zeckParityDFA`,
  `Papers.arxiv_2405_02727.zeckBinetError_state_invariant`,
  `Papers.arxiv_2405_02727.floor_zeckWordEval_mul_goldenRatio`,
  `Papers.arxiv_2405_02727.floor_add_one_mul_goldenRatio`,
  `Papers.arxiv_2405_02727.natFloor_mul_goldenRatio`,
  `Papers.arxiv_2405_02727.natFloor_mul_goldenRatio_eq_zeckWordEval_append_zero`

## Source correspondence

* Section 2 (lines 170–175) & Section 3 (`\label{dbi}`, lines 256–272): `baseBDigitInt_nonneg`,
  `baseBDigit_lt`, `floor_add_sum_baseBDigit_div`, `tendsto_floor_add_sum_baseBDigit_div`,
  `hasSum_baseBDigit_div`, `phiDigitDiff_pow`, `phiDigitDiff_lt`
* Section 2.1 (lines 176–196) & Table 1 (`\label{table3}`, lines 198–212): `zeckWordEval_eq_sum`,
  `zeckWordEval_append`, `zeckWordEval_lt_fib_of_isValidZeckWord`, `zeckWordEquiv`,
  `zeckWordEval_append_zero_eq_fibSuccShift`, `zeckWord_43`, `zeckWord_two_pow_zero`..`five`,
  `zeckWord_three_pow_zero`..`five`
* Section 3 (`\label{phi23}`, lines 230–255): `zeckBinetError_append_singleton`,
  `mem_accepts_zeckParityDFA`, `zeckBinetError_bounds`, `floor_zeckWordEval_mul_goldenRatio`,
  `floor_add_one_mul_goldenRatio`, `natFloor_mul_goldenRatio_eq_zeckWordEval_append_zero`,
  `natFloor_eleven_mul_goldenRatio`, `zeckWord_10`, `zeckWordEval_zeckWord_10_append_zero`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_02727

open scoped BigOperators

/-! ### Part 1: Base-`b` digit extraction and radix series convergence -/
/-- For any `1 ≤ b`, the extracted base-`b` digit `baseBDigitInt b x n` is nonnegative. -/
theorem baseBDigitInt_nonneg {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (n : ℕ) :
    0 ≤ baseBDigitInt b x n := by
  have hb_nonneg : (0 : ℝ) ≤ b := (Nat.cast_pos.mpr (by omega)).le
  rw [baseBDigitInt_def, sub_nonneg, Int.le_floor]; push_cast; rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left (Int.floor_le ((b : ℝ) ^ n * x)) hb_nonneg
/-- For any `1 ≤ b`, the extracted base-`b` digit `baseBDigitInt b x n` is `< b`. -/
theorem baseBDigitInt_lt {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (n : ℕ) : baseBDigitInt b x n < b := by
  rw [baseBDigitInt_def, sub_lt_iff_lt_add, Int.floor_lt]; push_cast
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hlt : (b : ℝ) ^ n * x < (⌊(b : ℝ) ^ n * x⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  calc
    (b : ℝ) ^ (n + 1) * x = (b : ℝ) * ((b : ℝ) ^ n * x) := by rw [pow_succ', mul_assoc]
    _ < (b : ℝ) * ((⌊(b : ℝ) ^ n * x⌋ : ℝ) + 1) := mul_lt_mul_of_pos_left hlt hb_pos
    _ = (b : ℝ) + (b : ℝ) * (⌊(b : ℝ) ^ n * x⌋ : ℝ) := by ring
/-- For any `1 ≤ b`, the integer cast of `baseBDigit b x n` equals `baseBDigitInt b x n`. -/
@[simp] theorem coe_baseBDigit {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (n : ℕ) :
    (baseBDigit b x n : ℤ) = baseBDigitInt b x n := by
  rw [baseBDigit_def]; exact Int.toNat_of_nonneg (baseBDigitInt_nonneg hb x n)
/-- For any `1 ≤ b`, `baseBDigit b x n < b`. -/
theorem baseBDigit_lt {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (n : ℕ) : baseBDigit b x n < b := by
  rw [← Int.ofNat_lt, coe_baseBDigit hb]; exact baseBDigitInt_lt hb x n
/-- For `x ≥ 0`, `baseBDigit b x n` equals `⌊b^{n+1} x⌋₊ - b * ⌊b^n x⌋₊`. -/
theorem baseBDigit_eq_natSub {b : ℕ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    baseBDigit b x n = ⌊(b : ℝ) ^ (n + 1) * x⌋₊ - b * ⌊(b : ℝ) ^ n * x⌋₊ := by
  have h1 : 0 ≤ (b : ℝ) ^ (n + 1) * x := mul_nonneg (pow_nonneg (Nat.cast_nonneg b) _) hx
  have h2 : 0 ≤ (b : ℝ) ^ n * x := mul_nonneg (pow_nonneg (Nat.cast_nonneg b) _) hx
  have hf1 : ⌊(b : ℝ) ^ (n + 1) * x⌋ = (⌊(b : ℝ) ^ (n + 1) * x⌋₊ : ℤ) := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h1)]
  have hf2 : ⌊(b : ℝ) ^ n * x⌋ = (⌊(b : ℝ) ^ n * x⌋₊ : ℤ) := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr h2)]
  rw [baseBDigit_def, baseBDigitInt_def, hf1, hf2, ← Int.natCast_mul, Int.toNat_sub]
/-- Shifting `x` by an integer `m : ℤ` leaves `baseBDigitInt b x n` invariant. -/
@[simp] theorem baseBDigitInt_add_int {b : ℕ} (x : ℝ) (m : ℤ) (n : ℕ) :
    baseBDigitInt b (x + m) n = baseBDigitInt b x n := by
  have h1 : (b : ℝ) ^ (n + 1) * (x + m) =
      (b : ℝ) ^ (n + 1) * x + (((b : ℤ) ^ (n + 1) * m : ℤ) : ℝ) := by push_cast; ring
  have h2 : (b : ℝ) ^ n * (x + m) =
      (b : ℝ) ^ n * x + (((b : ℤ) ^ n * m : ℤ) : ℝ) := by push_cast; ring
  rw [baseBDigitInt_def, baseBDigitInt_def, h1, h2, Int.floor_add_intCast, Int.floor_add_intCast]
  ring
/-- Shifting `x` by an integer `m : ℤ` leaves `baseBDigit b x n` invariant. -/
@[simp] theorem baseBDigit_add_int {b : ℕ} (x : ℝ) (m : ℤ) (n : ℕ) :
    baseBDigit b (x + m) n = baseBDigit b x n := by
  rw [baseBDigit_def, baseBDigit_def, baseBDigitInt_add_int]
/-- Shifting `x` by a natural number `m : ℕ` leaves `baseBDigit b x n` invariant. -/
@[simp] theorem baseBDigit_add_nat {b : ℕ} (x : ℝ) (m : ℕ) (n : ℕ) :
    baseBDigit b (x + m) n = baseBDigit b x n := by
  exact_mod_cast baseBDigit_add_int (b := b) x (m : ℤ) n
/-- **Finite telescoping base-`b` partial-sum identity**: `⌊x⌋ + ∑_{k<N} D_b(x,k)/b^{k+1}`. -/
theorem floor_add_sum_baseBDigit_div {b : ℕ} (hb : 1 ≤ b) (x : ℝ) (N : ℕ) :
    (⌊x⌋ : ℝ) + ∑ k ∈ Finset.range N, (baseBDigit b x k : ℝ) / (b : ℝ) ^ (k + 1) =
      (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N := by
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hcoe : (baseBDigit b x N : ℝ) =
        (⌊(b : ℝ) ^ (N + 1) * x⌋ : ℝ) - (b : ℝ) * (⌊(b : ℝ) ^ N * x⌋ : ℝ) := by
      rw [← Int.cast_natCast, coe_baseBDigit hb, baseBDigitInt_def]; push_cast; rfl
    have hpow : (b : ℝ) ^ N ≠ 0 := pow_ne_zero N hb0
    have hpow1 : (b : ℝ) ^ (N + 1) ≠ 0 := pow_ne_zero (N + 1) hb0
    rw [hcoe, pow_succ]; field_simp; ring
/-- **Base-`b` radix expansion convergence** of partial sums to `x` for `2 ≤ b`. -/
theorem tendsto_floor_add_sum_baseBDigit_div {b : ℕ} (hb : 2 ≤ b) (x : ℝ) : Filter.Tendsto
      (fun N ↦ (⌊x⌋ : ℝ) + ∑ k ∈ Finset.range N, (baseBDigit b x k : ℝ) / (b : ℝ) ^ (k + 1))
      Filter.atTop (nhds x) := by
  have hb1 : 1 ≤ b := by omega
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hfun :
      (fun N ↦ (⌊x⌋ : ℝ) + ∑ k ∈ Finset.range N, (baseBDigit b x k : ℝ) / (b : ℝ) ^ (k + 1)) =
        fun N ↦ (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N := by
    ext N; exact floor_add_sum_baseBDigit_div hb1 x N
  rw [hfun]
  have hinv_nonneg : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hinv_lt_one : (b : ℝ)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact_mod_cast hb
  have hpow_zero : Filter.Tendsto (fun N : ℕ ↦ ((b : ℝ)⁻¹) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt_one
  have hlow_tendsto : Filter.Tendsto (fun N : ℕ ↦ x - ((b : ℝ)⁻¹) ^ N) Filter.atTop (nhds x) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tendsto tendsto_const_nhds
    (fun N ↦ ?_) (fun N ↦ ?_)
  · have hBN_pos : 0 < (b : ℝ) ^ N := pow_pos hb_pos N
    have hlt : (b : ℝ) ^ N * x - 1 ≤ (⌊(b : ℝ) ^ N * x⌋ : ℝ) :=
      (Int.sub_one_lt_floor ((b : ℝ) ^ N * x)).le
    calc
      x - ((b : ℝ)⁻¹) ^ N = ((b : ℝ) ^ N * x - 1) / (b : ℝ) ^ N := by
        rw [inv_pow, sub_div, mul_div_cancel_left₀ x hBN_pos.ne', one_div]
      _ ≤ (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N := div_le_div_of_nonneg_right hlt hBN_pos.le
  · have hBN_pos : 0 < (b : ℝ) ^ N := pow_pos hb_pos N
    calc
      (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N ≤ ((b : ℝ) ^ N * x) / (b : ℝ) ^ N :=
        div_le_div_of_nonneg_right (Int.floor_le ((b : ℝ) ^ N * x)) hBN_pos.le
      _ = x := mul_div_cancel_left₀ x hBN_pos.ne'
/-- **Infinite series representation of the fractional part** `x - ⌊x⌋` in base `b ≥ 2`. -/
theorem hasSum_baseBDigit_div {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    HasSum (fun n ↦ (baseBDigit b x n : ℝ) / (b : ℝ) ^ (n + 1)) (x - ⌊x⌋) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h := (tendsto_floor_add_sum_baseBDigit_div hb x).sub
      (tendsto_const_nhds (x := (⌊x⌋ : ℝ)))
    simpa [add_sub_cancel_left] using h
  · intro n; positivity
/-- Substituting `q = b ^ n` into `phiDigitDiff b q` recovers `phiBaseBDigit b n`. -/
theorem phiDigitDiff_pow (b n : ℕ) : phiDigitDiff b (b ^ n) = phiBaseBDigit b n := by
  rw [phiBaseBDigit_def, baseBDigit_eq_natSub Real.goldenRatio_pos.le, phiDigitDiff_def,
    ← pow_succ']
  push_cast; rfl
/-- For every `1 ≤ b` and `q : ℕ`, `phiDigitDiff b q < b`. -/
theorem phiDigitDiff_lt {b : ℕ} (hb : 1 ≤ b) (q : ℕ) : phiDigitDiff b q < b := by
  rw [phiDigitDiff_def]
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hlt : ((b * q : ℕ) : ℝ) * Real.goldenRatio <
      ((b * (⌊(q : ℝ) * Real.goldenRatio⌋₊ + 1) : ℕ) : ℝ) := by
    push_cast; rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (Nat.lt_floor_add_one ((q : ℝ) * Real.goldenRatio)) hb_pos
  have hfloor_lt : ⌊((b * q : ℕ) : ℝ) * Real.goldenRatio⌋₊ <
      b * ⌊(q : ℝ) * Real.goldenRatio⌋₊ + b := by
    rw [← Nat.mul_succ, Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le)]
    exact hlt
  omega

/-! ### Part 2: MSB-first Zeckendorf binary words `(n)_F` and Table 1 -/
private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
/-- The empty word evaluates to `0` under `zeckWordEval`. -/
@[simp, grind =] theorem zeckWordEval_nil : zeckWordEval [] = 0 := rfl
/-- The empty word evaluates to `0` under `zeckWordShiftEval`. -/
@[simp, grind =] theorem zeckWordShiftEval_nil : zeckWordShiftEval [] = 0 := rfl
/-- Appending bit `a` updates `zeckWordEval (w ++ [a])` to `zeckWordShiftEval w + a.val`. -/
@[simp, grind =] theorem zeckWordEval_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    zeckWordEval (w ++ [a]) = zeckWordShiftEval w + a.val := by
  simp [zeckWordEval_def, zeckWordShiftEval_def, zeckWordPair_def, zeckPairStep_def]
/-- Appending bit `a` updates `zeckWordShiftEval (w ++ [a])`. -/
@[simp, grind =] theorem zeckWordShiftEval_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    zeckWordShiftEval (w ++ [a]) = zeckWordEval w + zeckWordShiftEval w + 2 * a.val := by
  simp [zeckWordEval_def, zeckWordShiftEval_def, zeckWordPair_def, zeckPairStep_def]
/-- Prepending a leading `'0'` leaves `zeckWordEval` unchanged. -/
@[simp, grind =] theorem zeckWordEval_cons_zero (w : List (Fin 2)) :
    zeckWordEval (0 :: w) = zeckWordEval w := rfl
/-- Prepending a leading `'0'` leaves `zeckWordShiftEval` unchanged. -/
@[simp, grind =] theorem zeckWordShiftEval_cons_zero (w : List (Fin 2)) :
    zeckWordShiftEval (0 :: w) = zeckWordShiftEval w := rfl
/-- Prepending `k` leading `'0'`s leaves `zeckWordEval` unchanged. -/
@[simp] theorem zeckWordEval_replicate_zero_append (k : ℕ) (w : List (Fin 2)) :
    zeckWordEval (List.replicate k 0 ++ w) = zeckWordEval w := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih
/-- Prepending `k` leading `'0'`s leaves `zeckWordShiftEval` unchanged. -/
@[simp] theorem zeckWordShiftEval_replicate_zero_append (k : ℕ) (w : List (Fin 2)) :
    zeckWordShiftEval (List.replicate k 0 ++ w) = zeckWordShiftEval w := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ] using ih
/-- Appending a trailing `'0'` shifts `zeckWordEval` to `zeckWordShiftEval`. -/
theorem zeckWordEval_append_zero (w : List (Fin 2)) :
    zeckWordEval (w ++ [0]) = zeckWordShiftEval w := by simp
private theorem foldl_zeckPairStep_snd (p : ℕ × ℕ) (w : List (Fin 2)) :
    (w.foldl zeckPairStep p).2 =
      Nat.fib w.length * p.1 + Nat.fib (w.length + 1) * p.2 + zeckWordShiftEval w ∧
    (1 ≤ w.length →
      (w.foldl zeckPairStep p).1 =
        Nat.fib (w.length - 1) * p.1 + Nat.fib w.length * p.2 + zeckWordEval w) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rcases ih with ⟨ih2, ih1⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton]
    by_cases hw : w = []
    · subst hw
      simp [zeckPairStep_def, zeckWordEval_def, zeckWordShiftEval_def, zeckWordPair_def]
    · have hlen : 1 ≤ w.length := List.length_pos_iff.mpr hw
      have ih1' := ih1 hlen
      have hfib1 : Nat.fib (w.length + 1) = Nat.fib (w.length - 1) + Nat.fib w.length := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hlen
        rw [hk, Nat.add_sub_cancel, Nat.fib_add_two]
      have hfib2 : Nat.fib (w.length + 1 + 1) = Nat.fib w.length + Nat.fib (w.length + 1) :=
        Nat.fib_add_two
      refine ⟨by
        rw [zeckPairStep_def]; dsimp only
        rw [ih1', ih2, zeckWordShiftEval_append_singleton, hfib2, hfib1]; ring, fun _ ↦ by
        rw [zeckPairStep_def]; dsimp only
        rw [ih2, zeckWordEval_append_singleton, Nat.add_sub_cancel]; ring⟩
/-- Suffix decomposition formula for `zeckWordEval (w₁ ++ w₂)` when `1 ≤ w₂.length`. -/
theorem zeckWordEval_append (w₁ w₂ : List (Fin 2)) (hw₂ : 1 ≤ w₂.length) :
    zeckWordEval (w₁ ++ w₂) =
      Nat.fib (w₂.length - 1) * zeckWordEval w₁ +
        Nat.fib w₂.length * zeckWordShiftEval w₁ + zeckWordEval w₂ := by
  rw [zeckWordEval_def, zeckWordPair_def, List.foldl_append]
  exact (foldl_zeckPairStep_snd (zeckWordPair w₁) w₂).2 hw₂
/-- Suffix decomposition formula for `zeckWordShiftEval (w₁ ++ w₂)`. -/
theorem zeckWordShiftEval_append (w₁ w₂ : List (Fin 2)) :
    zeckWordShiftEval (w₁ ++ w₂) =
      Nat.fib w₂.length * zeckWordEval w₁ +
        Nat.fib (w₂.length + 1) * zeckWordShiftEval w₁ + zeckWordShiftEval w₂ := by
  rw [zeckWordShiftEval_def, zeckWordPair_def, List.foldl_append]
  exact (foldl_zeckPairStep_snd (zeckWordPair w₁) w₂).1
/-- Head expansion formula for `zeckWordEval (a :: w)`. -/
theorem zeckWordEval_cons (a : Fin 2) (w : List (Fin 2)) :
    zeckWordEval (a :: w) = a.val * Nat.fib (w.length + 2) + zeckWordEval w := by
  cases w with
  | nil => simp [zeckWordEval_def, zeckWordPair_def, zeckPairStep_def]
  | cons b t =>
    have h := zeckWordEval_append [a] (b :: t) (Nat.succ_pos t.length)
    have hfib1 : Nat.fib ((b :: t).length + 1) =
        Nat.fib ((b :: t).length - 1) + Nat.fib (b :: t).length := by simp [Nat.fib_add_two]
    have hfib2 : Nat.fib ((b :: t).length + 2) =
        Nat.fib (b :: t).length + Nat.fib ((b :: t).length + 1) := Nat.fib_add_two
    simp only [List.singleton_append, zeckWordEval_def, zeckWordShiftEval_def, zeckWordPair_def,
      List.foldl, zeckPairStep_def, zero_add] at h ⊢
    rw [h, hfib2, hfib1]; ring
/-- Head expansion formula for `zeckWordShiftEval (a :: w)`. -/
theorem zeckWordShiftEval_cons (a : Fin 2) (w : List (Fin 2)) :
    zeckWordShiftEval (a :: w) = a.val * Nat.fib (w.length + 3) + zeckWordShiftEval w := by
  have h := zeckWordShiftEval_append [a] w
  have hfib2 : Nat.fib (w.length + 2) = Nat.fib w.length + Nat.fib (w.length + 1) :=
    Nat.fib_add_two
  have hfib3 : Nat.fib (w.length + 3) = Nat.fib (w.length + 1) + Nat.fib (w.length + 2) :=
    Nat.fib_add_two
  simp only [List.singleton_append, zeckWordEval_def, zeckWordShiftEval_def, zeckWordPair_def,
    List.foldl, zeckPairStep_def, zero_add] at h ⊢
  rw [h, hfib3, hfib2]; ring
/-- Explicit Fibonacci sum formula `∑_{0 ≤ i < t} w[i] F_{t + 1 - i}` for `zeckWordEval w`. -/
theorem zeckWordEval_eq_sum (w : List (Fin 2)) :
    zeckWordEval w = ∑ i : Fin w.length, (w[i]).val * Nat.fib (w.length + 1 - i.val) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hsum := Fin.sum_univ_succ (fun i : Fin (w.length + 1) ↦
      ((a :: w)[i]).val * Nat.fib (w.length + 2 - i.val))
    rw [zeckWordEval_cons, ih]; simpa using hsum.symm
/-- Explicit shifted Fibonacci sum formula `∑_{0 ≤ i < t} w[i] F_{t + 2 - i}`. -/
theorem zeckWordShiftEval_eq_sum (w : List (Fin 2)) :
    zeckWordShiftEval w = ∑ i : Fin w.length, (w[i]).val * Nat.fib (w.length + 2 - i.val) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have hsum := Fin.sum_univ_succ (fun i : Fin (w.length + 1) ↦
      ((a :: w)[i]).val * Nat.fib (w.length + 3 - i.val))
    rw [zeckWordShiftEval_cons, ih]; simpa using hsum.symm
/-- The empty word is a valid Zeckendorf word. -/
@[simp] theorem isValidZeckWord_nil : IsValidZeckWord [] := List.IsChain.nil
/-- The empty word is a canonical Zeckendorf word. -/
@[simp] theorem isCanonicalZeckWord_nil : IsCanonicalZeckWord [] :=
  ⟨isValidZeckWord_nil, fun h ↦ (h rfl).elim⟩
/-- Any singleton word `[a]` is a valid Zeckendorf word. -/
@[simp] theorem isValidZeckWord_singleton (a : Fin 2) : IsValidZeckWord [a] :=
  List.IsChain.singleton a
/-- Tail of a valid Zeckendorf word `a :: w` is valid. -/
theorem IsValidZeckWord.of_cons {a : Fin 2} {w : List (Fin 2)}
    (hw : IsValidZeckWord (a :: w)) : IsValidZeckWord w := List.IsChain.tail hw
/-- Prepending `'0'` preserves `IsValidZeckWord`. -/
@[simp] theorem isValidZeckWord_cons_zero (w : List (Fin 2)) :
    IsValidZeckWord (0 :: w) ↔ IsValidZeckWord w := by
  cases w with
  | nil => simp
  | cons b t => simp [isValidZeckWord_def]
/-- Characterization of `IsValidZeckWord (1 :: b :: w)`. -/
@[simp] theorem isValidZeckWord_cons_one_cons (b : Fin 2) (w : List (Fin 2)) :
    IsValidZeckWord (1 :: b :: w) ↔ b = 0 ∧ IsValidZeckWord (b :: w) := by
  rw [isValidZeckWord_def, List.isChain_cons_cons, ← isValidZeckWord_def]
  rcases fin2_eq_zero_or_one b with rfl | rfl <;> simp
/-- Every suffix of a valid Zeckendorf word is valid. -/
theorem IsValidZeckWord.suffix {w₁ w₂ : List (Fin 2)} (h : w₁ <:+ w₂)
    (hw : IsValidZeckWord w₂) : IsValidZeckWord w₁ := by
  rcases h with ⟨l, rfl⟩
  induction l with
  | nil => exact hw
  | cons a t ih => exact ih hw.of_cons
private theorem isValidZeckWord_of_append_left {w₁ w₂ : List (Fin 2)}
    (hw : IsValidZeckWord (w₁ ++ w₂)) : IsValidZeckWord w₁ := by
  induction w₁ with
  | nil => exact isValidZeckWord_nil
  | cons a t ih =>
    cases t with
    | nil => exact isValidZeckWord_singleton a
    | cons b t' =>
      change IsValidZeckWord (a :: b :: (t' ++ w₂)) at hw
      rw [isValidZeckWord_def, List.isChain_cons_cons] at hw ⊢; exact ⟨hw.1, ih hw.2⟩
/-- Every prefix of a valid Zeckendorf word is valid. -/
theorem IsValidZeckWord.prefix {w₁ w₂ : List (Fin 2)} (h : w₁ <+: w₂)
    (hw : IsValidZeckWord w₂) : IsValidZeckWord w₁ := by
  rcases h with ⟨l, rfl⟩; exact isValidZeckWord_of_append_left hw
/-- Appending a trailing `'0'` preserves `IsValidZeckWord`. -/
theorem IsValidZeckWord.append_zero {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    IsValidZeckWord (w ++ [0]) := by
  induction w with
  | nil => exact isValidZeckWord_singleton 0
  | cons a t ih =>
    cases t with
    | nil =>
      change IsValidZeckWord [a, 0]
      rw [isValidZeckWord_def, List.isChain_cons_cons]; simp
    | cons b t' =>
      change IsValidZeckWord (a :: b :: (t' ++ [0]))
      rw [isValidZeckWord_def, List.isChain_cons_cons] at hw ⊢; exact ⟨hw.1, ih hw.2⟩
/-- **Sharp Fibonacci upper bound**: every valid Zeckendorf word `w` has `[w]_F < F_{|w|+2}`. -/
theorem zeckWordEval_lt_fib_of_isValidZeckWord :
    ∀ {w : List (Fin 2)}, IsValidZeckWord w → zeckWordEval w < Nat.fib (w.length + 2)
  | [], _ => by decide
  | [a], _ => by rcases fin2_eq_zero_or_one a with rfl | rfl <;> decide
  | a :: b :: t, hw => by
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [zeckWordEval_cons_zero]
      exact (zeckWordEval_lt_fib_of_isValidZeckWord hw.of_cons).trans_le (Nat.fib_mono (by simp))
    · rw [isValidZeckWord_cons_one_cons] at hw; rcases hw with ⟨rfl, hbt⟩
      have iht := zeckWordEval_lt_fib_of_isValidZeckWord hbt.of_cons
      rw [zeckWordEval_cons, zeckWordEval_cons_zero, Fin.val_one, one_mul]
      have hfib : Nat.fib ((1 :: 0 :: t : List (Fin 2)).length + 2) =
          Nat.fib (t.length + 2) + Nat.fib (t.length + 3) := by
        change Nat.fib ((t.length + 2) + 2) = Nat.fib (t.length + 2) + Nat.fib (t.length + 3)
        exact Nat.fib_add_two
      have hlen : (0 :: t : List (Fin 2)).length + 2 = t.length + 3 := rfl
      rw [hfib, hlen]; omega
private def zeckBitsFrom : ℕ → List ℕ → List (Fin 2)
  | 0, _ => []
  | m + 1, l => (if m + 2 ∈ l then 1 else 0) :: zeckBitsFrom m l
private theorem zeckBitsFrom_eq_reverse_map (m : ℕ) (l : List ℕ) : zeckBitsFrom m l =
    (List.range m).reverse.map (fun k ↦ if k + 2 ∈ l then 1 else 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, ← ih, zeckBitsFrom]
@[simp] private theorem length_zeckBitsFrom (m : ℕ) (l : List ℕ) :
    (zeckBitsFrom m l).length = m := by
  rw [zeckBitsFrom_eq_reverse_map, List.length_map, List.length_reverse, List.length_range]
private def wordToZeckList : List (Fin 2) → List ℕ
  | [] => []
  | a :: w => if a = 1 then (w.length + 2) :: wordToZeckList w else wordToZeckList w
private theorem sum_map_fib_wordToZeckList (w : List (Fin 2)) :
    ((wordToZeckList w).map Nat.fib).sum = zeckWordEval w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordToZeckList, zeckWordEval_cons, ← ih]
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp
private theorem sum_map_fib_succ_wordToZeckList (w : List (Fin 2)) :
    ((wordToZeckList w).map (fun k ↦ Nat.fib (k + 1))).sum = zeckWordShiftEval w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordToZeckList, zeckWordShiftEval_cons, ← ih]
    rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp
private theorem mem_wordToZeckList_bounds {w : List (Fin 2)} {k : ℕ}
    (hk : k ∈ wordToZeckList w) : 2 ≤ k ∧ k ≤ w.length + 1 := by
  induction w with
  | nil => simp [wordToZeckList] at hk
  | cons a w ih =>
    rw [wordToZeckList] at hk; split_ifs at hk with ha
    · rcases List.mem_cons.mp hk with rfl | hk'
      · simp
      · have := ih hk'; simp only [List.length_cons]; omega
    · have := ih hk; simp only [List.length_cons]; omega
private theorem isZeckendorfRep_wordToZeckList :
    ∀ {w : List (Fin 2)}, IsValidZeckWord w → (wordToZeckList w).IsZeckendorfRep
  | [], _ => List.IsZeckendorfRep_nil
  | [a], _ => by
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact List.IsZeckendorfRep_nil
    · change List.IsZeckendorfRep [2]; exact List.isZeckendorfRep_singleton_iff.mpr (by decide)
  | a :: b :: t, hw => by
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · change (wordToZeckList (b :: t)).IsZeckendorfRep
      exact isZeckendorfRep_wordToZeckList hw.of_cons
    · rw [isValidZeckWord_cons_one_cons] at hw; rcases hw with ⟨rfl, hbt⟩
      change List.IsZeckendorfRep ((t.length + 3) :: wordToZeckList t)
      rw [List.isZeckendorfRep_cons_iff]
      refine ⟨by omega, ?_, isZeckendorfRep_wordToZeckList hbt.of_cons⟩
      intro c hc; have := mem_wordToZeckList_bounds (List.mem_of_mem_head? hc); omega
private theorem zeckendorf_zeckWordEval {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    (zeckWordEval w).zeckendorf = wordToZeckList w := by
  rw [← sum_map_fib_wordToZeckList w]
  exact Nat.zeckendorf_sum_fib (isZeckendorfRep_wordToZeckList hw)
private theorem zeckBitsFrom_congr {m : ℕ} {l₁ l₂ : List ℕ}
    (h : ∀ k < m, (k + 2 ∈ l₁ ↔ k + 2 ∈ l₂)) : zeckBitsFrom m l₁ = zeckBitsFrom m l₂ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [zeckBitsFrom, h m (Nat.lt_succ_self m),
      ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))]
private theorem zeckBitsFrom_wordToZeckList (w : List (Fin 2)) :
    zeckBitsFrom w.length (wordToZeckList w) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rw [List.length_cons, zeckBitsFrom, wordToZeckList]
    have hnot : t.length + 2 ∉ wordToZeckList t := fun hmem ↦ by
      have := (mem_wordToZeckList_bounds hmem).2; omega
    have htail :
        zeckBitsFrom t.length
          (if a = 1 then (t.length + 2) :: wordToZeckList t else wordToZeckList t) =
        zeckBitsFrom t.length (wordToZeckList t) := by
      refine zeckBitsFrom_congr fun k hk ↦ ?_
      split_ifs with ha
      · simp only [List.mem_cons, or_iff_right_iff_imp]; omega
      · rfl
    rw [htail, ih]; rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [hnot]
private theorem not_mem_succ_of_pairwise_add_two_le {l : List ℕ}
    (hl : l.Pairwise (fun a b ↦ b + 2 ≤ a)) (k : ℕ) (hk1 : k + 1 ∈ l) (hk : k ∈ l) : False := by
  induction l with
  | nil => simp at hk
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp hk1 with rfl | hk1'
    · rcases List.mem_cons.mp hk with h | hk'
      · omega
      · have := hl.1 k hk'; omega
    · rcases List.mem_cons.mp hk with rfl | hk'
      · have := hl.1 (k + 1) hk1'; omega
      · exact ih hl.2 hk1' hk'
private theorem isValidZeckWord_zeckBitsFrom (m : ℕ) {l : List ℕ} (hl : l.IsZeckendorfRep) :
    IsValidZeckWord (zeckBitsFrom m l) := by
  induction m with
  | zero => exact isValidZeckWord_nil
  | succ m ih =>
    cases m with
    | zero => exact isValidZeckWord_singleton _
    | succ m' =>
      change IsValidZeckWord
        ((if m' + 3 ∈ l then 1 else 0) :: (if m' + 2 ∈ l then 1 else 0) :: zeckBitsFrom m' l)
      rw [isValidZeckWord_def, List.isChain_cons_cons]
      refine ⟨?_, ih⟩; rintro ⟨h1, h2⟩
      have hm3 : m' + 3 ∈ l := by by_contra h; simp [h] at h1
      have hm2 : m' + 2 ∈ l := by by_contra h; simp [h] at h2
      exact not_mem_succ_of_pairwise_add_two_le hl.pairwise_add_two_le (m' + 2) hm3 hm2
private theorem wordToZeckList_zeckBitsFrom (m : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· > ·) → (∀ k ∈ l, 2 ≤ k ∧ k ≤ m + 1) →
      wordToZeckList (zeckBitsFrom m l) = l := by
  induction m with
  | zero =>
    intro l _ hbounds
    cases l with
    | nil => rfl
    | cons a t => have := hbounds a List.mem_cons_self; omega
  | succ m ih =>
    intro l hpw hbounds
    cases l with
    | nil =>
      change wordToZeckList (zeckBitsFrom m []) = []
      exact ih List.Pairwise.nil (fun k hk ↦ (List.not_mem_nil hk).elim)
    | cons a t =>
      rw [List.pairwise_cons] at hpw; rcases hpw with ⟨hat, hpwt⟩
      have ha_bounds := hbounds a List.mem_cons_self
      have ht_bounds : ∀ k ∈ t, 2 ≤ k ∧ k ≤ m + 1 := fun k hk ↦ by
        have hk_lt : k < a := hat k hk
        have hk_b := hbounds k (List.mem_cons_of_mem a hk)
        exact ⟨hk_b.1, by omega⟩
      have hm2_not_t : m + 2 ∉ t := fun hmem ↦ by have := (ht_bounds _ hmem).2; omega
      rcases eq_or_lt_of_le ha_bounds.2 with rfl | halt
      · have hcongr : zeckBitsFrom m ((m + 2) :: t) = zeckBitsFrom m t := by
          refine zeckBitsFrom_congr fun k hk ↦ ?_
          simp only [List.mem_cons, or_iff_right_iff_imp]; omega
        rw [zeckBitsFrom]
        simp only [List.mem_cons_self, ↓reduceIte, wordToZeckList, length_zeckBitsFrom, hcongr,
          ih hpwt ht_bounds]
      · have hnotmem : m + 2 ∉ a :: t := by
          simp only [List.mem_cons, not_or]; exact ⟨by omega, hm2_not_t⟩
        have hall : ∀ k ∈ a :: t, 2 ≤ k ∧ k ≤ m + 1 := fun k hk ↦ by
          rcases List.mem_cons.mp hk with rfl | hkt
          · exact ⟨ha_bounds.1, by omega⟩
          · exact ht_bounds k hkt
        rw [zeckBitsFrom]
        simp only [hnotmem, ↓reduceIte, wordToZeckList, show (0 : Fin 2) ≠ 1 by decide]
        exact ih (List.pairwise_cons.mpr ⟨hat, hpwt⟩) hall
private theorem zeckWord_eq_zeckBitsFrom (n : ℕ) :
    zeckWord n = zeckBitsFrom (Nat.greatestFib n - 1) n.zeckendorf :=
  (zeckBitsFrom_eq_reverse_map (Nat.greatestFib n - 1) n.zeckendorf).symm
/-- `zeckWord 0` is the empty word `[]`. -/
@[simp, grind =] theorem zeckWord_zero : zeckWord 0 = [] := rfl
/-- Length of `zeckWord n` is `Nat.greatestFib n - 1`. -/
@[simp] theorem length_zeckWord (n : ℕ) : (zeckWord n).length = Nat.greatestFib n - 1 := by
  rw [zeckWord_def, List.length_map, List.length_reverse, List.length_range]
private theorem wordToZeckList_zeckWord (n : ℕ) : wordToZeckList (zeckWord n) = n.zeckendorf := by
  rw [zeckWord_eq_zeckBitsFrom]
  have hrep := Nat.isZeckendorfRep_zeckendorf n
  refine wordToZeckList_zeckBitsFrom (Nat.greatestFib n - 1) hrep.pairwise_gt fun k hk ↦ ?_
  have hk2 : 2 ≤ k := hrep.two_le_of_mem hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hk
  · have hgf2 : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr hn
    have hkle : k ≤ Nat.greatestFib n := by
      have hpw := hrep.pairwise_gt; rw [Nat.zeckendorf_of_pos hn] at hk hpw
      rcases List.mem_cons.mp hk with rfl | hkt
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hpw).1 k hkt).le
    exact ⟨hk2, by omega⟩
/-- For every `n : ℕ`, `zeckWord n` is a valid Zeckendorf binary word. -/
theorem isValidZeckWord_zeckWord (n : ℕ) : IsValidZeckWord (zeckWord n) := by
  rw [zeckWord_eq_zeckBitsFrom]
  exact isValidZeckWord_zeckBitsFrom _ (Nat.isZeckendorfRep_zeckendorf n)
/-- For every `n : ℕ`, `zeckWord n` is a canonical Zeckendorf binary word. -/
theorem isCanonicalZeckWord_zeckWord (n : ℕ) : IsCanonicalZeckWord (zeckWord n) := by
  refine ⟨isValidZeckWord_zeckWord n, fun hne ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hne rfl).elim
  · have hgf2 : 2 ≤ Nat.greatestFib n := Nat.le_greatestFib.mpr hn
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hgf2
    have hm1 : Nat.greatestFib n - 1 = m + 1 := by omega
    have hmem : m + 2 ∈ n.zeckendorf := by
      rw [Nat.zeckendorf_of_pos hn, ← hm]; exact List.mem_cons_self
    have hzw : zeckWord n = 1 :: zeckBitsFrom m n.zeckendorf := by
      rw [zeckWord_eq_zeckBitsFrom, hm1, zeckBitsFrom]; simp [hmem]
    simp [hzw]
/-- Evaluating `zeckWord n` via `zeckWordEval` recovers `n`. -/
@[simp, grind =] theorem zeckWordEval_zeckWord (n : ℕ) : zeckWordEval (zeckWord n) = n := by
  rw [← sum_map_fib_wordToZeckList, wordToZeckList_zeckWord, Nat.sum_zeckendorf_fib]
/-- Every canonical Zeckendorf word `w` equals `zeckWord (zeckWordEval w)`. -/
theorem eq_zeckWord_of_isCanonicalZeckWord {w : List (Fin 2)} (hw : IsCanonicalZeckWord w) :
    w = zeckWord (zeckWordEval w) := by
  rcases w with _ | ⟨a, t⟩
  · simp
  · have ha : a = 1 := hw.2 (List.cons_ne_nil a t); subst ha
    have hzeck : (zeckWordEval (1 :: t)).zeckendorf = (t.length + 2) :: wordToZeckList t := by
      rw [zeckendorf_zeckWordEval hw.1, wordToZeckList]; simp
    have hpos : 0 < zeckWordEval (1 :: t) := by
      rw [zeckWordEval_cons, Fin.val_one, one_mul]
      have : 0 < Nat.fib (t.length + 2) := Nat.fib_pos.mpr (by omega)
      omega
    have hgf : Nat.greatestFib (zeckWordEval (1 :: t)) = t.length + 2 := by
      rw [Nat.zeckendorf_of_pos hpos] at hzeck; exact (List.cons.inj hzeck).1
    rw [zeckWord_eq_zeckBitsFrom, hgf,
      show t.length + 2 - 1 = (1 :: t : List (Fin 2)).length by simp,
      zeckendorf_zeckWordEval hw.1, zeckBitsFrom_wordToZeckList]
/-- **Canonical Zeckendorf Word Equivalence** `ℕ ≃ {w : List (Fin 2) // IsCanonicalZeckWord w}`. -/
def zeckWordEquiv : ℕ ≃ {w : List (Fin 2) // IsCanonicalZeckWord w} where
  toFun n := ⟨zeckWord n, isCanonicalZeckWord_zeckWord n⟩
  invFun w := zeckWordEval w.1
  left_inv := zeckWordEval_zeckWord
  right_inv w := Subtype.ext (eq_zeckWord_of_isCanonicalZeckWord w.2).symm
/-- Applying `zeckWordEquiv` returns `zeckWord n`. -/
@[simp] theorem coe_zeckWordEquiv_apply (n : ℕ) :
    (zeckWordEquiv n : List (Fin 2)) = zeckWord n := by rfl
/-- Applying `zeckWordEquiv.symm` evaluates the word via `zeckWordEval`. -/
@[simp] theorem zeckWordEquiv_symm_apply (w : {w : List (Fin 2) // IsCanonicalZeckWord w}) :
    zeckWordEquiv.symm w = zeckWordEval w.1 := by rfl
/-- On any valid Zeckendorf word `w`, `zeckWordShiftEval w = Nat.fibSuccShift (zeckWordEval w)`. -/
theorem zeckWordShiftEval_eq_fibSuccShift {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    zeckWordShiftEval w = Nat.fibSuccShift (zeckWordEval w) := by
  rw [Nat.fibSuccShift_def, zeckendorf_zeckWordEval hw, sum_map_fib_succ_wordToZeckList]
/-- On any valid Zeckendorf word `w`, `zeckWordEval (w ++ [0]) = Nat.fibSuccShift [w]_F`. -/
theorem zeckWordEval_append_zero_eq_fibSuccShift {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    zeckWordEval (w ++ [0]) = Nat.fibSuccShift (zeckWordEval w) := by
  rw [zeckWordEval_append_zero, zeckWordShiftEval_eq_fibSuccShift hw]
private theorem zeckWord_of_can {n : ℕ} {w : List (Fin 2)}
    (h1 : w.IsChain (fun a b ↦ ¬(a = 1 ∧ b = 1)) := by decide)
    (h2 : ∀ h : w ≠ [], w.head h = 1 := by decide)
    (h3 : zeckWordEval w = n := by decide) : zeckWord n = w := by
  rw [← h3, ← eq_zeckWord_of_isCanonicalZeckWord ⟨h1, h2⟩]
/-- Verification of the Section 2.1 example `(43)_F = 10010001` (`43 = F_9 + F_6 + F_2`). -/
theorem zeckWord_43 : zeckWord 43 = [1, 0, 0, 1, 0, 0, 0, 1] := zeckWord_of_can
/-- Table 1 (`i = 0`, `2^0 = 1`): `(2^0)_F = 1`. -/
theorem zeckWord_two_pow_zero : zeckWord (2 ^ 0) = [1] := zeckWord_of_can
/-- Table 1 (`i = 1`, `2^1 = 2`): `(2^1)_F = 10`. -/
theorem zeckWord_two_pow_one : zeckWord (2 ^ 1) = [1, 0] := zeckWord_of_can
/-- Table 1 (`i = 2`, `2^2 = 4`): `(2^2)_F = 101`. -/
theorem zeckWord_two_pow_two : zeckWord (2 ^ 2) = [1, 0, 1] := zeckWord_of_can
/-- Table 1 (`i = 3`, `2^3 = 8`): `(2^3)_F = 10000`. -/
theorem zeckWord_two_pow_three : zeckWord (2 ^ 3) = [1, 0, 0, 0, 0] := zeckWord_of_can
/-- Table 1 (`i = 4`, `2^4 = 16`): `(2^4)_F = 100100`. -/
theorem zeckWord_two_pow_four : zeckWord (2 ^ 4) = [1, 0, 0, 1, 0, 0] := zeckWord_of_can
/-- Table 1 (`i = 5`, `2^5 = 32`): `(2^5)_F = 1010100`. -/
theorem zeckWord_two_pow_five : zeckWord (2 ^ 5) = [1, 0, 1, 0, 1, 0, 0] := zeckWord_of_can
/-- Table 1 (`i = 0`, `3^0 = 1`): `(3^0)_F = 1`. -/
theorem zeckWord_three_pow_zero : zeckWord (3 ^ 0) = [1] := zeckWord_of_can
/-- Table 1 (`i = 1`, `3^1 = 3`): `(3^1)_F = 100`. -/
theorem zeckWord_three_pow_one : zeckWord (3 ^ 1) = [1, 0, 0] := zeckWord_of_can
/-- Table 1 (`i = 2`, `3^2 = 9`): `(3^2)_F = 10001`. -/
theorem zeckWord_three_pow_two : zeckWord (3 ^ 2) = [1, 0, 0, 0, 1] := zeckWord_of_can
/-- Table 1 (`i = 3`, `3^3 = 27`): `(3^3)_F = 1001001`. -/
theorem zeckWord_three_pow_three : zeckWord (3 ^ 3) = [1, 0, 0, 1, 0, 0, 1] := zeckWord_of_can
/-- Table 1 (`i = 4`, `3^4 = 81`): `(3^4)_F = 101001000`. -/
theorem zeckWord_three_pow_four : zeckWord (3 ^ 4) = [1, 0, 1, 0, 0, 1, 0, 0, 0] := zeckWord_of_can
/-- Table 1 (`i = 5`, `3^5 = 243`): `(3^5)_F = 100000010010`. -/
theorem zeckWord_three_pow_five : zeckWord (3 ^ 5) = [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0] :=
  zeckWord_of_can

/-! ### Part 3: The 5-state `zeckParityDFA`, Binet error invariant, and Beatty shift identity -/
/-- The empty word has Binet residual `0`. -/
@[simp, grind =] theorem zeckBinetError_nil : zeckBinetError [] = 0 := by
  simp [zeckBinetError_def]
/-- **One-step Binet residual recurrence**: `zeckBinetError (w ++ [a]) = ψ * e + a * ψ^2`. -/
theorem zeckBinetError_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    zeckBinetError (w ++ [a]) =
      Real.goldenConj * zeckBinetError w + (a.val : ℝ) * Real.goldenConj ^ 2 := by
  rw [zeckBinetError_def, zeckBinetError_def, zeckWordEval_append_singleton,
    zeckWordShiftEval_append_singleton]; push_cast
  have hφ : Real.goldenRatio = 1 - Real.goldenConj := by linarith [Real.goldenRatio_add_goldenConj]
  have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  rw [hφ]
  calc
    (zeckWordEval w : ℝ) + (zeckWordShiftEval w : ℝ) + 2 * (a.val : ℝ) -
        ((zeckWordShiftEval w : ℝ) + (a.val : ℝ)) * (1 - Real.goldenConj)
      = (zeckWordEval w : ℝ) * (Real.goldenConj + 1 - Real.goldenConj) +
          Real.goldenConj * (zeckWordShiftEval w : ℝ) +
          (a.val : ℝ) * (Real.goldenConj + 1) := by ring
    _ = (zeckWordEval w : ℝ) * (Real.goldenConj ^ 2 - Real.goldenConj) +
          Real.goldenConj * (zeckWordShiftEval w : ℝ) +
          (a.val : ℝ) * Real.goldenConj ^ 2 := by rw [← hsq]
    _ = Real.goldenConj *
          ((zeckWordShiftEval w : ℝ) - (zeckWordEval w : ℝ) * (1 - Real.goldenConj)) +
          (a.val : ℝ) * Real.goldenConj ^ 2 := by ring
/-- `zeckParityEval [] = .zero`. -/
@[simp, grind =] theorem zeckParityEval_nil : zeckParityEval [] = .zero := rfl
/-- Appending a single bit steps `zeckParityEval` via `zeckParityStep`. -/
@[simp, grind =] theorem zeckParityEval_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    zeckParityEval (w ++ [a]) = zeckParityStep (zeckParityEval w) a := List.foldl_append
/-- Running `zeckParityDFA.eval` agrees with `zeckParityEval`. -/
@[simp] theorem zeckParityDFA_eval (w : List (Fin 2)) :
    zeckParityDFA.eval w = zeckParityEval w := rfl
/-- Running `zeckParityDFAO.eval` agrees with `zeckParityEval`. -/
@[simp] theorem zeckParityDFAO_eval (w : List (Fin 2)) :
    zeckParityDFAO.eval w = zeckParityEval w := by
  induction w using List.reverseRecOn with
  | nil => rw [TauCeti.DFAO.eval_nil]; rfl
  | append_singleton w a ih =>
    rw [TauCeti.DFAO.eval_append_singleton, ih, zeckParityEval_append_singleton]; rfl
/-- Output of `zeckParityDFAO` on `w` is `zeckParityOffset (zeckParityEval w)`. -/
theorem zeckParityDFAO_output_eval (w : List (Fin 2)) :
    zeckParityDFAO.output (zeckParityDFAO.eval w) = zeckParityOffset (zeckParityEval w) := by
  rw [zeckParityDFAO_eval]; rfl
private theorem foldl_zeckParityStep_dead (w : List (Fin 2)) :
    w.foldl zeckParityStep .dead = .dead := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih
private theorem foldl_zeckParityStep_zero_eq_after_zero (s : ZeckParityState)
    (hs : s = .zero ∨ s = .oddZero ∨ s = .evenZero) (w : List (Fin 2)) :
    w.foldl zeckParityStep s ≠ .dead ↔ w.foldl zeckParityStep .zero ≠ .dead := by
  induction w generalizing s with
  | nil => rcases hs with rfl | rfl | rfl <;> simp
  | cons a t ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rcases hs with rfl | rfl | rfl
      · rfl
      · exact ih .evenZero (Or.inr (Or.inr rfl))
      · exact ih .oddZero (Or.inr (Or.inl rfl))
    · rcases hs with rfl | rfl | rfl <;> rfl
/-- A binary word `w` is a valid Zeckendorf word if and only if `zeckParityEval w ≠ .dead`. -/
theorem isValidZeckWord_iff_zeckParityEval_ne_dead (w : List (Fin 2)) :
    IsValidZeckWord w ↔ zeckParityEval w ≠ .dead := by
  induction w with
  | nil => simp [zeckParityEval_def]
  | cons a t ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rw [isValidZeckWord_cons_zero, ih]; rfl
    · cases t with
      | nil =>
        simp only [isValidZeckWord_singleton, true_iff]
        decide
      | cons b t' =>
        rw [isValidZeckWord_cons_one_cons]
        rcases fin2_eq_zero_or_one b with rfl | rfl
        · simp only [true_and]; rw [ih]
          change t'.foldl zeckParityStep .zero ≠ .dead ↔ t'.foldl zeckParityStep .oddZero ≠ .dead
          exact (foldl_zeckParityStep_zero_eq_after_zero .oddZero (Or.inr (Or.inl rfl)) t').symm
        · have hdead : zeckParityEval (1 :: 1 :: t') = .dead := foldl_zeckParityStep_dead t'
          simp [hdead]
/-- `zeckParityDFA` accepts `w` if and only if `IsValidZeckWord w`. -/
@[simp] theorem mem_accepts_zeckParityDFA (w : List (Fin 2)) :
    w ∈ zeckParityDFA.accepts ↔ IsValidZeckWord w :=
  (isValidZeckWord_iff_zeckParityEval_ne_dead w).symm
private theorem goldenConj_sq_pos : 0 < Real.goldenConj ^ 2 :=
  sq_pos_of_ne_zero Real.goldenConj_ne_zero
private theorem goldenConj_sq_lt_neg_goldenConj : Real.goldenConj ^ 2 < -Real.goldenConj := by
  nlinarith [Real.goldenConj_neg, Real.neg_one_lt_goldenConj]
private theorem goldenConj_sq_sub_cubed :
    Real.goldenConj ^ 2 - Real.goldenConj ^ 3 = -Real.goldenConj := by
  have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq; nlinarith
private theorem goldenConj_fourth_lt_sq : Real.goldenConj ^ 4 < Real.goldenConj ^ 2 := by
  have : Real.goldenConj ^ 2 < 1 := by
    nlinarith [Real.goldenConj_neg, Real.neg_one_lt_goldenConj]
  nlinarith [goldenConj_sq_pos]
private def zeckStateInvariant (w : List (Fin 2)) : Prop :=
  match zeckParityEval w with
  | .zero => zeckBinetError w = 0 ∧ zeckWordEval w = 0 ∧ zeckWordShiftEval w = 0
  | .one => 0 < zeckBinetError w ∧ zeckBinetError w < -Real.goldenConj
  | .oddZero => -Real.goldenConj ^ 2 < zeckBinetError w ∧ zeckBinetError w < 0
  | .evenZero => 0 < zeckBinetError w ∧ zeckBinetError w < -Real.goldenConj ^ 3
  | .dead => True
private theorem zeckStateInvariant_holds (w : List (Fin 2)) : zeckStateInvariant w := by
  induction w using List.reverseRecOn with
  | nil => simp [zeckStateInvariant]
  | append_singleton w a ih =>
    unfold zeckStateInvariant at ih ⊢
    have hstep := zeckBinetError_append_singleton w a
    have hψ_neg : Real.goldenConj < 0 := Real.goldenConj_neg
    have hψ2_pos : 0 < Real.goldenConj ^ 2 := goldenConj_sq_pos
    have hψ2_lt : Real.goldenConj ^ 2 < -Real.goldenConj := goldenConj_sq_lt_neg_goldenConj
    have hψ_id : Real.goldenConj ^ 2 - Real.goldenConj ^ 3 = -Real.goldenConj :=
      goldenConj_sq_sub_cubed
    have hψ4_lt : Real.goldenConj ^ 4 < Real.goldenConj ^ 2 := goldenConj_fourth_lt_sq
    rw [zeckParityEval_append_singleton]
    cases hstate : zeckParityEval w with
    | zero =>
      rw [hstate] at ih; rcases ih with ⟨he0, hw1, hw2⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · change zeckBinetError (w ++ [0]) = 0 ∧ zeckWordEval (w ++ [0]) = 0 ∧
          zeckWordShiftEval (w ++ [0]) = 0
        rw [hstep, zeckWordEval_append_singleton, zeckWordShiftEval_append_singleton,
          he0, hw1, hw2]; simp
      · change 0 < zeckBinetError (w ++ [1]) ∧ zeckBinetError (w ++ [1]) < -Real.goldenConj
        rw [hstep, he0, Fin.val_one, Nat.cast_one, mul_zero, zero_add, one_mul]
        exact ⟨hψ2_pos, hψ2_lt⟩
    | one =>
      rw [hstate] at ih; rcases ih with ⟨he_pos, he_lt⟩
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · change -Real.goldenConj ^ 2 < zeckBinetError (w ++ [0]) ∧ zeckBinetError (w ++ [0]) < 0
        rw [hstep, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]; constructor <;> nlinarith
      · trivial
    | oddZero =>
      rw [hstate] at ih; rcases ih with ⟨he_gt, he_neg⟩
      have : Real.goldenConj * (-Real.goldenConj ^ 2) = -Real.goldenConj ^ 3 := by ring
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · change 0 < zeckBinetError (w ++ [0]) ∧ zeckBinetError (w ++ [0]) < -Real.goldenConj ^ 3
        rw [hstep, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        constructor <;> nlinarith
      · change 0 < zeckBinetError (w ++ [1]) ∧ zeckBinetError (w ++ [1]) < -Real.goldenConj
        rw [hstep, Fin.val_one, Nat.cast_one, one_mul]
        constructor <;> nlinarith
    | evenZero =>
      rw [hstate] at ih; rcases ih with ⟨he_pos, he_lt⟩
      have : Real.goldenConj * (-Real.goldenConj ^ 3) = -Real.goldenConj ^ 4 := by ring
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · change -Real.goldenConj ^ 2 < zeckBinetError (w ++ [0]) ∧ zeckBinetError (w ++ [0]) < 0
        rw [hstep, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
        constructor <;> nlinarith
      · change 0 < zeckBinetError (w ++ [1]) ∧ zeckBinetError (w ++ [1]) < -Real.goldenConj
        rw [hstep, Fin.val_one, Nat.cast_one, one_mul]
        constructor <;> nlinarith
    | dead => rcases fin2_eq_zero_or_one a with rfl | rfl <;> trivial
/-- **Exact Binet Error State-Interval Invariant.** For every binary word `w : List (Fin 2)`:
* If `zeckParityEval w = .zero`, then `zeckBinetError w = 0`, `zeckWordEval w = 0`, and
  `zeckWordShiftEval w = 0`.
* If `zeckParityEval w = .one`, then `0 < zeckBinetError w < -ψ`.
* If `zeckParityEval w = .oddZero`, then `-ψ^2 < zeckBinetError w < 0`.
* If `zeckParityEval w = .evenZero`, then `0 < zeckBinetError w < -ψ^3`. -/
theorem zeckBinetError_state_invariant (w : List (Fin 2)) :
    (zeckParityEval w = .zero →
      zeckBinetError w = 0 ∧ zeckWordEval w = 0 ∧ zeckWordShiftEval w = 0) ∧
    (zeckParityEval w = .one →
      0 < zeckBinetError w ∧ zeckBinetError w < -Real.goldenConj) ∧
    (zeckParityEval w = .oddZero →
      -Real.goldenConj ^ 2 < zeckBinetError w ∧ zeckBinetError w < 0) ∧
    (zeckParityEval w = .evenZero →
      0 < zeckBinetError w ∧ zeckBinetError w < -Real.goldenConj ^ 3) := by
  have h := zeckStateInvariant_holds w; unfold zeckStateInvariant at h
  refine ⟨fun hs ↦ by rwa [hs] at h, fun hs ↦ by rwa [hs] at h,
    fun hs ↦ by rwa [hs] at h, fun hs ↦ by rwa [hs] at h⟩
private theorem zeckBinetError_offset_bounds {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    ((zeckParityOffset (zeckParityEval w) : ℝ) - 1 < zeckBinetError w ∧
      zeckBinetError w ≤ (zeckParityOffset (zeckParityEval w) : ℝ)) ∧
    (Real.goldenRatio - 2 < zeckBinetError w ∧ zeckBinetError w < Real.goldenRatio - 1) := by
  have hne : zeckParityEval w ≠ .dead := (isValidZeckWord_iff_zeckParityEval_ne_dead w).mp hw
  rcases zeckBinetError_state_invariant w with ⟨hz, ho, hod, hev⟩
  have hsum : Real.goldenRatio + Real.goldenConj = 1 := Real.goldenRatio_add_goldenConj
  have hsq : Real.goldenConj ^ 2 = Real.goldenConj + 1 := Real.goldenConj_sq
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_lt : Real.goldenRatio < 2 := Real.goldenRatio_lt_two
  have hψ3_lt : -Real.goldenConj ^ 3 < -Real.goldenConj := by
    have := goldenConj_sq_pos; have := goldenConj_sq_sub_cubed; linarith
  cases hs : zeckParityEval w with
  | zero =>
    have he0 := (hz hs).1
    have hoff : zeckParityOffset .zero = 0 := rfl
    rw [hoff]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | one =>
    rcases ho hs with ⟨h1, h2⟩
    have hoff : zeckParityOffset .one = 1 := rfl
    rw [hoff]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | oddZero =>
    rcases hod hs with ⟨h1, h2⟩
    have hoff : zeckParityOffset .oddZero = 0 := rfl
    rw [hoff]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | evenZero =>
    rcases hev hs with ⟨h1, h2⟩
    have hoff : zeckParityOffset .evenZero = 1 := rfl
    rw [hoff]; push_cast
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  | dead => exact (hne hs).elim
/-- On every valid Zeckendorf word `w`, `φ - 2 < zeckBinetError w < φ - 1`. -/
theorem zeckBinetError_bounds {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    Real.goldenRatio - 2 < zeckBinetError w ∧ zeckBinetError w < Real.goldenRatio - 1 :=
  (zeckBinetError_offset_bounds hw).2
/-- On every valid Zeckendorf binary word `w`, `|zeckBinetError w| < 1`. -/
theorem abs_zeckBinetError_lt_one {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    |zeckBinetError w| < 1 := by
  rcases zeckBinetError_bounds hw with ⟨h1, h2⟩
  rw [abs_lt]; constructor <;> linarith [Real.one_lt_goldenRatio, Real.goldenRatio_lt_two]
/-- **Exact floor formula** `⌊[w]_F φ⌋ = [w 0]_F - zeckParityOffset (zeckParityEval w)`. -/
theorem floor_zeckWordEval_mul_goldenRatio {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋ =
      (zeckWordShiftEval w : ℤ) - (zeckParityOffset (zeckParityEval w) : ℤ) := by
  rcases (zeckBinetError_offset_bounds hw).1 with ⟨h1, h2⟩
  rw [zeckBinetError_def] at h1 h2
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
/-- Natural-number floor formula `⌊[w]_F φ⌋₊ = [w 0]_F - zeckParityOffset (zeckParityEval w)`. -/
theorem natFloor_zeckWordEval_mul_goldenRatio {w : List (Fin 2)} (hw : IsValidZeckWord w) :
    ⌊(zeckWordEval w : ℝ) * Real.goldenRatio⌋₊ =
      zeckWordShiftEval w - zeckParityOffset (zeckParityEval w) := by
  rw [← Int.floor_toNat, floor_zeckWordEval_mul_goldenRatio hw, Int.toNat_sub]
/-- **Golden-Ratio Beatty Shift Identity (`ℤ` form)**: `⌊(m + 1) φ⌋ = Nat.fibSuccShift m + 1`. -/
theorem floor_add_one_mul_goldenRatio (m : ℕ) :
    ⌊((m + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ = (Nat.fibSuccShift m : ℤ) + 1 := by
  have hbounds := zeckBinetError_bounds (isValidZeckWord_zeckWord m)
  rw [zeckBinetError_def, zeckWordEval_zeckWord,
    zeckWordShiftEval_eq_fibSuccShift (isValidZeckWord_zeckWord m),
    zeckWordEval_zeckWord] at hbounds
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
/-- **Golden-Ratio Beatty Shift Identity (`ℕ` form)**: `⌊n φ⌋₊ = Nat.fibSuccShift (n - 1) + 1`. -/
theorem natFloor_mul_goldenRatio {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * Real.goldenRatio⌋₊ = Nat.fibSuccShift (n - 1) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := congrArg Int.toNat (floor_add_one_mul_goldenRatio m)
  rw [Int.floor_toNat] at h; simpa using h
/-- **Golden-Ratio Beatty Shift Identity (Zeckendorf word form)**:
`⌊n φ⌋₊ = [(n - 1)_F 0]_F + 1`. -/
theorem natFloor_mul_goldenRatio_eq_zeckWordEval_append_zero {n : ℕ} (hn : 1 ≤ n) :
    ⌊(n : ℝ) * Real.goldenRatio⌋₊ = zeckWordEval (zeckWord (n - 1) ++ [0]) + 1 := by
  rw [natFloor_mul_goldenRatio hn,
    zeckWordEval_append_zero_eq_fibSuccShift (isValidZeckWord_zeckWord (n - 1)),
    zeckWordEval_zeckWord]
/-- Verification of the Section 3 example `(10)_F = 10010`. -/
theorem zeckWord_10 : zeckWord 10 = [1, 0, 0, 1, 0] := zeckWord_of_can
/-- Verification of the Section 3 example `[(10)_F 0]_F = [100100]_F = 16`. -/
theorem zeckWordEval_zeckWord_10_append_zero : zeckWordEval (zeckWord 10 ++ [0]) = 16 := by
  rw [zeckWord_10]; decide
/-- Verification of the Section 3 example `⌊11 φ⌋₊ = 17`. -/
theorem natFloor_eleven_mul_goldenRatio : ⌊(11 : ℝ) * Real.goldenRatio⌋₊ = 17 := by
  have h := natFloor_mul_goldenRatio_eq_zeckWordEval_append_zero (n := 11) (by decide)
  rw [show (11 : ℕ) - 1 = 10 from rfl, zeckWordEval_zeckWord_10_append_zero] at h
  exact_mod_cast h

end Papers.arxiv_2405_02727
