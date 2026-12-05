module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CAMP Binary Precision Rounding and Distinct-Value Bound

This module formalizes the Matias–Sahinalp–Vitter binary precision rounding scheme used by CAMP
(`main.tex`, Section 2, lines 399–443 and 455–464,
`arXiv:2411.01246`) together with Table 1, Proposition 2 (the upper bound on distinct rounded
values), the `(1 + 2^{-p+1})` multiplicative approximation inequality used in Proposition 3, and
counterexamples showing that Proposition 2 requires the hypothesis `p ≤ ⌈log₂(U + 1)⌉`.

## Main definitions

* `Papers.arxiv_2411_01246.bitLength`: 1-based position of the highest non-zero bit of a natural
  number (`0` for `0`, `Nat.log 2 x + 1` for `x > 0`).
* `Papers.arxiv_2411_01246.campRound`: rounds `x : ℕ` to binary precision `p` by zeroing out the
  `bitLength x - p` lowest bits (leaving `x` unchanged when `bitLength x ≤ p`).

## Main results

* `Papers.arxiv_2411_01246.testBit_campRound`: exact bitwise characterization of `campRound`.
* `Papers.arxiv_2411_01246.campRound_idem`: idempotence of `campRound` for `1 ≤ p`.
* `Papers.arxiv_2411_01246.campRound_approx`: `campRound p x ≤ x ≤ (1 + 2^(-p+1)) * campRound p x`
  for `1 ≤ p` (`main.tex:456-463`).
* `Papers.arxiv_2411_01246.distinct_rounded_values_le_nat` and
  `Papers.arxiv_2411_01246.distinct_rounded_values_le_real`: Proposition 2 (`main.tex:433-438`)
  under `p ≤ ⌈log₂(U + 1)⌉`.
* `Papers.arxiv_2411_01246.distinct_rounded_values_tight`: refined upper bound
  `(2 ^ p - 1) + (Nat.clog 2 (U + 1) - p) * 2 ^ (p - 1)` for `1 ≤ p ≤ Nat.clog 2 (U + 1)`.
* `Papers.arxiv_2411_01246.prop2_counterexample_U3_p3` and
  `Papers.arxiv_2411_01246.prop2_counterexample_U1_p4`: counterexamples to Proposition 2 when
  `p > ⌈log₂(U + 1)⌉`.
-/

public section

namespace Papers.arxiv_2411_01246

/-! ### Bit length and binary rounding -/

/-- The 1-based bit-length of a natural number `x` (`0` for `0`, and `Nat.log 2 x + 1` for `x > 0`),
matching the 1-based bit numbering of `main.tex:400-441`. -/
@[expose]
def bitLength (x : ℕ) : ℕ :=
  if x = 0 then 0 else Nat.log 2 x + 1

/-- Round `x : ℕ` to binary precision `p : ℕ` by zeroing out the `bitLength x - p` lowest bits.
When `bitLength x ≤ p`, `bitLength x - p = 0` so `x` is left unchanged (`main.tex:400-403`). -/
@[expose]
def campRound (p x : ℕ) : ℕ :=
  let s := bitLength x - p
  (x / 2 ^ s) * 2 ^ s

@[simp]
theorem bitLength_zero : bitLength 0 = 0 := rfl

theorem bitLength_of_pos {x : ℕ} (hx : 0 < x) : bitLength x = Nat.log 2 x + 1 := by
  simp only [bitLength, Nat.ne_of_gt hx, ↓reduceIte]

theorem bitLength_pos {x : ℕ} (hx : 0 < x) : 0 < bitLength x := by
  rw [bitLength_of_pos hx]
  exact Nat.succ_pos _

/-- For `x > 0`, `2 ^ (bitLength x - 1) ≤ x`. -/
theorem pow_pred_bitLength_le {x : ℕ} (hx : 0 < x) : 2 ^ (bitLength x - 1) ≤ x := by
  rw [bitLength_of_pos hx, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)

/-- Every natural number `x` is strictly smaller than `2 ^ bitLength x`. -/
theorem lt_pow_bitLength (x : ℕ) : x < 2 ^ bitLength x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [bitLength_zero, pow_zero, Nat.zero_lt_one]
  · rw [bitLength_of_pos hx]
    exact Nat.lt_pow_succ_log_self (by decide) x

/-- `bitLength` is monotone. -/
@[gcongr]
theorem bitLength_mono {x y : ℕ} (hxy : x ≤ y) : bitLength x ≤ bitLength y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [bitLength_zero, Nat.zero_le]
  · have hy : 0 < y := lt_of_lt_of_le hx hxy
    rw [bitLength_of_pos hx, bitLength_of_pos hy]
    exact Nat.add_le_add_right (Nat.log_mono_right hxy) 1

/-- For any `x : ℕ`, `bitLength x = Nat.clog 2 (x + 1)`. -/
theorem bitLength_eq_clog_add_one (x : ℕ) : bitLength x = Nat.clog 2 (x + 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [bitLength_zero, Nat.zero_add, Nat.clog_one_right]
  · rw [bitLength_of_pos hx]
    apply le_antisymm
    · rw [Nat.add_one_le_iff]
      exact (Nat.lt_clog_iff_pow_lt (by decide)).2
        (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)))
    · exact (Nat.clog_le_iff_le_pow (by decide)).2
        (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) x))

/-- Exact identity between `Nat.clog 2 (U + 1)` and `⌈Real.logb 2 (U + 1)⌉` (`main.tex:436`). -/
theorem natClog_add_one_eq_ceil_logb (U : ℕ) :
    (Nat.clog 2 (U + 1) : ℤ) = ⌈Real.logb 2 (U + 1 : ℝ)⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have h1 : (0 : ℝ) < (U + 1 : ℝ) := by positivity
  have hbase : (1 : ℝ) < 2 := by norm_num
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · simp only [Nat.zero_add, Nat.clog_one_right, Nat.cast_zero]
    norm_num
  · have hclog_pos : 0 < Nat.clog 2 (U + 1) := by
      rw [← bitLength_eq_clog_add_one]
      exact bitLength_pos hU
    have hlo : 2 ^ (Nat.clog 2 (U + 1) - 1) < U + 1 := by
      rw [← bitLength_eq_clog_add_one]
      exact Nat.lt_succ_of_le (pow_pred_bitLength_le hU)
    have hhi : U + 1 ≤ 2 ^ Nat.clog 2 (U + 1) :=
      Nat.le_pow_clog (by decide) (U + 1)
    constructor
    · have hlo' : (2 : ℝ) ^ ((Nat.clog 2 (U + 1) : ℤ) - 1 : ℝ) < (U + 1 : ℝ) := by
        have hcast : ((Nat.clog 2 (U + 1) : ℤ) - 1 : ℝ) = ((Nat.clog 2 (U + 1) - 1 : ℕ) : ℝ) := by
          push_cast [hclog_pos]
          ring
        rw [hcast, Real.rpow_natCast]
        exact_mod_cast hlo
      rw [Real.lt_logb_iff_rpow_lt hbase h1]
      exact hlo'
    · have hhi' : (U + 1 : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 (U + 1) : ℤ) : ℝ) := by
        rw [Real.rpow_intCast, zpow_natCast]
        exact_mod_cast hhi
      rw [Real.logb_le_iff_le_rpow hbase h1]
      exact hhi'

@[simp]
theorem campRound_zero (p : ℕ) : campRound p 0 = 0 := by
  simp only [campRound, bitLength_zero, Nat.zero_sub, pow_zero, Nat.zero_div, Nat.zero_mul]

/-- When `bitLength x ≤ p`, `campRound p x` leaves `x` unchanged. -/
theorem campRound_of_bitLength_le {p x : ℕ} (h : bitLength x ≤ p) : campRound p x = x := by
  have hs : bitLength x - p = 0 := Nat.sub_eq_zero_of_le h
  simp only [campRound, hs, pow_zero, Nat.div_one, Nat.mul_one]

/-- Rounding never increases the value (`main.tex:457`). -/
theorem campRound_le (p x : ℕ) : campRound p x ≤ x :=
  Nat.div_mul_le_self x (2 ^ (bitLength x - p))

/-- Bitwise characterization: `campRound p x` zeroes out bits `< bitLength x - p` and preserves
all higher bits (`main.tex:401-403`). -/
theorem testBit_campRound (p x i : ℕ) :
    (campRound p x).testBit i = (decide (bitLength x - p ≤ i) && x.testBit i) := by
  unfold campRound
  set s := bitLength x - p
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases hi : s ≤ i
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hi]
  · simp only [hi, decide_false, Bool.false_and]

/-! ### Verification of Table 1 (`main.tex:412-427`) -/

/-- First row of Table 1 (`main.tex:418`): `101101011₂ = 363 ↦ 101100000₂ = 352` at `p = 4`. -/
theorem table1_example_1 : campRound 4 0b101101011 = 0b101100000 := by
  have hlog : Nat.log 2 363 = 8 := by
    rw [Nat.log_eq_iff (by decide)]
    norm_num
  simp only [campRound, bitLength, show (363 : ℕ) ≠ 0 by decide, ↓reduceIte, hlog]
  norm_num

/-- Second row of Table 1 (`main.tex:420`): `001010011₂ = 83 ↦ 001010000₂ = 80` at `p = 4`. -/
theorem table1_example_2 : campRound 4 0b001010011 = 0b001010000 := by
  have hlog : Nat.log 2 83 = 6 := by
    rw [Nat.log_eq_iff (by decide)]
    norm_num
  simp only [campRound, bitLength, show (83 : ℕ) ≠ 0 by decide, ↓reduceIte, hlog]
  norm_num

/-- Third row of Table 1 (`main.tex:422`): `000001010₂ = 10 ↦ 000001010₂ = 10` at `p = 4`. -/
theorem table1_example_3 : campRound 4 0b000001010 = 0b000001010 := by
  have hlog : Nat.log 2 10 = 3 := by
    rw [Nat.log_eq_iff (by decide)]
    norm_num
  simp only [campRound, bitLength, show (10 : ℕ) ≠ 0 by decide, ↓reduceIte, hlog]
  norm_num

/-- Fourth row of Table 1 (`main.tex:424`): `000000111₂ = 7 ↦ 000000111₂ = 7` at `p = 4`. -/
theorem table1_example_4 : campRound 4 0b000000111 = 0b000000111 := by
  have hlog : Nat.log 2 7 = 2 := by
    rw [Nat.log_eq_iff (by decide)]
    norm_num
  simp only [campRound, bitLength, show (7 : ℕ) ≠ 0 by decide, ↓reduceIte, hlog]
  norm_num

/-! ### Approximation bounds and idempotence (`main.tex:456-463`) -/

/-- For `1 ≤ p` and `1 ≤ x`, rounding preserves the highest bit:
`2 ^ (bitLength x - 1) ≤ campRound p x` (`main.tex:458`). -/
theorem pow_pred_bitLength_le_campRound {p x : ℕ} (hp : 1 ≤ p) (hx : 0 < x) :
    2 ^ (bitLength x - 1) ≤ campRound p x := by
  unfold campRound
  set b := bitLength x
  have hs_le : b - p ≤ b - 1 := Nat.sub_le_sub_left hp b
  have hdvd : 2 ^ (b - p) ∣ 2 ^ (b - 1) := Nat.pow_dvd_pow 2 hs_le
  rcases hdvd with ⟨k, hk⟩
  have hpow : 2 ^ (b - p) * k ≤ x := by
    rw [← hk]
    exact pow_pred_bitLength_le hx
  have hpos : 0 < 2 ^ (b - p) := pow_pos (by decide) _
  have hk_le : k ≤ x / 2 ^ (b - p) :=
    (Nat.le_div_iff_mul_le hpos).2 (by simpa only [Nat.mul_comm] using hpow)
  calc
    2 ^ (b - 1) = k * 2 ^ (b - p) := by rw [hk, Nat.mul_comm]
    _ ≤ (x / 2 ^ (b - p)) * 2 ^ (b - p) := Nat.mul_le_mul_right _ hk_le

/-- For `1 ≤ p`, rounding preserves `bitLength`. -/
theorem bitLength_campRound {p : ℕ} (hp : 1 ≤ p) (x : ℕ) :
    bitLength (campRound p x) = bitLength x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [campRound_zero, bitLength_zero]
  · have hlo : 2 ^ (bitLength x - 1) ≤ campRound p x := pow_pred_bitLength_le_campRound hp hx
    have hhi : campRound p x < 2 ^ bitLength x :=
      lt_of_le_of_lt (campRound_le p x) (lt_pow_bitLength x)
    have hpos : 0 < campRound p x :=
      lt_of_lt_of_le (pow_pos (by decide) _) hlo
    rw [bitLength_of_pos hpos, bitLength_of_pos hx]
    congr 1
    rw [Nat.log_eq_iff (Or.inr ⟨by decide, Nat.ne_of_gt hpos⟩)]
    rw [bitLength_of_pos hx, Nat.add_sub_cancel] at hlo
    rw [bitLength_of_pos hx] at hhi
    exact ⟨hlo, hhi⟩

/-- `campRound p` is idempotent for `1 ≤ p` (`main.tex:470-476`). -/
theorem campRound_idem {p : ℕ} (hp : 1 ≤ p) (x : ℕ) :
    campRound p (campRound p x) = campRound p x := by
  change (campRound p x / 2 ^ (bitLength (campRound p x) - p)) *
      2 ^ (bitLength (campRound p x) - p) = campRound p x
  rw [bitLength_campRound hp x]
  set s := bitLength x - p
  have hpos : 0 < 2 ^ s := pow_pos (by decide) s
  change (((x / 2 ^ s) * 2 ^ s) / 2 ^ s) * 2 ^ s = (x / 2 ^ s) * 2 ^ s
  rw [Nat.mul_div_cancel _ hpos]

/-- The rounding loss `x - campRound p x` is strictly less than `2 ^ (bitLength x - p)`
(`main.tex:459-461`). -/
theorem sub_campRound_lt_pow (p x : ℕ) :
    x - campRound p x < 2 ^ (bitLength x - p) := by
  unfold campRound
  set s := bitLength x - p
  have hmod : x - (x / 2 ^ s) * 2 ^ s = x % 2 ^ s := by
    have hdiv := Nat.div_add_mod x (2 ^ s)
    rw [Nat.mul_comm] at hdiv
    omega
  rw [hmod]
  exact Nat.mod_lt x (pow_pos (by decide) s)

/-- Multiplicative rounding approximation (`main.tex:456-463`):
for `1 ≤ p`, `campRound p x ≤ x ≤ (1 + 2 ^ (-p + 1)) * campRound p x`. -/
theorem campRound_approx {p : ℕ} (hp : 1 ≤ p) (x : ℕ) :
    (campRound p x : ℝ) ≤ (x : ℝ) ∧
      (x : ℝ) ≤ (1 + (2 : ℝ) ^ (-(p : ℤ) + 1)) * (campRound p x : ℝ) := by
  refine ⟨by exact_mod_cast campRound_le p x, ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp only [campRound_zero, Nat.cast_zero, mul_zero, le_refl]
  · by_cases hle : bitLength x ≤ p
    · rw [campRound_of_bitLength_le hle]
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ) + 1) := by positivity
      have hx0 : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
      nlinarith
    · push Not at hle
      have hsub : x - campRound p x < 2 ^ (bitLength x - p) := sub_campRound_lt_pow p x
      have hle_x : campRound p x ≤ x := campRound_le p x
      have hlo : 2 ^ (bitLength x - 1) ≤ campRound p x := pow_pred_bitLength_le_campRound hp hx
      have hsub_real : (x : ℝ) - (campRound p x : ℝ) ≤ (2 : ℝ) ^ (bitLength x - p) := by
        have : x - campRound p x ≤ 2 ^ (bitLength x - p) := le_of_lt hsub
        have hcast : ((x - campRound p x : ℕ) : ℝ) ≤ ((2 ^ (bitLength x - p) : ℕ) : ℝ) := by
          exact_mod_cast this
        rw [Nat.cast_sub hle_x, Nat.cast_pow, Nat.cast_ofNat] at hcast
        exact hcast
      have hlo_real : (2 : ℝ) ^ (bitLength x - 1) ≤ (campRound p x : ℝ) := by
        have hcast : ((2 ^ (bitLength x - 1) : ℕ) : ℝ) ≤ (campRound p x : ℝ) := by
          exact_mod_cast hlo
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hexp :
          (2 : ℝ) ^ (bitLength x - p) =
            (2 : ℝ) ^ (-(p : ℤ) + 1) * (2 : ℝ) ^ (bitLength x - 1) := by
        have hb : 1 ≤ bitLength x := bitLength_pos hx
        rw [← zpow_natCast (2 : ℝ) (bitLength x - p),
          ← zpow_natCast (2 : ℝ) (bitLength x - 1),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1
        omega
      have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ) + 1) := by positivity
      have hmul :
          (2 : ℝ) ^ (bitLength x - p) ≤ (2 : ℝ) ^ (-(p : ℤ) + 1) * (campRound p x : ℝ) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_left hlo_real hpow_nonneg
      linarith

/-- Relative error form (`main.tex:462`):
`(x - campRound p x) / campRound p x ≤ 2 ^ (-p + 1)` for `1 ≤ p` and `1 ≤ x`. -/
theorem campRound_rel_error_le {p x : ℕ} (hp : 1 ≤ p) (hx : 0 < x) :
    ((x : ℝ) - (campRound p x : ℝ)) / (campRound p x : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ) + 1) := by
  have hpos_nat : 0 < campRound p x :=
    lt_of_lt_of_le (pow_pos (by decide) _) (pow_pred_bitLength_le_campRound hp hx)
  have hpos : (0 : ℝ) < (campRound p x : ℝ) := by exact_mod_cast hpos_nat
  rw [div_le_iff₀ hpos]
  have h := (campRound_approx hp x).2
  linarith

/-! ### Proposition 2: upper bound on distinct rounded values (`main.tex:433-442`) -/

/-- **Proposition 2** (`main.tex:433-438`, `ℕ` form): if the original integer cost-to-size ratios
lie in `1, …, U` and `p ≤ Nat.clog 2 (U + 1)`, then the number of distinct rounded values under
precision `p` is at most `(Nat.clog 2 (U + 1) - p + 1) * 2 ^ p`. -/
theorem distinct_rounded_values_le_nat {U p : ℕ} (hp : p ≤ Nat.clog 2 (U + 1)) :
    ((Finset.Icc 1 U).image (campRound p)).card ≤ (Nat.clog 2 (U + 1) - p + 1) * 2 ^ p := by
  set B := Nat.clog 2 (U + 1)
  set f : ℕ × ℕ → ℕ := fun bm ↦ bm.2 * 2 ^ (bm.1 - p)
  have hsub :
      (Finset.Icc 1 U).image (campRound p) ⊆
        ((Finset.Icc p B) ×ˢ Finset.range (2 ^ p)).image f := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx
    have hbl_le : bitLength x ≤ B := by
      change bitLength x ≤ Nat.clog 2 (U + 1)
      rw [← bitLength_eq_clog_add_one U]
      exact bitLength_mono hx.2
    set b := max p (bitLength x)
    have hb_mem : b ∈ Finset.Icc p B := by
      rw [Finset.mem_Icc]
      exact ⟨le_max_left p _, max_le hp hbl_le⟩
    have hs_eq : b - p = bitLength x - p := by
      by_cases hle : bitLength x ≤ p
      · have hmax : max p (bitLength x) = p := max_eq_left hle
        simp only [b, hmax, Nat.sub_self, Nat.sub_eq_zero_of_le hle]
      · have hmax : max p (bitLength x) = bitLength x := max_eq_right (le_of_not_ge hle)
        simp only [b, hmax]
    have hm_lt : x / 2 ^ (b - p) < 2 ^ p := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)]
      calc
        x < 2 ^ bitLength x := lt_pow_bitLength x
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (le_max_right p _)
        _ = 2 ^ p * 2 ^ (b - p) := by
          rw [← pow_add, Nat.add_sub_of_le (le_max_left p _)]
    refine Finset.mem_image.2 ⟨(b, x / 2 ^ (b - p)), ?_, ?_⟩
    · exact Finset.mem_product.2 ⟨hb_mem, Finset.mem_range.2 hm_lt⟩
    · simp only [f, campRound, hs_eq]
  calc
    ((Finset.Icc 1 U).image (campRound p)).card
      ≤ (((Finset.Icc p B) ×ˢ Finset.range (2 ^ p)).image f).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc p B) ×ˢ Finset.range (2 ^ p)).card := Finset.card_image_le
    _ = (Finset.Icc p B).card * (Finset.range (2 ^ p)).card := Finset.card_product _ _
    _ = (B + 1 - p) * 2 ^ p := by rw [Nat.card_Icc, Finset.card_range]
    _ = (B - p + 1) * 2 ^ p := by
      have : B + 1 - p = B - p + 1 := by omega
      rw [this]

/-- **Proposition 2** (`main.tex:433-438`, literal `⌈log₂(U + 1)⌉` real-valued form):
for `p ≤ ⌈Real.logb 2 (U + 1)⌉`, the number of distinct rounded values of `{1, …, U}` is at most
`(⌈log₂(U + 1)⌉ - p + 1) * 2 ^ p`. -/
theorem distinct_rounded_values_le_real {U p : ℕ}
    (hp : (p : ℤ) ≤ ⌈Real.logb 2 (U + 1 : ℝ)⌉) :
    (((Finset.Icc 1 U).image (campRound p)).card : ℝ) ≤
      ((⌈Real.logb 2 (U + 1 : ℝ)⌉ : ℝ) - (p : ℝ) + 1) * (2 : ℝ) ^ p := by
  have hclog_eq : (Nat.clog 2 (U + 1) : ℤ) = ⌈Real.logb 2 (U + 1 : ℝ)⌉ :=
    natClog_add_one_eq_ceil_logb U
  have hp_nat : p ≤ Nat.clog 2 (U + 1) := by
    rw [← hclog_eq] at hp
    exact_mod_cast hp
  have hnat := distinct_rounded_values_le_nat hp_nat
  have hreal :
      (((Finset.Icc 1 U).image (campRound p)).card : ℝ) ≤
        (((Nat.clog 2 (U + 1) - p + 1) * 2 ^ p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hcast :
      (((Nat.clog 2 (U + 1) - p + 1) * 2 ^ p : ℕ) : ℝ) =
        ((⌈Real.logb 2 (U + 1 : ℝ)⌉ : ℝ) - (p : ℝ) + 1) * (2 : ℝ) ^ p := by
    have hceil_r : (⌈Real.logb 2 (U + 1 : ℝ)⌉ : ℝ) = (Nat.clog 2 (U + 1) : ℝ) := by
      rw [← hclog_eq]
      norm_cast
    rw [hceil_r]
    push_cast [hp_nat]
    ring
  linarith

/-- Refined upper bound on distinct rounded values for `1 ≤ p ≤ Nat.clog 2 (U + 1)`:
`(2 ^ p - 1) + (Nat.clog 2 (U + 1) - p) * 2 ^ (p - 1)`, reflecting that the leading bit is `1`
for every `b > p` and `0` is excluded from `{1, …, U}`. -/
theorem distinct_rounded_values_tight {U p : ℕ} (hp1 : 1 ≤ p) (hp : p ≤ Nat.clog 2 (U + 1)) :
    ((Finset.Icc 1 U).image (campRound p)).card ≤
      (2 ^ p - 1) + (Nat.clog 2 (U + 1) - p) * 2 ^ (p - 1) := by
  set B := Nat.clog 2 (U + 1)
  set smallSet : Finset ℕ := Finset.Icc 1 (2 ^ p - 1)
  set f : ℕ × ℕ → ℕ := fun bm ↦ bm.2 * 2 ^ (bm.1 - p)
  set largeSet : Finset ℕ :=
    ((Finset.Icc (p + 1) B) ×ˢ Finset.Ico (2 ^ (p - 1)) (2 ^ p)).image f
  have hsub : (Finset.Icc 1 U).image (campRound p) ⊆ smallSet ∪ largeSet := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    rw [Finset.mem_Icc] at hx
    have hbl_le : bitLength x ≤ B := by
      change bitLength x ≤ Nat.clog 2 (U + 1)
      rw [← bitLength_eq_clog_add_one U]
      exact bitLength_mono hx.2
    by_cases hle : bitLength x ≤ p
    · rw [campRound_of_bitLength_le hle]
      refine Finset.mem_union_left _ ?_
      rw [Finset.mem_Icc]
      have hxlt : x < 2 ^ p :=
        lt_of_lt_of_le (lt_pow_bitLength x) (Nat.pow_le_pow_right (by decide) hle)
      exact ⟨hx.1, Nat.le_pred_of_lt hxlt⟩
    · push Not at hle
      refine Finset.mem_union_right _ ?_
      set b := bitLength x
      refine Finset.mem_image.2 ⟨(b, x / 2 ^ (b - p)), ?_, rfl⟩
      refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hle, hbl_le⟩, Finset.mem_Ico.2 ⟨?_, ?_⟩⟩
      · rw [Nat.le_div_iff_mul_le (pow_pos (by decide) _)]
        have hexp : 2 ^ (p - 1) * 2 ^ (b - p) = 2 ^ (b - 1) := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp]
        exact pow_pred_bitLength_le (lt_of_lt_of_le Nat.zero_lt_one hx.1)
      · rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)]
        have hexp : 2 ^ p * 2 ^ (b - p) = 2 ^ b := by
          rw [← pow_add]
          congr 1
          omega
        rw [hexp]
        exact lt_pow_bitLength x
  have hsmall : smallSet.card = 2 ^ p - 1 := by
    simp only [smallSet, Nat.card_Icc, Nat.sub_add_cancel (Nat.one_le_pow p 2 (by decide))]
  have hlarge : largeSet.card ≤ (B - p) * 2 ^ (p - 1) := by
    calc
      largeSet.card
        ≤ ((Finset.Icc (p + 1) B) ×ˢ Finset.Ico (2 ^ (p - 1)) (2 ^ p)).card :=
          Finset.card_image_le
      _ = (Finset.Icc (p + 1) B).card * (Finset.Ico (2 ^ (p - 1)) (2 ^ p)).card :=
          Finset.card_product _ _
      _ = (B - p) * (2 ^ p - 2 ^ (p - 1)) := by
          rw [Nat.card_Icc, Nat.card_Ico]
          have : B + 1 - (p + 1) = B - p := by omega
          rw [this]
      _ = (B - p) * 2 ^ (p - 1) := by
          have hpow : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ, Nat.mul_two]
          rw [hpow, Nat.add_sub_cancel]
  calc
    ((Finset.Icc 1 U).image (campRound p)).card
      ≤ (smallSet ∪ largeSet).card := Finset.card_le_card hsub
    _ ≤ smallSet.card + largeSet.card := Finset.card_union_le _ _
    _ ≤ (2 ^ p - 1) + (B - p) * 2 ^ (p - 1) := by
      rw [hsmall]
      exact Nat.add_le_add_left hlarge _

/-! ### Counterexamples to unguarded Proposition 2 (`p > ⌈log₂(U + 1)⌉`) -/

/-- Counterexample showing Proposition 2 (`main.tex:433-438`) fails without `p ≤ ⌈log₂(U + 1)⌉`:
for `U = 3, p = 3`, `⌈log₂(3 + 1)⌉ = 2`, so `(⌈log₂(U + 1)⌉ - p + 1) * 2 ^ p = 0`, whereas there
are `3` distinct rounded values `{1, 2, 3}`. -/
theorem prop2_counterexample_U3_p3 :
    ((⌈Real.logb 2 (3 + 1 : ℝ)⌉ : ℝ) - (3 : ℝ) + 1) * (2 : ℝ) ^ (3 : ℕ) <
      (((Finset.Icc 1 3).image (campRound 3)).card : ℝ) := by
  have hceil : ⌈Real.logb 2 (3 + 1 : ℝ)⌉ = 2 := by
    have hclog : Nat.clog 2 (3 + 1) = 2 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by decide)).2 (by decide)
      · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by decide))
    have h := (natClog_add_one_eq_ceil_logb 3).symm
    rw [hclog] at h
    simpa only [Nat.cast_ofNat] using h
  have himg : (Finset.Icc 1 3).image (campRound 3) = Finset.Icc 1 3 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hbl : bitLength x ≤ 3 := by
        rw [bitLength_eq_clog_add_one]
        exact le_trans (Nat.clog_mono_right 2 (show x + 1 ≤ 4 by omega))
          ((Nat.clog_le_iff_le_pow (by decide)).2 (by decide))
      rw [campRound_of_bitLength_le hbl]
      exact hx
    · intro hy
      refine ⟨y, hy, campRound_of_bitLength_le ?_⟩
      rw [bitLength_eq_clog_add_one]
      exact le_trans (Nat.clog_mono_right 2 (show y + 1 ≤ 4 by omega))
        ((Nat.clog_le_iff_le_pow (by decide)).2 (by decide))
  rw [hceil, himg, Nat.card_Icc]
  norm_num

/-- Second counterexample to unguarded Proposition 2 (`U = 1, p = 4`, the Table 1 precision):
`(⌈log₂(1 + 1)⌉ - 4 + 1) * 2 ^ 4 = -32 < 1`. -/
theorem prop2_counterexample_U1_p4 :
    ((⌈Real.logb 2 (1 + 1 : ℝ)⌉ : ℝ) - (4 : ℝ) + 1) * (2 : ℝ) ^ (4 : ℕ) <
      (((Finset.Icc 1 1).image (campRound 4)).card : ℝ) := by
  have hceil : ⌈Real.logb 2 (1 + 1 : ℝ)⌉ = 1 := by
    have hclog : Nat.clog 2 (1 + 1) = 1 := by
      apply le_antisymm
      · exact (Nat.clog_le_iff_le_pow (by decide)).2 (by decide)
      · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by decide))
    have h := (natClog_add_one_eq_ceil_logb 1).symm
    rw [hclog] at h
    simpa only [Nat.cast_one] using h
  have himg : (Finset.Icc 1 1).image (campRound 4) = {1} := by
    have h1 : campRound 4 1 = 1 := by
      apply campRound_of_bitLength_le
      simp only [bitLength, Nat.one_ne_zero, ↓reduceIte, Nat.log_one_right]
      decide
    simp [h1]
  rw [hceil, himg, Finset.card_singleton]
  norm_num

end Papers.arxiv_2411_01246
