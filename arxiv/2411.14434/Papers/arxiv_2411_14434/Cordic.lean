module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iain Burge, Michel Barbeau, Joaquin
   Garcia-Alfaro, "Quantum CORDIC -- Arcsine on a Budget", arXiv:2411.14434,
   https://arxiv.org/abs/2411.14434. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classical and Quantum-Compatible CORDIC for Arcsine (Sections 4, 5, and 6)

Formalizes the core mathematical components of Sections 4--6 (`main.tex:265-468`,
`arXiv:2411.14434`) of Burge, Barbeau, and Garcia-Alfaro, *"Quantum CORDIC -- Arcsine on a
Budget"*:

1. Two's complement fixed-point encoding in `[-2, 2)` and sign-extending arithmetic right
   bit-shifts (`main.tex:314-328`).
2. The CORDIC stretch-product bound `∏_{i=1}^n (1 + 4^{-i}) < e^{1/3} < 2` (`main.tex:318-320`).
3. Exact reversible LDU shear factorization of the CORDIC pseudo-rotation matrix
   `M_i = [[1, -2^{-i}], [2^{-i}, 1]]`, double pseudo-rotation `M_i^2 = (1 + 4^{-i}) R(2 μ_i)`,
   SWAP conjugation for clockwise/counterclockwise direction control, and the Step 6 controlled-
   negation angle update (`main.tex:293-304, 354-393`).
4. The quadrant-safe modified Step 1 direction bit `d_i` (fixing Mazenc et al.'s sign error,
   `main.tex:270, 290-292, 343-350`) and exact infinite-precision CORDIC convergence to
   `arcsin t` with explicit error bound `2^{1-n}` (`main.tex:286-288`).
5. Remark 1 (`\label{remark:asinOFsqrt}`, `main.tex:410-415`):
   `arcsin (√x) = arcsin (2 x - 1) / 2 + π / 4` on `[0, 1]`.
6. Remark 2 (`\label{rem:discreteBasi}`, `main.tex:439-445`): discrete CORDIC approximation of
   `arcsin (h') / 2` with error `≤ 2^{-n}` (both for `j = 1..n` and `j = 0..n`).

## Main definitions

* `Papers.arxiv_2411_14434.twosCompInt`, `twosCompVal`, `arithShiftRight`: two's complement
  fixed-point numbers in `[-2, 2)` and sign-extending right shift.
* `Papers.arxiv_2411_14434.cordicStretch`: stretch product `∏_{i=1}^n (1 + 4^{-i})`.
* `Papers.arxiv_2411_14434.pseudoRotMat`, `shearXMat`, `scaleYMat`, `shearYMat`, `swapMat`,
  `rotMat2`: `2 × 2` real rotation and shear matrices for Step 2--4.
* `Papers.arxiv_2411_14434.step1DirBit`: boolean direction bit computed by Section 5 Step 1.
* `Papers.arxiv_2411_14434.CordicState`, `cordicStep`, `cordicIter`, `cordicDirBits`,
  `cordicDirBitsFromZero`: exact CORDIC arcsine iteration and direction-bit sequences.

## Main results

* `Papers.arxiv_2411_14434.twosCompVal_mem_Ico`, `twosCompVal_lt_zero_iff`,
  `twosCompVal_arithShiftRight_bounds`: range, sign-bit, and right-shift division bounds.
* `Papers.arxiv_2411_14434.cordicStretch_lt_exp_one_third`, `cordicStretch_lt_two`: overflow-
  prevention stretch product bound (`main.tex:318`).
* `Papers.arxiv_2411_14434.pseudoRotMat_eq_ldu`, `doublePseudoRot_eq_rot`,
  `swap_doublePseudoRot_swap_eq`, `step6_angle_update`: exact Step 2--6 identities.
* `Papers.arxiv_2411_14434.step1DirBit_eq_decide_gt`: quadrant-safe correctness of Step 1.
* `Papers.arxiv_2411_14434.cordicIter_converges`: full convergence and no-overflow invariant
  for Algorithm 1 (`main.tex:286-288, 314-319`).
* `Papers.arxiv_2411_14434.arcsin_sqrt_eq`: Remark 1.
* `Papers.arxiv_2411_14434.cordic_half_arcsin_approx`,
  `cordic_half_arcsin_approx_from_zero`: Remark 2.
-/

public section

namespace Papers.arxiv_2411_14434

open Finset Matrix Real

/-! ### Two's complement fixed-point numbers in `[-2, 2)` and arithmetic right shift -/

/-- Unsigned binary value of an `n`-bit big-endian bit string `b₀ b₁ … b_{n-1}`. -/
def unsignedVal {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if b i then 2 ^ (n - 1 - i.1) else 0

/-- Signed two's complement integer value of an `n`-bit string (`n ≥ 1`), with MSB `b 0` as the
sign bit (`main.tex:314, 322`). -/
def twosCompInt {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) : ℤ :=
  (unsignedVal b : ℤ) - if b ⟨0, hn⟩ then (2 ^ n : ℤ) else 0

/-- Fixed-point real value in `[-2, 2)` of an `n`-bit two's complement string (`n ≥ 2`) with
1 sign bit, 1 integer bit, and `n - 2` fractional bits (`main.tex:314`). -/
noncomputable def twosCompVal {n : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) : ℝ :=
  (twosCompInt (by omega : 1 ≤ n) b : ℝ) / (2 : ℝ) ^ (n - 2)

/-- Sign-extending arithmetic right shift by `m` places (`x ≫ m`, `main.tex:323-327`). -/
def arithShiftRight {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if h : m ≤ i.1 then b ⟨i.1 - m, by omega⟩ else b ⟨0, hn⟩

private theorem sum_pow_two_lt (k : ℕ) :
    ∑ i : Fin k, 2 ^ (k - 1 - i.1) < 2 ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_zero]
    have htail : ∑ x : Fin m, 2 ^ (m - (x.1 + 1)) = ∑ x : Fin m, 2 ^ (m - 1 - x.1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; omega
    rw [htail, pow_succ]
    omega

private theorem unsignedVal_split_msb {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    unsignedVal b = (if b ⟨0, hn⟩ then 2 ^ (n - 1) else 0) +
      ∑ i : Fin (n - 1), if b ⟨i.1 + 1, by omega⟩ then 2 ^ (n - 2 - i.1) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  unfold unsignedVal
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : m - (x.1 + 1) = m + 1 - 2 - x.1 := by omega
  have h2 : (⟨x.1 + 1, by omega⟩ : Fin (m + 1)) = x.succ := Fin.ext rfl
  rw [h1, h2]

private theorem tail_unsigned_lt {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    (∑ i : Fin (n - 1), if b ⟨i.1 + 1, by omega⟩ then 2 ^ (n - 2 - i.1) else 0) < 2 ^ (n - 1) := by
  have hle : (∑ i : Fin (n - 1), if b ⟨i.1 + 1, by omega⟩ then 2 ^ (n - 2 - i.1) else 0) ≤
      ∑ i : Fin (n - 1), 2 ^ (n - 1 - 1 - i.1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs
    · have : n - 2 - i.1 = n - 1 - 1 - i.1 := by omega
      rw [this]
    · exact Nat.zero_le _
  exact lt_of_le_of_lt hle (sum_pow_two_lt (n - 1))

theorem twosCompInt_mem_Ico {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    -(2 ^ (n - 1) : ℤ) ≤ twosCompInt hn b ∧ twosCompInt hn b < (2 ^ (n - 1) : ℤ) := by
  unfold twosCompInt
  rw [unsignedVal_split_msb hn b]
  have htZ : ((∑ i : Fin (n - 1),
      if b ⟨i.1 + 1, by omega⟩ then 2 ^ (n - 2 - i.1) else 0 : ℕ) : ℤ) < (2 ^ (n - 1) : ℤ) := by
    exact_mod_cast tail_unsigned_lt hn b
  have h2n : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ]
    ring
  cases hb : b ⟨0, hn⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, sub_zero] <;> omega

/-- Every `n`-bit two's complement fixed-point number lies in `[-2, 2)` (`main.tex:314`). -/
theorem twosCompVal_mem_Ico {n : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) :
    -2 ≤ twosCompVal hn b ∧ twosCompVal hn b < 2 := by
  obtain ⟨hlo, hhi⟩ := twosCompInt_mem_Ico (by omega : 1 ≤ n) b
  unfold twosCompVal
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, pow_succ, mul_comm]
  have hden : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  have hlo' : -(2 : ℝ) ^ (n - 1) ≤ (twosCompInt (by omega : 1 ≤ n) b : ℝ) := by
    exact_mod_cast hlo
  have hhi' : (twosCompInt (by omega : 1 ≤ n) b : ℝ) < (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast hhi
  constructor
  · rw [le_div_iff₀ hden]; linarith
  · rw [div_lt_iff₀ hden]; linarith

/-- Sign-bit characterization: the MSB `b 0` is `true` iff the two's complement fixed-point value
is strictly negative (`main.tex:322, 343`). -/
theorem twosCompVal_lt_zero_iff {n : ℕ} (hn : 2 ≤ n) (b : Fin n → Bool) :
    twosCompVal hn b < 0 ↔ b ⟨0, by omega⟩ = true := by
  unfold twosCompVal
  have hden : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  rw [div_lt_iff₀ hden, zero_mul]
  have hint : (twosCompInt (by omega : 1 ≤ n) b : ℝ) < 0 ↔
      twosCompInt (by omega : 1 ≤ n) b < 0 := by exact_mod_cast Iff.rfl
  rw [hint]
  unfold twosCompInt
  rw [unsignedVal_split_msb (by omega : 1 ≤ n) b]
  have htZ : ((∑ i : Fin (n - 1),
      if b ⟨i.1 + 1, by omega⟩ then 2 ^ (n - 2 - i.1) else 0 : ℕ) : ℤ) < (2 ^ (n - 1) : ℤ) := by
    exact_mod_cast tail_unsigned_lt (by omega : 1 ≤ n) b
  have h2n : (2 ^ n : ℤ) = 2 * (2 ^ (n - 1) : ℤ) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ]
    ring
  cases hb : b ⟨0, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add,
    Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, sub_zero, iff_true, iff_false, not_lt] <;> omega

private theorem arithShiftRight_zero {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    arithShiftRight hn 0 b = b := by
  funext i
  simp [arithShiftRight]

private theorem arithShiftRight_succ {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (b : Fin n → Bool) :
    arithShiftRight hn (m + 1) b = arithShiftRight hn 1 (arithShiftRight hn m b) := by
  funext i
  unfold arithShiftRight
  by_cases h1 : 1 ≤ i.1
  · simp only [h1, ↓reduceDIte]
    by_cases hm : m ≤ i.1 - 1
    · have hm1 : m + 1 ≤ i.1 := by omega
      simp only [hm, hm1, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    · have hm1 : ¬ (m + 1 ≤ i.1) := by omega
      simp only [hm, hm1, ↓reduceDIte]
  · have hm1 : ¬ (m + 1 ≤ i.1) := by omega
    simp only [h1, hm1, ↓reduceDIte]
    by_cases hm0 : m ≤ 0
    · simp only [hm0, ↓reduceDIte]; congr 1; ext; dsimp; omega
    · simp only [hm0, ↓reduceDIte]

private theorem twosCompInt_arithShiftRight_one {n : ℕ} (hn : 1 ≤ n) (b : Fin n → Bool) :
    2 * twosCompInt hn (arithShiftRight hn 1 b) + (if b ⟨n - 1, by omega⟩ then 1 else 0) =
      twosCompInt hn b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmsb : arithShiftRight (by omega : 1 ≤ m + 1) 1 b ⟨0, by omega⟩ = b ⟨0, by omega⟩ := by
    simp [arithShiftRight]
  have huns : 2 * unsignedVal (arithShiftRight (by omega : 1 ≤ m + 1) 1 b) +
      (if b ⟨m, by omega⟩ then 1 else 0) =
      unsignedVal b + (if b ⟨0, by omega⟩ then 2 ^ (m + 1) else 0) := by
    unfold unsignedVal
    rw [Fin.sum_univ_succ (f := fun i : Fin (m + 1) ↦
      if arithShiftRight (by omega : 1 ≤ m + 1) 1 b i then 2 ^ (m + 1 - 1 - i.1) else 0)]
    rw [Fin.sum_univ_castSucc (f := fun i : Fin (m + 1) ↦
      if b i then 2 ^ (m + 1 - 1 - i.1) else 0)]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel,
      Nat.sub_zero, Nat.sub_self, pow_zero]
    have hfirst : arithShiftRight (by omega : 1 ≤ m + 1) 1 b 0 = b ⟨0, by omega⟩ := hmsb
    rw [hfirst]
    have htail : ∀ x : Fin m,
        2 * (if arithShiftRight (by omega : 1 ≤ m + 1) 1 b x.succ then
            2 ^ (m - (x.1 + 1)) else 0) =
        if b x.castSucc then 2 ^ (m - x.1) else 0 := by
      intro x
      have hsh : arithShiftRight (by omega : 1 ≤ m + 1) 1 b x.succ = b x.castSucc := by
        unfold arithShiftRight
        simp only [Fin.val_succ, Nat.le_add_left, ↓reduceDIte]
        rfl
      rw [hsh]
      split_ifs
      · have hexp : m - x.1 = (m - (x.1 + 1)) + 1 := by omega
        rw [hexp, pow_succ, mul_comm]
      · simp
    rw [mul_add, Finset.mul_sum]
    have hsum : ∑ x : Fin m,
        2 * (if arithShiftRight (by omega : 1 ≤ m + 1) 1 b x.succ then
          2 ^ (m - (x.1 + 1)) else 0) =
        ∑ x : Fin m, if b x.castSucc then 2 ^ (m - x.1) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ htail x
    rw [hsum]
    have hlast : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [hlast]
    cases b ⟨0, by omega⟩
    · simp
    · simp [pow_succ]; ring
  unfold twosCompInt
  rw [hmsb]
  have hlast_idx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; simp
  rw [hlast_idx]
  cases hb0 : b ⟨0, by omega⟩ <;> cases hbm : b ⟨m, by omega⟩ <;>
    simp only [hb0, hbm, Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero] at huns ⊢ <;>
    have hunsZ := congrArg (Nat.cast (R := ℤ)) huns <;>
    push_cast at hunsZ <;> linarith

private theorem twosCompInt_arithShiftRight_bounds {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (b : Fin n → Bool) :
    (2 ^ m : ℤ) * twosCompInt hn (arithShiftRight hn m b) ≤ twosCompInt hn b ∧
    twosCompInt hn b < (2 ^ m : ℤ) * (twosCompInt hn (arithShiftRight hn m b) + 1) := by
  induction m generalizing b with
  | zero =>
    rw [arithShiftRight_zero]
    simp
  | succ k ih =>
    rw [arithShiftRight_succ]
    have h1 := twosCompInt_arithShiftRight_one hn (arithShiftRight hn k b)
    obtain ⟨hlo, hhi⟩ := ih b
    have hbit : (0 : ℤ) ≤ (if (arithShiftRight hn k b) ⟨n - 1, by omega⟩ then 1 else 0) ∧
        (if (arithShiftRight hn k b) ⟨n - 1, by omega⟩ then (1 : ℤ) else 0) ≤ 1 := by
      split_ifs <;> omega
    have h2k : (0 : ℤ) < 2 ^ k := by positivity
    rw [pow_succ]
    constructor <;> nlinarith

/-- **Arithmetic right shift as fixed-point division by `2^m`** (`main.tex:323-328`):
for any `n ≥ 2`, `m : ℕ`, and `n`-bit two's complement string `b`,
`2^{-m} · val(b) - 2^{-(n-2)} < val(b ≫ m) ≤ 2^{-m} · val(b)`. -/
theorem twosCompVal_arithShiftRight_bounds {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (b : Fin n → Bool) :
    ((2 : ℝ) ^ m)⁻¹ * twosCompVal hn b - ((2 : ℝ) ^ (n - 2))⁻¹ <
      twosCompVal hn (arithShiftRight (by omega : 1 ≤ n) m b) ∧
    twosCompVal hn (arithShiftRight (by omega : 1 ≤ n) m b) ≤
      ((2 : ℝ) ^ m)⁻¹ * twosCompVal hn b := by
  obtain ⟨hlo, hhi⟩ := twosCompInt_arithShiftRight_bounds (by omega : 1 ≤ n) m b
  have hloR : (2 : ℝ) ^ m * (twosCompInt (by omega : 1 ≤ n)
      (arithShiftRight (by omega : 1 ≤ n) m b) : ℝ) ≤
      (twosCompInt (by omega : 1 ≤ n) b : ℝ) := by exact_mod_cast hlo
  have hhiR : (twosCompInt (by omega : 1 ≤ n) b : ℝ) <
      (2 : ℝ) ^ m * ((twosCompInt (by omega : 1 ≤ n)
        (arithShiftRight (by omega : 1 ≤ n) m b) : ℝ) + 1) := by exact_mod_cast hhi
  unfold twosCompVal
  have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hn_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  have hprod_pos : (0 : ℝ) < (2 : ℝ) ^ m * (2 : ℝ) ^ (n - 2) := by positivity
  constructor
  · have hstep : (twosCompInt (by omega : 1 ≤ n) b : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ (n - 2)) <
        ((twosCompInt (by omega : 1 ≤ n)
          (arithShiftRight (by omega : 1 ≤ n) m b) : ℝ) + 1) / (2 : ℝ) ^ (n - 2) := by
      rw [div_lt_div_iff₀ hprod_pos hn_pos]
      nlinarith
    have hlhs : ((2 : ℝ) ^ m)⁻¹ * ((twosCompInt (by omega : 1 ≤ n) b : ℝ) / (2 : ℝ) ^ (n - 2)) =
        (twosCompInt (by omega : 1 ≤ n) b : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ (n - 2)) := by
      field_simp
    have hrhs : ((twosCompInt (by omega : 1 ≤ n)
          (arithShiftRight (by omega : 1 ≤ n) m b) : ℝ) + 1) / (2 : ℝ) ^ (n - 2) =
        (twosCompInt (by omega : 1 ≤ n)
          (arithShiftRight (by omega : 1 ≤ n) m b) : ℝ) / (2 : ℝ) ^ (n - 2) +
        ((2 : ℝ) ^ (n - 2))⁻¹ := by
      field_simp
    linarith
  · have hlhs : ((2 : ℝ) ^ m)⁻¹ * ((twosCompInt (by omega : 1 ≤ n) b : ℝ) / (2 : ℝ) ^ (n - 2)) =
        (twosCompInt (by omega : 1 ≤ n) b : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ (n - 2)) := by
      field_simp
    rw [hlhs, div_le_div_iff₀ hn_pos hprod_pos]
    nlinarith

/-! ### CORDIC stretch-product bound (`main.tex:318-320`) -/

/-- Cumulative CORDIC stretch factor `∏_{i=1}^n (1 + 4^{-i})` (`main.tex:318`). -/
noncomputable def cordicStretch (n : ℕ) : ℝ :=
  ∏ i ∈ Icc 1 n, (1 + ((4 : ℝ) ^ i)⁻¹)

@[simp]
theorem cordicStretch_zero : cordicStretch 0 = 1 := by
  simp [cordicStretch]

theorem cordicStretch_succ (n : ℕ) :
    cordicStretch (n + 1) = cordicStretch n * (1 + ((4 : ℝ) ^ (n + 1))⁻¹) := by
  unfold cordicStretch
  have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

theorem cordicStretch_pos (n : ℕ) : 0 < cordicStretch n := by
  unfold cordicStretch
  exact Finset.prod_pos fun i _ ↦ by positivity

/-- **Stretch product bound (`main.tex:318-320`)**: for every `n : ℕ`,
`∏_{i=1}^n (1 + 4^{-i}) < e^{1/3}`. -/
theorem cordicStretch_lt_exp_one_third (n : ℕ) :
    cordicStretch n < Real.exp (1 / 3) := by
  have hprod_le : cordicStretch n ≤ Real.exp (∑ i ∈ Icc 1 n, ((4 : ℝ) ^ i)⁻¹) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [cordicStretch_succ, hIcc, Finset.sum_insert (by simp), Real.exp_add,
        mul_comm (Real.exp _)]
      have hstep : 1 + ((4 : ℝ) ^ (k + 1))⁻¹ ≤ Real.exp (((4 : ℝ) ^ (k + 1))⁻¹) := by
        linarith [Real.add_one_le_exp (((4 : ℝ) ^ (k + 1))⁻¹)]
      exact mul_le_mul ih hstep (by positivity) (by positivity)
  have hsum : ∑ i ∈ Icc 1 n, ((4 : ℝ) ^ i)⁻¹ = (1 - ((4 : ℝ) ^ n)⁻¹) / 3 := by
    clear hprod_le
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      field_simp
      ring
  have hsum_lt : ∑ i ∈ Icc 1 n, ((4 : ℝ) ^ i)⁻¹ < 1 / 3 := by
    rw [hsum]
    have hpos : (0 : ℝ) < ((4 : ℝ) ^ n)⁻¹ := by positivity
    linarith
  exact lt_of_le_of_lt hprod_le (Real.exp_lt_exp.mpr hsum_lt)

/-- `e^{1/3} < 2` (`main.tex:318`). -/
theorem exp_one_third_lt_two : Real.exp (1 / 3) < 2 := by
  have hpow : Real.exp (1 / 3) ^ 3 < (2 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have h1 : (3 : ℕ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [h1]
    linarith [Real.exp_one_lt_d9]
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow

/-- Overflow-prevention bound (`main.tex:318`): `∏_{i=1}^n (1 + 4^{-i}) < 2`. -/
theorem cordicStretch_lt_two (n : ℕ) : cordicStretch n < 2 :=
  (cordicStretch_lt_exp_one_third n).trans exp_one_third_lt_two

/-! ### Exact reversible LDU shear factorization and SWAP conjugation (Steps 2--6) -/

/-- `2 × 2` real counterclockwise rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def rotMat2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => -Real.sin θ
    | 1, 0 => Real.sin θ
    | 1, 1 => Real.cos θ

/-- Single CORDIC pseudo-rotation matrix `M_i = [[1, -2^{-i}], [2^{-i}, 1]]` (`main.tex:296`). -/
noncomputable def pseudoRotMat (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 0, 1 => -((2 : ℝ) ^ i)⁻¹
    | 1, 0 => ((2 : ℝ) ^ i)⁻¹
    | 1, 1 => 1

/-- Reversible Step-3 shear `x ← x - 2^{-i} y` (`main.tex:365-368`). -/
noncomputable def shearXMat (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 0, 1 => -((2 : ℝ) ^ i)⁻¹
    | 1, 0 => 0
    | 1, 1 => 1

/-- Reversible Step-3 `Mult` scaling `y ← (1 + 2^{-2i}) y` (`main.tex:370-373`). -/
noncomputable def scaleYMat (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1 + ((4 : ℝ) ^ i)⁻¹

/-- Reversible Step-3 shear `y ← y + 2^{-i} x` (`main.tex:374-378`). -/
noncomputable def shearYMat (i : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => ((2 : ℝ) ^ i)⁻¹
    | 1, 1 => 1

/-- Swap matrix `S = [[0, 1], [1, 0]]` used in Steps 2 and 4 (`main.tex:293, 354`). -/
def swapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0

/-- **Exact reversible LDU factorization of Step 3 (`main.tex:365-378`)**:
applying `x ← x - 2^{-i} y`, then `y ← (1 + 2^{-2i}) y`, then `y ← y + 2^{-i} x` yields
exactly the pseudo-rotation `M_i`. -/
theorem pseudoRotMat_eq_ldu (i : ℕ) :
    shearYMat i * (scaleYMat i * shearXMat i) = pseudoRotMat i := by
  have h4 : ((4 : ℝ) ^ i)⁻¹ = ((2 : ℝ) ^ i)⁻¹ * ((2 : ℝ) ^ i)⁻¹ := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_inv]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [shearYMat, scaleYMat, shearXMat, pseudoRotMat, Matrix.mul_apply, Fin.sum_univ_two, h4]

/-- **Double pseudo-rotation identity (`main.tex:295-297`)**:
`M_i * M_i = (1 + 4^{-i}) • R(2 arctan(2^{-i}))`. -/
theorem doublePseudoRot_eq_rot (i : ℕ) :
    pseudoRotMat i * pseudoRotMat i =
      (1 + ((4 : ℝ) ^ i)⁻¹) • rotMat2 (2 * Real.arctan ((2 : ℝ) ^ i)⁻¹) := by
  set u : ℝ := ((2 : ℝ) ^ i)⁻¹
  have hu2 : u ^ 2 = ((4 : ℝ) ^ i)⁻¹ := by
    simp only [u, inv_pow]
    rw [← pow_mul, mul_comm i 2, pow_mul]
    norm_num
  have hden_pos : 0 < 1 + u ^ 2 := by positivity
  have hcos : Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    field_simp
    ring
  have hsin : Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
    rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hsq : √(1 + u ^ 2) * √(1 + u ^ 2) = 1 + u ^ 2 := Real.mul_self_sqrt hden_pos.le
    calc
      2 * (u / √(1 + u ^ 2)) * (1 / √(1 + u ^ 2))
          = 2 * u / (√(1 + u ^ 2) * √(1 + u ^ 2)) := by ring
      _ = 2 * u / (1 + u ^ 2) := by rw [hsq]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [pseudoRotMat, rotMat2, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      Fin.sum_univ_two, smul_eq_mul, ← hu2, hcos, hsin, u] <;>
    field_simp <;> ring

/-- **SWAP conjugation (Steps 2 and 4, `main.tex:293, 354`)**:
conjugating `M_i^2` by `swapMat` reverses the rotation angle to `-2 arctan(2^{-i})`. -/
theorem swap_doublePseudoRot_swap_eq (i : ℕ) :
    swapMat * (pseudoRotMat i * pseudoRotMat i) * swapMat =
      (1 + ((4 : ℝ) ^ i)⁻¹) • rotMat2 (-(2 * Real.arctan ((2 : ℝ) ^ i)⁻¹)) := by
  rw [doublePseudoRot_eq_rot, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [swapMat, rotMat2, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_neg, Real.sin_neg]

/-- **Step 6 controlled-negation angle update (`main.tex:388-391`)**:
`(-1)^d ((-1)^d θ + α) = θ + (-1)^d α`. -/
theorem step6_angle_update (d : Bool) (θ α : ℝ) :
    let s : ℝ := if d then -1 else 1
    s * (s * θ + α) = θ + s * α := by
  cases d
  · simp
  · simp; ring

/-! ### Modified Step 1 direction bit (`main.tex:290-292, 343-350`) -/

/-- Sign bit `s(z) = true` iff `z < 0` (`main.tex:343`). -/
noncomputable def signBit (z : ℝ) : Bool :=
  decide (z < 0)

/-- The boolean function computed by Section 5 Step 1's four-gate sequence (two Toffoli gates and
two CNOT gates on `(s(x), s(y), s(t - y))`, `main.tex:345-350`):
`d = (s_x ∧ s_t) ⊕ (s_x ∧ s_y) ⊕ s_x ⊕ s_t`. -/
def step1Bool (sx sy st : Bool) : Bool :=
  (((sx && st) ^^ (sx && sy)) ^^ sx) ^^ st

/-- Direction bit `d_i` computed by Step 1 on real coordinates `(x, y, t)`. -/
noncomputable def step1DirBit (x y t : ℝ) : Bool :=
  step1Bool (signBit x) (signBit y) (signBit (t - y))

/-- Truth-table simplification of Step 1's Toffoli/CNOT formula:
when `x ≥ 0` (`sx = false`), `d = st` (`t < y`); when `x < 0` (`sx = true`), `d = !sy` (`y ≥ 0`). -/
theorem step1Bool_eq (sx sy st : Bool) :
    step1Bool sx sy st = if sx then !sy else st := by
  cases sx <;> cases sy <;> cases st <;> rfl

/-- **Quadrant-safe correctness of Step 1 (`main.tex:270, 290-292, 343-350`)**:
for any radius `K > 0`, current angle `φ ∈ (-π, π)`, and target angle `θ ∈ [-π/2, π/2]`,
`step1DirBit (K cos φ) (K sin φ) (K sin θ) = decide (θ < φ)`.
In particular, it correctly directs clockwise rotation (`true`) in Quadrant II (`φ ∈ (π/2, π)`)
and counterclockwise rotation (`false`) in Quadrant III (`φ ∈ (-π, -π/2)`). -/
theorem step1DirBit_eq_decide_gt {K φ θ : ℝ} (hK : 0 < K)
    (hφ1 : -Real.pi < φ) (hφ2 : φ < Real.pi)
    (hθ1 : -(Real.pi / 2) ≤ θ) (hθ2 : θ ≤ Real.pi / 2) :
    step1DirBit (K * Real.cos φ) (K * Real.sin φ) (K * Real.sin θ) = decide (θ < φ) := by
  unfold step1DirBit signBit
  rw [step1Bool_eq]
  by_cases hcos : K * Real.cos φ < 0
  · -- Left half-plane: `cos φ < 0`, so either `φ ∈ (π/2, π)` or `φ ∈ (-π, -π/2)`
    simp only [decide_eq_true hcos, ↓reduceIte]
    have hcos_neg : Real.cos φ < 0 := by nlinarith
    rcases lt_or_ge φ 0 with hφ_neg | hφ_nonneg
    · -- Quadrant III: `-π < φ < -π/2`, so `sin φ < 0` and `φ < θ`
      have hφ_lt : φ < -(Real.pi / 2) := by
        by_contra hge
        push Not at hge
        have : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨hge, by linarith [Real.pi_pos]⟩
        linarith
      have hsin_neg : Real.sin φ < 0 := by
        have hpos : 0 < Real.sin (-φ) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hpos
        linarith
      have hKsin : K * Real.sin φ < 0 := mul_neg_of_pos_of_neg hK hsin_neg
      have hnotgt : ¬ (θ < φ) := by linarith
      simp [hKsin, hnotgt]
    · -- Quadrant II: `π/2 < φ < π`, so `sin φ > 0` and `θ < φ`
      have hφ_gt : Real.pi / 2 < φ := by
        by_contra hle
        push Not at hle
        have : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle⟩
        linarith
      have hsin_pos : 0 < Real.sin φ :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hφ2
      have hKsin : ¬ (K * Real.sin φ < 0) := by
        have : 0 < K * Real.sin φ := mul_pos hK hsin_pos
        linarith
      have hgt : θ < φ := by linarith
      simp [hKsin, hgt]
  · -- Right half-plane: `cos φ ≥ 0`, so `φ ∈ [-π/2, π/2]`
    simp only [decide_eq_false hcos, Bool.false_eq_true, ↓reduceIte]
    have hcos_nonneg : 0 ≤ Real.cos φ := by nlinarith
    have hφ_lo : -(Real.pi / 2) ≤ φ := by
      by_contra hlt
      push Not at hlt
      have hcos_neg : Real.cos φ < 0 := by
        have hpos : 0 < Real.cos (φ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_add_pi] at hpos
        linarith
      linarith
    have hφ_hi : φ ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hcos_neg : Real.cos φ < 0 := by
        have hpos : 0 < Real.cos (φ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_pi] at hpos
        linarith
      linarith
    have hiff : K * Real.sin θ - K * Real.sin φ < 0 ↔ θ < φ := by
      have h1 : K * Real.sin θ - K * Real.sin φ < 0 ↔ Real.sin θ < Real.sin φ := by
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
      rw [h1]
      exact Real.strictMonoOn_sin.lt_iff_lt ⟨hθ1, hθ2⟩ ⟨hφ_lo, hφ_hi⟩
    exact decide_eq_decide.mpr hiff

/-! ### Arctangent tail inequalities for CORDIC convergence -/

/-- Elementary upper bound `arctan x ≤ x` for `0 ≤ x`. -/
theorem arctan_le_self {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt g (1 - (1 + t ^ 2)⁻¹) t := fun t ↦
    (hasDerivAt_id t).sub (Real.hasDerivAt_arctan' t)
  have hmono : Monotone g := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith
    have hinv : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  have h0 : g 0 ≤ g x := hmono hx
  simp only [g, Real.arctan_zero, sub_zero] at h0
  linarith

/-- Strict concavity doubling bound: `arctan (2 u) < 2 arctan u` for `0 < u < 1`. -/
theorem arctan_two_mul_lt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.arctan (2 * u) < 2 * Real.arctan u := by
  rw [Real.two_mul_arctan (by linarith) hu1, Real.arctan_lt_arctan_iff]
  have hden : 0 < 1 - u ^ 2 := by nlinarith
  have hu3 : 0 < u ^ 3 := by positivity
  rw [lt_div_iff₀ hden]
  nlinarith

/-- Infinite CORDIC half-angle tail `∑_{k=0}^∞ arctan(2^{-(i+k)})`. -/
noncomputable def tailArctan (i : ℕ) : ℝ :=
  ∑' k : ℕ, Real.arctan ((2 : ℝ) ^ (i + k))⁻¹

theorem summable_arctan_two_pow (i : ℕ) :
    Summable (fun k : ℕ ↦ Real.arctan ((2 : ℝ) ^ (i + k))⁻¹) := by
  refine Summable.of_nonneg_of_le (fun k ↦ Real.arctan_nonneg.mpr (by positivity))
    (fun k ↦ ?_) ((summable_geometric_two).mul_left ((2 : ℝ) ^ i)⁻¹)
  calc
    Real.arctan ((2 : ℝ) ^ (i + k))⁻¹
        ≤ ((2 : ℝ) ^ (i + k))⁻¹ := arctan_le_self (by positivity)
    _ = ((2 : ℝ) ^ i)⁻¹ * ((1 / 2 : ℝ) ^ k) := by
        rw [pow_add, mul_inv, one_div, inv_pow]

theorem tailArctan_eq_add_succ (i : ℕ) :
    tailArctan i = Real.arctan ((2 : ℝ) ^ i)⁻¹ + tailArctan (i + 1) := by
  unfold tailArctan
  rw [(summable_arctan_two_pow i).tsum_eq_zero_add]
  simp only [add_zero]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [show i + (k + 1) = i + 1 + k by omega]

theorem tailArctan_le (i : ℕ) :
    tailArctan i ≤ 2 * ((2 : ℝ) ^ i)⁻¹ := by
  unfold tailArctan
  have hle : ∀ k : ℕ, Real.arctan ((2 : ℝ) ^ (i + k))⁻¹ ≤
      ((2 : ℝ) ^ i)⁻¹ * (1 / 2 : ℝ) ^ k := fun k ↦ by
    calc
      Real.arctan ((2 : ℝ) ^ (i + k))⁻¹
          ≤ ((2 : ℝ) ^ (i + k))⁻¹ := arctan_le_self (by positivity)
      _ = ((2 : ℝ) ^ i)⁻¹ * (1 / 2 : ℝ) ^ k := by
          rw [pow_add, mul_inv, one_div, inv_pow]
  calc
    ∑' k : ℕ, Real.arctan ((2 : ℝ) ^ (i + k))⁻¹
        ≤ ∑' k : ℕ, ((2 : ℝ) ^ i)⁻¹ * (1 / 2 : ℝ) ^ k :=
      (summable_arctan_two_pow i).tsum_le_tsum hle
        ((summable_geometric_two).mul_left ((2 : ℝ) ^ i)⁻¹)
    _ = ((2 : ℝ) ^ i)⁻¹ * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = ((2 : ℝ) ^ i)⁻¹ * 2 := by rw [tsum_geometric_two]
    _ = 2 * ((2 : ℝ) ^ i)⁻¹ := mul_comm _ _

/-- **CORDIC convergence condition**: `arctan(2^{-i}) < ∑_{k=i+1}^∞ arctan(2^{-k})` for every
`i : ℕ`. At `i = 0`, this gives `π / 4 < tailArctan 1`. -/
theorem arctan_two_pow_lt_tailArctan (i : ℕ) :
    Real.arctan ((2 : ℝ) ^ i)⁻¹ < tailArctan (i + 1) := by
  have hstep : ∀ j : ℕ, Real.arctan ((2 : ℝ) ^ j)⁻¹ / 2 ≤ Real.arctan ((2 : ℝ) ^ (j + 1))⁻¹ := by
    intro j
    have hu0 : (0 : ℝ) < ((2 : ℝ) ^ (j + 1))⁻¹ := by positivity
    have hu1 : ((2 : ℝ) ^ (j + 1))⁻¹ < 1 := by
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (j + 1) := by
        calc
          (1 : ℝ) < 2 := by norm_num
          _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact inv_lt_one_of_one_lt₀ h2
    have h2u : 2 * ((2 : ℝ) ^ (j + 1))⁻¹ = ((2 : ℝ) ^ j)⁻¹ := by
      rw [pow_succ, mul_inv]
      ring
    have hlt := arctan_two_mul_lt hu0 hu1
    rw [h2u] at hlt
    linarith
  have hgeom : ∀ k : ℕ, Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 2 : ℝ) ^ k ≤
      Real.arctan ((2 : ℝ) ^ (i + 1 + k))⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      calc
        Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 2 : ℝ) ^ (r + 1)
            = (Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 2 : ℝ) ^ r) / 2 := by
              rw [pow_succ]; ring
        _ ≤ Real.arctan ((2 : ℝ) ^ (i + 1 + r))⁻¹ / 2 := by gcongr
        _ ≤ Real.arctan ((2 : ℝ) ^ (i + 1 + r + 1))⁻¹ := hstep (i + 1 + r)
  have hsum_ge : 2 * Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ ≤ tailArctan (i + 1) := by
    calc
      2 * Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹
          = Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
            rw [tsum_geometric_two, mul_comm]
      _ = ∑' k : ℕ, Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ * (1 / 2 : ℝ) ^ k := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, Real.arctan ((2 : ℝ) ^ (i + 1 + k))⁻¹ :=
            ((summable_geometric_two).mul_left _).tsum_le_tsum hgeom
              (summable_arctan_two_pow (i + 1))
  have hstrict : Real.arctan ((2 : ℝ) ^ i)⁻¹ < 2 * Real.arctan ((2 : ℝ) ^ (i + 1))⁻¹ := by
    have hu0 : (0 : ℝ) < ((2 : ℝ) ^ (i + 1))⁻¹ := by positivity
    have hu1 : ((2 : ℝ) ^ (i + 1))⁻¹ < 1 := by
      have h2 : (1 : ℝ) < (2 : ℝ) ^ (i + 1) := by
        calc
          (1 : ℝ) < 2 := by norm_num
          _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact inv_lt_one_of_one_lt₀ h2
    have h2u : 2 * ((2 : ℝ) ^ (i + 1))⁻¹ = ((2 : ℝ) ^ i)⁻¹ := by
      rw [pow_succ, mul_inv]; ring
    simpa [h2u] using arctan_two_mul_lt hu0 hu1
  exact lt_of_lt_of_le hstrict hsum_ge

/-- Strict upper bound `∑_{j=1}^k 2 arctan(2^{-j}) < 2` ensuring that CORDIC angles never
escape `(-2, 2) ⊂ (-π, π)`. -/
theorem sum_two_arctan_lt_two (k : ℕ) :
    ∑ j ∈ Icc 1 k, 2 * Real.arctan ((2 : ℝ) ^ j)⁻¹ < 2 := by
  have hgeom : ∑ j ∈ Icc 1 k, 2 * ((2 : ℝ) ^ j)⁻¹ = 2 - 2 * ((2 : ℝ) ^ k)⁻¹ := by
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih, pow_succ]
      field_simp
      ring
  have hle : ∑ j ∈ Icc 1 k, 2 * Real.arctan ((2 : ℝ) ^ j)⁻¹ ≤
      ∑ j ∈ Icc 1 k, 2 * ((2 : ℝ) ^ j)⁻¹ := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (arctan_le_self (by positivity)) (by norm_num)
  have hpos : (0 : ℝ) < 2 * ((2 : ℝ) ^ k)⁻¹ := by positivity
  linarith

/-! ### Exact CORDIC Arcsine Algorithm (Algorithm 1) and Convergence -/

/-- State of exact infinite-precision CORDIC for arcsine (Algorithm 1, `main.tex:286-304`):
current vector `(x, y)`, stretched target `t`, and accumulated angle `θ`. -/
@[ext]
structure CordicState where
  /-- Current vector `x`-coordinate. -/
  x : ℝ
  /-- Current vector `y`-coordinate. -/
  y : ℝ
  /-- Stretched target height `t_i = K_{i-1} t`. -/
  t : ℝ
  /-- Accumulated angle approximation `θ_i`. -/
  θ : ℝ

/-- Initial state of Algorithm 1 on target input `t ∈ [-1, 1]`: `(x, y, t, θ) = (1, 0, t, 0)`. -/
def cordicInit (t : ℝ) : CordicState :=
  ⟨1, 0, t, 0⟩

/-- One iteration `i ≥ 1` of Algorithm 1 (Steps 1--6, `main.tex:290-304`):
compute direction bit `d_i`, apply the direction-controlled double pseudo-rotation with stretch
`1 + 4^{-i}`, stretch `t` by `1 + 4^{-i}`, and update `θ` by `(-1)^{d_i} · 2 arctan(2^{-i})`. -/
noncomputable def cordicStep (i : ℕ) (s : CordicState) : CordicState :=
  let d := step1DirBit s.x s.y s.t
  let α := 2 * Real.arctan ((2 : ℝ) ^ i)⁻¹
  let σ : ℝ := if d then -1 else 1
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    if d then swapMat * (pseudoRotMat i * pseudoRotMat i) * swapMat
    else pseudoRotMat i * pseudoRotMat i
  let v : Fin 2 → ℝ := fun k ↦ if k = 0 then s.x else s.y
  let v' := M.mulVec v
  ⟨v' 0, v' 1, (1 + ((4 : ℝ) ^ i)⁻¹) * s.t, s.θ + σ * α⟩

/-- State after `k` iterations (`i = 1, 2, ..., k`) of Algorithm 1 on input `t`. -/
noncomputable def cordicIter (t : ℝ) : ℕ → CordicState
  | 0 => cordicInit t
  | k + 1 => cordicStep (k + 1) (cordicIter t k)

/-- The `j`-th CORDIC direction bit `d_j^{(t)}` (`j ≥ 1`) generated by Algorithm 1 on `t`. -/
noncomputable def cordicDirBit (t : ℝ) (j : ℕ) : Bool :=
  let s := cordicIter t (j - 1)
  step1DirBit s.x s.y s.t

/-- Helper: applying `rotMat2 α` to `(K cos φ, K sin φ)` yields `(K cos(φ + α), K sin(φ + α))`. -/
private theorem rotMat2_mulVec_polar (K φ α : ℝ) :
    let v : Fin 2 → ℝ := fun k ↦ if k = 0 then K * Real.cos φ else K * Real.sin φ
    ((rotMat2 α).mulVec v 0 = K * Real.cos (φ + α)) ∧
    ((rotMat2 α).mulVec v 1 = K * Real.sin (φ + α)) := by
  constructor <;>
    simp [rotMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;>
    ring

/-- **Full inductive invariant and convergence of Algorithm 1 (`main.tex:286-288, 314-319`)**:
for any `t ∈ [-1, 1]` and any `k : ℕ`, after `k` iterations of Algorithm 1:
1. Polar representation: `x = K_k cos θ_k`, `y = K_k sin θ_k`, `t_k = K_k t`
   where `K_k = cordicStretch k`.
2. Angle sum representation: `θ_k = ∑_{j=1}^k (-1)^{d_j} 2 arctan(2^{-j})`.
3. Bounded angle: `|θ_k| ≤ ∑_{j=1}^k 2 arctan(2^{-j}) < 2 < π`.
4. Error bound: `|θ_k - arcsin t| ≤ 2 · tailArctan (k + 1) ≤ 2 · 2^{-k}`. -/
theorem cordicIter_invariant {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (k : ℕ) :
    let s := cordicIter t k
    s.x = cordicStretch k * Real.cos s.θ ∧
    s.y = cordicStretch k * Real.sin s.θ ∧
    s.t = cordicStretch k * t ∧
    s.θ = ∑ j ∈ Icc 1 k, (if cordicDirBit t j then (-1 : ℝ) else 1) *
        (2 * Real.arctan ((2 : ℝ) ^ j)⁻¹) ∧
    |s.θ| ≤ ∑ j ∈ Icc 1 k, 2 * Real.arctan ((2 : ℝ) ^ j)⁻¹ ∧
    |s.θ - Real.arcsin t| ≤ 2 * tailArctan (k + 1) := by
  induction k with
  | zero =>
    simp only [cordicIter, cordicInit, cordicStretch_zero, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, one_mul, Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      abs_zero, le_refl, zero_sub, abs_neg, true_and]
    have hpi : |Real.arcsin t| ≤ Real.pi / 2 :=
      abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin t, Real.arcsin_le_pi_div_two t⟩
    have htail : Real.pi / 4 < tailArctan 1 := by
      simpa [Real.arctan_one] using arctan_two_pow_lt_tailArctan 0
    linarith
  | succ m ih =>
    obtain ⟨hx, hy, ht, hθsum, hθabs, herr⟩ := ih
    set s := cordicIter t m
    set d := step1DirBit s.x s.y s.t
    set α := 2 * Real.arctan ((2 : ℝ) ^ (m + 1))⁻¹
    have hθ_lt2 : |s.θ| < 2 := lt_of_le_of_lt hθabs (sum_two_arctan_lt_two m)
    have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hφ1 : -Real.pi < s.θ := by linarith [(abs_lt.mp hθ_lt2).1]
    have hφ2 : s.θ < Real.pi := by linarith [(abs_lt.mp hθ_lt2).2]
    have hsin_t : Real.sin (Real.arcsin t) = t := Real.sin_arcsin ht1 ht2
    have hd_eq : d = decide (Real.arcsin t < s.θ) := by
      have ht' : s.t = cordicStretch m * Real.sin (Real.arcsin t) := by rw [ht, hsin_t]
      change step1DirBit s.x s.y s.t = decide (Real.arcsin t < s.θ)
      rw [hx, hy, ht']
      exact step1DirBit_eq_decide_gt (cordicStretch_pos m) hφ1 hφ2
        (Real.neg_pi_div_two_le_arcsin t) (Real.arcsin_le_pi_div_two t)
    have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hdir_last : cordicDirBit t (m + 1) = d := by
      simp [cordicDirBit, s, d]
    have hM_polar :
        let M : Matrix (Fin 2) (Fin 2) ℝ :=
          if d then swapMat * (pseudoRotMat (m + 1) * pseudoRotMat (m + 1)) * swapMat
          else pseudoRotMat (m + 1) * pseudoRotMat (m + 1)
        let v : Fin 2 → ℝ := fun k ↦ if k = 0 then s.x else s.y
        M.mulVec v 0 = cordicStretch (m + 1) * Real.cos (s.θ + (if d then -1 else 1) * α) ∧
        M.mulVec v 1 = cordicStretch (m + 1) * Real.sin (s.θ + (if d then -1 else 1) * α) := by
      dsimp only
      have hv_eq : (fun k : Fin 2 ↦ if k = 0 then s.x else s.y) =
          (fun k : Fin 2 ↦ if k = 0 then cordicStretch m * Real.cos s.θ
            else cordicStretch m * Real.sin s.θ) := by
        ext k; fin_cases k <;> simp [hx, hy]
      rw [hv_eq]
      cases hd : d
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, doublePseudoRot_eq_rot,
          Matrix.smul_mulVec]
        obtain ⟨h0, h1⟩ := rotMat2_mulVec_polar (cordicStretch m) s.θ
          (2 * Real.arctan ((2 : ℝ) ^ (m + 1))⁻¹)
        rw [cordicStretch_succ]
        constructor
        · simp only [Pi.smul_apply, smul_eq_mul, h0, α]; ring
        · simp only [Pi.smul_apply, smul_eq_mul, h1, α]; ring
      · simp only [↓reduceIte, neg_one_mul, swap_doublePseudoRot_swap_eq, Matrix.smul_mulVec]
        obtain ⟨h0, h1⟩ := rotMat2_mulVec_polar (cordicStretch m) s.θ
          (-(2 * Real.arctan ((2 : ℝ) ^ (m + 1))⁻¹))
        rw [cordicStretch_succ]
        constructor
        · simp only [Pi.smul_apply, smul_eq_mul, h0, α]; ring
        · simp only [Pi.smul_apply, smul_eq_mul, h1, α]; ring
    refine ⟨hM_polar.1, hM_polar.2, ?_, ?_, ?_, ?_⟩
    · -- `t` stretch
      change (1 + ((4 : ℝ) ^ (m + 1))⁻¹) * s.t = cordicStretch (m + 1) * t
      rw [ht, cordicStretch_succ]; ring
    · -- `θ` sum
      change s.θ + (if d then -1 else 1) * α = _
      rw [hIcc, Finset.sum_insert (by simp), ← hθsum, hdir_last, add_comm]
    · -- `|θ|` bound
      change |s.θ + (if d then -1 else 1) * α| ≤ _
      rw [hIcc, Finset.sum_insert (by simp)]
      have hα_pos : 0 ≤ α := by
        dsimp only [α]
        exact mul_nonneg (by norm_num) (Real.arctan_nonneg.mpr (by positivity))
      have hterm : |(if d then (-1 : ℝ) else 1) * α| = α := by
        cases d <;> simp [abs_of_nonneg hα_pos]
      calc
        |s.θ + (if d then (-1 : ℝ) else 1) * α|
            ≤ |s.θ| + |(if d then (-1 : ℝ) else 1) * α| := abs_add_le _ _
        _ = |s.θ| + α := by rw [hterm]
        _ ≤ (∑ j ∈ Icc 1 m, 2 * Real.arctan ((2 : ℝ) ^ j)⁻¹) + α := by linarith
        _ = α + ∑ j ∈ Icc 1 m, 2 * Real.arctan ((2 : ℝ) ^ j)⁻¹ := add_comm _ _
    · -- Error recurrence: `|θ_{m+1} - arcsin t| ≤ 2 * tailArctan (m + 2)`
      change |s.θ + (if d then -1 else 1) * α - Real.arcsin t| ≤ 2 * tailArctan (m + 2)
      have htail_split : tailArctan (m + 1) =
          Real.arctan ((2 : ℝ) ^ (m + 1))⁻¹ + tailArctan (m + 2) :=
        tailArctan_eq_add_succ (m + 1)
      have htail_gt : Real.arctan ((2 : ℝ) ^ (m + 1))⁻¹ < tailArctan (m + 2) :=
        arctan_two_pow_lt_tailArctan (m + 1)
      rw [hd_eq]
      by_cases hgt : Real.arcsin t < s.θ
      · simp only [decide_eq_true hgt, ↓reduceIte, neg_one_mul]
        have hupper : s.θ - Real.arcsin t ≤ 2 * tailArctan (m + 1) := (abs_le.mp herr).2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, one_mul]
        have hle : s.θ ≤ Real.arcsin t := not_lt.mp hgt
        have hlower : -(2 * tailArctan (m + 1)) ≤ s.θ - Real.arcsin t := (abs_le.mp herr).1
        exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **CORDIC Arcsine convergence & no-overflow theorem (`main.tex:286-288, 314-319`)**:
for every `t ∈ [-1, 1]` and `n : ℕ`, after `n` iterations of Algorithm 1:
1. `|(cordicIter t n).θ - arcsin t| ≤ 2 / 2^n`,
2. `|x_n|, |y_n|, |t_n| < e^{1/3} < 2` (no fixed-point overflow in `[-2, 2)`). -/
theorem cordicIter_converges {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) (n : ℕ) :
    let s := cordicIter t n
    |s.θ - Real.arcsin t| ≤ 2 * ((2 : ℝ) ^ n)⁻¹ ∧
    |s.x| < 2 ∧ |s.y| < 2 ∧ |s.t| < 2 := by
  obtain ⟨hx, hy, ht, _, _, herr⟩ := cordicIter_invariant ht1 ht2 n
  have hK_pos : 0 < cordicStretch n := cordicStretch_pos n
  have hK_lt : cordicStretch n < 2 := cordicStretch_lt_two n
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htail := tailArctan_le (n + 1)
    have hpow : 2 * (2 * ((2 : ℝ) ^ (n + 1))⁻¹) = 2 * ((2 : ℝ) ^ n)⁻¹ := by
      rw [pow_succ, mul_inv]; ring
    linarith
  · rw [hx, abs_mul, abs_of_pos hK_pos]
    calc
      cordicStretch n * |Real.cos (cordicIter t n).θ|
          ≤ cordicStretch n * 1 := by
            exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hK_pos.le
      _ < 2 := by linarith
  · rw [hy, abs_mul, abs_of_pos hK_pos]
    calc
      cordicStretch n * |Real.sin (cordicIter t n).θ|
          ≤ cordicStretch n * 1 := by
            exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hK_pos.le
      _ < 2 := by linarith
  · rw [ht, abs_mul, abs_of_pos hK_pos]
    have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht1, ht2⟩
    calc
      cordicStretch n * |t| ≤ cordicStretch n * 1 :=
        mul_le_mul_of_nonneg_left ht_abs hK_pos.le
      _ < 2 := by linarith

/-! ### Section 6 Remarks (`\label{remark:asinOFsqrt}` and `\label{rem:discreteBasi}`) -/

/-- **Remark 1 (`\label{remark:asinOFsqrt}`, `main.tex:410-415`)**:
for every `x ∈ [0, 1]`, `arcsin (√x) = arcsin (2 x - 1) / 2 + π / 4`. -/
theorem arcsin_sqrt_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.arcsin (√x) = Real.arcsin (2 * x - 1) / 2 + Real.pi / 4 := by
  set θ := Real.arcsin (√x)
  have hsqrt0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsqrt1 : √x ≤ 1 := by
    calc
      √x ≤ √1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr hsqrt0
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two (√x)
  have hsin : Real.sin θ = √x := Real.sin_arcsin (by linarith) hsqrt1
  have hsin2 : Real.sin (2 * θ - Real.pi / 2) = 2 * x - 1 := by
    rw [Real.sin_sub_pi_div_two, Real.cos_two_mul', hsin, Real.sq_sqrt hx0]
    have hpyth := Real.cos_sq_add_sin_sq θ
    rw [hsin, Real.sq_sqrt hx0] at hpyth
    linarith
  have harcsin : Real.arcsin (2 * x - 1) = 2 * θ - Real.pi / 2 :=
    Real.arcsin_eq_of_sin_eq hsin2 ⟨by linarith, by linarith⟩
  linarith

/-- Consequence of Remark 1 (`main.tex:457-466`): for `x ∈ [0, 1]`,
`cos (π / 4 + arcsin (2 x - 1) / 2) = √(1 - x)` and
`sin (π / 4 + arcsin (2 x - 1) / 2) = √x`. -/
theorem cos_sin_pi_div_four_add_half_arcsin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cos (Real.pi / 4 + Real.arcsin (2 * x - 1) / 2) = √(1 - x) ∧
    Real.sin (Real.pi / 4 + Real.arcsin (2 * x - 1) / 2) = √x := by
  have h := arcsin_sqrt_eq hx0 hx1
  rw [show Real.pi / 4 + Real.arcsin (2 * x - 1) / 2 = Real.arcsin (√x) by linarith]
  have hsqrt1 : √x ≤ 1 := by
    calc
      √x ≤ √1 := Real.sqrt_le_sqrt hx1
      _ = 1 := Real.sqrt_one
  refine ⟨?_, ?_⟩
  · rw [Real.cos_arcsin, Real.sq_sqrt hx0]
  · exact Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) hsqrt1

/-- **Remark 2 (`\label{rem:discreteBasi}`, `main.tex:439-445`)**, Algorithm-1 indexing
(`j = 1, ..., n`): for every `h' ∈ [-1, 1]`,
`|arcsin h' / 2 - ∑_{j=1}^n (-1)^{d_j^{(h')}} arctan(2^{-j})| ≤ 2^{-n}`. -/
theorem cordic_half_arcsin_approx {h' : ℝ} (hh1 : -1 ≤ h') (hh2 : h' ≤ 1) (n : ℕ) :
    |Real.arcsin h' / 2 -
        ∑ j ∈ Icc 1 n, (if cordicDirBit h' j then (-1 : ℝ) else 1) *
          Real.arctan ((2 : ℝ) ^ j)⁻¹| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  obtain ⟨_, _, _, hθsum, _, herr⟩ := cordicIter_invariant hh1 hh2 n
  have hhalf : (cordicIter h' n).θ / 2 =
      ∑ j ∈ Icc 1 n, (if cordicDirBit h' j then (-1 : ℝ) else 1) *
        Real.arctan ((2 : ℝ) ^ j)⁻¹ := by
    rw [hθsum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hhalf, abs_sub_comm]
  have htail := tailArctan_le (n + 1)
  have hpow : 2 * ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [pow_succ, mul_inv]; ring
  have hdiff : |(cordicIter h' n).θ / 2 - Real.arcsin h' / 2| =
      |(cordicIter h' n).θ - Real.arcsin h'| / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hdiff]
  linarith

/-- Half-angle CORDIC state starting from index `j = 0` (`μ_j = arctan(2^{-j})`), matching the
`j = 0, ..., n` indexing written in Remark 2 (`main.tex:442`) and Figure 4 (`main.tex:479-489`). -/
noncomputable def halfAngleFromZero (h' : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let α := halfAngleFromZero h' k
    let d := decide (Real.arcsin h' / 2 < α)
    α + (if d then (-1 : ℝ) else 1) * Real.arctan ((2 : ℝ) ^ k)⁻¹

/-- Direction bit `d_j^{(h')}` for `j ≥ 0` in the `j = 0`-indexed discrete basis of Remark 2
(`main.tex:442`). -/
noncomputable def cordicDirBitFromZero (h' : ℝ) (j : ℕ) : Bool :=
  decide (Real.arcsin h' / 2 < halfAngleFromZero h' j)

/-- **Remark 2 (`\label{rem:discreteBasi}`, `main.tex:439-445`)**, literal `j = 0, ..., n`
indexing: for every `h' : ℝ` (in particular `h' ∈ [-1, 1]`) and `n : ℕ`,
`|arcsin h' / 2 - ∑_{j=0}^n (-1)^{d_j^{(h')}} arctan(2^{-j})| ≤ 2^{-n}`. -/
theorem cordic_half_arcsin_approx_from_zero (h' : ℝ) (n : ℕ) :
    |Real.arcsin h' / 2 -
        ∑ j ∈ range (n + 1), (if cordicDirBitFromZero h' j then (-1 : ℝ) else 1) *
          Real.arctan ((2 : ℝ) ^ j)⁻¹| ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have hinv : ∀ k : ℕ,
      halfAngleFromZero h' k =
        ∑ j ∈ range k, (if cordicDirBitFromZero h' j then (-1 : ℝ) else 1) *
          Real.arctan ((2 : ℝ) ^ j)⁻¹ ∧
      |halfAngleFromZero h' k - Real.arcsin h' / 2| ≤ tailArctan k := by
    intro k
    induction k with
    | zero =>
      simp only [halfAngleFromZero, range_zero, Finset.sum_empty, zero_sub, abs_neg, true_and]
      have h1 : |Real.arcsin h' / 2| ≤ Real.pi / 4 := by
        have hmem := Real.arcsin_mem_Icc h'
        exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have h2 : Real.pi / 4 < tailArctan 0 := by
        rw [tailArctan_eq_add_succ 0]
        have hpos : 0 < tailArctan 1 :=
          lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ Real.pi / 4)
            (by simpa [Real.arctan_one] using arctan_two_pow_lt_tailArctan 0)
        simp only [pow_zero, inv_one, Real.arctan_one]
        linarith
      linarith
    | succ r ih =>
      obtain ⟨hsum, herr⟩ := ih
      constructor
      · rw [Finset.sum_range_succ, ← hsum]
        rfl
      · change |halfAngleFromZero h' r +
            (if decide (Real.arcsin h' / 2 < halfAngleFromZero h' r) then (-1 : ℝ) else 1) *
              Real.arctan ((2 : ℝ) ^ r)⁻¹ - Real.arcsin h' / 2| ≤ tailArctan (r + 1)
        have hsplit := tailArctan_eq_add_succ r
        have hlt := arctan_two_pow_lt_tailArctan r
        by_cases hgt : Real.arcsin h' / 2 < halfAngleFromZero h' r
        · simp only [decide_eq_true hgt, ↓reduceIte, neg_one_mul]
          have hup := (abs_le.mp herr).2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · simp only [decide_eq_false hgt, Bool.false_eq_true, ↓reduceIte, one_mul]
          have hlo := (abs_le.mp herr).1
          have hle : halfAngleFromZero h' r ≤ Real.arcsin h' / 2 := not_lt.mp hgt
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨hsum, herr⟩ := hinv (n + 1)
  rw [← hsum, abs_sub_comm]
  have htail := tailArctan_le (n + 1)
  have hpow : 2 * ((2 : ℝ) ^ (n + 1))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [pow_succ, mul_inv]; ring
  linarith

end Papers.arxiv_2411_14434

end
