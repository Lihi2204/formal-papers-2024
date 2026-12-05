module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Averkov, Tatiana Belova, Gregory
   Emdin, Mikhail Goncharov, Viktoriia Krivogornitsyna, Alexander S. Kulikov, Fedor Kurmazov,
   Daniil Levtsov, Georgie Levtsov, Vsevolod Vaskin, Aleksey Vorobiev, "Cirbo: A New Tool for
   Boolean Circuit Analysis and Synthesis", arXiv:2412.14933, https://arxiv.org/abs/2412.14933.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14933.SymmetricSum

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Building Blocks for Grade-School Binary Division (`arXiv:2412.14933`, §4.1.4)

This module formalizes the arithmetic bit-slice lemmas, overflow-prefix dynamic programming,
size-3 if-then-else multiplexers, and combined compare-and-subtract circuits used in Section 4.1.4
of `arXiv:2412.14933` (`main.tex:856-900`), together with the verified Case-1 formalization note
counterexamples and sharp repair for `main.tex:884-890, 898`.

## Main definitions

* `lowSlice`, `highSlice`, `replaceHigh`: lower `k`-bit and upper `(n - i)`-bit slices.
* `literalDivP`, `divOverflowFlag`: the literal formula from `main.tex:888-890` and its sharp
  repaired overflow flag `q_k = ⋁_{j = k}^{n - 1} y_j`.
* `divSuffixOrXAIG`: dynamic-programming suffix-OR circuit of binary-gate size `k - 1`.
* `iteCircuitXAIG`, `iteCircuitAIG`, `iteVecXAIG`: size-3 single-bit and size-`3k` vectorized
  if-then-else circuits (`main.tex:899`).
* `compareSubCircuitXAIG`: combined compare-and-subtract circuit of binary-gate size `5k - 3`
  (for `k ≥ 1`, `≤ 5k`) (`main.tex:894-898`).

## Main results

* `div_step_ge_iff`: `2^i * Y ≤ X' ↔ Y < 2^(n - i) ∧ int(x'_i..x'_{n-1}) ≥ int(y_0..y_{n-i-1})`.
* `div_upper_bits_disjunction_counterexample`, `div_dp_literal_counterexample`: verified Case-1
  counterexamples for `main.tex:884-890, 898`.
* `divOverflowFlag_eq_false_iff`: sharp repair `¬q_{n - i} ↔ Y < 2^(n - i)`.
* `compareSubCircuitXAIG_borrow_eq_false_iff`, `compareSubCircuitXAIG_diff_of_le`: combined
  comparison-and-subtraction correctness.
-/

public section

namespace Papers.arxiv_2412_14933

open Cslib Cslib.BitString Cslib.Circuits

/-! ### Bit-Slice Arithmetic and Grade-School Division Equivalence (`main.tex:881-883`) -/

/-- Lower `k` bits `(x_0, ..., x_{k-1})` of an `n`-bit string `x` (`k ≤ n`). -/
@[expose] def lowSlice {n : ℕ} (x : BitString n) (k : ℕ) (hk : k ≤ n) : BitString k :=
  fun j => x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Entrywise characterization of `lowSlice`. -/
theorem lowSlice_apply {n : ℕ} (x : BitString n) (k : ℕ) (hk : k ≤ n) (j : Fin k) :
    lowSlice x k hk j = x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ :=
  rfl

/-- Upper `n - i` bits `(x_i, ..., x_{n-1})` of an `n`-bit string `x` (`i ≤ n`). -/
@[expose] def highSlice {n : ℕ} (x : BitString n) (i : ℕ) (hi : i ≤ n) : BitString (n - i) :=
  fun j => x ⟨i + j.val, by omega⟩

/-- Entrywise characterization of `highSlice`. -/
theorem highSlice_apply {n : ℕ} (x : BitString n) (i : ℕ) (hi : i ≤ n) (j : Fin (n - i)) :
    highSlice x i hi j = x ⟨i + j.val, by omega⟩ :=
  rfl

/-- Splitting an `n`-bit integer at bit position `i ≤ n`:
`int(x) = int(x_0..x_{i-1}) + 2^i * int(x_i..x_{n-1})`. -/
theorem natOfBits_split_slice {n : ℕ} (x : BitString n) (i : ℕ) (hi : i ≤ n) :
    natOfBits x = natOfBits (lowSlice x i hi) + 2 ^ i * natOfBits (highSlice x i hi) := by
  have hadd : i + (n - i) = n := by omega
  rw [natOfBits_eq_sum, natOfBits_eq_sum, natOfBits_eq_sum]
  have hsum :
      ∑ j : Fin n, (x j).toNat * 2 ^ j.val =
        ∑ j : Fin (i + (n - i)), (x (Fin.cast hadd j)).toNat * 2 ^ j.val := by
    refine Fintype.sum_equiv (finCongr hadd.symm) _ _ fun j => ?_
    simp
  rw [hsum, Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hidx : Fin.cast hadd (Fin.natAdd i j) = ⟨i + j.val, by omega⟩ := by ext; simp
  rw [hidx]
  simp only [Fin.val_natAdd, highSlice, pow_add]
  ring

/-- Replacing the upper `n - i` bits of `x` by `u` while keeping the lower `i` bits unchanged. -/
@[expose] def replaceHigh {n : ℕ} (x : BitString n) (i : ℕ) (u : BitString (n - i)) :
    BitString n :=
  fun j => if h : j.val < i then x j else u ⟨j.val - i, by omega⟩

/-- Entrywise characterization of `replaceHigh`. -/
theorem replaceHigh_apply {n : ℕ} (x : BitString n) (i : ℕ) (u : BitString (n - i)) (j : Fin n) :
    replaceHigh x i u j = if _h : j.val < i then x j else u ⟨j.val - i, by omega⟩ :=
  rfl

/-- Integer value of `replaceHigh x i u`: `int(lowSlice x i) + 2^i * int(u)`. -/
theorem natOfBits_replaceHigh {n : ℕ} (x : BitString n) (i : ℕ) (hi : i ≤ n)
    (u : BitString (n - i)) :
    natOfBits (replaceHigh x i u) = natOfBits (lowSlice x i hi) + 2 ^ i * natOfBits u := by
  rw [natOfBits_split_slice (replaceHigh x i u) i hi]
  congr 1
  · congr 1
    funext j
    simp only [lowSlice, replaceHigh, j.isLt, ↓reduceDIte]
  · congr 2
    funext j
    have hnot : ¬ (i + j.val < i) := by omega
    simp only [highSlice, replaceHigh, hnot, ↓reduceDIte]
    congr 1
    ext
    simp

/-- An `n`-bit string `y` satisfies `int(y) < 2^k` (`k ≤ n`) iff all bits at indices `j ≥ k` are
`false`. -/
theorem natOfBits_lt_two_pow_iff {n : ℕ} (y : BitString n) (k : ℕ) (hk : k ≤ n) :
    natOfBits y < 2 ^ k ↔ ∀ j : Fin n, k ≤ j.val → y j = false := by
  have hsplit := natOfBits_split_slice y k hk
  have hlow : natOfBits (lowSlice y k hk) < 2 ^ k := natOfBits_lt _
  constructor
  · intro hlt j hj
    have hhigh0 : natOfBits (highSlice y k hk) = 0 := by
      by_contra hne
      have hge1 : 1 ≤ natOfBits (highSlice y k hk) := Nat.pos_of_ne_zero hne
      have hge : 2 ^ k ≤ 2 ^ k * natOfBits (highSlice y k hk) :=
        Nat.le_mul_of_pos_right _ hge1
      omega
    have hzero : highSlice y k hk = fun _ => false := by
      apply natOfBits_injective
      rw [hhigh0, natOfBits_false]
    have hval := congrFun hzero ⟨j.val - k, by omega⟩
    have heq : (⟨k + (j.val - k), by omega⟩ : Fin n) = j := by ext; dsimp; omega
    simpa only [highSlice, heq] using hval
  · intro hall
    have hzero : highSlice y k hk = fun _ => false := by
      funext t
      exact hall ⟨k + t.val, by omega⟩ (Nat.le_add_right k t.val)
    rw [hsplit, hzero, natOfBits_false, mul_zero, add_zero]
    exact hlow

/-- When `int(y) < 2^k` (`k ≤ n`), `int(y)` equals `int(lowSlice y k)`. -/
theorem natOfBits_eq_lowSlice_of_lt {n : ℕ} (y : BitString n) (k : ℕ) (hk : k ≤ n)
    (hlt : natOfBits y < 2 ^ k) :
    natOfBits y = natOfBits (lowSlice y k hk) := by
  have hall := (natOfBits_lt_two_pow_iff y k hk).mp hlt
  have hzero : highSlice y k hk = fun _ => false := by
    funext t
    exact hall ⟨k + t.val, by omega⟩ (Nat.le_add_right k t.val)
  rw [natOfBits_split_slice y k hk, hzero, natOfBits_false, mul_zero, add_zero]

/-- **Grade-school division step equivalence (`main.tex:881-883`)**:
for any `n`-bit strings `x', y` and bit position `i < n`,
`2^i * int(y) ≤ int(x') ↔ int(y) < 2^(n - i) ∧ int(y_0..y_{n-i-1}) ≤ int(x'_i..x'_{n-1})`. -/
theorem div_step_ge_iff {n : ℕ} (x' y : BitString n) (i : ℕ) (hi : i < n) :
    2 ^ i * natOfBits y ≤ natOfBits x' ↔
      natOfBits y < 2 ^ (n - i) ∧
        natOfBits (lowSlice y (n - i) (Nat.sub_le n i)) ≤
          natOfBits (highSlice x' i hi.le) := by
  have hsplit := natOfBits_split_slice x' i hi.le
  have hlow : natOfBits (lowSlice x' i hi.le) < 2 ^ i := natOfBits_lt _
  have hxlt : natOfBits x' < 2 ^ i * 2 ^ (n - i) := by
    rw [← pow_add, show i + (n - i) = n by omega]
    exact natOfBits_lt x'
  constructor
  · intro hge
    have hylt : natOfBits y < 2 ^ (n - i) := by
      have hmul : 2 ^ i * natOfBits y < 2 ^ i * 2 ^ (n - i) := lt_of_le_of_lt hge hxlt
      exact (Nat.mul_lt_mul_left (Nat.two_pow_pos i)).mp hmul
    refine ⟨hylt, ?_⟩
    rw [← natOfBits_eq_lowSlice_of_lt y (n - i) (Nat.sub_le n i) hylt]
    have hstrict : 2 ^ i * natOfBits y < 2 ^ i * (natOfBits (highSlice x' i hi.le) + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    have hlt1 := (Nat.mul_lt_mul_left (Nat.two_pow_pos i)).mp hstrict
    omega
  · rintro ⟨hylt, hle⟩
    rw [← natOfBits_eq_lowSlice_of_lt y (n - i) (Nat.sub_le n i) hylt] at hle
    have hmul : 2 ^ i * natOfBits y ≤ 2 ^ i * natOfBits (highSlice x' i hi.le) :=
      Nat.mul_le_mul_left (2 ^ i) hle
    omega

/-! ### Case-1 Formalization Note: Overflow Disjunction & DP (`main.tex:884-890, 898`) -/

/-- **Case-1 counterexample 1 (`main.tex:884-885`)**: the disjunction `⋁_{j = n - i}^{n - 1} ¬y_j`
is NOT equivalent to `Y < 2^(n - i)` (the true condition is the conjunction
`⋀_{j = n - i}^{n - 1} ¬y_j = ¬(⋁_{j = n - i}^{n - 1} y_j)`). At `n = 4, i = 2, y = (0,0,1,0)`
(`Y = 4`), `Y < 2^2` is false whereas `¬y_2 ∨ ¬y_3 = true`. -/
theorem div_upper_bits_disjunction_counterexample :
    ∃ y : BitString 4,
      ¬ ((natOfBits y < 2 ^ (4 - 2)) ↔ (∃ j : Fin 4, 4 - 2 ≤ j.val ∧ y j = false)) := by
  refine ⟨![false, false, true, false], ?_⟩
  decide

/-- The literal recurrence `p_{n - 1} = ¬y_{n - 1}`, `p_i = p_{i + 1} ∨ ¬y_i` from `main.tex:890`
(computing `⋁_{j = i}^{n - 1} ¬y_j`). -/
@[expose] def literalDivP {n : ℕ} (y : BitString n) (i : ℕ) : Bool :=
  decide (∃ j : Fin n, i ≤ j.val ∧ y j = false)

/-- `literalDivP` satisfies the literal base case `p_{n - 1} = ¬y_{n - 1}` of `main.tex:890`. -/
theorem literalDivP_last {n : ℕ} (hn : 0 < n) (y : BitString n) :
    literalDivP y (n - 1) = !y ⟨n - 1, by omega⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp only [literalDivP, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨j, hj, hyj⟩
    have heq : j = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    exact heq ▸ hyj
  · intro h
    exact ⟨⟨n - 1, by omega⟩, le_rfl, h⟩

/-- `literalDivP` satisfies the literal step `p_i = p_{i + 1} ∨ ¬y_i` of `main.tex:890`. -/
theorem literalDivP_step {n : ℕ} (y : BitString n) (i : ℕ) (hi : i < n) :
    literalDivP y i = (literalDivP y (i + 1) || !y ⟨i, hi⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [literalDivP, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨j, hj, hyj⟩
    by_cases heq : j.val = i
    · right
      have : j = ⟨i, hi⟩ := Fin.ext heq
      exact this ▸ hyj
    · left
      exact ⟨j, by omega, hyj⟩
  · rintro (⟨j, hj, hyj⟩ | h)
    · exact ⟨j, by omega, hyj⟩
    · exact ⟨⟨i, hi⟩, le_rfl, h⟩

/-- **Case-1 counterexample 2 (`main.tex:888-890, 898`)**: using the literal DP `p_i` in
`z_i = ¬c_i ∧ ¬p_i` tests `¬p_i = ⋀_{j = i}^{n - 1} y_j` instead of `Y < 2^(n - i)`. At
`n = 2, i = 1, y = (1, 0)` (`Y = 1`), `Y < 2^1` holds yet `¬p_1 = false`. -/
theorem div_dp_literal_counterexample :
    ∃ y : BitString 2,
      ¬ ((!literalDivP y 1 = true) ↔ natOfBits y < 2 ^ (2 - 1)) := by
  refine ⟨![true, false], ?_⟩
  decide

/-- **Sharp repair (`main.tex:884-890, 898`)**: the overflow flag `q_k = ⋁_{j = k}^{n - 1} y_j`,
computed backward by `q_n = false` and `q_k = q_{k + 1} ∨ y_k`. -/
@[expose] def divOverflowFlag {n : ℕ} (y : BitString n) (k : ℕ) : Bool :=
  decide (∃ j : Fin n, k ≤ j.val ∧ y j = true)

/-- Truth characterization of `divOverflowFlag`. -/
theorem divOverflowFlag_eq_true_iff {n : ℕ} (y : BitString n) (k : ℕ) :
    divOverflowFlag y k = true ↔ ∃ j : Fin n, k ≤ j.val ∧ y j = true := by
  simp only [divOverflowFlag, decide_eq_true_eq]

/-- Backward DP step for `divOverflowFlag`: `q_k = q_{k + 1} ∨ y_k`. -/
theorem divOverflowFlag_step {n : ℕ} (y : BitString n) (k : ℕ) (hk : k < n) :
    divOverflowFlag y k = (divOverflowFlag y (k + 1) || y ⟨k, hk⟩) := by
  apply Bool.eq_iff_iff.mpr
  simp only [divOverflowFlag, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hyj⟩
    by_cases heq : j.val = k
    · right; exact (Fin.ext heq : j = ⟨k, hk⟩) ▸ hyj
    · left; exact ⟨j, by omega, hyj⟩
  · rintro (⟨j, hj, hyj⟩ | h)
    · exact ⟨j, by omega, hyj⟩
    · exact ⟨⟨k, hk⟩, le_rfl, h⟩

/-- **Repaired overflow condition**: `¬q_k` holds if and only if `int(y) < 2^k` (`k ≤ n`). -/
theorem divOverflowFlag_eq_false_iff {n : ℕ} (y : BitString n) (k : ℕ) (hk : k ≤ n) :
    divOverflowFlag y k = false ↔ natOfBits y < 2 ^ k := by
  rw [natOfBits_lt_two_pow_iff y k hk]
  simp only [divOverflowFlag, decide_eq_false_iff_not, not_exists, not_and,
    Bool.not_eq_true]

/-! ### Suffix-OR Dynamic Programming Circuit in XAIG (`k - 1` Binary Gates) -/

/-- Dynamic-programming suffix-OR circuit in XAIG: on input `x : BitString k`, output `j`
computes `⋁_{t ≥ j} x_t`, using `k - 1` binary gates (`0` for `k ≤ 1`). -/
def divSuffixOrXAIG : (k : ℕ) → Circuit xaigSignature k k
  | 0 => Circuit.id xaigSignature 0
  | 1 => Circuit.id xaigSignature 1
  | k + 2 =>
    let tail : Circuit xaigSignature (k + 2) (k + 1) :=
      (divSuffixOrXAIG (k + 1)).mapInputs Fin.succ
    let stage1 : Circuit xaigSignature (k + 2) (1 + (k + 1)) :=
      (Circuit.wiring xaigSignature (fun _ => (0 : Fin (k + 2)))).append tail
    let orHead : Circuit xaigSignature (1 + (k + 1)) 1 :=
      (xaigAndSigned true true true).mapInputs ![0, 1]
    let keepTail : Circuit xaigSignature (1 + (k + 1)) (k + 1) :=
      Circuit.wiring xaigSignature (Fin.natAdd 1)
    let stage2 : Circuit xaigSignature (1 + (k + 1)) (1 + (k + 1)) :=
      orHead.append keepTail
    let reindex : Fin (k + 2) → Fin (1 + (k + 1)) :=
      Fin.cases (Fin.castAdd (k + 1) 0) (fun j => Fin.natAdd 1 j)
    (stage2.comapOutputs reindex).comp stage1

/-- `divSuffixOrXAIG k` has exact binary-gate size `k - 1`. -/
theorem binarySize_divSuffixOrXAIG : ∀ k : ℕ, binarySize (divSuffixOrXAIG k) = k - 1
  | 0 => by simp [divSuffixOrXAIG]
  | 1 => by simp [divSuffixOrXAIG]
  | k + 2 => by
    have ih := binarySize_divSuffixOrXAIG (k + 1)
    simp only [divSuffixOrXAIG, binarySize_comp, binarySize_comapOutputs, binarySize_append,
      binarySize_mapInputs, binarySize_wiring, binarySize_xaigAndSigned, zero_add, add_zero, ih]
    omega

/-- `divSuffixOrXAIG k` computes `divOverflowFlag x j.val` at every output `j : Fin k`. -/
theorem eval_divSuffixOrXAIG :
    ∀ (k : ℕ) (x : BitString k) (j : Fin k),
      (divSuffixOrXAIG k).eval xaigInterpretation x j = divOverflowFlag x j.val
  | 0, _, j => Fin.elim0 j
  | 1, x, j => by
    fin_cases j
    simp only [divSuffixOrXAIG, Circuit.eval_wiring, Function.comp_id]
    apply Bool.eq_iff_iff.mpr
    simp only [divOverflowFlag, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨0, le_rfl, h⟩
    · rintro ⟨t, _, ht⟩; fin_cases t; exact ht
  | k + 2, x, j => by
    have ih := eval_divSuffixOrXAIG (k + 1) (x ∘ Fin.succ)
    let stage1 : Circuit xaigSignature (k + 2) (1 + (k + 1)) :=
      (Circuit.wiring xaigSignature (fun _ : Fin 1 => (0 : Fin (k + 2)))).append
        ((divSuffixOrXAIG (k + 1)).mapInputs Fin.succ)
    have hst1_0 : stage1.eval xaigInterpretation x (Fin.castAdd (k + 1) 0) = x 0 := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, Circuit.eval_wiring,
        Function.comp_apply]
    have hst1_s (t : Fin (k + 1)) :
        stage1.eval xaigInterpretation x (Fin.natAdd 1 t) =
          divOverflowFlag (x ∘ Fin.succ) t.val := by
      simp only [stage1, Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs]
      exact ih t
    have hshift (m : ℕ) : divOverflowFlag (x ∘ Fin.succ) m = divOverflowFlag x (m + 1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [divOverflowFlag, Function.comp_apply, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, hxt⟩
        exact ⟨t.succ, by simp; omega, hxt⟩
      · rintro ⟨t, ht, hxt⟩
        refine Fin.cases ?_ (fun t' => ?_) t ht hxt
        · intro h0; simp at h0
        · intro hle hxt'; exact ⟨t', by simpa using hle, hxt'⟩
    dsimp only [divSuffixOrXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
    change (((xaigAndSigned true true true).mapInputs ![0, 1]).append
        (Circuit.wiring xaigSignature (Fin.natAdd 1))).eval xaigInterpretation
        (stage1.eval xaigInterpretation x)
        (Fin.cases (Fin.castAdd (k + 1) 0) (fun t => Fin.natAdd 1 t) j) =
      divOverflowFlag x j.val
    refine Fin.cases ?_ (fun t => ?_) j
    · simp only [Fin.cases_zero, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs,
        eval_xaigAndSigned, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h0 : stage1.eval xaigInterpretation x 0 = x 0 := hst1_0
      have h1 : stage1.eval xaigInterpretation x 1 = divOverflowFlag x 1 := by
        have hidx : (1 : Fin (1 + (k + 1))) = Fin.natAdd 1 0 := by
          ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 1 + (k + 1))]
        rw [hidx, hst1_s 0, Fin.val_zero, hshift 0]
      rw [h0, h1, Fin.val_zero, divOverflowFlag_step x 0 (Nat.succ_pos _)]
      have hx0 : x ⟨0, Nat.succ_pos _⟩ = x 0 := rfl
      rw [hx0]
      cases x 0 <;> cases divOverflowFlag x 1 <;> rfl
    · simp only [Fin.cases_succ, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
        Function.comp_apply, hst1_s t, hshift t.val, Fin.val_succ]

/-! ### Size-3 ITE (Multiplexer) Blocks in XAIG and AIG (`main.tex:899`) -/

/-- Size-3 XAIG if-then-else (multiplexer) circuit (`main.tex:899`):
`ite(s, t, e) = e ⊕ (s ∧ (t ⊕ e))`. -/
def iteCircuitXAIG : Circuit xaigSignature 3 1 :=
  let p1 : Program xaigSignature 3 1 := Program.empty.gate ⟨.xor, ![.input 1, .input 2]⟩
  let p2 : Program xaigSignature 3 2 := p1.gate ⟨.and, ![.input 0, .gate 0]⟩
  let p3 : Program xaigSignature 3 3 := p2.gate ⟨.xor, ![.input 2, .gate 1]⟩
  ⟨p3, ![.gate 2]⟩

/-- `iteCircuitXAIG` has exact binary-gate size `3` (`main.tex:899`). -/
@[simp] theorem binarySize_iteCircuitXAIG : binarySize iteCircuitXAIG = 3 := by
  rfl

/-- `iteCircuitXAIG` computes `if s then t else e`. -/
@[simp] theorem eval_iteCircuitXAIG (s t e : Bool) (j : Fin 1) :
    iteCircuitXAIG.eval xaigInterpretation ![s, t, e] j = if s then t else e := by
  fin_cases j
  cases s <;> cases t <;> cases e <;> decide

/-- Size-3 AIG if-then-else (multiplexer) circuit (`main.tex:899`):
`ite(s, t, e) = ¬(¬(s ∧ t) ∧ ¬(¬s ∧ e))`. -/
def iteCircuitAIG : Circuit aigSignature 3 1 :=
  let p1 : Program aigSignature 3 1 := Program.empty.gate ⟨.and, ![.input 0, .input 1]⟩
  let p2 : Program aigSignature 3 2 := p1.gate ⟨.not, ![.input 0]⟩
  let p3 : Program aigSignature 3 3 := p2.gate ⟨.and, ![.gate 1, .input 2]⟩
  let p4 : Program aigSignature 3 4 := p3.gate ⟨.not, ![.gate 0]⟩
  let p5 : Program aigSignature 3 5 := p4.gate ⟨.not, ![.gate 2]⟩
  let p6 : Program aigSignature 3 6 := p5.gate ⟨.and, ![.gate 3, .gate 4]⟩
  let p7 : Program aigSignature 3 7 := p6.gate ⟨.not, ![.gate 5]⟩
  ⟨p7, ![.gate 6]⟩

/-- `iteCircuitAIG` has exact binary-gate size `3` (`main.tex:899`). -/
@[simp] theorem binarySize_iteCircuitAIG : binarySize iteCircuitAIG = 3 := by
  rfl

/-- `iteCircuitAIG` computes `if s then t else e`. -/
@[simp] theorem eval_iteCircuitAIG (s t e : Bool) (j : Fin 1) :
    iteCircuitAIG.eval aigInterpretation ![s, t, e] j = if s then t else e := by
  fin_cases j
  cases s <;> cases t <;> cases e <;> decide

/-! ### Combined Compare-and-Subtract Circuit (`main.tex:894-898`) -/

/-- One-bit full subtractor cell of binary-gate size `5`, obtained from `fullAdderXAIG` by
negating the minuend `a` and the sum bit (`main.tex:895-897`). -/
def subCellXAIG : Circuit xaigSignature 3 2 :=
  let pre : Circuit xaigSignature 3 3 :=
    (xaigNotWire 0).append (Circuit.wiring xaigSignature ![1, 2])
  let post : Circuit xaigSignature 2 2 :=
    (xaigNotWire 0).append (Circuit.wiring xaigSignature ![1])
  post.comp (fullAdderXAIG.comp pre)

/-- `subCellXAIG` has binary-gate size `5`. -/
@[simp] theorem binarySize_subCellXAIG : binarySize subCellXAIG = 5 := by
  simp [subCellXAIG]

/-- Exact arithmetic identity of `subCellXAIG`: `a + 2 * borrowOut = b + borrowIn + diff`. -/
theorem subCellXAIG_arith (a b borrowIn : Bool) :
    a.toNat + 2 * (subCellXAIG.eval xaigInterpretation ![a, b, borrowIn] 1).toNat =
      b.toNat + borrowIn.toNat +
        (subCellXAIG.eval xaigInterpretation ![a, b, borrowIn] 0).toNat := by
  have hpre :
      ((xaigNotWire 0).append (Circuit.wiring xaigSignature ![1, 2])).eval xaigInterpretation
        ![a, b, borrowIn] = ![!a, b, borrowIn] := by
    funext i
    fin_cases i
    · simp only [Circuit.eval_append]
      change Fin.append ((xaigNotWire 0).eval xaigInterpretation ![a, b, borrowIn]) _
        (Fin.castAdd 2 0) = !a
      rw [Fin.append_left, eval_xaigNotWire]; rfl
    · simp only [Circuit.eval_append]
      change Fin.append _ ((Circuit.wiring xaigSignature ![1, 2]).eval xaigInterpretation
        ![a, b, borrowIn]) (Fin.natAdd 1 0) = b
      rw [Fin.append_right, Circuit.eval_wiring]; rfl
    · simp only [Circuit.eval_append]
      change Fin.append _ ((Circuit.wiring xaigSignature ![1, 2]).eval xaigInterpretation
        ![a, b, borrowIn]) (Fin.natAdd 1 1) = borrowIn
      rw [Fin.append_right, Circuit.eval_wiring]; rfl
  set fa := fullAdderXAIG.eval xaigInterpretation ![!a, b, borrowIn]
  have h0 : subCellXAIG.eval xaigInterpretation ![a, b, borrowIn] 0 = !fa 0 := by
    dsimp only [subCellXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hpre, Circuit.eval_append]
    change Fin.append ((xaigNotWire 0).eval xaigInterpretation fa) _ (Fin.castAdd 1 0) = !fa 0
    rw [Fin.append_left, eval_xaigNotWire]
  have h1 : subCellXAIG.eval xaigInterpretation ![a, b, borrowIn] 1 = fa 1 := by
    dsimp only [subCellXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hpre, Circuit.eval_append]
    change Fin.append _ ((Circuit.wiring xaigSignature ![1]).eval xaigInterpretation fa)
      (Fin.natAdd 1 0) = fa 1
    rw [Fin.append_right, Circuit.eval_wiring]; rfl
  have hfa : (fa 0).toNat + 2 * (fa 1).toNat = (!a).toNat + b.toNat + borrowIn.toNat :=
    fullAdderXAIG_arith (!a) b borrowIn
  rw [h0, h1]
  generalize fa 0 = s0 at hfa ⊢
  cases a <;> cases s0 <;> simp at hfa ⊢ <;> omega

/-- One-bit half subtractor cell of binary-gate size `2` (for bit `0` with `borrowIn = false`). -/
def halfSubCellXAIG : Circuit xaigSignature 2 2 :=
  let pre : Circuit xaigSignature 2 2 :=
    (xaigNotWire 0).append (Circuit.wiring xaigSignature ![1])
  let post : Circuit xaigSignature 2 2 :=
    (xaigNotWire 0).append (Circuit.wiring xaigSignature ![1])
  post.comp (halfAdderXAIG.comp pre)

/-- `halfSubCellXAIG` has binary-gate size `2`. -/
@[simp] theorem binarySize_halfSubCellXAIG : binarySize halfSubCellXAIG = 2 := by
  simp [halfSubCellXAIG]

/-- Exact arithmetic identity of `halfSubCellXAIG`: `a + 2 * borrowOut = b + diff`. -/
theorem halfSubCellXAIG_arith (a b : Bool) :
    a.toNat + 2 * (halfSubCellXAIG.eval xaigInterpretation ![a, b] 1).toNat =
      b.toNat + (halfSubCellXAIG.eval xaigInterpretation ![a, b] 0).toNat := by
  have hpre :
      ((xaigNotWire 0).append (Circuit.wiring xaigSignature ![1])).eval xaigInterpretation
        ![a, b] = ![!a, b] := by
    funext i
    fin_cases i
    · simp only [Circuit.eval_append]
      change Fin.append ((xaigNotWire 0).eval xaigInterpretation ![a, b]) _ (Fin.castAdd 1 0) = !a
      rw [Fin.append_left, eval_xaigNotWire]; rfl
    · simp only [Circuit.eval_append]
      change Fin.append _ ((Circuit.wiring xaigSignature ![1]).eval xaigInterpretation ![a, b])
        (Fin.natAdd 1 0) = b
      rw [Fin.append_right, Circuit.eval_wiring]; rfl
  set ha := halfAdderXAIG.eval xaigInterpretation ![!a, b]
  have h0 : halfSubCellXAIG.eval xaigInterpretation ![a, b] 0 = !ha 0 := by
    dsimp only [halfSubCellXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hpre, Circuit.eval_append]
    change Fin.append ((xaigNotWire 0).eval xaigInterpretation ha) _ (Fin.castAdd 1 0) = !ha 0
    rw [Fin.append_left, eval_xaigNotWire]
  have h1 : halfSubCellXAIG.eval xaigInterpretation ![a, b] 1 = ha 1 := by
    dsimp only [halfSubCellXAIG]
    rw [Circuit.eval_comp, Circuit.eval_comp, hpre, Circuit.eval_append]
    change Fin.append _ ((Circuit.wiring xaigSignature ![1]).eval xaigInterpretation ha)
      (Fin.natAdd 1 0) = ha 1
    rw [Fin.append_right, Circuit.eval_wiring]; rfl
  have hha : (ha 0).toNat + 2 * (ha 1).toNat = (!a).toNat + b.toNat :=
    halfAdderXAIG_arith (!a) b
  rw [h0, h1]
  generalize ha 0 = s0 at hha ⊢
  cases a <;> cases s0 <;> simp at hha ⊢ <;> omega

/-- `k`-bit ripple subtractor with borrow-in, of exact binary-gate size `5 * k`:
inputs `(a : BitString k, b : BitString k, borrowIn : Bool)` → `(diff : BitString k, borrowOut)`. -/
def compareSubWithBorrowXAIG : (k : ℕ) → Circuit xaigSignature ((k + k) + 1) (k + 1)
  | 0 => Circuit.wiring xaigSignature (fun _ => 0)
  | k + 1 =>
    let cell : Circuit xaigSignature (((k + 1) + (k + 1)) + 1) 2 :=
      subCellXAIG.mapInputs
        ![Fin.castAdd 1 (Fin.castAdd (k + 1) 0),
          Fin.castAdd 1 (Fin.natAdd (k + 1) 0),
          Fin.natAdd ((k + 1) + (k + 1)) 0]
    let restIn : Circuit xaigSignature (((k + 1) + (k + 1)) + 1) (k + k) :=
      Circuit.wiring xaigSignature (fun t =>
        Fin.addCases
          (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd (k + 1) j.succ))
          (fun j : Fin k => Fin.castAdd 1 (Fin.natAdd (k + 1) j.succ)) t)
    -- stage1 outputs: (d0, borrow1, a_tail, b_tail) of width `2 + (k + k)`
    let stage1 : Circuit xaigSignature (((k + 1) + (k + 1)) + 1) (2 + (k + k)) :=
      cell.append restIn
    let recIn : Fin ((k + k) + 1) → Fin (2 + (k + k)) :=
      Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j) (fun _ : Fin 1 => Fin.castAdd (k + k) 1)
    let recC : Circuit xaigSignature (2 + (k + k)) (k + 1) :=
      (compareSubWithBorrowXAIG k).mapInputs recIn
    let d0Wire : Circuit xaigSignature (2 + (k + k)) 1 :=
      Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)
    let stage2 : Circuit xaigSignature (2 + (k + k)) (1 + (k + 1)) := d0Wire.append recC
    let reindex : Fin ((k + 1) + 1) → Fin (1 + (k + 1)) :=
      Fin.addCases
        (Fin.cases (Fin.castAdd (k + 1) 0) (fun j : Fin k => Fin.natAdd 1 (Fin.castAdd 1 j)))
        (fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k 0))
    (stage2.comapOutputs reindex).comp stage1

/-- `compareSubWithBorrowXAIG k` has exact binary-gate size `5 * k`. -/
@[simp] theorem binarySize_compareSubWithBorrowXAIG :
    ∀ k : ℕ, binarySize (compareSubWithBorrowXAIG k) = 5 * k
  | 0 => by simp [compareSubWithBorrowXAIG]
  | k + 1 => by
    have ih := binarySize_compareSubWithBorrowXAIG k
    simp only [compareSubWithBorrowXAIG, binarySize_comp, binarySize_comapOutputs,
      binarySize_append, binarySize_mapInputs, binarySize_wiring, binarySize_subCellXAIG,
      zero_add, add_zero, ih]
    omega

/-- Exact arithmetic invariant of `compareSubWithBorrowXAIG k`:
`int(a) + 2^k * borrowOut = int(b) + borrowIn + int(diff)`. -/
theorem compareSubWithBorrowXAIG_arith :
    ∀ (k : ℕ) (a b : BitString k) (bin : Bool),
      let out := (compareSubWithBorrowXAIG k).eval xaigInterpretation
        (Fin.append (Fin.append a b) ![bin])
      natOfBits a + 2 ^ k * (out (Fin.natAdd k 0)).toNat =
        natOfBits b + bin.toNat + natOfBits (fun j : Fin k => out (Fin.castAdd 1 j))
  | 0, a, b, bin => by
    have ha : natOfBits a = 0 := by rw [natOfBits_eq_sum]; simp
    have hb : natOfBits b = 0 := by rw [natOfBits_eq_sum]; simp
    have hd : natOfBits (fun j : Fin 0 =>
        (compareSubWithBorrowXAIG 0).eval xaigInterpretation
          (Fin.append (Fin.append a b) ![bin]) (Fin.castAdd 1 j)) = 0 := by
      rw [natOfBits_eq_sum]; simp
    have hout : (compareSubWithBorrowXAIG 0).eval xaigInterpretation
        (Fin.append (Fin.append a b) ![bin]) (Fin.natAdd 0 0) = bin := by
      simp only [compareSubWithBorrowXAIG, Circuit.eval_wiring, Function.comp_apply]
      change Fin.append (Fin.append a b) ![bin] (Fin.natAdd (0 + 0) (0 : Fin 1)) = bin
      rw [Fin.append_right]; rfl
    dsimp only
    rw [ha, hb, hd, hout]
    simp
  | k + 1, a, b, bin => by
    let inp : BitString (((k + 1) + (k + 1)) + 1) := Fin.append (Fin.append a b) ![bin]
    set cellOut := subCellXAIG.eval xaigInterpretation ![a 0, b 0, bin]
    have hcellIn :
        inp ∘ ![Fin.castAdd 1 (Fin.castAdd (k + 1) 0),
          Fin.castAdd 1 (Fin.natAdd (k + 1) 0),
          Fin.natAdd ((k + 1) + (k + 1)) 0] = ![a 0, b 0, bin] := by
      funext t
      fin_cases t
      · change inp (Fin.castAdd 1 (Fin.castAdd (k + 1) 0)) = a 0
        simp only [inp, Fin.append_left]
      · change inp (Fin.castAdd 1 (Fin.natAdd (k + 1) 0)) = b 0
        simp only [inp, Fin.append_left, Fin.append_right]
      · change inp (Fin.natAdd ((k + 1) + (k + 1)) 0) = bin
        simp only [inp, Fin.append_right]; rfl
    let aTail : BitString k := fun j => a j.succ
    let bTail : BitString k := fun j => b j.succ
    let stage1 : Circuit xaigSignature (((k + 1) + (k + 1)) + 1) (2 + (k + k)) :=
      (subCellXAIG.mapInputs
          ![Fin.castAdd 1 (Fin.castAdd (k + 1) 0),
            Fin.castAdd 1 (Fin.natAdd (k + 1) 0),
            Fin.natAdd ((k + 1) + (k + 1)) 0]).append
        (Circuit.wiring xaigSignature (fun t =>
          Fin.addCases
            (fun j : Fin k => Fin.castAdd 1 (Fin.castAdd (k + 1) j.succ))
            (fun j : Fin k => Fin.castAdd 1 (Fin.natAdd (k + 1) j.succ)) t))
    have hst1_0 : stage1.eval xaigInterpretation inp (Fin.castAdd (k + k) 0) = cellOut 0 := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs, hcellIn,
        cellOut]
    have hst1_1 : stage1.eval xaigInterpretation inp (Fin.castAdd (k + k) 1) = cellOut 1 := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs, hcellIn,
        cellOut]
    have hst1_rec :
        stage1.eval xaigInterpretation inp ∘
            Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1) =
          Fin.append (Fin.append aTail bTail) ![cellOut 1] := by
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun r => ?_) j
        · simp only [stage1, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
            Function.comp_apply, Fin.addCases_left, inp, Fin.append_left, aTail]
        · simp only [stage1, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
            Function.comp_apply, Fin.addCases_right, inp, Fin.append_left, bTail]
      · fin_cases j
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        exact hst1_1
    have hrec := compareSubWithBorrowXAIG_arith k aTail bTail (cellOut 1)
    set recOut := (compareSubWithBorrowXAIG k).eval xaigInterpretation
      (Fin.append (Fin.append aTail bTail) ![cellOut 1])
    set out := (compareSubWithBorrowXAIG (k + 1)).eval xaigInterpretation inp
    have hout_d0 : out (Fin.castAdd 1 0) = cellOut 0 := by
      dsimp only [out, compareSubWithBorrowXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_left, Fin.cases_zero]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.castAdd (k + 1) 0) = cellOut 0
      simp only [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring, Function.comp_apply,
        hst1_0]
    have hout_ds (j : Fin k) : out (Fin.castAdd 1 j.succ) = recOut (Fin.castAdd 1 j) := by
      dsimp only [out, compareSubWithBorrowXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_left, Fin.cases_succ]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.natAdd 1 (Fin.castAdd 1 j)) =
        recOut (Fin.castAdd 1 j)
      simp only [Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs, hst1_rec, recOut]
    have hout_b : out (Fin.natAdd (k + 1) 0) = recOut (Fin.natAdd k 0) := by
      dsimp only [out, compareSubWithBorrowXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_right]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.natAdd 1 (Fin.natAdd k 0)) =
        recOut (Fin.natAdd k 0)
      simp only [Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs, hst1_rec, recOut]
    have ha : natOfBits a = (a 0).toNat + 2 * natOfBits aTail := by
      have : a = Fin.cons (a 0) aTail := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      conv_lhs => rw [this, natOfBits_cons]
    have hb : natOfBits b = (b 0).toNat + 2 * natOfBits bTail := by
      have : b = Fin.cons (b 0) bTail := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      conv_lhs => rw [this, natOfBits_cons]
    have hd :
        natOfBits (fun j : Fin (k + 1) => out (Fin.castAdd 1 j)) =
          (cellOut 0).toNat + 2 * natOfBits (fun j : Fin k => recOut (Fin.castAdd 1 j)) := by
      have : (fun j : Fin (k + 1) => out (Fin.castAdd 1 j)) =
          Fin.cons (cellOut 0) (fun j : Fin k => recOut (Fin.castAdd 1 j)) := by
        funext j
        refine Fin.cases ?_ (fun r => ?_) j
        · exact hout_d0
        · exact hout_ds r
      rw [this, natOfBits_cons]
    have hcell := subCellXAIG_arith (a 0) (b 0) bin
    change (a 0).toNat + 2 * (cellOut 1).toNat =
      (b 0).toNat + bin.toNat + (cellOut 0).toNat at hcell
    change natOfBits aTail + 2 ^ k * (recOut (Fin.natAdd k 0)).toNat =
      natOfBits bTail + (cellOut 1).toNat +
        natOfBits (fun j : Fin k => recOut (Fin.castAdd 1 j)) at hrec
    change natOfBits a + 2 ^ (k + 1) * (out (Fin.natAdd (k + 1) 0)).toNat =
      natOfBits b + bin.toNat + natOfBits (fun j : Fin (k + 1) => out (Fin.castAdd 1 j))
    rw [ha, hb, hd, hout_b, pow_succ', mul_assoc]
    omega

/-- Combined compare-and-subtract circuit (`main.tex:894-898`) on two `k`-bit inputs `(a, b)`,
using a Half Subtractor at bit `0` and `k - 1` Full Subtractors above (binary-gate size
`5k - 3` for `k ≥ 1`, `0` for `k = 0`). -/
def compareSubCircuitXAIG : (k : ℕ) → Circuit xaigSignature (k + k) (k + 1)
  | 0 => Circuit.oneGate (σ := xaigSignature) (.const false) Fin.elim0
  | k + 1 =>
    let cell : Circuit xaigSignature ((k + 1) + (k + 1)) 2 :=
      halfSubCellXAIG.mapInputs ![Fin.castAdd (k + 1) 0, Fin.natAdd (k + 1) 0]
    let restIn : Circuit xaigSignature ((k + 1) + (k + 1)) (k + k) :=
      Circuit.wiring xaigSignature (fun t =>
        Fin.addCases
          (fun j : Fin k => Fin.castAdd (k + 1) j.succ)
          (fun j : Fin k => Fin.natAdd (k + 1) j.succ) t)
    let stage1 : Circuit xaigSignature ((k + 1) + (k + 1)) (2 + (k + k)) := cell.append restIn
    let recIn : Fin ((k + k) + 1) → Fin (2 + (k + k)) :=
      Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j) (fun _ : Fin 1 => Fin.castAdd (k + k) 1)
    let recC : Circuit xaigSignature (2 + (k + k)) (k + 1) :=
      (compareSubWithBorrowXAIG k).mapInputs recIn
    let d0Wire : Circuit xaigSignature (2 + (k + k)) 1 :=
      Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)
    let stage2 : Circuit xaigSignature (2 + (k + k)) (1 + (k + 1)) := d0Wire.append recC
    let reindex : Fin ((k + 1) + 1) → Fin (1 + (k + 1)) :=
      Fin.addCases
        (Fin.cases (Fin.castAdd (k + 1) 0) (fun j : Fin k => Fin.natAdd 1 (Fin.castAdd 1 j)))
        (fun _ : Fin 1 => Fin.natAdd 1 (Fin.natAdd k 0))
    (stage2.comapOutputs reindex).comp stage1

/-- Exact binary-gate size of `compareSubCircuitXAIG`: `0` at `k = 0`, `5k - 3` for `k ≥ 1`. -/
theorem binarySize_compareSubCircuitXAIG :
    ∀ k : ℕ, binarySize (compareSubCircuitXAIG k) = if k = 0 then 0 else 5 * k - 3
  | 0 => by simp [compareSubCircuitXAIG]
  | k + 1 => by
    simp only [compareSubCircuitXAIG, binarySize_comp, binarySize_comapOutputs, binarySize_append,
      binarySize_mapInputs, binarySize_wiring, binarySize_halfSubCellXAIG,
      binarySize_compareSubWithBorrowXAIG, zero_add, add_zero, Nat.succ_ne_zero, ↓reduceIte]
    omega

/-- `compareSubCircuitXAIG k` has binary-gate size at most `5 * k` (`main.tex:895`). -/
theorem binarySize_compareSubCircuitXAIG_le (k : ℕ) :
    binarySize (compareSubCircuitXAIG k) ≤ 5 * k := by
  rw [binarySize_compareSubCircuitXAIG]
  split_ifs <;> omega

/-- Exact arithmetic identity of `compareSubCircuitXAIG k`:
`int(a) + 2^k * borrow = int(b) + int(diff)`. -/
theorem compareSubCircuitXAIG_arith :
    ∀ (k : ℕ) (a b : BitString k),
      let out := (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b)
      natOfBits a + 2 ^ k * (out (Fin.natAdd k 0)).toNat =
        natOfBits b + natOfBits (fun j : Fin k => out (Fin.castAdd 1 j))
  | 0, a, b => by
    have ha : natOfBits a = 0 := by rw [natOfBits_eq_sum]; simp
    have hb : natOfBits b = 0 := by rw [natOfBits_eq_sum]; simp
    have hd : natOfBits (fun j : Fin 0 =>
        (compareSubCircuitXAIG 0).eval xaigInterpretation (Fin.append a b) (Fin.castAdd 1 j)) = 0 :=
      by rw [natOfBits_eq_sum]; simp
    have hout : (compareSubCircuitXAIG 0).eval xaigInterpretation (Fin.append a b)
        (Fin.natAdd 0 0) = false := by
      simp [compareSubCircuitXAIG]
    dsimp only
    rw [ha, hb, hd, hout]
    simp
  | k + 1, a, b => by
    let inp : BitString ((k + 1) + (k + 1)) := Fin.append a b
    set cellOut := halfSubCellXAIG.eval xaigInterpretation ![a 0, b 0]
    have hcellIn : inp ∘ ![Fin.castAdd (k + 1) 0, Fin.natAdd (k + 1) 0] = ![a 0, b 0] := by
      funext t
      fin_cases t
      · change inp (Fin.castAdd (k + 1) 0) = a 0
        simp only [inp, Fin.append_left]
      · change inp (Fin.natAdd (k + 1) 0) = b 0
        simp only [inp, Fin.append_right]
    let aTail : BitString k := fun j => a j.succ
    let bTail : BitString k := fun j => b j.succ
    let stage1 : Circuit xaigSignature ((k + 1) + (k + 1)) (2 + (k + k)) :=
      (halfSubCellXAIG.mapInputs ![Fin.castAdd (k + 1) 0, Fin.natAdd (k + 1) 0]).append
        (Circuit.wiring xaigSignature (fun t =>
          Fin.addCases
            (fun j : Fin k => Fin.castAdd (k + 1) j.succ)
            (fun j : Fin k => Fin.natAdd (k + 1) j.succ) t))
    have hst1_0 : stage1.eval xaigInterpretation inp (Fin.castAdd (k + k) 0) = cellOut 0 := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs, hcellIn,
        cellOut]
    have hst1_1 : stage1.eval xaigInterpretation inp (Fin.castAdd (k + k) 1) = cellOut 1 := by
      simp only [stage1, Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs, hcellIn,
        cellOut]
    have hst1_rec :
        stage1.eval xaigInterpretation inp ∘
            Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1) =
          Fin.append (Fin.append aTail bTail) ![cellOut 1] := by
      funext t
      refine Fin.addCases (fun j => ?_) (fun j => ?_) t
      · simp only [Function.comp_apply, Fin.addCases_left, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun r => ?_) j
        · simp only [stage1, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
            Function.comp_apply, Fin.addCases_left, inp, Fin.append_left, aTail]
        · simp only [stage1, Circuit.eval_append, Fin.append_right, Circuit.eval_wiring,
            Function.comp_apply, Fin.addCases_right, inp, Fin.append_right, bTail]
      · fin_cases j
        simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        exact hst1_1
    have hrec := compareSubWithBorrowXAIG_arith k aTail bTail (cellOut 1)
    set recOut := (compareSubWithBorrowXAIG k).eval xaigInterpretation
      (Fin.append (Fin.append aTail bTail) ![cellOut 1])
    set out := (compareSubCircuitXAIG (k + 1)).eval xaigInterpretation inp
    have hout_d0 : out (Fin.castAdd 1 0) = cellOut 0 := by
      dsimp only [out, compareSubCircuitXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_left, Fin.cases_zero]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.castAdd (k + 1) 0) = cellOut 0
      simp only [Circuit.eval_append, Fin.append_left, Circuit.eval_wiring, Function.comp_apply,
        hst1_0]
    have hout_ds (j : Fin k) : out (Fin.castAdd 1 j.succ) = recOut (Fin.castAdd 1 j) := by
      dsimp only [out, compareSubCircuitXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_left, Fin.cases_succ]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.natAdd 1 (Fin.castAdd 1 j)) =
        recOut (Fin.castAdd 1 j)
      simp only [Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs, hst1_rec, recOut]
    have hout_b : out (Fin.natAdd (k + 1) 0) = recOut (Fin.natAdd k 0) := by
      dsimp only [out, compareSubCircuitXAIG]
      rw [Circuit.eval_comp, Circuit.eval_comapOutputs]
      simp only [Function.comp_apply, Fin.addCases_right]
      change ((Circuit.wiring xaigSignature (fun _ => Fin.castAdd (k + k) 0)).append
          ((compareSubWithBorrowXAIG k).mapInputs
            (Fin.addCases (fun j : Fin (k + k) => Fin.natAdd 2 j)
              (fun _ : Fin 1 => Fin.castAdd (k + k) 1)))).eval xaigInterpretation
        (stage1.eval xaigInterpretation inp) (Fin.natAdd 1 (Fin.natAdd k 0)) =
        recOut (Fin.natAdd k 0)
      simp only [Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs, hst1_rec, recOut]
    have ha : natOfBits a = (a 0).toNat + 2 * natOfBits aTail := by
      have : a = Fin.cons (a 0) aTail := by funext j; refine Fin.cases rfl (fun _ => rfl) j
      conv_lhs => rw [this, natOfBits_cons]
    have hb : natOfBits b = (b 0).toNat + 2 * natOfBits bTail := by
      have : b = Fin.cons (b 0) bTail := by funext j; refine Fin.cases rfl (fun _ => rfl) j
      conv_lhs => rw [this, natOfBits_cons]
    have hd :
        natOfBits (fun j : Fin (k + 1) => out (Fin.castAdd 1 j)) =
          (cellOut 0).toNat + 2 * natOfBits (fun j : Fin k => recOut (Fin.castAdd 1 j)) := by
      have : (fun j : Fin (k + 1) => out (Fin.castAdd 1 j)) =
          Fin.cons (cellOut 0) (fun j : Fin k => recOut (Fin.castAdd 1 j)) := by
        funext j
        refine Fin.cases ?_ (fun r => ?_) j
        · exact hout_d0
        · exact hout_ds r
      rw [this, natOfBits_cons]
    have hcell := halfSubCellXAIG_arith (a 0) (b 0)
    change (a 0).toNat + 2 * (cellOut 1).toNat = (b 0).toNat + (cellOut 0).toNat at hcell
    change natOfBits aTail + 2 ^ k * (recOut (Fin.natAdd k 0)).toNat =
      natOfBits bTail + (cellOut 1).toNat +
        natOfBits (fun j : Fin k => recOut (Fin.castAdd 1 j)) at hrec
    change natOfBits a + 2 ^ (k + 1) * (out (Fin.natAdd (k + 1) 0)).toNat =
      natOfBits b + natOfBits (fun j : Fin (k + 1) => out (Fin.castAdd 1 j))
    rw [ha, hb, hd, hout_b, pow_succ', mul_assoc]
    omega

/-- **Comparison specification (`main.tex:896-897`)**: the final borrow bit of
`compareSubCircuitXAIG k` equals `false` if and only if `int(b) ≤ int(a)`. -/
theorem compareSubCircuitXAIG_borrow_eq_false_iff {k : ℕ} (a b : BitString k) :
    (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b) (Fin.natAdd k 0) = false ↔
      natOfBits b ≤ natOfBits a := by
  have harith := compareSubCircuitXAIG_arith k a b
  dsimp only at harith
  have ha : natOfBits a < 2 ^ k := natOfBits_lt a
  have hb : natOfBits b < 2 ^ k := natOfBits_lt b
  have hd : natOfBits (fun j : Fin k =>
      (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b) (Fin.castAdd 1 j)) <
      2 ^ k := natOfBits_lt _
  cases hbor : (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b) (Fin.natAdd k 0)
  · simp only [true_iff]
    rw [hbor] at harith
    simp only [Bool.toNat_false, mul_zero, add_zero] at harith
    omega
  · simp only [Bool.true_eq_false, false_iff, not_le]
    rw [hbor] at harith
    simp only [Bool.toNat_true, mul_one] at harith
    omega

/-- **Subtraction specification (`main.tex:894-898`)**: whenever `int(b) ≤ int(a)`, the difference
bits output by `compareSubCircuitXAIG k` represent `int(a) - int(b)`. -/
theorem compareSubCircuitXAIG_diff_of_le {k : ℕ} (a b : BitString k)
    (hle : natOfBits b ≤ natOfBits a) :
    natOfBits (fun j : Fin k =>
        (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b) (Fin.castAdd 1 j)) =
      natOfBits a - natOfBits b := by
  have harith := compareSubCircuitXAIG_arith k a b
  dsimp only at harith
  have hbor : (compareSubCircuitXAIG k).eval xaigInterpretation (Fin.append a b) (Fin.natAdd k 0) =
      false := (compareSubCircuitXAIG_borrow_eq_false_iff a b).mpr hle
  rw [hbor] at harith
  simp only [Bool.toNat_false, mul_zero, add_zero] at harith
  omega

/-! ### Vectorized `k`-Bit ITE Circuit (`3 * k` Binary Gates) -/

/-- `k`-bit conditional selector in XAIG taking `(s : Bool, t : BitString k, e : BitString k)`
and returning `if s then t else e` bitwise, using `3 * k` binary gates (`main.tex:899`). -/
def iteVecXAIG : (k : ℕ) → Circuit xaigSignature (1 + (k + k)) k
  | 0 => Circuit.wiring xaigSignature Fin.elim0
  | k + 1 =>
    let head : Circuit xaigSignature (1 + ((k + 1) + (k + 1))) 1 :=
      iteCircuitXAIG.mapInputs
        ![Fin.castAdd ((k + 1) + (k + 1)) 0,
          Fin.natAdd 1 (Fin.castAdd (k + 1) 0),
          Fin.natAdd 1 (Fin.natAdd (k + 1) 0)]
    let tailIn : Fin (1 + (k + k)) → Fin (1 + ((k + 1) + (k + 1))) :=
      Fin.addCases
        (fun _ => Fin.castAdd ((k + 1) + (k + 1)) 0)
        (Fin.addCases
          (fun j : Fin k => Fin.natAdd 1 (Fin.castAdd (k + 1) j.succ))
          (fun j : Fin k => Fin.natAdd 1 (Fin.natAdd (k + 1) j.succ)))
    let tail : Circuit xaigSignature (1 + ((k + 1) + (k + 1))) k :=
      (iteVecXAIG k).mapInputs tailIn
    (head.append tail).comapOutputs (Fin.cases (Fin.castAdd k 0) (fun j => Fin.natAdd 1 j))

/-- `iteVecXAIG k` has exact binary-gate size `3 * k`. -/
@[simp] theorem binarySize_iteVecXAIG : ∀ k : ℕ, binarySize (iteVecXAIG k) = 3 * k
  | 0 => by simp [iteVecXAIG]
  | k + 1 => by
    have ih := binarySize_iteVecXAIG k
    simp only [iteVecXAIG, binarySize_comapOutputs, binarySize_append, binarySize_mapInputs,
      binarySize_iteCircuitXAIG, ih]
    omega

/-- `iteVecXAIG k` selects `t` if `s = true` and `e` if `s = false`. -/
theorem eval_iteVecXAIG :
    ∀ (k : ℕ) (s : Bool) (t e : BitString k),
      (iteVecXAIG k).eval xaigInterpretation (Fin.append ![s] (Fin.append t e)) =
        if s then t else e
  | 0, s, t, e => by
    funext j; exact Fin.elim0 j
  | k + 1, s, t, e => by
    let inp := Fin.append ![s] (Fin.append t e)
    have hhead :
        inp ∘ ![Fin.castAdd ((k + 1) + (k + 1)) 0,
          Fin.natAdd 1 (Fin.castAdd (k + 1) 0),
          Fin.natAdd 1 (Fin.natAdd (k + 1) 0)] = ![s, t 0, e 0] := by
      funext r
      fin_cases r
      · change inp (Fin.castAdd ((k + 1) + (k + 1)) 0) = s
        simp only [inp, Fin.append_left]; rfl
      · change inp (Fin.natAdd 1 (Fin.castAdd (k + 1) 0)) = t 0
        simp only [inp, Fin.append_right, Fin.append_left]
      · change inp (Fin.natAdd 1 (Fin.natAdd (k + 1) 0)) = e 0
        simp only [inp, Fin.append_right]
    have htail :
        inp ∘ Fin.addCases
            (fun _ => Fin.castAdd ((k + 1) + (k + 1)) 0)
            (Fin.addCases
              (fun j : Fin k => Fin.natAdd 1 (Fin.castAdd (k + 1) j.succ))
              (fun j : Fin k => Fin.natAdd 1 (Fin.natAdd (k + 1) j.succ))) =
          Fin.append ![s] (Fin.append (fun j : Fin k => t j.succ) (fun j : Fin k => e j.succ)) := by
      funext r
      refine Fin.addCases (fun j => ?_) (fun j => ?_) r
      · fin_cases j
        simp only [Function.comp_apply, Fin.addCases_left, inp, Fin.append_left]; rfl
      · simp only [Function.comp_apply, Fin.addCases_right, Fin.append_right]
        refine Fin.addCases (fun m => ?_) (fun m => ?_) j
        · simp only [Fin.addCases_left, inp, Fin.append_right, Fin.append_left]
        · simp only [Fin.addCases_right, inp, Fin.append_right]
    have ih := eval_iteVecXAIG k s (fun j : Fin k => t j.succ) (fun j : Fin k => e j.succ)
    funext j
    refine Fin.cases ?_ (fun m => ?_) j
    · simp only [iteVecXAIG, Circuit.eval_comapOutputs, Function.comp_apply, Fin.cases_zero,
        Circuit.eval_append, Fin.append_left, Circuit.eval_mapInputs]
      change iteCircuitXAIG.eval xaigInterpretation
          (inp ∘ ![Fin.castAdd ((k + 1) + (k + 1)) 0,
            Fin.natAdd 1 (Fin.castAdd (k + 1) 0),
            Fin.natAdd 1 (Fin.natAdd (k + 1) 0)]) 0 = _
      rw [hhead, eval_iteCircuitXAIG]
      cases s <;> rfl
    · simp only [iteVecXAIG, Circuit.eval_comapOutputs, Function.comp_apply, Fin.cases_succ,
        Circuit.eval_append, Fin.append_right, Circuit.eval_mapInputs]
      change (iteVecXAIG k).eval xaigInterpretation
          (inp ∘ Fin.addCases
            (fun _ => Fin.castAdd ((k + 1) + (k + 1)) 0)
            (Fin.addCases
              (fun j : Fin k => Fin.natAdd 1 (Fin.castAdd (k + 1) j.succ))
              (fun j : Fin k => Fin.natAdd 1 (Fin.natAdd (k + 1) j.succ)))) m = _
      rw [htail, ih]
      cases s <;> rfl


end Papers.arxiv_2412_14933
