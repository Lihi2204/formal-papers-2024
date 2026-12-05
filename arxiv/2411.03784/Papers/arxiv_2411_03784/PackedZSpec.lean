module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.Combinatorics
public import CslibFrontier.DataStructure.PackedLane
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# Packed Strings, Four-Russians Lookup Tables, and Sublinear Z-Array / Period Theory

This module develops the pure mathematical specification and correctness proofs for an
`O(n / log_σ n)`-time, `O(n / log_σ n)`-space, `O(1)`-query Z-function and smallest-period
data structure on packed strings over `[0, σ)`, used to establish Theorem 1 (`the:main`,
`main.tex:55-58`) unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2411_03784.charBits`, `Papers.arxiv_2411_03784.tauParam`: bit width
  `b = max 1 (Nat.clog 2 σ)` and packed block length `τ = Nat.log 2 n / (8 * b)`.
* `Papers.arxiv_2411_03784.packChunk`, `Papers.arxiv_2411_03784.packString`: little-endian
  `b`-bit lane packing of strings into machine words.
* `Papers.arxiv_2411_03784.revChunkFn`, `Papers.arxiv_2411_03784.firstDiffFn`,
  `Papers.arxiv_2411_03784.findPatFn`: Four-Russians lookup tables of size `≤ n^(1/6)`.
* `Papers.arxiv_2411_03784.nextBreakFn`, `Papers.arxiv_2411_03784.lastBreakFn`: block-aligned
  next-break array and rightmost break for `q`-periodic prefix runs.

## Main results

* `Papers.arxiv_2411_03784.extract_packString`,
  `Papers.arxiv_2411_03784.laneGet_div_pow_mul`: exact 2-word extraction and lane-shift
  identities for `K`-packed word arrays.
* `Papers.arxiv_2411_03784.revChunkFn_rec`, `Papers.arxiv_2411_03784.firstDiffFn_rec`,
  `Papers.arxiv_2411_03784.findPatFn_rec`: `O(1)`-per-entry dynamic programming recurrences.
* `Papers.arxiv_2411_03784.min_firstDiffFn_xor_eq_lcpLen`: `O(1)` short-LCP computation via
  bitwise XOR and `firstDiffFn`.
* `Papers.arxiv_2411_03784.branch1_block_unique`, `Papers.arxiv_2411_03784.branch2_mode1_lcp`,
  `Papers.arxiv_2411_03784.branch2_mode2_lcp`: exact `O(1)` Z-array query characterizations
  in the aperiodic-prefix and periodic-prefix regimes.
* `Papers.arxiv_2411_03784.pow_table_le_div_tau`,
  `Papers.arxiv_2411_03784.div_tau_le_mul_div_logb`: explicit asymptotic bounds connecting
  `n / τ` and Four-Russians table sizes to `n / log_σ n`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.Algorithms.Lean.KMP
open Cslib.DataStructure
open Finset

/-! ## Bitwise helpers -/

/-- Bit test of `lo + hi * 2 ^ s` when `lo < 2 ^ s`. -/
private theorem testBit_add_mul_two_pow {lo hi s t : ℕ} (hlo : lo < 2 ^ s) :
    (lo + hi * 2 ^ s).testBit t = if t < s then lo.testBit t else hi.testBit (t - s) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hts
  · have hpow : 2 ^ s = 2 ^ (s - t) * 2 ^ t := by
      rw [← pow_add]; congr 1; omega
    have hdiv : (lo + hi * 2 ^ s) / 2 ^ t = lo / 2 ^ t + hi * 2 ^ (s - t) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
    have heven : 2 ∣ 2 ^ (s - t) := dvd_pow_self 2 (by omega)
    obtain ⟨m, hm⟩ := heven
    rw [hdiv, hm, show hi * (2 * m) = 2 * (hi * m) by ring]
    simp only [Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]
  · have hst : s ≤ t := Nat.le_of_not_lt hts
    have hpow : 2 ^ t = 2 ^ s * 2 ^ (t - s) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlo, Nat.zero_add]

/-- Two natural numbers with zero XOR are equal. -/
private theorem eq_of_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun x ↦ x.testBit i) h
  simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hi
  exact hi

/-! ## Parameters and asymptotic bounds -/

/-- Number of bits per letter for alphabet `[0, σ)`, at least `1`. -/
@[expose] def charBits (σ : ℕ) : ℕ :=
  max 1 (Nat.clog 2 σ)

/-- Packed chunk length `τ = ⌊log₂ n / (8 * b)⌋`. -/
@[expose] def tauParam (n σ : ℕ) : ℕ :=
  Nat.log 2 n / (8 * charBits σ)

/-- `charBits σ` is always positive. -/
theorem charBits_pos (σ : ℕ) : 0 < charBits σ := by
  unfold charBits
  omega

/-- Every character `c < σ` fits in `charBits σ` bits. -/
theorem lt_two_pow_charBits {σ c : ℕ} (hc : c < σ) : c < 2 ^ charBits σ := by
  have h1 : σ ≤ 2 ^ Nat.clog 2 σ := Nat.le_pow_clog (by decide) σ
  have h2 : 2 ^ Nat.clog 2 σ ≤ 2 ^ charBits σ :=
    Nat.pow_le_pow_right (by decide) (le_max_right 1 _)
  omega

/-- Every `L ≥ 24` satisfies `2 ^ (L / 6) * L ≤ 2 ^ L`. -/
private theorem two_pow_div_six_mul_le {L : ℕ} (hL : 24 ≤ L) :
    2 ^ (L / 6) * L ≤ 2 ^ L := by
  have hstep : ∀ k, 5 ≤ k → 2 * k ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hk with heq | hgt
      · have hk4 : k = 4 := by omega
        subst hk4
        decide
      · have hih := ih (by omega)
        rw [pow_succ]
        omega
  have h5 := hstep (L - L / 6) (by omega)
  have h1 : L ≤ 2 ^ (L - L / 6) := by omega
  calc 2 ^ (L / 6) * L
      ≤ 2 ^ (L / 6) * 2 ^ (L - L / 6) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (L / 6 + (L - L / 6)) := (pow_add 2 _ _).symm
    _ = 2 ^ L := by congr 1; omega

/-- When `τ = tauParam n σ ≥ 3` and `s = τ / 3`, the Four-Russians table size
`2 ^ ((τ + s) * charBits σ)` is bounded by `n / τ`, and `τ ≤ n / τ`. -/
theorem pow_table_le_div_tau {n σ : ℕ} (hτ : 3 ≤ tauParam n σ) :
    let b := charBits σ
    let τ := tauParam n σ
    let s := τ / 3
    2 ^ ((τ + s) * b) ≤ n / τ ∧ 2 ^ (τ * b) ≤ n / τ ∧ τ ≤ n / τ := by
  intro b τ s
  have hb : 1 ≤ b := charBits_pos σ
  have hL_ge : 8 * b * τ ≤ Nat.log 2 n := by
    have := Nat.mul_div_le (Nat.log 2 n) (8 * b)
    simpa only [τ, tauParam, b] using this
  have hL24 : 24 ≤ Nat.log 2 n := by nlinarith
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hL24
  have h2L_le_n : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
  have hexp : (τ + s) * b ≤ Nat.log 2 n / 6 := by
    have hs3 : 3 * s ≤ τ := Nat.mul_div_le τ 3
    have h6 : 6 * ((τ + s) * b) ≤ 8 * b * τ := by nlinarith
    omega
  have hτ_le_L : τ ≤ Nat.log 2 n := by nlinarith
  have hprod : 2 ^ ((τ + s) * b) * τ ≤ n := by
    calc 2 ^ ((τ + s) * b) * τ
        ≤ 2 ^ (Nat.log 2 n / 6) * Nat.log 2 n :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hexp) hτ_le_L
      _ ≤ 2 ^ Nat.log 2 n := two_pow_div_six_mul_le hL24
      _ ≤ n := h2L_le_n
  have h1 : 2 ^ ((τ + s) * b) ≤ n / τ := (Nat.le_div_iff_mul_le (by omega)).mpr hprod
  have h2 : 2 ^ (τ * b) ≤ 2 ^ ((τ + s) * b) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (Nat.le_add_right τ s))
  have h3 : τ ≤ 2 ^ (τ * b) := by
    calc τ ≤ τ * b := Nat.le_mul_of_pos_right τ hb
      _ ≤ 2 ^ (τ * b) := Nat.le_of_lt Nat.lt_two_pow_self
  exact ⟨h1, h2.trans h1, (h3.trans h2).trans h1⟩

/-- Real-valued comparison between `b = charBits σ` and `Real.logb 2 σ` for `σ ≥ 2`:
`b ≤ 2 * Real.logb 2 σ`. -/
private theorem charBits_le_two_mul_logb_two {σ : ℕ} (hσ : 2 ≤ σ) :
    (charBits σ : ℝ) ≤ 2 * Real.logb 2 (σ : ℝ) := by
  have hclog_ge1 : 1 ≤ Nat.clog 2 σ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_pow_clog (b := 2) (by decide) σ
    rw [h0, pow_zero] at this
    omega)
  have hb_eq : charBits σ = Nat.clog 2 σ := by
    unfold charBits
    exact max_eq_right hclog_ge1
  rw [hb_eq]
  have hpow_lt : (2 : ℕ) ^ (Nat.clog 2 σ - 1) < σ :=
    Nat.pow_pred_clog_lt_self 2 (by omega : 1 < σ)
  have hpow_lt_real : (2 : ℝ) ^ (Nat.clog 2 σ - 1 : ℕ) < (σ : ℝ) := by
    exact_mod_cast hpow_lt
  have h1_le_logb : (1 : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hσ
  have hpred_le : ((Nat.clog 2 σ - 1 : ℕ) : ℝ) ≤ Real.logb 2 (σ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    rw [Real.rpow_natCast]
    exact le_of_lt hpow_lt_real
  have hcast : ((Nat.clog 2 σ - 1 : ℕ) : ℝ) = (Nat.clog 2 σ : ℝ) - 1 := by
    rw [Nat.cast_sub hclog_ge1, Nat.cast_one]
  linarith

/-- Comparison between `Nat.log 2 n` and `Real.logb 2 n` for `n ≥ 2`:
`Real.logb 2 n ≤ 2 * Nat.log 2 n`. -/
private theorem logb_two_le_two_mul_natLog {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
  have hlog_ge1 : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hlt_real : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1 : ℕ) := by exact_mod_cast hlt
  have hle : Real.logb 2 (n : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    rw [Real.rpow_natCast]
    exact le_of_lt hlt_real
  have h1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_ge1
  push_cast at hle
  linarith

/-- Asymptotic bridge between `n / log_σ n` and our two regimes (`τ < 3` and `τ ≥ 3`):
1. If `tauParam n σ < 3`, then `(n : ℝ) ≤ 96 * ((n : ℝ) / Real.logb σ n)`.
2. If `3 ≤ tauParam n σ`, then `(n : ℝ) / (tauParam n σ : ℝ) ≤ 48 * ((n : ℝ) / Real.logb σ n)`. -/
theorem div_tau_le_mul_div_logb {n σ : ℕ} (hn : 2 ≤ n) (hσ : 2 ≤ σ) :
    (tauParam n σ < 3 → (n : ℝ) ≤ 96 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ))) ∧
    (3 ≤ tauParam n σ →
      (n : ℝ) / (tauParam n σ : ℝ) ≤ 48 * ((n : ℝ) / Real.logb (σ : ℝ) (n : ℝ))) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogσ_pos : (0 : ℝ) < Real.log (σ : ℝ) := Real.log_pos (by exact_mod_cast hσ)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlogb_eq : Real.logb (σ : ℝ) (n : ℝ) =
      Real.logb 2 (n : ℝ) / Real.logb 2 (σ : ℝ) := by
    simp only [Real.logb]
    field_simp
  have hlogbσ_pos : (0 : ℝ) < Real.logb 2 (σ : ℝ) := by
    rw [Real.logb]; positivity
  have hlogb_pos : (0 : ℝ) < Real.logb (σ : ℝ) (n : ℝ) := by
    rw [Real.logb]; positivity
  have hb_bound := charBits_le_two_mul_logb_two hσ
  have hn_bound := logb_two_le_two_mul_natLog hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  constructor
  · intro hlt
    have hnat : Nat.log 2 n < 24 * charBits σ := by
      unfold tauParam at hlt
      have := (Nat.div_lt_iff_lt_mul (show 0 < 8 * charBits σ by
        have := charBits_pos σ; omega)).mp hlt
      omega
    have hnat_real : (Nat.log 2 n : ℝ) ≤ 24 * (charBits σ : ℝ) := by exact_mod_cast hnat.le
    have hlogb_le : Real.logb (σ : ℝ) (n : ℝ) ≤ 96 := by
      rw [hlogb_eq, div_le_iff₀ hlogbσ_pos]
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hlogb_pos]
    nlinarith
  · intro hge
    have hnat_lt : Nat.log 2 n < 8 * charBits σ * (tauParam n σ + 1) := by
      have hpos : 0 < 8 * charBits σ := by have := charBits_pos σ; omega
      have := Nat.lt_mul_div_succ (Nat.log 2 n) hpos
      simpa only [tauParam] using this
    have h3 : 3 * (tauParam n σ + 1) ≤ 4 * tauParam n σ := by omega
    have hnat_le_tau : 3 * Nat.log 2 n ≤ 32 * charBits σ * tauParam n σ := by nlinarith
    have hnat_le_real : (3 : ℝ) * (Nat.log 2 n : ℝ) ≤
        32 * (charBits σ : ℝ) * (tauParam n σ : ℝ) := by exact_mod_cast hnat_le_tau
    have htau_pos : (0 : ℝ) < (tauParam n σ : ℝ) := by
      have : 0 < tauParam n σ := by omega
      exact_mod_cast this
    have hkey : Real.logb (σ : ℝ) (n : ℝ) ≤ 48 * (tauParam n σ : ℝ) := by
      rw [hlogb_eq, div_le_iff₀ hlogbσ_pos]
      nlinarith
    rw [mul_div_assoc', div_le_div_iff₀ htau_pos hlogb_pos]
    nlinarith

/-! ## Little-endian packed strings and 2-word extraction -/

/-- Pack `len` consecutive letters of `S` starting at `start` into a single natural number in
little-endian `b`-bit lanes (zero-padded beyond `S.length`). -/
def packChunk (b : ℕ) (S : List ℕ) (start len : ℕ) : ℕ :=
  ∑ j ∈ range len, S.getD (start + j) 0 * 2 ^ (j * b)

/-- Pack `S` into `⌈|S| / K⌉` machine words, each holding `K` letters in `b`-bit lanes. -/
def packString (b K : ℕ) (S : List ℕ) : List ℕ :=
  List.ofFn fun idx : Fin ((S.length + K - 1) / K) ↦ packChunk b S (idx.val * K) K

/-- Length of `packString b K S`. -/
@[simp]
theorem length_packString (b K : ℕ) (S : List ℕ) :
    (packString b K S).length = (S.length + K - 1) / K := by
  simp only [packString, List.length_ofFn]

/-- Each entry of `packString b K S` equals `packChunk b S (idx * K) K`. -/
theorem getD_packString {b K : ℕ} {S : List ℕ} (hK : 0 < K) (idx : ℕ) :
    (packString b K S).getD idx 0 = packChunk b S (idx * K) K := by
  by_cases hidx : idx < (S.length + K - 1) / K
  · simp only [packString, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
      Option.getD_some]
  · simp only [packString, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hidx, ↓reduceDIte,
      Option.getD_none]
    have hge : S.length ≤ idx * K := by
      have h1 : (S.length + K - 1) / K ≤ idx := Nat.le_of_not_lt hidx
      have hmul : (S.length + K - 1) / K * K ≤ idx * K := Nat.mul_le_mul_right K h1
      have hdiv := Nat.div_add_mod (S.length + K - 1) K
      have hmod := Nat.mod_lt (S.length + K - 1) hK
      have hcomm : K * ((S.length + K - 1) / K) = (S.length + K - 1) / K * K := Nat.mul_comm _ _
      omega
    symm
    unfold packChunk
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hge' : S.length ≤ idx * K + j := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge', Option.getD_none,
      Nat.zero_mul]

/-- Every lane of `packChunk b S start len` recovers `S.getD (start + j) 0` when all letters fit
in `b` bits. -/
theorem laneGet_packChunk {b : ℕ} {S : List ℕ} (hS : ∀ c ∈ S, c < 2 ^ b)
    (start len k : ℕ) :
    laneGet b (packChunk b S start len) k = if k < len then S.getD (start + k) 0 else 0 := by
  unfold packChunk
  refine laneGet_sum_mul_pow (fun j _ ↦ ?_) k
  by_cases hj : start + j < S.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hS _ (List.getElem_mem hj)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
      Option.getD_none]
    positivity

/-- `packChunk b S start len` fits in `len * b` bits. -/
theorem packChunk_lt {b : ℕ} {S : List ℕ} (hS : ∀ c ∈ S, c < 2 ^ b) (start len : ℕ) :
    packChunk b S start len < 2 ^ (len * b) := by
  induction len with
  | zero =>
    simp [packChunk]
  | succ len ih =>
    unfold packChunk
    rw [Finset.sum_range_succ]
    have hlast : S.getD (start + len) 0 < 2 ^ b := by
      by_cases hj : start + len < S.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        exact hS _ (List.getElem_mem hj)
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
          Option.getD_none]
        positivity
    have hsum : ∑ j ∈ range len, S.getD (start + j) 0 * 2 ^ (j * b) < 2 ^ (len * b) := ih
    have hpow : 2 ^ ((len + 1) * b) = 2 ^ b * 2 ^ (len * b) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    have hle : S.getD (start + len) 0 + 1 ≤ 2 ^ b := hlast
    calc ∑ j ∈ range len, S.getD (start + j) 0 * 2 ^ (j * b) +
            S.getD (start + len) 0 * 2 ^ (len * b)
        < 2 ^ (len * b) + S.getD (start + len) 0 * 2 ^ (len * b) :=
          Nat.add_lt_add_right hsum _
      _ = (S.getD (start + len) 0 + 1) * 2 ^ (len * b) := by ring
      _ ≤ 2 ^ b * 2 ^ (len * b) := Nat.mul_le_mul_right _ hle

/-- Two packed chunks of length `m` are equal iff their characters agree on `[0, m)`. -/
theorem packChunk_eq_iff {b : ℕ} {S : List ℕ} (hS : ∀ c ∈ S, c < 2 ^ b)
    (pos₁ pos₂ m : ℕ) :
    packChunk b S pos₁ m = packChunk b S pos₂ m ↔
      ∀ j < m, S.getD (pos₁ + j) 0 = S.getD (pos₂ + j) 0 := by
  constructor
  · intro heq j hj
    have := congrArg (fun w ↦ laneGet b w j) heq
    simpa only [laneGet_packChunk hS, hj, ↓reduceIte] using this
  · intro hall
    refine eq_of_forall_laneGet_eq_of_lt (packChunk_lt hS pos₁ m) (packChunk_lt hS pos₂ m)
      fun j hj ↦ ?_
    simpa only [laneGet_packChunk hS, hj, ↓reduceIte] using hall j hj

/-- Bit-lane characterization of right-shifting a packed word by `k * b` bits. -/
theorem laneGet_div_pow_mul {b w k j : ℕ} :
    laneGet b (w / 2 ^ (k * b)) j = laneGet b w (k + j) := by
  simp only [laneGet_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_mul]

/-- Bit-lane characterization of masking a packed word to `m * b` bits. -/
theorem laneGet_mod_pow_mul {b w m j : ℕ} :
    laneGet b (w % 2 ^ (m * b)) j = if j < m then laneGet b w j else 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_laneGet]
  by_cases hjm : j < m
  · simp only [hjm, ↓reduceIte, testBit_laneGet, Nat.testBit_mod_two_pow]
    by_cases ht : t < b
    · have hlt : j * b + t < m * b := by nlinarith
      simp only [ht, hlt, decide_true, Bool.true_and]
    · simp only [ht, decide_false, Bool.false_and]
  · simp only [hjm, ↓reduceIte, Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases ht : t < b
    · have hge : ¬ (j * b + t < m * b) := by nlinarith
      simp only [ht, hge, decide_true, decide_false, Bool.true_and, Bool.false_and]
    · simp only [ht, decide_false, Bool.false_and]

/-- **2-word extraction theorem**: Any `m ≤ K`-letter chunk `packChunk b S pos m` is extracted in
`O(1)` shifts/masks from at most two consecutive words `W₀ = (packString b K S).getD (pos/K) 0`
and `W₁ = (packString b K S).getD (pos/K + 1) 0`. -/
theorem extract_packString {b K m : ℕ} {S : List ℕ}
    (hK : 0 < K) (hm : m ≤ K) (hS : ∀ c ∈ S, c < 2 ^ b) (pos : ℕ) :
    let idx := pos / K
    let off := pos % K
    let r0 := K - off
    let W0 := (packString b K S).getD idx 0
    let W1 := (packString b K S).getD (idx + 1) 0
    let lo := W0 / 2 ^ (off * b)
    packChunk b S pos m =
      if m ≤ r0 then
        lo % 2 ^ (m * b)
      else
        lo + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b) := by
  intro idx off r0 W0 W1 lo
  have hoff : off < K := Nat.mod_lt pos hK
  have hpos_eq : idx * K + off = pos := by
    change pos / K * K + pos % K = pos
    rw [Nat.mul_comm]
    exact Nat.div_add_mod pos K
  have hW0 : W0 = packChunk b S (idx * K) K := getD_packString hK idx
  have hW1 : W1 = packChunk b S ((idx + 1) * K) K := getD_packString hK (idx + 1)
  have hr0_add : r0 + off = K := by omega
  have hlo_lt : lo < 2 ^ (r0 * b) := by
    have hW0_lt : W0 < 2 ^ (K * b) := hW0 ▸ packChunk_lt hS (idx * K) K
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hpow : 2 ^ (r0 * b) * 2 ^ (off * b) = 2 ^ (K * b) := by
      rw [← pow_add, ← Nat.add_mul, hr0_add]
    rwa [hpow]
  split_ifs with hmr0
  · refine eq_of_forall_laneGet_eq_of_lt (packChunk_lt hS pos m) (Nat.mod_lt _ (by positivity))
      fun j hj ↦ ?_
    simp only [lo, laneGet_packChunk hS, hj, ↓reduceIte, laneGet_mod_pow_mul, laneGet_div_pow_mul,
      hW0, show off + j < K by omega]
    congr 1
    omega
  · have hlt_rhs : lo + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b) < 2 ^ (m * b) := by
      have hmod_lt : W1 % 2 ^ ((m - r0) * b) < 2 ^ ((m - r0) * b) := Nat.mod_lt _ (by positivity)
      have hpow : 2 ^ ((m - r0) * b) * 2 ^ (r0 * b) = 2 ^ (m * b) := by
        rw [← pow_add, ← Nat.add_mul, show m - r0 + r0 = m by omega]
      calc lo + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b)
          < 2 ^ (r0 * b) + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b) := Nat.add_lt_add_right hlo_lt _
        _ = (W1 % 2 ^ ((m - r0) * b) + 1) * 2 ^ (r0 * b) := by ring
        _ ≤ 2 ^ ((m - r0) * b) * 2 ^ (r0 * b) := Nat.mul_le_mul_right _ hmod_lt
        _ = 2 ^ (m * b) := hpow
    refine eq_of_forall_laneGet_eq_of_lt (packChunk_lt hS pos m) hlt_rhs fun j hj ↦ ?_
    simp only [laneGet_packChunk hS, hj, ↓reduceIte]
    have hlane_add : laneGet b (lo + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b)) j =
        if j < r0 then laneGet b lo j
        else laneGet b (W1 % 2 ^ ((m - r0) * b)) (j - r0) := by
      apply Nat.eq_of_testBit_eq
      intro t
      rw [testBit_laneGet, testBit_add_mul_two_pow hlo_lt]
      by_cases hjr : j < r0
      · simp only [hjr, ↓reduceIte, testBit_laneGet]
        by_cases ht : t < b
        · have hbit_lt : j * b + t < r0 * b := by nlinarith
          simp only [ht, hbit_lt, decide_true, Bool.true_and, ↓reduceIte]
        · simp only [ht, decide_false, Bool.false_and]
      · simp only [hjr, ↓reduceIte, testBit_laneGet]
        by_cases ht : t < b
        · have hbit_ge : ¬ (j * b + t < r0 * b) := by nlinarith
          simp only [ht, hbit_ge, decide_true, Bool.true_and, ↓reduceIte]
          congr 1
          have hsub : (j - r0) + r0 = j := by omega
          have : r0 * b + ((j - r0) * b + t) = j * b + t := by
            calc r0 * b + ((j - r0) * b + t)
                = ((j - r0) + r0) * b + t := by ring
              _ = j * b + t := by rw [hsub]
          omega
        · simp only [ht, decide_false, Bool.false_and]
    rw [hlane_add]
    by_cases hjr : j < r0
    · simp only [hjr, ↓reduceIte, lo, laneGet_div_pow_mul, hW0, laneGet_packChunk hS,
        show off + j < K by omega]
      congr 1
      omega
    · simp only [hjr, ↓reduceIte, laneGet_mod_pow_mul, show j - r0 < m - r0 by omega, hW1,
        laneGet_packChunk hS, show j - r0 < K by omega]
      congr 1
      have h1 : (idx + 1) * K = idx * K + r0 + off := by
        calc (idx + 1) * K = idx * K + K := by ring
          _ = idx * K + (r0 + off) := by rw [hr0_add]
          _ = idx * K + r0 + off := by ring
      omega

/-! ## Four-Russians lookup tables (`revChunkFn`, `firstDiffFn`, `findPatFn`) -/

/-- Reverse the `τ` little-endian `b`-bit lanes of a packed word `x`. -/
def revChunkFn (b τ x : ℕ) : ℕ :=
  ∑ j ∈ range τ, laneGet b x (τ - 1 - j) * 2 ^ (j * b)

/-- Recurrence for `revChunkFn` at `0`. -/
@[simp]
theorem revChunkFn_zero (b τ : ℕ) : revChunkFn b τ 0 = 0 := by
  unfold revChunkFn
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp [laneGet_eq_div_mod]

/-- `revChunkFn b τ y < 2 ^ (τ * b)`. -/
theorem revChunkFn_lt (b τ y : ℕ) : revChunkFn b τ y < 2 ^ (τ * b) := by
  unfold revChunkFn
  have : ∀ k, ∑ j ∈ range k, laneGet b y (τ - 1 - j) * 2 ^ (j * b) < 2 ^ (k * b) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hlt := laneGet_lt b y (τ - 1 - k)
      have hpow : 2 ^ ((k + 1) * b) = 2 ^ b * 2 ^ (k * b) := by
        rw [← pow_add]; congr 1; ring
      rw [hpow]
      calc ∑ j ∈ range k, laneGet b y (τ - 1 - j) * 2 ^ (j * b) +
              laneGet b y (τ - 1 - k) * 2 ^ (k * b)
          < 2 ^ (k * b) + laneGet b y (τ - 1 - k) * 2 ^ (k * b) := Nat.add_lt_add_right ih _
        _ = (laneGet b y (τ - 1 - k) + 1) * 2 ^ (k * b) := by ring
        _ ≤ 2 ^ b * 2 ^ (k * b) := Nat.mul_le_mul_right _ hlt
  exact this τ

/-- `O(1)`-per-entry DP recurrence for `revChunkFn` on `x < 2 ^ (τ * b)`. -/
theorem revChunkFn_rec {b τ x : ℕ} (hτ : 1 ≤ τ) :
    revChunkFn b τ x =
      revChunkFn b τ (x / 2 ^ b) / 2 ^ b + (x % 2 ^ b) * 2 ^ ((τ - 1) * b) := by
  have hτ_sub : (τ - 1) + 1 = τ := by omega
  have hpow1 : 2 ^ ((τ - 1) * b) * 2 ^ b = 2 ^ (τ * b) := by
    rw [← pow_add, show (τ - 1) * b + b = ((τ - 1) + 1) * b by ring, hτ_sub]
  have hpow2 : 2 ^ b * 2 ^ ((τ - 1) * b) = 2 ^ (τ * b) := by
    rw [Nat.mul_comm, hpow1]
  have hdiv_lt : revChunkFn b τ (x / 2 ^ b) / 2 ^ b < 2 ^ ((τ - 1) * b) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), hpow1]
    exact revChunkFn_lt b τ _
  have hrhs_lt : revChunkFn b τ (x / 2 ^ b) / 2 ^ b + (x % 2 ^ b) * 2 ^ ((τ - 1) * b) <
      2 ^ (τ * b) := by
    have hmod_lt : x % 2 ^ b < 2 ^ b := Nat.mod_lt x (by positivity)
    calc revChunkFn b τ (x / 2 ^ b) / 2 ^ b + (x % 2 ^ b) * 2 ^ ((τ - 1) * b)
        < 2 ^ ((τ - 1) * b) + (x % 2 ^ b) * 2 ^ ((τ - 1) * b) := Nat.add_lt_add_right hdiv_lt _
      _ = (x % 2 ^ b + 1) * 2 ^ ((τ - 1) * b) := by ring
      _ ≤ 2 ^ b * 2 ^ ((τ - 1) * b) := Nat.mul_le_mul_right _ hmod_lt
      _ = 2 ^ (τ * b) := hpow2
  refine eq_of_forall_laneGet_eq_of_lt (revChunkFn_lt b τ x) hrhs_lt fun j hj ↦ ?_
  have hlane_lhs : laneGet b (revChunkFn b τ x) j = laneGet b x (τ - 1 - j) := by
    unfold revChunkFn
    simp only [laneGet_sum_mul_pow (fun k _ ↦ laneGet_lt b x _) j, hj, ↓reduceIte]
  rw [hlane_lhs]
  have hlane_rhs : laneGet b
      (revChunkFn b τ (x / 2 ^ b) / 2 ^ b + (x % 2 ^ b) * 2 ^ ((τ - 1) * b)) j =
      if j < τ - 1 then laneGet b (revChunkFn b τ (x / 2 ^ b) / 2 ^ b) j
      else laneGet b (x % 2 ^ b) (j - (τ - 1)) := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [testBit_laneGet, testBit_add_mul_two_pow hdiv_lt]
    by_cases hj1 : j < τ - 1
    · simp only [hj1, ↓reduceIte, testBit_laneGet]
      by_cases ht : t < b
      · have hlt : j * b + t < (τ - 1) * b := by nlinarith
        simp only [ht, hlt, decide_true, Bool.true_and, ↓reduceIte]
      · simp only [ht, decide_false, Bool.false_and]
    · simp only [hj1, ↓reduceIte, testBit_laneGet]
      by_cases ht : t < b
      · have hge : ¬ (j * b + t < (τ - 1) * b) := by nlinarith
        simp only [ht, hge, decide_true, Bool.true_and, ↓reduceIte]
        congr 1
        have hsub : (j - (τ - 1)) + (τ - 1) = j := by omega
        have : (τ - 1) * b + ((j - (τ - 1)) * b + t) = j * b + t := by
          calc (τ - 1) * b + ((j - (τ - 1)) * b + t)
              = ((j - (τ - 1)) + (τ - 1)) * b + t := by ring
            _ = j * b + t := by rw [hsub]
        omega
      · simp only [ht, decide_false, Bool.false_and]
  rw [hlane_rhs]
  by_cases hj1 : j < τ - 1
  · simp only [hj1, ↓reduceIte]
    have hdiv1 : laneGet b (revChunkFn b τ (x / 2 ^ b) / 2 ^ b) j =
        laneGet b (revChunkFn b τ (x / 2 ^ b)) (1 + j) := by
      simpa only [Nat.one_mul] using laneGet_div_pow_mul (b := b) (k := 1) (j := j)
    rw [hdiv1]
    unfold revChunkFn
    simp only [laneGet_sum_mul_pow (fun k _ ↦ laneGet_lt b _ _) (1 + j), show 1 + j < τ by omega,
      ↓reduceIte]
    have hdiv2 : laneGet b (x / 2 ^ b) (τ - 1 - (1 + j)) =
        laneGet b x (1 + (τ - 1 - (1 + j))) := by
      simpa only [Nat.one_mul] using laneGet_div_pow_mul (b := b) (k := 1)
    rw [hdiv2]
    congr 1
    omega
  · simp only [hj1, ↓reduceIte]
    have hjeq : j = τ - 1 := by omega
    subst hjeq
    simp only [Nat.sub_self, laneGet_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one,
      Nat.mod_mod]

/-- Reversing a `τ`-letter chunk of `S` yields the corresponding `τ`-letter chunk of `S.reverse`. -/
theorem revChunkFn_packChunk {b τ : ℕ} {S : List ℕ}
    (hS : ∀ c ∈ S, c < 2 ^ b) {pos : ℕ} (hpos : pos + τ ≤ S.length) :
    revChunkFn b τ (packChunk b S pos τ) = packChunk b S.reverse (S.length - pos - τ) τ := by
  have hSrev : ∀ c ∈ S.reverse, c < 2 ^ b := fun c hc ↦ hS c (List.mem_reverse.mp hc)
  refine eq_of_forall_laneGet_eq_of_lt (revChunkFn_lt b τ _) (packChunk_lt hSrev _ _) fun j hj ↦ ?_
  unfold revChunkFn
  rw [laneGet_sum_mul_pow (fun k _ ↦ laneGet_lt b _ _) j]
  simp only [hj, ↓reduceIte, laneGet_packChunk hS, show τ - 1 - j < τ by omega,
    laneGet_packChunk hSrev]
  have hidx1 : pos + (τ - 1 - j) < S.length := by omega
  have hidx2 : S.length - pos - τ + j < S.reverse.length := by
    simp only [List.length_reverse]; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx1,
    List.getElem?_eq_getElem hidx2, Option.getD_some, List.getElem_reverse]
  congr 1
  omega

/-- Index of the lowest nonzero `b`-bit lane of `x` below `τ`, or `τ` if all `τ` lanes are `0`. -/
def firstDiffFn (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | τ + 1, x => if x % 2 ^ b ≠ 0 then 0 else 1 + firstDiffFn b τ (x / 2 ^ b)

/-- `firstDiffFn b τ x ≤ τ`. -/
theorem firstDiffFn_le (b τ x : ℕ) : firstDiffFn b τ x ≤ τ := by
  induction τ generalizing x with
  | zero => simp [firstDiffFn]
  | succ τ ih =>
    unfold firstDiffFn
    split_ifs
    · omega
    · have := ih (x / 2 ^ b); omega

/-- `firstDiffFn b τ 0 = τ`. -/
@[simp]
theorem firstDiffFn_zero (b τ : ℕ) : firstDiffFn b τ 0 = τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    unfold firstDiffFn
    simp only [Nat.zero_mod, ne_eq, not_true_eq_false, ↓reduceIte, Nat.zero_div, ih]
    omega

/-- Exact characterization of `firstDiffFn b τ x`: `k ≤ firstDiffFn b τ x` iff `k ≤ τ` and lanes
`0 .. k - 1` of `x` are all `0`. -/
theorem le_firstDiffFn_iff (b τ x k : ℕ) :
    k ≤ firstDiffFn b τ x ↔ k ≤ τ ∧ ∀ j < k, laneGet b x j = 0 := by
  induction τ generalizing x k with
  | zero =>
    simp only [firstDiffFn, Nat.le_zero]
    constructor
    · rintro rfl; exact ⟨rfl, fun j hj ↦ by omega⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ τ ih =>
    unfold firstDiffFn
    by_cases h0 : x % 2 ^ b = 0
    · simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
      cases k with
      | zero => simp
      | succ k =>
        rw [Nat.add_comm 1, Nat.succ_le_succ_iff, ih]
        constructor
        · rintro ⟨hkτ, hall⟩
          refine ⟨by omega, fun j hj ↦ ?_⟩
          cases j with
          | zero => simpa only [laneGet_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one] using h0
          | succ j =>
            have := hall j (by omega)
            rwa [show x / 2 ^ b = x / 2 ^ (1 * b) by rw [Nat.one_mul], laneGet_div_pow_mul,
              Nat.add_comm] at this
        · rintro ⟨hkτ, hall⟩
          refine ⟨by omega, fun j hj ↦ ?_⟩
          have := hall (j + 1) (by omega)
          rwa [show x / 2 ^ b = x / 2 ^ (1 * b) by rw [Nat.one_mul], laneGet_div_pow_mul,
            Nat.add_comm]
    · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, Nat.le_zero]
      constructor
      · rintro rfl; exact ⟨Nat.zero_le _, fun j hj ↦ by omega⟩
      · rintro ⟨_, hall⟩
        by_contra hk
        have hzero := hall 0 (Nat.pos_of_ne_zero hk)
        simp only [laneGet_eq_div_mod, Nat.zero_mul, pow_zero, Nat.div_one] at hzero
        exact h0 hzero

/-- `O(1)`-per-entry DP recurrence for `firstDiffFn` on `0 < x < 2 ^ (τ * b)`. -/
theorem firstDiffFn_rec {b τ x : ℕ} (hτ : 1 ≤ τ) (hx0 : 0 < x) (hx : x < 2 ^ (τ * b)) :
    firstDiffFn b τ x =
      if x % 2 ^ b ≠ 0 then 0 else 1 + firstDiffFn b τ (x / 2 ^ b) := by
  cases τ with
  | zero => omega
  | succ τ' =>
    conv_lhs => unfold firstDiffFn
    split_ifs with h0
    · rfl
    · congr 1
      have hdiv_pos : 0 < x / 2 ^ b := by
        have := Nat.div_add_mod x (2 ^ b)
        have hmod0 : x % 2 ^ b = 0 := not_not.mp h0
        have hpos : 0 < 2 ^ b := by positivity
        nlinarith
      have hdiv_lt : x / 2 ^ b < 2 ^ (τ' * b) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        have hpow : 2 ^ (τ' * b) * 2 ^ b = 2 ^ ((τ' + 1) * b) := by
          rw [← pow_add]; congr 1; ring
        rwa [hpow]
      have hne_all : ¬ ∀ j < τ', laneGet b (x / 2 ^ b) j = 0 := by
        intro hall
        have hzero : x / 2 ^ b = 0 := by
          refine eq_of_forall_laneGet_eq_of_lt hdiv_lt (by positivity) fun j hj ↦ ?_
          rw [hall j hj]
          simp [laneGet_eq_div_mod]
        omega
      have hlt_τ' : firstDiffFn b τ' (x / 2 ^ b) < τ' := by
        have hle := firstDiffFn_le b τ' (x / 2 ^ b)
        by_contra hge
        have heq : firstDiffFn b τ' (x / 2 ^ b) = τ' := by omega
        have := (le_firstDiffFn_iff b τ' (x / 2 ^ b) τ').mp (le_of_eq heq.symm)
        exact hne_all this.2
      apply Nat.le_antisymm
      · rw [le_firstDiffFn_iff]
        have h := (le_firstDiffFn_iff b τ' (x / 2 ^ b) (firstDiffFn b τ' (x / 2 ^ b))).mp le_rfl
        exact ⟨by omega, h.2⟩
      · rw [le_firstDiffFn_iff]
        have h := (le_firstDiffFn_iff b (τ' + 1) (x / 2 ^ b)
          (firstDiffFn b (τ' + 1) (x / 2 ^ b))).mp le_rfl
        have hlt_s : firstDiffFn b (τ' + 1) (x / 2 ^ b) < τ' := by
          by_contra hge
          exact hne_all fun j hj ↦ h.2 j (by omega)
        exact ⟨by omega, h.2⟩

/-- Bitwise XOR distributes over `laneGet`. -/
theorem laneGet_xor (b u v j : ℕ) :
    laneGet b (u ^^^ v) j = laneGet b u j ^^^ laneGet b v j := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [testBit_laneGet, Nat.testBit_xor]
  cases decide (t < b) <;> simp

/-- **Short LCP via XOR + `firstDiffFn`**: For `m ≤ τ` and `pos₁ + m ≤ |S|`, `pos₂ + m ≤ |S|`,
`min m (firstDiffFn b τ (packChunk b S pos₁ m ^^^ packChunk b S pos₂ m))` equals
`min m (List.lcpLen (S.drop pos₁) (S.drop pos₂))`. -/
theorem min_firstDiffFn_xor_eq_lcpLen {b τ m pos₁ pos₂ : ℕ} {S : List ℕ}
    (hm : m ≤ τ) (hS : ∀ c ∈ S, c < 2 ^ b)
    (h1 : pos₁ + m ≤ S.length) (h2 : pos₂ + m ≤ S.length) :
    min m (firstDiffFn b τ (packChunk b S pos₁ m ^^^ packChunk b S pos₂ m)) =
      min m (List.lcpLen (S.drop pos₁) (S.drop pos₂)) := by
  set u := packChunk b S pos₁ m
  set v := packChunk b S pos₂ m
  apply Nat.le_antisymm <;> refine le_min (min_le_left _ _) ?_
  · rw [List.le_lcpLen_iff]
    set k := min m (firstDiffFn b τ (u ^^^ v))
    have hk_le_m : k ≤ m := min_le_left _ _
    have hk_le_fd : k ≤ firstDiffFn b τ (u ^^^ v) := min_le_right _ _
    have hlanes := ((le_firstDiffFn_iff b τ (u ^^^ v) k).mp hk_le_fd).2
    refine ⟨by simp only [List.length_drop]; omega, by simp only [List.length_drop]; omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      simp only [List.length_take, List.length_drop] at hj1
      have hjk : j < k := by omega
      have hjm : j < m := by omega
      simp only [List.getElem_take, List.getElem_drop]
      have hxor0 := hlanes j hjk
      simp only [u, v, laneGet_xor, laneGet_packChunk hS, hjm, ↓reduceIte] at hxor0
      have heq_getD : S.getD (pos₁ + j) 0 = S.getD (pos₂ + j) 0 := eq_of_xor_eq_zero hxor0
      have hp1 : pos₁ + j < S.length := by omega
      have hp2 : pos₂ + j < S.length := by omega
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
        List.getElem?_eq_getElem hp2, Option.getD_some] using heq_getD
  · rw [le_firstDiffFn_iff]
    set k := min m (List.lcpLen (S.drop pos₁) (S.drop pos₂))
    have hk_le_m : k ≤ m := min_le_left _ _
    have hk_le_lcp : k ≤ List.lcpLen (S.drop pos₁) (S.drop pos₂) := min_le_right _ _
    have htake := ((List.le_lcpLen_iff).mp hk_le_lcp).2.2
    refine ⟨by omega, fun j hj ↦ ?_⟩
    have hjm : j < m := by omega
    simp only [u, v, laneGet_xor, laneGet_packChunk hS, hjm, ↓reduceIte]
    have hj_len : j < ((S.drop pos₁).take k).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hget := congrArg (fun l : List ℕ ↦ l[j]?) htake
    rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem (htake ▸ hj_len)] at hget
    have hval := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop] at hval
    have hp1 : pos₁ + j < S.length := by omega
    have hp2 : pos₂ + j < S.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
      List.getElem?_eq_getElem hp2, Option.getD_some, hval, Nat.xor_self]

/-- Smallest offset `r < s` where `P0` occurs as a `τ`-letter packed window in `W`, or `s`
if none. -/
def findPatFn (b τ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | s + 1, P0, W =>
    if W % 2 ^ (τ * b) = P0 then 0 else 1 + findPatFn b τ s P0 (W / 2 ^ b)

/-- `findPatFn b τ s P0 W ≤ s`. -/
theorem findPatFn_le (b τ s P0 W : ℕ) : findPatFn b τ s P0 W ≤ s := by
  induction s generalizing W with
  | zero => simp [findPatFn]
  | succ s ih =>
    unfold findPatFn
    split_ifs
    · omega
    · have := ih (W / 2 ^ b); omega

/-- Characterization of `findPatFn`: `r = findPatFn b τ s P0 W < s` iff `r` is the smallest offset
`< s` matching `P0`, and `findPatFn b τ s P0 W = s` iff no offset `< s` matches `P0`. -/
theorem findPatFn_spec (b τ s P0 W : ℕ) :
    (∀ r < findPatFn b τ s P0 W, (W / 2 ^ (r * b)) % 2 ^ (τ * b) ≠ P0) ∧
    (findPatFn b τ s P0 W < s →
      (W / 2 ^ (findPatFn b τ s P0 W * b)) % 2 ^ (τ * b) = P0) := by
  induction s generalizing W with
  | zero => simp [findPatFn]
  | succ s ih =>
    unfold findPatFn
    split_ifs with h0
    · exact ⟨fun r hr ↦ by omega, fun _ ↦ by simpa only [Nat.zero_mul, pow_zero, Nat.div_one]⟩
    · obtain ⟨hprev_ne, hprev_eq⟩ := ih (W / 2 ^ b)
      constructor
      · intro r hr
        cases r with
        | zero => simpa only [Nat.zero_mul, pow_zero, Nat.div_one] using h0
        | succ r =>
          have := hprev_ne r (by omega)
          rwa [Nat.div_div_eq_div_mul, ← pow_add, show b + r * b = (r + 1) * b by ring] at this
      · intro hlt
        have := hprev_eq (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_add,
          show b + findPatFn b τ s P0 (W / 2 ^ b) * b =
            (1 + findPatFn b τ s P0 (W / 2 ^ b)) * b by ring] at this

/-- `O(1)`-per-entry DP recurrence for `findPatFn`. -/
theorem findPatFn_rec {b τ s P0 W : ℕ} (hs : 1 ≤ s) :
    findPatFn b τ s P0 W =
      if W % 2 ^ (τ * b) = P0 then 0
      else min s (findPatFn b τ s P0 (W / 2 ^ b) + 1) := by
  cases s with
  | zero => omega
  | succ s' =>
    conv_lhs => unfold findPatFn
    split_ifs with h0
    · rfl
    · set W' := W / 2 ^ b
      have h1 := findPatFn_le b τ s' P0 W'
      have hspec1 := findPatFn_spec b τ s' P0 W'
      have hspec2 := findPatFn_spec b τ (s' + 1) P0 W'
      by_cases hlt : findPatFn b τ s' P0 W' < s'
      · have hmatch := hspec1.2 hlt
        have hge : findPatFn b τ s' P0 W' ≤ findPatFn b τ (s' + 1) P0 W' := by
          by_contra hlt2
          have := hspec1.1 _ (Nat.lt_of_not_ge hlt2)
          exact this (hspec2.2 (by omega))
        have hle : findPatFn b τ (s' + 1) P0 W' ≤ findPatFn b τ s' P0 W' := by
          by_contra hlt2
          exact hspec2.1 _ (Nat.lt_of_not_ge hlt2) hmatch
        omega
      · have heq1 : findPatFn b τ s' P0 W' = s' := by omega
        have hge : s' ≤ findPatFn b τ (s' + 1) P0 W' := by
          by_contra hlt2
          have hlt' : findPatFn b τ (s' + 1) P0 W' < s' := Nat.lt_of_not_ge hlt2
          have hne := hspec1.1 (findPatFn b τ (s' + 1) P0 W') (by omega)
          exact hne (hspec2.2 (by omega))
        omega

/-- On a packed `(τ + s)`-letter window of `S`, offset `r < s` matches `P0 = packChunk b S 0 τ`
iff `S.take τ <+: S.drop (pos + r)` (when `pos + τ + s ≤ S.length`). -/
theorem window_match_iff_prefix_drop {b τ s pos r : ℕ} {S : List ℕ}
    (hS : ∀ c ∈ S, c < 2 ^ b) (hr : r < s) (hpos : pos + τ + s ≤ S.length) :
    (packChunk b S pos (τ + s) / 2 ^ (r * b)) % 2 ^ (τ * b) = packChunk b S 0 τ ↔
      S.take τ <+: S.drop (pos + r) := by
  have hchunk_eq :
      (packChunk b S pos (τ + s) / 2 ^ (r * b)) % 2 ^ (τ * b) = packChunk b S (pos + r) τ := by
    refine eq_of_forall_laneGet_eq_of_lt (Nat.mod_lt _ (by positivity))
      (packChunk_lt hS (pos + r) τ) fun j hj ↦ ?_
    simp only [laneGet_mod_pow_mul, hj, ↓reduceIte, laneGet_div_pow_mul, laneGet_packChunk hS,
      show r + j < τ + s by omega]
    congr 1
    omega
  rw [hchunk_eq, packChunk_eq_iff hS, List.prefix_iff_eq_take]
  constructor
  · intro hall
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      simp only [List.length_take] at hj1
      have hjτ : j < τ := by omega
      simp only [List.getElem_take, List.getElem_drop]
      have h1 := hall j hjτ
      have hp1 : pos + r + j < S.length := by omega
      have hp2 : j < S.length := by omega
      simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
        List.getElem?_eq_getElem hp2, Option.getD_some] using h1.symm
  · intro htake j hj
    have hj_len : j < (S.take τ).length := by simp only [List.length_take]; omega
    have hget := congrArg (fun l : List ℕ ↦ l[j]?) htake
    rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem (htake ▸ hj_len)] at hget
    have hval := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop] at hval
    have hp1 : pos + r + j < S.length := by omega
    have hp2 : j < S.length := by omega
    simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
      List.getElem?_eq_getElem hp2, Option.getD_some] using hval.symm

/-! ## Branch 1 (aperiodic prefix `per(P₀) > s`) and Branch 2 (periodic prefix `per(P₀) ≤ s`) -/

/-- **Branch 1 block-uniqueness theorem**: If `s < minPeriod (S.take τ)` and `P₀ = S.take τ` occurs
at two positions `pos₁ < pos₂` in `S`, then `s < pos₂ - pos₁` (so at most one occurrence lies in
each `s`-block `[k * s, (k + 1) * s)`). -/
theorem branch1_block_unique {α : Type*} [DecidableEq α] {S : List α} {τ s pos₁ pos₂ : ℕ}
    (hτ : τ ≤ S.length) (hs_lt : s < minPeriod (S.take τ))
    (h1 : pos₁ + τ ≤ S.length) (h2 : pos₂ + τ ≤ S.length)
    (hp1 : S.take τ <+: S.drop pos₁) (hp2 : S.take τ <+: S.drop pos₂)
    (hlt : pos₁ < pos₂) :
    s < pos₂ - pos₁ := by
  by_contra hle
  have hd_lt : pos₂ - pos₁ < τ := by
    have := minPeriod_add_maxBorderLen (S.take τ)
    simp only [List.length_take, Nat.min_eq_left hτ] at this
    omega
  have hper : IsPeriod (S.take τ) (pos₂ - pos₁) := by
    intro i hi
    simp only [List.length_take, Nat.min_eq_left hτ] at hi
    simp only [List.getElem_take]
    have hocc1 : IsOccurrence (S.take τ) S pos₁ := by
      rw [isOccurrence_iff]
      simpa only [List.length_take, Nat.min_eq_left hτ] using And.intro h1 hp1
    have hocc2 : IsOccurrence (S.take τ) S pos₂ := by
      rw [isOccurrence_iff]
      simpa only [List.length_take, Nat.min_eq_left hτ] using And.intro h2 hp2
    have g1 := (isOccurrence_iff_getElem.mp hocc1).2 (i + (pos₂ - pos₁))
      (by simp only [List.length_take]; omega)
    have g2 := (isOccurrence_iff_getElem.mp hocc2).2 i
      (by simp only [List.length_take]; omega)
    simp only [List.getElem_take] at g1 g2
    rw [← g2, ← g1]
    congr 1
    omega
  have hmin_le := minPeriod_le_of_isPeriod (by omega : 0 < pos₂ - pos₁) hper
  omega

/-- Maximal `q`-periodic prefix length `m₀ = q + lcpLen S (S.drop q)` of `S`. -/
@[expose] def maxPeriodPrefixLen {α : Type*} [DecidableEq α] (S : List α) (q : ℕ) : ℕ :=
  q + List.lcpLen S (S.drop q)

/-- `q ≤ maxPeriodPrefixLen S q`. -/
theorem le_maxPeriodPrefixLen {α : Type*} [DecidableEq α] (S : List α) (q : ℕ) :
    q ≤ maxPeriodPrefixLen S q :=
  Nat.le_add_right q _

/-- `S.take m` has period `q` iff `m ≤ maxPeriodPrefixLen S q` (when `q ≤ S.length` and
`m ≤ S.length`). -/
theorem isPeriod_take_iff_le_maxPeriodPrefixLen {α : Type*} [DecidableEq α]
    {S : List α} {q m : ℕ} (hq : q ≤ S.length) (hm : m ≤ S.length) :
    IsPeriod (S.take m) q ↔ m ≤ maxPeriodPrefixLen S q := by
  unfold maxPeriodPrefixLen
  by_cases hmq : m ≤ q
  · simp only [show m ≤ q + List.lcpLen S (S.drop q) by omega, iff_true]
    intro i hi
    simp only [List.length_take] at hi
    omega
  · have hiff : m ≤ q + List.lcpLen S (S.drop q) ↔ m - q ≤ List.lcpLen S (S.drop q) := by omega
    rw [hiff, List.le_lcpLen_iff]
    simp only [List.length_drop]
    constructor
    · intro hper
      refine ⟨by omega, by omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        simp only [List.length_take] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        have h1 := hper i (by simp only [List.length_take]; omega)
        simp only [List.getElem_take] at h1
        simpa only [Nat.add_comm] using h1
    · rintro ⟨_, _, htake⟩ i hi
      simp only [List.length_take] at hi
      simp only [List.getElem_take]
      have hi_len : i < (S.take (m - q)).length := by simp only [List.length_take]; omega
      have hget := congrArg (fun l : List α ↦ l[i]?) htake
      rw [List.getElem?_eq_getElem hi_len, List.getElem?_eq_getElem (htake ▸ hi_len)] at hget
      have hval := Option.some.inj hget
      simp only [List.getElem_take, List.getElem_drop] at hval
      simpa only [Nat.add_comm] using hval

/-- `maxPeriodPrefixLen S q ≤ S.length` when `q ≤ S.length`. -/
theorem maxPeriodPrefixLen_le_length {α : Type*} [DecidableEq α] {S : List α} {q : ℕ}
    (hq : q ≤ S.length) :
    maxPeriodPrefixLen S q ≤ S.length := by
  unfold maxPeriodPrefixLen
  have := List.lcpLen_le_length_right S (S.drop q)
  simp only [List.length_drop] at this
  omega

/-- If `m₀ = maxPeriodPrefixLen S q < S.length` (with `q ≤ S.length`), then `m₀ - q` is a
break: `S[m₀ - q] ≠ S[m₀]`. -/
theorem getElem_ne_at_maxPeriodPrefixLen {α : Type*} [DecidableEq α] {S : List α} {q : ℕ}
    (hq : q ≤ S.length) (h_lt : maxPeriodPrefixLen S q < S.length) :
    S[maxPeriodPrefixLen S q - q]'(by omega) ≠ S[maxPeriodPrefixLen S q]'h_lt := by
  intro heq
  have hq_le_m0 : q ≤ maxPeriodPrefixLen S q := le_maxPeriodPrefixLen S q
  have hper_m0 : IsPeriod (S.take (maxPeriodPrefixLen S q)) q :=
    (isPeriod_take_iff_le_maxPeriodPrefixLen hq (le_of_lt h_lt)).mpr le_rfl
  have hper_succ : IsPeriod (S.take (maxPeriodPrefixLen S q + 1)) q := by
    intro i hi
    simp only [List.length_take] at hi
    simp only [List.getElem_take]
    by_cases hlast : i + q = maxPeriodPrefixLen S q
    · have hi_eq : i = maxPeriodPrefixLen S q - q := by omega
      have h1 : S[i]'(by omega) = S[maxPeriodPrefixLen S q - q]'(by omega) := by congr 1
      have h2 : S[i + q]'(by omega) = S[maxPeriodPrefixLen S q]'h_lt := by congr 1
      rw [h1, h2]
      exact heq
    · have := hper_m0 i (by simp only [List.length_take]; omega)
      simpa only [List.getElem_take] using this
  have hle := (isPeriod_take_iff_le_maxPeriodPrefixLen hq (by omega)).mp hper_succ
  omega

/-- **Branch 2, Mode 1 (`m₀ = S.length`)**:
If `q = minPeriod (S.take τ) ≤ τ / 3` (with `τ ≤ S.length`, `τ ≥ 3`) and
`maxPeriodPrefixLen S q = S.length`, then:
1. `minPeriod S = q` and `IsPeriod S q`;
2. For all `1 ≤ L < S.length`: if `L % q = 0` then `lcpLen S (S.drop L) = S.length - L`,
   otherwise `lcpLen S (S.drop L) < τ`. -/
theorem branch2_mode1_lcp {α : Type*} [DecidableEq α] {S : List α} {τ : ℕ}
    (hτ : 3 ≤ τ) (hτ_le : τ ≤ S.length)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hfull : maxPeriodPrefixLen S (minPeriod (S.take τ)) = S.length) :
    let q := minPeriod (S.take τ)
    minPeriod S = q ∧ IsPeriod S q ∧
    ∀ L, 1 ≤ L → L < S.length →
      if L % q = 0 then List.lcpLen S (S.drop L) = S.length - L
      else List.lcpLen S (S.drop L) < τ := by
  intro q
  have hP0_len : (S.take τ).length = τ := by simp only [List.length_take]; omega
  have hq_pos : 0 < q := minPeriod_pos (by omega)
  have hq_le_len : q ≤ S.length := by omega
  have hS_per : IsPeriod S q := by
    have := (isPeriod_take_iff_le_maxPeriodPrefixLen hq_le_len le_rfl).mpr (le_of_eq hfull.symm)
    simpa only [List.take_length] using this
  have hmin_eq : minPeriod S = q := by
    apply Nat.le_antisymm
    · exact minPeriod_le_of_isPeriod hq_pos hS_per
    · have hS_min_per : IsPeriod (S.take τ) (minPeriod S) := by
        intro i hi
        simp only [List.length_take] at hi
        simp only [List.getElem_take]
        exact isPeriod_minPeriod (by omega) i (by omega)
      exact minPeriod_le_of_isPeriod (minPeriod_pos (by omega)) hS_min_per
  refine ⟨hmin_eq, hS_per, fun L hL1 hLn ↦ ?_⟩
  split_ifs with hdiv
  · apply Nat.le_antisymm
    · simpa only [List.length_drop] using List.lcpLen_le_length_right S (S.drop L)
    · rw [List.le_lcpLen_iff]
      refine ⟨by omega, by simp only [List.length_drop]; omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        simp only [List.length_take] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hdiv
        exact getElem_eq_of_isPeriod_of_mod_eq hq_pos hS_per (by omega) (by omega)
          (by rw [hk, Nat.mul_add_mod])
  · by_contra hge
    have hτ_le_lcp : τ ≤ List.lcpLen S (S.drop L) := Nat.le_of_not_lt hge
    have htake := ((List.le_lcpLen_iff).mp hτ_le_lcp).2.2
    have hLτ : L + τ ≤ S.length := by
      have := ((List.le_lcpLen_iff).mp hτ_le_lcp).2.1
      simp only [List.length_drop] at this
      omega
    set r := L % q
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hdiv
    have hr_lt : r < q := Nat.mod_lt L hq_pos
    have hr_per : IsPeriod (S.take τ) r := by
      intro i hi
      simp only [List.length_take] at hi
      simp only [List.getElem_take]
      have hi_len : i < (S.take τ).length := by simp only [List.length_take]; omega
      have hget := congrArg (fun l : List α ↦ l[i]?) htake
      rw [List.getElem?_eq_getElem hi_len, List.getElem?_eq_getElem (htake ▸ hi_len)] at hget
      have hval := Option.some.inj hget
      simp only [List.getElem_take, List.getElem_drop] at hval
      rw [hval]
      apply getElem_eq_of_isPeriod_of_mod_eq hq_pos hS_per (by omega) (by omega)
      dsimp only [r]
      rw [Nat.add_comm i (L % q), Nat.add_mod (L % q), Nat.mod_mod, ← Nat.add_mod]
    have hle := minPeriod_le_of_isPeriod hr_pos hr_per
    omega

/-- A position `x` is a `q`-break of `S` if `x + q < |S|` and `S[x] ≠ S[x + q]`. -/
@[expose] def IsBreak {α : Type*} (S : List α) (q x : ℕ) : Prop :=
  ∃ h : x + q < S.length, S[x]'(by omega) ≠ S[x + q]'h

/-- Decidability of `IsBreak`. -/
private instance instDecidableIsBreak {α : Type*} [DecidableEq α] (S : List α) (q x : ℕ) :
    Decidable (IsBreak S q x) :=
  if h : x + q < S.length then
    if hne : S[x]'(by omega) ≠ S[x + q]'h then isTrue ⟨h, hne⟩
    else isFalse fun ⟨_, hne'⟩ ↦ hne hne'
  else isFalse fun ⟨h', _⟩ ↦ h h'

/-- Smallest `q`-break of `S` at or after `start`, or `S.length - q` if none exists. -/
def firstBreakFrom {α : Type*} [DecidableEq α] (S : List α) (q start : ℕ) : ℕ :=
  match ((List.range (S.length - q)).filter fun x ↦
      decide (start ≤ x ∧ IsBreak S q x)) with
  | [] => S.length - q
  | x :: _ => x

/-- When `start ≥ |S| - q`, no break lies at or after `start`, so `firstBreakFrom` returns
`|S| - q`. -/
theorem firstBreakFrom_eq_of_ge {α : Type*} [DecidableEq α] {S : List α} {q start : ℕ}
    (hge : S.length - q ≤ start) : firstBreakFrom S q start = S.length - q := by
  unfold firstBreakFrom
  have hnil : ((List.range (S.length - q)).filter fun x ↦
      decide (start ≤ x ∧ IsBreak S q x)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.mem_range] at hx
    simp only [decide_eq_true_eq]
    intro ⟨h1, _⟩
    omega
  rw [hnil]

/-- Block-indexed next-break array `nextBreak[k] = firstBreakFrom S q ((k + 1) * s)`. -/
@[expose] def nextBreakFn {α : Type*} [DecidableEq α] (S : List α) (q s k : ℕ) : ℕ :=
  firstBreakFrom S q ((k + 1) * s)

/-- Exact specification of `firstBreakFrom S q start`:
1. `start ≤ firstBreakFrom S q start ≤ S.length - q` (when `start ≤ S.length - q`),
2. No `x ∈ [start, firstBreakFrom S q start)` is a break,
3. If `firstBreakFrom S q start < S.length - q`, then `firstBreakFrom S q start` is a break. -/
theorem firstBreakFrom_spec {α : Type*} [DecidableEq α] (S : List α) (q start : ℕ)
    (hstart : start ≤ S.length - q) :
    let b := firstBreakFrom S q start
    start ≤ b ∧ b ≤ S.length - q ∧
    (∀ x, start ≤ x → x < b → ¬ IsBreak S q x) ∧
    (b < S.length - q → IsBreak S q b) := by
  dsimp only [firstBreakFrom]
  set l := (List.range (S.length - q)).filter fun x ↦ decide (start ≤ x ∧ IsBreak S q x)
  have hsorted : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmem : ∀ x, x ∈ l ↔ x < S.length - q ∧ start ≤ x ∧ IsBreak S q x := by
    intro x
    simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
  cases hl : l with
  | nil =>
    dsimp only
    refine ⟨hstart, le_rfl, fun x hx1 hx2 hbr ↦ ?_, fun hlt ↦ by omega⟩
    have : x ∈ l := (hmem x).mpr ⟨hx2, hx1, hbr⟩
    rw [hl] at this
    exact List.not_mem_nil this
  | cons x xs =>
    dsimp only
    have hx_mem : x ∈ l := hl ▸ List.mem_cons_self ..
    obtain ⟨hx_lt, hx_ge, hx_br⟩ := (hmem x).mp hx_mem
    refine ⟨hx_ge, le_of_lt hx_lt, fun y hy1 hy2 hbr ↦ ?_, fun _ ↦ hx_br⟩
    have hy_mem : y ∈ l := (hmem y).mpr ⟨by omega, hy1, hbr⟩
    rw [hl] at hy_mem hsorted
    rcases List.mem_cons.mp hy_mem with rfl | htail
    · omega
    · have := (List.pairwise_cons.mp hsorted).1 y htail
      omega

/-- **Branch 2, Mode 2 (`m₀ < S.length`)**:
If `q = minPeriod (S.take τ) ≤ s = τ / 3` (`3 ≤ τ ≤ S.length`),
`m₀ = maxPeriodPrefixLen S q < S.length`, `L + τ ≤ S.length`, and `S.take τ <+: S.drop L`,
then setting `bL = nextBreakFn S q s (L / s) + q`:
1. `L + τ ≤ bL ≤ S.length`,
2. If `bL - L < m₀`, then `List.lcpLen S (S.drop L) = bL - L`,
3. If `m₀ < bL - L`, then `List.lcpLen S (S.drop L) = m₀`,
4. If `bL - L = m₀`, then `L = bL - m₀` (uniquely determined by `L / s`) and
   `m₀ ≤ List.lcpLen S (S.drop L)`. -/
theorem branch2_mode2_lcp {α : Type*} [DecidableEq α] {S : List α} {τ L : ℕ}
    (hτ : 3 ≤ τ) (hτ_le : τ ≤ S.length)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hLτ : L + τ ≤ S.length)
    (hpref : S.take τ <+: S.drop L) :
    let q := minPeriod (S.take τ)
    let s := τ / 3
    let m₀ := maxPeriodPrefixLen S q
    let bL := nextBreakFn S q s (L / s) + q
    L + τ ≤ bL ∧ bL ≤ S.length ∧
    (bL - L < m₀ → List.lcpLen S (S.drop L) = bL - L) ∧
    (m₀ < bL - L → List.lcpLen S (S.drop L) = m₀) ∧
    (bL - L = m₀ → L = bL - m₀ ∧ m₀ ≤ List.lcpLen S (S.drop L)) := by
  intro q s m₀ bL
  have hP0_len : (S.take τ).length = τ := by simp only [List.length_take]; omega
  have hq_pos : 0 < q := minPeriod_pos (by omega)
  have hs_pos : 0 < s := by omega
  have hq_per_P0 : IsPeriod (S.take τ) q := isPeriod_minPeriod (by omega)
  have hm0_ge_τ : τ ≤ m₀ := (isPeriod_take_iff_le_maxPeriodPrefixLen (by omega) hτ_le).mp hq_per_P0
  have hm0_lt' : m₀ < S.length := hm0_lt
  have hper_m0 : IsPeriod (S.take m₀) q :=
    (isPeriod_take_iff_le_maxPeriodPrefixLen (by omega) (le_of_lt hm0_lt')).mpr le_rfl
  have hocc_P0 : IsOccurrence (S.take τ) S L := by
    rw [isOccurrence_iff]
    simpa only [hP0_len] using And.intro hLτ hpref
  have hmatch_τ : ∀ (j : ℕ) (hj : j < τ), S[L + j]'(by omega) = S[j]'(by omega) := by
    intro j hj
    have := (isOccurrence_iff_getElem.mp hocc_P0).2 j (by omega)
    simpa only [List.getElem_take] using this
  have hno_break_local : ∀ x, L ≤ x → x < L + τ - q → ¬ IsBreak S q x := by
    intro x hx1 hx2 ⟨hxq, hne⟩
    have h1 := hmatch_τ (x - L) (by omega)
    have h2 := hmatch_τ (x - L + q) (by omega)
    have hp := hq_per_P0 (x - L) (by omega)
    simp only [List.getElem_take] at hp
    have hx_eq : S[x]'(by omega) = S[L + (x - L)]'(by omega) := by congr 1; omega
    have hxq_eq : S[x + q]'hxq = S[L + (x - L + q)]'(by omega) := by congr 1; omega
    rw [hx_eq, hxq_eq, h1, hp, ← h2] at hne
    exact hne rfl
  have hdiv_L : L / s * s + L % s = L := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod L s
  have hmod_L : L % s < s := Nat.mod_lt L hs_pos
  have hblk_expand : (L / s + 1) * s = L / s * s + s := Nat.add_mul (L / s) 1 s |>.trans (by simp)
  have hblk_le : (L / s + 1) * s ≤ L + τ - q := by omega
  have hblk_gt : L < (L / s + 1) * s := by omega
  have hspec := firstBreakFrom_spec S q ((L / s + 1) * s) (by omega)
  have hnb_eq : nextBreakFn S q s (L / s) = firstBreakFrom S q ((L / s + 1) * s) := rfl
  have hnb_ge_blk : (L / s + 1) * s ≤ nextBreakFn S q s (L / s) := hspec.1
  have hnb_le : nextBreakFn S q s (L / s) ≤ S.length - q := hspec.2.1
  have hnb_ge : L + τ - q ≤ nextBreakFn S q s (L / s) := by
    by_contra hlt
    have hnb_lt : firstBreakFrom S q ((L / s + 1) * s) < S.length - q := by omega
    have hbr := hspec.2.2.2 hnb_lt
    exact hno_break_local _ (by omega) (by omega) hbr
  have hbL_eq_def : bL = nextBreakFn S q s (L / s) + q := rfl
  have hbL_ge : L + τ ≤ bL := by omega
  have hbL_le : bL ≤ S.length := by omega
  have hno_break_run : ∀ x, L ≤ x → x < bL - q → ¬ IsBreak S q x := by
    intro x hx1 hx2
    by_cases h1 : x < (L / s + 1) * s
    · exact hno_break_local x hx1 (by omega)
    · exact hspec.2.2.1 x (Nat.le_of_not_lt h1) (by omega)
  have hmatch_min : ∀ (t : ℕ) (ht : t < min m₀ (bL - L)),
      S[L + t]'(by omega) = S[t]'(by omega) := by
    intro t ht
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases htτ : t < τ
      · exact hmatch_τ t htτ
      · have hge_q : q ≤ t := by omega
        have hstep_S : S[t - q]'(by omega) = S[t]'(by omega) := by
          have := hper_m0 (t - q) (by simp only [List.length_take]; omega)
          simpa only [List.getElem_take, Nat.sub_add_cancel hge_q] using this
        have hstep_L : S[L + (t - q)]'(by omega) = S[L + t]'(by omega) := by
          by_contra hne
          apply hno_break_run (L + (t - q)) (by omega) (by omega)
          exact ⟨by omega, by simpa only [show L + (t - q) + q = L + t by omega] using hne⟩
        rw [← hstep_L, ← hstep_S]
        exact ih (t - q) (by omega) (by omega)
  have hmin_le_lcp : min m₀ (bL - L) ≤ List.lcpLen S (S.drop L) := by
    rw [List.le_lcpLen_iff]
    refine ⟨by omega, by simp only [List.length_drop]; omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro t ht1 ht2
      simp only [List.length_take] at ht1
      simp only [List.getElem_take, List.getElem_drop]
      exact (hmatch_min t (by omega)).symm
  have hlcp_le_of_ne : ∀ k (hk1 : k < S.length) (hk2 : L + k < S.length),
      S[L + k]'hk2 ≠ S[k]'hk1 → List.lcpLen S (S.drop L) ≤ k := by
    intro k hk1 hk2 hne
    by_contra hgt
    have htake := ((List.le_lcpLen_iff).mp (show k + 1 ≤ List.lcpLen S (S.drop L) by omega)).2.2
    have hk_len : k < (S.take (k + 1)).length := by simp only [List.length_take]; omega
    have hget := congrArg (fun l : List α ↦ l[k]?) htake
    rw [List.getElem?_eq_getElem hk_len, List.getElem?_eq_getElem (htake ▸ hk_len)] at hget
    have hval := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop] at hval
    exact hne hval.symm
  refine ⟨hbL_ge, hbL_le, ?_, ?_, ?_⟩
  · intro hlt
    apply Nat.le_antisymm _ (by simpa only [Nat.min_eq_right (le_of_lt hlt)] using hmin_le_lcp)
    by_cases hbn : bL = S.length
    · have := List.lcpLen_le_length_right S (S.drop L)
      simp only [List.length_drop] at this
      omega
    · have hbr := hspec.2.2.2 (by omega)
      obtain ⟨hbr_lt, hbr_ne⟩ := hbr
      refine hlcp_le_of_ne (bL - L) (by omega) (by omega) ?_
      have ht_prev := hmatch_min (bL - L - q) (by omega)
      have hS_step : S[bL - L - q]'(by omega) = S[bL - L]'(by omega) := by
        have := hper_m0 (bL - L - q) (by simp only [List.length_take]; omega)
        simpa only [List.getElem_take, show bL - L - q + q = bL - L by omega] using this
      intro heq
      apply hbr_ne
      have h1 : S[firstBreakFrom S q ((L / s + 1) * s)]'(by omega) =
          S[L + (bL - L - q)]'(by omega) := by congr 1; omega
      have h2 : S[firstBreakFrom S q ((L / s + 1) * s) + q]'hbr_lt =
          S[L + (bL - L)]'(by omega) := by congr 1; omega
      rw [h1, h2, ht_prev, hS_step, ← heq]
  · intro hgt
    apply Nat.le_antisymm _ (by simpa only [Nat.min_eq_left (le_of_lt hgt)] using hmin_le_lcp)
    have hne_m0 := getElem_ne_at_maxPeriodPrefixLen (by omega) hm0_lt'
    refine hlcp_le_of_ne m₀ hm0_lt' (by omega) ?_
    have ht_prev := hmatch_min (m₀ - q) (by omega)
    have hL_step : S[L + (m₀ - q)]'(by omega) = S[L + m₀]'(by omega) := by
      by_contra hne
      apply hno_break_run (L + (m₀ - q)) (by omega) (by omega)
      exact ⟨by omega, by simpa only [show L + (m₀ - q) + q = L + m₀ by omega] using hne⟩
    intro heq
    exact hne_m0 (ht_prev.symm.trans (hL_step.trans heq))
  · intro heq
    exact ⟨by omega, by simpa only [heq, min_self] using hmin_le_lcp⟩

/-- Rightmost `q`-break of `S` (or `0` if none exists). -/
def lastBreakFn {α : Type*} [DecidableEq α] (S : List α) (q : ℕ) : ℕ :=
  (((List.range (S.length - q)).filter fun x ↦ decide (IsBreak S q x)).reverse).headD 0

/-- When `m₀ = maxPeriodPrefixLen S q < S.length` (`q ≤ S.length`), `x* = lastBreakFn S q`
satisfies `x* < S.length - q`, `IsBreak S q x*`, and no `x > x*` is a break. -/
theorem lastBreakFn_spec {α : Type*} [DecidableEq α] {S : List α} {q : ℕ}
    (hq : q ≤ S.length) (hm0_lt : maxPeriodPrefixLen S q < S.length) :
    let xs := lastBreakFn S q
    xs < S.length - q ∧ IsBreak S q xs ∧ ∀ x, xs < x → ¬ IsBreak S q x := by
  intro xs
  have hq_le_m0 : q ≤ maxPeriodPrefixLen S q := le_maxPeriodPrefixLen S q
  let l := (List.range (S.length - q)).filter fun x ↦ decide (IsBreak S q x)
  have hmem : ∀ x, x ∈ l ↔ x < S.length - q ∧ IsBreak S q x := by
    intro x
    simp only [l, List.mem_filter, List.mem_range, decide_eq_true_eq]
  have hne_nil : l ≠ [] := by
    intro hnil
    have hbr : IsBreak S q (maxPeriodPrefixLen S q - q) :=
      ⟨by omega, by simpa only [Nat.sub_add_cancel hq_le_m0] using
        getElem_ne_at_maxPeriodPrefixLen hq hm0_lt⟩
    have : maxPeriodPrefixLen S q - q ∈ l := (hmem _).mpr ⟨by omega, hbr⟩
    rw [hnil] at this
    exact List.not_mem_nil this
  have hrev_ne : l.reverse ≠ [] := by simpa only [ne_eq, List.reverse_eq_nil_iff]
  have hsorted : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hrev_sorted : l.reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact hsorted.imp fun h ↦ h
  cases hrev : l.reverse with
  | nil => exact absurd hrev hrev_ne
  | cons y ys =>
    have hxs_eq : xs = y := by
      unfold xs lastBreakFn
      change l.reverse.headD 0 = y
      rw [hrev]
      rfl
    rw [hxs_eq]
    have hy_mem : y ∈ l := List.mem_reverse.mp (hrev ▸ List.mem_cons_self ..)
    obtain ⟨hy_lt, hy_br⟩ := (hmem y).mp hy_mem
    refine ⟨hy_lt, hy_br, fun x hxy hbr ↦ ?_⟩
    have hx_mem : x ∈ l.reverse :=
      List.mem_reverse.mpr ((hmem x).mpr ⟨by have := hbr.1; omega, hbr⟩)
    rw [hrev] at hx_mem hrev_sorted
    rcases List.mem_cons.mp hx_mem with rfl | htail
    · omega
    · have := (List.pairwise_cons.mp hrev_sorted).1 x htail
      omega

/-- **Branch 2, Mode 2 smallest Case-(i) period**:
When `pStart = max (lastBreakFn S q + 1) (S.length - m₀ + 1) ≤ S.length / 2`, if any
`p ∈ [pStart, S.length / 2]` matches `S.take τ`, the smallest such `p` lies in
`[pStart, pStart + q) ⊆ [pStart, pStart + s)` and satisfies
`lcpLen S (S.drop p) = S.length - p`. -/
theorem branch2_mode2_case1_min_period {α : Type*} [DecidableEq α] {S : List α} {τ : ℕ}
    (hτ : 3 ≤ τ) (hτ_le : 2 * τ ≤ S.length)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length) :
    let q := minPeriod (S.take τ)
    let m₀ := maxPeriodPrefixLen S q
    let pStart := max (lastBreakFn S q + 1) (S.length - m₀ + 1)
    ∀ p, pStart ≤ p → p ≤ S.length / 2 → S.take τ <+: S.drop p →
      ∃ r < q, S.take τ <+: S.drop (pStart + r) ∧ pStart + r ≤ p ∧
        List.lcpLen S (S.drop (pStart + r)) = S.length - (pStart + r) := by
  intro q m₀ pStart p hp_ge hp_le hpref
  have hP0_len : (S.take τ).length = τ := by simp only [List.length_take]; omega
  have hq_pos : 0 < q := minPeriod_pos (by omega)
  have hlast := lastBreakFn_spec (q := q) (by omega) hm0_lt
  have hlast_lt : lastBreakFn S q < S.length - q := hlast.1
  set r := (p - pStart) % q
  have hr_lt : r < q := Nat.mod_lt _ hq_pos
  have hpr_le : pStart + r ≤ p := by
    have := Nat.mod_le (p - pStart) q
    omega
  have hper_suf : ∀ (x : ℕ), lastBreakFn S q + 1 ≤ x → ∀ (hx2 : x + q < S.length),
      S[x]'(by omega) = S[x + q]'hx2 := by
    intro x hx1 hx2
    by_contra hne
    exact hlast.2.2 x (by omega) ⟨hx2, hne⟩
  have hper_suf_mod : ∀ x y (hx : x < S.length) (hy : y < S.length),
      lastBreakFn S q + 1 ≤ x → lastBreakFn S q + 1 ≤ y → x % q = y % q →
      S[x]'hx = S[y]'hy := by
    intro x y hx hy hx1 hy1 hmod
    set base := lastBreakFn S q + 1
    have hper_drop : IsPeriod (S.drop base) q := by
      intro i hi
      simp only [List.length_drop] at hi
      simp only [List.getElem_drop]
      simpa only [Nat.add_assoc] using hper_suf (base + i) (by omega) (by omega)
    have hmod' : (x - base) % q = (y - base) % q := by
      have h1 : (base + (x - base)) % q = (base + (y - base)) % q := by
        simpa only [Nat.add_sub_of_le hx1, Nat.add_sub_of_le hy1] using hmod
      have h2 : (base + (x - base) % q) % q = (base + (y - base) % q) % q := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod base ((y - base) % q),
          Nat.mod_mod, ← Nat.add_mod]
        exact h1
      exact mod_add_cancel_left (Nat.mod_lt _ hq_pos) (Nat.mod_lt _ hq_pos) h2
    have := getElem_eq_of_isPeriod_of_mod_eq hq_pos hper_drop (i := x - base) (j := y - base)
      (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega) hmod'
    simp only [List.getElem_drop, Nat.add_sub_of_le hx1, Nat.add_sub_of_le hy1] at this
    exact this
  have hpref_r : S.take τ <+: S.drop (pStart + r) := by
    have hocc_p : IsOccurrence (S.take τ) S p := by
      rw [isOccurrence_iff]
      simpa only [hP0_len] using And.intro (by omega) hpref
    have hocc_r : IsOccurrence (S.take τ) S (pStart + r) := by
      rw [isOccurrence_iff_getElem]
      refine ⟨by omega, fun j hj ↦ ?_⟩
      simp only [hP0_len] at hj
      have gp := (isOccurrence_iff_getElem.mp hocc_p).2 j (by omega)
      rw [← gp]
      apply hper_suf_mod (pStart + r + j) (p + j) (by omega) (by omega) (by omega) (by omega)
      have hdiv := Nat.div_add_mod (p - pStart) q
      have hp_eq : p + j = (pStart + r + j) + q * ((p - pStart) / q) := by omega
      rw [hp_eq, Nat.add_mul_mod_self_left]
    exact (isOccurrence_iff.mp hocc_r).2
  have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt (L := pStart + r) (by omega) hpref_r
  set s := τ / 3
  have hs_pos : 0 < s := by omega
  have hdiv_pr : (pStart + r) / s * s + (pStart + r) % s = pStart + r := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod (pStart + r) s
  have hmod_pr : (pStart + r) % s < s := Nat.mod_lt (pStart + r) hs_pos
  have hblk_pr : ((pStart + r) / s + 1) * s = (pStart + r) / s * s + s :=
    (Nat.add_mul _ 1 s).trans (by simp)
  have hstart_gt : lastBreakFn S q < ((pStart + r) / s + 1) * s := by omega
  have hstart_le : ((pStart + r) / s + 1) * s ≤ S.length - q := by omega
  have hsp := firstBreakFrom_spec S q (((pStart + r) / s + 1) * s) hstart_le
  have hnb_eq : nextBreakFn S q s ((pStart + r) / s) = S.length - q := by
    change firstBreakFrom S q (((pStart + r) / s + 1) * s) = S.length - q
    by_contra hne
    have hlt' : firstBreakFrom S q (((pStart + r) / s + 1) * s) < S.length - q := by
      have := hsp.2.1; omega
    exact hlast.2.2 _ (by have := hsp.1; omega) (hsp.2.2.2 hlt')
  have hbL_eq : nextBreakFn S q s ((pStart + r) / s) + q = S.length := by omega
  have hlcp_cond : nextBreakFn S q s ((pStart + r) / s) + q - (pStart + r) < m₀ := by omega
  have hlcp := hb2.2.2.1 hlcp_cond
  rw [hbL_eq] at hlcp
  exact ⟨r, hr_lt, hpref_r, hpr_le, hlcp⟩

end Papers.arxiv_2411_03784
