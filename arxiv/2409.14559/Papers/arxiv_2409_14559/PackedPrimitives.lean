module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
public import CslibFrontier.Computability.WordRAM.Realization.While
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
public import Papers.arxiv_2409_14559.BorderProgressions
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Packed Factor Primitives and Basic Word RAM Subroutines (Section 3 of `arXiv:2409.14559`)

This module provides the shared packed-string factor arithmetic (`packFactor`, `readBlockProg`),
word-size logarithm routines (`log2Prog`, `charBitsProg`), and the exact Z-value / gap
characterization of covers used across `ShortCovers`, `SparseZCovers`, `LongCovers`, and
`SublinearCovers`.

## Main definitions

* `Papers.arxiv_2409_14559.packFactor`: integer encoding of a short factor `S` at `b` bits per
  symbol (`∑ S[j] * 2 ^ (j * b)`).
* `Papers.arxiv_2409_14559.readBlockProg`: `O(1)` Word RAM program reading a `k`-character
  factor (`k * b < w`) from a bit-packed text as a single machine word.
* `Papers.arxiv_2409_14559.log2Prog`, `charBitsProg`: `O(log n)` / `O(log σ)` Word RAM programs
  computing `Nat.log 2 n` and `charBits σ`.

## Main results

* `Papers.arxiv_2409_14559.packFactor_subword`: extracting a subword from `packFactor b S` via
  shift and mask.
* `Papers.arxiv_2409_14559.readBitSlice_packArrayMem`: `readBlockProg` reads `packFactor b
  (subword T pos (pos + k))` directly from `packArrayMem`.
* `Papers.arxiv_2409_14559.realizes_readBlockProg`, `realizes_log2Prog`, `realizes_charBitsProg`:
  uniform `Realizes .exact` (`¬ReadsWidth`) certificates.
* `Papers.arxiv_2409_14559.isCover_iff_zMaxGap`: exact characterization of `IsCover (T.take ℓ) T`
  by adjacent gaps of `{p < n | lcp T (T.drop p) ≥ ℓ} ∪ {n}`.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Packed Factor Encoding (`packFactor`) -/

/-- Little-endian integer encoding of `b`-bit symbols: `∑_{j < S.length} S[j] * 2^(j * b)`. -/
@[expose] def packFactor (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: tl => a + packFactor b tl * 2 ^ b

@[simp]
theorem packFactor_nil (b : ℕ) : packFactor b [] = 0 := rfl

@[simp]
theorem packFactor_cons (b a : ℕ) (tl : List ℕ) :
    packFactor b (a :: tl) = a + packFactor b tl * 2 ^ b := rfl

theorem packFactor_lt {b : ℕ} {S : List ℕ} (hS : ∀ x ∈ S, x < 2 ^ b) :
    packFactor b S < 2 ^ (S.length * b) := by
  induction S with
  | nil => simp
  | cons a tl ih =>
    simp only [packFactor_cons, List.length_cons]
    have ha : a < 2 ^ b := hS a (List.mem_cons_self ..)
    have htl : packFactor b tl < 2 ^ (tl.length * b) :=
      ih fun x hx ↦ hS x (List.mem_cons_of_mem _ hx)
    have hpow : 2 ^ ((tl.length + 1) * b) = 2 ^ (tl.length * b) * 2 ^ b := by
      rw [Nat.add_one_mul, Nat.pow_add]
    rw [hpow]
    have h1 : (packFactor b tl + 1) * 2 ^ b ≤ 2 ^ (tl.length * b) * 2 ^ b :=
      Nat.mul_le_mul_right _ htl
    have h2 : (packFactor b tl + 1) * 2 ^ b = packFactor b tl * 2 ^ b + 2 ^ b := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem testBit_add_mul_two_pow {a x b r : ℕ} (ha : a < 2 ^ b) :
    (a + x * 2 ^ b).testBit r = if r < b then a.testBit r else x.testBit (r - b) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hr
  · have hpow : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by rw [← Nat.pow_add, Nat.add_sub_of_le hr.le]
    have hge1 : 1 ≤ b - r := by omega
    have h2 : 2 ∣ 2 ^ (b - r) := by simpa using Nat.pow_dvd_pow 2 hge1
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm x (2 ^ r), Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos r)]
    obtain ⟨m, hm⟩ := h2
    rw [hm, show x * (2 * m) = 2 * (x * m) by ring]
    simp
  · have hge : b ≤ r := Nat.le_of_not_lt hr
    have hpow : 2 ^ r = 2 ^ b * 2 ^ (r - b) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b),
      Nat.div_eq_of_lt ha, Nat.zero_add]

theorem packFactor_testBit {b : ℕ} (hb : 0 < b) {S : List ℕ} (hS : ∀ x ∈ S, x < 2 ^ b) (r : ℕ) :
    (packFactor b S).testBit r =
      if h : r < S.length * b then (S[r / b]'(Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))).testBit
        (r % b)
      else false := by
  induction S generalizing r with
  | nil => simp
  | cons a tl ih =>
    have ha : a < 2 ^ b := hS a (List.mem_cons_self ..)
    have htl : ∀ x ∈ tl, x < 2 ^ b := fun x hx ↦ hS x (List.mem_cons_of_mem _ hx)
    rw [packFactor_cons, testBit_add_mul_two_pow ha]
    by_cases hr : r < b
    · have hdiv0 : r / b = 0 := Nat.div_eq_of_lt hr
      have hmod : r % b = r := Nat.mod_eq_of_lt hr
      have hlt_len : r < (a :: tl).length * b := by
        simp only [List.length_cons, Nat.add_one_mul]; omega
      simp only [hr, ↓reduceIte, hlt_len, ↓reduceDIte, hdiv0, hmod, List.getElem_cons_zero]
    · have hge : b ≤ r := Nat.le_of_not_lt hr
      simp only [hr, ↓reduceIte]
      rw [ih htl (r - b)]
      by_cases hlt : r - b < tl.length * b
      · have hlt2 : r < (a :: tl).length * b := by
          simp only [List.length_cons, Nat.add_one_mul]; omega
        simp only [hlt, hlt2, ↓reduceDIte]
        have hdiv : r / b = (r - b) / b + 1 := by
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          exact Nat.add_div_right (r - b) hb
        have hmod : r % b = (r - b) % b := by
          conv_lhs => rw [← Nat.sub_add_cancel hge]
          exact Nat.add_mod_right (r - b) b
        rw [hmod]
        congr 1
        simp only [hdiv, List.getElem_cons_succ]
      · have hlt2 : ¬ r < (a :: tl).length * b := by
          simp only [List.length_cons, Nat.add_one_mul]; omega
        simp only [hlt, hlt2, ↓reduceDIte]

theorem packFactor_inj {b : ℕ} (hb : 0 < b) {S₁ S₂ : List ℕ}
    (hlen : S₁.length = S₂.length) (h1 : ∀ x ∈ S₁, x < 2 ^ b) (h2 : ∀ x ∈ S₂, x < 2 ^ b)
    (heq : packFactor b S₁ = packFactor b S₂) : S₁ = S₂ := by
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  refine Nat.eq_of_testBit_eq fun t ↦ ?_
  by_cases ht : t < b
  · have h := congrArg (fun x ↦ x.testBit (i * b + t)) heq
    rw [packFactor_testBit hb h1, packFactor_testBit hb h2] at h
    have hlt1 : i * b + t < S₁.length * b := by
      calc i * b + t < i * b + b := Nat.add_lt_add_left ht _
        _ = (i + 1) * b := by rw [Nat.add_one_mul]
        _ ≤ S₁.length * b := Nat.mul_le_mul_right b hi1
    have hlt2 : i * b + t < S₂.length * b := by rwa [← hlen]
    have hdiv : (i * b + t) / b = i := by
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (i * b + t) % b = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    simp only [hlt1, hlt2, ↓reduceDIte, hmod] at h
    simpa only [hdiv] using h
  · have hge : b ≤ t := Nat.le_of_not_lt ht
    rw [Nat.testBit_lt_two_pow ((h1 _ (List.getElem_mem hi1)).trans_le
          (Nat.pow_le_pow_right (by decide) hge)),
        Nat.testBit_lt_two_pow ((h2 _ (List.getElem_mem hi2)).trans_le
          (Nat.pow_le_pow_right (by decide) hge))]

/-- Extracting `subword S i (i + len)` from `packFactor b S` via shift and bitmask. -/
theorem packFactor_subword {b : ℕ} (hb : 0 < b) {S : List ℕ} (hS : ∀ x ∈ S, x < 2 ^ b)
    {i len : ℕ} (hle : i + len ≤ S.length) :
    ((packFactor b S >>> (i * b)) &&& (2 ^ (len * b) - 1)) =
      packFactor b (subword S i (i + len)) := by
  have hsub_len : (subword S i (i + len)).length = len := by
    rw [length_subword_of_le hle]; omega
  have hsub_lt : ∀ x ∈ subword S i (i + len), x < 2 ^ b := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [getElem_subword hj]
    exact hS _ (List.getElem_mem _)
  refine Nat.eq_of_testBit_eq fun r ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    packFactor_testBit hb hS, packFactor_testBit hb hsub_lt]
  by_cases hr : r < len * b
  · have hr2 : i * b + r < S.length * b := by
      have : (i + len) * b ≤ S.length * b := Nat.mul_le_mul_right b hle
      rw [Nat.add_mul] at this; omega
    have hr_sub : r < (subword S i (i + len)).length * b := by rw [hsub_len]; exact hr
    simp only [hr, hr2, hr_sub, ↓reduceDIte, decide_true, Bool.and_true]
    have hdiv : (i * b + r) / b = i + r / b := by
      rw [Nat.mul_comm, Nat.mul_add_div hb]
    have hmod : (i * b + r) % b = r % b := by
      rw [Nat.mul_comm, Nat.mul_add_mod]
    rw [hmod]
    have hj_lt : r / b < (subword S i (i + len)).length := by
      rw [hsub_len]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [getElem_subword hj_lt]
    congr 1; congr 1
  · have hr_sub : ¬ r < (subword S i (i + len)).length * b := by rw [hsub_len]; exact hr
    simp only [hr, hr_sub, ↓reduceDIte, decide_false, Bool.and_false]

/-- Bit-level characterization of `readBitSlice`: for `bOff < w` and `kb ≤ w`, bit `r < kb` of
`readBitSlice base wOff bOff kb w mem` is global bit `wOff * w + bOff + r` of `mem` starting at
`base`. -/
theorem readBitSlice_testBit {base wOff bOff kb w : ℕ} (hb : bOff < w) (hkb : kb ≤ w)
    (mem : ℕ → ℕ) {r : ℕ} (hr : r < kb) :
    (readBitSlice base wOff bOff kb w mem).testBit r =
      (mem (base + (wOff * w + bOff + r) / w)).testBit ((wOff * w + bOff + r) % w) := by
  have hw : 0 < w := by omega
  dsimp only [readBitSlice]
  set k0 := min kb (w - bOff)
  set k1 := kb - k0
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hr0 : r < k0
  · have hbr_lt : bOff + r < w := by omega
    have hdiv : (wOff * w + bOff + r) / w = wOff := by
      rw [show wOff * w + bOff + r = bOff + r + wOff * w by omega,
        Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hbr_lt, Nat.zero_add]
    have hmod : (wOff * w + bOff + r) % w = bOff + r := by
      rw [show wOff * w + bOff + r = bOff + r + wOff * w by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbr_lt]
    simp only [hr0, decide_true, Bool.and_true, Nat.not_le.mpr hr0, decide_false,
      Bool.false_and, Bool.xor_false, hdiv, hmod]
  · have hge : k0 ≤ r := Nat.le_of_not_lt hr0
    have hk0_eq : k0 = w - bOff := by omega
    have hrk1 : r - k0 < k1 := by omega
    have hlt_w : r - k0 < w := by omega
    have hdiv : (wOff * w + bOff + r) / w = wOff + 1 := by
      rw [show wOff * w + bOff + r = (r - k0) + (wOff + 1) * w by
            rw [Nat.add_one_mul]; omega,
        Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hlt_w, Nat.zero_add]
    have hmod : (wOff * w + bOff + r) % w = r - k0 := by
      rw [show wOff * w + bOff + r = (r - k0) + (wOff + 1) * w by
            rw [Nat.add_one_mul]; omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_w]
    simp only [hr0, decide_false, Bool.and_false, Bool.false_xor, hge, decide_true, Bool.true_and,
      hrk1, Bool.and_true, Nat.zero_add, hdiv, hmod]
    rw [Nat.add_assoc]

/-- Reading `k * b` consecutive bits from a `b`-bit packed array storing `T` recovers
`packFactor b (subword T pos (pos + k))`. -/
theorem readBitSlice_eq_packFactor {base b w pos k : ℕ} {T : List ℕ} {mem : ℕ → ℕ}
    (hb : 0 < b) (hw : 0 < w) (hkb : k * b ≤ w) (hle : pos + k ≤ T.length)
    (hT : ∀ x ∈ T, x < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w mem j = T[j]'hj) :
    readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (k * b) w mem =
      packFactor b (subword T pos (pos + k)) := by
  have hsub_len : (subword T pos (pos + k)).length = k := by
    rw [length_subword_of_le hle]; omega
  have hsub_lt : ∀ x ∈ subword T pos (pos + k), x < 2 ^ b := fun x hx ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [getElem_subword hj]
    exact hT _ (List.getElem_mem _)
  refine Nat.eq_of_testBit_eq fun r ↦ ?_
  by_cases hr : r < k * b
  · have hr_sub : r < (subword T pos (pos + k)).length * b := by rw [hsub_len]; exact hr
    rw [readBitSlice_testBit (bitOffset_lt hw) hkb mem hr,
      packFactor_testBit hb hsub_lt r]
    simp only [hr_sub, ↓reduceDIte]
    have hj_lt : r / b < k := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have ht_lt : r % b < b := Nat.mod_lt r hb
    have hbw : b ≤ w := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at hr
      · exact le_trans (Nat.le_mul_of_pos_left b hk) hkb
    have hcell := hread (pos + r / b) (by omega)
    have hbit := congrArg (fun x ↦ x.testBit (r % b)) hcell
    rw [readPacked, readBitSlice_testBit (bitOffset_lt hw) hbw mem ht_lt] at hbit
    have hg1 : wordOffset b w pos * w + bitOffset b w pos + r = pos * b + r := by
      rw [wordOffset_mul_add_bitOffset]
    have hg2 : wordOffset b w (pos + r / b) * w + bitOffset b w (pos + r / b) + r % b =
        pos * b + r := by
      rw [wordOffset_mul_add_bitOffset, Nat.add_mul, Nat.add_assoc]
      congr 1
      rw [Nat.mul_comm (r / b) b, Nat.div_add_mod]
    rw [hg1]
    rw [hg2] at hbit
    rw [hbit]
    have hsub_get : (subword T pos (pos + k))[r / b]'(by rw [hsub_len]; exact hj_lt) =
        T[pos + r / b]'(by omega) := getElem_subword (by rw [hsub_len]; exact hj_lt)
    rw [hsub_get]
  · have h1 : (readBitSlice base (wordOffset b w pos) (bitOffset b w pos) (k * b) w mem).testBit r =
        false :=
      Nat.testBit_lt_two_pow ((readBitSlice_lt _ _ _ _ _ _).trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))
    have hr_sub : ¬ r < (subword T pos (pos + k)).length * b := by rw [hsub_len]; exact hr
    have h2 : (packFactor b (subword T pos (pos + k))).testBit r = false := by
      rw [packFactor_testBit hb hsub_lt r]; simp only [hr_sub, ↓reduceDIte]
    rw [h1, h2]

/-! ## `O(1)` Word RAM Packed Factor Reader (`readBlockProg`) -/

/-- `O(1)` Word RAM program reading `kb` consecutive bits (`kb < w`) starting at symbol index `pos`
in a `b`-bit packed array at `base`: argument `(((base, pos), (b, w)), kb)`. -/
@[expose] def readBlockProg : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((base, pos), (b, w)), kb) =>
    let wOff := (pos / w) * b + ((pos % w) * b) / w
    let bOff := ((pos % w) * b) % w
    let k0 := min kb (w - bOff)
    let k1 := kb - k0
    do
      let word0 ← Memory.read (base + wOff)
      let word1 ← Memory.read (base + wOff + 1)
      let low := (word0 >>> bOff) &&& ((1 <<< k0) - 1)
      let high := word1 &&& ((1 <<< k1) - 1)
      pure (low ^^^ (high <<< k0))

@[simp]
theorem clientResult_readBlockProg (base pos b w kb : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readBlockProg (((base, pos), (b, w)), kb)) =
      readBitSlice base (wordOffset b w pos) (bitOffset b w pos) kb w s.mem := by
  simp only [readBlockProg, StateTransitionSpec.clientResult_bind, clientResult_read,
    StateTransitionSpec.clientResult_pure, readBitSlice, wordOffset, bitOffset,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_zero]
  rfl

theorem clientState_readBlockProg (base pos b w kb : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readBlockProg (((base, pos), (b, w)), kb)) = s := rfl

@[simp]
theorem memoryCost_readBlockProg (base pos b w kb : ℕ) (s : Memory.State) :
    memoryCost (readBlockProg (((base, pos), (b, w)), kb)) s = 2 := rfl

theorem validHistory_readBlockProg {w base pos N b kb : ℕ} {s : Memory.State}
    (hw : 0 < w) (hpos : pos < N) (ha : base + packedWords N b w ≤ s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (readBlockProg (((base, pos), (b, w)), kb))) := by
  have hlt := wordOffset_add_one_lt_packedWords (N := N) (k := b) hw hpos
  unfold readBlockProg
  dsimp only
  valid_prog
  all_goals
    unfold wordOffset at hlt
    omega

private theorem masked_shift_lt {a m sh w : ℕ} (h : m + sh ≤ w) :
    ((a &&& ((1 <<< m) - 1)) <<< sh) < 2 ^ w := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
  calc (a % 2 ^ m) * 2 ^ sh
      < 2 ^ m * 2 ^ sh :=
        Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    _ = 2 ^ (m + sh) := (Nat.pow_add 2 m sh).symm
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h

private theorem xor_masked_shift_lt {a b m1 m2 sh w : ℕ} (h1 : m1 ≤ w) (h2 : m2 + sh ≤ w) :
    (a &&& ((1 <<< m1) - 1)) ^^^ ((b &&& ((1 <<< m2) - 1)) <<< sh) < 2 ^ w :=
  Nat.xor_lt_two_pow
    (by simpa [Nat.shiftLeft_zero] using
      masked_shift_lt (a := a) (m := m1) (sh := 0) (w := w) (by omega))
    (masked_shift_lt h2)

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `readBlockProg` (`O(1)` time). -/
theorem realizes_readBlockProg :
    Realizes .exact readBlockProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (((base, pos), (b, w')), kb) _ ↦
        ∃ N, w = w' ∧ 1 ≤ w ∧ b ≤ w ∧ kb < w ∧ pos < N ∧
          Fits w (base + packedWords N b w))
      (fun _ _ ↦ 0) := by
  unfold readBlockProg
  realize
  all_goals
    rcases d with ⟨⟨⟨base, pos⟩, ⟨b, w'⟩⟩, kb⟩
    rcases h with ⟨N, hw_eq, hw1, hbw, hkb, hpos, hfit⟩
    subst hw_eq
    dsimp only at *
    have hwo := wordOffset_add_one_lt_packedWords (N := N) (k := b) hw1 hpos
    have hmul := mod_mul_lt_two_pow hw1 hbw pos
    have hbo : ((pos % w) * b) % w < w := Nat.mod_lt _ hw1
    have hk0_le : min kb (w - ((pos % w) * b) % w) ≤ kb := Nat.min_le_left _ _
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    first
      | omega
      | exact hmul
      | exact hfit.of_le (by unfold wordOffset at hwo; omega)
      | (rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_two_pow)
      | (
        unfold Fits
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
      | (apply masked_shift_lt; omega)
      | (apply xor_masked_shift_lt <;> omega)

/-! ## Word RAM Logarithm Subroutines (`log2Prog`, `charBitsProg`) -/

/-- `O(log n)` Word RAM program computing `Nat.log 2 n`. -/
@[expose] def log2Prog (n : ℕ) : Memory.Prog ℕ := do
  let res ← boundedWhile (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
    (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) () n (n / 2, 0)
  pure res.2

private theorem log2Loop_spec (s : Memory.State) (steps x acc : ℕ) (h : x ≤ steps) :
    let res := (Memory.spec 0).clientResult s
      (boundedWhile (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
        (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) () steps (x, acc))
    res.1 = 0 ∧
    res.2 = acc + (if x = 0 then 0 else Nat.log 2 x + 1) ∧
    (Memory.spec 0).clientState s
      (boundedWhile (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
        (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) () steps (x, acc)) = s ∧
    memoryCost (boundedWhile (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
      (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) () steps (x, acc)) s = 0 ∧
    whileWork (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
      (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) (fun _ _ ↦ 0) () steps (x, acc) s =
        if x = 0 then 0 else Nat.log 2 x + 1 := by
  have hcp : ∀ {α : Type} (y : α), (Memory.spec 0).clientState s (pure y) = s := fun _ ↦ rfl
  have hcr : ∀ {α : Type} (y : α), (Memory.spec 0).clientResult s (pure y) = y := fun _ ↦ rfl
  induction steps generalizing x acc with
  | zero =>
    have hx : x = 0 := by omega
    subst hx
    simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, ↓reduceIte, Nat.add_zero,
      and_self]
  | succ steps ih =>
    by_cases hx0 : x = 0
    · subst hx0
      simp only [boundedWhile, whileWork, memoryCost_pure, hcp, hcr, lt_self_iff_false,
        ↓reduceIte, Nat.add_zero, and_self]
    · have hxpos : 0 < x := by omega
      have hdiv_lt : x / 2 < x := Nat.div_lt_self hxpos (by decide)
      have hsub := ih (x / 2) (acc + 1) (by omega)
      simp only [boundedWhile, hxpos, ↓reduceIte, StateTransitionSpec.clientResult_bind,
        hcp, hcr, whileWork]
      refine ⟨hsub.1, ?_, hsub.2.2.1, ?_, ?_⟩
      · rw [hsub.2.1]
        by_cases hx1 : x = 1
        · subst hx1; simp
        · have hx2 : 2 ≤ x := by omega
          have hdiv_ne : x / 2 ≠ 0 := by omega
          simp only [hx0, hdiv_ne, ↓reduceIte]
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hx2]
          omega
      · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_pure, Nat.zero_add]
        exact hsub.2.2.2.1
      · rw [hsub.2.2.2.2]
        by_cases hx1 : x = 1
        · subst hx1; simp
        · have hx2 : 2 ≤ x := by omega
          have hdiv_ne : x / 2 ≠ 0 := by omega
          simp only [hx0, hdiv_ne, ↓reduceIte]
          rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hx2]
          omega

@[simp]
theorem clientResult_log2Prog (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (log2Prog n) = Nat.log 2 n := by
  unfold log2Prog
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have h := (log2Loop_spec s n (n / 2) 0 (Nat.div_le_self n 2)).2.1
  rw [h, Nat.zero_add]
  by_cases hn2 : n < 2
  · have hdiv0 : n / 2 = 0 := by omega
    simp only [hdiv0, ↓reduceIte]
    symm
    rw [Nat.log_eq_zero_iff]
    omega
  · have hdiv_ne : n / 2 ≠ 0 := by omega
    simp only [hdiv_ne, ↓reduceIte]
    rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ n by omega)]

theorem clientState_log2Prog (n : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (log2Prog n) = s := by
  unfold log2Prog
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact (log2Loop_spec s n (n / 2) 0 (Nat.div_le_self n 2)).2.2.1

@[simp]
theorem memoryCost_log2Prog (n : ℕ) (s : Memory.State) :
    memoryCost (log2Prog n) s = 0 := by
  unfold log2Prog
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_pure, Nat.add_zero]
  exact (log2Loop_spec s n (n / 2) 0 (Nat.div_le_self n 2)).2.2.2.1

theorem validHistory_log2Prog (w n : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (log2Prog n)) := by
  unfold log2Prog
  have hloop : ∀ steps x acc,
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
        (boundedWhile (fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
          (fun (_, st) ↦ pure (st.1 / 2, st.2 + 1)) () steps (x, acc))) := by
    intro steps
    induction steps with
    | zero => intro x acc; exact validHistory_pure w s _
    | succ steps ih =>
      intro x acc
      unfold boundedWhile
      split_ifs
      · refine validHistory_bind_step (validHistory_pure w s _) ?_
        exact ih _ _
      · exact validHistory_pure w s _
  exact validHistory_bind_step (hloop n (n / 2) 0) (validHistory_pure w _ _)

/-- Uniform `Realizes .exact` certificate for `log2Prog` in `O(log n)` time
(`work = Nat.log 2 n`). -/
theorem realizes_log2Prog :
    Realizes .exact log2Prog
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w n _ ↦ 2 ≤ w ∧ Fits w (n + 1))
      (fun n _ ↦ Nat.log 2 n) := by
  unfold log2Prog
  realize
  · omega
  · exact Nat.lt_of_lt_of_le (by decide : 2 < 4)
      (by calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.1)
  · apply whileSafe_of_measure (δ := Unit) (σ := ℕ × ℕ)
      (guard := fun (_ : Unit) (st : ℕ × ℕ) ↦ 0 < st.1)
      (body := fun (_, st) ↦ pure (st.1 / 2, st.2 + 1))
      (I := fun (st : ℕ × ℕ) _ ↦ st.1 + st.2 ≤ d)
      (rank := fun (st : ℕ × ℕ) _ ↦ st.1)
    · intro st _ _ hr; omega
    · intro st s' hI hgd _
      refine ⟨⟨by omega, Nat.lt_of_lt_of_le (by decide : 2 < 4)
        (by calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.1),
        h.2.of_le (by dsimp only; omega)⟩, ?_, ?_⟩
      · change st.1 / 2 + (st.2 + 1) ≤ d
        have : st.1 / 2 < st.1 := Nat.div_lt_self hgd (by decide)
        omega
      · change st.1 / 2 < st.1
        exact Nat.div_lt_self hgd (by decide)
    · dsimp only; omega
    · exact Nat.div_le_self d 2
  · have hw := (log2Loop_spec s d (d / 2) 0 (Nat.div_le_self d 2)).2.2.2.2
    rw [hw]
    by_cases hd2 : d < 2
    · have : d / 2 = 0 := by omega
      simp only [this, ↓reduceIte]; exact Nat.zero_le _
    · have : d / 2 ≠ 0 := by omega
      simp only [this, ↓reduceIte]
      rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (show 2 ≤ d by omega)]

private theorem clog_two_eq_log_pred_add_one {σ : ℕ} (hσ : 3 ≤ σ) :
    Nat.clog 2 σ = Nat.log 2 (σ - 1) + 1 := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (σ - 1)
    omega
  · by_contra hlt
    have h1 : σ ≤ 2 ^ Nat.clog 2 σ := Nat.le_pow_clog (by decide : 1 < 2) σ
    have h2 : 2 ^ Nat.clog 2 σ ≤ 2 ^ Nat.log 2 (σ - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ Nat.log 2 (σ - 1) ≤ σ - 1 :=
      Nat.pow_log_le_self 2 (show σ - 1 ≠ 0 by omega)
    omega

/-- `O(log σ)` Word RAM program computing `charBits σ = max 1 (Nat.clog 2 σ)`. -/
@[expose] def charBitsProg (σ : ℕ) : Memory.Prog ℕ := do
  if σ ≤ 2 then
    pure 1
  else do
    let l ← log2Prog (σ - 1)
    pure (l + 1)

@[simp]
theorem clientResult_charBitsProg (σ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (charBitsProg σ) = charBits σ := by
  unfold charBitsProg
  by_cases hσ : σ ≤ 2
  · simp only [hσ, ↓reduceIte, StateTransitionSpec.clientResult_pure]
    exact (charBits_eq_one_of_le_two hσ).symm
  · simp only [hσ, ↓reduceIte, StateTransitionSpec.clientResult_bind,
      clientResult_log2Prog, StateTransitionSpec.clientResult_pure]
    rw [charBits_eq_clog_of_two_lt (by omega), clog_two_eq_log_pred_add_one (by omega)]

theorem clientState_charBitsProg (σ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (charBitsProg σ) = s := by
  unfold charBitsProg
  split_ifs
  · rfl
  · rw [StateTransitionSpec.clientState_bind, clientState_log2Prog,
      StateTransitionSpec.clientState_pure]

@[simp]
theorem memoryCost_charBitsProg (σ : ℕ) (s : Memory.State) :
    memoryCost (charBitsProg σ) s = 0 := by
  unfold charBitsProg
  split_ifs
  · rfl
  · rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_log2Prog, memoryCost_pure]

theorem validHistory_charBitsProg (w σ : ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (charBitsProg σ)) := by
  unfold charBitsProg
  split_ifs
  · exact validHistory_pure w s 1
  · exact validHistory_bind_step (validHistory_log2Prog w (σ - 1) s) (validHistory_pure w _ _)

/-- Uniform `Realizes .exact` certificate for `charBitsProg` in `O(charBits σ)` time. -/
theorem realizes_charBitsProg :
    Realizes .exact charBitsProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w σ _ ↦ 2 ≤ w ∧ Fits w (σ + 1))
      (fun σ _ ↦ charBits σ) := by
  unfold charBitsProg
  realize [realizes_log2Prog]
  all_goals
    have h4 : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) h.1
    first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
      | exact (show Fits w _ by unfold Fits; omega)
      | exact h.2.of_le (by omega)
      | (
        rw [clientResult_log2Prog]
        have hle : Nat.log 2 (d - 1) ≤ d - 1 := Nat.log_le_self 2 (d - 1)
        exact h.2.of_le (by omega))
      | (
        split_ifs <;> first
          | exact Nat.zero_le _
          | (have hclog := clog_two_eq_log_pred_add_one (by omega : 3 ≤ d)
             have hcb := charBits_eq_clog_of_two_lt (by omega : 2 < d); omega))

/-! ## Z-Value / Gap Characterization of String Covers -/

/-- `lcp T (T.drop p) ≥ ℓ` holds if and only if `T.take ℓ` occurs at position `p` in `T`. -/
theorem le_lcp_drop_iff_occursAt {α : Type*} [DecidableEq α] {T : List α} {p ℓ : ℕ}
    (hp : p < T.length) (hℓ : ℓ ≤ T.length) :
    ℓ ≤ lcp T (T.drop p) ↔ OccursAt (T.take ℓ) T p := by
  rw [le_lcp_iff, List.length_drop, occursAt_iff_subword, List.length_take_of_le hℓ,
    subword_eq_drop_take_add]
  constructor
  · rintro ⟨_, h2, h3⟩
    exact ⟨by omega, h3.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hℓ, by omega, h2.symm⟩

/-- Exact gap characterization of covers via Z-values: for nonempty `T` and `1 ≤ ℓ ≤ T.length`,
`T.take ℓ` covers `T` if and only if every pair of consecutive positions `a < b` in
`{p < T.length | ℓ ≤ lcp T (T.drop p)} ∪ {T.length}` satisfies `b - a ≤ ℓ`. -/
theorem isCover_iff_zMaxGap {α : Type*} [DecidableEq α] {T : List α} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length) :
    IsCover (T.take ℓ) T ↔
      ∀ a b, a < b →
        (a < T.length ∧ ℓ ≤ lcp T (T.drop a)) →
        ((b < T.length ∧ ℓ ≤ lcp T (T.drop b)) ∨ b = T.length) →
        (∀ c, a < c → c < b → ¬ (c < T.length ∧ ℓ ≤ lcp T (T.drop c))) →
        b - a ≤ ℓ := by
  have hTpos : 0 < T.length := by omega
  have htake_len : (T.take ℓ).length = ℓ := List.length_take_of_le hℓn
  constructor
  · intro hcov a b hab ⟨ha_lt, ha_z⟩ hb hno
    by_contra hgt
    have hpos : a + ℓ < b := by omega
    have hpos_lt : a + ℓ < T.length := by
      rcases hb with ⟨hb_lt, _⟩ | rfl <;> omega
    obtain ⟨p, hp_occ, hp_le, hp_gt⟩ := hcov.2 (a + ℓ) hpos_lt
    rw [htake_len] at hp_gt
    have hp_lt : p < T.length := by have := hp_occ.1; rw [htake_len] at this; omega
    have hp_z : ℓ ≤ lcp T (T.drop p) := (le_lcp_drop_iff_occursAt hp_lt hℓn).mpr hp_occ
    exact hno p (by omega) (by omega) ⟨hp_lt, hp_z⟩
  · intro hgap
    refine ⟨by rw [htake_len]; omega, fun t ht ↦ ?_⟩
    set S := (Finset.range T.length).filter fun p ↦ ℓ ≤ lcp T (T.drop p)
    have h0_mem : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hTpos, (le_lcp_drop_iff_occursAt hTpos hℓn).mpr (occursAt_take_zero T ℓ)⟩
    set Left := S.filter fun p ↦ p ≤ t
    have hLeft_ne : Left.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_mem, Nat.zero_le t⟩⟩
    set a := Left.max' hLeft_ne
    have ha_mem := Finset.mem_filter.mp (Finset.max'_mem Left hLeft_ne)
    have ha_S := Finset.mem_filter.mp ha_mem.1
    rw [Finset.mem_range] at ha_S
    have ha_le : a ≤ t := ha_mem.2
    set Right := (S.filter fun p ↦ a < p) ∪ {T.length}
    have hRight_ne : Right.Nonempty :=
      ⟨T.length, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    set b := Right.min' hRight_ne
    have hb_mem := Finset.min'_mem Right hRight_ne
    have hab : a < b := by
      rcases Finset.mem_union.mp hb_mem with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · have hbe : b = T.length := Finset.mem_singleton.mp h2
        omega
    have hb_spec : (b < T.length ∧ ℓ ≤ lcp T (T.drop b)) ∨ b = T.length := by
      rcases Finset.mem_union.mp hb_mem with h1 | h2
      · left
        have hS := Finset.mem_filter.mp (Finset.mem_filter.mp h1).1
        exact ⟨Finset.mem_range.mp hS.1, hS.2⟩
      · right; exact Finset.mem_singleton.mp h2
    have hno : ∀ c, a < c → c < b → ¬ (c < T.length ∧ ℓ ≤ lcp T (T.drop c)) := by
      intro c hac hcb ⟨hc_lt, hc_z⟩
      have hc_R : c ∈ Right := Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc_lt, hc_z⟩, hac⟩)
      have := Finset.min'_le Right c hc_R
      omega
    have hba : b - a ≤ ℓ := hgap a b hab ha_S hb_spec hno
    have ht_lt_b : t < b := by
      by_contra hge
      have hb_le_t : b ≤ t := Nat.le_of_not_lt hge
      rcases hb_spec with ⟨hb_lt, hb_z⟩ | hb_eq
      · have hb_L : b ∈ Left := Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_z⟩, hb_le_t⟩
        have := Finset.le_max' Left b hb_L
        omega
      · omega
    exact ⟨a, (le_lcp_drop_iff_occursAt ha_S.1 hℓn).mp ha_S.2, ha_le, by rw [htake_len]; omega⟩

/-- Every cover length `ℓ ∈ [1 .. n]` equals `lcp T (T.drop (n - ℓ))`. -/
theorem cover_eq_lcp_drop_sub {α : Type*} [DecidableEq α] {T : List α} {ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓn : ℓ ≤ T.length) (hcov : IsCover (T.take ℓ) T) :
    lcp T (T.drop (T.length - ℓ)) = ℓ := by
  have hbd := hcov.isBorder (by omega)
  have hocc : OccursAt (T.take ℓ) T (T.length - ℓ) := by
    have h := (occursAt_sub_iff (by rw [List.length_take_of_le hℓn]; exact hℓn)).mpr hbd.2
    rwa [List.length_take_of_le hℓn] at h
  have hge := (le_lcp_drop_iff_occursAt (by omega) hℓn).mpr hocc
  have hle : lcp T (T.drop (T.length - ℓ)) ≤ ℓ := by
    have h := List.lcpLen_le_length_right T (T.drop (T.length - ℓ))
    rw [List.length_drop] at h
    exact h.trans (by omega)
  omega

end Papers.arxiv_2409_14559

end
