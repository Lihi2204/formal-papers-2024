module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Liao, Ye Liu, Yonghua Ding, Le Cai,
   Jianjun Chen, "SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit
   Manipulation Instructions", arXiv:2403.06898, https://arxiv.org/abs/2403.06898. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06898.BasicVarint

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SFVInt BMI2-Enhanced Bulk Varint Decoding

Formalizes Section 3.2 (`BMI2-Enhanced Bulk Varint Decoding`, `main.tex:412-544`) of SFVInt
(`arXiv:2403.06898`), including:

- Cross-boundary carry state (`CarryState`: `ptVal` and `shiftBits`) and byte-by-byte stream
  semantics (`byteStep`, `byteSteps`).
- The pure BMI2 `PEXT` block dispatcher (`bmi2BlockStep`) for any mask width `maskLen ≤ 8`
  (covering the 6-byte production mask `0x0000808080808080` across all 64 switch cases, as well
  as the 7-byte and 8-byte mask configurations).
- Full SFVInt bulk loop (`while n >= 8`, 6-byte stride) + carry-aware fallback for both `UInt32`
  and `UInt64`, with end-to-end round-trip correctness, equivalence to basic LEB128 decoding,
  8-byte load memory safety, and strict shift-width bounds (`shiftBits < 64` for `UInt64`,
  `shiftBits < 32` and `mval ≠ 63` for `UInt32`).

## Main definitions

- `Papers.arxiv_2403_06898.CarryState`: cross-boundary `(ptVal, shiftBits)` state.
- `Papers.arxiv_2403_06898.bmi2BlockStep`: pure `_pext_u64` bulk step dispatching on
  `mval = pext word (msbMask maskLen)`.
- `Papers.arxiv_2403_06898.sfvintBulkLoop`, `sfvintDecode64`, `sfvintDecode32`: complete
  generic SFVInt bulk decoder (`fig:bulk_decoding` + carry-aware fallback).

## Main results

- `bmi2BlockStep_eq_byteSteps`: uniform equivalence between pure BMI2 `PEXT` block dispatch and
  sequential byte-by-byte decoding across all `maskLen ≤ 8` and all `2 ^ maskLen` mask patterns.
- `sfvintDecode64_encodeList`, `sfvintDecode32_encodeList`, `sfvintDecode64_eq_basic`,
  `sfvintDecode32_eq_basic`: end-to-end generic 32/64-bit correctness.
- `sfvintBulkLoop_safe64`, `sfvintBulkLoop_safe32`: memory safety, zero shift-overflow, and
  zero `case 63` guarantees.
-/

public section

namespace Papers.arxiv_2403_06898

/-! ### Cross-boundary carry state and `BitVec 64` shift-OR arithmetic -/

/-- Cross-boundary decoding carry state (`main.tex:451-466, 479`): `ptVal` holds the already
decoded lower `shiftBits` bits of an incomplete varint spanning a block boundary. -/
@[ext]
structure CarryState where
  /-- Partially decoded low-order bits from preceding block(s). -/
  ptVal : BitVec 64
  /-- Number of decoded bits currently stored in `ptVal` (a multiple of 7). -/
  shiftBits : ℕ
deriving DecidableEq, Repr

/-- Key 64-bit merge identity: when `ptVal.toNat < 2 ^ shiftBits` and `shiftBits ≤ 64`,
`((cuVal <<< shiftBits) ||| ptVal)` equals `BitVec.ofNat 64 (ptVal.toNat + cuVal.toNat * 2 ^
shiftBits)`. -/
theorem bitvec64_or_shiftLeft_toNat (ptVal cuVal : BitVec 64) {shiftBits : ℕ}
    (hpt : ptVal.toNat < 2 ^ shiftBits) (hs : shiftBits ≤ 64) :
    ((cuVal <<< shiftBits) ||| ptVal).toNat =
      (ptVal.toNat + cuVal.toNat * 2 ^ shiftBits) % 2 ^ 64 := by
  have hsh : (cuVal <<< shiftBits).toNat =
      (cuVal.toNat % 2 ^ (64 - shiftBits)) * 2 ^ shiftBits := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hpow : 2 ^ 64 = 2 ^ (64 - shiftBits) * 2 ^ shiftBits := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [hpow, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, Nat.or_comm, hsh, ← Nat.shiftLeft_eq, nat_or_shiftLeft_eq_add hpt]
  have hlt : ptVal.toNat + (cuVal.toNat % 2 ^ (64 - shiftBits)) * 2 ^ shiftBits < 2 ^ 64 := by
    have hrem : cuVal.toNat % 2 ^ (64 - shiftBits) + 1 ≤ 2 ^ (64 - shiftBits) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    have hpow : 2 ^ 64 = 2 ^ (64 - shiftBits) * 2 ^ shiftBits := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]
    nlinarith
  have hdecomp : ptVal.toNat + cuVal.toNat * 2 ^ shiftBits =
      (ptVal.toNat + (cuVal.toNat % 2 ^ (64 - shiftBits)) * 2 ^ shiftBits) +
        (cuVal.toNat / 2 ^ (64 - shiftBits)) * 2 ^ 64 := by
    have hdivmod : cuVal.toNat =
        cuVal.toNat % 2 ^ (64 - shiftBits) +
          2 ^ (64 - shiftBits) * (cuVal.toNat / 2 ^ (64 - shiftBits)) := by
      have := Nat.div_add_mod cuVal.toNat (2 ^ (64 - shiftBits))
      omega
    have hpow : 2 ^ 64 = 2 ^ (64 - shiftBits) * 2 ^ shiftBits := by
      rw [← Nat.pow_add]; congr 1; omega
    calc ptVal.toNat + cuVal.toNat * 2 ^ shiftBits
        = ptVal.toNat + (cuVal.toNat % 2 ^ (64 - shiftBits) +
            2 ^ (64 - shiftBits) * (cuVal.toNat / 2 ^ (64 - shiftBits))) * 2 ^ shiftBits := by
          rw [← hdivmod]
      _ = (ptVal.toNat + (cuVal.toNat % 2 ^ (64 - shiftBits)) * 2 ^ shiftBits) +
            (cuVal.toNat / 2 ^ (64 - shiftBits)) * (2 ^ (64 - shiftBits) * 2 ^ shiftBits) := by
          ring
      _ = _ := by rw [← hpow]
  rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-! ### Ground-truth byte-by-byte stream semantics -/

/-- Single-byte sequential LEB128 transition on `CarryState`. -/
def byteStep (b : UInt8) (st : CarryState) : Option (BitVec 64) × CarryState :=
  let v := ((BitVec.ofNat 64 (b.toNat % 128)) <<< st.shiftBits) ||| st.ptVal
  if b.toNat < 128 then
    (some v, ⟨0#64, 0⟩)
  else
    (none, ⟨v, st.shiftBits + 7⟩)

/-- Execute `byteStep` sequentially across a byte list. -/
def byteSteps : List UInt8 → CarryState → List (BitVec 64) × CarryState
  | [], st => ([], st)
  | b :: bs, st =>
    let p := byteStep b st
    let q := byteSteps bs p.2
    match p.1 with
    | some v => (v :: q.1, q.2)
    | none => (q.1, q.2)

@[simp]
theorem byteSteps_nil (st : CarryState) : byteSteps [] st = ([], st) := by
  cases st
  rw [byteSteps]

theorem byteSteps_cons (b : UInt8) (bs : List UInt8) (st : CarryState) :
    byteSteps (b :: bs) st =
      let p := byteStep b st
      let q := byteSteps bs p.2
      match p.1 with
      | some v => (v :: q.1, q.2)
      | none => (q.1, q.2) := by
  rw [byteSteps]
  rfl

/-- Sequential composition law for `byteSteps`. -/
theorem byteSteps_append (bs₁ bs₂ : List UInt8) (st : CarryState) :
    byteSteps (bs₁ ++ bs₂) st =
      let p := byteSteps bs₁ st
      let q := byteSteps bs₂ p.2
      (p.1 ++ q.1, q.2) := by
  induction bs₁ generalizing st with
  | nil => simp
  | cons b bs₁ ih =>
    simp only [List.cons_append, byteSteps_cons]
    have hih := ih (byteStep b st).2
    rw [hih]
    cases (byteStep b st).1 <;> simp

/-- Number of integers emitted by `byteSteps` equals `countTerminators bs`. -/
theorem byteSteps_length (bs : List UInt8) (st : CarryState) :
    (byteSteps bs st).1.length = countTerminators bs := by
  induction bs generalizing st with
  | nil => simp
  | cons b bs ih =>
    rw [byteSteps_cons, countTerminators_cons, isTerminator_eq]
    dsimp only [byteStep]
    split_ifs with h
    · simp only [List.length_cons, ih, h, decide_true, Bool.toNat_true]
      omega
    · simp only [ih, h, decide_false, Bool.toNat_false, Nat.zero_add]

/-! ### Continuation-run bound invariant (prevents shift-width overflow) -/

/-- Stream invariant certifying that, starting with `initCont` consecutive continuation bytes
already buffered, the number of consecutive continuation bytes never exceeds `bound` (`9` for
`UInt64`, `4` for `UInt32`). -/
def ContRunBounded : ℕ → ℕ → List UInt8 → Prop
  | _, _, [] => True
  | bound, initCont, b :: bs =>
    if b.toNat < 128 then
      ContRunBounded bound 0 bs
    else
      initCont + 1 ≤ bound ∧ ContRunBounded bound (initCont + 1) bs

private theorem contRunBounded_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) (initCont : ℕ) (bs : List UInt8)
    (h : ContRunBounded b₁ initCont bs) : ContRunBounded b₂ initCont bs := by
  induction bs generalizing initCont with
  | nil => simp [ContRunBounded]
  | cons x xs ih =>
    rw [ContRunBounded] at h ⊢
    split_ifs at h ⊢ with hx
    · exact ih 0 h
    · exact ⟨by omega, ih (initCont + 1) h.2⟩

private theorem contRunBounded_take_and_drop (bound initCont k : ℕ) (bs : List UInt8)
    (h : ContRunBounded bound initCont bs) :
    ContRunBounded bound initCont (bs.take k) ∧
      ∀ st : CarryState, st.shiftBits = 7 * initCont →
        ContRunBounded bound ((byteSteps (bs.take k) st).2.shiftBits / 7) (bs.drop k) := by
  induction k generalizing initCont bs with
  | zero =>
    refine ⟨by simp [ContRunBounded], fun st hsh => ?_⟩
    simp only [List.take_zero, List.drop_zero, byteSteps_nil, hsh]
    have : 7 * initCont / 7 = initCont := by omega
    rwa [this]
  | succ k ih =>
    cases bs with
    | nil =>
      refine ⟨by simp [ContRunBounded], fun st _ => by simp [ContRunBounded]⟩
    | cons b bs =>
      rw [ContRunBounded] at h
      simp only [List.take_succ_cons, List.drop_succ_cons]
      split_ifs at h with hb
      · have ⟨ht, hd⟩ := ih 0 bs h
        refine ⟨?_, fun st hsh => ?_⟩
        · rw [ContRunBounded]; simpa [hb] using ht
        · rw [byteSteps_cons]
          dsimp only [byteStep]
          simp only [hb, ↓reduceIte]
          exact hd ⟨0#64, 0⟩ rfl
      · rcases h with ⟨hle, hrest⟩
        have ⟨ht, hd⟩ := ih (initCont + 1) bs hrest
        refine ⟨?_, fun st hsh => ?_⟩
        · rw [ContRunBounded]; simp only [hb, ↓reduceIte]; exact ⟨hle, ht⟩
        · rw [byteSteps_cons]
          dsimp only [byteStep]
          simp only [hb, ↓reduceIte]
          exact hd _ (by dsimp only; omega)

private theorem byteSteps_preserves_state {bound : ℕ} (hb9 : bound ≤ 9)
    (bs : List UInt8) (st : CarryState)
    (hpt : st.ptVal.toNat < 2 ^ st.shiftBits)
    (hdiv : st.shiftBits % 7 = 0)
    (hle : st.shiftBits / 7 ≤ bound)
    (hcb : ContRunBounded bound (st.shiftBits / 7) bs) :
    let st' := (byteSteps bs st).2
    st'.ptVal.toNat < 2 ^ st'.shiftBits ∧ st'.shiftBits % 7 = 0 ∧ st'.shiftBits / 7 ≤ bound := by
  induction bs generalizing st with
  | nil =>
    simp [hpt, hdiv, hle]
  | cons b bs ih =>
    rw [ContRunBounded] at hcb
    rw [byteSteps_cons]
    dsimp only [byteStep]
    split_ifs at hcb with hb
    · simp only [hb, ↓reduceIte]
      exact ih ⟨0#64, 0⟩ (by decide) (by decide) (by dsimp only; omega) hcb
    · rcases hcb with ⟨hstep, hrest⟩
      simp only [hb, ↓reduceIte]
      set v := (BitVec.ofNat 64 (b.toNat % 128) <<< st.shiftBits) ||| st.ptVal with hv
      have hsh64 : st.shiftBits ≤ 64 := by omega
      have hv_toNat : v.toNat = st.ptVal.toNat + b.toNat % 128 * 2 ^ st.shiftBits := by
        rw [hv, bitvec64_or_shiftLeft_toNat st.ptVal _ hpt hsh64]
        have hbmod : (BitVec.ofNat 64 (b.toNat % 128)).toNat = b.toNat % 128 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hbmod]
        have hlt : st.ptVal.toNat + b.toNat % 128 * 2 ^ st.shiftBits < 2 ^ (st.shiftBits + 7) := by
          rw [Nat.pow_add]
          have h128 : (2 ^ 7 : ℕ) = 128 := by decide
          have hbm : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          rw [h128]; nlinarith
        have hle64 : 2 ^ (st.shiftBits + 7) ≤ 2 ^ 64 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle64)
      have hv_lt : v.toNat < 2 ^ (st.shiftBits + 7) := by
        rw [hv_toNat, Nat.pow_add]
        have h128 : (2 ^ 7 : ℕ) = 128 := by decide
        have hbm : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
        rw [h128]; nlinarith
      have hdiv' : (st.shiftBits + 7) % 7 = 0 := by omega
      have hq' : (st.shiftBits + 7) / 7 = st.shiftBits / 7 + 1 := by omega
      apply ih ⟨v, st.shiftBits + 7⟩ hv_lt hdiv' (by dsimp only; omega)
      dsimp only
      simpa only [hq'] using hrest

/-- Any single LEB128-encoded value of byte length `≤ bound + 1` preserves `ContRunBounded bound 0`
when prepended to a bounded stream. -/
theorem contRunBounded_leb128Encode_append (bound val : ℕ) (rest : List UInt8)
    (hlen : (leb128Encode val).length ≤ bound + 1) (hrest : ContRunBounded bound 0 rest) :
    ContRunBounded bound 0 (leb128Encode val ++ rest) := by
  suffices ∀ (val cur : ℕ), cur + ((leb128Encode val).length - 1) ≤ bound →
      ContRunBounded bound cur (leb128Encode val ++ rest) from
    this val 0 (by omega)
  intro val
  induction val using Nat.strong_induction_on with
  | ind val ih =>
    intro cur hcur
    by_cases h : val < 128
    · rw [leb128Encode_of_lt h, List.singleton_append, ContRunBounded]
      have hto : (UInt8.ofNat val).toNat = val := by
        change (BitVec.ofNat 8 val).toNat = val
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      simpa [hto, h] using hrest
    · rw [leb128Encode_of_ge (by omega), List.cons_append, ContRunBounded]
      rw [leb128Encode_of_ge (by omega), List.length_cons] at hcur
      have hpos := leb128Encode_length_pos (val / 128)
      have hto : (UInt8.ofNat (128 + val % 128)).toNat = 128 + val % 128 := by
        change (BitVec.ofNat 8 (128 + val % 128)).toNat = 128 + val % 128
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have hnot : ¬(128 + val % 128 < 128) := by omega
      simp only [hto, hnot, ↓reduceIte]
      refine ⟨by omega, ih (val / 128) (by omega) (cur + 1) (by omega)⟩

/-- Every valid `UInt64` LEB128 stream has consecutive continuation runs bounded by `9`
(`shiftBits ≤ 63 < 64`). -/
theorem contRunBounded_encodeList64 (xs : List UInt64) :
    ContRunBounded 9 0 (leb128EncodeList (xs.map UInt64.toNat)) := by
  induction xs with
  | nil => simp [ContRunBounded]
  | cons x xs ih =>
    simp only [List.map_cons, leb128EncodeList_cons]
    have hlen : (leb128Encode x.toNat).length ≤ 9 + 1 := by
      rw [← leb128Encode64_eq]; exact leb128Encode64_length_le_ten x
    exact contRunBounded_leb128Encode_append 9 x.toNat _ hlen ih

/-- Every valid `UInt32` LEB128 stream has consecutive continuation runs bounded by `4`
(`shiftBits ≤ 28 < 32`, and 6 consecutive continuation bytes never occur). -/
theorem contRunBounded_encodeList32 (xs : List UInt32) :
    ContRunBounded 4 0 (leb128EncodeList (xs.map UInt32.toNat)) := by
  induction xs with
  | nil => simp [ContRunBounded]
  | cons x xs ih =>
    simp only [List.map_cons, leb128EncodeList_cons]
    have hlen : (leb128Encode x.toNat).length ≤ 4 + 1 := by
      rw [← leb128Encode32_eq]; exact leb128Encode32_length_le_five x
    exact contRunBounded_leb128Encode_append 4 x.toNat _ hlen ih

/-! ### Pure BMI2 `PEXT` block dispatcher (all `2 ^ maskLen` switch cases) -/

/-- Pure mask-driven run scanner: inspects only bits `idx .. idx + rem - 1` of `mval` and returns
the list of completed `(startByte, byteLen)` runs together with the trailing open run
`(trailStart, trailLen)`. -/
def scanMaskRuns (mval : BitVec 64) : ℕ → ℕ → ℕ → List (ℕ × ℕ) × (ℕ × ℕ)
  | 0, idx, runStart => ([], (runStart, idx - runStart))
  | rem + 1, idx, runStart =>
    if mval.getLsbD idx then
      scanMaskRuns mval rem (idx + 1) runStart
    else
      let p := scanMaskRuns mval rem (idx + 1) (idx + 1)
      ((runStart, idx + 1 - runStart) :: p.1, p.2)

/-- Pure BMI2 `PEXT` bulk step (`main.tex:484-525`), generalized to any `maskLen ≤ 8`:
computes `mval = pext word (msbMask maskLen)`, partitions byte runs solely from `mval`, and
extracts every completed varint and trailing carry solely via `pext word (payloadMask ...)`. -/
def bmi2BlockStep (maskLen : ℕ) (word : BitVec 64) (st : CarryState) :
    List (BitVec 64) × CarryState :=
  let mval := pext word (msbMask maskLen)
  let (runs, trail) := scanMaskRuns mval maskLen 0 0
  match runs with
  | [] =>
    let seg := pext word (payloadMask trail.1 trail.2)
    ([], ⟨st.ptVal ||| (seg <<< st.shiftBits), st.shiftBits + 7 * trail.2⟩)
  | (s₀, l₀) :: rest =>
    let cuVal := pext word (payloadMask s₀ l₀)
    let first := (cuVal <<< st.shiftBits) ||| st.ptVal
    let middle := rest.map fun r => pext word (payloadMask r.1 r.2)
    let ptNext := pext word (payloadMask trail.1 trail.2)
    (first :: middle, ⟨ptNext, 7 * trail.2⟩)

@[simp]
theorem scanMaskRuns_zero (mval : BitVec 64) (idx runStart : ℕ) :
    scanMaskRuns mval 0 idx runStart = ([], (runStart, idx - runStart)) := by
  rw [scanMaskRuns]

@[simp]
theorem scanMaskRuns_succ (mval : BitVec 64) (rem idx runStart : ℕ) :
    scanMaskRuns mval (rem + 1) idx runStart =
      if mval.getLsbD idx then
        scanMaskRuns mval rem (idx + 1) runStart
      else
        let p := scanMaskRuns mval rem (idx + 1) (idx + 1)
        ((runStart, idx + 1 - runStart) :: p.1, p.2) := by
  rw [scanMaskRuns]

theorem bmi2BlockStep_of_scan (maskLen : ℕ) (word : BitVec 64) (st : CarryState)
    (mval : BitVec 64) (hm : pext word (msbMask maskLen) = mval)
    (runs : List (ℕ × ℕ)) (trail : ℕ × ℕ) (hscan : scanMaskRuns mval maskLen 0 0 = (runs, trail)) :
    bmi2BlockStep maskLen word st =
      match runs with
      | [] =>
        let seg := pext word (payloadMask trail.1 trail.2)
        ([], ⟨st.ptVal ||| (seg <<< st.shiftBits), st.shiftBits + 7 * trail.2⟩)
      | (s₀, l₀) :: rest =>
        let cuVal := pext word (payloadMask s₀ l₀)
        let first := (cuVal <<< st.shiftBits) ||| st.ptVal
        let middle := rest.map fun r => pext word (payloadMask r.1 r.2)
        let ptNext := pext word (payloadMask trail.1 trail.2)
        (first :: middle, ⟨ptNext, 7 * trail.2⟩) := by
  simp only [bmi2BlockStep, hm, hscan]
  cases runs <;> rfl

private theorem payload_sum_lt (l : List UInt8) :
    ∑ j ∈ Finset.range l.length, (l.getD j 0).toNat % 128 * 2 ^ (7 * j) <
      2 ^ (7 * l.length) := by
  induction l with
  | nil => simp
  | cons x xs ihxs =>
    simp only [List.length_cons, Finset.sum_range_succ']
    have hshift :
        ∑ j ∈ Finset.range xs.length,
            ((x :: xs).getD (j + 1) 0).toNat % 128 * 2 ^ (7 * (j + 1)) =
          2 ^ 7 * ∑ j ∈ Finset.range xs.length,
            (xs.getD j 0).toNat % 128 * 2 ^ (7 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hg : (x :: xs).getD (j + 1) 0 = xs.getD j 0 := rfl
      rw [hg, Nat.mul_add, Nat.pow_add]; ring
    rw [hshift, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    have hg0 : (x :: xs).getD 0 0 = x := rfl
    rw [hg0]
    have hxm : x.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    have hpow : 2 ^ (7 * (xs.length + 1)) = 128 * 2 ^ (7 * xs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; ring
    have h128 : (2 ^ 7 : ℕ) = 128 := by decide
    rw [hpow, h128]
    nlinarith

private theorem bitvec64_ofNat_add_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) :
    BitVec.ofNat 64 (a + b * 2 ^ k) =
      BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  rw [← nat_or_shiftLeft_eq_add ha, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hik : k ≤ i
  · have hnot : ¬(i < k) := by omega
    have hlt : i - k < 64 := by omega
    simp [hik, hnot, hlt]
  · have hlt : i < k := by omega
    simp [hik, hlt]

private theorem byteSteps_continuation_run (bs : List UInt8) (st : CarryState)
    (hcont : ∀ b ∈ bs, 128 ≤ b.toNat) :
    byteSteps bs st =
      ([], ⟨st.ptVal |||
        (BitVec.ofNat 64 (∑ j ∈ Finset.range bs.length,
          ((bs.getD j 0).toNat % 128) * 2 ^ (7 * j)) <<< st.shiftBits),
        st.shiftBits + 7 * bs.length⟩) := by
  induction bs generalizing st with
  | nil =>
    simp only [byteSteps_nil, List.length_nil, Finset.range_zero, Finset.sum_empty,
      Nat.mul_zero, Nat.add_zero]
    congr 1
    ext1
    · apply BitVec.eq_of_toNat_eq; simp
    · rfl
  | cons b bs ih =>
    have hb : 128 ≤ b.toNat := hcont b (by simp)
    have hnot : ¬(b.toNat < 128) := by omega
    have hrest : ∀ x ∈ bs, 128 ≤ x.toNat := fun x hx => hcont x (by simp [hx])
    rw [byteSteps_cons]
    dsimp only [byteStep]
    simp only [hnot, ↓reduceIte]
    set v₁ := (BitVec.ofNat 64 (b.toNat % 128) <<< st.shiftBits) ||| st.ptVal with hv₁
    rw [ih ⟨v₁, st.shiftBits + 7⟩ hrest]
    simp only [List.length_cons, Prod.mk.injEq, true_and]
    ext1
    · dsimp only
      have hsum :
          ∑ j ∈ Finset.range (bs.length + 1),
              ((b :: bs).getD j 0).toNat % 128 * 2 ^ (7 * j) =
            b.toNat % 128 +
              (∑ j ∈ Finset.range bs.length,
                (bs.getD j 0).toNat % 128 * 2 ^ (7 * j)) * 2 ^ 7 := by
        rw [Finset.sum_range_succ']
        have hshift :
            ∑ j ∈ Finset.range bs.length,
                ((b :: bs).getD (j + 1) 0).toNat % 128 * 2 ^ (7 * (j + 1)) =
              (∑ j ∈ Finset.range bs.length,
                (bs.getD j 0).toNat % 128 * 2 ^ (7 * j)) * 2 ^ 7 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hg : (b :: bs).getD (j + 1) 0 = bs.getD j 0 := rfl
          rw [hg, Nat.mul_add, Nat.pow_add]; ring
        have hg0 : (b :: bs).getD 0 0 = b := rfl
        rw [hshift, hg0, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.add_comm]
      have hmod : b.toNat % 128 < 2 ^ 7 := Nat.mod_lt _ (by decide)
      rw [hsum, bitvec64_ofNat_add_mul_two_pow hmod,
        BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.add_comm 7 st.shiftBits,
        hv₁, BitVec.or_comm _ st.ptVal, BitVec.or_assoc]
    · dsimp only; omega

private theorem byteSteps_terminated_run (bs : List UInt8) (bEnd : UInt8) (st : CarryState)
    (hcont : ∀ b ∈ bs, 128 ≤ b.toNat) (hend : bEnd.toNat < 128) :
    byteSteps (bs ++ [bEnd]) st =
      ([(BitVec.ofNat 64 (∑ j ∈ Finset.range (bs.length + 1),
          (((bs ++ [bEnd]).getD j 0).toNat % 128) * 2 ^ (7 * j)) <<< st.shiftBits) ||| st.ptVal],
        ⟨0#64, 0⟩) := by
  rw [byteSteps_append, byteSteps_continuation_run bs st hcont]
  dsimp only
  simp only [byteSteps_cons, byteSteps_nil]
  dsimp only [byteStep]
  simp only [hend, ↓reduceIte, List.nil_append]
  refine Prod.ext ?_ rfl
  simp only [List.cons.injEq, and_true]
  set S := ∑ j ∈ Finset.range bs.length, (bs.getD j 0).toNat % 128 * 2 ^ (7 * j) with hS
  have hsum_full :
      ∑ j ∈ Finset.range (bs.length + 1),
          ((bs ++ [bEnd]).getD j 0).toNat % 128 * 2 ^ (7 * j) =
        S + (bEnd.toNat % 128) * 2 ^ (7 * bs.length) := by
    rw [Finset.sum_range_succ, hS]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hg : (bs ++ [bEnd]).getD j 0 = bs.getD j 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      rw [hg]
    · have hg : (bs ++ [bEnd]).getD bs.length 0 = bEnd := by
        simp [List.getD_eq_getElem?_getD]
      rw [hg]
  rw [hsum_full, bitvec64_ofNat_add_mul_two_pow (payload_sum_lt bs),
    BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.add_comm (7 * bs.length) st.shiftBits,
    BitVec.or_comm (BitVec.ofNat 64 (bEnd.toNat % 128) <<< (st.shiftBits + 7 * bs.length)),
    BitVec.or_assoc, BitVec.or_comm st.ptVal]

private theorem sum_slice_eq_getD (bs : List UInt8) (start len : ℕ) :
    ∑ j ∈ Finset.range len, (((bs.drop start).take len).getD j 0).toNat % 128 * 2 ^ (7 * j) =
      ∑ j ∈ Finset.range len, (bs.getD (start + j) 0).toNat % 128 * 2 ^ (7 * j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hg : ((bs.drop start).take len).getD j 0 = bs.getD (start + j) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, List.getElem?_drop]
  rw [hg]

private theorem slice_take_succ_eq_append (bs : List UInt8) (s k : ℕ) (hk : s + k < bs.length) :
    (bs.drop s).take (k + 1) = (bs.drop s).take k ++ [bs.getD (s + k) 0] := by
  have h1 : k < (bs.drop s).length := by simp only [List.length_drop]; omega
  rw [List.take_succ_eq_append_getElem h1]
  congr 1
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem slice_split (bs : List UInt8) (s k m : ℕ) (hkm : k ≤ m) :
    (bs.drop s).take m = (bs.drop s).take k ++ (bs.drop (s + k)).take (m - k) := by
  have h1 : (bs.drop s).take m =
      ((bs.drop s).take m).take k ++ ((bs.drop s).take m).drop k :=
    (List.take_append_drop k _).symm
  rw [h1, List.take_take, Nat.min_eq_left hkm, List.drop_take, List.drop_drop]

private theorem bmi2BlockStep_scan_spec (maskLen : ℕ) (hmaskLen : maskLen ≤ 8)
    (bs : List UInt8) (hbs : maskLen ≤ bs.length)
    (rem idx runStart : ℕ) (hri : runStart ≤ idx) (hend : idx + rem = maskLen)
    (st : CarryState)
    (hpre_cont : ∀ b ∈ (bs.drop runStart).take (idx - runStart), 128 ≤ b.toNat) :
    let word := packBytesLE bs
    let mval := pext word (msbMask maskLen)
    let p := scanMaskRuns mval rem idx runStart
    let res :=
      match p.1 with
      | [] =>
        let seg := pext word (payloadMask p.2.1 p.2.2)
        ([], ⟨st.ptVal ||| (seg <<< st.shiftBits), st.shiftBits + 7 * p.2.2⟩)
      | (s₀, l₀) :: rest =>
        let cuVal := pext word (payloadMask s₀ l₀)
        let first := (cuVal <<< st.shiftBits) ||| st.ptVal
        let middle := rest.map fun r => pext word (payloadMask r.1 r.2)
        let ptNext := pext word (payloadMask p.2.1 p.2.2)
        (first :: middle, ⟨ptNext, 7 * p.2.2⟩)
    res = byteSteps ((bs.drop runStart).take (maskLen - runStart)) st := by
  induction rem generalizing idx runStart st with
  | zero =>
    have hidx : idx = maskLen := by omega
    subst idx
    dsimp only [scanMaskRuns]
    have hslice_len : ((bs.drop runStart).take (maskLen - runStart)).length =
        maskLen - runStart := by
      simp only [List.length_take, List.length_drop]; omega
    rw [byteSteps_continuation_run _ st hpre_cont, hslice_len]
    have hseg : pext (packBytesLE bs) (payloadMask runStart (maskLen - runStart)) =
        BitVec.ofNat 64 (∑ j ∈ Finset.range (maskLen - runStart),
          (((bs.drop runStart).take (maskLen - runStart)).getD j 0).toNat % 128 * 2 ^ (7 * j)) := by
      apply BitVec.eq_of_toNat_eq
      rw [pext_packBytesLE_payloadMask (by omega) bs, BitVec.toNat_ofNat, sum_slice_eq_getD]
      have hlt : ∑ j ∈ Finset.range (maskLen - runStart),
            (bs.getD (runStart + j) 0).toNat % 128 * 2 ^ (7 * j) < 2 ^ 64 := by
        rw [← sum_slice_eq_getD bs runStart (maskLen - runStart)]
        have hp := payload_sum_lt ((bs.drop runStart).take (maskLen - runStart))
        rw [hslice_len] at hp
        exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))
      exact (Nat.mod_eq_of_lt hlt).symm
    rw [hseg]
  | succ rem ih =>
    have hidx_lt : idx < maskLen := by omega
    dsimp only [scanMaskRuns]
    rw [getLsbD_pext_packBytesLE_msbMask hmaskLen hidx_lt bs]
    split_ifs with hb_cont
    · have hcont_ge : 128 ≤ (bs.getD idx 0).toNat := of_decide_eq_true hb_cont
      have hpre' : ∀ b ∈ (bs.drop runStart).take (idx + 1 - runStart), 128 ≤ b.toNat := by
        have hsub : idx + 1 - runStart = (idx - runStart) + 1 := by omega
        rw [hsub, slice_take_succ_eq_append bs runStart (idx - runStart) (by omega)]
        intro b hb
        simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hpre_cont b hb
        · have heq : runStart + (idx - runStart) = idx := by omega
          simpa only [heq] using hcont_ge
      exact ih (idx + 1) runStart (by omega) (by omega) st hpre'
    · have hterm : (bs.getD idx 0).toNat < 128 := by
        have hnot : ¬(128 ≤ (bs.getD idx 0).toNat) := by simpa using hb_cont
        omega
      set pre := (bs.drop runStart).take (idx - runStart) with hpre_def
      set bEnd := bs.getD idx 0 with hbEnd_def
      set suf := (bs.drop (idx + 1)).take (maskLen - (idx + 1)) with hsuf_def
      have hpre_len : pre.length = idx - runStart := by
        simp only [hpre_def, List.length_take, List.length_drop]; omega
      have hsplit_full :
          (bs.drop runStart).take (maskLen - runStart) = pre ++ [bEnd] ++ suf := by
        have h1 := slice_split bs runStart (idx + 1 - runStart) (maskLen - runStart) (by omega)
        have hadd : runStart + (idx + 1 - runStart) = idx + 1 := by omega
        have hsub : maskLen - runStart - (idx + 1 - runStart) = maskLen - (idx + 1) := by omega
        rw [hadd, hsub] at h1
        rw [h1]
        have h2 : idx + 1 - runStart = (idx - runStart) + 1 := by omega
        rw [h2, slice_take_succ_eq_append bs runStart (idx - runStart) (by omega)]
        have h3 : runStart + (idx - runStart) = idx := by omega
        rw [h3]
      rw [hsplit_full, byteSteps_append, byteSteps_terminated_run pre bEnd st hpre_cont hterm]
      dsimp only
      have hih := ih (idx + 1) (idx + 1) (le_refl _) (by omega) ⟨0#64, 0⟩ (by simp)
      have hfirst :
          (pext (packBytesLE bs) (payloadMask runStart (idx + 1 - runStart)) <<< st.shiftBits) |||
            st.ptVal =
          (BitVec.ofNat 64 (∑ j ∈ Finset.range (pre.length + 1),
            ((pre ++ [bEnd]).getD j 0).toNat % 128 * 2 ^ (7 * j)) <<< st.shiftBits) |||
            st.ptVal := by
        congr 2
        apply BitVec.eq_of_toNat_eq
        rw [pext_packBytesLE_payloadMask (by omega) bs, BitVec.toNat_ofNat]
        have hpe : pre ++ [bEnd] = (bs.drop runStart).take (idx + 1 - runStart) := by
          have h2 : idx + 1 - runStart = (idx - runStart) + 1 := by omega
          rw [h2, slice_take_succ_eq_append bs runStart (idx - runStart) (by omega)]
          have h3 : runStart + (idx - runStart) = idx := by omega
          rw [h3]
        have hlen_pe : pre.length + 1 = idx + 1 - runStart := by omega
        rw [hpe, hlen_pe, sum_slice_eq_getD bs runStart (idx + 1 - runStart)]
        have hlt : ∑ j ∈ Finset.range (idx + 1 - runStart),
              (bs.getD (runStart + j) 0).toNat % 128 * 2 ^ (7 * j) < 2 ^ 64 := by
          rw [← sum_slice_eq_getD bs runStart (idx + 1 - runStart)]
          have hp := payload_sum_lt ((bs.drop runStart).take (idx + 1 - runStart))
          have hll : ((bs.drop runStart).take (idx + 1 - runStart)).length =
              idx + 1 - runStart := by
            simp only [List.length_take, List.length_drop]; omega
          rw [hll] at hp
          exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by omega))
        exact (Nat.mod_eq_of_lt hlt).symm
      rw [← hih]
      set q := scanMaskRuns (pext (packBytesLE bs) (msbMask maskLen)) rem (idx + 1) (idx + 1)
      rcases q with ⟨qruns, qtrail⟩
      cases qruns with
      | nil =>
        simp only [List.map_nil, List.singleton_append, Prod.mk.injEq, List.cons.injEq, and_true]
        refine ⟨hfirst, ?_⟩
        ext1 <;> simp
      | cons r₀ rrest =>
        rcases r₀ with ⟨s₁, l₁⟩
        simp only [List.map_cons, List.singleton_append, Prod.mk.injEq, List.cons.injEq, and_true]
        refine ⟨hfirst, ?_⟩
        simp

/-- Fundamental SFVInt BMI2 block-equivalence theorem: for ANY mask width `maskLen ≤ 8` (covering
all 64 cases of the 6-byte production mask, all 128 cases of the 7-byte mask, and all 256 cases
of the 8-byte mask) and ANY carry state `st`, `bmi2BlockStep maskLen (packBytesLE bs) st` agrees
identically with sequential byte-by-byte decoding `byteSteps (bs.take maskLen) st`. -/
theorem bmi2BlockStep_eq_byteSteps {maskLen : ℕ} (hmaskLen : maskLen ≤ 8)
    (bs : List UInt8) (hbs : maskLen ≤ bs.length) (st : CarryState) :
    bmi2BlockStep maskLen (packBytesLE bs) st = byteSteps (bs.take maskLen) st := by
  have h := bmi2BlockStep_scan_spec maskLen hmaskLen bs hbs maskLen 0 0 (le_refl 0)
    (by omega) st (by simp)
  simpa [bmi2BlockStep] using h

private theorem scanMaskRuns_length (mval : BitVec 64) (rem idx runStart : ℕ) :
    (scanMaskRuns mval rem idx runStart).1.length +
      ∑ i ∈ Finset.range rem, (mval.getLsbD (idx + i)).toNat = rem := by
  induction rem generalizing idx runStart with
  | zero => simp
  | succ rem ih =>
    rw [scanMaskRuns_succ, Finset.sum_range_succ']
    have hshift :
        ∑ i ∈ Finset.range rem, (mval.getLsbD (idx + (i + 1))).toNat =
          ∑ i ∈ Finset.range rem, (mval.getLsbD ((idx + 1) + i)).toNat := by
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega
    rw [hshift]
    simp only [Nat.add_zero]
    cases hb : mval.getLsbD idx
    · have hih := ih (idx + 1) (idx + 1)
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Bool.toNat_false]
      omega
    · have hih := ih (idx + 1) runStart
      simp only [↓reduceIte, Bool.toNat_true]
      omega

/-- Number of integers emitted by `bmi2BlockStep` for any `maskLen ≤ 8` and 64-bit word equals
`maskLen - popcount mval` (`6 - popcount mval ∈ {0..6}` for the 6-byte production mask,
`main.tex:660`). -/
theorem bmi2BlockStep_length_eq {maskLen : ℕ} (hmaskLen : maskLen ≤ 8)
    (word : BitVec 64) (st : CarryState) :
    (bmi2BlockStep maskLen word st).1.length =
      maskLen - popcount (pext word (msbMask maskLen)) := by
  set mval := pext word (msbMask maskLen) with hmval
  have hlen_out : (bmi2BlockStep maskLen word st).1.length =
      (scanMaskRuns mval maskLen 0 0).1.length := by
    rw [bmi2BlockStep]
    dsimp only
    cases h : (scanMaskRuns mval maskLen 0 0).1 <;> simp
  have hpop : popcount mval = ∑ i ∈ Finset.range maskLen, (mval.getLsbD i).toNat := by
    rw [popcount_eq_sum_getLsbD]
    have hsplit := Finset.sum_range_add (fun i => (mval.getLsbD i).toNat) maskLen (64 - maskLen)
    have h64 : maskLen + (64 - maskLen) = 64 := by omega
    rw [h64] at hsplit
    rw [hsplit]
    have hzero : ∑ i ∈ Finset.range (64 - maskLen), (mval.getLsbD (maskLen + i)).toNat = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hge : popcount (msbMask maskLen) ≤ maskLen + i := by
        rw [popcount_msbMask hmaskLen]; omega
      rw [hmval, getLsbD_pext_eq_false_of_ge word (msbMask maskLen) _ hge]; rfl
    rw [hzero, Nat.add_zero]
  have hscan := scanMaskRuns_length mval maskLen 0 0
  simp only [Nat.zero_add] at hscan
  omega

/-! ### Complete SFVInt Bulk Varint Decoding Algorithm (`fig:bulk_decoding`, `main.tex:475-526`) -/

/-- Bulk `while n >= 8` loop of Figure 3 (`main.tex:478-525`): loads 64-bit words at 6-byte
stride, dispatches on `mval = _pext_u64(word, 0x0000808080808080)`, decrements `n` by the number
of completed integers, and returns `(decoded, remainingN, remainingBuf, finalCarryState)`. -/
def sfvintBulkLoop (n : ℕ) (buf : List UInt8) (st : CarryState) :
    List (BitVec 64) × ℕ × List UInt8 × CarryState :=
  if 8 ≤ n ∧ 6 ≤ buf.length then
    let word := packBytesLE buf
    let (outs, st') := bmi2BlockStep 6 word st
    let (restOuts, nFin, bufFin, stFin) := sfvintBulkLoop (n - outs.length) (buf.drop 6) st'
    (outs ++ restOuts, nFin, bufFin, stFin)
  else
    ([], n, buf, st)
termination_by buf.length
decreasing_by
  simp only [List.length_drop]
  omega

/-- Carry-aware fallback finishing the remaining `< 8` integers (`main.tex:525`). -/
def sfvintFallback64 : ℕ → CarryState → List UInt8 → List UInt64 × List UInt8
  | 0, _, buf => ([], buf)
  | n + 1, st, buf =>
    let p := leb128DecodeNatCarry st.ptVal.toNat st.shiftBits buf
    let q := sfvintFallback64 n ⟨0#64, 0⟩ p.2
    (UInt64.ofNat p.1 :: q.1, q.2)

/-- Complete SFVInt bulk decoder for `UInt64` (`main.tex:475-526`): runs `sfvintBulkLoop` with
6-byte BMI2 mask, then completes the remaining `< 8` integers via carry-aware fallback. -/
def sfvintDecode64 (n : ℕ) (buf : List UInt8) : List UInt64 × List UInt8 :=
  let (bulkOuts, nRem, bufRem, stRem) := sfvintBulkLoop n buf ⟨0#64, 0⟩
  let (tailOuts, bufEnd) := sfvintFallback64 nRem stRem bufRem
  (bulkOuts.map UInt64.ofBitVec ++ tailOuts, bufEnd)

/-- Complete SFVInt bulk decoder for `UInt32` (unified template sharing the same BMI2 bulk loop,
`main.tex:200, 476`). -/
def sfvintDecode32 (n : ℕ) (buf : List UInt8) : List UInt32 × List UInt8 :=
  let (outs64, bufEnd) := sfvintDecode64 n buf
  (outs64.map fun v => UInt32.ofNat v.toNat, bufEnd)

/-- Buffer-bounds and shift-width safety predicate for `sfvintBulkLoop`: certifies that at every
iteration with `8 ≤ n`, (i) at least 8 bytes remain in the encoded prefix `enc` (so every
`*(const uint64_t*)(buf)` load is strictly in bounds), (ii) `st.shiftBits < shiftLimit`, and
(iii) optionally `mval ≠ 63` when `forbidCase63` is set (`UInt32` streams). -/
def SfvintLoopSafe (shiftLimit : ℕ) (forbidCase63 : Bool)
    (n : ℕ) (enc tail : List UInt8) (st : CarryState) : Prop :=
  st.shiftBits < shiftLimit ∧
  if 8 ≤ n then
    ∃ _ : 8 ≤ enc.length,
      let word := packBytesLE (enc ++ tail)
      let mval := pext word 0x0000808080808080#64
      (forbidCase63 = true → mval ≠ 63#64) ∧
      let (outs, st') := bmi2BlockStep 6 word st
      SfvintLoopSafe shiftLimit forbidCase63 (n - outs.length) (enc.drop 6) tail st'
  else
    True
termination_by enc.length
decreasing_by
  simp only [List.length_drop]
  omega

private theorem sfvintFallback64_cons_byteStep {n : ℕ} (hn : 1 ≤ n)
    (b : UInt8) (rest : List UInt8) (st : CarryState)
    (hpt : st.ptVal.toNat < 2 ^ st.shiftBits)
    (hdiv : st.shiftBits % 7 = 0) (hst_le : st.shiftBits / 7 ≤ 9)
    (hcb : ContRunBounded 9 (st.shiftBits / 7) [b]) :
    let p := byteStep b st
    match p.1 with
    | some v =>
      let q := sfvintFallback64 (n - 1) p.2 rest
      sfvintFallback64 n st (b :: rest) = (UInt64.ofBitVec v :: q.1, q.2)
    | none =>
      sfvintFallback64 n st (b :: rest) = sfvintFallback64 n p.2 rest := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ContRunBounded] at hcb
    simp only [sfvintFallback64, leb128DecodeNatCarry_cons, byteStep, Nat.add_sub_cancel]
    split_ifs at hcb with hb
    · simp only [hb, ↓reduceIte, Prod.mk.injEq, List.cons.injEq, and_true]
      apply UInt64.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (st.ptVal.toNat ||| (b.toNat % 128) <<< st.shiftBits)).toNat = _
      rw [BitVec.toNat_ofNat, nat_or_shiftLeft_eq_add hpt,
        bitvec64_or_shiftLeft_toNat st.ptVal _ hpt (by omega)]
      have hbmod : (BitVec.ofNat 64 (b.toNat % 128)).toNat = b.toNat % 128 := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [hbmod]
    · rcases hcb with ⟨hstep, _⟩
      simp only [hb, ↓reduceIte]
      have hto : (((BitVec.ofNat 64 (b.toNat % 128)) <<< st.shiftBits) ||| st.ptVal).toNat =
          st.ptVal.toNat ||| ((b.toNat % 128) <<< st.shiftBits) := by
        rw [bitvec64_or_shiftLeft_toNat st.ptVal _ hpt (by omega), nat_or_shiftLeft_eq_add hpt]
        have hbmod : (BitVec.ofNat 64 (b.toNat % 128)).toNat = b.toNat % 128 := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        rw [hbmod]
        have hlt : st.ptVal.toNat + b.toNat % 128 * 2 ^ st.shiftBits <
            2 ^ (st.shiftBits + 7) := by
          rw [Nat.pow_add]
          have h128 : (2 ^ 7 : ℕ) = 128 := by decide
          have hbm : b.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
          rw [h128]; nlinarith
        have hle64 : 2 ^ (st.shiftBits + 7) ≤ 2 ^ 64 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle64)
      rw [hto]

private theorem sfvintFallback64_drop_byteSteps (k n : ℕ) (buf : List UInt8) (st : CarryState)
    (hkn : k ≤ n) (hklen : k ≤ buf.length)
    (hpt : st.ptVal.toNat < 2 ^ st.shiftBits)
    (hdiv : st.shiftBits % 7 = 0) (hst_le : st.shiftBits / 7 ≤ 9)
    (hcb : ContRunBounded 9 (st.shiftBits / 7) (buf.take k)) :
    let (outs, st') := byteSteps (buf.take k) st
    let (restOuts, bufEnd) := sfvintFallback64 (n - outs.length) st' (buf.drop k)
    sfvintFallback64 n st buf = (outs.map UInt64.ofBitVec ++ restOuts, bufEnd) := by
  induction k generalizing n buf st with
  | zero =>
    simp
  | succ k ih =>
    cases buf with
    | nil => simp at hklen
    | cons b bs =>
      simp only [List.take_succ_cons, List.drop_succ_cons] at hcb ⊢
      have hcb1 : ContRunBounded 9 (st.shiftBits / 7) [b] := by
        rw [ContRunBounded] at hcb ⊢
        split_ifs at hcb ⊢ with hb
        · simp [ContRunBounded]
        · exact ⟨hcb.1, by simp [ContRunBounded]⟩
      have hn1 : 1 ≤ n := by omega
      have hstep := sfvintFallback64_cons_byteStep hn1 b bs st hpt hdiv hst_le hcb1
      have hst_next := byteSteps_preserves_state (bound := 9) (le_refl 9) [b] st hpt hdiv hst_le
        hcb1
      simp only [byteSteps_cons, byteSteps_nil] at hst_next
      rw [byteSteps_cons]
      have hstep_b := hstep
      dsimp only [byteStep] at hstep_b hst_next ⊢
      rw [ContRunBounded] at hcb
      split_ifs at hcb hstep_b hst_next ⊢ with hb
      · rw [hstep_b]
        have hih := ih (n - 1) bs ⟨0#64, 0⟩ (by omega) (by simpa using hklen)
          (by decide) (by decide) (by decide) hcb
        rw [hih]
        simp only [List.length_cons, List.map_cons, List.cons_append]
        have hsub : n - ((byteSteps (bs.take k) ⟨0#64, 0⟩).1.length + 1) =
            n - 1 - (byteSteps (bs.take k) ⟨0#64, 0⟩).1.length := by omega
        rw [hsub]
      · rw [hstep_b]
        have hq' : (st.shiftBits + 7) / 7 = st.shiftBits / 7 + 1 := by omega
        have hcb' : ContRunBounded 9 ((st.shiftBits + 7) / 7) (bs.take k) := by
          rw [hq']; exact hcb.2
        exact ih n bs _ (by omega) (by simpa using hklen) hst_next.1 hst_next.2.1 hst_next.2.2 hcb'

private theorem sfvintBulkLoop_combine_fallback (n : ℕ) (enc tail : List UInt8) (st : CarryState)
    (hn : n ≤ countTerminators enc)
    (hpt : st.ptVal.toNat < 2 ^ st.shiftBits)
    (hdiv : st.shiftBits % 7 = 0) (hst_le : st.shiftBits / 7 ≤ 9)
    (hcb : ContRunBounded 9 (st.shiftBits / 7) enc) :
    let (bulkOuts, nRem, bufRem, stRem) := sfvintBulkLoop n (enc ++ tail) st
    let (tailOuts, bufEnd) := sfvintFallback64 nRem stRem bufRem
    (bulkOuts.map UInt64.ofBitVec ++ tailOuts, bufEnd) =
      sfvintFallback64 n st (enc ++ tail) := by
  suffices ∀ m (enc : List UInt8) (n : ℕ) (st : CarryState),
      enc.length ≤ m → n ≤ countTerminators enc →
      st.ptVal.toNat < 2 ^ st.shiftBits → st.shiftBits % 7 = 0 → st.shiftBits / 7 ≤ 9 →
      ContRunBounded 9 (st.shiftBits / 7) enc →
      let (bulkOuts, nRem, bufRem, stRem) := sfvintBulkLoop n (enc ++ tail) st
      let (tailOuts, bufEnd) := sfvintFallback64 nRem stRem bufRem
      (bulkOuts.map UInt64.ofBitVec ++ tailOuts, bufEnd) =
        sfvintFallback64 n st (enc ++ tail) from
    this enc.length enc n st (le_refl _) hn hpt hdiv hst_le hcb
  intro m
  induction m with
  | zero =>
    intro enc n st hlen hct _ _ _ _
    have hct0 : countTerminators enc = 0 := by
      have := countTerminators_le_length enc; omega
    have h8 : ¬(8 ≤ n) := by omega
    rw [sfvintBulkLoop]
    simp [h8]
  | succ m ih =>
    intro enc n st hlen hct hpt hdiv hst_le hcb
    rw [sfvintBulkLoop]
    by_cases h8 : 8 ≤ n
    · have henc8 : 8 ≤ enc.length := le_trans h8 (le_trans hct (countTerminators_le_length enc))
      have henc6 : 6 ≤ enc.length := by omega
      have hbuf6 : 6 ≤ (enc ++ tail).length := by simp only [List.length_append]; omega
      simp only [h8, hbuf6, and_self, ↓reduceIte]
      have htd := contRunBounded_take_and_drop 9 (st.shiftBits / 7) 6 enc hcb
      have htake_eq : (enc ++ tail).take 6 = enc.take 6 :=
        List.take_append_of_le_length henc6
      have hdrop_eq : (enc ++ tail).drop 6 = enc.drop 6 ++ tail :=
        List.drop_append_of_le_length henc6
      have hbmi : bmi2BlockStep 6 (packBytesLE (enc ++ tail)) st =
          byteSteps (enc.take 6) st := by
        rw [packBytesLE_append_of_le enc tail henc8]
        exact bmi2BlockStep_eq_byteSteps (by decide) enc henc6 st
      rw [hbmi, hdrop_eq]
      have hst_next := byteSteps_preserves_state (bound := 9) (le_refl 9) (enc.take 6) st
        hpt hdiv hst_le htd.1
      have hcb_drop : ContRunBounded 9 ((byteSteps (enc.take 6) st).2.shiftBits / 7)
          (enc.drop 6) := htd.2 st (by omega)
      have hct_drop : n - (byteSteps (enc.take 6) st).1.length ≤
          countTerminators (enc.drop 6) := by
        rw [byteSteps_length]
        have hsplit : countTerminators enc =
            countTerminators (enc.take 6) + countTerminators (enc.drop 6) := by
          rw [← countTerminators_append, List.take_append_drop]
        omega
      have hlen_drop : (enc.drop 6).length ≤ m := by simp only [List.length_drop]; omega
      have hih := ih (enc.drop 6) (n - (byteSteps (enc.take 6) st).1.length)
        (byteSteps (enc.take 6) st).2 hlen_drop hct_drop
        hst_next.1 hst_next.2.1 hst_next.2.2 hcb_drop
      have hfb := sfvintFallback64_drop_byteSteps 6 n (enc ++ tail) st (by omega) hbuf6
        hpt hdiv hst_le (by rw [htake_eq]; exact htd.1)
      rw [htake_eq, hdrop_eq] at hfb
      dsimp only at hih hfb ⊢
      rw [List.map_append, List.append_assoc]
      have hpair :
          ((sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
              (byteSteps (enc.take 6) st).2).1.map UInt64.ofBitVec ++
            (sfvintFallback64
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.1
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.2.2
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.2.1).1,
           (sfvintFallback64
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.1
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.2.2
              (sfvintBulkLoop (n - (byteSteps (enc.take 6) st).1.length) (enc.drop 6 ++ tail)
                (byteSteps (enc.take 6) st).2).2.2.1).2) =
          sfvintFallback64 (n - (byteSteps (enc.take 6) st).1.length)
            (byteSteps (enc.take 6) st).2 (enc.drop 6 ++ tail) := hih
      have h1 := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      dsimp only at h1 h2
      rw [h1, h2, hfb]
    · simp [h8]

private theorem sfvintFallback64_encodeList (xs : List UInt64) (tail : List UInt8) :
    sfvintFallback64 xs.length ⟨0#64, 0⟩ (leb128EncodeList (xs.map UInt64.toNat) ++ tail) =
      (xs, tail) := by
  induction xs with
  | nil => simp [sfvintFallback64]
  | cons x xs ih =>
    simp only [List.length_cons, List.map_cons, leb128EncodeList_cons, List.append_assoc,
      sfvintFallback64]
    rw [show (0#64).toNat = 0 by rfl, leb128DecodeNatCarry_encode 0 0 x.toNat _ (by decide)]
    simp only [Nat.zero_add, Nat.pow_zero, Nat.mul_one, UInt64.ofNat_toNat]
    rw [ih]

/-- Headline Theorem 1: End-to-end round-trip correctness of SFVInt BMI2 bulk decoding for all
64-bit unsigned integer streams and arbitrary trailing bytes (`main.tex:475-526`). -/
theorem sfvintDecode64_encodeList (xs : List UInt64) (tail : List UInt8) :
    sfvintDecode64 xs.length (leb128EncodeList (xs.map UInt64.toNat) ++ tail) = (xs, tail) := by
  have hct : xs.length ≤ countTerminators (leb128EncodeList (xs.map UInt64.toNat)) := by
    rw [countTerminators_leb128EncodeList, List.length_map]
  have h := sfvintBulkLoop_combine_fallback xs.length (leb128EncodeList (xs.map UInt64.toNat)) tail
    ⟨0#64, 0⟩ hct (by decide) (by decide) (by decide) (contRunBounded_encodeList64 xs)
  simpa only [sfvintDecode64, sfvintFallback64_encodeList] using h

/-- Headline Theorem 2: End-to-end round-trip correctness of SFVInt BMI2 bulk decoding for all
32-bit unsigned integer streams and arbitrary trailing bytes (`main.tex:200, 475-526`). -/
theorem sfvintDecode32_encodeList (xs : List UInt32) (tail : List UInt8) :
    sfvintDecode32 xs.length (leb128EncodeList (xs.map UInt32.toNat) ++ tail) = (xs, tail) := by
  let xs64 : List UInt64 := xs.map fun x => UInt64.ofNat x.toNat
  have hmap : xs64.map UInt64.toNat = xs.map UInt32.toNat := by
    simp only [xs64, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_apply]
    change (BitVec.ofNat 64 x.toNat).toNat = x.toNat
    rw [BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (lt_trans hx (by decide))
  have hlen : xs64.length = xs.length := by simp [xs64]
  have h64 := sfvintDecode64_encodeList xs64 tail
  rw [hlen, hmap] at h64
  simp only [sfvintDecode32, h64]
  refine Prod.ext ?_ rfl
  simp only [xs64, List.map_map]
  conv_rhs => rw [← List.map_id xs]
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, id_eq]
  have hx64 : (UInt64.ofNat x.toNat).toNat = x.toNat := by
    change (BitVec.ofNat 64 x.toNat).toNat = x.toNat
    rw [BitVec.toNat_ofNat]
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (lt_trans hx (by decide))
  rw [hx64, UInt32.ofNat_toNat]

/-- Exact equivalence between SFVInt BMI2 bulk decoding and basic sequential LEB128 decoding on
all 64-bit streams. -/
theorem sfvintDecode64_eq_basic (xs : List UInt64) (tail : List UInt8) :
    sfvintDecode64 xs.length (leb128EncodeList (xs.map UInt64.toNat) ++ tail) =
      leb128DecodeBasicList64 xs.length (leb128EncodeList (xs.map UInt64.toNat) ++ tail) := by
  rw [sfvintDecode64_encodeList, leb128DecodeBasicList64_encode]

/-- Exact equivalence between SFVInt BMI2 bulk decoding and basic sequential LEB128 decoding on
all 32-bit streams. -/
theorem sfvintDecode32_eq_basic (xs : List UInt32) (tail : List UInt8) :
    sfvintDecode32 xs.length (leb128EncodeList (xs.map UInt32.toNat) ++ tail) =
      leb128DecodeBasicList32 xs.length (leb128EncodeList (xs.map UInt32.toNat) ++ tail) := by
  rw [sfvintDecode32_encodeList, leb128DecodeBasicList32_encode]

/-! ### Memory safety and zero shift-width overflow theorems -/

private theorem mval_ne_63_of_contRunBounded_4 (enc tail : List UInt8) (henc8 : 8 ≤ enc.length)
    (initCont : ℕ) (hcb : ContRunBounded 4 initCont enc) :
    pext (packBytesLE (enc ++ tail)) 0x0000808080808080#64 ≠ 63#64 := by
  intro hm
  rw [← msbMask_6] at hm
  have hbits : ∀ i < 6, 128 ≤ (enc.getD i 0).toNat := by
    intro i hi
    have hb := getLsbD_pext_packBytesLE_msbMask (len := 6) (by decide) hi (enc ++ tail)
    rw [hm] at hb
    have h63 : (63#64).getLsbD i = true := by
      have : ∀ j : Fin 6, (63#64).getLsbD j.val = true := by decide
      exact this ⟨i, hi⟩
    rw [h63] at hb
    have hge := of_decide_eq_true hb.symm
    have hget : (enc ++ tail).getD i 0 = enc.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < enc.length)]
    rwa [hget] at hge
  have htake : ∀ b ∈ enc.take 6, 128 ≤ b.toNat := by
    intro b hb
    rw [List.mem_iff_getElem] at hb
    rcases hb with ⟨i, hi, rfl⟩
    have hi6 : i < 6 := by simp only [List.length_take] at hi; omega
    have hg : (enc.take 6)[i] = enc.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < enc.length)]
    rw [hg]
    exact hbits i hi6
  have hcb_take := (contRunBounded_take_and_drop 4 initCont 6 enc hcb).1
  have hlen6 : (enc.take 6).length = 6 := by simp only [List.length_take]; omega
  suffices ∀ (c : ℕ) (l : List UInt8), (∀ b ∈ l, 128 ≤ b.toNat) → ContRunBounded 4 c l →
      l.length ≤ 4 by
    have := this initCont (enc.take 6) htake hcb_take
    omega
  intro c l
  induction l generalizing c with
  | nil => intro _ _; simp
  | cons x xs ih =>
    intro hall hcb'
    have hx : 128 ≤ x.toNat := hall x (by simp)
    have hnot : ¬(x.toNat < 128) := by omega
    rw [ContRunBounded] at hcb'
    simp only [hnot, ↓reduceIte] at hcb'
    have h1 := ih (c + 1) (fun y hy => hall y (by simp [hy])) hcb'.2
    have hbound : ∀ (c' : ℕ) (l' : List UInt8), (∀ b ∈ l', 128 ≤ b.toNat) →
        ContRunBounded 4 c' l' → c' ≤ 4 → c' + l'.length ≤ 4 := by
      intro c' l'
      induction l' generalizing c' with
      | nil => intro _ _ hc'; simpa using hc'
      | cons a as iha =>
        intro ha hcba _
        have ha1 : 128 ≤ a.toNat := ha a (by simp)
        have han : ¬(a.toNat < 128) := by omega
        rw [ContRunBounded] at hcba
        simp only [han, ↓reduceIte] at hcba
        have hr := iha (c' + 1) (fun y hy => ha y (by simp [hy])) hcba.2 hcba.1
        simp only [List.length_cons]; omega
    have htot := hbound (c + 1) xs (fun y hy => hall y (by simp [hy])) hcb'.2 hcb'.1
    simp only [List.length_cons]; omega

private theorem sfvintBulkLoop_safe_general {bound shiftLimit : ℕ} (hb9 : bound ≤ 9)
    (hlim : 7 * bound < shiftLimit) (forbidCase63 : Bool)
    (hf : forbidCase63 = true → bound ≤ 4)
    (n : ℕ) (enc tail : List UInt8) (st : CarryState)
    (hn : n ≤ countTerminators enc)
    (hpt : st.ptVal.toNat < 2 ^ st.shiftBits)
    (hdiv : st.shiftBits % 7 = 0) (hst_le : st.shiftBits / 7 ≤ bound)
    (hcb : ContRunBounded bound (st.shiftBits / 7) enc) :
    SfvintLoopSafe shiftLimit forbidCase63 n enc tail st := by
  suffices ∀ m (enc : List UInt8) (n : ℕ) (st : CarryState),
      enc.length ≤ m → n ≤ countTerminators enc →
      st.ptVal.toNat < 2 ^ st.shiftBits → st.shiftBits % 7 = 0 → st.shiftBits / 7 ≤ bound →
      ContRunBounded bound (st.shiftBits / 7) enc →
      SfvintLoopSafe shiftLimit forbidCase63 n enc tail st from
    this enc.length enc n st (le_refl _) hn hpt hdiv hst_le hcb
  intro m
  induction m with
  | zero =>
    intro enc n st hlen hct _ hdiv hst_le _
    have hct0 : countTerminators enc = 0 := by
      have := countTerminators_le_length enc; omega
    rw [SfvintLoopSafe]
    refine ⟨by omega, ?_⟩
    have hnot : ¬(8 ≤ n) := by omega
    simp [hnot]
  | succ m ih =>
    intro enc n st hlen hct hpt hdiv hst_le hcb
    rw [SfvintLoopSafe]
    refine ⟨by omega, ?_⟩
    split_ifs with h8
    have henc8 : 8 ≤ enc.length := le_trans h8 (le_trans hct (countTerminators_le_length enc))
    refine ⟨henc8, ?_, ?_⟩
    · intro hfc
      have hb4 := hf hfc
      exact mval_ne_63_of_contRunBounded_4 enc tail henc8 (st.shiftBits / 7)
        (contRunBounded_mono hb4 _ _ hcb)
    · have htd := contRunBounded_take_and_drop bound (st.shiftBits / 7) 6 enc hcb
      have hbmi : bmi2BlockStep 6 (packBytesLE (enc ++ tail)) st = byteSteps (enc.take 6) st := by
        rw [packBytesLE_append_of_le enc tail henc8]
        exact bmi2BlockStep_eq_byteSteps (by decide) enc (by omega) st
      rw [hbmi]
      have hst_next := byteSteps_preserves_state hb9 (enc.take 6) st hpt hdiv hst_le htd.1
      have hcb_drop := htd.2 st (by omega)
      have hct_drop : n - (byteSteps (enc.take 6) st).1.length ≤
          countTerminators (enc.drop 6) := by
        rw [byteSteps_length]
        have hsplit : countTerminators enc =
            countTerminators (enc.take 6) + countTerminators (enc.drop 6) := by
          rw [← countTerminators_append, List.take_append_drop]
        omega
      have hlen_drop : (enc.drop 6).length ≤ m := by simp only [List.length_drop]; omega
      exact ih (enc.drop 6) _ _ hlen_drop hct_drop hst_next.1 hst_next.2.1 hst_next.2.2 hcb_drop

/-- Memory-safety and strict shift-width theorem for `UInt64` streams: every 8-byte word load is
strictly inside `leb128EncodeList`, and `shiftBits < 64` holds at every iteration. -/
theorem sfvintBulkLoop_safe64 (xs : List UInt64) (tail : List UInt8) :
    SfvintLoopSafe 64 false xs.length (leb128EncodeList (xs.map UInt64.toNat)) tail ⟨0#64, 0⟩ :=
  sfvintBulkLoop_safe_general (bound := 9) (shiftLimit := 64) (le_refl 9) (by decide) false
    (by simp) xs.length _ tail ⟨0#64, 0⟩
    (by rw [countTerminators_leb128EncodeList, List.length_map])
    (by decide) (by decide) (by decide) (contRunBounded_encodeList64 xs)

/-- Memory-safety, strict shift-width (`shiftBits < 32`), and zero `case 63` theorem for `UInt32`
streams: every 8-byte word load is in bounds, `shiftBits < 32` at every step, and `mval = 63`
never occurs (so every 32-bit varint spans at most two 6-byte blocks). -/
theorem sfvintBulkLoop_safe32 (xs : List UInt32) (tail : List UInt8) :
    SfvintLoopSafe 32 true xs.length (leb128EncodeList (xs.map UInt32.toNat)) tail ⟨0#64, 0⟩ :=
  sfvintBulkLoop_safe_general (bound := 4) (shiftLimit := 32) (by decide) (by decide) true
    (fun _ => le_refl 4) xs.length _ tail ⟨0#64, 0⟩
    (by rw [countTerminators_leb128EncodeList, List.length_map])
    (by decide) (by decide) (by decide) (contRunBounded_encodeList32 xs)

end Papers.arxiv_2403_06898

end
