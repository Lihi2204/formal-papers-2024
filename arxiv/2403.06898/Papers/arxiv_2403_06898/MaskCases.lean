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

public import Papers.arxiv_2403_06898.BulkDecoding

/-!
# Explicit Switch-Case Verification, 3-Block Witness, and 8-Byte Mask Analysis

Verifies all concrete `switch (mval)` specializations and illustrative examples in Section 3.2 of
SFVInt (`arXiv:2403.06898`, `main.tex:423-544`):

- All 6 explicitly printed 6-byte switch cases in Figure 3 (`fig:bulk_decoding`,
  `main.tex:486-525`): `case 0`, `case 15`, `case 32`, `case 45`, `case 62`, and `case 63`.
- A concrete 10-byte `UInt64` witness spanning three consecutive 6-byte blocks (`main.tex:451,
  541`).
- Verification of the 8-byte mask `mval = 0` example (`main.tex:423-435`).
- Formal counterexample and sharp repairs for the 8-byte mask `mval = 63` vs `mval = 95` example
  (`main.tex:437-444, 457-465`).

## Main results

- `bmi2BlockStep_6_case_{0,15,32,45,62,63}`: exact 1-to-1 match with Figure 3's literal hex
  masks, shifts, and state updates.
- `sfvint_three_block_span_witness`: concrete 3-block spanning 64-bit varint decoding witness.
- `mask8_case0_exact`: exact verification of the 8-byte mask `mval = 0` example.
- `mask8_case63_paper_masks_counterexample`, `mask8_case63_exact`, `mask8_case95_exact`,
  `mask8_repairs_nonvacuity_witness`: compiled-source counterexample and sharp repairs.
-/

public section

namespace Papers.arxiv_2403_06898

private theorem payloadMask_eval (start len : ℕ) (h : start + len ≤ 8) (v : BitVec 64)
    (hv : payloadMaskNat start len = v.toNat) :
    payloadMask start len = v := by
  apply BitVec.eq_of_toNat_eq
  rw [payloadMask_toNat h, hv]

private theorem payloadMask_0_1 : payloadMask 0 1 = 0x000000000000007f#64 :=
  payloadMask_eval 0 1 (by decide) _ (by simp)

private theorem payloadMask_1_1 : payloadMask 1 1 = 0x0000000000007f00#64 :=
  payloadMask_eval 1 1 (by decide) _ (by simp)

private theorem payloadMask_2_1 : payloadMask 2 1 = 0x00000000007f0000#64 :=
  payloadMask_eval 2 1 (by decide) _ (by simp)

private theorem payloadMask_3_1 : payloadMask 3 1 = 0x000000007f000000#64 :=
  payloadMask_eval 3 1 (by decide) _ (by simp)

private theorem payloadMask_4_1 : payloadMask 4 1 = 0x0000007f00000000#64 :=
  payloadMask_eval 4 1 (by decide) _ (by simp)

private theorem payloadMask_5_1 : payloadMask 5 1 = 0x00007f0000000000#64 :=
  payloadMask_eval 5 1 (by decide) _ (by simp)

private theorem payloadMask_6_1 : payloadMask 6 1 = 0x007f000000000000#64 :=
  payloadMask_eval 6 1 (by decide) _ (by simp)

private theorem payloadMask_7_1 : payloadMask 7 1 = 0x7f00000000000000#64 :=
  payloadMask_eval 7 1 (by decide) _ (by simp)

private theorem payloadMask_0_2 : payloadMask 0 2 = 0x0000000000007f7f#64 :=
  payloadMask_eval 0 2 (by decide) _ (by simp)

private theorem payloadMask_2_3 : payloadMask 2 3 = 0x0000007f7f7f0000#64 :=
  payloadMask_eval 2 3 (by decide) _ (by simp)

private theorem payloadMask_0_5 : payloadMask 0 5 = 0x0000007f7f7f7f7f#64 :=
  payloadMask_eval 0 5 (by decide) _ (by simp)

private theorem payloadMask_1_5 : payloadMask 1 5 = 0x00007f7f7f7f7f00#64 :=
  payloadMask_eval 1 5 (by decide) _ (by simp)

private theorem payloadMask_0_6 : payloadMask 0 6 = 0x00007f7f7f7f7f7f#64 :=
  payloadMask_eval 0 6 (by decide) _ (by simp)

private theorem payloadMask_6_2 : payloadMask 6 2 = 0x7f7f000000000000#64 :=
  payloadMask_eval 6 2 (by decide) _ (by simp)

private theorem payloadMask_0_7 : payloadMask 0 7 = 0x007f7f7f7f7f7f7f#64 :=
  payloadMask_eval 0 7 (by decide) _ (by simp)

/-! ### Explicit 1-to-1 verification of Figure 3 switch cases (`main.tex:486-525`) -/

/-- Figure 3 `case 0` (`main.tex:486-494`): 6 terminating single-byte segments. -/
theorem bmi2BlockStep_6_case_0 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 0#64) :
    bmi2BlockStep 6 word st =
      ([((pext word 0x000000000000007f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x0000000000007f00#64,
        pext word 0x00000000007f0000#64,
        pext word 0x000000007f000000#64,
        pext word 0x0000007f00000000#64,
        pext word 0x00007f0000000000#64],
       ⟨0#64, 0⟩) := by
  have hm' : pext word (msbMask 6) = 0#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 0#64 6 0 0 =
      ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], (6, 0)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 0#64 hm' _ _ hscan]
  simp [payloadMask_0_1, payloadMask_1_1, payloadMask_2_1, payloadMask_3_1,
    payloadMask_4_1, payloadMask_5_1]

/-- Figure 3 `case 15` (`main.tex:495-499`): 5-byte segment + 1-byte segment. -/
theorem bmi2BlockStep_6_case_15 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 15#64) :
    bmi2BlockStep 6 word st =
      ([((pext word 0x0000007f7f7f7f7f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x00007f0000000000#64],
       ⟨0#64, 0⟩) := by
  have hm' : pext word (msbMask 6) = 15#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 15#64 6 0 0 = ([(0, 5), (5, 1)], (6, 0)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 15#64 hm' _ _ hscan]
  simp [payloadMask_0_5, payloadMask_5_1]

/-- Figure 3 `case 32` (`main.tex:500-508`): 5 single-byte segments + 1-byte carry (`shift = 7`).
-/
theorem bmi2BlockStep_6_case_32 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 32#64) :
    bmi2BlockStep 6 word st =
      ([((pext word 0x000000000000007f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x0000000000007f00#64,
        pext word 0x00000000007f0000#64,
        pext word 0x000000007f000000#64,
        pext word 0x0000007f00000000#64],
       ⟨pext word 0x00007f0000000000#64, 7⟩) := by
  have hm' : pext word (msbMask 6) = 32#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 32#64 6 0 0 =
      ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], (5, 1)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 32#64 hm' _ _ hscan]
  simp [payloadMask_0_1, payloadMask_1_1, payloadMask_2_1, payloadMask_3_1,
    payloadMask_4_1, payloadMask_5_1]

/-- Figure 3 `case 45` (`main.tex:509-514`): 2-byte segment + 3-byte segment + 1-byte carry
(`shift = 7`). -/
theorem bmi2BlockStep_6_case_45 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 45#64) :
    bmi2BlockStep 6 word st =
      ([((pext word 0x0000000000007f7f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x0000007f7f7f0000#64],
       ⟨pext word 0x00007f0000000000#64, 7⟩) := by
  have hm' : pext word (msbMask 6) = 45#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 45#64 6 0 0 = ([(0, 2), (2, 3)], (5, 1)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 45#64 hm' _ _ hscan]
  simp [payloadMask_0_2, payloadMask_2_3, payloadMask_5_1]

/-- Figure 3 `case 62` (`main.tex:515-519`): 1-byte completion + 5-byte carry (`shift = 35`). -/
theorem bmi2BlockStep_6_case_62 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 62#64) :
    bmi2BlockStep 6 word st =
      ([((pext word 0x000000000000007f#64) <<< st.shiftBits) ||| st.ptVal],
       ⟨pext word 0x00007f7f7f7f7f00#64, 35⟩) := by
  have hm' : pext word (msbMask 6) = 62#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 62#64 6 0 0 = ([(0, 1)], (1, 5)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 62#64 hm' _ _ hscan]
  simp [payloadMask_0_1, payloadMask_1_5]

/-- Figure 3 `case 63` (`main.tex:520-523`): 6 continuation bytes mid-varint
(`shift_bits += 42`). -/
theorem bmi2BlockStep_6_case_63 (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x0000808080808080#64 = 63#64) :
    bmi2BlockStep 6 word st =
      ([], ⟨st.ptVal ||| ((pext word 0x00007f7f7f7f7f7f#64) <<< st.shiftBits),
        st.shiftBits + 42⟩) := by
  have hm' : pext word (msbMask 6) = 63#64 := by rwa [msbMask_6]
  have hscan : scanMaskRuns 63#64 6 0 0 = ([], (0, 6)) := by simp
  rw [bmi2BlockStep_of_scan 6 word st 63#64 hm' _ _ hscan]
  simp [payloadMask_0_6]

/-! ### Concrete 3-block spanning `UInt64` witness (`main.tex:451, 541`) -/

private def checkLeb128Encode : ℕ → List UInt8 → Bool
  | _, [] => false
  | v, [b] => decide (v < 128 ∧ UInt8.ofNat v = b)
  | v, b :: bs =>
    decide (128 ≤ v ∧ UInt8.ofNat (128 + v % 128) = b) && checkLeb128Encode (v / 128) bs

private theorem leb128Encode_of_check {v : ℕ} {bs : List UInt8}
    (h : checkLeb128Encode v bs = true) : leb128Encode v = bs := by
  induction bs generalizing v with
  | nil => simp [checkLeb128Encode] at h
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [checkLeb128Encode, decide_eq_true_eq] at h
      rw [leb128Encode_of_lt h.1, h.2]
    | cons b' bs' =>
      simp only [checkLeb128Encode, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [leb128Encode_of_ge h.1.1, h.1.2, ih h.2]

private theorem leb128Encode_u64_max :
    leb128Encode (2 ^ 64 - 1) =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] :=
  leb128Encode_of_check (by decide)

/-- Witness demonstrating a 10-byte `UInt64` varint (`0xffffffffffffffff`) spanning three
consecutive 6-byte blocks (starting at byte 5 of block 1, triggering `case 63` across all 6 bytes
of block 2 with `shiftBits: 7 → 49`, and completing in block 3) decoded faithfully by
`sfvintDecode64`. -/
theorem sfvint_three_block_span_witness :
    let xs : List UInt64 := [1, 2, 3, 4, 5, UInt64.ofNat (2 ^ 64 - 1), 6, 7, 8, 9]
    let buf := leb128EncodeList (xs.map UInt64.toNat)
    pext (packBytesLE buf) 0x0000808080808080#64 = 32#64 ∧
      pext (packBytesLE (buf.drop 6)) 0x0000808080808080#64 = 63#64 ∧
      sfvintDecode64 xs.length buf = (xs, []) := by
  let xs : List UInt64 := [1, 2, 3, 4, 5, UInt64.ofNat (2 ^ 64 - 1), 6, 7, 8, 9]
  have hmax_toNat : (UInt64.ofNat (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by decide
  have hbuf : leb128EncodeList (xs.map UInt64.toNat) =
      [1, 2, 3, 4, 5, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01, 6, 7, 8, 9] := by
    simp only [xs, List.map_cons, List.map_nil, leb128EncodeList_cons, leb128EncodeList_nil,
      hmax_toNat, leb128Encode_u64_max]
    have hsmall : ∀ n < 128, leb128Encode n = [UInt8.ofNat n] := fun _ hn => leb128Encode_of_lt hn
    have h1 : leb128Encode (1 : UInt64).toNat = [1] := hsmall 1 (by decide)
    have h2 : leb128Encode (2 : UInt64).toNat = [2] := hsmall 2 (by decide)
    have h3 : leb128Encode (3 : UInt64).toNat = [3] := hsmall 3 (by decide)
    have h4 : leb128Encode (4 : UInt64).toNat = [4] := hsmall 4 (by decide)
    have h5 : leb128Encode (5 : UInt64).toNat = [5] := hsmall 5 (by decide)
    have h6 : leb128Encode (6 : UInt64).toNat = [6] := hsmall 6 (by decide)
    have h7 : leb128Encode (7 : UInt64).toNat = [7] := hsmall 7 (by decide)
    have h8 : leb128Encode (8 : UInt64).toNat = [8] := hsmall 8 (by decide)
    have h9 : leb128Encode (9 : UInt64).toNat = [9] := hsmall 9 (by decide)
    rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · change pext (packBytesLE (leb128EncodeList (xs.map UInt64.toNat))) 0x0000808080808080#64 =
      32#64
    rw [hbuf, ← msbMask_6]
    apply BitVec.eq_of_toNat_eq
    rw [pext_packBytesLE_msbMask_toNat (by decide)]
    decide
  · change pext (packBytesLE ((leb128EncodeList (xs.map UInt64.toNat)).drop 6))
      0x0000808080808080#64 = 63#64
    rw [hbuf, ← msbMask_6]
    apply BitVec.eq_of_toNat_eq
    rw [pext_packBytesLE_msbMask_toNat (by decide)]
    decide
  · have h := sfvintDecode64_encodeList xs []
    simpa only [List.append_nil] using h

/-! ### 8-Byte Mask Examples and Compiled-Source Discrepancy (`main.tex:423-444, 457-465`) -/

/-- Verification of the 8-byte mask `mval = 0` example (`main.tex:423-435`): `mval = 0` under
`0x8080808080808080` decodes 8 complete single-byte integers via the 8 printed `_pext_u64` masks.
-/
theorem mask8_case0_exact (word : BitVec 64)
    (hm : pext word 0x8080808080808080#64 = 0#64) :
    bmi2BlockStep 8 word ⟨0#64, 0⟩ =
      ([pext word 0x000000000000007f#64,
        pext word 0x0000000000007f00#64,
        pext word 0x00000000007f0000#64,
        pext word 0x000000007f000000#64,
        pext word 0x0000007f00000000#64,
        pext word 0x00007f0000000000#64,
        pext word 0x007f000000000000#64,
        pext word 0x7f00000000000000#64],
       ⟨0#64, 0⟩) := by
  have hm' : pext word (msbMask 8) = 0#64 := by rwa [msbMask_8]
  have hscan : scanMaskRuns 0#64 8 0 0 =
      ([(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)], (8, 0)) := by simp
  rw [bmi2BlockStep_of_scan 8 word ⟨0#64, 0⟩ 0#64 hm' _ _ hscan]
  simp [payloadMask_0_1, payloadMask_1_1, payloadMask_2_1, payloadMask_3_1,
    payloadMask_4_1, payloadMask_5_1, payloadMask_6_1, payloadMask_7_1]

/-- **Formalization Note Counterexample (`main.tex:437-444, 457-465`)**:
The source paper states that under the 8-byte mask `0x8080808080808080`, a masked result of `63`
indicates two integers spanning 6 bytes and 2 bytes extracted by `0x00007f7f7f7f7f7f` and
`0x7f7f000000000000`. In fact, `63 = 0b00111111` has 6 continuation bits followed by 2
terminating bits (bytes 6 and 7), representing a **7-byte** integer followed by a **1-byte**
integer. On the concrete 8-byte LEB128 buffer encoding `[2^42, 0]`, `_pext_u64(word,
0x8080808080808080) = 63`, yet the printed masks yield `(0, 1) ≠ (2^42, 0)`. -/
theorem mask8_case63_paper_masks_counterexample :
    ∃ (v₁ v₂ : UInt64),
      let bs := leb128Encode64 v₁ ++ leb128Encode64 v₂
      bs.length = 8 ∧
      pext (packBytesLE bs) 0x8080808080808080#64 = 63#64 ∧
      (pext (packBytesLE bs) 0x00007f7f7f7f7f7f#64 ≠ v₁.toBitVec ∧
       pext (packBytesLE bs) 0x7f7f000000000000#64 ≠ v₂.toBitVec) := by
  refine ⟨UInt64.ofNat (2 ^ 42), 0, ?_⟩
  have henc1 : leb128Encode64 (UInt64.ofNat (2 ^ 42)) =
      [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01] := by
    rw [leb128Encode64_eq]
    exact leb128Encode_of_check (by decide)
  have henc2 : leb128Encode64 0 = [0x00] := by
    rw [leb128Encode64_eq]
    exact leb128Encode_of_check (by decide)
  have hbs : leb128Encode64 (UInt64.ofNat (2 ^ 42)) ++ leb128Encode64 0 =
      [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01, 0x00] := by
    rw [henc1, henc2]; rfl
  dsimp only
  rw [hbs]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rw [← msbMask_8]
    apply BitVec.eq_of_toNat_eq
    rw [pext_packBytesLE_msbMask_toNat (by decide)]
    decide
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [← payloadMask_0_6, pext_packBytesLE_payloadMask (by decide)] at hnat
    exact absurd hnat (by decide)
  · intro heq
    have hnat := congrArg BitVec.toNat heq
    rw [← payloadMask_6_2, pext_packBytesLE_payloadMask (by decide)] at hnat
    exact absurd hnat (by decide)

/-- **Sharp Repair A (`main.tex:437-444, 457-465`)**: Under the 8-byte mask `0x8080808080808080`,
`mval = 63` (`0b00111111`) represents a 7-byte + 1-byte varint pair, faithfully extracted (with
optional cross-boundary carry `st`) by masks `0x007f7f7f7f7f7f7f` and `0x7f00000000000000`. -/
theorem mask8_case63_exact (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x8080808080808080#64 = 63#64) :
    bmi2BlockStep 8 word st =
      ([((pext word 0x007f7f7f7f7f7f7f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x7f00000000000000#64],
       ⟨0#64, 0⟩) := by
  have hm' : pext word (msbMask 8) = 63#64 := by rwa [msbMask_8]
  have hscan : scanMaskRuns 63#64 8 0 0 = ([(0, 7), (7, 1)], (8, 0)) := by simp
  rw [bmi2BlockStep_of_scan 8 word st 63#64 hm' _ _ hscan]
  simp [payloadMask_0_7, payloadMask_7_1]

/-- **Sharp Repair B (`main.tex:437-444, 457-465`)**: A 6-byte + 2-byte varint pair under the
8-byte mask `0x8080808080808080` produces `mval = 95` (`0b01011111`, not `63`), for which the
printed masks `0x00007f7f7f7f7f7f` and `0x7f7f000000000000` (with optional cross-boundary carry
`st`) are exact. -/
theorem mask8_case95_exact (word : BitVec 64) (st : CarryState)
    (hm : pext word 0x8080808080808080#64 = 95#64) :
    bmi2BlockStep 8 word st =
      ([((pext word 0x00007f7f7f7f7f7f#64) <<< st.shiftBits) ||| st.ptVal,
        pext word 0x7f7f000000000000#64],
       ⟨0#64, 0⟩) := by
  have hm' : pext word (msbMask 8) = 95#64 := by rwa [msbMask_8]
  have hscan : scanMaskRuns 95#64 8 0 0 = ([(0, 6), (6, 2)], (8, 0)) := by simp
  rw [bmi2BlockStep_of_scan 8 word st 95#64 hm' _ _ hscan]
  simp [payloadMask_0_6, payloadMask_6_2]

/-- Non-vacuity witness confirming both `mask8_case63_exact` and `mask8_case95_exact` on concrete
non-degenerate 64-bit LEB128 pairs. -/
theorem mask8_repairs_nonvacuity_witness :
    let bs71 := leb128Encode64 (UInt64.ofNat (2 ^ 42 + 12345)) ++ leb128Encode64 77
    let bs62 := leb128Encode64 (UInt64.ofNat (2 ^ 35 + 6789)) ++ leb128Encode64 300
    (pext (packBytesLE bs71) 0x8080808080808080#64 = 63#64 ∧
      (bmi2BlockStep 8 (packBytesLE bs71) ⟨0#64, 0⟩).1 =
        [(UInt64.ofNat (2 ^ 42 + 12345)).toBitVec, (77 : UInt64).toBitVec]) ∧
    (pext (packBytesLE bs62) 0x8080808080808080#64 = 95#64 ∧
      (bmi2BlockStep 8 (packBytesLE bs62) ⟨0#64, 0⟩).1 =
        [(UInt64.ofNat (2 ^ 35 + 6789)).toBitVec, (300 : UInt64).toBitVec]) := by
  have h71 : leb128Encode64 (UInt64.ofNat (2 ^ 42 + 12345)) ++ leb128Encode64 77 =
      [0xb9, 0xe0, 0x80, 0x80, 0x80, 0x80, 0x01, 0x4d] := by
    rw [leb128Encode64_eq, leb128Encode64_eq,
      leb128Encode_of_check (v := (UInt64.ofNat (2 ^ 42 + 12345)).toNat)
        (bs := [0xb9, 0xe0, 0x80, 0x80, 0x80, 0x80, 0x01]) (by decide),
      leb128Encode_of_check (v := (77 : UInt64).toNat) (bs := [0x4d]) (by decide)]
    rfl
  have h62 : leb128Encode64 (UInt64.ofNat (2 ^ 35 + 6789)) ++ leb128Encode64 300 =
      [0x85, 0xb5, 0x80, 0x80, 0x80, 0x01, 0xac, 0x02] := by
    rw [leb128Encode64_eq, leb128Encode64_eq,
      leb128Encode_of_check (v := (UInt64.ofNat (2 ^ 35 + 6789)).toNat)
        (bs := [0x85, 0xb5, 0x80, 0x80, 0x80, 0x01]) (by decide),
      leb128Encode_of_check (v := (300 : UInt64).toNat) (bs := [0xac, 0x02]) (by decide)]
    rfl
  dsimp only
  rw [h71, h62]
  have hm63 : pext (packBytesLE [0xb9, 0xe0, 0x80, 0x80, 0x80, 0x80, 0x01, 0x4d])
      0x8080808080808080#64 = 63#64 := by
    rw [← msbMask_8]
    apply BitVec.eq_of_toNat_eq
    rw [pext_packBytesLE_msbMask_toNat (by decide)]
    decide
  have hm95 : pext (packBytesLE [0x85, 0xb5, 0x80, 0x80, 0x80, 0x01, 0xac, 0x02])
      0x8080808080808080#64 = 95#64 := by
    rw [← msbMask_8]
    apply BitVec.eq_of_toNat_eq
    rw [pext_packBytesLE_msbMask_toNat (by decide)]
    decide
  refine ⟨⟨hm63, ?_⟩, ⟨hm95, ?_⟩⟩
  · rw [mask8_case63_exact _ _ hm63]
    simp only [List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.shiftLeft_zero, BitVec.or_zero]
      rw [← payloadMask_0_7, pext_packBytesLE_payloadMask (by decide)]
      decide
    · apply BitVec.eq_of_toNat_eq
      rw [← payloadMask_7_1, pext_packBytesLE_payloadMask (by decide)]
      decide
  · rw [mask8_case95_exact _ _ hm95]
    simp only [List.cons.injEq, and_true]
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.shiftLeft_zero, BitVec.or_zero]
      rw [← payloadMask_0_6, pext_packBytesLE_payloadMask (by decide)]
      decide
    · apply BitVec.eq_of_toNat_eq
      rw [← payloadMask_6_2, pext_packBytesLE_payloadMask (by decide)]
      decide

end Papers.arxiv_2403_06898

end
