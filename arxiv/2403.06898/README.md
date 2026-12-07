# SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit Manipulation Instructions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the bit-manipulation primitives, basic Little Endian Base-128 (LEB128) operations, and BMI2-enhanced bulk varint decoding algorithm presented in *SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit Manipulation Instructions* (`arXiv:2403.06898`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *SFVInt: Simple, Fast and Generic Variable-Length Integer Decoding using Bit Manipulation Instructions*
- **Author(s)**: Gang Liao, Ye Liu, Yonghua Ding, Le Cai, Jianjun Chen
- **Copyright**: Copyright © 2024 Gang Liao, Ye Liu, Yonghua Ding, Le Cai, Jianjun Chen (compiled source retains template `\copyrightyear{2018}`)
- **Source**: https://arxiv.org/abs/2403.06898 (`arXiv:2403.06898`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all algorithmic constructions and mathematical correctness properties in Sections 2–3 of `arXiv:2403.06898`:

- **Section 2.2 (BMI2 `PEXT` / `PDEP`)**: width-polymorphic `BitVec w` semantics for Parallel Bit Extract (`PEXT`), Parallel Bit Deposit (`PDEP`), and hardware population count (`POPCNT`, proved equal to core Lean `BitVec.cpop`), together with their complementarity laws, bit-rank specifications, and little-endian 64-bit byte-packing identities.
- **Section 3.1 (Basic Varint Operations)**: LEB128 encoding (`leb128Encode`), basic 32-bit (`max_shift = 28`) and 64-bit (`max_shift = 63`) decoding with round-trip and unique-decodability theorems, 64-bit SIMD `POPCNT` varint skipping (`leb128Skip`) with equivalence and buffer-bounds safety, and `LZCNT`+LUT byte-size computation (`kLUT32` and `kLUT64` indexed by core Lean `BitVec.clz (val ||| 1)`).
- **Section 3.2 (BMI2-Enhanced Bulk Varint Decoding)**: the pure `_pext_u64` bulk dispatcher (`bmi2BlockStep`) proved equivalent to byte-by-byte decoding across all `2^L` bitmask patterns for every mask width `L ≤ 8` (including all 64 cases of the 6-byte production mask `0x0000808080808080`), 1-to-1 verification of all six explicitly printed cases in Figure 3 (`case 0, 15, 32, 45, 62, 63`), end-to-end 32-bit and 64-bit round-trip correctness and equivalence to basic decoding, 8-byte load memory safety, strict shift-width bounds (`shiftBits < 64` for `UInt64`; `shiftBits < 32` and absence of `case 63` for `UInt32`), a concrete 3-block spanning `UInt64` witness, and the 8-byte mask examples (`mval = 0`, `mval = 63`, `mval = 95`).

Empirical runtime benchmarks on AWS EC2 Intel/AMD instances (Section 4) and related-work discussions (Section 5) are outside the scope of formal mathematical verification.

## Module Structure

- `Papers/arxiv_2403_06898/BitManipulation.lean` — BMI2 `pext`, `pdep`, `popcount` (bridged to `BitVec.cpop`), `packBytesLE`, `msbMask`, `payloadMask`, and byte-packed extraction lemmas.
- `Papers/arxiv_2403_06898/BasicVarint.lean` — Section 3.1 algorithms: LEB128 encoding, 32/64-bit basic decoding, `POPCNT` skipping, and `kLUT32`/`kLUT64` sizing via `BitVec.clz`.
- `Papers/arxiv_2403_06898/BulkDecoding.lean` — Section 3.2 cross-boundary `CarryState`, pure `PEXT` block dispatcher `bmi2BlockStep`, full 6-byte-stride bulk loop `sfvintBulkLoop` + fallback (`sfvintDecode64`, `sfvintDecode32`), end-to-end correctness, and memory/shift-width safety.
- `Papers/arxiv_2403_06898/MaskCases.lean` — explicit Figure 3 switch-case verification (`case 0, 15, 32, 45, 62, 63`), 3-block spanning witness, 8-byte mask `mval = 0` verification, and the compiled-source `mval = 63` vs `95` counterexample and sharp repairs.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2403_06898`) |
| :--- | :--- |
| §2.2 `PDEP`/`PEXT` complementarity (`main.tex:286-312`) | `pext`, `pdep`, `pdep_pext`, `pext_pdep`, `getLsbD_pext_rank`, `getLsbD_pdep_of_mask_true`, `getLsbD_pdep_of_mask_false` |
| §3.1 LEB128 Encoding (`main.tex:324-331, 354`) | `leb128Encode`, `leb128Encode32`, `leb128Encode64`, `leb128EncodeList`, `leb128Encode_length_le_iff`, `leb128Encode32_length_le_five`, `leb128Encode32_max_length`, `leb128Encode64_length_le_ten`, `leb128Encode64_max_length`, `leb128Encode_injective`, `leb128EncodeList_injective` |
| §3.1 LEB128 Basic Decoding (`main.tex:342-350`) | `leb128DecodeLoop`, `leb128DecodeBasic32`, `leb128DecodeBasic64`, `leb128DecodeBasic32_encode`, `leb128DecodeBasic64_encode`, `leb128DecodeBasicList32_encode`, `leb128DecodeBasicList64_encode` |
| §3.1 LEB128 Skipping (`main.tex:361-372`) | `popcount_eq_toNat_cpop`, `popcount_not_and_msbMask8`, `leb128Skip`, `leb128Skip_eq_fallback`, `leb128Skip_encodeList`, `leb128Skip_inBounds` |
| §3.1 LEB128 Sizing (`main.tex:384-403`) | `kLUT32`, `kLUT64`, `leb128Size32`, `leb128Size64`, `leb128TotalSize32`, `leb128TotalSize64`, `leb128Size32_eq_encode_length`, `leb128Size64_eq_encode_length`, `leb128TotalSize32_eq_encodeList_length`, `leb128TotalSize64_eq_encodeList_length` |
| §3.2 Mask Configuration (`main.tex:416-423`) | `msbMask`, `msbMask_6`, `msbMask_7`, `msbMask_8`, `pext_packBytesLE_msbMask_lt`, `getLsbD_pext_packBytesLE_msbMask`, `pext_packBytesLE_payloadMask` |
| §3.2 8-byte mask `mval = 0` (`main.tex:423-435`) | `mask8_case0_exact` |
| §3.2 8-byte mask `mval = 63` example (`main.tex:437-444, 457-465`) | `mask8_case63_paper_masks_counterexample`, `mask8_case63_exact`, `mask8_case95_exact`, `mask8_repairs_nonvacuity_witness` |
| §3.2 Figure 3 switch cases (`main.tex:486-525`) | `bmi2BlockStep_6_case_0`, `bmi2BlockStep_6_case_15`, `bmi2BlockStep_6_case_32`, `bmi2BlockStep_6_case_45`, `bmi2BlockStep_6_case_62`, `bmi2BlockStep_6_case_63` |
| §3.2 Bulk Varint Decoding (`main.tex:451-544`) | `CarryState`, `bmi2BlockStep`, `bmi2BlockStep_eq_byteSteps`, `bmi2BlockStep_length_eq`, `sfvintBulkLoop`, `sfvintDecode64`, `sfvintDecode32`, `sfvintDecode64_encodeList`, `sfvintDecode32_encodeList`, `sfvintDecode64_eq_basic`, `sfvintDecode32_eq_basic`, `sfvintBulkLoop_safe64`, `sfvintBulkLoop_safe32`, `sfvint_three_block_span_witness` |

## Formalization Notes

- **8-byte mask illustrative example (`main.tex:437-444, 457-465`, `arXiv:2403.06898`)**: In Section 3.2, the paper writes that under the 8-byte continuation-bit mask `0x8080808080808080`, a masked result of `63` indicates two integers spanning 6 bytes and 2 bytes respectively, extracted via `_pext_u64(word, 0x00007f7f7f7f7f7f)` and `_pext_u64(word, 0x7f7f000000000000)`. Under little-endian LEB128 byte ordering (the same ordering used throughout Figure 3), bit `i` of `_pext_u64(word, 0x8080808080808080)` is the MSB of byte `i`. Consequently, `mval = 63 = 0b00111111` means bytes 0–5 are continuation bytes (`MSB = 1`) and bytes 6 and 7 are terminating bytes (`MSB = 0`), corresponding to a **7-byte** integer followed by a **1-byte** integer. Conversely, a 6-byte integer (bytes 0–4 continuation, byte 5 terminating) followed by a 2-byte integer (byte 6 continuation, byte 7 terminating) has bitmask `0b01011111 = 95`.
  - **Counterexample**: `Papers.arxiv_2403_06898.mask8_case63_paper_masks_counterexample` proves under standard Lean axioms that for `v₁ = 2^42` (7-byte encoding) and `v₂ = 0` (1-byte encoding), `_pext_u64(word, 0x8080808080808080) = 63`, whereas the printed masks `0x00007f7f7f7f7f7f` and `0x7f7f000000000000` fail to recover either `v₁` or `v₂`.
  - **Repairs**: `Papers.arxiv_2403_06898.mask8_case63_exact` proves that `mval = 63` is decoded faithfully by masks `0x007f7f7f7f7f7f7f` (7 bytes) and `0x7f00000000000000` (1 byte), and `Papers.arxiv_2403_06898.mask8_case95_exact` proves that the paper's printed masks `0x00007f7f7f7f7f7f` and `0x7f7f000000000000` (both standalone and with cross-boundary carry `(cu_val << shift_bits) | pt_val`) are exact for `mval = 95`. Both cases are jointly inhabited on concrete 64-bit inputs in `Papers.arxiv_2403_06898.mask8_repairs_nonvacuity_witness`.
  - **Unaffected production algorithm**: The 6-byte bulk decoding algorithm in Figure 3 (`fig:bulk_decoding`, `main.tex:475-526`) uses the exact little-endian mask encoding consistently; all six printed cases (`case 0, 15, 32, 45, 62, 63`) and the full 64-case bulk decoder are proved exact without modification.
