# Fast Low Level Disk Encryption Using FPGAs (`arXiv:2408.14113`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, algebraic identities,
arithmetic complexity bounds, almost-XOR-universal (`Δ`-universal) hash bounds, and inverse-free
tweakable enciphering scheme (TES) bijectivity properties from *Fast Low Level Disk Encryption
Using FPGAs* (`arXiv:2408.14113`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Fast Low Level Disk Encryption Using FPGAs*
- **Author(s)**: Debrup Chakraborty, Sebati Ghosh, Cuauhtemoc Mancillas-Lopez, Palash Sarkar
- **Copyright**: Copyright © 2024 Debrup Chakraborty, Sebati Ghosh, Cuauhtemoc Mancillas-Lopez, Palash Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.14113 (`arXiv:2408.14113v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic identities, arithmetic operation
counts, `Δ`-universality bounds, finite-field irreducibility, and inverse-free encryption/decryption
bijectivity claims appearing in `main.tex` (`arXiv:2408.14113`).
The hardware synthesis and place-and-route metrics (Virtex 5 and Virtex 7 slice/LUT utilization,
clock frequency, and throughput tables in Sections 3–5) are empirical FPGA engineering measurements
outside formal theorem proving.

## Modules & Source Mapping

All declarations live in `namespace Papers.arxiv_2408_14113` and are re-exported by
`Papers/arxiv_2408_14113.lean`.

| Module | Source (`main.tex`) | Formalized Definitions & Main Theorems |
| :--- | :--- | :--- |
| `Papers.arxiv_2408_14113.Prelims` | §2 (lines 194–236, 396–400) | `binN` (bridged to `Cslib.BitString.equivFin`), `parseN` (`parseN_length_fst`, `parseN_length_snd`, `parseN_append`, `parseN_concat`), `bitStringEquivAdjoinRoot` (`bitStringEquivAdjoinRoot_zero`, `bitStringEquivAdjoinRoot_binN_one`, `card_adjoinRoot_zmod_two`, `adjoinRootEquivGaloisField`), `fieldDouble` (`fieldDouble_iterate`), `fastFieldPoly128` (`α¹²⁸ + α⁷ + α² + α + 1`), `irreducible_fastFieldPoly128`, `isField_adjoinRoot_fastFieldPoly128` |
| `Papers.arxiv_2408_14113.Horner` | §2.1 (lines 240–250, 265–268), Eq. `eq:flPoly`–`eq:flPoly1` (lines 375–379), §3 (lines 507–521, 599–601) | `horner` (`horner_eq_sum`, bridged to `Cslib.Probability.{coeffPolyHash, polyHash, xpolyHash}`), `PolyCircuit`, `hornerCircuit` (`eval_hornerCircuit`, `mulCount_hornerCircuit` = `m - 1`, `maxSqDepth_hornerCircuit` = `0`), `decimate`, `horner_decimated` (`horner_decimated_four`, `horner_decimated_eight`), `fastHornerHash`, `fastHornerHash'`, `isDeltaUniversalHash_fastHornerHash`, `isDeltaUniversalHash_fastHornerHash'` |
| `Papers.arxiv_2408_14113.BRW` | §2.1 (lines 252–268), Eq. `eqn-Fx-brw`–`eqn-Fx-brw1` (lines 380–384), §3 (lines 463–466, 575) | `brw` (`brw_split`), `brwCircuit` (`eval_brwCircuit`, `mulCount_brwCircuit` = `⌊m/2⌋`, `maxSqDepth_brwCircuit` = `⌊lg m⌋` for `m ≥ 3`, `brwCircuit_255_counts`: `127` mults and `7` squarings vs `254` Horner mults), `brwPoly` (`brwPoly_monic_and_natDegree`, `brwPoly_sub_ne_zero_and_natDegree_le`), `fastBrwHash`, `fastBrwHash'`, `isDeltaUniversalHash_fastBrwHash`, `isDeltaUniversalHash_fastBrwHash'` |
| `Papers.arxiv_2408_14113.FAST` | §2.1 Eq. `eqn-Ctr` (lines 218–224), Eq. `eqn-H-Hprime` (lines 277–286), Tables 1–2 (lines 288–384), §3 (lines 460–466) | `FastMessage`, `fastCtrBit` (via `Cslib.Crypto.ctrEncryptBlocks`), `fastCtr` (`fastCtr_involutive`, `fastCtr_map_bitStringEquiv`), `fastFeistel` (via `Cslib.Crypto.LubyRackoff.feistelNetwork`, `fastFeistel_apply`, `fastFeistel_symm_apply`), `layerH`/`layerG`/`layerG'`/`layerH'`, `fastEncrypt`, `fastDecrypt`, `fastEquiv` (`fastDecrypt_fastEncrypt`, `fastEncrypt_fastDecrypt`), `fastHornerEncrypt`/`Decrypt`, `fastBrwEncrypt`/`Decrypt`, `fast_sector_gf128_nonvacuity` (`m = 256` on `GF(2¹²⁸)`) |
| `Papers.arxiv_2408_14113.AEZ` | §2.2 Eq. `eqn-mask` (lines 400–451), §4 (lines 613, 628–644) | `aezMask` (`aezMask_two_mul`, `aezMask_two_mul_add_one`, `aezMask_two_pow`, `aezMask_eq_sum_bits`, `aezMask_86`, `aezMask_xor`, `aezMask_one_eq_bitStringEquiv`, `aezMask_injective_on_adjoinRoot`), `AEZState`, `aezTweakE` (`aezTweakE_i_masks`), `aezCore`, `aezEncrypt`, `aezDecrypt`, `aezEquiv` (`aezCore_layer1_pair_eq_feistel`, `aezCore_involution`, `aezDecrypt_aezEncrypt`, `aezEncrypt_aezDecrypt`), `aez_sector_gf128_nonvacuity` (`𝔪 = 127`, `m = 256` on `GF(2¹²⁸)`) |

## Upstream Library Reuse

- `Cslib.BitString`, `Cslib.BitString.equivFin`, `Cslib.BitString.card` (`Cslib.Foundations.Data.BitString`, `CslibFrontier.Foundations.Data.BitString.{Basic,Binary}`)
- `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.IsDeltaUniversalHash`, `Cslib.Probability.{coeffPolyHash, polyHash, xpolyHash}`, `Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash` (`Cslib.Probability.PMF`, `CslibFrontier.Probability.HashFamily{,.Polynomial}`)
- `Cslib.Crypto.ctrEncryptBlocks`, `Cslib.Crypto.length_ctrEncryptBlocks`, `Cslib.Crypto.ctrDecryptBlocks_ctrEncryptBlocks` (`CslibFrontier.Crypto.Primitives.BlockCipher.Modes`)
- `Cslib.Crypto.LubyRackoff.feistelNetwork`, `Cslib.Crypto.LubyRackoff.feistelRound`, `Cslib.Crypto.LubyRackoff.feistelRoundEquiv` (`CslibFrontier.Crypto.Protocols.Cipher.LubyRackoff`)
- `AdjoinRoot`, `GaloisField`, `Polynomial`, `ZMod` (`Mathlib`)
