module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew D. Laws, Jocelyn Bliven, Kit
   Conklin, Elyes Laalai, Samuel McCauley, Zach S. Sturdevant, "SPIDER: Improved Succinct Rank
   and Select Performance", arXiv:2405.05214, https://arxiv.org/abs/2405.05214, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2024.22. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_05214.CacheLine
public import Papers.arxiv_2405_05214.RankSelect

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SPIDER Rank Data Structure

This module formalizes Section 2.1 (`sec:spider_rank`) and the rank space calculation of Section
2.2 (`main.tex:329-375, 517-518`) of Laws et al., *SPIDER: Improved Succinct Rank and Select
Performance* (`arXiv:2405.05214`).

## Main definitions

* `Papers.arxiv_2405_05214.spiderBasicBlockBits`, `spiderLocalRankBits`, `spiderOrigBlockBits`,
  `spiderBlocksPerSuperblock`, `spiderSuperblockBits`: the structural SPIDER constants (`512`,
  `16`, `496`, `128`, `63488`).
* `Papers.arxiv_2405_05214.SpiderBasicBlock`: a 512-bit interleaved basic block carrying a
  16-bit local rank header and a 496-bit original-block payload.
* `Papers.arxiv_2405_05214.SpiderRankIndex`: the SPIDER rank data structure consisting solely
  of the 64-bit superblock rank array and the modified bit vector of interleaved basic blocks.
* `Papers.arxiv_2405_05214.spiderRankQuery`: rank query via superblock lookup, 16-bit local
  rank extraction, and masked 8-word 64-bit `popcount`.

## Main results

* `Papers.arxiv_2405_05214.spiderLocalRank_lt_two_pow_sixteen`: every local rank is at most
  `62992 < 2 ^ 16`, so it fits losslessly in 16 bits.
* `Papers.arxiv_2405_05214.spiderRecoverBit_eq`: lossless recovery of `V` from the modified bit
  vector (`main.tex:352`).
* `Papers.arxiv_2405_05214.spiderRankArray_add_localRank_eq_rankBefore`: `r₁ + r₂` equals the
  number of `1`-bits strictly before basic block `b₂` (`main.tex:364`).
* `Papers.arxiv_2405_05214.div_origBlock_shiftRight_seven`: `(i / 496) >>> 7 = i / 63488`.
* `Papers.arxiv_2405_05214.spider_len_eq`: `(128 * numSuperblocks) * 496 = 63488 * numSuperblocks`
  reindexing identity for aligning `BitString` superblocks and 496-bit original blocks.
* `Papers.arxiv_2405_05214.spiderRankQuery_eq_rank`: end-to-end correctness of `spiderRankQuery`.
* `Papers.arxiv_2405_05214.spiderRankOverhead_eq`: exact `33 / 992 < 3.33%` extra space bound.
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib

/-! ### 1. SPIDER Structural Constants (`main.tex:337-374`) -/

/-- Size of a SPIDER basic block in bits (one cache line, `512` bits, `main.tex:345`). -/
@[expose] def spiderBasicBlockBits : ℕ := 512

/-- Width of the local rank prefix stored in each SPIDER basic block (`16` bits, `main.tex:349`). -/
@[expose] def spiderLocalRankBits : ℕ := 16

/-- Size of an original block of `V` inside each SPIDER basic block (`496` bits, `main.tex:343`). -/
@[expose] def spiderOrigBlockBits : ℕ := 496

/-- Number of original blocks per SPIDER superblock (`128 = 2 ^ 7`, `main.tex:344, 374`). -/
@[expose] def spiderBlocksPerSuperblock : ℕ := 128

/-- Size of a SPIDER superblock in bits (`128 * 496 = 63488`, `main.tex:337`). -/
@[expose] def spiderSuperblockBits : ℕ := 63488

/-- The 16-bit local rank and 496-bit original block fill a 512-bit cache line (`main.tex:371`). -/
theorem spiderLocalRankBits_add_origBlockBits :
    spiderLocalRankBits + spiderOrigBlockBits = spiderBasicBlockBits := by
  decide

/-- Each superblock holds `128` original blocks of `496` bits (`main.tex:344`). -/
theorem spiderOrigBlockBits_mul_blocksPerSuperblock :
    spiderOrigBlockBits * spiderBlocksPerSuperblock = spiderSuperblockBits := by
  decide

/-- Dividing by `496` and shifting right by `7` yields division by `63488`
(corrected shift direction for `main.tex:374`). -/
theorem div_origBlock_shiftRight_seven (i : ℕ) :
    (i / spiderOrigBlockBits) >>> 7 = i / spiderSuperblockBits := by
  rw [Nat.shiftRight_eq_div_pow]
  change (i / 496) / 128 = i / 63488
  rw [Nat.div_div_eq_div_mul]

/-- Dividing `496 * b₂` by `63488` equals `b₂ / 128` (`main.tex:348`). -/
theorem mul_origBlock_div_superblock (b₂ : ℕ) :
    496 * b₂ / 63488 = b₂ / 128 := by
  have h : (63488 : ℕ) = 496 * 128 := by norm_num
  rw [h, Nat.mul_div_mul_left _ _ (by omega : 0 < 496)]

/-- Length factorization for SPIDER: `(128 * m) * 496 = 63488 * m`. -/
theorem spider_len_eq (numSuperblocks : ℕ) :
    (128 * numSuperblocks) * 496 = 63488 * numSuperblocks := by
  omega

/-- Within a 512-bit SPIDER basic block, the 64-bit word index of payload bit `i % 496`
is `(16 + i % 496) / 64 < 8` (corrected word count for `main.tex:367`). -/
theorem spiderWordIndex_lt_eight (i : ℕ) : (16 + i % 496) / 64 < 8 := by
  have hmod : i % 496 < 496 := Nat.mod_lt i (by omega)
  omega

/-! ### 2. Interleaved 512-Bit Basic Blocks (`main.tex:345-352, 367, 514`) -/

/-- A 512-bit SPIDER basic block storing a 16-bit local rank header in bits `0..15` followed by
a 496-bit original-block payload in bits `16..511` (`main.tex:349`). -/
@[ext] structure SpiderBasicBlock where
  /-- The 512-bit interleaved cache-line contents. -/
  bits : BitString 512

/-- Construct a 512-bit `SpiderBasicBlock` by prepending a 16-bit local rank to a 496-bit
original block (`main.tex:349`). -/
def SpiderBasicBlock.mkBlock (localRank : Fin (2 ^ 16)) (payload : BitString 496) :
    SpiderBasicBlock where
  bits := Fin.append ((BitString.equivFin 16).symm localRank) payload

/-- The 16-bit local rank header of a SPIDER basic block. -/
def SpiderBasicBlock.headerBits (B : SpiderBasicBlock) : BitString 16 :=
  BitString.fstBits (a := 16) (b := 496) B.bits

/-- The decoded 16-bit local rank integer (`< 2 ^ 16`) stored at the start of a basic block
(`main.tex:349, 364`). -/
def SpiderBasicBlock.localRank (B : SpiderBasicBlock) : ℕ :=
  (BitString.equivFin 16 B.headerBits).val

/-- The 496-bit original-block payload stored after the 16-bit header (`main.tex:349`). -/
def SpiderBasicBlock.payload (B : SpiderBasicBlock) : BitString 496 :=
  BitString.sndBits (a := 16) (b := 496) B.bits

/-- The 512-bit cache line obtained by masking out the first 16 local-rank bits of word 0
(`main.tex:367, 514`). -/
def SpiderBasicBlock.maskedCacheLine (B : SpiderBasicBlock) : BitString 512 :=
  Fin.append (fun _ : Fin 16 ↦ false) B.payload

/-- Decoding the 16-bit local rank of `mkBlock r p` recovers `r` losslessly. -/
@[simp] theorem SpiderBasicBlock.localRank_mkBlock (r : Fin (2 ^ 16)) (p : BitString 496) :
    (SpiderBasicBlock.mkBlock r p).localRank = r.val := by
  unfold SpiderBasicBlock.localRank SpiderBasicBlock.headerBits SpiderBasicBlock.mkBlock
  dsimp only
  rw [BitString.fstBits_append, Equiv.apply_symm_apply]

/-- Extracting the 496-bit payload of `mkBlock r p` recovers `p` losslessly. -/
@[simp] theorem SpiderBasicBlock.payload_mkBlock (r : Fin (2 ^ 16)) (p : BitString 496) :
    (SpiderBasicBlock.mkBlock r p).payload = p := by
  unfold SpiderBasicBlock.payload SpiderBasicBlock.mkBlock
  dsimp only
  exact BitString.sndBits_append _ _

/-- Every decoded `localRank` fits in 16 bits (`< 2 ^ 16`). -/
theorem SpiderBasicBlock.localRank_lt (B : SpiderBasicBlock) : B.localRank < 2 ^ 16 :=
  (BitString.equivFin 16 B.headerBits).isLt

/-- Generic helper: prepending `a` zero bits to `p : BitString b` shifts exclusive ranks by `a`. -/
private theorem rankBefore_append_false {a b : ℕ} (p : BitString b) (k : ℕ) :
    rankBefore (Fin.append (fun _ : Fin a ↦ false) p) (a + k) = rankBefore p k := by
  rw [rankBefore_eq_card_filter, rankBefore_eq_card_filter]
  let emb : Fin b ↪ Fin (a + b) :=
    ⟨Fin.natAdd a, fun x y h ↦ by
      apply Fin.ext
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd] at hv
      omega⟩
  have hmap :
      (Finset.univ.filter fun t : Fin (a + b) ↦
        (t : ℕ) < a + k ∧ (Fin.append (fun _ : Fin a ↦ false) p) t = true) =
      (Finset.univ.filter fun r : Fin b ↦ (r : ℕ) < k ∧ p r = true).map emb := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    constructor
    · rintro ⟨hlt, hbit⟩
      by_cases hta : t.val < a
      · have hcast : t = Fin.castAdd b ⟨t.val, hta⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left] at hbit
        cases hbit
      · have hrem : t.val - a < b := by omega
        refine ⟨⟨t.val - a, hrem⟩, ?_, ?_⟩
        · refine ⟨show t.val - a < k by omega, ?_⟩
          have hnat : t = Fin.natAdd a ⟨t.val - a, hrem⟩ := by
            apply Fin.ext
            simp only [Fin.val_natAdd]
            omega
          rw [hnat, Fin.append_right] at hbit
          exact hbit
        · apply Fin.ext
          change a + (t.val - a) = t.val
          omega
    · rintro ⟨r, ⟨hr, hpr⟩, rfl⟩
      change (Fin.natAdd a r).val < a + k ∧
        (Fin.append (fun _ : Fin a ↦ false) p) (Fin.natAdd a r) = true
      rw [Fin.val_natAdd, Fin.append_right]
      exact ⟨by omega, hpr⟩
  rw [hmap, Finset.card_map]

/-- Generic helper: prepending `a` zero bits preserves `BitString.weight`. -/
private theorem weight_append_false {a b : ℕ} (p : BitString b) :
    BitString.weight (Fin.append (fun _ : Fin a ↦ false) p) = BitString.weight p := by
  rw [← rankBefore_self, rankBefore_append_false, rankBefore_self]

/-- Generic helper: prepending `a` zero bits shifts `select` by `+ a`. -/
private theorem select_append_false {a b : ℕ} (p : BitString b) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight p) :
    (select (Fin.append (fun _ : Fin a ↦ false) p) j h1
      (by rw [weight_append_false]; exact hj)).val =
      a + (select p j h1 hj).val := by
  set W := Fin.append (fun _ : Fin a ↦ false) p
  have hw : j ≤ BitString.weight W := by rw [weight_append_false]; exact hj
  have hge : a ≤ (select W j h1 hw).val := by
    by_contra hlt
    push Not at hlt
    have hfalse : W (select W j h1 hw) = false := by
      have hcast : select W j h1 hw = Fin.castAdd b ⟨(select W j h1 hw).val, hlt⟩ := Fin.ext rfl
      rw [hcast]
      exact Fin.append_left _ _ _
    have htrue := select_apply_eq_true W h1 hw
    rw [hfalse] at htrue
    cases htrue
  have hle_tot : (select W j h1 hw).val ≤ a + (select p j h1 hj).val := by
    rw [← Nat.lt_succ_iff, select_lt_iff_le_rankBefore W h1 hw, Nat.succ_eq_add_one,
      Nat.add_assoc, rankBefore_append_false, ← rank_eq_rankBefore_succ, rank_select p h1 hj]
  have hge_tot : a + (select p j h1 hj).val ≤ (select W j h1 hw).val := by
    by_contra hlt
    push Not at hlt
    have hsub : (select W j h1 hw).val - a < (select p j h1 hj).val := by omega
    have hnot : ¬ (j ≤ rankBefore p ((select W j h1 hw).val - a + 1)) := by
      intro hle'
      have := (select_lt_iff_le_rankBefore p h1 hj).mpr hle'
      omega
    apply hnot
    have heq : a + ((select W j h1 hw).val - a + 1) = (select W j h1 hw).val + 1 := by omega
    rw [← rankBefore_append_false (a := a) p, heq]
    have hrank : rankBefore W ((select W j h1 hw).val + 1) = j := by
      rw [← rank_eq_rankBefore_succ]
      exact rank_select W h1 hw
    change j ≤ rankBefore W ((select W j h1 hw).val + 1)
    rw [hrank]
  exact le_antisymm hle_tot hge_tot

/-- Running 8-word 64-bit `cacheLineRank` on the header-masked basic block at offset `16 + off`
computes `rank B.payload off` (`main.tex:367`). -/
theorem SpiderBasicBlock.cacheLineRank_masked_eq (B : SpiderBasicBlock) (off : Fin 496) :
    cacheLineRank B.maskedCacheLine ⟨16 + off.val, by omega⟩ = rank B.payload off.val := by
  rw [cacheLineRank_eq_rank]
  unfold SpiderBasicBlock.maskedCacheLine
  rw [rank_eq_rankBefore_succ, Nat.add_assoc, rankBefore_append_false, ← rank_eq_rankBefore_succ]

/-- Running 8-word 64-bit `cacheLineFastSelect` on the header-masked basic block finds
`16 + select B.payload j` (`main.tex:514`). -/
theorem SpiderBasicBlock.cacheLineFastSelect_masked_eq (B : SpiderBasicBlock) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight B.payload) :
    cacheLineFastSelect B.maskedCacheLine j =
      some ⟨16 + (select B.payload j h1 hj).val, by omega⟩ := by
  have hw : j ≤ BitString.weight B.maskedCacheLine := by
    unfold SpiderBasicBlock.maskedCacheLine
    rw [weight_append_false]
    exact hj
  rw [cacheLineFastSelect_eq_some_select B.maskedCacheLine h1 hw]
  congr 1
  apply Fin.ext
  exact select_append_false B.payload h1 hj

/-! ### 3. SPIDER Rank Data Structure and Correctness (`main.tex:333-375`) -/

/-- The SPIDER rank data structure (`main.tex:333-352`): stores ONLY the 64-bit superblock rank
array and the modified bit vector of interleaved 512-bit basic blocks (never duplicating `V`). -/
@[ext] structure SpiderRankIndex (numSuperblocks : ℕ) where
  /-- Superblock rank array: entry `k` stores `Rank(63488 * k - 1)`, the number of `1`-bits
  before superblock `k` (`main.tex:339-340`). -/
  rankArray : Fin numSuperblocks → ℕ
  /-- Modified bit vector: `128 * numSuperblocks` interleaved 512-bit basic blocks, each storing
  its 16-bit local rank followed by its 496-bit original block (`main.tex:345-350`). -/
  modifiedBitVector : Fin (128 * numSuperblocks) → SpiderBasicBlock

/-- Every SPIDER local rank is at most `496 * 127 = 62992 < 65536 = 2 ^ 16`, so it fits
losslessly in 16 bits (`main.tex:349, 371`). -/
theorem spiderLocalRank_le_max {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    (b₂ : Fin (128 * numSuperblocks)) :
    rankBefore V (496 * b₂.val) - rankBefore V (63488 * (b₂.val / 128)) ≤ 62992 := by
  have hle : 63488 * (b₂.val / 128) ≤ 496 * b₂.val := by
    have hdiv := Nat.div_add_mod b₂.val 128
    omega
  have hsub := rankBefore_sub_le V hle
  have hmod := Nat.mod_lt b₂.val (by omega : 0 < 128)
  have hdiv := Nat.div_add_mod b₂.val 128
  omega

/-- Strict 16-bit capacity bound for SPIDER local ranks: `localRank < 2 ^ 16` (`main.tex:371`). -/
theorem spiderLocalRank_lt_two_pow_sixteen {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) (b₂ : Fin (128 * numSuperblocks)) :
    rankBefore V (496 * b₂.val) - rankBefore V (63488 * (b₂.val / 128)) < 2 ^ 16 :=
  Nat.lt_of_le_of_lt (spiderLocalRank_le_max V b₂) (by norm_num)

/-- Build the SPIDER rank data structure from a bit vector `V` of length `63488 * numSuperblocks`
(`main.tex:333-358`). -/
def SpiderRankIndex.build {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks)) :
    SpiderRankIndex numSuperblocks where
  rankArray k := rankBefore V (63488 * k.val)
  modifiedBitVector b₂ :=
    let loc : Fin (2 ^ 16) :=
      ⟨rankBefore V (496 * b₂.val) - rankBefore V (63488 * (b₂.val / 128)),
        spiderLocalRank_lt_two_pow_sixteen V b₂⟩
    let V' : BitString ((128 * numSuperblocks) * 496) := V ∘ Fin.cast (spider_len_eq numSuperblocks)
    SpiderBasicBlock.mkBlock loc (BitString.block V' b₂)

/-- Recovering bit `i` of `V` directly from the modified bit vector without storing `V`
(`main.tex:352`). -/
def spiderRecoverBit {numSuperblocks : ℕ} (idx : SpiderRankIndex numSuperblocks)
    (i : Fin (63488 * numSuperblocks)) : Bool :=
  let b₂ : Fin (128 * numSuperblocks) := ⟨i.val / 496, by omega⟩
  let off : Fin 496 := ⟨i.val % 496, Nat.mod_lt _ (by omega)⟩
  (idx.modifiedBitVector b₂).payload off

/-- Lossless bit recovery: `spiderRecoverBit (SpiderRankIndex.build V) i = V i`
(`main.tex:352`). -/
theorem spiderRecoverBit_eq {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    (i : Fin (63488 * numSuperblocks)) :
    spiderRecoverBit (SpiderRankIndex.build V) i = V i := by
  unfold spiderRecoverBit SpiderRankIndex.build
  dsimp only
  rw [SpiderBasicBlock.payload_mkBlock, BitString.block_apply, Function.comp_apply]
  congr 1
  apply Fin.ext
  rw [Fin.val_cast, finProdFinEquiv_val_eq]
  exact Nat.div_add_mod i.val 496

/-- Entry `k` of `(SpiderRankIndex.build V).rankArray` equals `rankBefore V (63488 * k)`. -/
theorem spiderRankIndex_rankArray_apply {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) (k : Fin numSuperblocks) :
    (SpiderRankIndex.build V).rankArray k = rankBefore V (63488 * k.val) := by
  unfold SpiderRankIndex.build
  rfl

/-- Payload of basic block `b₂` in `(SpiderRankIndex.build V).modifiedBitVector` equals the
`b₂`-th 496-bit original block of `V`. -/
theorem spiderRankIndex_payload_apply {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) (b₂ : Fin (128 * numSuperblocks)) :
    ((SpiderRankIndex.build V).modifiedBitVector b₂).payload =
      BitString.block (V ∘ Fin.cast (spider_len_eq numSuperblocks)) b₂ := by
  unfold SpiderRankIndex.build
  exact SpiderBasicBlock.payload_mkBlock _ _

/-- The first entry of the SPIDER rank array is always `0` (`main.tex:339`, fn. 2). -/
theorem spiderRankArray_zero {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (63488 * numSuperblocks)) :
    (SpiderRankIndex.build V).rankArray ⟨0, hm⟩ = 0 := by
  unfold SpiderRankIndex.build
  simp only [Nat.mul_zero, rankBefore_zero]

/-- Summing superblock rank `r₁` and basic-block local rank `r₂` gives the exact number of
`1`-bits strictly before basic block `b₂` (`main.tex:364`). -/
theorem spiderRankArray_add_localRank_eq_rankBefore {numSuperblocks : ℕ}
    (V : BitString (63488 * numSuperblocks)) (b₂ : Fin (128 * numSuperblocks)) :
    let idx := SpiderRankIndex.build V
    idx.rankArray ⟨b₂.val / 128, by omega⟩ + (idx.modifiedBitVector b₂).localRank =
      rankBefore V (496 * b₂.val) := by
  dsimp only
  unfold SpiderRankIndex.build
  dsimp only
  rw [SpiderBasicBlock.localRank_mkBlock]
  have hle : 63488 * (b₂.val / 128) ≤ 496 * b₂.val := by
    have := Nat.div_add_mod b₂.val 128
    omega
  exact Nat.add_sub_cancel' (rankBefore_mono V hle)

/-- SPIDER rank query (`main.tex:360-368, 374`): computes `b₂ = i / 496`, `s = b₂ >>> 7`,
looks up `r₁ = rankArray s`, reads `r₂ = localRank` from basic block `b₂`, and adds the masked
8-word 64-bit `popcount` rank up to offset `16 + i % 496`. -/
def spiderRankQuery {numSuperblocks : ℕ} (idx : SpiderRankIndex numSuperblocks)
    (i : Fin (63488 * numSuperblocks)) : ℕ :=
  let b₂ : Fin (128 * numSuperblocks) := ⟨i.val / 496, by omega⟩
  let s : Fin numSuperblocks :=
    ⟨b₂.val >>> 7, by
      rw [Nat.shiftRight_eq_div_pow]
      change (i.val / 496) / 128 < numSuperblocks
      omega⟩
  let blk := idx.modifiedBitVector b₂
  let r₁ := idx.rankArray s
  let r₂ := blk.localRank
  let inBlock := cacheLineRank blk.maskedCacheLine ⟨16 + i.val % 496, by
    have := Nat.mod_lt i.val (by omega : 0 < 496)
    omega⟩
  r₁ + r₂ + inBlock

/-- End-to-end correctness of the SPIDER rank query:
`spiderRankQuery (SpiderRankIndex.build V) i = rank V i` (`main.tex:360-368`). -/
theorem spiderRankQuery_eq_rank {numSuperblocks : ℕ} (V : BitString (63488 * numSuperblocks))
    (i : Fin (63488 * numSuperblocks)) :
    spiderRankQuery (SpiderRankIndex.build V) i = rank V i.val := by
  unfold spiderRankQuery
  dsimp only
  let b₂ : Fin (128 * numSuperblocks) := ⟨i.val / 496, by omega⟩
  let off : Fin 496 := ⟨i.val % 496, Nat.mod_lt _ (by omega)⟩
  have hshift : (b₂.val >>> 7) = b₂.val / 128 := by
    rw [Nat.shiftRight_eq_div_pow]
  have hr12 : (SpiderRankIndex.build V).rankArray ⟨b₂.val >>> 7, by omega⟩ +
      ((SpiderRankIndex.build V).modifiedBitVector b₂).localRank =
      rankBefore V (496 * b₂.val) := by
    have h := spiderRankArray_add_localRank_eq_rankBefore V b₂
    simpa only [hshift] using h
  rw [hr12, SpiderBasicBlock.cacheLineRank_masked_eq _ off]
  set V' : BitString ((128 * numSuperblocks) * 496) := V ∘ Fin.cast (spider_len_eq numSuperblocks)
  have hpay : ((SpiderRankIndex.build V).modifiedBitVector b₂).payload = BitString.block V' b₂ := by
    unfold SpiderRankIndex.build
    exact SpiderBasicBlock.payload_mkBlock _ _
  rw [hpay]
  have hdecomp : 496 * b₂.val + off.val = i.val := Nat.div_add_mod i.val 496
  have hblk := rank_block_add (m := 128 * numSuperblocks) (B := 496) V' b₂ off
  rw [hdecomp, rankBefore_comp_finCast, rank_comp_finCast] at hblk
  exact hblk.symm

/-! ### 4. SPIDER Rank Space Overhead (`main.tex:517-518`) -/

/-- Total bits occupied by the SPIDER rank data structure (`rankArray` + `modifiedBitVector`):
`64 * numSuperblocks + 512 * (128 * numSuperblocks)` (`main.tex:518`). -/
@[expose] def spiderRankTotalBits (numSuperblocks : ℕ) : ℕ :=
  64 * numSuperblocks + 512 * (128 * numSuperblocks)

/-- Extra overhead bits of SPIDER rank beyond the `n = 63488 * numSuperblocks` bits of `V`:
`64 * numSuperblocks + 16 * (128 * numSuperblocks)` (`main.tex:518`). -/
@[expose] def spiderRankExtraBits (numSuperblocks : ℕ) : ℕ :=
  64 * numSuperblocks + 16 * (128 * numSuperblocks)

/-- `spiderRankTotalBits` equals `n + spiderRankExtraBits` (`main.tex:518`). -/
theorem spiderRankTotalBits_eq (numSuperblocks : ℕ) :
    spiderRankTotalBits numSuperblocks =
      63488 * numSuperblocks + spiderRankExtraBits numSuperblocks := by
  unfold spiderRankTotalBits spiderRankExtraBits
  omega

/-- Exact rational space overhead of SPIDER rank: `33 / 992` (`≈ 3.3266%`, strictly between
`3.32%` and `3.33%`, `main.tex:518`). -/
theorem spiderRankOverhead_eq (numSuperblocks : ℕ) :
    (spiderRankExtraBits numSuperblocks : ℚ) = (33 / 992 : ℚ) * (63488 * numSuperblocks : ℚ) ∧
      (332 / 10000 : ℚ) < 33 / 992 ∧ (33 / 992 : ℚ) < 333 / 10000 := by
  unfold spiderRankExtraBits
  push_cast
  refine ⟨by ring, by norm_num, by norm_num⟩

end Papers.arxiv_2405_05214
