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
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_05214.CacheLine
public import Papers.arxiv_2405_05214.NonInterleavedSpider
public import Papers.arxiv_2405_05214.RankSelect
public import Papers.arxiv_2405_05214.SpiderRank
public import Papers.arxiv_2405_05214.SpiderSelect

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Source-Note Counterexamples

This module provides:

1. **Joint non-degenerate intended-domain witnesses** on concrete multi-superblock bit vectors
   (`126976` bits for SPIDER, `131072` bits for Non-Interleaved SPIDER, `1024` and `2048` bits for
   the Section 1.1 baselines) establishing that every headline theorem and custom predicate
   (`IsWellSpecified`, boundary-crossing `b < a` adjacent-superblock adjustment, uniform
   interpolation, rank/select queries) is non-vacuously inhabited on genuine non-degenerate data.
2. **Compiling counterexample theorems** for each compiled-TeX formula discrepancy documented in
   `Papers/arxiv_2405_05214/README.md` (`## Formalization Notes`), all proved unconditionally under
   standard Lean axioms.

## Main definitions

* `Papers.arxiv_2405_05214.indicatorBitString`: constructs a `BitString n` from an explicit
  `Finset (Fin n)` of set-bit positions.
* `Papers.arxiv_2405_05214.spiderWitnessVec`: concrete 2-superblock (`126976`-bit) SPIDER witness
  vector exercising both well-specified queries and `b < a` boundary-crossing queries.
* `Papers.arxiv_2405_05214.niWitnessVec`: concrete 2-superblock (`131072`-bit) Non-Interleaved
  SPIDER witness vector.

## Main results

* `Papers.arxiv_2405_05214.witness_spider_wellSpecified_and_boundaryCrossing`: joint non-vacuity
  witness for SPIDER rank, well-specified select prediction, `b < a` adjacent-superblock adjustment,
  and end-to-end `spiderSelectQuery`.
* `Papers.arxiv_2405_05214.witness_ni_spider_nondegenerate`: joint non-vacuity witness for
  Non-Interleaved SPIDER rank, select, and space bounds.
* `Papers.arxiv_2405_05214.witness_baselines_nondegenerate`: joint non-vacuity witness for the
  Section 1.1 strawman and two-level rank baselines.
* `Papers.arxiv_2405_05214.counterexample_superblock_shift_direction`,
  `counterexample_word_count_formula`, `counterexample_superblock_strict_lt_scan`,
  `counterexample_spider_basicBlock_reversed_scan`, `counterexample_ni_basicBlock_superblock_index`,
  `counterexample_ni_rank_prose_formula`, `counterexample_lowSelect0_nonzero_negative_pred`,
  `counterexample_sparse_sigmaH_real_lt_one`: formal witnesses for `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib

/-! ### 1. Finite-Support BitString Helper -/

/-- Bit string of length `n` whose `1`-bits are precisely the elements of `S : Finset (Fin n)`. -/
@[expose] def indicatorBitString {n : ℕ} (S : Finset (Fin n)) : BitString n :=
  fun i ↦ decide (i ∈ S)

/-- Exclusive rank before `k` in `indicatorBitString S` equals the cardinality of `S` below `k`. -/
theorem rankBefore_indicatorBitString {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    rankBefore (indicatorBitString S) k = (S.filter fun i ↦ i.val < k).card := by
  rw [rankBefore_eq_card_filter]
  congr 1
  ext i
  simp [indicatorBitString, and_comm]

/-- Weight of `indicatorBitString S` equals `S.card`. -/
theorem weight_indicatorBitString {n : ℕ} (S : Finset (Fin n)) :
    BitString.weight (indicatorBitString S) = S.card := by
  rw [← rankBefore_self, rankBefore_indicatorBitString]
  congr 1
  ext i
  simp

/-- Identifying `Select(j) = p` whenever `V p = true` and `rankBefore V p = j - 1`. -/
theorem select_eq_of_rankBefore_eq {n : ℕ} (V : BitString n) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) {p : Fin n}
    (hbit : V p = true) (hbefore : rankBefore V p.val = j - 1) :
    select V j h1 hj = p := by
  have hrank : rank V p.val = j := by
    rw [rank_eq_rankBefore_add V p.isLt, hbefore, hbit, Bool.toNat_true]
    omega
  have hle : (select V j h1 hj).val ≤ p.val :=
    (select_le_iff_le_rank V h1 hj).mpr hrank.ge
  have hge : p.val ≤ (select V j h1 hj).val := by
    by_contra hlt
    have := (select_lt_iff_le_rankBefore V h1 hj).mp (Nat.lt_of_not_le hlt)
    omega
  exact Fin.ext (le_antisymm hle hge)

/-! ### 2. Non-Degenerate Intended-Domain Witnesses -/

/-- Six concrete bit positions across two SPIDER superblocks (`n = 63488 * 2 = 126976`):
four in superblock `0` (`100, 600, 2000, 63000`) and two in superblock `1` (`63500, 70000`). -/
@[expose] def spiderWitnessSupport : Finset (Fin (63488 * 2)) :=
  {⟨100, by omega⟩, ⟨600, by omega⟩, ⟨2000, by omega⟩,
   ⟨63000, by omega⟩, ⟨63500, by omega⟩, ⟨70000, by omega⟩}

/-- Concrete 2-superblock (`126976`-bit) SPIDER witness vector. -/
@[expose] def spiderWitnessVec : BitString (63488 * 2) :=
  indicatorBitString spiderWitnessSupport

/-- `spiderWitnessVec` has exact weight `6`. -/
theorem spiderWitnessVec_weight : BitString.weight spiderWitnessVec = 6 := by
  rw [spiderWitnessVec, weight_indicatorBitString]
  simp only [spiderWitnessSupport]
  norm_num

/-- Concrete `Select(k)` values on `spiderWitnessVec` for `k = 1, 2, 4, 5`. -/
private theorem spiderWitnessVec_select1 :
    select spiderWitnessVec 1 (by omega) (by rw [spiderWitnessVec_weight]; omega) =
      ⟨100, by omega⟩ := by
  apply select_eq_of_rankBefore_eq
  · simp [spiderWitnessVec, spiderWitnessSupport, indicatorBitString]
  · rw [spiderWitnessVec, rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num

private theorem spiderWitnessVec_select2 :
    select spiderWitnessVec 2 (by omega) (by rw [spiderWitnessVec_weight]; omega) =
      ⟨600, by omega⟩ := by
  apply select_eq_of_rankBefore_eq
  · simp [spiderWitnessVec, spiderWitnessSupport, indicatorBitString]
  · rw [spiderWitnessVec, rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num

private theorem spiderWitnessVec_select4 :
    select spiderWitnessVec 4 (by omega) (by rw [spiderWitnessVec_weight]; omega) =
      ⟨63000, by omega⟩ := by
  apply select_eq_of_rankBefore_eq
  · simp [spiderWitnessVec, spiderWitnessSupport, indicatorBitString]
  · rw [spiderWitnessVec, rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num

private theorem spiderWitnessVec_select5 :
    select spiderWitnessVec 5 (by omega) (by rw [spiderWitnessVec_weight]; omega) =
      ⟨63500, by omega⟩ := by
  apply select_eq_of_rankBefore_eq
  · simp [spiderWitnessVec, spiderWitnessSupport, indicatorBitString]
  · rw [spiderWitnessVec, rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num

/-- Joint non-vacuity witness for SPIDER (`SpiderRankIndex`, `SpiderIndex`, `IsWellSpecified`,
`spiderPrediction_exact_of_uniform`, `spiderAdjustedPrediction_adjacent_superblocks`,
`spiderRankQuery_eq_rank`, and `spiderSelectQuery_eq_select`) on the genuine 2-superblock
(`126976`-bit) bit vector `spiderWitnessVec`:
* Query `i = 2` is well-specified in superblock `0` with exact uniform prediction `600`.
* Query `i = 5` is non-well-specified with `b = 12 < 63000 = a`, `0 < ℓ`, and sampled bits in
  adjacent superblocks `(0, 1)`, yielding adjusted prediction `63500` and exact select output. -/
theorem witness_spider_wellSpecified_and_boundaryCrossing :
    let V := spiderWitnessVec
    let hw2 : 2 ≤ BitString.weight V := by rw [spiderWitnessVec_weight]; omega
    let hw5 : 5 ≤ BitString.weight V := by rw [spiderWitnessVec_weight]; omega
    let idx := SpiderIndex.build V
    spiderRankQuery (SpiderRankIndex.build V) ⟨63500, by omega⟩ = 5 ∧
      spiderRecoverBit (SpiderRankIndex.build V) ⟨63500, by omega⟩ = true ∧
      IsWellSpecified V 2 (by omega) hw2 ∧
      spiderSelectQuery idx 2 = some ⟨600, by omega⟩ ∧
      ¬ IsWellSpecified V 5 (by omega) hw5 ∧
      idx.lowSelectArray.getD ((5 - 1) / idx.sigmaL + 1) 0 <
        idx.lowSelectArray.getD ((5 - 1) / idx.sigmaL) 0 ∧
      0 < (5 - 1) / spiderSigmaL 2 (BitString.weight V) ∧
      spiderSelectQuery idx 5 = some ⟨63500, by omega⟩ := by
  dsimp only
  have hw : BitString.weight spiderWitnessVec = 6 := spiderWitnessVec_weight
  have hσL : spiderSigmaL 2 (BitString.weight spiderWitnessVec) = 1 := by
    rw [hw]; decide
  have h1 : (select spiderWitnessVec 1 (by omega) (by rw [hw]; omega)).val = 100 :=
    congrArg Fin.val spiderWitnessVec_select1
  have h2 : (select spiderWitnessVec 2 (by omega) (by rw [hw]; omega)).val = 600 :=
    congrArg Fin.val spiderWitnessVec_select2
  have h4 : (select spiderWitnessVec 4 (by omega) (by rw [hw]; omega)).val = 63000 :=
    congrArg Fin.val spiderWitnessVec_select4
  have h5 : (select spiderWitnessVec 5 (by omega) (by rw [hw]; omega)).val = 63500 :=
    congrArg Fin.val spiderWitnessVec_select5
  have hrank5 : spiderRankQuery (SpiderRankIndex.build spiderWitnessVec) ⟨63500, by omega⟩ = 5 := by
    rw [spiderRankQuery_eq_rank, rank_eq_rankBefore_succ, spiderWitnessVec,
      rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num
  have hrec5 : spiderRecoverBit (SpiderRankIndex.build spiderWitnessVec) ⟨63500, by omega⟩ =
      true := by
    rw [spiderRecoverBit_eq]
    simp [spiderWitnessVec, spiderWitnessSupport, indicatorBitString]
  have hws2 : IsWellSpecified spiderWitnessVec 2 (by omega) (by rw [hw]; omega) := by
    have hℓ2 : (2 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec) = 1 := by
      rw [hσL]
    apply isWellSpecified_of_pos spiderWitnessVec (by omega) (by rw [hw]; omega) (by omega)
    · have harg : spiderSigmaL 2 (BitString.weight spiderWitnessVec) *
          ((2 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec)) = 1 := by
        rw [hσL]
      rw [congrArg Fin.val (select_congr rfl harg _ _ (by omega) (by rw [hw]; omega)), h1, h2]
    · have harg : min (spiderSigmaL 2 (BitString.weight spiderWitnessVec) *
          ((2 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec) + 1))
          (BitString.weight spiderWitnessVec) = 2 := by
        rw [hσL, hw]; decide
      rw [congrArg Fin.val (select_congr rfl harg _ _ (by omega) (by rw [hw]; omega)), h2]
  have hsel2 : spiderSelectQuery (SpiderIndex.build spiderWitnessVec) 2 = some ⟨600, by omega⟩ := by
    rw [spiderSelectQuery_eq_select spiderWitnessVec (by omega) (by rw [hw]; omega),
      spiderWitnessVec_select2]
  have hℓ5_pos : 0 < (5 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec) := by
    rw [hσL]; omega
  have hba5 :
      (SpiderIndex.build spiderWitnessVec).lowSelectArray.getD
        ((5 - 1) / (SpiderIndex.build spiderWitnessVec).sigmaL + 1) 0 <
      (SpiderIndex.build spiderWitnessVec).lowSelectArray.getD
        ((5 - 1) / (SpiderIndex.build spiderWitnessVec).sigmaL) 0 := by
    rw [SpiderIndex.build_sigmaL]
    have hlo_eq :
        (SpiderIndex.build spiderWitnessVec).lowSelectArray.getD
          ((5 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec)) 0 = 63000 := by
      rw [lowSelect_getD_lo_pos spiderWitnessVec (by omega) (by rw [hw]; omega) hℓ5_pos]
      have harg4 : spiderSigmaL 2 (BitString.weight spiderWitnessVec) *
          ((5 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec)) = 4 := by
        rw [hσL]
      rw [superblockOffset_eq_sub,
        congrArg Fin.val (select_congr rfl harg4 _ _ (by omega) (by rw [hw]; omega)), h4]
    have hhi_eq :
        (SpiderIndex.build spiderWitnessVec).lowSelectArray.getD
          ((5 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec) + 1) 0 = 12 := by
      rw [lowSelect_getD_hi spiderWitnessVec (by omega) (by rw [hw]; omega)]
      have harg5 : min (spiderSigmaL 2 (BitString.weight spiderWitnessVec) *
          ((5 - 1) / spiderSigmaL 2 (BitString.weight spiderWitnessVec) + 1))
          (BitString.weight spiderWitnessVec) = 5 := by
        rw [hσL, hw]; decide
      rw [superblockOffset_eq_sub,
        congrArg Fin.val (select_congr rfl harg5 _ _ (by omega) (by rw [hw]; omega)), h5]
    rw [hlo_eq, hhi_eq]
    omega
  have hnws5 : ¬ IsWellSpecified spiderWitnessVec 5 (by omega) (by rw [hw]; omega) := fun hws ↦
    Nat.not_le_of_gt hba5
      (spiderWellSpecified_bounds spiderWitnessVec (by omega) (by rw [hw]; omega) hws).1
  have hsel5 : spiderSelectQuery (SpiderIndex.build spiderWitnessVec) 5 =
      some ⟨63500, by omega⟩ := by
    rw [spiderSelectQuery_eq_select spiderWitnessVec (by omega) (by rw [hw]; omega),
      spiderWitnessVec_select5]
  exact ⟨hrank5, hrec5, hws2, hsel2, hnws5, hba5, hℓ5_pos, hsel5⟩

/-- Four concrete bit positions across two NI-SPIDER superblocks (`n = 65536 * 2 = 131072`). -/
@[expose] def niWitnessSupport : Finset (Fin (65536 * 2)) :=
  {⟨100, by omega⟩, ⟨1024, by omega⟩, ⟨65500, by omega⟩, ⟨66000, by omega⟩}

/-- Concrete 2-superblock (`131072`-bit) Non-Interleaved SPIDER witness vector. -/
@[expose] def niWitnessVec : BitString (65536 * 2) :=
  indicatorBitString niWitnessSupport

/-- `niWitnessVec` has exact weight `4`. -/
theorem niWitnessVec_weight : BitString.weight niWitnessVec = 4 := by
  rw [niWitnessVec, weight_indicatorBitString]
  simp only [niWitnessSupport]
  norm_num

/-- Joint non-vacuity witness for Non-Interleaved SPIDER (`niRankQuery_eq_rank`,
`niSelectQuery_eq_select`, `niPrediction_mem_interval`, and `niExtraBits_le`) on `niWitnessVec`. -/
theorem witness_ni_spider_nondegenerate :
    let idx := NonInterleavedSpiderIndex.build niWitnessVec
    niRankQuery idx ⟨66000, by omega⟩ = 4 ∧
      niSelectQuery idx 4 = some ⟨66000, by omega⟩ ∧
      (niExtraBits idx : ℚ) ≤ (37 / 1024 : ℚ) * (65536 * 2 : ℚ) + 128 := by
  dsimp only
  have hw : BitString.weight niWitnessVec = 4 := niWitnessVec_weight
  have hsel4 : select niWitnessVec 4 (by omega) (by rw [hw]) = ⟨66000, by omega⟩ := by
    apply select_eq_of_rankBefore_eq
    · simp [niWitnessVec, niWitnessSupport, indicatorBitString]
    · rw [niWitnessVec, rankBefore_indicatorBitString]
      simp only [niWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
      norm_num
  refine ⟨?_, ?_, (niExtraBits_le (by omega) niWitnessVec).1⟩
  · rw [niRankQuery_eq_rank, rank_eq_rankBefore_succ, niWitnessVec,
      rankBefore_indicatorBitString]
    simp only [niWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num
  · rw [niSelectQuery_eq_select niWitnessVec (by omega) (by rw [hw]), hsel4]

/-- Concrete 2-block (`1024`-bit) strawman baseline witness support. -/
@[expose] def strawmanWitnessSupport : Finset (Fin (512 * 2)) :=
  {⟨17, by omega⟩, ⟨600, by omega⟩}

/-- Concrete 2-superblock (`2048`-bit, `b = 10`) two-level rank witness support. -/
@[expose] def twoLevelWitnessSupport : Finset (Fin (2 * 2 ^ 10)) :=
  {⟨42, by omega⟩, ⟨1500, by omega⟩}

/-- Joint non-vacuity witness for the Section 1.1 strawman and two-level rank baselines on genuine
multi-block bit vectors (`1024` bits and `2048` bits). -/
theorem witness_baselines_nondegenerate :
    let V1 : BitString (512 * 2) := indicatorBitString strawmanWitnessSupport
    let V2 : BitString (2 * 2 ^ 10) := indicatorBitString twoLevelWitnessSupport
    strawmanRankQuery (StrawmanIndex.build V1) ⟨600, by omega⟩ = 2 ∧
      strawmanSelectQuery (StrawmanIndex.build V1) 2 = some ⟨600, by omega⟩ ∧
      twoLevelRankQuery (b := 10) (by omega) (TwoLevelRankIndex.build (by omega) V2)
        ⟨1500, by omega⟩ = 2 := by
  dsimp only
  have hw1 : BitString.weight (indicatorBitString strawmanWitnessSupport) = 2 := by
    rw [weight_indicatorBitString]; decide
  have hsel1 : select (indicatorBitString strawmanWitnessSupport) 2 (by omega) (by rw [hw1]) =
      ⟨600, by omega⟩ := by
    apply select_eq_of_rankBefore_eq
    · decide
    · rw [rankBefore_indicatorBitString]; decide
  refine ⟨?_, ?_, ?_⟩
  · rw [strawmanRankQuery_eq_rank, rank_eq_rankBefore_succ, rankBefore_indicatorBitString]
    change (strawmanWitnessSupport.filter fun i ↦ i.val < 601).card = 2
    decide
  · rw [strawmanSelectQuery_eq_select (indicatorBitString strawmanWitnessSupport)
      (by omega) (by rw [hw1]), hsel1]
  · rw [twoLevelRankQuery_eq_rank, rank_eq_rankBefore_succ, rankBefore_indicatorBitString]
    change (twoLevelWitnessSupport.filter fun i ↦ i.val < 1501).card = 2
    decide

/-! ### 3. Compiling Counterexample Theorems for `## Formalization Notes` -/

/-- Counterexample to the reversed shift direction at `main.tex:374` (`arXiv:2405.05214`):
right-shifting `⌊i / 63488⌋` by `7` does NOT give `⌊i / 496⌋` (at `i = 496`, `(496 / 63488) >>> 7 =
0 ≠ 1 = 496 / 496`). The valid identity is `(i / 496) >>> 7 = i / 63488`
(`div_origBlock_shiftRight_seven`). -/
theorem counterexample_superblock_shift_direction :
    (496 / spiderSuperblockBits) >>> 7 ≠ 496 / spiderOrigBlockBits ∧
      (496 / spiderOrigBlockBits) >>> 7 = 496 / spiderSuperblockBits := by
  decide

/-- Counterexample to the unshifted global word-count formula `⌊i / 64⌋ + 1` at `main.tex:367`
(`arXiv:2405.05214`): at `i = 512`, `⌊512 / 64⌋ + 1 = 9` exceeds the `8` words of a 512-bit basic
block, and even within block `0` at `i = 48`, `⌊48 / 64⌋ + 1 = 1` omits word `1` containing
header-shifted slot `16 + 48 = 64` (corrected formula `(16 + i % 496) / 64 + 1 ≤ 8`). -/
theorem counterexample_word_count_formula :
    8 < 512 / 64 + 1 ∧ 48 / 64 + 1 < (16 + 48 % 496) / 64 + 1 ∧
      (16 + 48 % 496) / 64 + 1 ≤ 8 := by
  decide

/-- Two-element support used in `counterexample_superblock_strict_lt_scan`. -/
@[expose] def strictLtSupport : Finset (Fin (63488 * 2)) :=
  {⟨100, by omega⟩, ⟨63500, by omega⟩}

/-- Counterexample to the strict `<` superblock scan condition at `main.tex:430`
(`arXiv:2405.05214`): on a 2-superblock bit vector with `1`-bits at `100` (superblock `0`) and
`63500` (superblock `1`), querying `i = 1` from initial guess `s = 1` satisfies
`rankArray[1] = 1`, so neither `1 < rankArray[1]` nor `totalOnes < 1` holds; the strict-`<` loop
terminates at `s = 1` even though `Select(1) = 100` lies in superblock `0`. -/
theorem counterexample_superblock_strict_lt_scan :
    let V : BitString (63488 * 2) := indicatorBitString strictLtSupport
    let idx := SpiderRankIndex.build V
    let hw : 1 ≤ BitString.weight V := by
      rw [weight_indicatorBitString]
      simp only [strictLtSupport]
      norm_num
    (select V 1 (by omega) hw).val / 63488 = 0 ∧
      idx.rankArray ⟨1, by omega⟩ = 1 ∧
      ¬ (1 < idx.rankArray ⟨1, by omega⟩) ∧
      ¬ (BitString.weight V < 1) := by
  dsimp only
  have hw : BitString.weight (indicatorBitString strictLtSupport) = 2 := by
    rw [weight_indicatorBitString]
    simp only [strictLtSupport]
    norm_num
  have hsel : select (indicatorBitString strictLtSupport) 1 (by omega) (by rw [hw]; omega) =
      ⟨100, by omega⟩ := by
    apply select_eq_of_rankBefore_eq
    · simp [strictLtSupport, indicatorBitString]
    · rw [rankBefore_indicatorBitString]
      simp only [strictLtSupport, Finset.filter_insert, Finset.filter_singleton]
      norm_num
  have hr1 : (SpiderRankIndex.build (indicatorBitString strictLtSupport)).rankArray ⟨1, by omega⟩ =
      1 := by
    rw [spiderRankIndex_rankArray_apply, rankBefore_indicatorBitString]
    simp only [strictLtSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num
  refine ⟨?_, hr1, ?_, ?_⟩
  · rw [hsel]; norm_num
  · omega
  · omega

/-- Counterexample to the reversed basic-block downward scan condition at `main.tex:497`
(`arXiv:2405.05214`): on `spiderWitnessVec`, `Select(2) = 600` lies in basic block `B = 1`
(`496 ≤ 600 < 992`), yet the number of `1`-bits strictly before block `1` is `1 ≤ 2`, so a loop
that decrements `B` while `before(B) ≤ i` leaves the correct block `B = 1`. -/
theorem counterexample_spider_basicBlock_reversed_scan :
    let hw : 2 ≤ BitString.weight spiderWitnessVec := by rw [spiderWitnessVec_weight]; omega
    let B : Fin (128 * 2) := ⟨1, by omega⟩
    let idx := SpiderRankIndex.build spiderWitnessVec
    let beforeB := idx.rankArray ⟨B.val / 128, by omega⟩ + (idx.modifiedBitVector B).localRank
    (select spiderWitnessVec 2 (by omega) hw).val / 496 = 1 ∧
      beforeB = 1 ∧ beforeB ≤ 2 := by
  dsimp only
  have hbef :
      (SpiderRankIndex.build spiderWitnessVec).rankArray ⟨1 / 128, by omega⟩ +
        ((SpiderRankIndex.build spiderWitnessVec).modifiedBitVector ⟨1, by omega⟩).localRank =
        1 := by
    have h := spiderRankArray_add_localRank_eq_rankBefore spiderWitnessVec ⟨1, by omega⟩
    dsimp only at h
    rw [h, spiderWitnessVec, rankBefore_indicatorBitString]
    simp only [spiderWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
    norm_num
  refine ⟨?_, hbef, by omega⟩
  rw [spiderWitnessVec_select2]
  norm_num

/-- Counterexample to the `(⌊B / 128⌋ - 1)` rank-array index in the NI-SPIDER upward scan at
`main.tex:571` (`arXiv:2405.05214`): at `B = 127` (last basic block of superblock `0`),
`(127 / 128 : ℤ) - 1 = -1 < 0` is negative, and even saturating to superblock `0` yields
`rankArray[0] + secondLevelRank[128] = 0 ≠ 3 = rankBefore niWitnessVec (512 * 128)` (the true
count before basic block `B + 1 = 128` uses superblock `(B + 1) / 128 = 1`). -/
theorem counterexample_ni_basicBlock_superblock_index :
    ((127 / 128 : ℤ) - 1 < 0) ∧
      (NonInterleavedSpiderIndex.build niWitnessVec).rankArray ⟨0, by omega⟩ +
        (NonInterleavedSpiderIndex.build niWitnessVec).secondLevelRank ⟨128, by omega⟩ ≠
        rankBefore niWitnessVec (512 * 128) ∧
      (NonInterleavedSpiderIndex.build niWitnessVec).rankArray ⟨128 / 128, by omega⟩ +
        (NonInterleavedSpiderIndex.build niWitnessVec).secondLevelRank ⟨128, by omega⟩ =
        rankBefore niWitnessVec (512 * 128) := by
  refine ⟨by decide, ?_, niRankArray_add_secondLevelRank_eq_rankBefore niWitnessVec ⟨128, by omega⟩⟩
  rw [NonInterleavedSpiderIndex.build_rankArray, NonInterleavedSpiderIndex.build_secondLevelRank,
    niWitnessVec, rankBefore_indicatorBitString, rankBefore_indicatorBitString,
    rankBefore_indicatorBitString]
  simp only [niWitnessSupport, Finset.filter_insert, Finset.filter_singleton]
  norm_num

/-- Counterexample to the literal prose rank expression at `main.tex:552-553` (`arXiv:2405.05214`),
which omits `* 65536` in `Rank(⌊i / 65536⌋ - 1)` and writes `r₂ = Rank(⌊i / 512⌋ - 1)` instead of
the second-level local rank: on `V` with a single `1` at bit `0` and query `i = 65536`,
`rank V (65536 / 65536 - 1) + rank V (65536 / 512 - 1) = 2 ≠ 1 = rank V 65536`. -/
theorem counterexample_ni_rank_prose_formula :
    let V : BitString (65536 * 2) := indicatorBitString {⟨0, by omega⟩}
    rank V (65536 / 65536 - 1) + rank V (65536 / 512 - 1) ≠ rank V 65536 := by
  dsimp only
  simp only [rank_eq_rankBefore_succ, rankBefore_indicatorBitString, Finset.filter_singleton]
  norm_num

/-- Counterexample showing why `lowSelectArray[0]` must be `0` (`Select(0) := 0`) for the
`main.tex:510` range bound `0 ≤ p' ≤ n - 1` (`arXiv:2405.05214`): if `lowSelectArray[0]` instead
stored a nonzero offset `a = 63000 > 12 = b` at `s = 0, ℓ = 0, σ_ℓ = 2, i = 1`, then
`R[0] = 0 ≥ 0 = σ_ℓ * 0` triggers `a' = a - 63488 = -488` and yields `p' = -238 < 0`. -/
theorem counterexample_lowSelect0_nonzero_negative_pred :
    spiderAdjustedPrediction 0 0 2 0 1 63000 12 = -238 ∧
      spiderAdjustedPrediction 0 0 2 0 1 63000 12 < 0 := by
  rw [spiderAdjustedPrediction_of_lt_of_le (by omega) (by omega)]
  norm_num

/-- Counterexample showing that for sparse bit vectors (`63488 * n₁ < n`), the unclamped real
ceiling `2 ^ ⌈log₂(63488 * n₁ / n)⌉` at `main.tex:392` (`arXiv:2405.05214`) evaluates to a fraction
`< 1` rather than a positive integer stride: for `numSuperblocks = 2` (`n = 126976`) and `n₁ = 1`,
`Real.logb 2 (63488 / 126976) = -1 < 0`, whereas clamping the exponent to `ℕ` gives
`spiderSigmaH 2 1 = 1`. -/
theorem counterexample_sparse_sigmaH_real_lt_one :
    Real.logb 2 ((63488 * (1 : ℝ)) / (63488 * (2 : ℝ))) = -1 ∧
      spiderSigmaH 2 1 = 1 := by
  constructor
  · have harg : (63488 * (1 : ℝ)) / (63488 * (2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [harg, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  · decide

end Papers.arxiv_2405_05214
