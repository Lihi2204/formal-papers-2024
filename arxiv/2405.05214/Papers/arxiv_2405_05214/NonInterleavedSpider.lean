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
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_05214.CacheLine
public import Papers.arxiv_2405_05214.RankSelect

import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Interleaved SPIDER (`ni-spider`) and Cache-Miss Comparison

This module formalizes Section 2.3 (`sec:ni-spider`, `main.tex:523-575`) and Section 2.4
(`sec:comparison`, `main.tex:576-594`) of Laws et al., *SPIDER: Improved Succinct Rank and Select
Performance* (`arXiv:2405.05214`).

## Main definitions

* `Papers.arxiv_2405_05214.niBasicBlockBits`, `niBlocksPerSuperblock`, `niSuperblockBits`,
  `niSelectDivisor`: structural constants (`512`, `128`, `65536`, `16384`).
* `Papers.arxiv_2405_05214.niSigma`: single-level sampling threshold
  `σ = 2 ^ ⌈log₂(16384 * n₁ / n)⌉₊`.
* `Papers.arxiv_2405_05214.NonInterleavedSpiderIndex`: leaves the original bit vector `V`
  untouched, storing a 64-bit superblock rank array, a 16-bit second-level local rank array, and a
  single-level 64-bit select array.
* `Papers.arxiv_2405_05214.niRankQuery`, `niPrediction`, `niSelectQuery`: rank query, single-level
  linear interpolation prediction, and end-to-end select query for `ni-spider`.
* `Papers.arxiv_2405_05214.spiderRankCacheMisses`, `niRankCacheMisses`,
  `spiderSelectCacheMisses`, `niSelectCacheMisses`: cache-miss comparison model from Section 2.4.

## Main results

* `Papers.arxiv_2405_05214.niSigma_eq_real_formula`: exact equality with the paper's
  `2 ^ ⌈log₂(16384 * n₁ / n)⌉₊` formula.
* `Papers.arxiv_2405_05214.niLocalRank_lt_two_pow_sixteen`: every second-level rank entry is at
  most `65024 < 2 ^ 16`, fitting in 16 bits.
* `Papers.arxiv_2405_05214.niRankQuery_eq_rank`: end-to-end rank correctness.
* `Papers.arxiv_2405_05214.niPrediction_mem_interval`: single-level prediction unconditionally
  satisfies `a ≤ p ≤ b ≤ n - 1` without superblock-boundary adjustment (`main.tex:567`).
* `Papers.arxiv_2405_05214.niSelectQuery_eq_select`: end-to-end select correctness.
* `Papers.arxiv_2405_05214.niExtraBits_le`: space overhead at most `(37 / 1024) * n + 128` bits
  (`37 / 1024 ≈ 3.613% < 3.62%`, `main.tex:526, 574`).
* `Papers.arxiv_2405_05214.spiderRankCacheMisses_lt_niRankCacheMisses`,
  `Papers.arxiv_2405_05214.selectCacheMisses_eq_iff`,
  `Papers.arxiv_2405_05214.spiderSelectCacheMisses_lt_of_nat_iff`: rank dominance and select
  break-even at `g = 16 / 15` (`g ≤ 1` for integer block error, `main.tex:581-588`).
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib

/-! ### 1. Structural Constants and Sampling Threshold (`main.tex:541-562`) -/

/-- Size of a Non-Interleaved SPIDER basic block in bits (`512` bits, `main.tex:545`). -/
@[expose] def niBasicBlockBits : ℕ := 512

/-- Number of basic blocks per Non-Interleaved SPIDER superblock (`128`, `main.tex:571`). -/
@[expose] def niBlocksPerSuperblock : ℕ := 128

/-- Size of a Non-Interleaved SPIDER superblock in bits (`65536 = 128 * 512`, `main.tex:541`). -/
@[expose] def niSuperblockBits : ℕ := 65536

/-- Select-array spacing divisor for Non-Interleaved SPIDER (`16384`, `main.tex:561`). -/
@[expose] def niSelectDivisor : ℕ := 16384

/-- Each NI-SPIDER superblock contains `128` basic blocks of `512` bits. -/
theorem niBasicBlockBits_mul_blocksPerSuperblock :
    niBasicBlockBits * niBlocksPerSuperblock = niSuperblockBits := by
  decide

/-- Arithmetic equivalence `(128 * numSuperblocks) * 512 = 65536 * numSuperblocks`. -/
private theorem ni_len_eq (numSuperblocks : ℕ) :
    (128 * numSuperblocks) * 512 = 65536 * numSuperblocks := by
  omega

/-- Single-level sampling threshold for Non-Interleaved SPIDER:
`σ = 2 ^ ⌈log₂(16384 * n₁ / n)⌉₊`, where `n = 65536 * numSuperblocks`, simplifying to
`samplingThreshold n₁ (4 * numSuperblocks)` (`main.tex:561`). -/
@[expose] def niSigma (numSuperblocks n₁ : ℕ) : ℕ :=
  samplingThreshold n₁ (4 * numSuperblocks)

/-- `niSigma` is always positive. -/
theorem niSigma_pos (numSuperblocks n₁ : ℕ) : 0 < niSigma numSuperblocks n₁ :=
  samplingThreshold_pos _ _

/-- `niSigma` is always a power of two (`main.tex:561`). -/
theorem niSigma_isPow2 (numSuperblocks n₁ : ℕ) :
    ∃ k : ℕ, niSigma numSuperblocks n₁ = 2 ^ k :=
  samplingThreshold_isPow2 _ _

/-- Exact universal property of `niSigma`: for `numSuperblocks > 0`,
`niSigma numSuperblocks n₁ ≤ 2 ^ k ↔ n₁ ≤ 4 * numSuperblocks * 2 ^ k`. -/
theorem niSigma_le_two_pow_iff {numSuperblocks n₁ k : ℕ} (hm : 0 < numSuperblocks) :
    niSigma numSuperblocks n₁ ≤ 2 ^ k ↔ n₁ ≤ 4 * numSuperblocks * 2 ^ k :=
  samplingThreshold_le_two_pow_iff (by omega)

/-- Exact agreement of `niSigma` with `2 ^ ⌈log₂(16384 * n₁ / n)⌉₊` over `ℝ` (`main.tex:561`). -/
theorem niSigma_eq_real_formula {numSuperblocks n₁ : ℕ} (hm : 0 < numSuperblocks) (hn₁ : 0 < n₁) :
    niSigma numSuperblocks n₁ =
      2 ^ Nat.ceil (Real.logb 2 ((16384 * (n₁ : ℝ)) / (65536 * (numSuperblocks : ℝ)))) := by
  have hrat : (16384 * (n₁ : ℝ)) / (65536 * (numSuperblocks : ℝ)) =
      (n₁ : ℝ) / ((4 * numSuperblocks : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hrat]
  exact samplingThreshold_eq_two_pow_ceil_logb hn₁ (by omega)

/-! ### 2. Non-Interleaved SPIDER Data Structure (`main.tex:541-562`) -/

/-- The Non-Interleaved SPIDER (`ni-spider`) index (`main.tex:541-562`): retains the original bit
vector `bits` untouched, alongside a 64-bit superblock `rankArray`, a 16-bit `secondLevelRank`
array, and a single-level 64-bit `selectArray`. -/
@[ext] structure NonInterleavedSpiderIndex (numSuperblocks : ℕ) where
  /-- Original bit vector `V` of length `65536 * numSuperblocks`, left completely unmodified. -/
  bits : BitString (65536 * numSuperblocks)
  /-- Superblock rank array: entry `s` stores `Rank(65536 * s - 1) = rankBefore V (65536 * s)`. -/
  rankArray : Fin numSuperblocks → ℕ
  /-- Second-level local rank array: entry `B` stores
  `rankBefore V (512 * B) - rankBefore V (65536 * (B / 128))`. -/
  secondLevelRank : Fin (128 * numSuperblocks) → ℕ
  /-- Single-level select array: entry `0` is `0`, entry `k` (`1 ≤ k ≤ n₁ / σ`) stores
  `Select(σ * k)`, and the final sentinel stores `Select(n₁)`. -/
  selectArray : List ℕ
  /-- Sampling threshold `σ = niSigma numSuperblocks n₁`. -/
  sigma : ℕ
  /-- Total number of `1`-bits `n₁ = BitString.weight V`. -/
  totalOnes : ℕ

/-- Build the Non-Interleaved SPIDER data structure for `V` (`main.tex:541-562`). -/
def NonInterleavedSpiderIndex.build {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) : NonInterleavedSpiderIndex numSuperblocks :=
  let n₁ := BitString.weight V
  let σ := niSigma numSuperblocks n₁
  { bits := V
    rankArray := fun s ↦ rankBefore V (65536 * s.val)
    secondLevelRank := fun B ↦
      rankBefore V (512 * B.val) - rankBefore V (65536 * (B.val / 128))
    selectArray :=
      if h : 0 < n₁ then
        List.ofFn fun k : Fin (n₁ / σ + 2) ↦
          if hk0 : k.val = 0 then
            0
          else
            (select V (min (σ * k.val) n₁)
              (le_min (Nat.mul_pos (niSigma_pos _ _) (Nat.pos_of_ne_zero hk0)) h)
              (min_le_right _ _)).val
      else
        []
    sigma := σ
    totalOnes := n₁ }

/-- Semantic API: `bits` field of `NonInterleavedSpiderIndex.build V` is unchanged `V`
(`main.tex:526, 549`). -/
theorem NonInterleavedSpiderIndex.build_bits {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).bits = V := by
  unfold NonInterleavedSpiderIndex.build
  rfl

/-- Semantic API: `rankArray` entry `s` stores `rankBefore V (65536 * s)` (`main.tex:542`). -/
theorem NonInterleavedSpiderIndex.build_rankArray {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (s : Fin numSuperblocks) :
    (NonInterleavedSpiderIndex.build V).rankArray s = rankBefore V (65536 * s.val) := by
  unfold NonInterleavedSpiderIndex.build
  rfl

/-- Semantic API: `secondLevelRank` entry `B` matches the paper's formula
`rankBefore V (512 * B) - rankBefore V (65536 * (512 * B / 65536))` (`main.tex:549`). -/
theorem NonInterleavedSpiderIndex.build_secondLevelRank {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (B : Fin (128 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).secondLevelRank B =
      rankBefore V (512 * B.val) - rankBefore V (65536 * (512 * B.val / 65536)) := by
  unfold NonInterleavedSpiderIndex.build
  have hdiv : 512 * B.val / 65536 = B.val / 128 := by omega
  rw [hdiv]

/-- Semantic API: `sigma` field of `NonInterleavedSpiderIndex.build V`. -/
theorem NonInterleavedSpiderIndex.build_sigma {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).sigma =
      niSigma numSuperblocks (BitString.weight V) := by
  unfold NonInterleavedSpiderIndex.build
  rfl

/-- Semantic API: `totalOnes` field of `NonInterleavedSpiderIndex.build V`. -/
theorem NonInterleavedSpiderIndex.build_totalOnes {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).totalOnes = BitString.weight V := by
  unfold NonInterleavedSpiderIndex.build
  rfl

/-- Every second-level rank entry is at most `65024 = 65536 - 512` (`main.tex:549`). -/
theorem niLocalRank_le_max {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (B : Fin (128 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).secondLevelRank B ≤ 65024 := by
  unfold NonInterleavedSpiderIndex.build
  dsimp only
  have hle : 65536 * (B.val / 128) ≤ 512 * B.val := by omega
  have hsub := rankBefore_sub_le V hle
  omega

/-- Every second-level rank entry is strictly less than `2 ^ 16 = 65536`, so it fits losslessly in
a 16-bit integer (`main.tex:549, 574`). -/
theorem niLocalRank_lt_two_pow_sixteen {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (B : Fin (128 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).secondLevelRank B < 2 ^ 16 := by
  have h := niLocalRank_le_max V B
  omega

/-- Adding the superblock rank entry `⌊B / 128⌋` and the `B`-th second-level rank entry yields the
exact number of `1`-bits strictly before basic block `B` (`main.tex:549, 571`). -/
theorem niRankArray_add_secondLevelRank_eq_rankBefore {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (B : Fin (128 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).rankArray ⟨B.val / 128, by omega⟩ +
      (NonInterleavedSpiderIndex.build V).secondLevelRank B =
      rankBefore V (512 * B.val) := by
  unfold NonInterleavedSpiderIndex.build
  dsimp only
  have hle : 65536 * (B.val / 128) ≤ 512 * B.val := by omega
  exact Nat.add_sub_cancel' (rankBefore_mono V hle)

/-! ### 3. Non-Interleaved SPIDER Rank Queries (`main.tex:551-555`) -/

/-- Non-Interleaved SPIDER `Rank(i)` query (`main.tex:551-555`): looks up superblock rank
`r₁ = rankArray[⌊i / 65536⌋]`, second-level local rank `r₂ = secondLevelRank[⌊i / 512⌋]`, and
adds the 8-word 64-bit `popcount` within basic block `⌊i / 512⌋` of `V`. -/
def niRankQuery {numSuperblocks : ℕ} (idx : NonInterleavedSpiderIndex numSuperblocks)
    (i : Fin (65536 * numSuperblocks)) : ℕ :=
  let s : Fin numSuperblocks := ⟨i.val / 65536, by omega⟩
  let B : Fin (128 * numSuperblocks) := ⟨i.val / 512, by omega⟩
  let off : Fin 512 := ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  let bits' : BitString ((128 * numSuperblocks) * 512) :=
    idx.bits ∘ Fin.cast (ni_len_eq numSuperblocks)
  idx.rankArray s + idx.secondLevelRank B + cacheLineRank (BitString.block bits' B) off

/-- End-to-end correctness of `niRankQuery`: for every `V` and every index `i`,
`niRankQuery (NonInterleavedSpiderIndex.build V) i = rank V i` (`main.tex:551-555`). -/
theorem niRankQuery_eq_rank {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) (i : Fin (65536 * numSuperblocks)) :
    niRankQuery (NonInterleavedSpiderIndex.build V) i = rank V i.val := by
  unfold niRankQuery
  dsimp only
  rw [NonInterleavedSpiderIndex.build_bits, cacheLineRank_eq_rank]
  let B : Fin (128 * numSuperblocks) := ⟨i.val / 512, by omega⟩
  have hs_eq : (⟨i.val / 65536, by omega⟩ : Fin numSuperblocks) = ⟨B.val / 128, by omega⟩ := by
    apply Fin.ext
    change i.val / 65536 = (i.val / 512) / 128
    omega
  rw [hs_eq, niRankArray_add_secondLevelRank_eq_rankBefore V B]
  set bits' : BitString ((128 * numSuperblocks) * 512) :=
    V ∘ Fin.cast (ni_len_eq numSuperblocks)
  have hblk := rank_block_add (m := 128 * numSuperblocks) (B := 512) bits' B
    ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  have hdecomp : 512 * B.val + i.val % 512 = i.val := Nat.div_add_mod i.val 512
  rw [hdecomp, rankBefore_comp_finCast, rank_comp_finCast] at hblk
  exact hblk.symm

/-! ### 4. Single-Level Select Prediction and End-to-End Correctness (`main.tex:558-572`) -/

/-- Length bound on the single-level select array: at most `n / 16384 + 2 = 4 * numSuperblocks + 2`
entries (`main.tex:561`). -/
theorem niSelectArray_length_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (65536 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).selectArray.length ≤ 4 * numSuperblocks + 2 := by
  unfold NonInterleavedSpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.length_ofFn]
    have hmul : BitString.weight V ≤
        niSigma numSuperblocks (BitString.weight V) * (4 * numSuperblocks) := by
      calc BitString.weight V
        _ ≤ 4 * numSuperblocks * niSigma numSuperblocks (BitString.weight V) :=
          le_mul_samplingThreshold (by omega)
        _ = niSigma numSuperblocks (BitString.weight V) * (4 * numSuperblocks) :=
          Nat.mul_comm _ _
    have hdiv : BitString.weight V / niSigma numSuperblocks (BitString.weight V) ≤
        4 * numSuperblocks :=
      Nat.div_le_of_le_mul hmul
    omega
  · simp

/-- Lookup lemma for `selectArray` entry `0`: always `0`. -/
private theorem niSelect_getD_zero {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) :
    (NonInterleavedSpiderIndex.build V).selectArray.getD 0 0 = 0 := by
  unfold NonInterleavedSpiderIndex.build
  dsimp only
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact Nat.succ_pos _),
      Option.getD_some, List.getElem_ofFn]
    simp
  · simp

/-- Lookup lemma for `selectArray` entry `k` when `1 ≤ k` and `k < n₁ / σ + 2`. -/
private theorem niSelect_getD_pos {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {k : ℕ} (h1 : 0 < BitString.weight V)
    (hk0 : 0 < k)
    (hk : k < BitString.weight V / niSigma numSuperblocks (BitString.weight V) + 2) :
    (NonInterleavedSpiderIndex.build V).selectArray.getD k 0 =
      (select V (min (niSigma numSuperblocks (BitString.weight V) * k) (BitString.weight V))
        (le_min (Nat.mul_pos (niSigma_pos _ _) hk0) h1) (min_le_right _ _)).val := by
  unfold NonInterleavedSpiderIndex.build
  dsimp only
  simp only [h1, ↓reduceDIte]
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk),
    Option.getD_some, List.getElem_ofFn]
  have hne : k ≠ 0 := Nat.ne_of_gt hk0
  simp only [hne, ↓reduceDIte]

/-- Single-level linear interpolation formula for Non-Interleaved SPIDER (`main.tex:565`):
`p = a + ((b - a) / σ) * (i - σ * ⌊i / σ⌋)`. -/
@[expose] def niPrediction (σ i a b : ℕ) : ℚ :=
  (a : ℚ) + (((b : ℚ) - (a : ℚ)) / (σ : ℚ)) * ((i - σ * (i / σ) : ℕ) : ℚ)

/-- Unconditional bracket and range guarantee for Non-Interleaved SPIDER (`main.tex:567`): because
the single-level select array stores absolute positions, `a ≤ Select(i) ≤ b`, so `p` always lies
in `[a, b] ⊆ [0, n - 1]` without any superblock-boundary adjustment. -/
theorem niPrediction_mem_interval {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    let idx := NonInterleavedSpiderIndex.build V
    let ℓ := i / idx.sigma
    let a := idx.selectArray.getD ℓ 0
    let b := idx.selectArray.getD (ℓ + 1) 0
    (a : ℚ) ≤ niPrediction idx.sigma i a b ∧
      niPrediction idx.sigma i a b ≤ (b : ℚ) ∧
      (0 : ℚ) ≤ niPrediction idx.sigma i a b ∧
      niPrediction idx.sigma i a b ≤ (65536 * numSuperblocks - 1 : ℚ) := by
  dsimp only
  rw [NonInterleavedSpiderIndex.build_sigma]
  set σ := niSigma numSuperblocks (BitString.weight V)
  have hσ_pos : 0 < σ := niSigma_pos _ _
  have hw_pos : 0 < BitString.weight V := by omega
  have hℓ_le : i / σ ≤ BitString.weight V / σ := Nat.div_le_div_right hi
  have hb_eq : (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ + 1) 0 =
      (select V (min (σ * (i / σ + 1)) (BitString.weight V))
        (le_min (Nat.mul_pos hσ_pos (Nat.succ_pos _)) hw_pos) (min_le_right _ _)).val :=
    niSelect_getD_pos V hw_pos (Nat.succ_pos _) (Nat.lt_succ_of_le (Nat.add_le_add_right hℓ_le 1))
  have hb_lt : (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ + 1) 0 <
      65536 * numSuperblocks := by
    rw [hb_eq]
    exact Fin.isLt _
  have hab : (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ) 0 ≤
      (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ + 1) 0 := by
    by_cases hℓ0 : i / σ = 0
    · rw [hℓ0, niSelect_getD_zero]
      exact Nat.zero_le _
    · rw [niSelect_getD_pos V hw_pos (Nat.pos_of_ne_zero hℓ0)
          (Nat.lt_succ_of_le (Nat.le_succ_of_le hℓ_le)), hb_eq]
      exact select_mono V _ _ _ _
        (min_le_min_right _ (Nat.mul_le_mul_left σ (Nat.le_succ _)))
  have hrem_lt : i - σ * (i / σ) < σ := by
    have := Nat.div_add_mod i σ
    have := Nat.mod_lt i hσ_pos
    omega
  set a := (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ) 0
  set b := (NonInterleavedSpiderIndex.build V).selectArray.getD (i / σ + 1) 0
  have ha_nonneg : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have hab_q : (a : ℚ) ≤ (b : ℚ) := Nat.cast_le.mpr hab
  have hb_q : (b : ℚ) ≤ (65536 * numSuperblocks - 1 : ℚ) := by
    have h1n : b + 1 ≤ 65536 * numSuperblocks := hb_lt
    have hq : ((b + 1 : ℕ) : ℚ) ≤ ((65536 * numSuperblocks : ℕ) : ℚ) := Nat.cast_le.mpr h1n
    push_cast at hq
    linarith
  have hσ_q : (0 : ℚ) < (σ : ℚ) := Nat.cast_pos.mpr hσ_pos
  have hrem_nonneg : (0 : ℚ) ≤ ((i - σ * (i / σ) : ℕ) : ℚ) := Nat.cast_nonneg _
  have hrem_le : ((i - σ * (i / σ) : ℕ) : ℚ) ≤ (σ : ℚ) := Nat.cast_le.mpr hrem_lt.le
  have hterm_nonneg : (0 : ℚ) ≤ (((b : ℚ) - (a : ℚ)) / (σ : ℚ)) *
      ((i - σ * (i / σ) : ℕ) : ℚ) :=
    mul_nonneg (div_nonneg (by linarith) hσ_q.le) hrem_nonneg
  have hterm_le : (((b : ℚ) - (a : ℚ)) / (σ : ℚ)) * ((i - σ * (i / σ) : ℕ) : ℚ) ≤
      (b : ℚ) - (a : ℚ) := by
    calc (((b : ℚ) - (a : ℚ)) / (σ : ℚ)) * ((i - σ * (i / σ) : ℕ) : ℚ)
      _ ≤ (((b : ℚ) - (a : ℚ)) / (σ : ℚ)) * (σ : ℚ) :=
        mul_le_mul_of_nonneg_left hrem_le (div_nonneg (by linarith) hσ_q.le)
      _ = (b : ℚ) - (a : ℚ) := div_mul_cancel₀ _ hσ_q.ne'
  unfold niPrediction
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- At every sampled rank (`σ ∣ i`), `niPrediction` returns the exact position `Select(i)`
(`main.tex:565`). -/
theorem niPrediction_exact_of_dvd {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V)
    (hdvd : niSigma numSuperblocks (BitString.weight V) ∣ i) :
    let idx := NonInterleavedSpiderIndex.build V
    let ℓ := i / idx.sigma
    let a := idx.selectArray.getD ℓ 0
    let b := idx.selectArray.getD (ℓ + 1) 0
    niPrediction idx.sigma i a b = ((select V i h1 hi).val : ℚ) := by
  dsimp only
  rw [NonInterleavedSpiderIndex.build_sigma]
  set σ := niSigma numSuperblocks (BitString.weight V)
  have hmul : σ * (i / σ) = i := Nat.mul_div_cancel' hdvd
  have hℓ_pos : 0 < i / σ := by
    rcases hdvd with ⟨k, rfl⟩
    have hσ_pos : 0 < σ := niSigma_pos _ _
    have hk : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    rw [Nat.mul_div_cancel_left _ hσ_pos]
    exact hk
  have hℓ_le : i / σ ≤ BitString.weight V / σ := Nat.div_le_div_right hi
  unfold niPrediction
  rw [hmul, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  rw [niSelect_getD_pos V (by omega) hℓ_pos (Nat.lt_succ_of_le (Nat.le_succ_of_le hℓ_le))]
  have hmin : min (σ * (i / σ)) (BitString.weight V) = i := by
    rw [hmul, min_eq_left hi]
  exact_mod_cast congrArg Fin.val (select_congr rfl hmin _ _ h1 hi)

/-- Initial basic-block guess `B₀ = ⌊p / 512⌋` for Non-Interleaved SPIDER (`main.tex:569`). -/
def niInitBasicBlock {numSuperblocks : ℕ} (idx : NonInterleavedSpiderIndex numSuperblocks)
    (i : ℕ) : ℕ :=
  let ℓ := i / idx.sigma
  let a := idx.selectArray.getD ℓ 0
  let b := idx.selectArray.getD (ℓ + 1) 0
  Nat.floor (niPrediction idx.sigma i a b / 512)

/-- Because `p ∈ [0, n - 1]`, the initial basic-block guess `B₀ = ⌊p / 512⌋` always satisfies
`B₀ < 128 * numSuperblocks` (`main.tex:569`). -/
theorem niInitBasicBlock_lt {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    niInitBasicBlock (NonInterleavedSpiderIndex.build V) i < 128 * numSuperblocks := by
  unfold niInitBasicBlock
  have hrange := niPrediction_mem_interval V h1 hi
  have hlt : niPrediction (NonInterleavedSpiderIndex.build V).sigma i
      ((NonInterleavedSpiderIndex.build V).selectArray.getD
        (i / (NonInterleavedSpiderIndex.build V).sigma) 0)
      ((NonInterleavedSpiderIndex.build V).selectArray.getD
        (i / (NonInterleavedSpiderIndex.build V).sigma + 1) 0) / 512 <
      ((128 * numSuperblocks : ℕ) : ℚ) := by
    push_cast
    linarith [hrange.2.2.2]
  exact (Nat.floor_lt (div_nonneg hrange.2.2.1 (by norm_num))).mpr hlt

/-- Basic-block prefix-rank boundary function for Non-Interleaved SPIDER: returns
`rankArray[⌊B / 128⌋] + secondLevelRank[B]` for `B < 128 * numSuperblocks` and sentinel
`totalOnes` at `B = 128 * numSuperblocks` (`main.tex:571`). -/
def niBasicBlockBound {numSuperblocks : ℕ} (idx : NonInterleavedSpiderIndex numSuperblocks)
    (B : ℕ) : ℕ :=
  if hB : B < 128 * numSuperblocks then
    idx.rankArray ⟨B / 128, by omega⟩ + idx.secondLevelRank ⟨B, hB⟩
  else
    idx.totalOnes

/-- Basic-block linear scan for Non-Interleaved SPIDER starting from `B₀ = ⌊p / 512⌋`
(`main.tex:569-571`). -/
def niFindBasicBlock {numSuperblocks : ℕ} (idx : NonInterleavedSpiderIndex numSuperblocks)
    (i : ℕ) : ℕ :=
  blockScan (niBasicBlockBound idx) (128 * numSuperblocks) i (niInitBasicBlock idx i)

/-- Correctness of the Non-Interleaved SPIDER basic-block scan: returns `Select(i) / 512`
(`main.tex:569-571`). -/
theorem niFindBasicBlock_eq {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    niFindBasicBlock (NonInterleavedSpiderIndex.build V) i = (select V i h1 hi).val / 512 := by
  unfold niFindBasicBlock
  set V' : BitString ((128 * numSuperblocks) * 512) := V ∘ Fin.cast (ni_len_eq numSuperblocks)
  have hw' : i ≤ BitString.weight V' := by
    rw [weight_comp_finCast]
    exact hi
  have hR : ∀ B ≤ 128 * numSuperblocks,
      niBasicBlockBound (NonInterleavedSpiderIndex.build V) B = rankBefore V' (512 * B) := by
    intro B hB
    unfold niBasicBlockBound
    rw [rankBefore_comp_finCast]
    by_cases hlt : B < 128 * numSuperblocks
    · simp only [hlt, ↓reduceDIte]
      exact niRankArray_add_secondLevelRank_eq_rankBefore V ⟨B, hlt⟩
    · have heq : B = 128 * numSuperblocks := by omega
      subst heq
      simp only [lt_self_iff_false, ↓reduceDIte, NonInterleavedSpiderIndex.build_totalOnes]
      have hmul : 512 * (128 * numSuperblocks) = 65536 * numSuperblocks := by omega
      rw [hmul, rankBefore_self]
  have hb0 : niInitBasicBlock (NonInterleavedSpiderIndex.build V) i ≤ 128 * numSuperblocks :=
    (niInitBasicBlock_lt V h1 hi).le
  rw [blockScan_eq_select_div (M := 128 * numSuperblocks) (B := 512) V' hR (by omega) h1 hw' hb0,
    select_comp_finCast_val]

/-- Full Non-Interleaved SPIDER `Select(i)` query (`main.tex:563-572`): predicts `p`, scans the
rank arrays for basic block `B`, and applies 8-word fast select directly on block `B` of `V`. -/
def niSelectQuery {numSuperblocks : ℕ} (idx : NonInterleavedSpiderIndex numSuperblocks)
    (i : ℕ) : Option (Fin (65536 * numSuperblocks)) :=
  let B := niFindBasicBlock idx i
  if hB : B < 128 * numSuperblocks then
    let beforeB := niBasicBlockBound idx B
    let bits' : BitString ((128 * numSuperblocks) * 512) :=
      idx.bits ∘ Fin.cast (ni_len_eq numSuperblocks)
    match cacheLineFastSelect (BitString.block bits' ⟨B, hB⟩) (i - beforeB) with
    | some pos => some ⟨512 * B + pos.val, by omega⟩
    | none => none
  else
    none

/-- End-to-end correctness of Non-Interleaved SPIDER `Select`: for every bit vector `V` and every
valid query `1 ≤ i ≤ weight V`, `niSelectQuery (NonInterleavedSpiderIndex.build V) i =
some (select V i)` (`main.tex:563-572`). -/
theorem niSelectQuery_eq_select {numSuperblocks : ℕ}
    (V : BitString (65536 * numSuperblocks)) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ BitString.weight V) :
    niSelectQuery (NonInterleavedSpiderIndex.build V) i = some (select V i h1 hi) := by
  unfold niSelectQuery
  set V' : BitString ((128 * numSuperblocks) * 512) := V ∘ Fin.cast (ni_len_eq numSuperblocks)
  have hw' : i ≤ BitString.weight V' := by
    rw [weight_comp_finCast]
    exact hi
  have hB_eq : niFindBasicBlock (NonInterleavedSpiderIndex.build V) i =
      (select V i h1 hi).val / 512 :=
    niFindBasicBlock_eq V h1 hi
  have hB_lt : (select V i h1 hi).val / 512 < 128 * numSuperblocks := by
    have := (select V i h1 hi).isLt
    omega
  simp only [hB_eq, hB_lt, ↓reduceDIte, NonInterleavedSpiderIndex.build_bits]
  let Bfin : Fin (128 * numSuperblocks) := ⟨(select V i h1 hi).val / 512, hB_lt⟩
  have hbefore : niBasicBlockBound (NonInterleavedSpiderIndex.build V) Bfin.val =
      rankBefore V' (512 * Bfin.val) := by
    unfold niBasicBlockBound
    simp only [Bfin.isLt, ↓reduceDIte]
    rw [rankBefore_comp_finCast]
    exact niRankArray_add_secondLevelRank_eq_rankBefore V Bfin
  have hbounds := (select_div_eq_iff V' (by omega : 0 < 512) h1 hw').mp (by
    rw [select_comp_finCast_val (hj := hi)])
  have hr1 : 1 ≤ i - niBasicBlockBound (NonInterleavedSpiderIndex.build V) Bfin.val := by
    rw [hbefore]
    exact Nat.sub_pos_of_lt hbounds.1
  have hrw : i - niBasicBlockBound (NonInterleavedSpiderIndex.build V) Bfin.val ≤
      BitString.weight (BitString.block V' Bfin) := by
    rw [hbefore]
    have hms := rankBefore_mul_succ (m := 128 * numSuperblocks) (B := 512) V' Bfin
    dsimp only [Bfin] at hms ⊢
    omega
  rw [cacheLineFastSelect_eq_some_select (BitString.block V' Bfin) hr1 hrw]
  dsimp only
  congr 1
  apply Fin.ext
  have hblk := select_block_eq (m := 128 * numSuperblocks) (B := 512) V' Bfin h1 hw'
    hbounds.1 hbounds.2
  rw [select_comp_finCast_val (hj := hi)] at hblk
  change 512 * Bfin.val + (select (BitString.block V' Bfin)
      (i - niBasicBlockBound (NonInterleavedSpiderIndex.build V) Bfin.val) hr1 hrw).val =
      (select V i h1 hi).val
  rw [hblk]
  congr 1
  exact congrArg Fin.val (select_congr rfl (by rw [hbefore]) hr1 hrw _ _)

/-! ### 5. Non-Interleaved SPIDER Space Overhead (`main.tex:526, 574`) -/

/-- Total extra space (in bits) of Non-Interleaved SPIDER beyond the untouched `n`-bit vector `V`:
64 bits per superblock rank entry, 16 bits per second-level rank entry, and 64 bits per select
array entry (`main.tex:574`). -/
@[expose] def niExtraBits {numSuperblocks : ℕ}
    (idx : NonInterleavedSpiderIndex numSuperblocks) : ℕ :=
  64 * numSuperblocks + 16 * (128 * numSuperblocks) + 64 * idx.selectArray.length

/-- Space overhead of Non-Interleaved SPIDER (`main.tex:526, 574`):
`64 * n / 65536 + 16 * n / 512 + 64 * n / 16384 = (37 / 1024) * n` (plus at most `128` bits for
boundary sentinels), where `37 / 1024 = 0.0361328125` lies strictly between `3.61%` and `3.62%`. -/
theorem niExtraBits_le {numSuperblocks : ℕ} (hm : 0 < numSuperblocks)
    (V : BitString (65536 * numSuperblocks)) :
    (niExtraBits (NonInterleavedSpiderIndex.build V) : ℚ) ≤
      (37 / 1024 : ℚ) * (65536 * numSuperblocks : ℚ) + 128 ∧
      (361 / 10000 : ℚ) < 37 / 1024 ∧ (37 / 1024 : ℚ) < 362 / 10000 := by
  unfold niExtraBits
  have hlen : ((NonInterleavedSpiderIndex.build V).selectArray.length : ℚ) ≤
      4 * (numSuperblocks : ℚ) + 2 := by
    exact_mod_cast niSelectArray_length_le hm V
  push_cast
  refine ⟨by linarith, by norm_num, by norm_num⟩

/-! ### 6. Section 2.4 Cache-Miss Comparison Model (`main.tex:576-594`) -/

/-- Cache-miss count for a SPIDER rank query (`main.tex:581`): `rankArrayMiss` misses on the rank
array (`≤ 1`) plus `1` miss on the interleaved modified bit vector. -/
@[expose] def spiderRankCacheMisses (rankArrayMiss : ℕ) : ℕ :=
  rankArrayMiss + 1

/-- Cache-miss count for a Non-Interleaved SPIDER rank query (`main.tex:581`): `rankArrayMiss`
misses on the rank array (`≤ 1`), `1` miss on the second-level rank array, and `1` miss on `V`. -/
@[expose] def niRankCacheMisses (rankArrayMiss : ℕ) : ℕ :=
  rankArrayMiss + 2

/-- SPIDER incurs at most `2` cache misses on a rank query (`main.tex:581`). -/
theorem spiderRankCacheMisses_le_two {rankArrayMiss : ℕ} (hr : rankArrayMiss ≤ 1) :
    spiderRankCacheMisses rankArrayMiss ≤ 2 := by
  unfold spiderRankCacheMisses
  omega

/-- Non-Interleaved SPIDER incurs at most `3` cache misses on a rank query (`main.tex:581`). -/
theorem niRankCacheMisses_le_three {rankArrayMiss : ℕ} (hr : rankArrayMiss ≤ 1) :
    niRankCacheMisses rankArrayMiss ≤ 3 := by
  unfold niRankCacheMisses
  omega

/-- For rank queries, interleaved SPIDER incurs strictly fewer cache misses than Non-Interleaved
SPIDER (`main.tex:581`). -/
theorem spiderRankCacheMisses_lt_niRankCacheMisses (rankArrayMiss : ℕ) :
    spiderRankCacheMisses rankArrayMiss < niRankCacheMisses rankArrayMiss := by
  unfold spiderRankCacheMisses niRankCacheMisses
  omega

/-- Number of consecutive 16-bit second-level rank entries fitting in one 512-bit cache line
(`512 / 16 = 32`, `main.tex:586`). -/
@[expose] def niSecondLevelEntriesPerCacheLine : ℕ :=
  niBasicBlockBits / 16

/-- Exactly `32` consecutive second-level rank entries fit in a 512-bit cache line
(`main.tex:586`). -/
theorem niSecondLevelEntriesPerCacheLine_eq : niSecondLevelEntriesPerCacheLine = 32 := by
  decide

/-- Modeled select cache misses for SPIDER when the initial prediction is `g` basic blocks away
from `Select(i)`: `1 + g` (`main.tex:586`). -/
@[expose] def spiderSelectCacheMisses (g : ℚ) : ℚ :=
  1 + g

/-- Modeled average select cache misses for Non-Interleaved SPIDER when the initial prediction is
`g` basic blocks away from `Select(i)`: `2 + g / 16` (`main.tex:586`). -/
@[expose] def niSelectCacheMisses (g : ℚ) : ℚ :=
  2 + g / 16

/-- Exact break-even point of the Section 2.4 select cache-miss model (`main.tex:586-588`):
`1 + g = 2 + g / 16 ↔ g = 16 / 15`. -/
theorem selectCacheMisses_eq_iff (g : ℚ) :
    spiderSelectCacheMisses g = niSelectCacheMisses g ↔ g = 16 / 15 := by
  unfold spiderSelectCacheMisses niSelectCacheMisses
  constructor <;> intro h <;> linarith

/-- SPIDER incurs strictly fewer modeled select cache misses than Non-Interleaved SPIDER iff
`g < 16 / 15` (`main.tex:586-588`). -/
theorem spiderSelectCacheMisses_lt_iff (g : ℚ) :
    spiderSelectCacheMisses g < niSelectCacheMisses g ↔ g < 16 / 15 := by
  unfold spiderSelectCacheMisses niSelectCacheMisses
  constructor <;> intro h <;> linarith

/-- For integer block error `g : ℕ`, SPIDER beats Non-Interleaved SPIDER iff `g ≤ 1`
(break-even around `1` basic block, `main.tex:588`). -/
theorem spiderSelectCacheMisses_lt_of_nat_iff (g : ℕ) :
    spiderSelectCacheMisses (g : ℚ) < niSelectCacheMisses (g : ℚ) ↔ g ≤ 1 := by
  rw [spiderSelectCacheMisses_lt_iff]
  constructor
  · intro h
    by_contra hgt
    have h2 : (2 : ℕ) ≤ g := by omega
    have hq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast h2
    linarith
  · intro hle
    have hq : (g : ℚ) ≤ (1 : ℚ) := by exact_mod_cast hle
    linarith

/-- For integer block error `g : ℕ`, Non-Interleaved SPIDER strictly beats SPIDER iff `2 ≤ g`
(`main.tex:586-588`). -/
theorem niSelectCacheMisses_lt_of_nat_iff (g : ℕ) :
    niSelectCacheMisses (g : ℚ) < spiderSelectCacheMisses (g : ℚ) ↔ 2 ≤ g := by
  unfold spiderSelectCacheMisses niSelectCacheMisses
  constructor
  · intro h
    by_contra hlt
    have hle : g ≤ 1 := by omega
    have hq : (g : ℚ) ≤ (1 : ℚ) := by exact_mod_cast hle
    linarith
  · intro hge
    have hq : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hge
    linarith

end Papers.arxiv_2405_05214
