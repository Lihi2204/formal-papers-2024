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
public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_05214.RankSelect

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Positions
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cache-Line Word Search (`popcount` and Fast Select) and Section 1.1 Baselines

This module formalizes word-level `popcount` rank and fast select (`pdep`/`tzcnt` via
`FourRussians.select1`) inside a multi-word cache line (specialized to 8 words of 64 bits = 512
bits), together with the strawman and two-level multi-level rank/select baselines from Section 1.1
(`sec:highlevelsummary`, `sec:lastmile`) of Laws et al., *SPIDER: Improved Succinct Rank and
Select Performance* (`arXiv:2405.05214`, `main.tex:149-190`).

## Main definitions

* `Papers.arxiv_2405_05214.wordPopcount`, `Papers.arxiv_2405_05214.wordPrefixPopcount`:
  `W`-bit word population count and right-masked prefix population count.
* `Papers.arxiv_2405_05214.multiWordRank`, `Papers.arxiv_2405_05214.multiWordFastSelect`:
  word-level `popcount` rank and fast select over `numWords` words of `W` bits.
* `Papers.arxiv_2405_05214.cacheLineRank`, `Papers.arxiv_2405_05214.cacheLineFastSelect`:
  512-bit cache-line (`8 × 64`-bit) specializations.
* `Papers.arxiv_2405_05214.StrawmanIndex`: strawman rank/select index (`main.tex:158-172`).
* `Papers.arxiv_2405_05214.TwoLevelRankIndex`: two-level rank index (`main.tex:182-190`).

## Main results

* `Papers.arxiv_2405_05214.cacheLineRank_eq_rank`,
  `Papers.arxiv_2405_05214.cacheLineFastSelect_eq_some_select`: cache-line correctness.
* `Papers.arxiv_2405_05214.strawmanRankQuery_eq_rank`,
  `Papers.arxiv_2405_05214.strawmanSelectQuery_eq_select`,
  `Papers.arxiv_2405_05214.strawmanOverhead_le`: strawman correctness and `≤ 13.3%` space bound.
* `Papers.arxiv_2405_05214.twoLevelLowRank_lt_two_pow`,
  `Papers.arxiv_2405_05214.twoLevelRankQuery_eq_rank`,
  `Papers.arxiv_2405_05214.twoLevelSpaceBits_eq`: two-level rank correctness, `b`-bit bound,
  and space formula.
-/

public section

namespace Papers.arxiv_2405_05214

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ### 1. Word-Level `popcount` and Fast Select (`main.tex:149-180`) -/

section WordOps

/-- `W`-bit word `popcount` reusing `Cslib.DataStructure.Dictionary.KickTree.FourRussians.popcount`
(`main.tex:174`). -/
def wordPopcount {W : ℕ} (w : BitString W) : ℕ :=
  FourRussians.popcount W (BitString.equivFin W w)

/-- `W`-bit word prefix `popcount` up to and including bit `off` (`main.tex:174`: masking /
right-shifting out bits after `off`). -/
def wordPrefixPopcount {W : ℕ} (w : BitString W) (off : Fin W) : ℕ :=
  FourRussians.rank1 W (BitString.equivFin W w) ⟨off.val + 1, Nat.succ_lt_succ off.isLt⟩

/-- `wordPopcount w` equals `BitString.weight w`. -/
theorem wordPopcount_eq_weight {W : ℕ} (w : BitString W) :
    wordPopcount w = BitString.weight w := by
  unfold wordPopcount
  rw [FourRussians.popcount_eq_spec, Equiv.symm_apply_apply]

/-- Masking out bits strictly after `off` and applying `wordPopcount` equals
`wordPrefixPopcount w off`. -/
theorem wordPrefixPopcount_eq_masked_popcount {W : ℕ} (w : BitString W) (off : Fin W) :
    wordPrefixPopcount w off =
      wordPopcount (fun k : Fin W ↦ if k.val ≤ off.val then w k else false) := by
  rw [wordPopcount_eq_weight]
  unfold wordPrefixPopcount FourRussians.rank1 BitString.weight
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  let emb : Fin W ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [← Finset.card_map emb]
  congr 1
  ext k
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, emb]
  constructor
  · rintro ⟨hk, hbit⟩
    have hkW : k < W := Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt off.isLt)
    refine ⟨⟨k, hkW⟩, ?_, rfl⟩
    have hle : k ≤ off.val := Nat.lt_succ_iff.mp hk
    simp only [hle, ↓reduceIte]
    have htest := BitString.equivFin_symm_apply (BitString.equivFin W w) ⟨k, hkW⟩
    rw [Equiv.symm_apply_apply] at htest
    rw [htest]
    exact hbit
  · rintro ⟨t, ht, rfl⟩
    change t.val < off.val + 1 ∧ ((BitString.equivFin W w).val.testBit t.val) = true
    by_cases hle : t.val ≤ off.val
    · simp only [hle, ↓reduceIte] at ht
      refine ⟨Nat.lt_succ_of_le hle, ?_⟩
      have htest := BitString.equivFin_symm_apply (BitString.equivFin W w) t
      rw [Equiv.symm_apply_apply] at htest
      rw [← htest]
      exact ht
    · simp only [hle, ↓reduceIte] at ht
      cases ht

/-- `wordPrefixPopcount w off` equals `rank w off`. -/
theorem wordPrefixPopcount_eq_rank {W : ℕ} (w : BitString W) (off : Fin W) :
    wordPrefixPopcount w off = rank w off.val := by
  rw [wordPrefixPopcount_eq_masked_popcount, wordPopcount_eq_weight, rank_eq_card_filter]
  unfold BitString.weight
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hle : t.val ≤ off.val <;> simp [hle]

/-- Rank within `numWords` words of `W` bits (`W > 0`) using at most `numWords` word-level
`popcount` operations (`main.tex:174`). -/
def multiWordRank {numWords W : ℕ} (hW : 0 < W) (C : BitString (numWords * W))
    (pos : Fin (numWords * W)) : ℕ :=
  let wIdx : Fin numWords :=
    ⟨pos.val / W, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.isLt (Nat.mul_comm numWords W))⟩
  let off : Fin W := ⟨pos.val % W, Nat.mod_lt _ hW⟩
  (∑ k : Fin numWords, if k.val < wIdx.val then wordPopcount (BitString.block C k) else 0) +
    wordPrefixPopcount (BitString.block C wIdx) off

/-- Sum of `wordPopcount` over the first `w` words equals `rankBefore C (W * w)`. -/
theorem sum_wordPopcount_eq_rankBefore {numWords W : ℕ} (C : BitString (numWords * W))
    {w : ℕ} (hw : w ≤ numWords) :
    (∑ k : Fin numWords, if k.val < w then wordPopcount (BitString.block C k) else 0) =
      rankBefore C (W * w) := by
  induction w with
  | zero =>
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, Nat.mul_zero, rankBefore_zero]
  | succ w ih =>
    have hwn : w < numWords := Nat.lt_of_succ_le hw
    let wf : Fin numWords := ⟨w, hwn⟩
    have hsplit :
        (∑ k : Fin numWords, if k.val < w + 1 then wordPopcount (BitString.block C k) else 0) =
        (∑ k : Fin numWords, if k.val < w then wordPopcount (BitString.block C k) else 0) +
          wordPopcount (BitString.block C wf) := by
      have hterm : ∀ k : Fin numWords,
          (if k.val < w + 1 then wordPopcount (BitString.block C k) else 0) =
            (if k.val < w then wordPopcount (BitString.block C k) else 0) +
              (if k = wf then wordPopcount (BitString.block C k) else 0) := by
        intro k
        by_cases hlt : k.val < w
        · have hne : k ≠ wf := by intro heq; rw [heq] at hlt; exact Nat.lt_irrefl w hlt
          simp only [hlt, Nat.lt_succ_of_lt hlt, hne, ↓reduceIte, Nat.add_zero]
        · by_cases heq : k = wf
          · subst heq
            have hlt1 : wf.val < w + 1 := Nat.lt_succ_self w
            simp only [hlt, hlt1, ↓reduceIte, Nat.zero_add]
          · have hgt : ¬ (k.val < w + 1) := by
              intro hlt'
              apply heq
              apply Fin.ext
              change k.val = w
              omega
            simp only [hlt, heq, hgt, ↓reduceIte, Nat.add_zero]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ wf]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hsplit, ih (Nat.le_of_succ_le hw), wordPopcount_eq_weight]
    exact (rankBefore_mul_succ C wf).symm

/-- `multiWordRank` equals `rank C pos`. -/
theorem multiWordRank_eq_rank {numWords W : ℕ} (hW : 0 < W) (C : BitString (numWords * W))
    (pos : Fin (numWords * W)) :
    multiWordRank hW C pos = rank C pos.val := by
  unfold multiWordRank
  dsimp only
  have hdiv : pos.val / W < numWords :=
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.isLt (Nat.mul_comm numWords W))
  rw [sum_wordPopcount_eq_rankBefore C hdiv.le, wordPrefixPopcount_eq_rank]
  have hdecomp : W * (pos.val / W) + pos.val % W = pos.val := Nat.div_add_mod pos.val W
  have h := rank_block_add C ⟨pos.val / W, hdiv⟩ ⟨pos.val % W, Nat.mod_lt _ hW⟩
  rw [hdecomp] at h
  exact h.symm

/-- Word-scanning helper for fast select across `numWords` words of `W` bits
(`main.tex:176-178`). -/
private def fastSelectGo {numWords W : ℕ} (C : BitString (numWords * W)) (j : ℕ) :
    ℕ → ℕ → Option (Fin (numWords * W))
  | 0, _ => none
  | fuel + 1, c =>
    let k := numWords - (fuel + 1)
    if hk : k < numWords then
      let w := BitString.block C ⟨k, hk⟩
      let pc := wordPopcount w
      if j ≤ c + pc then
        match FourRussians.select1 W (BitString.equivFin W w) (j - c - 1) with
        | some off =>
          some ⟨W * k + off.val, by
            have h1 : W * k + off.val < W * (k + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
              exact Nat.add_lt_add_left off.isLt _
            have h2 : W * (k + 1) ≤ numWords * W := by
              rw [Nat.mul_comm numWords W]
              exact Nat.mul_le_mul_left W hk
            exact Nat.lt_of_lt_of_le h1 h2⟩
        | none => none
      else
        fastSelectGo C j fuel (c + pc)
    else
      none

/-- Fast select across `numWords` words of `W` bits (`main.tex:176-178`). -/
def multiWordFastSelect {numWords W : ℕ} (C : BitString (numWords * W)) (j : ℕ) :
    Option (Fin (numWords * W)) :=
  fastSelectGo C j numWords 0

/-- Helper invariant for `fastSelectGo`. -/
private theorem fastSelectGo_eq_some_select {numWords W : ℕ} (C : BitString (numWords * W))
    {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ BitString.weight C) :
    ∀ (fuel c : ℕ), fuel ≤ numWords → c = rankBefore C (W * (numWords - fuel)) → c < j →
      fastSelectGo C j fuel c = some (select C j h1 hj) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c _ hc hlt
    have hc' : c = BitString.weight C := by
      rw [Nat.sub_zero] at hc
      rw [hc]
      exact rankBefore_of_le C (by rw [Nat.mul_comm])
    omega
  | succ fuel ih =>
    intro c hle hc hlt
    have hk : numWords - (fuel + 1) < numWords := by omega
    rw [fastSelectGo]
    simp only [hk, ↓reduceDIte]
    set k : ℕ := numWords - (fuel + 1)
    set w : BitString W := BitString.block C ⟨k, hk⟩
    have hpc_eq : wordPopcount w = BitString.weight w := wordPopcount_eq_weight w
    have hnext : c + wordPopcount w = rankBefore C (W * (k + 1)) := by
      rw [hc, hpc_eq]
      exact (rankBefore_mul_succ C ⟨k, hk⟩).symm
    by_cases hstop : j ≤ c + wordPopcount w
    · simp only [hstop, ↓reduceIte]
      have hr1 : 1 ≤ j - c := by omega
      have hrw : j - c ≤ BitString.weight w := by omega
      have hsel1 : FourRussians.select1 W (BitString.equivFin W w) (j - c - 1) =
          some (select w (j - c) hr1 hrw) := by
        unfold FourRussians.select1
        rw [Equiv.symm_apply_apply, select_eq_getElem_positions]
        exact List.getElem?_eq_getElem (by rw [BitString.length_positions]; omega)
      rw [hsel1]
      dsimp only
      congr 1
      apply Fin.ext
      have hlo : rankBefore C (W * (⟨k, hk⟩ : Fin numWords).val) < j := by
        change rankBefore C (W * k) < j
        rw [← hc]
        exact hlt
      have hhi : j ≤ rankBefore C (W * ((⟨k, hk⟩ : Fin numWords).val + 1)) := by
        change j ≤ rankBefore C (W * (k + 1))
        rw [← hnext]
        exact hstop
      have hblk := select_block_eq C ⟨k, hk⟩ h1 hj hlo hhi
      change W * k + (select w (j - c) hr1 hrw).val = (select C j h1 hj).val
      rw [hblk]
      congr 1
      exact congrArg Fin.val (select_congr rfl (by rw [hc]) hr1 hrw _ _)
    · simp only [hstop, ↓reduceIte]
      have hstep : numWords - fuel = k + 1 := by omega
      exact ih (c + wordPopcount w) (Nat.le_of_succ_le hle) (by rw [hstep]; exact hnext)
        (Nat.lt_of_not_ge hstop)

/-- `multiWordFastSelect C j` returns `some (select C j)` for all `1 ≤ j ≤ weight C`
(`main.tex:176-178`). -/
theorem multiWordFastSelect_eq_some_select {numWords W : ℕ} (C : BitString (numWords * W))
    {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ BitString.weight C) :
    multiWordFastSelect C j = some (select C j h1 hj) :=
  fastSelectGo_eq_some_select C h1 hj numWords 0 le_rfl
    (by simp only [Nat.sub_self, Nat.mul_zero, rankBefore_zero]) (by omega)

/-- Rank within a 512-bit cache line (`8` words of `64` bits) using at most 8 `popcount`
operations (`main.tex:174`). -/
def cacheLineRank (C : BitString 512) (pos : Fin 512) : ℕ :=
  multiWordRank (numWords := 8) (W := 64) (by omega) (C ∘ Fin.cast (by norm_num))
    (Fin.cast (by norm_num) pos)

/-- `cacheLineRank C pos` equals `rank C pos` (`main.tex:174`). -/
theorem cacheLineRank_eq_rank (C : BitString 512) (pos : Fin 512) :
    cacheLineRank C pos = rank C pos.val := by
  unfold cacheLineRank
  rw [multiWordRank_eq_rank, Fin.val_cast, rank_comp_finCast]

/-- Fast select inside a 512-bit cache line (`8` words of `64` bits) using up to 8 `popcount`
operations plus 64-bit `select1` (`main.tex:176-178`). -/
def cacheLineFastSelect (C : BitString 512) (j : ℕ) : Option (Fin 512) :=
  (multiWordFastSelect (numWords := 8) (W := 64) (C ∘ Fin.cast (by norm_num)) j).map
    (Fin.cast (by norm_num))

/-- `cacheLineFastSelect C j` returns `some (select C j)` for all `1 ≤ j ≤ weight C`
(`main.tex:176-178`). -/
theorem cacheLineFastSelect_eq_some_select (C : BitString 512) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ BitString.weight C) :
    cacheLineFastSelect C j = some (select C j h1 hj) := by
  unfold cacheLineFastSelect
  have hw : j ≤ BitString.weight (C ∘ Fin.cast (by norm_num : 8 * 64 = 512)) := by
    rw [weight_comp_finCast]
    exact hj
  rw [multiWordFastSelect_eq_some_select _ h1 hw]
  simp only [Option.map_some]
  congr 1

end WordOps

/-! ### 2. Strawman and Two-Level Rank/Select Baselines (`main.tex:158-190`) -/

section Baselines

/-- Cache-line size in bits (`512`, `main.tex:153`). -/
@[expose] def cacheLineBits : ℕ := 512

/-- Default sampling parameter `σ = 8192` for the strawman select array (`main.tex:165`). -/
@[expose] def strawmanSigma : ℕ := 8192

/-- The strawman rank and select data structure (`main.tex:158-172`): stores the bit vector `V`
(of length `512 * numBlocks`), a 64-bit rank array storing `Rank(512 * k - 1)` before each cache
line, and a 64-bit select array storing `Select(8192 * k + 1)`. -/
@[ext] structure StrawmanIndex (numBlocks : ℕ) where
  /-- Underlying bit vector `V` of length `512 * numBlocks`. -/
  bits : BitString (512 * numBlocks)
  /-- Rank array: entry `k` stores the number of `1`-bits before cache line `k`. -/
  rankArray : Fin numBlocks → ℕ
  /-- Select array: entry `k` stores `Select(8192 * k + 1)` for `k ≤ (n₁ - 1) / 8192`. -/
  selectArray : List ℕ
  /-- Total number of `1`-bits `n₁ = weight V`. -/
  totalOnes : ℕ

/-- Build the strawman data structure from a bit vector `V` of length `512 * numBlocks`
(`main.tex:158-166`). -/
def StrawmanIndex.build {numBlocks : ℕ} (V : BitString (512 * numBlocks)) :
    StrawmanIndex numBlocks where
  bits := V
  rankArray k := rankBefore V (512 * k.val)
  selectArray :=
    let n₁ := BitString.weight V
    if h : 0 < n₁ then
      List.ofFn fun k : Fin ((n₁ - 1) / strawmanSigma + 1) ↦
        (select V (strawmanSigma * k.val + 1) (by omega) (by
          have hk : k.val ≤ (n₁ - 1) / strawmanSigma := Nat.lt_succ_iff.mp k.isLt
          have hmul : strawmanSigma * k.val ≤ n₁ - 1 :=
            (Nat.mul_le_mul_left strawmanSigma hk).trans (Nat.mul_div_le (n₁ - 1) strawmanSigma)
          omega)).val
    else
      []
  totalOnes := BitString.weight V

/-- Strawman rank query (`main.tex:158`): looks up `rankArray (i / 512)` and adds the in-block
cache-line rank. -/
def strawmanRankQuery {numBlocks : ℕ} (idx : StrawmanIndex numBlocks)
    (i : Fin (512 * numBlocks)) : ℕ :=
  let b : Fin numBlocks := ⟨i.val / 512, Nat.div_lt_of_lt_mul i.isLt⟩
  let off : Fin 512 := ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  let bits' : BitString (numBlocks * 512) := idx.bits ∘ Fin.cast (Nat.mul_comm numBlocks 512)
  idx.rankArray b + cacheLineRank (BitString.block bits' b) off

/-- Correctness of the strawman rank query (`main.tex:158`). -/
theorem strawmanRankQuery_eq_rank {numBlocks : ℕ} (V : BitString (512 * numBlocks))
    (i : Fin (512 * numBlocks)) :
    strawmanRankQuery (StrawmanIndex.build V) i = rank V i.val := by
  unfold strawmanRankQuery StrawmanIndex.build
  dsimp only
  rw [cacheLineRank_eq_rank]
  have hdecomp : 512 * (i.val / 512) + i.val % 512 = i.val := Nat.div_add_mod i.val 512
  set bits' : BitString (numBlocks * 512) := V ∘ Fin.cast (Nat.mul_comm numBlocks 512)
  have h := rank_block_add (m := numBlocks) (B := 512) bits'
    ⟨i.val / 512, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  rw [hdecomp, rankBefore_comp_finCast, rank_comp_finCast] at h
  exact h.symm

/-- Extended rank-array boundary function with sentinel `totalOnes` at `numBlocks`. -/
private def strawmanRankBound {numBlocks : ℕ} (idx : StrawmanIndex numBlocks) (k : ℕ) : ℕ :=
  if hk : k < numBlocks then idx.rankArray ⟨k, hk⟩ else idx.totalOnes

/-- Strawman rank-based select query (`main.tex:168`): looks up the sampled starting position in
`selectArray`, scans `rankArray` for the target cache line `p`, and calls `cacheLineFastSelect`. -/
def strawmanSelectQuery {numBlocks : ℕ} (idx : StrawmanIndex numBlocks) (j : ℕ) :
    Option (Fin (512 * numBlocks)) :=
  let s := idx.selectArray.getD ((j - 1) / strawmanSigma) 0
  let p := blockScan (strawmanRankBound idx) numBlocks j (s / 512)
  if hp : p < numBlocks then
    let e := idx.rankArray ⟨p, hp⟩
    let bits' : BitString (numBlocks * 512) := idx.bits ∘ Fin.cast (Nat.mul_comm numBlocks 512)
    match cacheLineFastSelect (BitString.block bits' ⟨p, hp⟩) (j - e) with
    | some off => some ⟨512 * p + off.val, by omega⟩
    | none => none
  else
    none

/-- Correctness of the strawman rank-based select query (`main.tex:168`). -/
theorem strawmanSelectQuery_eq_select {numBlocks : ℕ} (V : BitString (512 * numBlocks))
    {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ BitString.weight V) :
    strawmanSelectQuery (StrawmanIndex.build V) j = some (select V j h1 hj) := by
  unfold strawmanSelectQuery
  set idx := StrawmanIndex.build V
  set bits' : BitString (numBlocks * 512) := V ∘ Fin.cast (Nat.mul_comm numBlocks 512)
  have hw' : j ≤ BitString.weight bits' := by
    rw [weight_comp_finCast]
    exact hj
  have hn1 : 0 < BitString.weight V := Nat.lt_of_lt_of_le h1 hj
  have hR : ∀ k ≤ numBlocks, strawmanRankBound idx k = rankBefore bits' (512 * k) := by
    intro k hk
    unfold strawmanRankBound
    rw [rankBefore_comp_finCast]
    by_cases hlt : k < numBlocks
    · simp only [hlt, ↓reduceDIte, idx, StrawmanIndex.build]
    · have heq : k = numBlocks := by omega
      subst heq
      simp only [lt_self_iff_false, ↓reduceDIte, idx, StrawmanIndex.build, rankBefore_self]
  have hs_lt : idx.selectArray.getD ((j - 1) / strawmanSigma) 0 < 512 * numBlocks := by
    have hidx_lt : (j - 1) / strawmanSigma < (BitString.weight V - 1) / strawmanSigma + 1 :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have hlen : idx.selectArray.length = (BitString.weight V - 1) / strawmanSigma + 1 := by
      simp only [idx, StrawmanIndex.build, hn1, ↓reduceDIte, List.length_ofFn]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simp only [idx, StrawmanIndex.build, hn1, ↓reduceDIte, List.getElem_ofFn]
    exact Fin.isLt _
  have hb0 : idx.selectArray.getD ((j - 1) / strawmanSigma) 0 / 512 ≤ numBlocks :=
    (Nat.div_lt_of_lt_mul hs_lt).le
  have hp_eq : blockScan (strawmanRankBound idx) numBlocks j
      (idx.selectArray.getD ((j - 1) / strawmanSigma) 0 / 512) =
      (select V j h1 hj).val / 512 := by
    rw [blockScan_eq_select_div (M := numBlocks) (B := 512) bits' hR (by omega) h1 hw' hb0,
      select_comp_finCast_val]
  have hp_lt : (select V j h1 hj).val / 512 < numBlocks :=
    Nat.div_lt_of_lt_mul (select V j h1 hj).isLt
  simp only [hp_eq, hp_lt, ↓reduceDIte]
  have hbounds := (select_div_eq_iff bits' (by omega : 0 < 512) h1 hw').mp (by
    rw [select_comp_finCast_val (hj := hj)])
  have he_eq : idx.rankArray ⟨(select V j h1 hj).val / 512, hp_lt⟩ =
      rankBefore bits' (512 * ((select V j h1 hj).val / 512)) := by
    change rankBefore V (512 * ((select V j h1 hj).val / 512)) = _
    rw [rankBefore_comp_finCast]
  have hr1 : 1 ≤ j - rankBefore bits' (512 * ((select V j h1 hj).val / 512)) := by omega
  have hrw : j - rankBefore bits' (512 * ((select V j h1 hj).val / 512)) ≤
      BitString.weight (BitString.block bits' ⟨(select V j h1 hj).val / 512, hp_lt⟩) := by
    have hms := rankBefore_mul_succ (m := numBlocks) (B := 512) bits'
      ⟨(select V j h1 hj).val / 512, hp_lt⟩
    dsimp only at hms
    omega
  have hbits_eq : idx.bits ∘ Fin.cast (Nat.mul_comm numBlocks 512) = bits' := rfl
  rw [he_eq, hbits_eq, cacheLineFastSelect_eq_some_select _ hr1 hrw]
  dsimp only
  congr 1
  apply Fin.ext
  have hblk := select_block_eq (m := numBlocks) (B := 512) bits'
    ⟨(select V j h1 hj).val / 512, hp_lt⟩ h1 hw' hbounds.1 hbounds.2
  rw [select_comp_finCast_val] at hblk
  exact hblk.symm

/-- Space overhead of the strawman data structure for `σ = 8192`:
`64 * n / 512 + 64 * n₁ / 8192 ≤ (17 / 128) * n ≤ 0.133 * n` (`main.tex:172`). -/
theorem strawmanOverhead_le {n n₁ : ℕ} (hn₁ : n₁ ≤ n) :
    (64 : ℚ) * (n : ℚ) / 512 + (64 : ℚ) * (n₁ : ℚ) / 8192 ≤ (17 / 128 : ℚ) * (n : ℚ) ∧
      (17 / 128 : ℚ) ≤ 133 / 1000 := by
  have hq : (n₁ : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hn₁
  constructor <;> linarith

/-- Two-level multi-level rank data structure with superblock size `2 ^ b` (`b ≥ 9`) and cache-line
size `512 = 2 ^ 9` (`main.tex:182-190`). -/
@[ext] structure TwoLevelRankIndex (b numSuperblocks : ℕ) where
  /-- Underlying bit vector of length `numSuperblocks * 2 ^ b`. -/
  bits : BitString (numSuperblocks * 2 ^ b)
  /-- High-level rank array: entry `k` stores the number of `1`-bits before bit `2 ^ b * k`. -/
  highRank : Fin numSuperblocks → ℕ
  /-- Low-level rank array: entry `j` stores the number of `1`-bits from the start of its
  superblock to bit `512 * j`. -/
  lowRank : Fin (numSuperblocks * 2 ^ (b - 9)) → ℕ

/-- Build the two-level rank data structure for `b ≥ 9` (`main.tex:185`). -/
def TwoLevelRankIndex.build {b numSuperblocks : ℕ} (_hb : 9 ≤ b)
    (V : BitString (numSuperblocks * 2 ^ b)) : TwoLevelRankIndex b numSuperblocks where
  bits := V
  highRank k := rankBefore V (2 ^ b * k.val)
  lowRank j :=
    rankBefore V (512 * j.val) - rankBefore V (2 ^ b * (512 * j.val / 2 ^ b))

/-- Every second-level rank entry is strictly less than `2 ^ b` and hence fits in `b` bits
(`main.tex:189`). -/
theorem twoLevelLowRank_lt_two_pow {b numSuperblocks : ℕ} (hb : 9 ≤ b)
    (V : BitString (numSuperblocks * 2 ^ b)) (j : Fin (numSuperblocks * 2 ^ (b - 9))) :
    (TwoLevelRankIndex.build hb V).lowRank j < 2 ^ b := by
  unfold TwoLevelRankIndex.build
  dsimp only
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have hmul_le : 2 ^ b * (512 * j.val / 2 ^ b) ≤ 512 * j.val :=
    Nat.mul_div_le (512 * j.val) (2 ^ b)
  have hsub := rankBefore_sub_le V hmul_le
  have hrem : 512 * j.val - 2 ^ b * (512 * j.val / 2 ^ b) = 512 * j.val % 2 ^ b := by
    have := Nat.div_add_mod (512 * j.val) (2 ^ b)
    omega
  rw [hrem] at hsub
  exact Nat.lt_of_le_of_lt hsub (Nat.mod_lt _ hpow)

/-- Arithmetic identity: for `9 ≤ b`,
`numSuperblocks * 2 ^ b = numSuperblocks * 2 ^ (b - 9) * 512`. -/
private theorem twoLevel_len_eq {b numSuperblocks : ℕ} (hb : 9 ≤ b) :
    numSuperblocks * 2 ^ b = numSuperblocks * 2 ^ (b - 9) * 512 := by
  have h512 : (512 : ℕ) = 2 ^ 9 := by norm_num
  rw [h512, Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hb]

/-- Two-level rank query (`main.tex:187`): sums `highRank`, `lowRank`, and the cache-line rank. -/
def twoLevelRankQuery {b numSuperblocks : ℕ} (hb : 9 ≤ b)
    (idx : TwoLevelRankIndex b numSuperblocks) (i : Fin (numSuperblocks * 2 ^ b)) : ℕ :=
  let hi : Fin numSuperblocks :=
    ⟨i.val / 2 ^ b,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm numSuperblocks (2 ^ b)))⟩
  let lo : Fin (numSuperblocks * 2 ^ (b - 9)) :=
    ⟨i.val / 512, Nat.div_lt_of_lt_mul (by
      have hlen := twoLevel_len_eq (numSuperblocks := numSuperblocks) hb
      have hiLt := i.isLt
      omega)⟩
  let off : Fin 512 := ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  let bits' : BitString (numSuperblocks * 2 ^ (b - 9) * 512) :=
    idx.bits ∘ Fin.cast (twoLevel_len_eq hb).symm
  idx.highRank hi + idx.lowRank lo + cacheLineRank (BitString.block bits' lo) off

/-- Correctness of the two-level rank query (`main.tex:187`). -/
theorem twoLevelRankQuery_eq_rank {b numSuperblocks : ℕ} (hb : 9 ≤ b)
    (V : BitString (numSuperblocks * 2 ^ b)) (i : Fin (numSuperblocks * 2 ^ b)) :
    twoLevelRankQuery hb (TwoLevelRankIndex.build hb V) i = rank V i.val := by
  unfold twoLevelRankQuery TwoLevelRankIndex.build
  dsimp only
  rw [cacheLineRank_eq_rank]
  have h512_dvd : 512 ∣ 2 ^ b := by
    refine ⟨2 ^ (b - 9), ?_⟩
    have h512 : (512 : ℕ) = 2 ^ 9 := by norm_num
    rw [h512, ← Nat.pow_add, Nat.add_comm, Nat.sub_add_cancel hb]
  obtain ⟨q, hq⟩ := h512_dvd
  have hdiv_eq : 512 * (i.val / 512) / 2 ^ b = i.val / 2 ^ b := by
    have hgen : ∀ x : ℕ, 512 * (x / 512) / 2 ^ b = x / 2 ^ b := fun x ↦ by
      rw [hq, Nat.mul_div_mul_left _ _ (by omega : 0 < 512), Nat.div_div_eq_div_mul]
    exact hgen i.val
  have hle_mul : 2 ^ b * (i.val / 2 ^ b) ≤ 512 * (i.val / 512) := by
    rw [← hdiv_eq]
    exact Nat.mul_div_le _ _
  have hmono : rankBefore V (2 ^ b * (i.val / 2 ^ b)) ≤ rankBefore V (512 * (i.val / 512)) :=
    rankBefore_mono V hle_mul
  rw [hdiv_eq, Nat.add_sub_cancel' hmono]
  set bits' : BitString (numSuperblocks * 2 ^ (b - 9) * 512) :=
    V ∘ Fin.cast (twoLevel_len_eq hb).symm
  have hlo : i.val / 512 < numSuperblocks * 2 ^ (b - 9) :=
    Nat.div_lt_of_lt_mul (by
      have hlen := twoLevel_len_eq (numSuperblocks := numSuperblocks) hb
      have hiLt := i.isLt
      omega)
  have hdecomp : 512 * (i.val / 512) + i.val % 512 = i.val := Nat.div_add_mod i.val 512
  have hblk := rank_block_add (m := numSuperblocks * 2 ^ (b - 9)) (B := 512) bits'
    ⟨i.val / 512, hlo⟩ ⟨i.val % 512, Nat.mod_lt _ (by omega)⟩
  rw [hdecomp, rankBefore_comp_finCast, rank_comp_finCast] at hblk
  exact hblk.symm

/-- Exact space usage (in bits) of the two-level rank arrays (`main.tex:189`):
`64 * (n / 2 ^ b) + b * (n / 512)`. -/
theorem twoLevelSpaceBits_eq {b numSuperblocks : ℕ} (hb : 9 ≤ b) :
    let n := numSuperblocks * 2 ^ b
    64 * numSuperblocks + b * (numSuperblocks * 2 ^ (b - 9)) =
      64 * (n / 2 ^ b) + b * (n / 512) := by
  dsimp only
  have hpow : 0 < 2 ^ b := Nat.pow_pos (by omega)
  have h1 : numSuperblocks * 2 ^ b / 2 ^ b = numSuperblocks := Nat.mul_div_cancel _ hpow
  have h2 : numSuperblocks * 2 ^ b / 512 = numSuperblocks * 2 ^ (b - 9) := by
    rw [twoLevel_len_eq hb, Nat.mul_div_cancel _ (by omega : 0 < 512)]
  rw [h1, h2]

end Baselines

end Papers.arxiv_2405_05214
