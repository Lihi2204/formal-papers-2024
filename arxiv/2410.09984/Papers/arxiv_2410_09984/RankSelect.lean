module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Asymptotically Optimal
   Representation of Palindromic Structure", arXiv:2410.09984v3,
   https://arxiv.org/abs/2410.09984v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Linear-Space Constant-Time Rank and Select

This module formalizes the `O(m)`-bit, `O(1)`-time bit-vector rank, select, and predecessor
structure referenced in Section 2 (`main.tex:232`, Jacobson 1989) and Section 5 (`main.tex:633`)
of Michael Itzhaki, *"Asymptotically Optimal Representation of Palindromic Structure"*
(`arXiv:2410.09984v3`).

Built directly over `Cslib.DataStructure.Dictionary.KickTree.FourRussians` (`rank1`, `select1`,
`popcount`) and `Cslib.BitString.equivFin`, the index uses direct tables for `m ≤ 64` and a
two-level sparse/dense Clark–Jacobson structure with block size `B = ⌊log₂ m⌋ / 2` for `m > 64`.

## Main definitions

* `Papers.«arxiv-2410.09984».specRank1`, `Papers.«arxiv-2410.09984».specPositions1`,
  `Papers.«arxiv-2410.09984».specSelect1`: semantic rank and select specifications on `Array Bool`.
* `Papers.«arxiv-2410.09984».RSSubGroup`, `Papers.«arxiv-2410.09984».RSGroup`,
  `Papers.«arxiv-2410.09984».RankSelect`: two-level Four-Russians rank/select index.
* `Papers.«arxiv-2410.09984».RankSelect.build`, `Papers.«arxiv-2410.09984».RankSelect.rank1`,
  `Papers.«arxiv-2410.09984».RankSelect.select1`, `Papers.«arxiv-2410.09984».RankSelect.pred1`,
  `Papers.«arxiv-2410.09984».RankSelect.bitSize`: construction, queries, and exact bit accounting.

## Main results

* `Papers.«arxiv-2410.09984».RankSelect.rank1_eq`: exact agreement with `specRank1`.
* `Papers.«arxiv-2410.09984».RankSelect.select1_eq`: exact agreement with `specSelect1`.
* `Papers.«arxiv-2410.09984».RankSelect.pred1_eq`: exact predecessor 1-bit lookup.
* `Papers.«arxiv-2410.09984».RankSelect.rank1Steps_le`,
  `Papers.«arxiv-2410.09984».RankSelect.select1Steps_le`,
  `Papers.«arxiv-2410.09984».RankSelect.pred1Steps_le`: worst-case `O(1)` lookup counts
  (`≤ 3`, `≤ 5`, and `≤ 8` table lookups including Four-Russians lookups).
* `Papers.«arxiv-2410.09984».RankSelect.bitSize_le`: linear space bound `≤ 64 * m + 64` bits.
-/

public section

namespace Papers.arxiv_2410_09984

open Cslib.BitString
open Cslib.DataStructure.Dictionary.KickTree

/-! ## Arithmetic helpers -/

private theorem sq_le_two_mul_two_pow (B : ℕ) : B ^ 2 ≤ 2 * 2 ^ B := by
  induction B with
  | zero => decide
  | succ B ih =>
    rcases B with _ | _ | _ | B
    · decide
    · decide
    · decide
    · have hpow : 2 * 2 ^ (B + 1 + 1 + 1 + 1) = 2 * (2 * 2 ^ (B + 1 + 1 + 1)) := by
        rw [Nat.pow_succ]; ring
      have hsq : (B + 1 + 1 + 1 + 1) ^ 2 ≤ 2 * (B + 1 + 1 + 1) ^ 2 := by
        have h1 : (B + 1 + 1 + 1 + 1) ^ 2 = B * B + 8 * B + 16 := by ring
        have h2 : (B + 1 + 1 + 1) ^ 2 = B * B + 6 * B + 9 := by ring
        omega
      omega

private theorem clog_sq_le_two_mul (B : ℕ) (hB : 1 ≤ B) : (Nat.clog 2 B) ^ 2 ≤ 2 * B := by
  rcases Nat.eq_or_lt_of_le hB with rfl | hB2
  · decide
  · set c := Nat.clog 2 B
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have := Nat.le_pow_clog Nat.one_lt_two B
      rw [show Nat.clog 2 B = 0 from hc0, pow_zero] at this
      omega
    have hlt : 2 ^ (c - 1) < B := by
      by_contra hge
      have hle : c ≤ c - 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (Nat.le_of_not_lt hge)
      omega
    have hstep : ∀ t : ℕ, (t + 1) ^ 2 ≤ 2 * (2 ^ t + 1) := by
      intro t
      induction t with
      | zero => decide
      | succ t iht =>
        rcases t with _ | _ | _ | t
        · decide
        · decide
        · decide
        · have h1 : (t + 1 + 1 + 1 + 1 + 1) ^ 2 = t * t + 10 * t + 25 := by ring
          have h2 : (t + 1 + 1 + 1 + 1) ^ 2 = t * t + 8 * t + 16 := by ring
          have hpow : 2 ^ (t + 1 + 1 + 1 + 1) = 2 * 2 ^ (t + 1 + 1 + 1) := by
            rw [Nat.pow_succ]; ring
          omega
    have hmain := hstep (c - 1)
    rw [Nat.sub_add_cancel hc_pos] at hmain
    omega

/-! ## Semantic rank/select specifications and bit-block packing -/

/-- Semantic prefix 1-bit rank: count of `true` entries of `v` at `0 ≤ t < min i v.size`. -/
def specRank1 (v : Array Bool) (i : ℕ) : ℕ :=
  ((List.range (min i v.size)).filter (fun t ↦ v.getD t false)).length

/-- Strictly increasing list of all 1-bit positions in `v`. -/
def specPositions1 (v : Array Bool) : List ℕ :=
  (List.range v.size).filter (fun t ↦ v.getD t false)

/-- Semantic 0-indexed `select1`: position of the `r`-th 1-bit in `v` (`none` if fewer than `r + 1`
ones exist). -/
def specSelect1 (v : Array Bool) (r : ℕ) : Option ℕ :=
  (specPositions1 v)[r]?

/-- Pack block `b` of width `B` from `v : Array Bool` into `Fin (2 ^ B)` via
`Cslib.BitString.equivFin`. -/
def packBlock (v : Array Bool) (B b : ℕ) : Fin (2 ^ B) :=
  Cslib.BitString.equivFin B (fun j : Fin B ↦ v.getD (b * B + j.val) false)

private theorem testBit_packBlock (v : Array Bool) (B b : ℕ) (j : Fin B) :
    (packBlock v B b : ℕ).testBit j.val = v.getD (b * B + j.val) false :=
  Cslib.BitString.testBit_equivFin _ j

/-- Read a `B`-bit window starting at arbitrary bit offset `p` from at most **2 adjacent blocks**
of `blocks : Array (Fin (2 ^ B))` in `O(1)` time. -/
def readWindow (B : ℕ) (blocks : Array (Fin (2 ^ B))) (p : ℕ) : Fin (2 ^ B) :=
  let b := p / B
  let off := p % B
  let lo : ℕ := (blocks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩).val
  let hi : ℕ := (blocks.getD (b + 1) ⟨0, Nat.pow_pos Nat.two_pos⟩).val
  ⟨((lo >>> off) ||| (hi <<< (B - off))) % 2 ^ B, Nat.mod_lt _ (Nat.pow_pos Nat.two_pos)⟩

private theorem testBit_readWindow {v : Array Bool} {B : ℕ} (hB : 0 < B)
    (blocks : Array (Fin (2 ^ B)))
    (hblocks : ∀ b, (blocks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩).val =
      if b < (v.size + B - 1) / B then (packBlock v B b).val else 0)
    (p : ℕ) (j : Fin B) :
    (readWindow B blocks p : ℕ).testBit j.val = v.getD (p + j.val) false := by
  simp only [readWindow, Nat.testBit_mod_two_pow, j.isLt, decide_true, Bool.true_and,
    Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  set b := p / B
  set off := p % B
  have hoff : off < B := Nat.mod_lt p hB
  have hp_eq : b * B + off = p := by
    have := Nat.div_add_mod p B
    rw [Nat.mul_comm] at this
    exact this
  have hget_block : ∀ b' (t : ℕ), t < B →
      (blocks.getD b' ⟨0, Nat.pow_pos Nat.two_pos⟩).val.testBit t =
        v.getD (b' * B + t) false := by
    intro b' t ht
    rw [hblocks b']
    split_ifs with hb'
    · exact testBit_packBlock v B b' ⟨t, ht⟩
    · simp only [Nat.zero_testBit]
      have hge : v.size ≤ b' * B + t := by
        have h1 : (v.size + B - 1) / B ≤ b' := Nat.le_of_not_lt hb'
        have h2 : v.size ≤ ((v.size + B - 1) / B) * B := by
          have hdiv := Nat.div_add_mod (v.size + B - 1) B
          have hmod := Nat.mod_lt (v.size + B - 1) hB
          rw [Nat.mul_comm] at hdiv
          omega
        have h3 : ((v.size + B - 1) / B) * B ≤ b' * B := Nat.mul_le_mul_right B h1
        omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge, Option.getD_none]
  by_cases hsum : off + j.val < B
  · have hlt_ge : ¬ (B - off ≤ j.val) := by omega
    simp only [hlt_ge, decide_false, Bool.false_and, Bool.or_false]
    rw [hget_block b (off + j.val) hsum, show b * B + (off + j.val) = p + j.val by omega]
  · have hge_sub : B - off ≤ j.val := by omega
    have hlo_false : (blocks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩).val.testBit (off + j.val) =
        false :=
      Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (blocks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩).isLt
          (Nat.pow_le_pow_right Nat.two_pos (by omega)))
    simp only [hlo_false, hge_sub, decide_true, Bool.true_and, Bool.false_or]
    rw [hget_block (b + 1) (j.val - (B - off)) (by omega)]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Two-level `RankSelect` data structure -/

/-- Level-2 sub-group inside a dense Level-1 group of `RankSelect`. -/
structure RSSubGroup where
  /-- Offset of this sub-group's first 1-bit relative to its parent group's `firstPos`. -/
  startOff : ℕ
  /-- `true` if `span₂ ≥ B` (explicit offsets stored in `offsets`); `false` if `span₂ < B`
  (resolved directly via `FourRussians.select1` on a `B`-bit window from `blocks`). -/
  isMedium : Bool
  /-- Explicit offsets from parent `firstPos` (length `≤ w₂` when `isMedium = true`, empty else). -/
  offsets : Array ℕ

/-- Level-1 group of `B` consecutive 1-bits in `RankSelect`. -/
structure RSGroup where
  /-- Position in `[0, m)` of this group's first 1-bit. -/
  firstPos : ℕ
  /-- `true` if `span ≥ B * w` (explicit positions in `positions`); `false` if dense. -/
  isSparse : Bool
  /-- Explicit 1-bit positions (length `≤ B` when `isSparse = true`, empty else). -/
  positions : Array ℕ
  /-- Level-2 sub-groups of `w₂` consecutive 1-bits (non-empty only when `isSparse = false`). -/
  subGroups : Array RSSubGroup

/-- **Linear-space, `O(1)`-time Rank/Select index** (Jacobson 1989 / Clark 1996, Section 2,
`main.tex:232`), built over `Cslib.DataStructure.Dictionary.KickTree.FourRussians`. -/
structure RankSelect where
  /-- Length `m` of the indexed bit-vector `v`. -/
  len : ℕ
  /-- Total number of 1-bits in `v`. -/
  totalOnes : ℕ
  /-- Block width `B = (Nat.log 2 m) / 2` (for `m > 64`; `1` for `m ≤ 64`). -/
  blockWidth : ℕ
  /-- Word width `w = Nat.clog 2 (m + 1)` (for `m > 64`). -/
  wordWidth : ℕ
  /-- Sub-group width `w₂ = Nat.clog 2 (B * w + 1)` (for `m > 64`). -/
  subWordWidth : ℕ
  /-- Direct rank table for `m ≤ 64` (empty for `m > 64`). -/
  directRank : Array ℕ
  /-- Direct select table for `m ≤ 64` (empty for `m > 64`). -/
  directSelect : Array ℕ
  /-- Bit-packed blocks of width `B` (`m > 64`). -/
  blocks : Array (Fin (2 ^ blockWidth))
  /-- Cumulative 1-bit count before each block `b` (`m > 64`). -/
  blockRanks : Array ℕ
  /-- Level-1 groups for `select1` (`m > 64`). -/
  groups : Array RSGroup

private def buildSubGroup (pos : Array ℕ) (B w₂ firstPos gStart gEnd s : ℕ) : RSSubGroup :=
  let sStart := gStart + s * w₂
  let sEnd := min gEnd (sStart + w₂)
  let pFirst := pos.getD sStart 0
  let pLast := pos.getD (sEnd - 1) 0
  let startOff := pFirst - firstPos
  let span := pLast - pFirst + 1
  if B ≤ span then
    let offs := Array.ofFn (fun t : Fin (sEnd - sStart) ↦ pos.getD (sStart + t.val) 0 - firstPos)
    { startOff := startOff, isMedium := true, offsets := offs }
  else
    { startOff := startOff, isMedium := false, offsets := #[] }

private def buildGroup (pos : Array ℕ) (B w w₂ g : ℕ) : RSGroup :=
  let gStart := g * B
  let gEnd := min pos.size (gStart + B)
  let pFirst := pos.getD gStart 0
  let pLast := pos.getD (gEnd - 1) 0
  let span := pLast - pFirst + 1
  if B * w ≤ span then
    let ps := Array.ofFn (fun t : Fin (gEnd - gStart) ↦ pos.getD (gStart + t.val) 0)
    { firstPos := pFirst, isSparse := true, positions := ps, subGroups := #[] }
  else
    let numSub := (gEnd - gStart + w₂ - 1) / w₂
    let subs := Array.ofFn (fun s : Fin numSub ↦ buildSubGroup pos B w₂ pFirst gStart gEnd s.val)
    { firstPos := pFirst, isSparse := false, positions := #[], subGroups := subs }

private def RankSelect.buildSmall (v : Array Bool) : RankSelect :=
  let m := v.size
  let pos := (specPositions1 v).toArray
  let dRank := Array.ofFn (fun i : Fin (m + 1) ↦ specRank1 v i.val)
  { len := m, totalOnes := pos.size, blockWidth := 1, wordWidth := 7, subWordWidth := 1,
    directRank := dRank, directSelect := pos, blocks := #[], blockRanks := #[], groups := #[] }

private def RankSelect.buildLarge (v : Array Bool) : RankSelect :=
  let m := v.size
  let pos := (specPositions1 v).toArray
  let K := pos.size
  let B := (Nat.log 2 m) / 2
  let w := Nat.clog 2 (m + 1)
  let w₂ := Nat.clog 2 (B * w + 1)
  let numBlocks := (m + B - 1) / B
  let blks := Array.ofFn (fun b : Fin numBlocks ↦ packBlock v B b.val)
  let bRanks := Array.ofFn (fun b : Fin (numBlocks + 1) ↦ specRank1 v (b.val * B))
  let numGroups := (K + B - 1) / B
  let grps := Array.ofFn (fun g : Fin numGroups ↦ buildGroup pos B w w₂ g.val)
  { len := m, totalOnes := K, blockWidth := B, wordWidth := w, subWordWidth := w₂,
    directRank := #[], directSelect := #[], blocks := blks, blockRanks := bRanks,
    groups := grps }

/-- Build a `RankSelect` index for `v : Array Bool`. -/
def RankSelect.build (v : Array Bool) : RankSelect :=
  if v.size ≤ 64 then RankSelect.buildSmall v else RankSelect.buildLarge v

/-- **O(1)-time `rank1` query**: number of 1-bits in positions `< min i rs.len`. -/
def RankSelect.rank1 (rs : RankSelect) (i : ℕ) : ℕ :=
  if rs.len ≤ 64 then
    rs.directRank.getD (min i rs.len) rs.totalOnes
  else if rs.len ≤ i then
    rs.totalOnes
  else
    let B := rs.blockWidth
    let b := i / B
    let off := i % B
    let blk := rs.blocks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩
    if hoff : off < B + 1 then
      rs.blockRanks.getD b 0 + FourRussians.rank1 B blk ⟨off, hoff⟩
    else 0

/-- Number of table lookups performed by `RankSelect.rank1` (`≤ 3`, including block read,
block prefix rank read, and `FourRussians.rank1` table lookup). -/
def RankSelect.rank1Steps (rs : RankSelect) (i : ℕ) : ℕ :=
  if rs.len ≤ 64 then 1
  else if rs.len ≤ i then 1
  else 3

/-- **O(1)-time `select1` query**: position of the 0-indexed `r`-th 1-bit (`none` if
`r ≥ rs.totalOnes`). -/
def RankSelect.select1 (rs : RankSelect) (r : ℕ) : Option ℕ :=
  if rs.totalOnes ≤ r then none
  else if rs.len ≤ 64 then
    rs.directSelect[r]?
  else
    let B := rs.blockWidth
    let w₂ := rs.subWordWidth
    let g := r / B
    let rem₁ := r % B
    match rs.groups[g]? with
    | none => none
    | some grp =>
      if grp.isSparse then
        grp.positions[rem₁]?
      else
        let s := rem₁ / w₂
        let rem₂ := rem₁ % w₂
        match grp.subGroups[s]? with
        | none => none
        | some sub =>
          if sub.isMedium then
            (sub.offsets[rem₂]?).map (fun off ↦ grp.firstPos + off)
          else
            let p₀ := grp.firstPos + sub.startOff
            let win := readWindow B rs.blocks p₀
            (FourRussians.select1 B win rem₂).map (fun off ↦ p₀ + off.val)

/-- Number of table lookups performed by `RankSelect.select1` (`≤ 5`, counting group lookup,
sub-group lookup, two block reads for `readWindow`, and `FourRussians.select1` lookup). -/
def RankSelect.select1Steps (rs : RankSelect) (r : ℕ) : ℕ :=
  if rs.totalOnes ≤ r then 1
  else if rs.len ≤ 64 then 1
  else
    let B := rs.blockWidth
    let w₂ := rs.subWordWidth
    match rs.groups[r / B]? with
    | none => 1
    | some grp =>
      if grp.isSparse then 2
      else
        match grp.subGroups[(r % B) / w₂]? with
        | none => 2
        | some sub => if sub.isMedium then 3 else 5

/-- **O(1)-time predecessor query `pred1`**: returns `some (p, r)` where `p ≤ u` is the largest
1-bit position at or before `u` and `r = specRank1 v p` is its 0-indexed rank (`none` if no 1-bit
occurs at or before `u`). -/
def RankSelect.pred1 (rs : RankSelect) (u : ℕ) : Option (ℕ × ℕ) :=
  let cnt := rs.rank1 (u + 1)
  if cnt = 0 then none
  else (rs.select1 (cnt - 1)).map (fun p ↦ (p, cnt - 1))

/-- Number of table lookups performed by `RankSelect.pred1` (`≤ 8`). -/
def RankSelect.pred1Steps (rs : RankSelect) (u : ℕ) : ℕ :=
  let cnt := rs.rank1 (u + 1)
  rs.rank1Steps (u + 1) + if cnt = 0 then 0 else rs.select1Steps (cnt - 1)

/-- Exact bit-space size of `RankSelect`, accounting for scalar headers, top-level table pointers,
bit-packed blocks, block prefix ranks, Four Russians `rank1` and `select1` lookup tables,
Level-1 group headers + ragged-array pointers and sparse arrays, and Level-2 sub-group headers +
ragged-array offsets and medium arrays. -/
def RankSelect.bitSize (rs : RankSelect) : ℕ :=
  if rs.len ≤ 64 then
    49 + rs.directRank.size * 7 + rs.directSelect.size * 7
  else
    let B := rs.blockWidth
    let w := rs.wordWidth
    let w₂ := rs.subWordWidth
    rs.blocks.size * B + rs.blockRanks.size * w + 9 * w +
      2 ^ B * (2 * B + 1) * B +
      rs.groups.foldl (fun acc grp ↦
        acc + (2 * w + 1) +
          if grp.isSparse then grp.positions.size * w
          else grp.subGroups.foldl (fun acc₂ sub ↦
            acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) 0

theorem RankSelect.rank1Steps_le (rs : RankSelect) (i : ℕ) : rs.rank1Steps i ≤ 3 := by
  simp only [RankSelect.rank1Steps]
  by_cases h1 : rs.len ≤ 64
  · simp only [h1, ↓reduceIte]; omega
  · by_cases h2 : rs.len ≤ i <;> simp only [h1, h2, ↓reduceIte] <;> omega

theorem RankSelect.select1Steps_le (rs : RankSelect) (r : ℕ) : rs.select1Steps r ≤ 5 := by
  simp only [RankSelect.select1Steps]
  split_ifs
  · omega
  · omega
  · cases h1 : rs.groups[r / rs.blockWidth]? with
    | none => dsimp only; omega
    | some grp =>
      dsimp only
      split_ifs
      · omega
      · cases h2 : grp.subGroups[(r % rs.blockWidth) / rs.subWordWidth]? with
        | none => dsimp only; omega
        | some sub => dsimp only; split_ifs <;> omega

theorem RankSelect.pred1Steps_le (rs : RankSelect) (u : ℕ) : rs.pred1Steps u ≤ 8 := by
  simp only [RankSelect.pred1Steps]
  have h1 := rs.rank1Steps_le (u + 1)
  split_ifs
  · omega
  · have h2 := rs.select1Steps_le (rs.rank1 (u + 1) - 1)
    omega

/-! ### Correctness and space proofs for `RankSelect` -/

private theorem specPositions1_pairwise_lt (v : Array Bool) :
    (specPositions1 v).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem specPositions1_nodup (v : Array Bool) : (specPositions1 v).Nodup :=
  (specPositions1_pairwise_lt v).imp ne_of_lt

private theorem specRank1_eq_filter_positions (v : Array Bool) (i : ℕ) :
    specRank1 v i = ((specPositions1 v).filter (fun t ↦ t < i)).length := by
  simp only [specRank1, specPositions1]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← List.toFinset_card_of_nodup ((List.nodup_range.filter _).filter _)]
  congr 1
  ext t
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.lt_min]
  tauto

private theorem specRank1_of_ge (v : Array Bool) {i : ℕ} (hi : v.size ≤ i) :
    specRank1 v i = (specPositions1 v).length := by
  simp only [specRank1, specPositions1, Nat.min_eq_right hi]

private theorem specRank1_add (v : Array Bool) {a b : ℕ} (hab : a + b ≤ v.size) :
    specRank1 v (a + b) =
      specRank1 v a + ((List.range b).filter (fun j ↦ v.getD (a + j) false)).length := by
  simp only [specRank1, Nat.min_eq_left hab, Nat.min_eq_left (by omega : a ≤ v.size)]
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map, List.length_map]
  rfl

private theorem specRank1_select1 {v : Array Bool} {r p : ℕ} (h : specSelect1 v r = some p) :
    p < v.size ∧ v.getD p false = true ∧ specRank1 v p = r := by
  simp only [specSelect1] at h
  have hmem := List.mem_of_getElem? h
  simp only [specPositions1, List.mem_filter, List.mem_range] at hmem
  refine ⟨hmem.1, hmem.2, ?_⟩
  rw [specRank1_eq_filter_positions]
  have haux : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ {r p : ℕ}, l[r]? = some p →
      (l.filter (fun t ↦ decide (t < p))).length = r := by
    intro l hl
    induction l with
    | nil => intro r p h; simp only [List.getElem?_nil] at h; cases h
    | cons a as ih =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.mp hl
      intro r p hr
      cases r with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
        subst hr
        simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnil : as.filter (fun t ↦ decide (t < a)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy
          have := ha y hy
          simp only [decide_eq_true_eq]
          omega
        rw [hnil, List.length_nil]
      | succ r =>
        simp only [List.getElem?_cons_succ] at hr
        have hap : a < p := ha p (List.mem_of_getElem? hr)
        simp only [List.filter_cons, hap, decide_true, ↓reduceIte, List.length_cons]
        rw [ih has hr]
  exact haux (specPositions1 v) (specPositions1_pairwise_lt v) h

private theorem eq_of_testBit_of_rank1_eq {B : ℕ} (w : Fin (2 ^ B)) {a b : Fin B}
    (ha : w.val.testBit a.val = true) (hb : w.val.testBit b.val = true)
    (hr : FourRussians.rank1 B w ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ =
      FourRussians.rank1 B w ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩) :
    a = b := by
  have hlt_imp : ∀ x y : Fin B, x.val < y.val → w.val.testBit x.val = true →
      FourRussians.rank1 B w ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩ <
        FourRussians.rank1 B w ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ := by
    intro x y hxy hx
    simp only [FourRussians.rank1]
    have hsplit : List.range y.val =
        List.range x.val ++ (List.range (y.val - x.val)).map (x.val + ·) := by
      rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt hxy)]
    rw [hsplit, List.filter_append, List.length_append]
    have hpos : 0 < (((List.range (y.val - x.val)).map (x.val + ·)).filter
        (fun i ↦ w.val.testBit i)).length := by
      have hmem : x.val ∈ ((List.range (y.val - x.val)).map (x.val + ·)).filter
          (fun i ↦ w.val.testBit i) := by
        rw [List.mem_filter, List.mem_map]
        exact ⟨⟨0, List.mem_range.mpr (by omega), Nat.add_zero _⟩, hx⟩
      exact List.length_pos_of_mem hmem
    omega
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with h1 | h2 | h3
  · have := hlt_imp a b h1 ha; omega
  · exact h2
  · have := hlt_imp b a h3 hb; omega

/-- **Correctness of `RankSelect.rank1`**: matches `specRank1 v i` for every `i : ℕ`. -/
theorem RankSelect.rank1_eq (v : Array Bool) (i : ℕ) :
    (RankSelect.build v).rank1 i = specRank1 v i := by
  by_cases hm : v.size ≤ 64
  · have hbuild : RankSelect.build v = RankSelect.buildSmall v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild]
    simp only [RankSelect.buildSmall, RankSelect.rank1, hm, ↓reduceIte]
    rw [Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; omega),
      Option.getD_some, Array.getElem_ofFn]
    simp only [specRank1, Nat.min_eq_left (Nat.min_le_right i v.size)]
  · have hbuild : RankSelect.build v = RankSelect.buildLarge v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild]
    unfold RankSelect.rank1 RankSelect.buildLarge
    dsimp only
    simp only [hm, ↓reduceIte]
    by_cases hi : v.size ≤ i
    · simp only [hi, ↓reduceIte, List.size_toArray]
      exact (specRank1_of_ge v hi).symm
    · simp only [hi, ↓reduceIte]
      set B := (Nat.log 2 v.size) / 2
      have hlog6 : 6 ≤ Nat.log 2 v.size :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
      have hB_pos : 0 < B := by omega
      have hoff_lt : i % B < B := Nat.mod_lt i hB_pos
      have hoff_succ : i % B < B + 1 := Nat.lt_succ_of_lt hoff_lt
      have hoff_succ' : i % (Nat.log 2 v.size / 2) < Nat.log 2 v.size / 2 + 1 := hoff_succ
      simp only [hoff_succ', ↓reduceDIte]
      have hb_lt : i / B < (v.size + B - 1) / B := by
        rw [Nat.lt_div_iff_mul_lt (by omega : 0 < B)]
        have h1 : (i / B) * B ≤ i := Nat.div_mul_le_self i B
        omega
      have hblk_rank : (Array.ofFn (fun b : Fin ((v.size + B - 1) / B + 1) ↦
          specRank1 v (b.val * B))).getD (i / B) 0 = specRank1 v ((i / B) * B) := by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; omega),
          Option.getD_some, Array.getElem_ofFn]
      have hblk : (Array.ofFn (fun b : Fin ((v.size + B - 1) / B) ↦
          packBlock v B b.val)).getD (i / B) ⟨0, Nat.pow_pos Nat.two_pos⟩ =
          packBlock v B (i / B) := by
        rw [Array.getD_eq_getD_getElem?,
          Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hb_lt),
          Option.getD_some, Array.getElem_ofFn]
      rw [hblk_rank, hblk]
      have hi_eq : (i / B) * B + i % B = i := by
        have := Nat.div_add_mod i B
        rw [Nat.mul_comm] at this
        exact this
      conv_rhs => rw [← hi_eq]
      rw [specRank1_add v (by omega)]
      congr 1
      simp only [FourRussians.rank1]
      congr 1
      refine List.filter_congr fun j hj ↦ ?_
      have hj_lt : j < B := lt_trans (List.mem_range.mp hj) hoff_lt
      exact testBit_packBlock v B (i / B) ⟨j, hj_lt⟩

/-- **Correctness of `RankSelect.select1`**: matches `specSelect1 v r` for every `r : ℕ`. -/
theorem RankSelect.select1_eq (v : Array Bool) (r : ℕ) :
    (RankSelect.build v).select1 r = specSelect1 v r := by
  set pos := (specPositions1 v).toArray
  have hpos_size : pos.size = (specPositions1 v).length := List.size_toArray
  by_cases hm : v.size ≤ 64
  · have hbuild : RankSelect.build v = RankSelect.buildSmall v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild]
    simp only [RankSelect.buildSmall, RankSelect.select1, specSelect1]
    by_cases hr : pos.size ≤ r
    · simp only [pos] at hr
      simp only [hr, ↓reduceIte]
      exact (List.getElem?_eq_none (by rw [← hpos_size]; exact hr)).symm
    · simp only [pos] at hr
      simp only [hr, hm, ↓reduceIte]
      have hr_lt : r < pos.size := Nat.lt_of_not_ge hr
      rw [Array.getElem?_eq_getElem hr_lt, List.getElem?_eq_getElem (by omega)]
      rfl
  · have hbuild : RankSelect.build v = RankSelect.buildLarge v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild]
    simp only [RankSelect.buildLarge, RankSelect.select1, specSelect1]
    by_cases hr : pos.size ≤ r
    · simp only [pos] at hr
      simp only [hr, ↓reduceIte]
      exact (List.getElem?_eq_none (by rw [← hpos_size]; exact hr)).symm
    · simp only [pos] at hr
      simp only [hr, hm, ↓reduceIte]
      have hr_lt : r < pos.size := Nat.lt_of_not_ge hr
      have hspec_eq : (specPositions1 v)[r]? = some (pos[r]'hr_lt) := by
        rw [List.getElem?_eq_getElem (by omega)]
        rfl
      rw [hspec_eq]
      set B := (Nat.log 2 v.size) / 2
      set w := Nat.clog 2 (v.size + 1)
      set w₂ := Nat.clog 2 (B * w + 1)
      have hlog6 : 6 ≤ Nat.log 2 v.size :=
        (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
      have hB_pos : 0 < B := by omega
      have hw_pos : 0 < w := by
        have h1 := Nat.le_pow_clog Nat.one_lt_two (v.size + 1)
        by_contra h0; have : w = 0 := by omega
        rw [show Nat.clog 2 (v.size + 1) = 0 from this, pow_zero] at h1; omega
      have hw₂_pos : 0 < w₂ := by
        have hbw : 1 ≤ B * w := Nat.mul_pos hB_pos hw_pos
        have h1 := Nat.le_pow_clog Nat.one_lt_two (B * w + 1)
        by_contra h0; have : w₂ = 0 := by omega
        rw [show Nat.clog 2 (B * w + 1) = 0 from this, pow_zero] at h1; omega
      have hg_lt : r / B < (pos.size + B - 1) / B := by
        rw [Nat.lt_div_iff_mul_lt hB_pos]
        have := Nat.div_mul_le_self r B
        omega
      rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hg_lt),
        Array.getElem_ofFn]
      have hgetD_pos : ∀ t (ht : t < pos.size), pos.getD t 0 = pos[t]'ht := fun t ht ↦ by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht, Option.getD_some]
      have hgStart_lt : r / B * B < pos.size := by
        have := Nat.div_mul_le_self r B; omega
      have hrem1_lt : r % B < min pos.size (r / B * B + B) - r / B * B := by
        have h1 := Nat.div_add_mod r B
        have h2 := Nat.mod_lt r hB_pos
        rw [Nat.mul_comm] at h1
        omega
      have hr_decomp : r / B * B + r % B = r := by
        have := Nat.div_add_mod r B; rw [Nat.mul_comm] at this; exact this
      set gStart := r / B * B
      set gEnd := min pos.size (gStart + B)
      set firstPos := pos.getD gStart 0
      set lastPos := pos.getD (gEnd - 1) 0
      by_cases hsparse : B * w ≤ lastPos - firstPos + 1
      · have hbg : buildGroup pos B w w₂ (r / B) =
            { firstPos := firstPos, isSparse := true,
              positions := Array.ofFn (fun t : Fin (gEnd - gStart) ↦ pos.getD (gStart + t.val) 0),
              subGroups := #[] } := by
          simp only [buildGroup, gStart, gEnd, firstPos, lastPos] at hsparse ⊢
          simp only [hsparse, ↓reduceIte]
        rw [hbg]
        simp only [↓reduceIte]
        rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hrem1_lt),
          Array.getElem_ofFn, hr_decomp, hgetD_pos r hr_lt]
      · set numSub := (gEnd - gStart + w₂ - 1) / w₂
        have hbg : buildGroup pos B w w₂ (r / B) =
            { firstPos := firstPos, isSparse := false, positions := #[],
              subGroups := Array.ofFn (fun s : Fin numSub ↦
                buildSubGroup pos B w₂ firstPos gStart gEnd s.val) } := by
          simp only [buildGroup, gStart, gEnd, firstPos, lastPos, numSub] at hsparse ⊢
          simp only [hsparse, ↓reduceIte]
        rw [hbg]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hs_lt : r % B / w₂ < numSub := by
          dsimp only [numSub]
          rw [Nat.lt_div_iff_mul_lt hw₂_pos]
          have := Nat.div_mul_le_self (r % B) w₂
          omega
        rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hs_lt),
          Array.getElem_ofFn]
        set sStart := gStart + r % B / w₂ * w₂
        set sEnd := min gEnd (sStart + w₂)
        have hr_decomp2 : sStart + r % B % w₂ = r := by
          have h1 := Nat.div_add_mod (r % B) w₂
          rw [Nat.mul_comm] at h1
          omega
        have hrem2_lt : r % B % w₂ < sEnd - sStart := by
          have h2 := Nat.mod_lt (r % B) hw₂_pos
          omega
        have hpos_mono : ∀ i j (hi : i < pos.size) (hj : j < pos.size), i ≤ j →
            pos[i]'hi ≤ pos[j]'hj := by
          intro i j hi hj hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · exact le_of_lt (List.pairwise_iff_getElem.mp (specPositions1_pairwise_lt v) i j
              (by omega) (by omega) hlt)
        have hfirst_le_sStart : firstPos ≤ pos[sStart]'(by omega) := by
          rw [show firstPos = pos[gStart]'hgStart_lt from hgetD_pos gStart hgStart_lt]
          exact hpos_mono gStart sStart hgStart_lt (by omega) (by omega)
        have hsStart_le_r : pos[sStart]'(by omega) ≤ pos[r]'hr_lt :=
          hpos_mono sStart r (by omega) hr_lt (by omega)
        by_cases hmed : B ≤ pos.getD (sEnd - 1) 0 - pos.getD sStart 0 + 1
        · have hbs : buildSubGroup pos B w₂ firstPos gStart gEnd (r % B / w₂) =
              { startOff := pos.getD sStart 0 - firstPos, isMedium := true,
                offsets := Array.ofFn (fun t : Fin (sEnd - sStart) ↦
                  pos.getD (sStart + t.val) 0 - firstPos) } := by
            simp only [buildSubGroup, sStart, sEnd] at hmed ⊢
            simp only [hmed, ↓reduceIte]
          rw [hbs]
          simp only [↓reduceIte]
          rw [Array.getElem?_eq_getElem (by simp only [Array.size_ofFn]; exact hrem2_lt),
            Array.getElem_ofFn, Option.map_some, hr_decomp2, hgetD_pos r hr_lt]
          congr 1
          omega
        · have hbs : buildSubGroup pos B w₂ firstPos gStart gEnd (r % B / w₂) =
              { startOff := pos.getD sStart 0 - firstPos, isMedium := false, offsets := #[] } := by
            simp only [buildSubGroup, sStart, sEnd] at hmed ⊢
            simp only [hmed, ↓reduceIte]
          rw [hbs]
          simp only [Bool.false_eq_true, ↓reduceIte]
          set p₀ := firstPos + (pos.getD sStart 0 - firstPos)
          have hp₀_eq : p₀ = pos[sStart]'(by omega) := by
            simp only [p₀, hgetD_pos sStart (by omega)]
            omega
          have hlast_ge_r : pos[r]'hr_lt ≤ pos[sEnd - 1]'(by omega) :=
            hpos_mono r (sEnd - 1) hr_lt (by omega) (by omega)
          have hoff_lt_B : pos[r]'hr_lt - p₀ < B := by
            rw [hgetD_pos sStart (by omega), hgetD_pos (sEnd - 1) (by omega)] at hmed
            omega
          set blks := Array.ofFn (fun b : Fin ((v.size + B - 1) / B) ↦ packBlock v B b.val)
          have hblks_spec : ∀ b, (blks.getD b ⟨0, Nat.pow_pos Nat.two_pos⟩).val =
              if b < (v.size + B - 1) / B then (packBlock v B b).val else 0 := by
            intro b
            rw [Array.getD_eq_getD_getElem?]
            by_cases hb : b < (v.size + B - 1) / B
            · rw [Array.getElem?_eq_getElem (by simp only [blks, Array.size_ofFn]; exact hb),
                Option.getD_some, Array.getElem_ofFn]
              simp only [hb, ↓reduceIte]
            · rw [Array.getElem?_eq_none (by simp only [blks, Array.size_ofFn]; omega),
                Option.getD_none]
              simp only [hb, ↓reduceIte]
          set win := readWindow B blks p₀
          have hwin_bit : ∀ j : Fin B, win.val.testBit j.val = v.getD (p₀ + j.val) false :=
            testBit_readWindow hB_pos blks hblks_spec p₀
          have hspec_sStart := specRank1_select1 (v := v) (r := sStart) (p := p₀) (by
            simp only [specSelect1,
              List.getElem?_eq_getElem (by omega : sStart < (specPositions1 v).length)]
            rw [hp₀_eq]; rfl)
          have hspec_r := specRank1_select1 (v := v) (r := r) (p := pos[r]'hr_lt) (by
            simp only [specSelect1,
              List.getElem?_eq_getElem (by omega : r < (specPositions1 v).length)]
            rfl)
          set offFin : Fin B := ⟨pos[r]'hr_lt - p₀, hoff_lt_B⟩
          have hoff_val : offFin.val = pos[r]'hr_lt - p₀ := rfl
          have hwin_off : win.val.testBit offFin.val = true := by
            rw [hwin_bit offFin, show p₀ + offFin.val = pos[r]'hr_lt by omega]
            exact hspec_r.2.1
          have hrank_off : FourRussians.rank1 B win ⟨offFin.val, Nat.lt_succ_of_lt offFin.isLt⟩ =
              r % B % w₂ := by
            have hadd := specRank1_add v (a := p₀) (b := offFin.val) (by omega)
            rw [show p₀ + offFin.val = pos[r]'hr_lt by omega, hspec_r.2.2, hspec_sStart.2.2] at hadd
            have hfilt_eq :
                FourRussians.rank1 B win ⟨offFin.val, Nat.lt_succ_of_lt offFin.isLt⟩ =
                ((List.range offFin.val).filter (fun j ↦ v.getD (p₀ + j) false)).length := by
              simp only [FourRussians.rank1]
              congr 1
              refine List.filter_congr fun j hj ↦ ?_
              exact hwin_bit ⟨j, lt_trans (List.mem_range.mp hj) offFin.isLt⟩
            omega
          have hrem2_lt_pop : r % B % w₂ < FourRussians.popcount B win := by
            rw [← FourRussians.rank1_eq_popcount]
            have hlt_pop : FourRussians.rank1 B win ⟨offFin.val, Nat.lt_succ_of_lt offFin.isLt⟩ <
                FourRussians.rank1 B win ⟨B, Nat.lt_succ_self B⟩ := by
              simp only [FourRussians.rank1]
              have hsplit : List.range B =
                  List.range offFin.val ++ (List.range (B - offFin.val)).map (offFin.val + ·) := by
                rw [← List.range_add, Nat.add_sub_cancel' (le_of_lt offFin.isLt)]
              rw [hsplit, List.filter_append, List.length_append]
              have hmem : offFin.val ∈ ((List.range (B - offFin.val)).map (offFin.val + ·)).filter
                  (fun i ↦ win.val.testBit i) := by
                rw [List.mem_filter, List.mem_map]
                exact ⟨⟨0, List.mem_range.mpr (by omega), Nat.add_zero _⟩, hwin_off⟩
              have := List.length_pos_of_mem hmem
              omega
            omega
          have hsome : (FourRussians.select1 B win (r % B % w₂)).isSome :=
            (FourRussians.select1_isSome_iff B win (r % B % w₂)).mpr hrem2_lt_pop
          obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hsome
          have hidx_bit := FourRussians.select1_sound B win (r % B % w₂) idx hidx
          have hidx_rank := FourRussians.rank1_select1 B win (r % B % w₂) idx hidx
          have hidx_eq : idx = offFin :=
            eq_of_testBit_of_rank1_eq win hidx_bit hwin_off (hidx_rank.trans hrank_off.symm)
          rw [hidx, Option.map_some, hidx_eq]
          congr 1
          omega

/-- **Correctness of `RankSelect.pred1`**: if `0 < specRank1 v (u + 1)`, then
`pred1 u = some (p, r)` where `p ≤ u`, `v[p] = true`, `r = specRank1 v p`, and no 1-bit occurs in
`(p, u]`. -/
theorem RankSelect.pred1_eq (v : Array Bool) (u : ℕ) (hpos : 0 < specRank1 v (u + 1)) :
    ∃ p r, (RankSelect.build v).pred1 u = some (p, r) ∧
      p ≤ u ∧ p < v.size ∧ v.getD p false = true ∧ specRank1 v p = r ∧
      ∀ q, p < q → q ≤ u → v.getD q false = false := by
  simp only [RankSelect.pred1, RankSelect.rank1_eq, RankSelect.select1_eq]
  set cnt := specRank1 v (u + 1)
  have hne0 : cnt ≠ 0 := by omega
  simp only [hne0, ↓reduceIte]
  have hcnt_le : cnt ≤ (specPositions1 v).length := by
    dsimp only [cnt]
    rw [specRank1_eq_filter_positions]
    exact List.length_filter_le _ _
  have hlt : cnt - 1 < (specPositions1 v).length := by omega
  set p := (specPositions1 v)[cnt - 1]'hlt
  have hsel : specSelect1 v (cnt - 1) = some p := by
    simp only [specSelect1, List.getElem?_eq_getElem hlt, p]
  rw [hsel, Option.map_some]
  have hsp := specRank1_select1 hsel
  have hnd := specPositions1_nodup v
  have hp_le_u : p ≤ u := by
    by_contra hgt
    have hu_lt_p : u + 1 ≤ p := by omega
    have hle : specRank1 v (u + 1) ≤ specRank1 v p := by
      rw [specRank1_eq_filter_positions, specRank1_eq_filter_positions]
      have hsub : ((specPositions1 v).filter (fun t ↦ t < u + 1)).toFinset ⊆
          ((specPositions1 v).filter (fun t ↦ t < p)).toFinset := by
        intro t ht
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht ⊢
        exact ⟨ht.1, by omega⟩
      rw [← List.toFinset_card_of_nodup (hnd.filter _),
        ← List.toFinset_card_of_nodup (hnd.filter _)]
      exact Finset.card_le_card hsub
    omega
  refine ⟨p, cnt - 1, rfl, hp_le_u, hsp.1, hsp.2.1, hsp.2.2, fun q hq1 hq2 ↦ ?_⟩
  by_contra hne_false
  have hq_true : v.getD q false = true := by
    cases h : v.getD q false <;> simp_all
  have hq_lt : q < v.size := by
    by_contra hge
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none] at hq_true
    cases hq_true
  have hcard_gt : specRank1 v p + 1 < specRank1 v (u + 1) := by
    rw [specRank1_eq_filter_positions, specRank1_eq_filter_positions]
    rw [← List.toFinset_card_of_nodup (hnd.filter _),
      ← List.toFinset_card_of_nodup (hnd.filter _)]
    have hsub : insert q (insert p ((specPositions1 v).filter (fun t ↦ t < p)).toFinset) ⊆
        ((specPositions1 v).filter (fun t ↦ t < u + 1)).toFinset := by
      intro t ht
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ht ⊢
      rcases ht with rfl | rfl | ⟨h1, h2⟩
      · exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hq_lt, hq_true⟩, by omega⟩
      · exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hsp.1, hsp.2.1⟩, by omega⟩
      · exact ⟨h1, by omega⟩
    have hp_not : p ∉ ((specPositions1 v).filter (fun t ↦ t < p)).toFinset := by
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; omega
    have hq_not : q ∉ insert p ((specPositions1 v).filter (fun t ↦ t < p)).toFinset := by
      simp only [Finset.mem_insert, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hq_not, Finset.card_insert_of_notMem hp_not] at hcard
    omega
  omega

/-- The number of 1-bit positions is at most the bit-vector length. -/
theorem specPositions1_length_le (v : Array Bool) : (specPositions1 v).length ≤ v.size := by
  simp only [specPositions1]
  exact (List.length_filter_le _ _).trans_eq List.length_range

/-- If `v` has a 1-bit at `p ≤ u` (`p < v.size`), then `0 < specRank1 v (u + 1)`. -/
theorem specRank1_pos_of_true (v : Array Bool) {p u : ℕ} (hpu : p ≤ u) (hp : p < v.size)
    (ht : v.getD p false = true) : 0 < specRank1 v (u + 1) := by
  simp only [specRank1]
  have hmem : p ∈ (List.range (min (u + 1) v.size)).filter (fun t ↦ v.getD t false) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, ht⟩
  exact List.length_pos_of_mem hmem

/-- Every 1-bit position `p` appears in `specPositions1 v` at index `specRank1 v p`. -/
theorem specPositions1_getElem?_specRank1 (v : Array Bool) {p : ℕ} (hp : p < v.size)
    (ht : v.getD p false = true) : (specPositions1 v)[specRank1 v p]? = some p := by
  have hmem : p ∈ specPositions1 v := by
    simp only [specPositions1, List.mem_filter, List.mem_range]
    exact ⟨hp, ht⟩
  obtain ⟨r, hr, hget⟩ := List.mem_iff_getElem.mp hmem
  have hsel : specSelect1 v r = some p := by
    simp only [specSelect1, List.getElem?_eq_getElem hr, hget]
  have hr_eq : specRank1 v p = r := (specRank1_select1 hsel).2.2
  rw [hr_eq]
  exact hsel

private theorem foldl_map_add {α : Type*} (a : Array α) (g : α → ℕ) (init : ℕ) :
    a.foldl (fun acc x ↦ acc + g x) init = init + ∑ i : Fin a.size, g a[i] := by
  have heq : a = Array.ofFn (fun i : Fin a.size ↦ a[i]) := by
    apply Array.ext
    · simp only [Array.size_ofFn]
    · intro i hi₁ hi₂; simp only [Array.getElem_ofFn]; rfl
  conv_lhs => rw [heq]
  rw [← Array.foldl_toList, Array.toList_ofFn]
  have haux : ∀ {n : ℕ} (f : Fin n → α) (z : ℕ),
      (List.ofFn f).foldl (fun acc x ↦ acc + g x) z = z + ∑ i : Fin n, g (f i) := by
    intro n f z
    induction n generalizing z with
    | zero => simp only [List.ofFn_zero, List.foldl_nil, Finset.univ_eq_empty, Finset.sum_empty,
        Nat.add_zero]
    | succ n ih =>
      rw [List.ofFn_succ, List.foldl_cons, ih (fun i ↦ f i.succ) (z + g (f 0)), Fin.sum_univ_succ]
      omega
  exact haux (fun i : Fin a.size ↦ a[i]) init

private theorem sum_disjoint_spans_le {m step : ℕ} {pos : Array ℕ}
    (hpos_lt : ∀ i (hi : i < pos.size), pos[i]'hi < m)
    (hpos_strict : ∀ i j (hi : i < pos.size) (hj : j < pos.size), i < j → pos[i]'hi < pos[j]'hj)
    (hstep : 0 < step) :
    ∑ g : Fin ((pos.size + step - 1) / step),
      (pos.getD (min pos.size (g.val * step + step) - 1) 0 -
        pos.getD (g.val * step) 0 + 1) ≤ m := by
  set K := pos.size
  set num := (K + step - 1) / step
  have hterm : ∀ g : Fin num,
      pos.getD (min K (g.val * step + step) - 1) 0 - pos.getD (g.val * step) 0 + 1 ≤
        (if g.val + 1 < num then pos.getD ((g.val + 1) * step) 0 else m) -
          pos.getD (g.val * step) 0 := by
    intro g
    have hg_lt : g.val * step < pos.size := by
      have h2 := (Nat.lt_div_iff_mul_lt hstep).mp g.isLt
      omega
    have hend_lt : min K (g.val * step + step) - 1 < pos.size := by omega
    have hget1 : pos.getD (g.val * step) 0 = pos[g.val * step]'hg_lt := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hg_lt, Option.getD_some]
    have hget2 : pos.getD (min K (g.val * step + step) - 1) 0 =
        pos[min K (g.val * step + step) - 1]'hend_lt := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hend_lt, Option.getD_some]
    rw [hget1, hget2]
    have hle_g : pos[g.val * step]'hg_lt ≤ pos[min K (g.val * step + step) - 1]'hend_lt := by
      rcases eq_or_lt_of_le (show g.val * step ≤ min K (g.val * step + step) - 1 by omega) with
        hEq | hLt
      · simp only [← hEq, le_refl]
      · exact le_of_lt (hpos_strict _ _ hg_lt hend_lt hLt)
    split_ifs with hnext
    · have hnext_lt : (g.val + 1) * step < pos.size := by
        have h2 := (Nat.lt_div_iff_mul_lt hstep).mp hnext
        omega
      have hget3 : pos.getD ((g.val + 1) * step) 0 = pos[(g.val + 1) * step]'hnext_lt := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hnext_lt, Option.getD_some]
      rw [hget3]
      have hlt := hpos_strict (min K (g.val * step + step) - 1) ((g.val + 1) * step) hend_lt
        hnext_lt (by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
    · have hlt := hpos_lt (min K (g.val * step + step) - 1) hend_lt
      omega
  have htele : ∀ t : ℕ, t ≤ num →
      ∑ g ∈ Finset.range t,
        ((if g + 1 < num then pos.getD ((g + 1) * step) 0 else m) -
          pos.getD (g * step) 0) ≤
        (if t < num then pos.getD (t * step) 0 else m) := by
    intro t ht
    induction t with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hih := ih (by omega)
      have ht_lt : t < num := by omega
      simp only [ht_lt, ↓reduceIte] at hih
      have hmono : pos.getD (t * step) 0 ≤
          if t + 1 < num then pos.getD ((t + 1) * step) 0 else m := by
        have h1 : t * step < pos.size := by
          have := (Nat.lt_div_iff_mul_lt hstep).mp ht_lt
          omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some]
        split_ifs with hnext
        · have h2 : (t + 1) * step < pos.size := by
            have := (Nat.lt_div_iff_mul_lt hstep).mp hnext
            omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h2, Option.getD_some]
          exact le_of_lt (hpos_strict _ _ h1 h2 (by rw [Nat.add_mul, Nat.one_mul]; omega))
        · exact le_of_lt (hpos_lt _ h1)
      omega
  calc
    ∑ g : Fin num,
        (pos.getD (min K (g.val * step + step) - 1) 0 - pos.getD (g.val * step) 0 + 1)
      ≤ ∑ g : Fin num,
          ((if g.val + 1 < num then pos.getD ((g.val + 1) * step) 0 else m) -
            pos.getD (g.val * step) 0) := Finset.sum_le_sum fun g _ ↦ hterm g
    _ = ∑ g ∈ Finset.range num,
          ((if g + 1 < num then pos.getD ((g + 1) * step) 0 else m) -
            pos.getD (g * step) 0) :=
        Fin.sum_univ_eq_sum_range (fun g ↦
          (if g + 1 < num then pos.getD ((g + 1) * step) 0 else m) - pos.getD (g * step) 0) num
    _ ≤ (if num < num then pos.getD (num * step) 0 else m) := htele num le_rfl
    _ = m := by simp only [lt_irrefl, ↓reduceIte]

/-- **Linear `O(m)` bit-space bound for `RankSelect`** (Jacobson 1989 / Clark 1996, `main.tex:232`):
for every bit-vector `v` of length `m`, `(RankSelect.build v).bitSize ≤ 64 * v.size + 64`. -/
theorem RankSelect.bitSize_le (v : Array Bool) :
    (RankSelect.build v).bitSize ≤ 64 * v.size + 64 := by
  by_cases hm : v.size ≤ 64
  · have hbuild : RankSelect.build v = RankSelect.buildSmall v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild]
    simp only [RankSelect.buildSmall, RankSelect.bitSize, hm, ↓reduceIte, Array.size_ofFn,
      List.size_toArray]
    have hK_le : (specPositions1 v).length ≤ v.size := by
      simp only [specPositions1]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    omega
  · have hbuild : RankSelect.build v = RankSelect.buildLarge v := by
      simp only [RankSelect.build, hm, ↓reduceIte]
    rw [hbuild, RankSelect.bitSize]
    dsimp only [RankSelect.buildLarge]
    simp only [hm, ↓reduceIte]
    set m := v.size
    set pos := (specPositions1 v).toArray
    set K := pos.size
    have hK_le : K ≤ m := by
      simp only [K, pos, List.size_toArray, specPositions1]
      exact (List.length_filter_le _ _).trans_eq List.length_range
    set B := (Nat.log 2 m) / 2
    set w := Nat.clog 2 (m + 1)
    set w₂ := Nat.clog 2 (B * w + 1)
    have hblks_size :
        (Array.ofFn (fun b : Fin ((m + B - 1) / B) ↦ packBlock v B b.val)).size =
          (m + B - 1) / B := Array.size_ofFn
    have hbr_size :
        (Array.ofFn (fun b : Fin ((m + B - 1) / B + 1) ↦ specRank1 v (b.val * B))).size =
          (m + B - 1) / B + 1 := Array.size_ofFn
    rw [hblks_size, hbr_size]
    have hlog6 : 6 ≤ Nat.log 2 m :=
      (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr (by omega)
    have hB3 : 3 ≤ B := by omega
    have hB_pos : 0 < B := by omega
    have hw_le2B : w ≤ 2 * B + 2 := by
      have h1 : w ≤ Nat.log 2 m + 1 := by
        rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
        exact Nat.lt_pow_succ_log_self Nat.one_lt_two m
      omega
    have hw_le : w ≤ 3 * B := by omega
    have hw_pos : 0 < w := by
      have h1 := Nat.le_pow_clog Nat.one_lt_two (m + 1)
      by_contra h0; have : w = 0 := by omega
      rw [show Nat.clog 2 (m + 1) = 0 from this, pow_zero] at h1; omega
    have hw₂_pos : 0 < w₂ := by
      have hbw : 1 ≤ B * w := Nat.mul_pos hB_pos hw_pos
      have h1 := Nat.le_pow_clog Nat.one_lt_two (B * w + 1)
      by_contra h0; have : w₂ = 0 := by omega
      rw [show Nat.clog 2 (B * w + 1) = 0 from this, pow_zero] at h1; omega
    have hpow2B : 2 ^ (2 * B) ≤ m := by
      have h1 : 2 ^ (2 * B) ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right Nat.two_pos (by omega)
      have hm_ne : m ≠ 0 := by omega
      exact h1.trans (Nat.pow_log_le_self 2 hm_ne)
    have hB_le_m8 : 8 * B ≤ m := by
      have h8 : 8 * B ≤ 2 ^ (2 * B) := by
        have hstep : ∀ t ≥ 3, 8 * t ≤ 2 ^ (2 * t) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t ih =>
            rcases Nat.lt_or_ge t 3 with ht3 | ht3
            · have ht2 : t = 2 := by omega
              subst ht2; decide
            · have := ih ht3
              have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
                rw [show 2 * (t + 1) = 2 * t + 2 by omega, Nat.pow_add]; ring
              omega
        exact hstep B hB3
      omega
    have hFR_le : 2 ^ B * (2 * B + 1) * B ≤ 6 * m := by
      have hsq : B ^ 2 ≤ 2 * 2 ^ B := sq_le_two_mul_two_pow B
      have h1 : (2 * B + 1) * B ≤ 3 * B ^ 2 := by
        have : 3 * B ^ 2 = 3 * (B * B) := by ring
        have : (2 * B + 1) * B = 2 * (B * B) + B := by ring
        have : B ≤ B * B := Nat.le_mul_self B
        omega
      calc
        2 ^ B * (2 * B + 1) * B = 2 ^ B * ((2 * B + 1) * B) := by ring
        _ ≤ 2 ^ B * (3 * B ^ 2) := Nat.mul_le_mul_left _ h1
        _ ≤ 2 ^ B * (3 * (2 * 2 ^ B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 hsq)
        _ = 6 * (2 ^ B * 2 ^ B) := by ring
        _ = 6 * 2 ^ (2 * B) := by rw [← Nat.pow_add, show B + B = 2 * B by omega]
        _ ≤ 6 * m := Nat.mul_le_mul_left 6 hpow2B
    have hw₂_le_clog : w₂ ≤ 2 * Nat.clog 2 B + 2 := by
      rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
      have hB_le : B ≤ 2 ^ Nat.clog 2 B := Nat.le_pow_clog Nat.one_lt_two B
      have h1 : B * w + 1 ≤ 4 * (B * B) := by
        have hbw : B * w ≤ B * (3 * B) := Nat.mul_le_mul_left B hw_le
        have h3b : B * (3 * B) = 3 * (B * B) := by ring
        have hpos1 : 1 ≤ B * B := by nlinarith
        omega
      calc
        B * w + 1 ≤ 4 * (B * B) := h1
        _ ≤ 4 * (2 ^ Nat.clog 2 B * 2 ^ Nat.clog 2 B) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul hB_le hB_le)
        _ = 2 ^ (2 * Nat.clog 2 B + 2) := by
          rw [Nat.pow_add, show 2 * Nat.clog 2 B = Nat.clog 2 B + Nat.clog 2 B by omega,
            Nat.pow_add]
          ring
    have hw₂_sq : w₂ ^ 2 ≤ 32 * B := by
      have hc2 := clog_sq_le_two_mul B (by omega)
      have h1 : w₂ ^ 2 ≤ (2 * Nat.clog 2 B + 2) ^ 2 := Nat.pow_le_pow_left hw₂_le_clog 2
      have h2 : (2 * Nat.clog 2 B + 2) ^ 2 ≤ 8 * (Nat.clog 2 B) ^ 2 + 8 := by
        have hcs : ∀ a : ℕ, (2 * a + 2) ^ 2 ≤ 8 * a ^ 2 + 8 := by
          intro a
          rcases a with _ | a
          · decide
          · have hexp : (2 * (a + 1) + 2) ^ 2 = 4 * a ^ 2 + 16 * a + 16 := by ring
            have hrhs : 8 * (a + 1) ^ 2 + 8 = 8 * a ^ 2 + 16 * a + 16 := by ring
            nlinarith
        exact hcs (Nat.clog 2 B)
      omega
    have hw₂_le_2B : w₂ ≤ 2 * B := by
      have hcl_le : Nat.clog 2 B ≤ B - 1 := by
        rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
        have hstep : ∀ t ≥ 3, t ≤ 2 ^ (t - 1) := by
          intro t ht
          induction t with
          | zero => omega
          | succ t ih =>
            rcases Nat.lt_or_ge t 3 with ht3 | ht3
            · have ht2 : t = 2 := by omega
              subst ht2; decide
            · have := ih ht3
              have hpow : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
                rw [show t + 1 - 1 = (t - 1) + 1 by omega, Nat.pow_succ]; ring
              omega
        exact hstep B hB3
      omega
    have hblocks_bits : (m + B - 1) / B * B ≤ 2 * m := by
      have h1 : (m + B - 1) / B * B ≤ m + B - 1 := Nat.div_mul_le_self _ _
      omega
    have hbranks_bits : ((m + B - 1) / B + 1) * w ≤ 5 * m := by
      calc
        ((m + B - 1) / B + 1) * w ≤ ((m + B - 1) / B + 1) * (3 * B) := Nat.mul_le_mul_left _ hw_le
        _ = 3 * ((m + B - 1) / B * B) + 3 * B := by ring
        _ ≤ 3 * (m + B - 1) + 3 * B := by
            have := Nat.div_mul_le_self (m + B - 1) B; omega
        _ ≤ 5 * m := by omega
    have hpos_lt : ∀ i (hi : i < pos.size), pos[i]'hi < m := by
      intro i hi
      have hmem : pos[i]'hi ∈ specPositions1 v := List.getElem_mem (by omega)
      exact List.mem_range.mp (List.mem_filter.mp hmem).1
    have hpos_strict : ∀ i j (hi : i < pos.size) (hj : j < pos.size), i < j →
        pos[i]'hi < pos[j]'hj := fun i j hi hj hij ↦
      List.pairwise_iff_getElem.mp (specPositions1_pairwise_lt v) i j (by omega) (by omega) hij
    set numG := (K + B - 1) / B
    set grps := Array.ofFn (fun g : Fin numG ↦ buildGroup pos B w w₂ g.val)
    have hfold_grps :
        grps.foldl (fun acc grp ↦
          acc + (2 * w + 1) +
            if grp.isSparse then grp.positions.size * w
            else grp.subGroups.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) 0 =
        ∑ g : Fin numG,
          ((2 * w + 1) +
            if (buildGroup pos B w w₂ g.val).isSparse then
              (buildGroup pos B w w₂ g.val).positions.size * w
            else
              (buildGroup pos B w w₂ g.val).subGroups.foldl (fun acc₂ sub ↦
                acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) := by
      have hrew := foldl_map_add grps (fun (grp : RSGroup) ↦
        (2 * w + 1) +
          if grp.isSparse then grp.positions.size * w
          else grp.subGroups.foldl (fun acc₂ sub ↦
            acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) 0
      have heq_f : (fun acc (grp : RSGroup) ↦ acc + (2 * w + 1) +
            if grp.isSparse then grp.positions.size * w
            else grp.subGroups.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) =
          (fun acc (grp : RSGroup) ↦ acc + ((2 * w + 1) +
            if grp.isSparse then grp.positions.size * w
            else grp.subGroups.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0)) := by
        funext acc grp; omega
      rw [heq_f, hrew, Nat.zero_add]
      have hsize_g : grps.size = numG := Array.size_ofFn
      refine Finset.sum_equiv (finCongr hsize_g) (fun _ ↦ by simp) (fun i _ ↦ ?_)
      simp only [grps, Fin.getElem_fin, Array.getElem_ofFn, finCongr_apply, Fin.val_cast]
    have hgrp_bound : ∀ g : Fin numG,
        let gStart := g.val * B
        let gEnd := min K (gStart + B)
        let gSpan := pos.getD (gEnd - 1) 0 - pos.getD gStart 0 + 1
        ((2 * w + 1) +
          if (buildGroup pos B w w₂ g.val).isSparse then
            (buildGroup pos B w w₂ g.val).positions.size * w
          else
            (buildGroup pos B w w₂ g.val).subGroups.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) ≤
        (2 * w + 1) + (gEnd - gStart) * 3 + (2 * w₂ + 1) + 32 * gSpan := by
      intro g
      set gStart := g.val * B
      set gEnd := min K (gStart + B)
      set pFirst := pos.getD gStart 0
      set pLast := pos.getD (gEnd - 1) 0
      set gSpan := pLast - pFirst + 1
      by_cases hsparse : B * w ≤ gSpan
      · have hbg : buildGroup pos B w w₂ g.val =
            { firstPos := pFirst, isSparse := true,
              positions := Array.ofFn (fun t : Fin (gEnd - gStart) ↦ pos.getD (gStart + t.val) 0),
              subGroups := #[] } := by
          simp only [buildGroup, gStart, gEnd, pFirst, pLast, gSpan, K] at hsparse ⊢
          simp only [hsparse, ↓reduceIte]
        rw [hbg]
        simp only [↓reduceIte, Array.size_ofFn]
        have hlen_le : gEnd - gStart ≤ B := by omega
        have h1 : (gEnd - gStart) * w ≤ B * w := Nat.mul_le_mul_right w hlen_le
        dsimp only [gSpan, pLast, pFirst, gEnd, gStart] at hsparse h1 ⊢
        omega
      · set numSub := (gEnd - gStart + w₂ - 1) / w₂
        set subs :=
          Array.ofFn (fun s : Fin numSub ↦ buildSubGroup pos B w₂ pFirst gStart gEnd s.val)
        have hbg : buildGroup pos B w w₂ g.val =
            { firstPos := pFirst, isSparse := false, positions := #[], subGroups := subs } := by
          simp only [buildGroup, gStart, gEnd, pFirst, pLast, gSpan, K, numSub, subs] at hsparse ⊢
          simp only [hsparse, ↓reduceIte]
        rw [hbg]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hfold_s :
            subs.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0 =
            ∑ s : Fin numSub,
              ((2 * w₂ + 1) +
                if (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).isMedium then
                  (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).offsets.size * w₂
                else 0) := by
          have heq_f : (fun acc₂ (sub : RSSubGroup) ↦ acc₂ + (2 * w₂ + 1) +
                if sub.isMedium then sub.offsets.size * w₂ else 0) =
              (fun acc₂ sub ↦ acc₂ + ((2 * w₂ + 1) +
                if sub.isMedium then sub.offsets.size * w₂ else 0)) := by
            funext acc₂ sub; omega
          rw [heq_f, foldl_map_add, Nat.zero_add]
          have hsize_s : subs.size = numSub := Array.size_ofFn
          refine Finset.sum_equiv (finCongr hsize_s) (fun _ ↦ by simp) (fun i _ ↦ ?_)
          simp only [subs, Fin.getElem_fin, Array.getElem_ofFn, finCongr_apply, Fin.val_cast]
        rw [hfold_s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul]
        have hnumSub_mul : numSub * (2 * w₂ + 1) ≤ (gEnd - gStart) * 3 + (2 * w₂ + 1) := by
          have h1 : numSub ≤ (gEnd - gStart) / w₂ + 1 := by
            have : gEnd - gStart + w₂ - 1 ≤ (gEnd - gStart) + w₂ := by omega
            have hdiv := Nat.div_le_div_right (c := w₂) this
            rw [Nat.add_div_right _ hw₂_pos] at hdiv
            exact hdiv
          have h2 : (gEnd - gStart) / w₂ * (2 * w₂ + 1) ≤ 3 * (gEnd - gStart) := by
            have hdm := Nat.div_mul_le_self (gEnd - gStart) w₂
            have : (gEnd - gStart) / w₂ * (2 * w₂ + 1) =
                2 * ((gEnd - gStart) / w₂ * w₂) + (gEnd - gStart) / w₂ := by ring
            have : (gEnd - gStart) / w₂ ≤ gEnd - gStart := Nat.div_le_self _ _
            omega
          calc
            numSub * (2 * w₂ + 1) ≤ ((gEnd - gStart) / w₂ + 1) * (2 * w₂ + 1) :=
              Nat.mul_le_mul_right _ h1
            _ = (gEnd - gStart) / w₂ * (2 * w₂ + 1) + (2 * w₂ + 1) := by ring
            _ ≤ (gEnd - gStart) * 3 + (2 * w₂ + 1) := by omega
        have hmed_sum :
            ∑ s : Fin numSub,
              (if (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).isMedium then
                (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).offsets.size * w₂
              else 0) ≤ 32 * gSpan := by
          have hsub_term : ∀ s : Fin numSub,
              (if (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).isMedium then
                (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).offsets.size * w₂
              else 0) ≤
              32 * (pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                pos.getD (gStart + s.val * w₂) 0 + 1) := by
            intro s
            set sStart := gStart + s.val * w₂
            set sEnd := min gEnd (sStart + w₂)
            by_cases hmed : B ≤ pos.getD (sEnd - 1) 0 - pos.getD sStart 0 + 1
            · have hbs : buildSubGroup pos B w₂ pFirst gStart gEnd s.val =
                  { startOff := pos.getD sStart 0 - pFirst, isMedium := true,
                    offsets := Array.ofFn (fun t : Fin (sEnd - sStart) ↦
                      pos.getD (sStart + t.val) 0 - pFirst) } := by
                simp only [buildSubGroup, sStart, sEnd] at hmed ⊢
                simp only [hmed, ↓reduceIte]
              rw [hbs]
              simp only [↓reduceIte, Array.size_ofFn]
              have hlen : sEnd - sStart ≤ w₂ := by omega
              have h1 : (sEnd - sStart) * w₂ ≤ w₂ ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul_right w₂ hlen
              have h2 : 32 * B ≤ 32 * (pos.getD (sEnd - 1) 0 - pos.getD sStart 0 + 1) :=
                Nat.mul_le_mul_left 32 hmed
              dsimp only [sEnd, sStart] at h1 h2 ⊢
              omega
            · have hbs : buildSubGroup pos B w₂ pFirst gStart gEnd s.val =
                  { startOff := pos.getD sStart 0 - pFirst, isMedium := false,
                    offsets := #[] } := by
                simp only [buildSubGroup, sStart, sEnd] at hmed ⊢
                simp only [hmed, ↓reduceIte]
              rw [hbs]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
          have hsub_spans :
              ∑ s : Fin numSub,
                (pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                  pos.getD (gStart + s.val * w₂) 0 + 1) ≤ gSpan := by
            have hg_lt' : gStart < pos.size := by
              have h2 := (Nat.lt_div_iff_mul_lt hB_pos).mp g.isLt
              omega
            have hge_lt : gEnd - 1 < pos.size := by omega
            have hstep_s : ∀ s : Fin numSub,
                pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                  pos.getD (gStart + s.val * w₂) 0 + 1 ≤
                (if s.val + 1 < numSub then pos.getD (gStart + (s.val + 1) * w₂) 0
                  else pLast + 1) - pos.getD (gStart + s.val * w₂) 0 := by
              intro s
              have hs_lt : gStart + s.val * w₂ < gEnd := by
                have h2 := (Nat.lt_div_iff_mul_lt hw₂_pos).mp s.isLt
                omega
              have he_lt : min gEnd (gStart + s.val * w₂ + w₂) - 1 < pos.size := by omega
              have hs_pos_lt : gStart + s.val * w₂ < pos.size := by omega
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem he_lt, Option.getD_some,
                Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hs_pos_lt, Option.getD_some]
              have hle_se : pos[gStart + s.val * w₂]'hs_pos_lt ≤
                  pos[min gEnd (gStart + s.val * w₂ + w₂) - 1]'he_lt := by
                rcases eq_or_lt_of_le (show gStart + s.val * w₂ ≤
                    min gEnd (gStart + s.val * w₂ + w₂) - 1 by omega) with hEq | hLt
                · simp only [← hEq, le_refl]
                · exact le_of_lt (hpos_strict _ _ hs_pos_lt he_lt hLt)
              split_ifs with hnext
              · have hn_lt : gStart + (s.val + 1) * w₂ < pos.size := by
                  have h2 := (Nat.lt_div_iff_mul_lt hw₂_pos).mp hnext
                  omega
                rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn_lt, Option.getD_some]
                have hlt := hpos_strict _ _ he_lt hn_lt (by rw [Nat.add_mul, Nat.one_mul]; omega)
                omega
              · have hpLast_eq : pLast = pos[gEnd - 1]'hge_lt := by
                  simp only [pLast, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hge_lt,
                    Option.getD_some]
                rw [hpLast_eq]
                have hle : pos[min gEnd (gStart + s.val * w₂ + w₂) - 1]'he_lt ≤
                    pos[gEnd - 1]'hge_lt := by
                  rcases eq_or_lt_of_le (show min gEnd (gStart + s.val * w₂ + w₂) - 1 ≤ gEnd - 1
                    by omega) with hEq | hLt
                  · simp only [hEq, le_refl]
                  · exact le_of_lt (hpos_strict _ _ he_lt hge_lt hLt)
                omega
            have htele_s : ∀ t ≤ numSub,
                ∑ s ∈ Finset.range t,
                  ((if s + 1 < numSub then pos.getD (gStart + (s + 1) * w₂) 0 else pLast + 1) -
                    pos.getD (gStart + s * w₂) 0) ≤
                  (if t < numSub then pos.getD (gStart + t * w₂) 0 else pLast + 1) - pFirst := by
              intro t ht
              induction t with
              | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
              | succ t iht =>
                rw [Finset.sum_range_succ]
                have hih := iht (by omega)
                have ht_lt : t < numSub := by omega
                simp only [ht_lt, ↓reduceIte] at hih
                have ht_pos_lt : gStart + t * w₂ < pos.size := by
                  have h2 := (Nat.lt_div_iff_mul_lt hw₂_pos).mp ht_lt
                  omega
                have hfirst_le : pFirst ≤ pos.getD (gStart + t * w₂) 0 := by
                  simp only [pFirst, Array.getD_eq_getD_getElem?,
                    Array.getElem?_eq_getElem hg_lt', Array.getElem?_eq_getElem ht_pos_lt,
                    Option.getD_some]
                  rcases eq_or_lt_of_le (Nat.le_add_right gStart (t * w₂)) with hEq | hLt
                  · simp only [← hEq, le_refl]
                  · exact le_of_lt (hpos_strict _ _ hg_lt' ht_pos_lt hLt)
                have hmono : pos.getD (gStart + t * w₂) 0 ≤
                    if t + 1 < numSub then pos.getD (gStart + (t + 1) * w₂) 0 else pLast + 1 := by
                  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem ht_pos_lt,
                    Option.getD_some]
                  split_ifs with hnext
                  · have hn_lt : gStart + (t + 1) * w₂ < pos.size := by
                      have h2 := (Nat.lt_div_iff_mul_lt hw₂_pos).mp hnext
                      omega
                    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hn_lt,
                      Option.getD_some]
                    exact le_of_lt (hpos_strict _ _ ht_pos_lt hn_lt
                      (by rw [Nat.add_mul, Nat.one_mul]; omega))
                  · have hpLast_eq : pLast = pos[gEnd - 1]'hge_lt := by
                      simp only [pLast, Array.getD_eq_getD_getElem?,
                        Array.getElem?_eq_getElem hge_lt, Option.getD_some]
                    rw [hpLast_eq]
                    have hle : pos[gStart + t * w₂]'ht_pos_lt ≤ pos[gEnd - 1]'hge_lt := by
                      have h2 := (Nat.lt_div_iff_mul_lt hw₂_pos).mp ht_lt
                      rcases eq_or_lt_of_le (show gStart + t * w₂ ≤ gEnd - 1 by omega) with
                        hEq | hLt
                      · simp only [hEq, le_refl]
                      · exact le_of_lt (hpos_strict _ _ ht_pos_lt hge_lt hLt)
                    omega
                omega
            calc
              ∑ s : Fin numSub,
                  (pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                    pos.getD (gStart + s.val * w₂) 0 + 1)
                ≤ ∑ s : Fin numSub,
                    ((if s.val + 1 < numSub then pos.getD (gStart + (s.val + 1) * w₂) 0
                      else pLast + 1) - pos.getD (gStart + s.val * w₂) 0) :=
                  Finset.sum_le_sum fun s _ ↦ hstep_s s
              _ = ∑ s ∈ Finset.range numSub,
                    ((if s + 1 < numSub then pos.getD (gStart + (s + 1) * w₂) 0
                      else pLast + 1) - pos.getD (gStart + s * w₂) 0) :=
                  Fin.sum_univ_eq_sum_range (fun s ↦
                    (if s + 1 < numSub then pos.getD (gStart + (s + 1) * w₂) 0 else pLast + 1) -
                      pos.getD (gStart + s * w₂) 0) numSub
              _ ≤ (if numSub < numSub then pos.getD (gStart + numSub * w₂) 0 else pLast + 1) -
                    pFirst := htele_s numSub le_rfl
              _ = pLast + 1 - pFirst := by simp only [lt_irrefl, ↓reduceIte]
              _ ≤ gSpan := by
                  have hle : pFirst ≤ pLast := by
                    simp only [pFirst, pLast, Array.getD_eq_getD_getElem?,
                      Array.getElem?_eq_getElem hg_lt', Array.getElem?_eq_getElem hge_lt,
                      Option.getD_some]
                    rcases eq_or_lt_of_le (show gStart ≤ gEnd - 1 by omega) with hEq | hLt
                    · simp only [hEq, le_refl]
                    · exact le_of_lt (hpos_strict _ _ hg_lt' hge_lt hLt)
                  omega
          calc
            ∑ s : Fin numSub,
                (if (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).isMedium then
                  (buildSubGroup pos B w₂ pFirst gStart gEnd s.val).offsets.size * w₂
                else 0)
              ≤ ∑ s : Fin numSub,
                  32 * (pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                    pos.getD (gStart + s.val * w₂) 0 + 1) :=
                Finset.sum_le_sum fun s _ ↦ hsub_term s
            _ = 32 * ∑ s : Fin numSub,
                  (pos.getD (min gEnd (gStart + s.val * w₂ + w₂) - 1) 0 -
                    pos.getD (gStart + s.val * w₂) 0 + 1) := (Finset.mul_sum _ _ _).symm
            _ ≤ 32 * gSpan := Nat.mul_le_mul_left 32 hsub_spans
        dsimp only [gSpan, pLast, pFirst, gEnd, gStart] at hmed_sum hnumSub_mul ⊢
        omega
    have hsum_counts : ∑ g : Fin numG, (min K (g.val * B + B) - g.val * B) = K := by
      have htele : ∀ t ≤ numG,
          ∑ g ∈ Finset.range t, (min K (g * B + B) - g * B) = min K (t * B) := by
        intro t ht
        induction t with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.min_zero]
        | succ t ih =>
          rw [Finset.sum_range_succ, ih (by omega), Nat.add_mul, Nat.one_mul]
          have h1 : t * B ≤ K := by
            have h' : t < (K + B - 1) / B := by omega
            have := (Nat.lt_div_iff_mul_lt hB_pos).mp h'
            omega
          omega
      rw [Fin.sum_univ_eq_sum_range (fun g ↦ min K (g * B + B) - g * B) numG, htele numG le_rfl]
      have hge : K ≤ numG * B := by
        dsimp only [numG]
        have hdiv := Nat.div_add_mod (K + B - 1) B
        have hmod := Nat.mod_lt (K + B - 1) hB_pos
        rw [Nat.mul_comm] at hdiv
        omega
      exact Nat.min_eq_left hge
    have hsum_spans :
        ∑ g : Fin numG, (pos.getD (min K (g.val * B + B) - 1) 0 - pos.getD (g.val * B) 0 + 1) ≤ m :=
      sum_disjoint_spans_le hpos_lt hpos_strict hB_pos
    have hnumG_le : numG * (2 * w + 1 + (2 * w₂ + 1)) ≤ 12 * m := by
      have h1 : numG * B ≤ K + B := by
        dsimp only [numG]
        have hdiv := Nat.div_mul_le_self (K + B - 1) B
        omega
      have hw_sum : 2 * w + 1 + (2 * w₂ + 1) ≤ 10 * B := by omega
      calc
        numG * (2 * w + 1 + (2 * w₂ + 1)) ≤ numG * (10 * B) := Nat.mul_le_mul_left _ hw_sum
        _ = 10 * (numG * B) := by ring
        _ ≤ 10 * (K + B) := Nat.mul_le_mul_left 10 h1
        _ ≤ 12 * m := by omega
    have hgrps_total :
        grps.foldl (fun acc grp ↦
          acc + (2 * w + 1) +
            if grp.isSparse then grp.positions.size * w
            else grp.subGroups.foldl (fun acc₂ sub ↦
              acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0) 0 ≤
        47 * m := by
      rw [hfold_grps]
      calc
        ∑ g : Fin numG,
            ((2 * w + 1) +
              if (buildGroup pos B w w₂ g.val).isSparse then
                (buildGroup pos B w w₂ g.val).positions.size * w
              else
                (buildGroup pos B w w₂ g.val).subGroups.foldl (fun acc₂ sub ↦
                  acc₂ + (2 * w₂ + 1) + if sub.isMedium then sub.offsets.size * w₂ else 0) 0)
          ≤ ∑ g : Fin numG,
              ((2 * w + 1) + (min K (g.val * B + B) - g.val * B) * 3 + (2 * w₂ + 1) +
                32 * (pos.getD (min K (g.val * B + B) - 1) 0 - pos.getD (g.val * B) 0 + 1)) :=
            Finset.sum_le_sum fun g _ ↦ hgrp_bound g
        _ = ∑ _g : Fin numG, (2 * w + 1 + (2 * w₂ + 1)) +
            (∑ g : Fin numG, (min K (g.val * B + B) - g.val * B)) * 3 +
            32 * ∑ g : Fin numG,
              (pos.getD (min K (g.val * B + B) - 1) 0 - pos.getD (g.val * B) 0 + 1) := by
            rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun g _ ↦ by ring
        _ = numG * (2 * w + 1 + (2 * w₂ + 1)) + K * 3 +
            32 * ∑ g : Fin numG,
              (pos.getD (min K (g.val * B + B) - 1) 0 - pos.getD (g.val * B) 0 + 1) := by
            rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum_counts]
        _ ≤ 12 * m + K * 3 + 32 * m := by
            have := Nat.mul_le_mul_left 32 hsum_spans
            omega
        _ ≤ 47 * m := by omega
    omega

end Papers.arxiv_2410_09984
