module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Masakazu Ishihata, Shunsuke
   Inenaga, "Packed Acyclic Deterministic Finite Automata", arXiv:2410.07602,
   https://arxiv.org/abs/2410.07602. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07602.FIDAsymptotics
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fully Indexable Dictionary (FID)

Constructive, self-contained formalization of Property 5 (`pro:fid`, `main.tex:520-523`) from
Shibata, Ishihata, and Inenaga, *Packed Acyclic Deterministic Finite Automata* (`arXiv:2410.07602`),
implementing Jacobson's two-level + Four-Russians `rank` structure and Clark's two-level
sparse/dense + Four-Russians `select` structure on an arbitrary bitstring `B : List Bool` of
length `n`.

## Main definitions

* `Papers.arxiv_2410_07602.bitAccess`, `bitRank`, `onesPositions`, `bitSelect`: semantic
  access, prefix rank, and select specifications on `List Bool`.
* `Papers.arxiv_2410_07602.FID`: concrete succinct FID storing the raw bitstring `bits`,
  Jacobson `rank` directories and Four-Russians table, and Clark `select` directories and
  Four-Russians table.
* `Papers.arxiv_2410_07602.FID.build`, `FID.access`, `FID.rank`, `FID.select`: construction and
  `O(1)`-operation query implementations.
* `Papers.arxiv_2410_07602.FID.totalBits`, `fidOverheadBound`: exact table bit-count accounting
  and closed-form `o(n)` overhead bound.

## Main results

* `Papers.arxiv_2410_07602.FID.access_build`, `FID.rank_build`, `FID.select_build`: exact
  functional correctness of `access`, `rank`, and `select`.
* `Papers.arxiv_2410_07602.FID.rankSteps_le`, `FID.selectSteps_le`: strict `O(1)` Word-RAM
  operation bounds (`≤ 4` for `rank` and `≤ 5` for `select` when `n ≥ 16`, `≤ 16` uniformly).
* `Papers.arxiv_2410_07602.FID.totalBits_build_le`: exact bit-space bound
  `(FID.build B).totalBits ≤ B.length + fidOverheadBound B.length`.
-/

public section

namespace Papers.arxiv_2410_07602

/-! ## Pure Bitstring Specifications -/

/-- Bit access `B[i]` (0-indexed, defaulting to `false` out of bounds). -/
def bitAccess (B : List Bool) (i : ℕ) : Bool :=
  B.getD i false

/-- Prefix rank `rank₁(B, i)`: number of `true` bits in the prefix `B.take i`. -/
def bitRank (B : List Bool) (i : ℕ) : ℕ :=
  (B.take i).count true

/-- Sorted list of 0-indexed positions where `B` has a `true` bit. -/
def onesPositions (B : List Bool) : List ℕ :=
  (List.range B.length).filter fun idx ↦ B.getD idx false

/-- `select₁(B, j)`: 0-indexed position of the `j`-th `true` bit in `B`, or `none`. -/
def bitSelect (B : List Bool) (j : ℕ) : Option ℕ :=
  (onesPositions B)[j]?

theorem bitAccess_eq (B : List Bool) (i : ℕ) : bitAccess B i = B.getD i false := by
  rw [bitAccess]

theorem bitRank_eq (B : List Bool) (i : ℕ) : bitRank B i = (B.take i).count true := by
  rw [bitRank]

theorem bitSelect_eq (B : List Bool) (j : ℕ) : bitSelect B j = (onesPositions B)[j]? := by
  rw [bitSelect]

private theorem range_prefix_split {a b : ℕ} (h : a ≤ b) :
    List.range b = List.range a ++ (List.range b).drop a := by
  have htake : (List.range b).take a = List.range a := by
    rw [List.take_range, Nat.min_eq_left h]
  rw [← htake]
  exact (List.take_append_drop a _).symm

private theorem le_ceildiv_mul {m s : ℕ} (hs : 0 < s) : m ≤ ((m + s - 1) / s) * s := by
  by_cases hm : m = 0
  · omega
  · have hq := Nat.div_add_mod (m + s - 1) s
    have hmod := Nat.mod_lt (m + s - 1) hs
    rw [Nat.mul_comm] at hq
    omega

theorem bitRank_le (B : List Bool) (i : ℕ) : bitRank B i ≤ min i B.length := by
  unfold bitRank
  calc (B.take i).count true
      ≤ (B.take i).length := List.count_le_length
    _ = min i B.length := List.length_take

theorem bitRank_mono (B : List Bool) {i j : ℕ} (hij : i ≤ j) : bitRank B i ≤ bitRank B j := by
  unfold bitRank
  have htake : B.take i = (B.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
  have hsplit : B.take j = B.take i ++ (B.take j).drop i := by
    rw [htake]; exact (List.take_append_drop i _).symm
  rw [hsplit, List.count_append]
  omega

theorem bitRank_add (B : List Bool) (a b : ℕ) :
    bitRank B (a + b) = bitRank B a + ((B.drop a).take b).count true := by
  unfold bitRank
  rw [List.take_add, List.count_append]

theorem bitRank_length (B : List Bool) : bitRank B B.length = B.count true := by
  simp [bitRank]

theorem onesPositions_pairwise_lt (B : List Bool) : (onesPositions B).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem filter_range_length_eq_count (B : List Bool) :
    ∀ k ≤ B.length, ((List.range k).filter fun idx ↦ B.getD idx false).length =
      (B.take k).count true := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
      List.take_add_one, List.count_append]
    have hget : B[k]? = some B[k] := List.getElem?_eq_getElem hk
    rw [hget]
    have hgetD : B.getD k false = B[k] := by simp [List.getD, hget]
    simp only [List.filter_cons, hgetD, List.filter_nil, Option.toList_some, List.count_singleton]
    cases B[k] <;> simp

theorem onesPositions_length (B : List Bool) : (onesPositions B).length = B.count true := by
  unfold onesPositions
  rw [filter_range_length_eq_count B B.length (le_refl _), List.take_length]

theorem onesPositions_mem_iff (B : List Bool) (idx : ℕ) :
    idx ∈ onesPositions B ↔ idx < B.length ∧ B.getD idx false = true := by
  simp [onesPositions]

theorem onesPositions_getElem_lt_length (B : List Bool) {j : ℕ}
    (hj : j < (onesPositions B).length) : (onesPositions B)[j] < B.length :=
  ((onesPositions_mem_iff B _).mp (List.getElem_mem hj)).1

theorem onesPositions_getElem_bit (B : List Bool) {j : ℕ}
    (hj : j < (onesPositions B).length) : B.getD (onesPositions B)[j] false = true :=
  ((onesPositions_mem_iff B _).mp (List.getElem_mem hj)).2

theorem onesPositions_strictMono (B : List Bool) {j₁ j₂ : ℕ}
    (h12 : j₁ < j₂) (h2 : j₂ < (onesPositions B).length) :
    (onesPositions B)[j₁] < (onesPositions B)[j₂] :=
  List.pairwise_iff_getElem.mp (onesPositions_pairwise_lt B) j₁ j₂ (by omega) h2 h12

/-- Prefix rank at the `j`-th `1`-bit equals `j`. -/
theorem bitRank_onesPositions (B : List Bool) {j : ℕ} (hj : j < (onesPositions B).length) :
    bitRank B (onesPositions B)[j] = j := by
  set idx := (onesPositions B)[j]
  have hidx_lt : idx < B.length := onesPositions_getElem_lt_length B hj
  unfold bitRank
  rw [← filter_range_length_eq_count B idx (Nat.le_of_lt hidx_lt)]
  have htake : (onesPositions B).take j = (List.range idx).filter fun t ↦ B.getD t false := by
    have hsplit := range_prefix_split (Nat.le_of_lt hidx_lt)
    have hfilt : onesPositions B =
        ((List.range idx).filter fun t ↦ B.getD t false) ++
        (((List.range B.length).drop idx).filter fun t ↦ B.getD t false) := by
      unfold onesPositions
      conv_lhs => rw [hsplit]
      exact List.filter_append _ _
    set L₁ := (List.range idx).filter fun t ↦ B.getD t false
    set L₂ := ((List.range B.length).drop idx).filter fun t ↦ B.getD t false
    have hL₁_lt : ∀ x ∈ L₁, x < idx := fun x hx ↦ List.mem_range.mp (List.mem_filter.mp hx).1
    have hL₂_ge : ∀ x ∈ L₂, idx ≤ x := by
      intro x hx
      have hmem := (List.mem_filter.mp hx).1
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨k, _, rfl⟩ := hmem
      simp only [List.getElem_drop, List.getElem_range]
      omega
    have hlen_eq : L₁.length = j := by
      by_contra hne
      have hcase : L₁.length < j ∨ j < L₁.length := by omega
      rcases hcase with hlt | hgt
      · have hpos_mem : (onesPositions B)[L₁.length]'(by omega) ∈ L₂ := by
          have : (onesPositions B)[L₁.length]'(by omega) = L₂[0]'(by
              have h1 : (onesPositions B).length = L₁.length + L₂.length := by
                rw [hfilt, List.length_append]
              omega) := by
            simp only [hfilt]
            rw [List.getElem_append_right (le_refl _)]
            simp
          rw [this]
          exact List.getElem_mem _
        have h1 := onesPositions_strictMono B hlt hj
        have h2 := hL₂_ge _ hpos_mem
        omega
      · have hmem : (onesPositions B)[j] ∈ L₁ := by
          have : (onesPositions B)[j] = L₁[j]'hgt := by
            simp only [hfilt]
            rw [List.getElem_append_left hgt]
          rw [this]
          exact List.getElem_mem _
        have := hL₁_lt _ hmem
        omega
    rw [hfilt, List.take_append_of_le_length (by omega), ← hlen_eq, List.take_length]
  rw [← htake, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]

/-! ## Word Extraction and Four-Russians Micro-Tables -/

/-- Extract a `width`-bit natural number `< 2 ^ width` from `B` starting at index `start`,
with bit `k` equal to `B.getD (start + k) false`. -/
def extractWord (B : List Bool) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 =>
    extractWord B start w ||| if B.getD (start + w) false then 2 ^ w else 0

theorem extractWord_lt (B : List Bool) (start width : ℕ) :
    extractWord B start width < 2 ^ width := by
  induction width with
  | zero => simp [extractWord]
  | succ w ih =>
    unfold extractWord
    have hpow : 2 ^ w < 2 ^ (w + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self w)
    split_ifs
    · exact Nat.or_lt_two_pow (lt_trans ih hpow) hpow
    · simp only [Nat.or_zero]
      exact lt_trans ih hpow

theorem extractWord_testBit (B : List Bool) (start width k : ℕ) :
    (extractWord B start width).testBit k = (decide (k < width) && B.getD (start + k) false) := by
  induction width with
  | zero => simp [extractWord]
  | succ w ih =>
    unfold extractWord
    rw [Nat.testBit_or, ih]
    by_cases hb : B.getD (start + w) false = true
    · simp only [hb, ↓reduceIte, Nat.testBit_two_pow]
      by_cases hk : k < w
      · have hlt' : k < w + 1 := by omega
        have hne : w ≠ k := by omega
        simp [hk, hlt', hne]
      · by_cases hkw : k = w
        · subst hkw
          simp only [lt_self_iff_false, decide_false, Bool.false_and, Bool.false_or,
            Nat.lt_add_one, decide_true, Bool.true_and, hb]
        · have hgt : ¬ k < w + 1 := by omega
          have hne : w ≠ k := by omega
          simp [hk, hgt, hne]
    · have hbf : B.getD (start + w) false = false := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.or_false]
      by_cases hk : k < w
      · have hlt' : k < w + 1 := by omega
        simp [hk, hlt']
      · by_cases hkw : k = w
        · subst hkw
          simp only [lt_self_iff_false, decide_false, Bool.false_and, Nat.lt_add_one, decide_true,
            Bool.true_and, hbf]
        · have hgt : ¬ k < w + 1 := by omega
          simp [hk, hgt]

/-- Four-Russians `rank` entry for a `width`-bit word `w` at offset `off`. -/
def wordRank (w off : ℕ) : ℕ :=
  ((List.range off).filter fun k ↦ w.testBit k).length

/-- Four-Russians `select` entry for a `width`-bit word `w` and 0-indexed rank `r`. -/
def wordSelect (width w r : ℕ) : Option ℕ :=
  ((List.range width).filter fun k ↦ w.testBit k)[r]?

theorem wordRank_extractWord (B : List Bool) (start width off : ℕ) (hoff : off ≤ width) :
    wordRank (extractWord B start width) off = ((B.drop start).take off).count true := by
  unfold wordRank
  induction off with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih (by omega),
      List.take_add_one, List.count_append]
    have htb : (extractWord B start width).testBit k = B.getD (start + k) false := by
      rw [extractWord_testBit]
      have hk : k < width := by omega
      simp [hk]
    simp only [List.filter_cons, htb, List.filter_nil]
    by_cases hlt : start + k < B.length
    · have hget : (B.drop start)[k]? = some B[start + k] := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem hlt]
      have hgetD : B.getD (start + k) false = B[start + k] := by
        simp [List.getD, List.getElem?_eq_getElem hlt]
      rw [hget, hgetD]
      cases B[start + k] <;> simp
    · have hnoneB : B[start + k]? = none := List.getElem?_eq_none (by omega)
      have hnone : (B.drop start)[k]? = none := by rw [List.getElem?_drop, hnoneB]
      have hgetD : B.getD (start + k) false = false := by simp [List.getD, hnoneB]
      rw [hnone, hgetD]
      simp

theorem wordSelect_extractWord (B : List Bool) {start width j₀ r : ℕ}
    (hj₀ : j₀ < (onesPositions B).length) (hstart : (onesPositions B)[j₀] = start)
    (hjr : j₀ + r < (onesPositions B).length)
    (hspan : (onesPositions B)[j₀ + r] - start < width) :
    wordSelect width (extractWord B start width) r =
      some ((onesPositions B)[j₀ + r] - start) := by
  unfold wordSelect
  set L := (List.range width).filter fun k ↦ (extractWord B start width).testBit k
  have hL_eq : L = (List.range width).filter fun k ↦ B.getD (start + k) false := by
    refine List.filter_congr fun k hk ↦ ?_
    rw [extractWord_testBit]
    have hkw : k < width := List.mem_range.mp hk
    simp [hkw]
  set target := (onesPositions B)[j₀ + r] - start
  have hge_r : start ≤ (onesPositions B)[j₀ + r] := by
    rw [← hstart]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hjr)
  have hsplit := range_prefix_split (Nat.le_of_lt hspan)
  have hL_split : L =
      ((List.range target).filter fun k ↦ B.getD (start + k) false) ++
      (((List.range width).drop target).filter fun k ↦ B.getD (start + k) false) := by
    rw [hL_eq]
    conv_lhs => rw [hsplit]
    exact List.filter_append _ _
  have hpref_len : ((List.range target).filter fun k ↦ B.getD (start + k) false).length = r := by
    have h1 := wordRank_extractWord B start width target (Nat.le_of_lt hspan)
    have h2 : wordRank (extractWord B start width) target =
        ((List.range target).filter fun k ↦ B.getD (start + k) false).length := by
      unfold wordRank
      congr 1
      refine List.filter_congr fun k hk ↦ ?_
      rw [extractWord_testBit]
      have : k < width := lt_trans (List.mem_range.mp hk) hspan
      simp [this]
    have h3 : bitRank B (start + target) =
        bitRank B start + ((B.drop start).take target).count true :=
      bitRank_add B start target
    have hst : start + target = (onesPositions B)[j₀ + r] := Nat.add_sub_cancel' hge_r
    have hr1 : bitRank B start = j₀ := by rw [← hstart]; exact bitRank_onesPositions B hj₀
    have hr2 : bitRank B (start + target) = j₀ + r := by
      rw [hst]; exact bitRank_onesPositions B hjr
    omega
  have hsuff_head :
      (((List.range width).drop target).filter fun k ↦ B.getD (start + k) false)[0]? =
      some target := by
    have hdrop : (List.range width).drop target =
        target :: (List.range width).drop (target + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]
      simp
    rw [hdrop, List.filter_cons]
    have hbit : B.getD (start + target) false = true := by
      rw [Nat.add_sub_cancel' hge_r]
      exact onesPositions_getElem_bit B hjr
    simp only [hbit, ↓reduceIte, List.getElem?_cons_zero]
  rw [hL_split, List.getElem?_append_right (by omega), hpref_len, Nat.sub_self, hsuff_head]

/-! ## Concrete FID Data Structure -/

/-- Concrete succinct Fully Indexable Dictionary (FID) implementing Jacobson `rank` and
Clark `select` with explicit auxiliary tables. -/
structure FID where
  /-- Underlying raw bitstring `B` of length `n`. -/
  bits : List Bool
  /-- Jacobson superblock cumulative ranks (`superblockRank[q] = rank₁(B, q · S)`). -/
  superblockRank : List ℕ
  /-- Jacobson block cumulative ranks relative to their superblock. -/
  blockRank : List ℕ
  /-- Four-Russians `rank` lookup table (`2 ^ b × (b + 1)`). -/
  rankTable : List (List ℕ)
  /-- Clark super-chunk start positions (`scStart[g] = ones[g · s₁]`). -/
  scStart : List ℕ
  /-- Clark super-chunk sparseness flags. -/
  scIsSparse : List Bool
  /-- Explicit positions for sparse super-chunks (empty list for dense super-chunks). -/
  scSparseEntries : List (List ℕ)
  /-- Clark sub-chunk relative start offsets inside each dense super-chunk. -/
  subStart : List (List ℕ)
  /-- Clark sub-chunk sparseness flags inside each dense super-chunk. -/
  subIsSparse : List (List Bool)
  /-- Explicit relative offsets for sparse sub-chunks (empty for dense sub-chunks). -/
  subSparseEntries : List (List (List ℕ))
  /-- Four-Russians `select` lookup table (`2 ^ b × b`). -/
  selectTable : List (List (Option ℕ))

namespace FID

private def scSparseFlag (B : List Bool) (g : ℕ) : Bool :=
  let ones := onesPositions B
  let s₁ := fidSCSize B.length
  let T₁ := fidSCThresh B.length
  decide (ones.length < (g + 1) * s₁ ∨
    T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0)

private def subSparseFlag (B : List Bool) (g h : ℕ) : Bool :=
  let ones := onesPositions B
  let s₁ := fidSCSize B.length
  let s₂ := fidSubSize B.length
  let b := fidBlock B.length
  decide (s₁ < (h + 1) * s₂ ∨
    b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0)

/-- Build the concrete Jacobson + Clark `FID` for bitstring `B`. For `B.length < 16`, all
auxiliary tables are empty (`0` extra bits) and queries scan `B` directly in `≤ 16` steps. -/
def build (B : List Bool) : FID :=
  if B.length < 16 then
    { bits := B
      superblockRank := []
      blockRank := []
      rankTable := []
      scStart := []
      scIsSparse := []
      scSparseEntries := []
      subStart := []
      subIsSparse := []
      subSparseEntries := []
      selectTable := [] }
  else
    let n := B.length
    let L := fidL n
    let b := fidBlock n
    let S := fidSuperblock n
    let s₁ := fidSCSize n
    let s₂ := fidSubSize n
    let ones := onesPositions B
    let numSC := (ones.length + s₁ - 1) / s₁
    let numSub := (s₁ + s₂ - 1) / s₂
    { bits := B
      superblockRank := (List.range (n / S + 1)).map fun q ↦ bitRank B (q * S)
      blockRank := (List.range (n / b + 1)).map fun r ↦
        bitRank B (r * b) - bitRank B ((r / L) * S)
      rankTable := (List.range (2 ^ b)).map fun w ↦
        (List.range (b + 1)).map fun off ↦ wordRank w off
      scStart := (List.range numSC).map fun g ↦ ones.getD (g * s₁) 0
      scIsSparse := (List.range numSC).map (scSparseFlag B)
      scSparseEntries := (List.range numSC).map fun g ↦
        if scSparseFlag B g then (ones.drop (g * s₁)).take s₁ else []
      subStart := (List.range numSC).map fun g ↦
        if scSparseFlag B g then []
        else
          let base := ones.getD (g * s₁) 0
          (List.range numSub).map fun h ↦ ones.getD (g * s₁ + h * s₂) base - base
      subIsSparse := (List.range numSC).map fun g ↦
        if scSparseFlag B g then []
        else (List.range numSub).map (subSparseFlag B g)
      subSparseEntries := (List.range numSC).map fun g ↦
        if scSparseFlag B g then []
        else
          let base := ones.getD (g * s₁) 0
          (List.range numSub).map fun h ↦
            if subSparseFlag B g h then
              let cnt := min s₂ (s₁ - h * s₂)
              ((ones.drop (g * s₁ + h * s₂)).take cnt).map (· - base)
            else []
      selectTable := (List.range (2 ^ b)).map fun w ↦
        (List.range b).map fun r ↦ wordSelect b w r }

/-- Constant-time bit access (`1` Word-RAM operation). -/
def access (D : FID) (i : ℕ) : Bool :=
  D.bits.getD i false

/-- Constant-time `rank₁(D, i)` using Jacobson's 2-level directory and Four-Russians table. -/
def rank (D : FID) (i : ℕ) : ℕ :=
  if D.bits.length < 16 then
    bitRank D.bits i
  else
    let n := D.bits.length
    let L := fidL n
    let b := fidBlock n
    let r := i / b
    let q := r / L
    let off := i % b
    let w := extractWord D.bits (r * b) b
    D.superblockRank.getD q 0 + D.blockRank.getD r 0 + (D.rankTable.getD w []).getD off 0

/-- Exact Word-RAM operation count of `D.rank`. -/
def rankSteps (D : FID) : ℕ :=
  if D.bits.length < 16 then D.bits.length + 1 else 4

/-- Constant-time `select₁(D, j)` using Clark's 2-level sparse/dense directory and Four-Russians
table. -/
def select (D : FID) (j : ℕ) : Option ℕ :=
  if D.bits.length < 16 then
    bitSelect D.bits j
  else
    let n := D.bits.length
    let b := fidBlock n
    let s₁ := fidSCSize n
    let s₂ := fidSubSize n
    let g := j / s₁
    let r₁ := j % s₁
    if g ≥ D.scIsSparse.length then
      none
    else if D.scIsSparse.getD g false then
      (D.scSparseEntries.getD g [])[r₁]?
    else
      let h := r₁ / s₂
      let r₂ := r₁ % s₂
      let scBase := D.scStart.getD g 0
      if (D.subIsSparse.getD g []).getD h false then
        ((D.subSparseEntries.getD g []).getD h [])[r₂]?.map (scBase + ·)
      else
        let subOff := (D.subStart.getD g []).getD h 0
        let base := scBase + subOff
        let w := extractWord D.bits base b
        ((D.selectTable.getD w []).getD r₂ none).map (base + ·)

/-- Exact Word-RAM operation count of `D.select`. -/
def selectSteps (D : FID) : ℕ :=
  if D.bits.length < 16 then D.bits.length + 1 else 5

/-- Total bit consumption of all auxiliary `rank` and `select` tables stored in `D`. -/
def extraBits (D : FID) : ℕ :=
  if D.bits.length < 16 then 0
  else
    let n := D.bits.length
    let S := fidSuperblock n
    let b := fidBlock n
    let T₁ := fidSCThresh n
    let wN := Nat.clog 2 (n + 1)
    let wS := Nat.clog 2 (S + 1)
    let wB := Nat.clog 2 (b + 1)
    let wT := Nat.clog 2 (T₁ + 1)
    let sbBits := D.superblockRank.length * wN
    let blkBits := D.blockRank.length * wS
    let rTabBits := (D.rankTable.map List.length).sum * wB
    let scStartBits := D.scStart.length * wN + D.scIsSparse.length
    let scSparseBits := (D.scSparseEntries.map List.length).sum * wN
    let subStartBits := (D.subStart.map List.length).sum * wT +
      (D.subIsSparse.map List.length).sum
    let subSparseBits :=
      (D.subSparseEntries.map fun rows ↦ (rows.map List.length).sum).sum * wT
    let sTabBits := (D.selectTable.map List.length).sum * (wB + 1)
    sbBits + blkBits + rTabBits + scStartBits + scSparseBits + subStartBits +
      subSparseBits + sTabBits

/-- Total bit consumption of `D`: `n` raw bits plus `D.extraBits`. -/
def totalBits (D : FID) : ℕ :=
  D.bits.length + D.extraBits

theorem totalBits_eq (D : FID) : D.totalBits = D.bits.length + D.extraBits := by
  rw [totalBits]

theorem bits_length_le_totalBits (D : FID) : D.bits.length ≤ D.totalBits := by
  rw [totalBits_eq]; omega

theorem bits_build (B : List Bool) : (build B).bits = B := by
  unfold build
  split_ifs <;> rfl

theorem access_build (B : List Bool) (i : ℕ) : (build B).access i = bitAccess B i := by
  unfold access bitAccess
  rw [bits_build]

theorem rankSteps_le (D : FID) : D.rankSteps ≤ 16 := by
  unfold rankSteps
  split_ifs <;> omega

theorem selectSteps_le (D : FID) : D.selectSteps ≤ 16 := by
  unfold selectSteps
  split_ifs <;> omega

/-! ### Field Projection Helpers for `build` (`B.length ≥ 16`) -/

private theorem superblockRank_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).superblockRank =
      (List.range (B.length / fidSuperblock B.length + 1)).map fun q ↦
        bitRank B (q * fidSuperblock B.length) := by
  simp [build, h]

private theorem blockRank_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).blockRank =
      (List.range (B.length / fidBlock B.length + 1)).map fun r ↦
        bitRank B (r * fidBlock B.length) -
          bitRank B ((r / fidL B.length) * fidSuperblock B.length) := by
  simp [build, h]

private theorem rankTable_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).rankTable =
      (List.range (2 ^ fidBlock B.length)).map fun w ↦
        (List.range (fidBlock B.length + 1)).map fun off ↦ wordRank w off := by
  simp [build, h]

private theorem scStart_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).scStart =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        fun g ↦ (onesPositions B).getD (g * fidSCSize B.length) 0 := by
  simp [build, h]

private theorem scIsSparse_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).scIsSparse =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        (scSparseFlag B) := by
  simp [build, h]

private theorem scSparseEntries_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).scSparseEntries =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        fun g ↦
          if scSparseFlag B g then ((onesPositions B).drop (g * fidSCSize B.length)).take
            (fidSCSize B.length) else [] := by
  simp [build, h]

private theorem subStart_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).subStart =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        fun g ↦
          if scSparseFlag B g then []
          else
            (List.range ((fidSCSize B.length + fidSubSize B.length - 1) / fidSubSize B.length)).map
              fun h ↦
                (onesPositions B).getD (g * fidSCSize B.length + h * fidSubSize B.length)
                  ((onesPositions B).getD (g * fidSCSize B.length) 0) -
                (onesPositions B).getD (g * fidSCSize B.length) 0 := by
  simp [build, h]

private theorem subIsSparse_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).subIsSparse =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        fun g ↦
          if scSparseFlag B g then []
          else
            (List.range ((fidSCSize B.length + fidSubSize B.length - 1) / fidSubSize B.length)).map
              (subSparseFlag B g) := by
  simp [build, h]

private theorem subSparseEntries_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).subSparseEntries =
      (List.range (((onesPositions B).length + fidSCSize B.length - 1) / fidSCSize B.length)).map
        fun g ↦
          if scSparseFlag B g then []
          else
            (List.range ((fidSCSize B.length + fidSubSize B.length - 1) / fidSubSize B.length)).map
              fun h ↦
                if subSparseFlag B g h then
                  (((onesPositions B).drop (g * fidSCSize B.length + h * fidSubSize B.length)).take
                    (min (fidSubSize B.length) (fidSCSize B.length - h * fidSubSize B.length))).map
                    (· - (onesPositions B).getD (g * fidSCSize B.length) 0)
                else [] := by
  simp [build, h]

private theorem selectTable_build {B : List Bool} (h : ¬ B.length < 16) :
    (build B).selectTable =
      (List.range (2 ^ fidBlock B.length)).map fun w ↦
        (List.range (fidBlock B.length)).map fun r ↦ wordSelect (fidBlock B.length) w r := by
  simp [build, h]

/-! ## Correctness of `rank` and `select` -/

/-- Exact correctness of Jacobson `rank`: for every `i ≤ B.length`,
`(FID.build B).rank i = bitRank B i`. -/
theorem rank_build (B : List Bool) {i : ℕ} (hi : i ≤ B.length) :
    (build B).rank i = bitRank B i := by
  unfold rank
  rw [bits_build]
  by_cases hsmall : B.length < 16
  · simp [hsmall]
  · simp only [hsmall, ↓reduceIte]
    have hn : 16 ≤ B.length := by omega
    obtain ⟨hL, _, hb, hS, _, _⟩ := fidParams_pos hn
    set n := B.length with hn_def
    set L := fidL n with hL_def
    set b := fidBlock n with hb_def
    set S := fidSuperblock n with hS_def
    set r := i / b
    set q := r / L
    set off := i % b
    set w := extractWord B (r * b) b
    have hr_le : r ≤ n / b := Nat.div_le_div_right hi
    have hq_le : q ≤ n / S := by
      have hS_eq : S = b * L := fidSuperblock_eq n
      rw [hS_eq]
      change (i / b) / L ≤ n / (b * L)
      rw [Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right hi
    have hw_lt : w < 2 ^ b := extractWord_lt B (r * b) b
    have hoff_lt : off < b := Nat.mod_lt i (by omega)
    have hsb_get : (build B).superblockRank.getD q 0 = bitRank B (q * S) := by
      rw [superblockRank_build hsmall]
      simp only [← hn_def, ← hS_def, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega : q < n / S + 1), Option.map_some, Option.getD_some]
    have hblk_get : (build B).blockRank.getD r 0 =
        bitRank B (r * b) - bitRank B (q * S) := by
      rw [blockRank_build hsmall]
      simp only [← hn_def, ← hb_def, ← hL_def, ← hS_def, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range (by omega : r < n / b + 1), Option.map_some,
        Option.getD_some]
      rfl
    have htab_get : ((build B).rankTable.getD w []).getD off 0 = wordRank w off := by
      rw [rankTable_build hsmall]
      simp only [← hn_def, ← hb_def, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hw_lt, Option.map_some, Option.getD_some,
        List.getElem?_range (by omega : off < b + 1)]
    rw [hsb_get, hblk_get, htab_get, wordRank_extractWord B (r * b) b off (Nat.le_of_lt hoff_lt)]
    have hqS_le : q * S ≤ r * b := by
      have h1 : q * L ≤ r := Nat.div_mul_le_self r L
      have hS_eq : S = b * L := fidSuperblock_eq n
      rw [hS_eq]
      calc q * (b * L) = (q * L) * b := by ring
        _ ≤ r * b := Nat.mul_le_mul_right b h1
    have hmono : bitRank B (q * S) ≤ bitRank B (r * b) := bitRank_mono B hqS_le
    have hdecomp : r * b + off = i := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i b
    have hadd := bitRank_add B (r * b) off
    rw [hdecomp] at hadd
    omega

/-- Exact correctness of Clark `select`: for every `j`, `(FID.build B).select j = bitSelect B j`. -/
theorem select_build (B : List Bool) (j : ℕ) :
    (build B).select j = bitSelect B j := by
  unfold select
  rw [bits_build]
  by_cases hsmall : B.length < 16
  · simp [hsmall]
  · simp only [hsmall, ↓reduceIte]
    have hn : 16 ≤ B.length := by omega
    obtain ⟨_, _, hb, _, hs1, hs2⟩ := fidParams_pos hn
    set n := B.length with hn_def
    set b := fidBlock n with hb_def
    set s₁ := fidSCSize n with hs1_def
    set T₁ := fidSCThresh n with hT1_def
    set s₂ := fidSubSize n with hs2_def
    set ones := onesPositions B with hones_def
    set m := ones.length with hm_def
    set numSC := (m + s₁ - 1) / s₁ with hnumSC_def
    set g := j / s₁
    set r₁ := j % s₁
    have hg_mul : g * s₁ + r₁ = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j s₁
    have hr₁_lt : r₁ < s₁ := Nat.mod_lt j (by omega)
    have hlen_sc : (build B).scIsSparse.length = numSC := by
      rw [scIsSparse_build hsmall, List.length_map, List.length_range]
    rw [hlen_sc]
    by_cases hge : g ≥ numSC
    · simp only [hge, ↓reduceIte]
      have hjm : m ≤ j := by
        have h1 : m ≤ numSC * s₁ := le_ceildiv_mul (by omega)
        have h2 : numSC * s₁ ≤ g * s₁ := Nat.mul_le_mul_right s₁ hge
        omega
      unfold bitSelect
      exact (List.getElem?_eq_none hjm).symm
    · have hg_lt : g < numSC := by omega
      simp only [hge, ↓reduceIte]
      have hsc_flag : (build B).scIsSparse.getD g false = scSparseFlag B g := by
        rw [scIsSparse_build hsmall]
        simp only [← hn_def, ← hs1_def, ← hones_def, ← hm_def, ← hnumSC_def,
          List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hg_lt, Option.map_some, Option.getD_some]
      rw [hsc_flag]
      by_cases hsp1 : scSparseFlag B g = true
      · simp only [hsp1, ↓reduceIte]
        have hent : (build B).scSparseEntries.getD g [] = (ones.drop (g * s₁)).take s₁ := by
          rw [scSparseEntries_build hsmall]
          simp only [← hn_def, ← hs1_def, ← hones_def, ← hm_def, ← hnumSC_def,
            List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hg_lt, Option.map_some, Option.getD_some, hsp1, ↓reduceIte]
        rw [hent, List.getElem?_take_of_lt hr₁_lt, List.getElem?_drop, hg_mul]
        rfl
      · have hsp1_f : scSparseFlag B g = false := Bool.eq_false_iff.mpr hsp1
        simp only [hsp1_f, Bool.false_eq_true, ↓reduceIte]
        have hsc_dense : (g + 1) * s₁ ≤ m ∧
            ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0 < T₁ := by
          have hnot : ¬ (m < (g + 1) * s₁ ∨
              T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0) := by
            intro hc; exact hsp1 (by unfold scSparseFlag; exact decide_eq_true hc)
          push Not at hnot
          exact hnot
        have hsc_step : (g + 1) * s₁ = g * s₁ + s₁ := Nat.succ_mul g s₁
        have hsc_start_lt : g * s₁ < m := by omega
        have hj_lt : j < m := by omega
        set h := r₁ / s₂
        set r₂ := r₁ % s₂
        have hh_mul : h * s₂ + r₂ = r₁ := by rw [Nat.mul_comm]; exact Nat.div_add_mod r₁ s₂
        have hr₂_lt : r₂ < s₂ := Nat.mod_lt r₁ (by omega)
        set numSub := (s₁ + s₂ - 1) / s₂ with hnumSub_def
        have hh_lt : h < numSub := by
          have h1 : h * s₂ ≤ r₁ := Nat.div_mul_le_self r₁ s₂
          have h3 : (h + 1) * s₂ ≤ s₁ + s₂ - 1 := by
            rw [Nat.succ_mul]; omega
          have h4 : h + 1 ≤ (s₁ + s₂ - 1) / s₂ := (Nat.le_div_iff_mul_le (by omega)).mpr h3
          omega
        have hscBase : (build B).scStart.getD g 0 = ones[g * s₁]'hsc_start_lt := by
          rw [scStart_build hsmall]
          simp only [← hn_def, ← hs1_def, ← hones_def, ← hm_def, ← hnumSC_def,
            List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hg_lt, Option.map_some, Option.getD_some,
            List.getElem?_eq_getElem hsc_start_lt]
        have hsub_flag : ((build B).subIsSparse.getD g []).getD h false = subSparseFlag B g h := by
          rw [subIsSparse_build hsmall]
          simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
            ← hnumSub_def, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range hg_lt, Option.map_some, Option.getD_some, hsp1_f,
            Bool.false_eq_true, ↓reduceIte, List.getElem?_range hh_lt]
        rw [hsub_flag, hscBase]
        by_cases hsp2 : subSparseFlag B g h = true
        · simp only [hsp2, ↓reduceIte]
          have hcnt : r₂ < min s₂ (s₁ - h * s₂) := by omega
          have hsub_ent : ((build B).subSparseEntries.getD g []).getD h [] =
              ((ones.drop (g * s₁ + h * s₂)).take (min s₂ (s₁ - h * s₂))).map
                (· - ones[g * s₁]'hsc_start_lt) := by
            rw [subSparseEntries_build hsmall]
            simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
              ← hnumSub_def, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hg_lt, Option.map_some, Option.getD_some, hsp1_f,
              Bool.false_eq_true, ↓reduceIte, List.getElem?_range hh_lt, hsp2,
              List.getElem?_eq_getElem hsc_start_lt]
          rw [hsub_ent, List.getElem?_map, List.getElem?_take_of_lt hcnt, List.getElem?_drop]
          have hidx_eq : g * s₁ + h * s₂ + r₂ = j := by omega
          rw [hidx_eq, List.getElem?_eq_getElem hj_lt]
          unfold bitSelect
          rw [List.getElem?_eq_getElem hj_lt]
          simp only [Option.map_some]
          congr 1
          have hle : ones[g * s₁]'hsc_start_lt ≤ ones[j]'hj_lt := by
            by_cases h0 : g * s₁ = j
            · simp [h0]
            · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hj_lt)
          exact Nat.add_sub_cancel' hle
        · have hsp2_f : subSparseFlag B g h = false := Bool.eq_false_iff.mpr hsp2
          simp only [hsp2_f, Bool.false_eq_true, ↓reduceIte]
          have hsub_dense : (h + 1) * s₂ ≤ s₁ ∧
              ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0 < b := by
            have hnot : ¬ (s₁ < (h + 1) * s₂ ∨
                b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0) := by
              intro hc; exact hsp2 (by unfold subSparseFlag; exact decide_eq_true hc)
            push Not at hnot
            exact hnot
          have hsub_step : (h + 1) * s₂ = h * s₂ + s₂ := Nat.succ_mul h s₂
          have hsub_idx_lt : g * s₁ + h * s₂ < m := by omega
          have hsub_end_lt : g * s₁ + (h + 1) * s₂ - 1 < m := by omega
          have hsubOff : ((build B).subStart.getD g []).getD h 0 =
              ones[g * s₁ + h * s₂]'hsub_idx_lt - ones[g * s₁]'hsc_start_lt := by
            rw [subStart_build hsmall]
            simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
              ← hnumSub_def, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hg_lt, Option.map_some, Option.getD_some, hsp1_f,
              Bool.false_eq_true, ↓reduceIte, List.getElem?_range hh_lt,
              List.getElem?_eq_getElem hsc_start_lt, List.getElem?_eq_getElem hsub_idx_lt]
          rw [hsubOff]
          have hle_sub : ones[g * s₁]'hsc_start_lt ≤ ones[g * s₁ + h * s₂]'hsub_idx_lt := by
            by_cases hh0 : h * s₂ = 0
            · simp [hh0]
            · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hsub_idx_lt)
          have hbase_eq : ones[g * s₁]'hsc_start_lt +
              (ones[g * s₁ + h * s₂]'hsub_idx_lt - ones[g * s₁]'hsc_start_lt) =
              ones[g * s₁ + h * s₂]'hsub_idx_lt := Nat.add_sub_cancel' hle_sub
          rw [hbase_eq]
          set base := ones[g * s₁ + h * s₂]'hsub_idx_lt
          set w := extractWord B base b
          have hw_lt : w < 2 ^ b := extractWord_lt B base b
          have hlen_ones : (onesPositions B).length = m := rfl
          have hlt_sub : ∀ t ≤ s₂ - 1, g * s₁ + h * s₂ + t < ones.length := by
            intro t ht
            have h1 : (g + 1) * s₁ ≤ ones.length := hsc_dense.1
            have h2 : (h + 1) * s₂ ≤ s₁ := hsub_dense.1
            omega
          have hr₂_lt_b : r₂ < b := by
            have hspan_le : ones[g * s₁ + (h + 1) * s₂ - 1]'hsub_end_lt - base < b := by
              have h1 := hsub_dense.2
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub_end_lt,
                List.getElem?_eq_getElem hsub_idx_lt, Option.getD_some] at h1
              exact h1
            have hstrict : ∀ t (ht : t ≤ s₂ - 1),
                base + t ≤ ones[g * s₁ + h * s₂ + t]'(hlt_sub t ht) := by
              intro t
              induction t with
              | zero => intro _; simp [base]
              | succ t iht =>
                intro ht
                have h1 := iht (by omega)
                have h2 : ones[g * s₁ + h * s₂ + t]'(hlt_sub t (by omega)) <
                    ones[g * s₁ + h * s₂ + (t + 1)]'(hlt_sub (t + 1) ht) :=
                  onesPositions_strictMono B (by omega) (hlt_sub (t + 1) ht)
                omega
            have hbound := hstrict (s₂ - 1) (le_refl _)
            have heq_end : g * s₁ + h * s₂ + (s₂ - 1) = g * s₁ + (h + 1) * s₂ - 1 := by omega
            simp only [heq_end] at hbound
            omega
          have hstab_get : ((build B).selectTable.getD w []).getD r₂ none = wordSelect b w r₂ := by
            rw [selectTable_build hsmall]
            simp only [← hn_def, ← hb_def, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hw_lt, Option.map_some, Option.getD_some,
              List.getElem?_range hr₂_lt_b]
          rw [hstab_get]
          have hspan_r₂ : ones[g * s₁ + h * s₂ + r₂]'(hlt_sub r₂ (by omega)) - base < b := by
            have h1 := hsub_dense.2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsub_end_lt,
              List.getElem?_eq_getElem hsub_idx_lt, Option.getD_some] at h1
            have hle_r : ones[g * s₁ + h * s₂ + r₂]'(hlt_sub r₂ (by omega)) ≤
                ones[g * s₁ + (h + 1) * s₂ - 1]'hsub_end_lt := by
              by_cases he : r₂ = s₂ - 1
              · have heq : g * s₁ + h * s₂ + r₂ = g * s₁ + (h + 1) * s₂ - 1 := by omega
                simp [heq]
              · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hsub_end_lt)
            omega
          have hws := wordSelect_extractWord B hsub_idx_lt rfl (hlt_sub r₂ (by omega)) hspan_r₂
          rw [hws]
          simp only [Option.map_some]
          have hidx_eq : g * s₁ + h * s₂ + r₂ = j := by omega
          have hle_j : base ≤ ones[g * s₁ + h * s₂ + r₂]'(hlt_sub r₂ (by omega)) := by
            by_cases hr0 : r₂ = 0
            · simp [base, hr0]
            · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) (hlt_sub r₂ (by omega)))
          rw [Nat.add_sub_cancel' hle_j]
          unfold bitSelect
          rw [List.getElem?_eq_getElem hj_lt]
          congr 1
          simp [hidx_eq]

/-! ## Exact Space Bound -/

/-- Counting lemma for pairwise disjoint intervals inside `[0, n)`: if a list `ones` of length
`m` is strictly increasing in `[0, n)`, at most `n / T` full blocks of `s` consecutive entries can
have span `≥ T`. -/
private theorem count_sparse_chunks (B : List Bool) {s T K : ℕ} (hs : 0 < s)
    (hK : K * s ≤ (onesPositions B).length) :
    ((List.range K).filter fun g ↦
      T ≤ (onesPositions B).getD ((g + 1) * s - 1) 0 - (onesPositions B).getD (g * s) 0).length * T
      ≤ B.length := by
  set ones := onesPositions B
  have hsum : ∀ k ≤ K,
      ((List.range k).filter fun g ↦
        T ≤ ones.getD ((g + 1) * s - 1) 0 - ones.getD (g * s) 0).length * T ≤
      if k = 0 then 0 else ones.getD (k * s - 1) 0 + 1 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.filter_append, List.length_append, Nat.add_mul]
      have hih := ih (by omega)
      have hks : (k + 1) * s ≤ K * s := Nat.mul_le_mul_right s hk
      have hstep : (k + 1) * s = k * s + s := Nat.succ_mul k s
      have hhi_lt : (k + 1) * s - 1 < ones.length := by omega
      have hlo_lt : k * s < ones.length := by omega
      have hge_prev : (if k = 0 then 0 else ones.getD (k * s - 1) 0 + 1) ≤
          ones.getD (k * s) 0 := by
        split_ifs with hk0
        · exact Nat.zero_le _
        · have hprev_lt : k * s - 1 < k * s := by
            have : 1 ≤ k * s := Nat.mul_pos (Nat.pos_of_ne_zero hk0) hs
            omega
          have h1 := onesPositions_strictMono B hprev_lt hlo_lt
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : k * s - 1 < ones.length),
            List.getElem?_eq_getElem hlo_lt, Option.getD_some]
          exact h1
      have hlo_le_hi : ones.getD (k * s) 0 ≤ ones.getD ((k + 1) * s - 1) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo_lt,
          List.getElem?_eq_getElem hhi_lt, Option.getD_some]
        by_cases h1 : k * s = (k + 1) * s - 1
        · simp [h1]
        · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hhi_lt)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.filter_cons,
        List.filter_nil]
      split_ifs with hsp
      · rw [decide_eq_true_eq] at hsp
        simp only [List.length_singleton, one_mul]; omega
      · simp only [List.length_nil, zero_mul, Nat.add_zero]; omega
  have hKbound := hsum K (le_refl K)
  by_cases hK0 : K = 0
  · simp [hK0]
  · simp only [hK0, ↓reduceIte] at hKbound
    have hlt : K * s - 1 < ones.length := by
      have : 1 ≤ K * s := Nat.mul_pos (Nat.pos_of_ne_zero hK0) hs
      omega
    have hval : ones[K * s - 1]'hlt < B.length := onesPositions_getElem_lt_length B hlt
    have hget : ones.getD (K * s - 1) 0 = ones[K * s - 1]'hlt := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [hget] at hKbound
    omega

private theorem sum_map_ite_le {β : Type*} (l : List β) (p : β → Bool) (f : β → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, p x = true → f x ≤ M) :
    (l.map fun x ↦ if p x then f x else 0).sum ≤ (l.filter p).length * M := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
    · simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
      have ha := h a List.mem_cons_self hp
      have has := ih (fun x hx ↦ h x (List.mem_cons_of_mem a hx))
      omega

private theorem filter_range_le_of_le (p : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).filter p).length ≤ ((List.range b).filter p).length := by
  conv_rhs => rw [range_prefix_split h, List.filter_append, List.length_append]
  omega

/-- Exact bit-space bound for `FID.build B`: `(FID.build B).totalBits ≤ n + fidOverheadBound n`. -/
theorem totalBits_build_le (B : List Bool) :
    (build B).totalBits ≤ B.length + fidOverheadBound B.length := by
  unfold totalBits extraBits
  rw [bits_build]
  by_cases hsmall : B.length < 16
  · rw [fidOverheadBound_of_lt hsmall]
    simp [hsmall]
  · have hn : 16 ≤ B.length := by omega
    rw [fidOverheadBound_of_ge hn]
    simp only [hsmall, ↓reduceIte]
    obtain ⟨hL, hL2, hb, hS, hs1, hs2⟩ := fidParams_pos hn
    set n := B.length with hn_def
    set L := fidL n
    set b := fidBlock n with hb_def
    set S := fidSuperblock n
    set s₁ := fidSCSize n with hs1_def
    set T₁ := fidSCThresh n with hT1_def
    set s₂ := fidSubSize n with hs2_def
    set ones := onesPositions B with hones_def
    set m := ones.length with hm_def
    have hm_le : m ≤ n := by
      change (onesPositions B).length ≤ B.length
      rw [onesPositions_length]
      exact List.count_le_length
    set numSC := (m + s₁ - 1) / s₁ with hnumSC_def
    have hnumSC_le : numSC ≤ n / s₁ + 1 := by
      have : m + s₁ - 1 ≤ n + s₁ := by omega
      calc (m + s₁ - 1) / s₁ ≤ (n + s₁) / s₁ := Nat.div_le_div_right this
        _ = n / s₁ + 1 := Nat.add_div_right n (by omega)
    have hT₁_pos : 0 < T₁ := by rw [show T₁ = L ^ 4 from fidSCThresh_eq n]; positivity
    have h1 : (build B).superblockRank.length = n / S + 1 := by
      rw [superblockRank_build hsmall, List.length_map, List.length_range]
    have h2 : (build B).blockRank.length = n / b + 1 := by
      rw [blockRank_build hsmall, List.length_map, List.length_range]
    have h3 : ((build B).rankTable.map List.length).sum = 2 ^ b * (b + 1) := by
      rw [rankTable_build hsmall]
      simp only [← hn_def, ← hb_def, List.map_map, Function.comp_def, List.length_map,
        List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    have h4a : (build B).scStart.length = numSC := by
      rw [scStart_build hsmall, List.length_map, List.length_range]
    have h4b : (build B).scIsSparse.length = numSC := by
      rw [scIsSparse_build hsmall, List.length_map, List.length_range]
    set K := m / s₁
    have hK_le : K ≤ n / s₁ := Nat.div_le_div_right hm_le
    have hK_mul : K * s₁ ≤ m := Nat.div_mul_le_self m s₁
    have hnumSC_le_K : numSC ≤ K + 1 := by
      have h1' : m + s₁ - 1 ≤ m + s₁ := by omega
      calc (m + s₁ - 1) / s₁ ≤ (m + s₁) / s₁ := Nat.div_le_div_right h1'
        _ = m / s₁ + 1 := Nat.add_div_right m (by omega)
    -- Sparse super-chunks total entries ≤ (n / T₁ + 1) * s₁
    have h5 : ((build B).scSparseEntries.map List.length).sum ≤ (n / T₁ + 1) * s₁ := by
      have heq : ((build B).scSparseEntries.map List.length).sum =
          ((List.range numSC).map fun g ↦
            if scSparseFlag B g then ((ones.drop (g * s₁)).take s₁).length else 0).sum := by
        rw [scSparseEntries_build hsmall, List.map_map]
        simp only [← hn_def, ← hs1_def, ← hones_def, ← hm_def, ← hnumSC_def]
        congr 1; apply List.map_congr_left; intro g _
        simp only [Function.comp_def]
        split_ifs <;> simp
      rw [heq]
      have hstep := sum_map_ite_le (List.range numSC) (scSparseFlag B)
        (fun g ↦ ((ones.drop (g * s₁)).take s₁).length) s₁ (fun _ _ _ ↦ List.length_take_le _ _)
      have hcongrK : (List.range K).filter (scSparseFlag B) = (List.range K).filter fun g ↦
          T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0 := by
        refine List.filter_congr fun g hg ↦ ?_
        have hgK : g < K := List.mem_range.mp hg
        have hnotlt : ¬ m < (g + 1) * s₁ := by
          have : (g + 1) * s₁ ≤ K * s₁ := Nat.mul_le_mul_right s₁ hgK
          omega
        simp only [scSparseFlag, ← hn_def, ← hs1_def, ← hT1_def, ← hones_def, ← hm_def, hnotlt,
          false_or]
      have hsub : ((List.range numSC).filter (scSparseFlag B)).length ≤
          ((List.range K).filter fun g ↦
            T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0).length + 1 := by
        by_cases hle : numSC ≤ K
        · have hle1 := filter_range_le_of_le (scSparseFlag B) hle
          rw [hcongrK] at hle1
          omega
        · have hnum_eq : numSC = K + 1 := by omega
          rw [hnum_eq, List.range_succ, List.filter_append, List.length_append, hcongrK]
          have : ([K].filter (scSparseFlag B)).length ≤ 1 := List.length_filter_le _ _
          omega
      have hcnt := count_sparse_chunks B (s := s₁) (T := T₁) (K := K) (by omega) hK_mul
      have hdiv : ((List.range K).filter fun g ↦
          T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0).length ≤ n / T₁ :=
        (Nat.le_div_iff_mul_le hT₁_pos).mpr hcnt
      exact hstep.trans (Nat.mul_le_mul_right s₁ (by omega))
    -- Sub-chunk directory entries
    set numSub := (s₁ + s₂ - 1) / s₂ with hnumSub_def
    set H := s₁ / s₂
    have hH_mul : H * s₂ ≤ s₁ := Nat.div_mul_le_self s₁ s₂
    have hnumSub_le : numSub ≤ H + 1 := by
      have : s₁ + s₂ - 1 ≤ s₁ + s₂ := by omega
      calc (s₁ + s₂ - 1) / s₂ ≤ (s₁ + s₂) / s₂ := Nat.div_le_div_right this
        _ = s₁ / s₂ + 1 := Nat.add_div_right s₁ (by omega)
    have hdense_lt_K : ∀ g, scSparseFlag B g = false → g < K := by
      intro g hf
      have hnot : ¬ (m < (g + 1) * s₁ ∨
          T₁ ≤ ones.getD ((g + 1) * s₁ - 1) 0 - ones.getD (g * s₁) 0) := by
        intro hc
        have : scSparseFlag B g = true := by unfold scSparseFlag; exact decide_eq_true hc
        rw [this] at hf; simp at hf
      have hle_m : (g + 1) * s₁ ≤ m := by omega
      have hle_K : g + 1 ≤ K := (Nat.le_div_iff_mul_le (by omega)).mpr hle_m
      omega
    have hmul_sub : K * numSub ≤ n / s₂ + n / s₁ := by
      have h1' : (n / s₁) * H ≤ n / s₂ := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < s₂)).mpr
        calc (n / s₁) * H * s₂ = (n / s₁) * (H * s₂) := by ring
          _ ≤ (n / s₁) * s₁ := Nat.mul_le_mul_left _ hH_mul
          _ ≤ n := Nat.div_mul_le_self n s₁
      calc K * numSub ≤ (n / s₁) * (H + 1) := Nat.mul_le_mul hK_le hnumSub_le
        _ = (n / s₁) * H + n / s₁ := by ring
        _ ≤ n / s₂ + n / s₁ := Nat.add_le_add_right h1' _
    have hdense_cnt : ((List.range numSC).filter fun g ↦ !scSparseFlag B g).length ≤ K := by
      have hsub : ((List.range numSC).filter fun g ↦ !scSparseFlag B g).length ≤
          ((List.range K).filter fun g ↦ !scSparseFlag B g).length := by
        by_cases hle : numSC ≤ K
        · exact filter_range_le_of_le (fun g ↦ !scSparseFlag B g) hle
        · rw [range_prefix_split (by omega : K ≤ numSC), List.filter_append, List.length_append]
          have hnil : ((List.range numSC).drop K).filter (fun g ↦ !scSparseFlag B g) = [] := by
            rw [List.filter_eq_nil_iff]
            intro g hg
            rw [List.mem_iff_getElem] at hg
            obtain ⟨t, _, rfl⟩ := hg
            simp only [List.getElem_drop, List.getElem_range]
            intro htrue
            have hfalse : scSparseFlag B (K + t) = false := by
              cases h : scSparseFlag B (K + t) <;> simp_all
            have := hdense_lt_K (K + t) hfalse
            omega
          rw [hnil, List.length_nil, Nat.add_zero]
      exact hsub.trans ((List.length_filter_le _ _).trans (by simp))
    have h6a : ((build B).subStart.map List.length).sum ≤ K * numSub := by
      have heq : ((build B).subStart.map List.length).sum =
          ((List.range numSC).map fun g ↦ if !scSparseFlag B g then numSub else 0).sum := by
        rw [subStart_build hsmall, List.map_map]
        simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
          ← hnumSub_def]
        congr 1; apply List.map_congr_left; intro g _
        simp only [Function.comp_def]
        cases scSparseFlag B g <;> simp
      rw [heq]
      exact (sum_map_ite_le (List.range numSC) (fun g ↦ !scSparseFlag B g)
        (fun _ ↦ numSub) numSub (fun _ _ _ ↦ le_refl _)).trans
        (Nat.mul_le_mul_right numSub hdense_cnt)
    have h6b : ((build B).subIsSparse.map List.length).sum ≤ K * numSub := by
      have heq : ((build B).subIsSparse.map List.length).sum =
          ((List.range numSC).map fun g ↦ if !scSparseFlag B g then numSub else 0).sum := by
        rw [subIsSparse_build hsmall, List.map_map]
        simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
          ← hnumSub_def]
        congr 1; apply List.map_congr_left; intro g _
        simp only [Function.comp_def]
        cases scSparseFlag B g <;> simp
      rw [heq]
      exact (sum_map_ite_le (List.range numSC) (fun g ↦ !scSparseFlag B g)
        (fun _ ↦ numSub) numSub (fun _ _ _ ↦ le_refl _)).trans
        (Nat.mul_le_mul_right numSub hdense_cnt)
    -- Sparse sub-chunks total entries ≤ (n / b + n / s₁ + 1) * s₂
    have h7 : ((build B).subSparseEntries.map fun rows ↦ (rows.map List.length).sum).sum ≤
        (n / b + n / s₁ + 1) * s₂ := by
      have hrow_le : ∀ g,
          ((if scSparseFlag B g then [] else (List.range numSub).map fun h ↦
            if subSparseFlag B g h then
              ((ones.drop (g * s₁ + h * s₂)).take (min s₂ (s₁ - h * s₂))).map
                (· - ones.getD (g * s₁) 0)
            else []).map List.length).sum ≤
          if g < K then
            (((List.range H).filter fun h ↦
              b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0).length
              + 1) * s₂
          else 0 := by
        intro g
        cases hf : scSparseFlag B g
        · have hgK : g < K := hdense_lt_K g hf
          simp only [Bool.false_eq_true, ↓reduceIte, hgK]
          have hmap : ((List.range numSub).map (fun h ↦
                if subSparseFlag B g h then
                  ((ones.drop (g * s₁ + h * s₂)).take (min s₂ (s₁ - h * s₂))).map
                    (· - ones.getD (g * s₁) 0)
                else []) |>.map List.length).sum =
              ((List.range numSub).map fun h ↦
                if subSparseFlag B g h then
                  ((ones.drop (g * s₁ + h * s₂)).take (min s₂ (s₁ - h * s₂))).length
                else 0).sum := by
            rw [List.map_map]
            congr 1; apply List.map_congr_left; intro h _
            simp only [Function.comp_def]
            split_ifs <;> simp
          rw [hmap]
          have hs := sum_map_ite_le (List.range numSub) (subSparseFlag B g)
            (fun h ↦ ((ones.drop (g * s₁ + h * s₂)).take (min s₂ (s₁ - h * s₂))).length) s₂
            (fun _ _ _ ↦ (List.length_take_le _ _).trans (Nat.min_le_left _ _))
          have hcongrH : (List.range H).filter (subSparseFlag B g) = (List.range H).filter fun h ↦
              b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0 := by
            refine List.filter_congr fun h hh ↦ ?_
            have hhH : h < H := List.mem_range.mp hh
            have hnot : ¬ s₁ < (h + 1) * s₂ := by
              have : (h + 1) * s₂ ≤ H * s₂ := Nat.mul_le_mul_right s₂ hhH
              omega
            simp only [subSparseFlag, ← hn_def, ← hs1_def, ← hs2_def, ← hb_def, ← hones_def,
              hnot, false_or]
          have hfilt2 : ((List.range numSub).filter (subSparseFlag B g)).length ≤
              ((List.range H).filter fun h ↦
                b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0).length
              + 1 := by
            by_cases hleH : numSub ≤ H
            · have hle1 := filter_range_le_of_le (subSparseFlag B g) hleH
              rw [hcongrH] at hle1
              omega
            · have hnum_eq : numSub = H + 1 := by omega
              rw [hnum_eq, List.range_succ, List.filter_append, List.length_append, hcongrH]
              have : ([H].filter (subSparseFlag B g)).length ≤ 1 := List.length_filter_le _ _
              omega
          exact hs.trans (Nat.mul_le_mul_right s₂ hfilt2)
        · simp
      have hfull_sub_bound :
          (((List.range K).map fun g ↦
            ((List.range H).filter fun h ↦
              b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 -
                  ones.getD (g * s₁ + h * s₂) 0).length).sum) * b ≤ n := by
        have hper_g : ∀ k ≤ K,
            (((List.range k).map fun g ↦
              ((List.range H).filter fun h ↦
                b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 -
                    ones.getD (g * s₁ + h * s₂) 0).length).sum) * b ≤
            if k = 0 then 0 else ones.getD (k * s₁ - 1) 0 + 1 := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.sum_append, Nat.add_mul]
            have hih := ih (by omega)
            simp only [List.map_singleton, List.sum_singleton, Nat.add_eq_zero_iff, one_ne_zero,
              and_false, ↓reduceIte]
            have hks_le : (k + 1) * s₁ ≤ K * s₁ := Nat.mul_le_mul_right s₁ hk
            have hk_step : (k + 1) * s₁ = k * s₁ + s₁ := Nat.succ_mul k s₁
            have hinner : ∀ h' ≤ H,
                ((List.range h').filter fun h ↦
                  b ≤ ones.getD (k * s₁ + (h + 1) * s₂ - 1) 0 -
                      ones.getD (k * s₁ + h * s₂) 0).length * b ≤
                if h' = 0 then 0 else
                  ones.getD (k * s₁ + h' * s₂ - 1) 0 - ones.getD (k * s₁) 0 := by
              intro h'
              induction h' with
              | zero => intro _; simp
              | succ h' ih' =>
                intro hh'
                rw [List.range_succ, List.filter_append, List.length_append, Nat.add_mul]
                have hih' := ih' (by omega)
                have hh_le_s1 : (h' + 1) * s₂ ≤ s₁ := (Nat.mul_le_mul_right s₂ hh').trans hH_mul
                have hh_step : (h' + 1) * s₂ = h' * s₂ + s₂ := Nat.succ_mul h' s₂
                have hhi_lt : k * s₁ + (h' + 1) * s₂ - 1 < m := by omega
                have hlo_lt : k * s₁ + h' * s₂ < m := by omega
                have hk0_lt : k * s₁ < m := by omega
                have hbase_le_lo : ones.getD (k * s₁) 0 ≤ ones.getD (k * s₁ + h' * s₂) 0 := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0_lt,
                    List.getElem?_eq_getElem hlo_lt, Option.getD_some]
                  by_cases h0 : h' * s₂ = 0
                  · simp [h0]
                  · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hlo_lt)
                have hlo_le_hi : ones.getD (k * s₁ + h' * s₂) 0 ≤
                    ones.getD (k * s₁ + (h' + 1) * s₂ - 1) 0 := by
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlo_lt,
                    List.getElem?_eq_getElem hhi_lt, Option.getD_some]
                  by_cases h0 : k * s₁ + h' * s₂ = k * s₁ + (h' + 1) * s₂ - 1
                  · simp [h0]
                  · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hhi_lt)
                have hprev_le_lo :
                    (if h' = 0 then 0 else
                      ones.getD (k * s₁ + h' * s₂ - 1) 0 - ones.getD (k * s₁) 0) ≤
                    ones.getD (k * s₁ + h' * s₂) 0 - ones.getD (k * s₁) 0 := by
                  split_ifs with hz
                  · exact Nat.zero_le _
                  · have hlt_prev : k * s₁ + h' * s₂ - 1 < k * s₁ + h' * s₂ := by
                      have : 1 ≤ h' * s₂ := Nat.mul_pos (Nat.pos_of_ne_zero hz) (by omega)
                      omega
                    have hlt_m : k * s₁ + h' * s₂ - 1 < m := by omega
                    have h1 : ones[k * s₁ + h' * s₂ - 1]'hlt_m <
                        ones[k * s₁ + h' * s₂]'hlo_lt :=
                      onesPositions_strictMono B hlt_prev hlo_lt
                    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m,
                      List.getElem?_eq_getElem hlo_lt, Option.getD_some]
                    omega
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                  List.filter_cons, List.filter_nil]
                split_ifs with hsp
                · rw [decide_eq_true_eq] at hsp
                  simp only [List.length_singleton, one_mul]; omega
                · simp only [List.length_nil, zero_mul, Nat.add_zero]; omega
            have hH_bd := hinner H (le_refl H)
            have hk_start_lt : k * s₁ < m := by omega
            have hk_end_lt : (k + 1) * s₁ - 1 < m := by omega
            have hge_prev : (if k = 0 then 0 else ones.getD (k * s₁ - 1) 0 + 1) ≤
                ones.getD (k * s₁) 0 := by
              split_ifs with hk0
              · exact Nat.zero_le _
              · have hprev_lt : k * s₁ - 1 < k * s₁ := by
                  have : 1 ≤ k * s₁ := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)
                  omega
                have h1 := onesPositions_strictMono B hprev_lt hk_start_lt
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : k * s₁ - 1 < m),
                  List.getElem?_eq_getElem hk_start_lt, Option.getD_some]
                exact h1
            have hH_end_le : (if H = 0 then 0 else
                ones.getD (k * s₁ + H * s₂ - 1) 0 - ones.getD (k * s₁) 0) ≤
                ones.getD ((k + 1) * s₁ - 1) 0 - ones.getD (k * s₁) 0 := by
              split_ifs with hH0
              · exact Nat.zero_le _
              · have hpos_Hs2 : 1 ≤ H * s₂ := Nat.mul_pos (Nat.pos_of_ne_zero hH0) (by omega)
                have hlt_H : k * s₁ + H * s₂ - 1 < m := by omega
                simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_H,
                  List.getElem?_eq_getElem hk_end_lt, Option.getD_some]
                have hmono_val : ones[k * s₁ + H * s₂ - 1]'hlt_H ≤
                    ones[(k + 1) * s₁ - 1]'hk_end_lt := by
                  by_cases he : k * s₁ + H * s₂ - 1 = (k + 1) * s₁ - 1
                  · simp [he]
                  · exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hk_end_lt)
                omega
            have hstart_le_end : ones.getD (k * s₁) 0 ≤ ones.getD ((k + 1) * s₁ - 1) 0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_start_lt,
                List.getElem?_eq_getElem hk_end_lt, Option.getD_some]
              exact Nat.le_of_lt (onesPositions_strictMono B (by omega) hk_end_lt)
            omega
        have hK_bd := hper_g K (le_refl K)
        by_cases hK0 : K = 0
        · simp [hK0]
        · simp only [hK0, ↓reduceIte] at hK_bd
          have hlt : K * s₁ - 1 < m := by
            have : 1 ≤ K * s₁ := Nat.mul_pos (Nat.pos_of_ne_zero hK0) (by omega)
            omega
          have hval : ones[K * s₁ - 1]'hlt < n := onesPositions_getElem_lt_length B hlt
          have hget : ones.getD (K * s₁ - 1) 0 = ones[K * s₁ - 1]'hlt := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          rw [hget] at hK_bd
          omega
      let fSub : ℕ → ℕ := fun g ↦
        ((List.range H).filter fun h ↦
          b ≤ ones.getD (g * s₁ + (h + 1) * s₂ - 1) 0 - ones.getD (g * s₁ + h * s₂) 0).length
      have hfull_sub_div : ((List.range K).map fSub).sum ≤ n / b :=
        (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr hfull_sub_bound
      have hsum_le :
          ((build B).subSparseEntries.map fun rows ↦ (rows.map List.length).sum).sum ≤
          ((List.range numSC).map fun g ↦ if g < K then (fSub g + 1) * s₂ else 0).sum := by
        rw [subSparseEntries_build hsmall, List.map_map]
        simp only [← hn_def, ← hs1_def, ← hs2_def, ← hones_def, ← hm_def, ← hnumSC_def,
          ← hnumSub_def]
        have hpw : ∀ (l : List ℕ) (f₁ f₂ : ℕ → ℕ), (∀ x ∈ l, f₁ x ≤ f₂ x) →
            (l.map f₁).sum ≤ (l.map f₂).sum := by
          intro l f₁ f₂ hle
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hle a List.mem_cons_self)
              (ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx))
        exact hpw (List.range numSC) _ _ fun g _ ↦ hrow_le g
      have hsum_range_K :
          ((List.range numSC).map fun g ↦ if g < K then (fSub g + 1) * s₂ else 0).sum ≤
          ((List.range K).map fun g ↦ (fSub g + 1) * s₂).sum := by
        by_cases hle : numSC ≤ K
        · have hcongr : (List.range numSC).map (fun g ↦ if g < K then (fSub g + 1) * s₂ else 0) =
              (List.range numSC).map fun g ↦ (fSub g + 1) * s₂ := by
            apply List.map_congr_left
            intro g hg
            have : g < K := lt_of_lt_of_le (List.mem_range.mp hg) hle
            simp [this]
          rw [hcongr]
          conv_rhs => rw [range_prefix_split hle, List.map_append, List.sum_append]
          omega
        · rw [range_prefix_split (by omega : K ≤ numSC), List.map_append, List.sum_append]
          have hzero : ((List.range numSC).drop K |>.map fun g ↦
              if g < K then (fSub g + 1) * s₂ else 0).sum = 0 := by
            apply List.sum_eq_zero
            intro x hx
            rw [List.mem_map] at hx
            obtain ⟨g, hg, rfl⟩ := hx
            rw [List.mem_iff_getElem] at hg
            obtain ⟨t, _, rfl⟩ := hg
            simp only [List.getElem_drop, List.getElem_range]
            have : ¬ K + t < K := by omega
            simp [this]
          rw [hzero, Nat.add_zero]
          have hcongr : (List.range K).map (fun g ↦ if g < K then (fSub g + 1) * s₂ else 0) =
              (List.range K).map fun g ↦ (fSub g + 1) * s₂ := by
            apply List.map_congr_left
            intro g hg
            simp [List.mem_range.mp hg]
          rw [hcongr]
      have hfactor : ∀ (l : List ℕ) (f : ℕ → ℕ),
          (l.map fun g ↦ (f g + 1) * s₂).sum = ((l.map f).sum + l.length) * s₂ := by
        intro l f
        induction l with
        | nil => simp
        | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          ring
      have hfinal := hsum_le.trans hsum_range_K
      rw [hfactor, List.length_range] at hfinal
      exact hfinal.trans (Nat.mul_le_mul_right s₂ (by omega))
    have h8 : ((build B).selectTable.map List.length).sum = 2 ^ b * b := by
      rw [selectTable_build hsmall]
      simp only [← hn_def, ← hb_def, List.map_map, Function.comp_def, List.length_map,
        List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [h1, h2, h3, h4a, h4b, h8]
    have h4_le : numSC * Nat.clog 2 (n + 1) + numSC ≤
        (n / s₁ + 1) * (Nat.clog 2 (n + 1) + 1) := by
      calc numSC * Nat.clog 2 (n + 1) + numSC
          = numSC * (Nat.clog 2 (n + 1) + 1) := by ring
        _ ≤ (n / s₁ + 1) * (Nat.clog 2 (n + 1) + 1) := Nat.mul_le_mul_right _ hnumSC_le
    have h5_le : ((build B).scSparseEntries.map List.length).sum * Nat.clog 2 (n + 1) ≤
        (n / T₁ + 1) * s₁ * Nat.clog 2 (n + 1) := Nat.mul_le_mul_right _ h5
    have h6_le :
        ((build B).subStart.map List.length).sum * Nat.clog 2 (T₁ + 1) +
        ((build B).subIsSparse.map List.length).sum ≤
        (n / s₂ + 2 * (n / s₁ + 1)) * (Nat.clog 2 (T₁ + 1) + 1) := by
      have ha : ((build B).subStart.map List.length).sum ≤ n / s₂ + 2 * (n / s₁ + 1) := by omega
      have hb' : ((build B).subIsSparse.map List.length).sum ≤ n / s₂ + 2 * (n / s₁ + 1) := by
        omega
      calc ((build B).subStart.map List.length).sum * Nat.clog 2 (T₁ + 1) +
            ((build B).subIsSparse.map List.length).sum
          ≤ (n / s₂ + 2 * (n / s₁ + 1)) * Nat.clog 2 (T₁ + 1) + (n / s₂ + 2 * (n / s₁ + 1)) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ ha) hb'
        _ = (n / s₂ + 2 * (n / s₁ + 1)) * (Nat.clog 2 (T₁ + 1) + 1) := by ring
    have h7_le :
        ((build B).subSparseEntries.map fun rows ↦ (rows.map List.length).sum).sum *
          Nat.clog 2 (T₁ + 1) ≤
        (n / b + n / s₁ + 1) * s₂ * Nat.clog 2 (T₁ + 1) := Nat.mul_le_mul_right _ h7
    omega

end FID

end Papers.arxiv_2410_07602
