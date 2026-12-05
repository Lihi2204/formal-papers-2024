module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.PackedPrimitives
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Four-Russians Lookup Tables for Packed Long-Cover Search (`arXiv:2409.14559`)

This module builds the three sublinear-size Four-Russians lookup tables used in Section 3.2 (long
covers) of `arXiv:2409.14559`:

1. **`buildFirstDiffProg`**: table of size `2^(len * b)` mapping a `len`-symbol XOR word `u ^^^ v`
   to the index `< len` of its first nonzero `b`-bit symbol (or `len` if `u = v`), giving `O(1)`
   packed LCP on `len`-symbol chunks.
2. **`buildTrailZeroProg`**: table of size `2^(len * b)` mapping a `len`-symbol XOR word to the
   count of trailing zero `b`-bit symbols, giving `O(1)` packed longest common suffix on
   `len`-symbol chunks (for period-`p` run boundaries).
3. **`buildShiftTableProg`**: table of size `2^(2 * p * b)` mapping a `2p`-symbol factor to the
   least shift `δ < p` where a length-`p` pattern `patVal` occurs (or `p` if none).

## Main definitions

* `Papers.arxiv_2409_14559.firstNonzeroChunk`, `trailZeroChunks`, `firstShiftMatch`: pure
  chunk-index specifications.
* `Papers.arxiv_2409_14559.buildFirstDiffProg`, `buildTrailZeroProg`, `buildShiftTableProg`:
  Word RAM lookup-table builders.

## Main results

* `Papers.arxiv_2409_14559.firstNonzeroChunk_xor_eq_lcp`: exact `O(1)` `lcp` via `firstDiff`.
* `Papers.arxiv_2409_14559.trailZeroChunks_xor_spec`: exact `O(1)` longest common suffix via
  `trailZero`.
* `Papers.arxiv_2409_14559.firstShiftMatch_packFactor`: exact shift characterization on packed
  factors.
* `Papers.arxiv_2409_14559.buildFirstDiffProg_spec`, `realizes_buildFirstDiffProg`,
  `buildTrailZeroProg_spec`, `realizes_buildTrailZeroProg`, `buildShiftTableProg_spec`,
  `realizes_buildShiftTableProg`: correctness and uniform `Realizes .exact` certificates.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Chunk-Index Specs (`firstNonzeroChunk`, `trailZeroChunks`, `firstShiftMatch`) -/

/-- Index `< len` of the least `j` with `((x >>> (j * b)) &&& (2^b - 1)) ≠ 0`, or `len` if none. -/
@[expose] def firstNonzeroChunk (b len x : ℕ) : ℕ :=
  ((List.range len).find? fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0)).getD len

/-- Number of trailing zero `b`-bit chunks in the lowest `len` chunks of `x`: equals `len` if all
`len` chunks are `0`, otherwise `len - 1 - j_max` where `j_max < len` is the highest nonzero
chunk. -/
@[expose] def trailZeroChunks (b len x : ℕ) : ℕ :=
  match ((List.range len).reverse.find? fun j ↦
      decide (((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0)) with
  | none => len
  | some j => len - 1 - j

/-- Least shift `δ < pLen` where `((x >>> (δ * b)) &&& (2^(pLen * b) - 1)) = patVal`, or `pLen`
if none. -/
@[expose] def firstShiftMatch (b pLen patVal x : ℕ) : ℕ :=
  ((List.range pLen).find? fun δ ↦
    decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)).getD pLen

private theorem xor_eq_zero_iff (a b : ℕ) : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    have hi := congrArg (fun n ↦ n.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hi
    exact hi
  · rintro rfl; exact Nat.xor_self _

private theorem chunk_packFactor {b : ℕ} (hb : 0 < b) {S : List ℕ} (hS : ∀ a ∈ S, a < 2 ^ b)
    {j : ℕ} (hj : j < S.length) :
    ((packFactor b S >>> (j * b)) &&& (2 ^ b - 1)) = S[j]'hj := by
  have h1 := packFactor_subword hb hS (show j + 1 ≤ S.length by omega)
  simp only [Nat.one_mul] at h1
  rw [h1]
  have hsub : subword S j (j + 1) = [S[j]'hj] := by
    apply List.ext_getElem
    · rw [length_subword_of_le (by omega)]; simp
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      rw [getElem_subword hi1]; simp
  rw [hsub, packFactor_cons, packFactor_nil]; simp

private theorem chunk_xor {b j x y : ℕ} :
    (((x ^^^ y) >>> (j * b)) &&& (2 ^ b - 1)) =
      (((x >>> (j * b)) &&& (2 ^ b - 1)) ^^^ ((y >>> (j * b)) &&& (2 ^ b - 1))) := by
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < b <;> simp [hr]

/-- Exact `O(1)` LCP computation via `firstNonzeroChunk` on XOR of packed factors. -/
theorem firstNonzeroChunk_xor_eq_lcp {b len : ℕ} (hb : 0 < b) {S₁ S₂ : List ℕ}
    (h1 : S₁.length = len) (h2 : S₂.length = len)
    (hS₁ : ∀ a ∈ S₁, a < 2 ^ b) (hS₂ : ∀ a ∈ S₂, a < 2 ^ b) :
    firstNonzeroChunk b len (packFactor b S₁ ^^^ packFactor b S₂) = lcp S₁ S₂ := by
  have hchunk : ∀ j (hj : j < len),
      ((((packFactor b S₁ ^^^ packFactor b S₂) >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0) ↔
        S₁[j]'(by omega) ≠ S₂[j]'(by omega) := by
    intro j hj
    rw [chunk_xor, chunk_packFactor hb hS₁ (by omega), chunk_packFactor hb hS₂ (by omega)]
    exact not_congr (xor_eq_zero_iff _ _)
  unfold firstNonzeroChunk
  cases hf : (List.range len).find?
      (fun j ↦ decide ((((packFactor b S₁ ^^^ packFactor b S₂) >>> (j * b)) &&&
        (2 ^ b - 1)) ≠ 0)) with
  | none =>
    simp only [Option.getD_none]
    have hall : ∀ j (hj : j < len), S₁[j]'(by omega) = S₂[j]'(by omega) := by
      intro j hj
      have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
      simp only [decide_eq_true_eq] at hn
      by_contra hne
      exact hn ((hchunk j hj).mpr hne)
    have heq : S₁ = S₂ := List.ext_getElem (by omega) fun j hj1 _ ↦ hall j (by omega)
    have hself : lcp S₂ S₂ = S₂.length := by
      rw [lcp_eq_iff]; exact ⟨le_rfl, le_rfl, rfl, fun hX _ ↦ absurd hX (lt_irrefl _)⟩
    rw [heq, hself, h2]
  | some j0 =>
    simp only [Option.getD_some]
    have hj0 : j0 < len := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hne0 : S₁[j0]'(by omega) ≠ S₂[j0]'(by omega) := by
      have hp := List.find?_some hf
      simp only [decide_eq_true_eq] at hp
      exact (hchunk j0 hj0).mp hp
    have hmin_eq : ∀ u (hu : u < j0), S₁[u]'(by omega) = S₂[u]'(by omega) := by
      intro u hu
      obtain ⟨_, i, hi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
      rw [List.getElem_range] at hget
      subst hget
      have hbu := hbefore u hu
      rw [List.getElem_range] at hbu
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hbu
      by_contra hne
      exact hbu ((hchunk u (by omega)).mpr hne)
    have htake : S₁.take j0 = S₂.take j0 := by
      refine List.ext_getElem (by simp; omega) fun u hu1 _ ↦ ?_
      simp only [List.getElem_take]
      exact hmin_eq u (by simp at hu1; omega)
    symm
    exact (lcp_eq_iff (k := j0)).mpr ⟨by omega, by omega, htake, fun _ _ ↦ hne0⟩

/-- `firstNonzeroChunk b len x < len` iff some chunk `< len` is nonzero. -/
theorem firstNonzeroChunk_lt_iff {b len x : ℕ} :
    firstNonzeroChunk b len x < len ↔
      ∃ j < len, ((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0 := by
  unfold firstNonzeroChunk
  cases hf : (List.range len).find?
      (fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0)) with
  | none =>
    simp only [Option.getD_none, lt_self_iff_false, false_iff, not_exists, not_and, not_not]
    intro j hj
    have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simpa only [decide_eq_true_eq, not_not] using hn
  | some j0 =>
    have hj0 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [Option.getD_some, decide_eq_true_eq] at hp ⊢
    exact ⟨fun _ ↦ ⟨j0, hj0, hp⟩, fun _ ↦ hj0⟩

/-- Complete index specification of `firstNonzeroChunk`. -/
theorem firstNonzeroChunk_spec {b len x : ℕ} :
    firstNonzeroChunk b len x ≤ len ∧
    (∀ j < firstNonzeroChunk b len x, ((x >>> (j * b)) &&& (2 ^ b - 1)) = 0) ∧
    (∀ _hlt : firstNonzeroChunk b len x < len,
      ((x >>> (firstNonzeroChunk b len x * b)) &&& (2 ^ b - 1)) ≠ 0) := by
  unfold firstNonzeroChunk
  cases hf : (List.range len).find?
      (fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0)) with
  | none =>
    simp only [Option.getD_none, le_refl, true_and]
    refine ⟨fun j hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    have hn := List.find?_eq_none.mp hf j (List.mem_range.mpr hj)
    simpa only [decide_eq_true_eq, not_not] using hn
  | some j0 =>
    simp only [Option.getD_some]
    obtain ⟨hp, i, hi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
    rw [List.getElem_range] at hget; subst hget
    simp only [List.length_range] at hi
    simp only [decide_eq_true_eq] at hp
    refine ⟨by omega, fun j hj ↦ ?_, fun _ ↦ hp⟩
    have hbj := hbefore j hj
    rw [List.getElem_range] at hbj
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hbj

/-- Complete index specification of `trailZeroChunks`. -/
theorem trailZeroChunks_spec {b len x : ℕ} :
    trailZeroChunks b len x ≤ len ∧
    (∀ j, len - trailZeroChunks b len x ≤ j → j < len →
      ((x >>> (j * b)) &&& (2 ^ b - 1)) = 0) ∧
    (trailZeroChunks b len x < len →
      ((x >>> ((len - 1 - trailZeroChunks b len x) * b)) &&& (2 ^ b - 1)) ≠ 0) := by
  unfold trailZeroChunks
  cases hf : (List.range len).reverse.find?
      (fun j ↦ decide (((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0)) with
  | none =>
    refine ⟨le_rfl, fun j _ hj ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    have hn := List.find?_eq_none.mp hf j (List.mem_reverse.mpr (List.mem_range.mpr hj))
    simpa only [decide_eq_true_eq, not_not] using hn
  | some j0 =>
    dsimp only
    obtain ⟨hp, i, hi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
    simp only [List.length_reverse, List.length_range] at hi
    simp only [List.getElem_reverse, List.length_range, List.getElem_range] at hget
    simp only [decide_eq_true_eq] at hp
    refine ⟨by omega, fun j hj1 hj2 ↦ ?_, fun _ ↦ ?_⟩
    · have hu_lt : len - 1 - j < i := by omega
      have hbu := hbefore (len - 1 - j) hu_lt
      simp only [List.getElem_reverse, List.length_range, List.getElem_range] at hbu
      have hidx : len - 1 - (len - 1 - j) = j := by omega
      rw [hidx] at hbu
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hbu
    · have hidx : len - 1 - (len - 1 - j0) = j0 := by omega
      rwa [hidx]

/-- Exact `O(1)` longest common suffix characterization via `trailZeroChunks` on XOR of packed
equal-length factors. -/
theorem trailZeroChunks_xor_spec {b len : ℕ} (hb : 0 < b) {S₁ S₂ : List ℕ}
    (h1 : S₁.length = len) (h2 : S₂.length = len)
    (hS₁ : ∀ a ∈ S₁, a < 2 ^ b) (hS₂ : ∀ a ∈ S₂, a < 2 ^ b) :
    let k := trailZeroChunks b len (packFactor b S₁ ^^^ packFactor b S₂)
    k ≤ len ∧
    (∀ j (hj : j < len), len - k ≤ j → S₁[j]'(by omega) = S₂[j]'(by omega)) ∧
    (∀ hk : k < len, S₁[len - 1 - k]'(by omega) ≠ S₂[len - 1 - k]'(by omega)) := by
  have hsp := trailZeroChunks_spec (b := b) (len := len) (x := packFactor b S₁ ^^^ packFactor b S₂)
  refine ⟨hsp.1, fun j hj hge ↦ ?_, fun hk ↦ ?_⟩
  · have hz := hsp.2.1 j hge hj
    rw [chunk_xor, chunk_packFactor hb hS₁ (by omega), chunk_packFactor hb hS₂ (by omega)] at hz
    exact (xor_eq_zero_iff _ _).mp hz
  · have hnz := hsp.2.2 hk
    rw [chunk_xor, chunk_packFactor hb hS₁ (by omega), chunk_packFactor hb hS₂ (by omega)] at hnz
    exact (not_congr (xor_eq_zero_iff _ _)).mp hnz

/-- Complete specification of `firstShiftMatch`. -/
theorem firstShiftMatch_spec {b pLen patVal x : ℕ} :
    firstShiftMatch b pLen patVal x ≤ pLen ∧
    (∀ δ < firstShiftMatch b pLen patVal x,
      ((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) ≠ patVal) ∧
    (firstShiftMatch b pLen patVal x < pLen →
      ((x >>> (firstShiftMatch b pLen patVal x * b)) &&& (2 ^ (pLen * b) - 1)) = patVal) := by
  unfold firstShiftMatch
  cases hf : (List.range pLen).find?
      (fun δ ↦ decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)) with
  | none =>
    simp only [Option.getD_none, le_refl, true_and]
    refine ⟨fun δ hδ ↦ ?_, fun h ↦ absurd h (lt_irrefl _)⟩
    have hn := List.find?_eq_none.mp hf δ (List.mem_range.mpr hδ)
    simpa only [decide_eq_true_eq] using hn
  | some δ0 =>
    simp only [Option.getD_some]
    obtain ⟨hp, i, hi, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hf
    rw [List.getElem_range] at hget; subst hget
    simp only [List.length_range] at hi
    simp only [decide_eq_true_eq] at hp
    refine ⟨by omega, fun δ hδ ↦ ?_, fun _ ↦ hp⟩
    have hbδ := hbefore δ hδ
    rw [List.getElem_range] at hbδ
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using hbδ

/-- Characterization of `firstShiftMatch` on packed factors `F` (length `2 * pLen`) and `P`
(length `pLen`). -/
theorem firstShiftMatch_packFactor {b pLen : ℕ} (hb : 0 < b) {F P : List ℕ}
    (hFlen : F.length = 2 * pLen) (hPlen : P.length = pLen)
    (hF : ∀ a ∈ F, a < 2 ^ b) (hP : ∀ a ∈ P, a < 2 ^ b) :
    let δ := firstShiftMatch b pLen (packFactor b P) (packFactor b F)
    δ ≤ pLen ∧
    (∀ δ' < δ, subword F δ' (δ' + pLen) ≠ P) ∧
    (δ < pLen → subword F δ (δ + pLen) = P) := by
  have hsp := firstShiftMatch_spec (b := b) (pLen := pLen) (patVal := packFactor b P)
    (x := packFactor b F)
  have hmatch : ∀ δ < pLen,
      ((packFactor b F >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = packFactor b P ↔
        subword F δ (δ + pLen) = P := by
    intro δ hδ
    rw [packFactor_subword hb hF (by omega)]
    constructor
    · intro heq
      refine packFactor_inj hb (by rw [length_subword_of_le (by omega)]; omega) (fun a ha ↦ ?_) hP
        heq
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [getElem_subword hj]; exact hF _ (List.getElem_mem _)
    · intro h; rw [h]
  exact ⟨hsp.1, fun δ' hδ' ↦ mt (hmatch δ' (by omega)).mpr (hsp.2.1 δ' hδ'),
    fun hlt ↦ (hmatch _ hlt).mp (hsp.2.2 hlt)⟩

/-! ## Word RAM Table Builders (`firstDiff`, `trailZero`, `shiftTbl`) -/

/-- Pure inner step computing `firstNonzeroChunk b len x`. -/
@[expose] def firstDiffInnerStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((b, mask), (len, x)), (j, ans)) := p
  let ans' := if ans < len then ans else if ((x >>> (j * b)) &&& mask) ≠ 0 then j else ans
  pure (j + 1, ans')

/-- Outer step filling `firstDiff[x]` for `x = 0 .. sz - 1`. -/
@[expose] def firstDiffOuterStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((tbl, b), (mask, len)), x) := p
  do
    let res ← iterate firstDiffInnerStep ((b, mask), (len, x)) len (0, len)
    Memory.write (tbl + x) res.2
    pure (x + 1)

/-- Builds the `firstDiff` table of size `2^(len * b)` at a newly allocated pointer `tbl`. -/
@[expose] def buildFirstDiffProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let (b, len) := d
  let sz := 1 <<< (len * b)
  let mask := (1 <<< b) - 1
  do
    let tbl ← Memory.alloc sz
    let _ ← iterate firstDiffOuterStep ((tbl, b), (mask, len)) sz 0
    pure tbl

/-- Pure inner step computing `trailZeroChunks b len x` (tracks `lastNz + 1`, starts at `0`). -/
@[expose] def trailZeroInnerStep (p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((b, mask), x), (j, lastNzPlus1)) := p
  let next := if ((x >>> (j * b)) &&& mask) ≠ 0 then j + 1 else lastNzPlus1
  pure (j + 1, next)

/-- Outer step filling `trailZero[x]` for `x = 0 .. sz - 1`. -/
@[expose] def trailZeroOuterStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((tbl, b), (mask, len)), x) := p
  do
    let res ← iterate trailZeroInnerStep ((b, mask), x) len (0, 0)
    Memory.write (tbl + x) (len - res.2)
    pure (x + 1)

/-- Builds the `trailZero` table of size `2^(len * b)` at a newly allocated pointer `tbl`. -/
@[expose] def buildTrailZeroProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  let (b, len) := d
  let sz := 1 <<< (len * b)
  let mask := (1 <<< b) - 1
  do
    let tbl ← Memory.alloc sz
    let _ ← iterate trailZeroOuterStep ((tbl, b), (mask, len)) sz 0
    pure tbl

/-- Pure inner step finding the first `δ < pLen` where `patVal` (`pLen*b` bits) occurs in `x`. -/
@[expose] def shiftInnerStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let ((((b, maskP), (pLen, patVal)), x), (j, ans)) := p
  let ans' :=
    if ans < pLen then ans else if ((x >>> (j * b)) &&& maskP) = patVal then j else ans
  pure (j + 1, ans')

/-- Outer step filling `shiftTbl[x]` for `x = 0 .. 2^(2 * pLen * b) - 1`. -/
@[expose] def shiftOuterStep (p : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((((tbl, b), (maskP, pLen)), patVal), x) := p
  do
    let res ← iterate shiftInnerStep (((b, maskP), (pLen, patVal)), x) pLen (0, pLen)
    Memory.write (tbl + x) res.2
    pure (x + 1)

/-- Builds `shiftTbl` of size `2^(2 * pLen * b)` mapping a `2 * pLen`-symbol factor `x` to
`firstShiftMatch b pLen patVal x`. -/
@[expose] def buildShiftTableProg (d : (ℕ × ℕ) × ℕ) : Memory.Prog ℕ :=
  let ((b, pLen), patVal) := d
  let sz := 1 <<< (2 * pLen * b)
  let maskP := (1 <<< (pLen * b)) - 1
  do
    let tbl ← Memory.alloc sz
    let _ ← iterate shiftOuterStep (((tbl, b), (maskP, pLen)), patVal) sz 0
    pure tbl

/-! ## Generic Pure-Inner-Loop Helpers -/

private theorem pure_iterate_props {α β : Type} (stp : α × β → Memory.Prog β)
    (hpure : ∀ p, ∃ v, stp p = pure v) (w : ℕ) (ctx : α) :
    ∀ k st (s : Memory.State),
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (iterate stp ctx k st)) ∧
      memoryCost (iterate stp ctx k st) s = 0 ∧
      (Memory.spec 0).clientState s (iterate stp ctx k st) = s := by
  intro k; induction k with
  | zero =>
    intro st s
    exact ⟨validHistory_pure w s st, by rw [iterate]; exact memoryCost_pure st s,
      by rw [iterate, StateTransitionSpec.clientState_pure]⟩
  | succ k ih =>
    intro st s
    obtain ⟨v, hv⟩ := hpure (ctx, st)
    rw [show iterate stp ctx (k + 1) st = stp (ctx, st) >>= iterate stp ctx k from rfl, hv]
    refine ⟨validHistory_bind_step (validHistory_pure w s v) (by
        rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        exact (ih v s).1),
      by rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_pure, (ih v s).2.1],
      by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
          StateTransitionSpec.clientResult_pure, (ih v s).2.2]⟩

private theorem iterationWork_const_eq {α β : Type} (stp : α × β → Memory.Prog β)
    (c : ℕ) (ctx : α) :
    ∀ k st s,
      iterationWork stp (fun _ _ ↦ c) ctx k st s = k * (c + 1) := by
  intro k; induction k with
  | zero => intro _ _; simp [iterationWork]
  | succ k ih =>
    intro st s
    simp only [iterationWork, ih]
    ring

/-! ## 1. `buildFirstDiffProg` Specification and Realization -/

private theorem firstDiffInner_eval {b len x : ℕ} (sc : Memory.State) :
    (Memory.spec 0).clientResult sc
      (iterate firstDiffInnerStep ((b, 2 ^ b - 1), (len, x)) len (0, len)) =
      (len, firstNonzeroChunk b len x) := by
  have hgo : ∀ rem j ans, j + rem ≤ len →
      ans = ((List.range j).find? fun u ↦
        decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)).getD len →
      (Memory.spec 0).clientResult sc
        (iterate firstDiffInnerStep ((b, 2 ^ b - 1), (len, x)) rem (j, ans)) =
        (j + rem, ((List.range (j + rem)).find? fun u ↦
          decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)).getD len) := by
    intro rem; induction rem with
    | zero =>
      intro j ans _ hans
      simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero, hans]
    | succ rem ih =>
      intro j ans hjr hans
      rw [show iterate firstDiffInnerStep ((b, 2 ^ b - 1), (len, x)) (rem + 1) (j, ans) =
            firstDiffInnerStep (((b, 2 ^ b - 1), (len, x)), (j, ans)) >>=
              iterate firstDiffInnerStep ((b, 2 ^ b - 1), (len, x)) rem from rfl,
          StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult sc
        (iterate firstDiffInnerStep ((b, 2 ^ b - 1), (len, x)) rem
          (j + 1, if ans < len then ans else
            if ((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0 then j else ans)) = _
      have hstep_ans :
          (if ans < len then ans else
            if ((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0 then j else ans) =
          ((List.range (j + 1)).find? fun u ↦
            decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)).getD len := by
        rw [List.range_succ, List.find?_append, hans]
        cases hf : (List.range j).find?
            (fun u ↦ decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
        | none =>
          simp only [Option.getD_none, lt_self_iff_false, ↓reduceIte, Option.none_or,
            List.find?_singleton]
          by_cases hz : ((x >>> (j * b)) &&& (2 ^ b - 1)) = 0
          · simp only [ne_eq, hz, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              Option.getD_none]
          · simp only [ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte, Option.getD_some]
        | some u0 =>
          have hu0 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [Option.getD_some, show u0 < len by omega, ↓reduceIte, Option.some_or]
      simpa only [show j + 1 + rem = j + (rem + 1) by omega] using ih (j + 1) _ (by omega) hstep_ans
  simpa [firstNonzeroChunk] using hgo len 0 len (by omega) (by simp)

private theorem alloc_tbl_init_facts (s : Memory.State) (sz : ℕ) :
    (Memory.spec 0).clientResult s (Memory.alloc sz) = s.frontier ∧
    ((Memory.spec 0).clientState s (Memory.alloc sz)).frontier = s.frontier + sz ∧
    ∀ a < s.frontier, ((Memory.spec 0).clientState s (Memory.alloc sz)).mem a = s.mem a :=
  ⟨rfl, rfl, fun a ha ↦ by
    change clear s.mem s.frontier sz a = s.mem a; unfold clear; split_ifs <;> omega⟩

private theorem table_fill_loop_spec {α : Type} {w sz : ℕ}
    (step : α × ℕ → Memory.Prog ℕ) (cfg : α) (f : ℕ → ℕ) {s : Memory.State}
    (hstep : ∀ x (sc : Memory.State), x < sz → sc.frontier = s.frontier + sz →
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc (step (cfg, x))) ∧
      (Memory.spec 0).clientState sc (step (cfg, x)) =
        ⟨Function.update sc.mem (s.frontier + x) (f x), sc.frontier⟩ ∧
      (Memory.spec 0).clientResult sc (step (cfg, x)) = x + 1 ∧
      memoryCost (step (cfg, x)) sc = 1) :
    ∀ rem x (sc : Memory.State), x + rem ≤ sz → sc.frontier = s.frontier + sz →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ y < x, sc.mem (s.frontier + y) = f y) →
      let p := iterate step cfg rem x
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ rem ∧
      sEnd.frontier = s.frontier + sz ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      (∀ y < x + rem, sEnd.mem (s.frontier + y) = f y) := by
  intro rem; induction rem with
  | zero =>
    intro x sc _ hfr hp hdone
    exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure],
      by rw [iterate, StateTransitionSpec.clientState_pure]; exact hfr,
      fun a ha ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hp a ha,
      fun y hy ↦ by rw [iterate, StateTransitionSpec.clientState_pure]; exact hdone y (by omega)⟩
  | succ rem ih =>
    intro x sc hxrem hfr hp hdone
    obtain ⟨hhv, hst, hres, hcost⟩ := hstep x sc (by omega) hfr
    set sNext : Memory.State := ⟨Function.update sc.mem (s.frontier + x) (f x), sc.frontier⟩
    have ih' := ih (x + 1) sNext (by omega) hfr
      (fun a ha ↦ by dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hp a ha)
      (fun y hy ↦ by
        dsimp only [sNext]
        by_cases hyx : y = x
        · subst hyx; rw [Function.update_self]
        · rw [Function.update_of_ne (by omega)]; exact hdone y (by omega))
    rw [show iterate step cfg (rem + 1) x = step (cfg, x) >>= iterate step cfg rem from rfl]
    exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
      by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2.1; omega,
      by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
      fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 a ha,
      fun y hy ↦ by
        rw [StateTransitionSpec.clientState_bind, hst, hres]
        exact ih'.2.2.2.2 y (by omega)⟩

private theorem pure_write_outer_step {β : Type} {w addr x v : ℕ} {sc : Memory.State}
    (inner : Memory.Prog β) (g : β → ℕ)
    (hpur : (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc inner) ∧
      memoryCost inner sc = 0 ∧ (Memory.spec 0).clientState sc inner = sc)
    (hval : g ((Memory.spec 0).clientResult sc inner) = v)
    (haddr : addr < sc.frontier) (hfit : Fits w v) :
    let p : Memory.Prog ℕ := do let r ← inner; Memory.write addr (g r); pure (x + 1)
    (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
    (Memory.spec 0).clientState sc p = ⟨Function.update sc.mem addr v, sc.frontier⟩ ∧
    (Memory.spec 0).clientResult sc p = x + 1 ∧
    memoryCost p sc = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine validHistory_bind_step hpur.1 ?_
    rw [hpur.2.2, hval]
    exact validHistory_write_bind haddr hfit (validHistory_pure w _ _)
  · rw [StateTransitionSpec.clientState_bind, hpur.2.2, hval,
      StateTransitionSpec.clientState_bind, clientState_write, StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientResult_bind, hpur.2.2,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  · rw [memoryCost_bind', hpur.2.1, hpur.2.2, memoryCost_bind', memoryCost_write,
      clientState_write, memoryCost_pure]

private theorem build_table_prog_spec {α : Type} {w sz : ℕ}
    (step : α × ℕ → Memory.Prog ℕ) (mkCfg : ℕ → α) (f : ℕ → ℕ) {s : Memory.State}
    (hfit : Fits w (s.frontier + sz + 2))
    (hstep : ∀ x (sc : Memory.State), x < sz → sc.frontier = s.frontier + sz →
      (Memory.spec w).ValidHistory sc
        ((Memory.spec w).clientHistory sc (step (mkCfg s.frontier, x))) ∧
      (Memory.spec 0).clientState sc (step (mkCfg s.frontier, x)) =
        ⟨Function.update sc.mem (s.frontier + x) (f x), sc.frontier⟩ ∧
      (Memory.spec 0).clientResult sc (step (mkCfg s.frontier, x)) = x + 1 ∧
      memoryCost (step (mkCfg s.frontier, x)) sc = 1) :
    let prog : Memory.Prog ℕ := do
      let tbl ← Memory.alloc sz
      let _ ← iterate step (mkCfg tbl) sz 0
      pure tbl
    let tbl := (Memory.spec 0).clientResult s prog
    let s' := (Memory.spec 0).clientState s prog
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * sz + 1 ∧
    tbl = s.frontier ∧
    s'.frontier = s.frontier + sz ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ x < sz, s'.mem (tbl + x) = f x := by
  set tbl := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc sz)
  obtain ⟨ha1, hs1_fr, hs1_pres⟩ := alloc_tbl_init_facts s sz
  have hL := table_fill_loop_spec (w := w) (sz := sz) step (mkCfg tbl) f (s := s) hstep
    sz 0 s1 (by omega) hs1_fr hs1_pres (fun _ h ↦ by omega)
  have hres_all : (Memory.spec 0).clientResult s (do
      let t ← Memory.alloc sz; let _ ← iterate step (mkCfg t) sz 0; pure t) = tbl := by
    rw [StateTransitionSpec.clientResult_bind, ha1]
    change (Memory.spec 0).clientResult s1 _ = tbl
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s (do
      let t ← Memory.alloc sz; let _ ← iterate step (mkCfg t) sz 0; pure t) =
      (Memory.spec 0).clientState s1 (iterate step (mkCfg tbl) sz 0) := by
    rw [StateTransitionSpec.clientState_bind, ha1]
    change (Memory.spec 0).clientState s1 _ = _
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_⟩
  · refine validHistory_bind_step (validHistory_alloc (hfit.of_le (by omega))) ?_
    change (Memory.spec w).ValidHistory s1 _
    rw [ha1]
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · rw [memoryCost_bind', memoryCost_alloc, ha1]
    change (sz + 1) + memoryCost _ s1 ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have hcostL : memoryCost (iterate step (mkCfg tbl) sz 0) s1 ≤ sz := hL.2.1
    dsimp only [tbl] at hcostL; omega
  · rw [hst_all, hL.2.2.1]
  · intro a ha; rw [hst_all]; exact hL.2.2.2.1 a ha
  · intro x hx; rw [hres_all, hst_all]; exact hL.2.2.2.2 x (by omega)

/-- Specification of `buildFirstDiffProg (b, len)`. -/
theorem buildFirstDiffProg_spec {w b len : ℕ} {s : Memory.State}
    (hfit : Fits w (s.frontier + 2 ^ (len * b) + 2)) (hfitLen : Fits w (len + 1)) :
    let tbl := (Memory.spec 0).clientResult s (buildFirstDiffProg (b, len))
    let s' := (Memory.spec 0).clientState s (buildFirstDiffProg (b, len))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildFirstDiffProg (b, len))) ∧
    memoryCost (buildFirstDiffProg (b, len)) s ≤ 2 * 2 ^ (len * b) + 1 ∧
    tbl = s.frontier ∧
    s'.frontier = s.frontier + 2 ^ (len * b) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ x < 2 ^ (len * b), s'.mem (tbl + x) = firstNonzeroChunk b len x := by
  have hprog : buildFirstDiffProg (b, len) = (do
      let tbl ← Memory.alloc (2 ^ (len * b))
      let _ ← iterate firstDiffOuterStep ((tbl, b), (2 ^ b - 1, len)) (2 ^ (len * b)) 0
      pure tbl) := by
    unfold buildFirstDiffProg; dsimp only
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
  dsimp only; rw [hprog]
  exact build_table_prog_spec firstDiffOuterStep (fun t ↦ ((t, b), (2 ^ b - 1, len)))
    (firstNonzeroChunk b len) hfit fun x sc hx hfr ↦ by
      have hpur := pure_iterate_props firstDiffInnerStep
        (fun p ↦ ⟨_, rfl⟩) w ((b, 2 ^ b - 1), (len, x)) len (0, len) sc
      have hres_in := firstDiffInner_eval (b := b) (len := len) (x := x) sc
      have hle_len := (firstNonzeroChunk_spec (b := b) (len := len) (x := x)).1
      exact pure_write_outer_step _ Prod.snd hpur (by rw [hres_in]) (by omega)
        (hfitLen.of_le (by omega))

/-- Uniform `Realizes .exact` certificate for `firstDiffOuterStep` (`work = len`). -/
private theorem realizes_firstDiffOuterStep :
    Realizes .exact firstDiffOuterStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let (((tbl, b), (_mask, len)), x) := p
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ len ∧ len * b < w ∧
        Fits w (tbl + x + 2) ∧ Fits w (len + 1))
      (fun p _ ↦ p.1.2.2) := by
  unfold firstDiffOuterStep firstDiffInnerStep
  realize
  all_goals
    rcases d with ⟨⟨⟨tbl, b⟩, ⟨mask, len⟩⟩, x⟩
    rcases h with ⟨hw1, hb1, hlen1, hlb, hfitX, hfitL⟩
    dsimp only
    first
      | exact hfitX.of_le (by omega)
      | exact (iterationWork_zero _ _ _ _ _).le
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦ st.1 + rem = len)
         · intro rem st _ hi
           dsimp only
           refine ⟨?_, by rw [StateTransitionSpec.clientResult_pure]; omega⟩
           have hjb : st.1 * b < w := by
             have h1 : st.1 * b ≤ (len - 1) * b := Nat.mul_le_mul_right b (by omega)
             have h2 : (len - 1) * b + b = len * b := by
               rw [← Nat.add_one_mul, Nat.sub_add_cancel hlen1]
             omega
           have hjb_fit : Fits w (st.1 * b) := lt_trans hjb Nat.lt_two_pow_self
           split_ifs <;> repeat' first
             | apply And.intro
             | exact hfitL.of_le (by omega)
             | exact hjb_fit
         · exact Nat.zero_add len)

/-- Uniform `Realizes .exact` certificate for `buildFirstDiffProg`. -/
theorem realizes_buildFirstDiffProg :
    Realizes .exact buildFirstDiffProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (b, len) := d
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ len ∧ len * b < w ∧
        Fits w (s.frontier + 2 ^ (len * b) + 2) ∧ Fits w (len + 1))
      (fun d _ ↦ 2 ^ (d.2 * d.1) * (d.2 + 1)) := by
  unfold buildFirstDiffProg
  realize [realizes_firstDiffOuterStep]
  all_goals
    rcases d with ⟨b, len⟩
    rcases h with ⟨hw1, hb1, hlen1, hlb, hfitF, hfitL⟩
    dsimp only
    have hsz_eq : 1 <<< (len * b) = 2 ^ (len * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmb_eq : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hb_lt : b < w := by
      have : 1 * b ≤ len * b := Nat.mul_le_mul_right b hlen1; omega
    have hlb_lt : len * b < 2 ^ w := lt_trans hlb Nat.lt_two_pow_self
    first
      | exact (show Fits w (len * b) by unfold Fits; exact hlb_lt)
      | (rw [hsz_eq]; exact Nat.pow_lt_pow_right (by decide) hlb)
      | (rw [hsz_eq]
         exact (iterationWork_const_eq firstDiffOuterStep len _ _ _ _).le)
      | (rw [hsz_eq]
         apply iterationSafe_of_stepInv (I := fun rem (x : ℕ) _ ↦ x + rem = 2 ^ (len * b))
         · intro rem x s' hx
           dsimp only
           refine ⟨⟨⟨by rw [hmb_eq]; exact Nat.one_le_two_pow,
             by rw [hmb_eq]; exact Nat.pow_lt_pow_right (by decide) hb_lt⟩,
             hw1, hb1, hlen1, hlb, hfitF.of_le (by omega), hfitL⟩, ?_⟩
           have hres : (Memory.spec 0).clientResult s'
               (firstDiffOuterStep (((s.frontier, b), (2 ^ b - 1, len)), x)) = x + 1 := by
             unfold firstDiffOuterStep; dsimp only
             rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
               StateTransitionSpec.clientResult_pure]
           rw [hmb_eq, hres]; omega
         · exact Nat.zero_add _)

/-! ## 2. `buildTrailZeroProg` Specification and Realization -/

private theorem trailZeroInner_eval {b len x : ℕ} (sc : Memory.State) :
    (Memory.spec 0).clientResult sc
      (iterate trailZeroInnerStep ((b, 2 ^ b - 1), x) len (0, 0)) =
      (len, match ((List.range len).reverse.find? fun u ↦
          decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
        | none => 0
        | some u => u + 1) := by
  have hgo : ∀ rem j last,
      last = (match ((List.range j).reverse.find? fun u ↦
          decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
        | none => 0
        | some u => u + 1) →
      (Memory.spec 0).clientResult sc
        (iterate trailZeroInnerStep ((b, 2 ^ b - 1), x) rem (j, last)) =
        (j + rem, match ((List.range (j + rem)).reverse.find? fun u ↦
            decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
          | none => 0
          | some u => u + 1) := by
    intro rem; induction rem with
    | zero =>
      intro j last hlast
      simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero, hlast]
    | succ rem ih =>
      intro j last hlast
      rw [show iterate trailZeroInnerStep ((b, 2 ^ b - 1), x) (rem + 1) (j, last) =
            trailZeroInnerStep (((b, 2 ^ b - 1), x), (j, last)) >>=
              iterate trailZeroInnerStep ((b, 2 ^ b - 1), x) rem from rfl,
          StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult sc
        (iterate trailZeroInnerStep ((b, 2 ^ b - 1), x) rem
          (j + 1, if ((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0 then j + 1 else last)) = _
      have hstep :
          (if ((x >>> (j * b)) &&& (2 ^ b - 1)) ≠ 0 then j + 1 else last) =
          (match ((List.range (j + 1)).reverse.find? fun u ↦
              decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
            | none => 0
            | some u => u + 1) := by
        rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.find?_cons]
        by_cases hz : ((x >>> (j * b)) &&& (2 ^ b - 1)) = 0
        · simp only [ne_eq, hz, not_true_eq_false, decide_false, ↓reduceIte, hlast]
        · simp only [ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte]
      simpa only [show j + 1 + rem = j + (rem + 1) by omega] using ih (j + 1) _ hstep
  simpa using hgo len 0 0 (by simp)

/-- Specification of `buildTrailZeroProg (b, len)`. -/
theorem buildTrailZeroProg_spec {w b len : ℕ} {s : Memory.State}
    (hfit : Fits w (s.frontier + 2 ^ (len * b) + 2)) (hfitLen : Fits w (len + 1)) :
    let tbl := (Memory.spec 0).clientResult s (buildTrailZeroProg (b, len))
    let s' := (Memory.spec 0).clientState s (buildTrailZeroProg (b, len))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (buildTrailZeroProg (b, len))) ∧
    memoryCost (buildTrailZeroProg (b, len)) s ≤ 2 * 2 ^ (len * b) + 1 ∧
    tbl = s.frontier ∧
    s'.frontier = s.frontier + 2 ^ (len * b) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ x < 2 ^ (len * b), s'.mem (tbl + x) = trailZeroChunks b len x := by
  have hsub_eq : ∀ x,
      len - (match ((List.range len).reverse.find? fun u ↦
          decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
        | none => 0
        | some u => u + 1) = trailZeroChunks b len x := by
    intro x; unfold trailZeroChunks
    cases hf : ((List.range len).reverse.find? fun u ↦
        decide (((x >>> (u * b)) &&& (2 ^ b - 1)) ≠ 0)) with
    | none => simp
    | some u =>
      have hu := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
      dsimp only; rw [Nat.sub_sub, Nat.add_comm 1 u]
  have hprog : buildTrailZeroProg (b, len) = (do
      let tbl ← Memory.alloc (2 ^ (len * b))
      let _ ← iterate trailZeroOuterStep ((tbl, b), (2 ^ b - 1, len)) (2 ^ (len * b)) 0
      pure tbl) := by
    unfold buildTrailZeroProg; dsimp only
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
  dsimp only; rw [hprog]
  exact build_table_prog_spec trailZeroOuterStep (fun t ↦ ((t, b), (2 ^ b - 1, len)))
    (trailZeroChunks b len) hfit fun x sc hx hfr ↦ by
      have hpur := pure_iterate_props trailZeroInnerStep
        (fun p ↦ ⟨_, rfl⟩) w ((b, 2 ^ b - 1), x) len (0, 0) sc
      have hres_in := trailZeroInner_eval (b := b) (len := len) (x := x) sc
      have hle_len := (trailZeroChunks_spec (b := b) (len := len) (x := x)).1
      unfold trailZeroOuterStep; dsimp only
      exact pure_write_outer_step (addr := s.frontier + x) (v := trailZeroChunks b len x)
        _ (fun r ↦ len - r.2) hpur (by rw [hres_in]; exact hsub_eq x)
        (by omega) (hfitLen.of_le (by omega))

private theorem trailZeroInner_snd_le (b mask x : ℕ) :
    ∀ rem j last (sc : Memory.State), last ≤ j →
      ((Memory.spec 0).clientResult sc
        (iterate (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦
          pure (p.2.1 + 1, if ((p.1.2 >>> (p.2.1 * p.1.1.1)) &&& p.1.1.2) ≠ 0 then
            p.2.1 + 1 else p.2.2))
          ((b, mask), x) rem (j, last))).2 ≤ j + rem := by
  intro rem; induction rem with
  | zero =>
    intro j last sc hlj
    simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero]; exact hlj
  | succ rem ih =>
    intro j last sc hlj
    let f : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ) := fun p ↦
      pure (p.2.1 + 1, if ((p.1.2 >>> (p.2.1 * p.1.1.1)) &&& p.1.1.2) ≠ 0 then
        p.2.1 + 1 else p.2.2)
    change ((Memory.spec 0).clientResult sc
      (f (((b, mask), x), (j, last)) >>= iterate f ((b, mask), x) rem)).2 ≤ j + (rem + 1)
    rw [StateTransitionSpec.clientResult_bind]
    dsimp only [f]
    rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
    have h1 := ih (j + 1) (if ((x >>> (j * b)) &&& mask) ≠ 0 then j + 1 else last) sc
      (by split_ifs <;> omega)
    omega

/-- Uniform `Realizes .exact` certificate for `trailZeroOuterStep` (`work = len`). -/
private theorem realizes_trailZeroOuterStep :
    Realizes .exact trailZeroOuterStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let (((tbl, b), (_mask, len)), x) := p
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ len ∧ len * b < w ∧
        Fits w (tbl + x + 2) ∧ Fits w (len + 1))
      (fun p _ ↦ p.1.2.2) := by
  unfold trailZeroOuterStep trailZeroInnerStep
  realize
  all_goals
    rcases d with ⟨⟨⟨tbl, b⟩, ⟨mask, len⟩⟩, x⟩
    rcases h with ⟨hw1, hb1, hlen1, hlb, hfitX, hfitL⟩
    dsimp only
    first
      | exact hfitX.of_le (by omega)
      | exact (iterationWork_zero _ _ _ _ _).le
      | exact (trailZeroInner_snd_le b mask x len 0 0 s le_rfl).trans (by omega)
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦ st.1 + rem = len)
         · intro rem st _ hi
           dsimp only
           refine ⟨?_, by rw [StateTransitionSpec.clientResult_pure]; omega⟩
           have hjb : st.1 * b < w := by
             have h1 : st.1 * b ≤ (len - 1) * b := Nat.mul_le_mul_right b (by omega)
             have h2 : (len - 1) * b + b = len * b := by
               rw [← Nat.add_one_mul, Nat.sub_add_cancel hlen1]
             omega
           have hjb_fit : Fits w (st.1 * b) := lt_trans hjb Nat.lt_two_pow_self
           split_ifs <;> repeat' first
             | apply And.intro
             | exact hfitL.of_le (by omega)
             | exact hjb_fit
         · exact Nat.zero_add len)

/-- Uniform `Realizes .exact` certificate for `buildTrailZeroProg`. -/
theorem realizes_buildTrailZeroProg :
    Realizes .exact buildTrailZeroProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let (b, len) := d
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ len ∧ len * b < w ∧
        Fits w (s.frontier + 2 ^ (len * b) + 2) ∧ Fits w (len + 1))
      (fun d _ ↦ 2 ^ (d.2 * d.1) * (d.2 + 1)) := by
  unfold buildTrailZeroProg
  realize [realizes_trailZeroOuterStep]
  all_goals
    rcases d with ⟨b, len⟩
    rcases h with ⟨hw1, hb1, hlen1, hlb, hfitF, hfitL⟩
    dsimp only
    have hsz_eq : 1 <<< (len * b) = 2 ^ (len * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmb_eq : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hb_lt : b < w := by
      have : 1 * b ≤ len * b := Nat.mul_le_mul_right b hlen1; omega
    have hlb_lt : len * b < 2 ^ w := lt_trans hlb Nat.lt_two_pow_self
    first
      | exact (show Fits w (len * b) by unfold Fits; exact hlb_lt)
      | (rw [hsz_eq]; exact Nat.pow_lt_pow_right (by decide) hlb)
      | (rw [hsz_eq]
         exact (iterationWork_const_eq trailZeroOuterStep len _ _ _ _).le)
      | (rw [hsz_eq]
         apply iterationSafe_of_stepInv (I := fun rem (x : ℕ) _ ↦ x + rem = 2 ^ (len * b))
         · intro rem x s' hx
           dsimp only
           refine ⟨⟨⟨by rw [hmb_eq]; exact Nat.one_le_two_pow,
             by rw [hmb_eq]; exact Nat.pow_lt_pow_right (by decide) hb_lt⟩,
             hw1, hb1, hlen1, hlb, hfitF.of_le (by omega), hfitL⟩, ?_⟩
           have hres : (Memory.spec 0).clientResult s'
               (trailZeroOuterStep (((s.frontier, b), (2 ^ b - 1, len)), x)) = x + 1 := by
             unfold trailZeroOuterStep; dsimp only
             rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
               StateTransitionSpec.clientResult_pure]
           rw [hmb_eq, hres]; omega
         · exact Nat.zero_add _)

/-! ## 3. `buildShiftTableProg` Specification and Realization -/

private theorem shiftInner_eval {b pLen patVal x : ℕ} (sc : Memory.State) :
    (Memory.spec 0).clientResult sc
      (iterate shiftInnerStep (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) pLen (0, pLen)) =
      (pLen, firstShiftMatch b pLen patVal x) := by
  have hgo : ∀ rem j ans, j + rem ≤ pLen →
      ans = ((List.range j).find? fun δ ↦
        decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)).getD pLen →
      (Memory.spec 0).clientResult sc
        (iterate shiftInnerStep (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) rem (j, ans)) =
        (j + rem, ((List.range (j + rem)).find? fun δ ↦
          decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)).getD pLen) := by
    intro rem; induction rem with
    | zero =>
      intro j ans _ hans
      simp only [iterate, StateTransitionSpec.clientResult_pure, Nat.add_zero, hans]
    | succ rem ih =>
      intro j ans hjr hans
      rw [show iterate shiftInnerStep (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) (rem + 1)
              (j, ans) =
            shiftInnerStep ((((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x), (j, ans)) >>=
              iterate shiftInnerStep (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) rem from rfl,
          StateTransitionSpec.clientResult_bind]
      change (Memory.spec 0).clientResult sc
        (iterate shiftInnerStep (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) rem
          (j + 1, if ans < pLen then ans else
            if ((x >>> (j * b)) &&& (2 ^ (pLen * b) - 1)) = patVal then j else ans)) = _
      have hstep_ans :
          (if ans < pLen then ans else
            if ((x >>> (j * b)) &&& (2 ^ (pLen * b) - 1)) = patVal then j else ans) =
          ((List.range (j + 1)).find? fun δ ↦
            decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)).getD pLen := by
        rw [List.range_succ, List.find?_append, hans]
        cases hf : (List.range j).find?
            (fun δ ↦ decide (((x >>> (δ * b)) &&& (2 ^ (pLen * b) - 1)) = patVal)) with
        | none =>
          simp only [Option.getD_none, lt_self_iff_false, ↓reduceIte, Option.none_or,
            List.find?_singleton]
          by_cases hm : ((x >>> (j * b)) &&& (2 ^ (pLen * b) - 1)) = patVal
          · simp only [hm, decide_true, ↓reduceIte, Option.getD_some]
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
        | some u0 =>
          have hu0 := List.mem_range.mp (List.mem_of_find?_eq_some hf)
          simp only [Option.getD_some, show u0 < pLen by omega, ↓reduceIte, Option.some_or]
      simpa only [show j + 1 + rem = j + (rem + 1) by omega] using ih (j + 1) _ (by omega) hstep_ans
  simpa [firstShiftMatch] using hgo pLen 0 pLen (by omega) (by simp)

/-- Specification of `buildShiftTableProg ((b, pLen), patVal)`. -/
theorem buildShiftTableProg_spec {w b pLen patVal : ℕ} {s : Memory.State}
    (hfit : Fits w (s.frontier + 2 ^ (2 * pLen * b) + 2)) (hfitP : Fits w (pLen + 1)) :
    let tbl := (Memory.spec 0).clientResult s (buildShiftTableProg ((b, pLen), patVal))
    let s' := (Memory.spec 0).clientState s (buildShiftTableProg ((b, pLen), patVal))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (buildShiftTableProg ((b, pLen), patVal))) ∧
    memoryCost (buildShiftTableProg ((b, pLen), patVal)) s ≤ 2 * 2 ^ (2 * pLen * b) + 1 ∧
    tbl = s.frontier ∧
    s'.frontier = s.frontier + 2 ^ (2 * pLen * b) ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ x < 2 ^ (2 * pLen * b), s'.mem (tbl + x) = firstShiftMatch b pLen patVal x := by
  have hprog : buildShiftTableProg ((b, pLen), patVal) = (do
      let tbl ← Memory.alloc (2 ^ (2 * pLen * b))
      let _ ← iterate shiftOuterStep
        (((tbl, b), (2 ^ (pLen * b) - 1, pLen)), patVal) (2 ^ (2 * pLen * b)) 0
      pure tbl) := by
    unfold buildShiftTableProg; dsimp only
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul]
  dsimp only; rw [hprog]
  exact build_table_prog_spec shiftOuterStep
    (fun t ↦ (((t, b), (2 ^ (pLen * b) - 1, pLen)), patVal))
    (firstShiftMatch b pLen patVal) hfit fun x sc hx hfr ↦ by
      have hpur := pure_iterate_props shiftInnerStep
        (fun p ↦ ⟨_, rfl⟩) w (((b, 2 ^ (pLen * b) - 1), (pLen, patVal)), x) pLen (0, pLen) sc
      have hres_in := shiftInner_eval (b := b) (pLen := pLen) (patVal := patVal) (x := x) sc
      have hle_p := (firstShiftMatch_spec (b := b) (pLen := pLen) (patVal := patVal) (x := x)).1
      exact pure_write_outer_step _ Prod.snd hpur (by rw [hres_in]) (by omega)
        (hfitP.of_le (by omega))

/-- Uniform `Realizes .exact` certificate for `shiftOuterStep` (`work = pLen`). -/
private theorem realizes_shiftOuterStep :
    Realizes .exact shiftOuterStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let ((((tbl, b), (_maskP, pLen)), _patVal), x) := p
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ pLen ∧ 2 * pLen * b < w ∧
        Fits w (tbl + x + 2) ∧ Fits w (pLen + 1))
      (fun p _ ↦ p.1.1.2.2) := by
  unfold shiftOuterStep shiftInnerStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨tbl, b⟩, ⟨maskP, pLen⟩⟩, patVal⟩, x⟩
    rcases h with ⟨hw1, hb1, hp1, h2pb, hfitX, hfitP⟩
    dsimp only
    first
      | exact hfitX.of_le (by omega)
      | exact (iterationWork_zero _ _ _ _ _).le
      | (apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × ℕ) _ ↦ st.1 + rem = pLen)
         · intro rem st _ hi
           dsimp only
           refine ⟨?_, by rw [StateTransitionSpec.clientResult_pure]; omega⟩
           have hjb : st.1 * b < w := by
             have h1 : st.1 * b ≤ pLen * b := Nat.mul_le_mul_right b (by omega)
             have h2 : pLen * b ≤ 2 * pLen * b := Nat.mul_le_mul_right b (by omega)
             omega
           have hjb_fit : Fits w (st.1 * b) := lt_trans hjb Nat.lt_two_pow_self
           split_ifs <;> repeat' first
             | apply And.intro
             | exact hfitP.of_le (by omega)
             | exact hjb_fit
         · exact Nat.zero_add pLen)

/-- Uniform `Realizes .exact` certificate for `buildShiftTableProg`. -/
theorem realizes_buildShiftTableProg :
    Realizes .exact buildShiftTableProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((b, pLen), _patVal) := d
        1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ pLen ∧ 2 * pLen * b < w ∧
        Fits w (s.frontier + 2 ^ (2 * pLen * b) + 2) ∧ Fits w (pLen + 1))
      (fun d _ ↦ 2 ^ (2 * d.1.2 * d.1.1) * (d.1.2 + 1)) := by
  unfold buildShiftTableProg
  realize [realizes_shiftOuterStep]
  all_goals
    rcases d with ⟨⟨b, pLen⟩, patVal⟩
    rcases h with ⟨hw1, hb1, hp1, h2pb, hfitF, hfitP⟩
    try dsimp only
    have hsz_eq : 1 <<< (2 * pLen * b) = 2 ^ (2 * pLen * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hmp_eq : 1 <<< (pLen * b) = 2 ^ (pLen * b) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpb_lt : pLen * b < w := by
      have : pLen * b ≤ 2 * pLen * b := Nat.mul_le_mul_right b (by omega); omega
    have h2pb_lt : 2 * pLen * b < 2 ^ w := lt_trans h2pb Nat.lt_two_pow_self
    have hpb_fit : pLen * b < 2 ^ w := lt_trans hpb_lt Nat.lt_two_pow_self
    have h2p_lt : 2 * pLen < 2 ^ w := by
      have : 2 * pLen * 1 ≤ 2 * pLen * b := Nat.mul_le_mul_left (2 * pLen) hb1; omega
    first
      | exact (show Fits w 2 by
          by_cases hw2 : 2 ≤ w
          · exact lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hw2)
          · have : 2 * pLen * b ≥ 2 := by
              have : 2 * 1 * 1 ≤ 2 * pLen * b :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp1) hb1
              omega
            omega)
      | exact (show Fits w (2 * pLen) by unfold Fits; exact h2p_lt)
      | exact (show Fits w (2 * pLen * b) by unfold Fits; exact h2pb_lt)
      | (rw [hsz_eq]; exact Nat.pow_lt_pow_right (by decide) h2pb)
      | (rw [hsz_eq]
         exact (iterationWork_const_eq shiftOuterStep pLen _ _ _ _).le)
      | (rw [hsz_eq]
         apply iterationSafe_of_stepInv (I := fun rem (x : ℕ) _ ↦ x + rem = 2 ^ (2 * pLen * b))
         · intro rem x s' hx
           dsimp only
           refine ⟨⟨⟨by rw [hmp_eq]; exact Nat.one_le_two_pow,
             by rw [hmp_eq]; exact Nat.pow_lt_pow_right (by decide) hpb_lt, hpb_fit⟩,
             hw1, hb1, hp1, h2pb, hfitF.of_le (by omega), hfitP⟩, ?_⟩
           have hres : (Memory.spec 0).clientResult s'
               (shiftOuterStep ((((s.frontier, b), (2 ^ (pLen * b) - 1, pLen)), patVal), x)) =
               x + 1 := by
             unfold shiftOuterStep; dsimp only
             rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
               StateTransitionSpec.clientResult_pure]
           rw [hmp_eq, hres]; omega
         · exact Nat.zero_add _)

end Papers.arxiv_2409_14559

end
