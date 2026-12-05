module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.WordRAM.PackedZQuery

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Shared Z-Box Lemmas and Branch 1 Block Occurrence Finder (`findBlockOccsCode`)

This module provides pure Z-box / period / packed-pattern helper lemmas shared by both Branch 1 and
Branch 2 of the packed Z-query builder, together with `findBlockOccsCode`: an `O(n / τ + τ)`-time
Word-RAM routine locating an occurrence `occPos[k]` (or sentinel `n`) of `P₀ = S.take τ` inside
each `s`-block `[k * s, (k + 1) * s)` using `extractWindowCode` and the `findPatFn` Four-Russians
table (with a direct tail scan on the final `≤ s` valid positions).

## Main definitions

* `Papers.arxiv_2411_03784.BlockOccsHolds`: specification predicate for `occPos[0..numBlk)`.
* `Papers.arxiv_2411_03784.FindOccReg`, `Papers.arxiv_2411_03784.findBlockOccsCode`:
  `O(n / τ + τ)`-time block occurrence finder.

## Main results

* `Papers.arxiv_2411_03784.zbox_lower_bound`, `Papers.arxiv_2411_03784.zbox_exact_of_lt`:
  pure Z-box reuse lemmas shared by Branch 1 and Branch 2.
* `Papers.arxiv_2411_03784.isPeriod_iff_lcpLen_eq_sub`,
  `Papers.arxiv_2411_03784.packChunk_eq_pattern_iff`: period and packed-chunk prefix equivalences.
* `Papers.arxiv_2411_03784.findBlockOccsCode_exec`: proves correctness and
  `≤ 140 * numBlk + 60 * τ + 30` step bound.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Pure Z-box and period helper lemmas -/

/-- Standard Z-box reuse lower bound: if `0 < l < pos < r ≤ l + List.lcpLen S (S.drop l)`, then
`min (r - pos) (List.lcpLen S (S.drop (pos - l))) ≤ List.lcpLen S (S.drop pos)`. -/
theorem zbox_lower_bound {α : Type*} [DecidableEq α] {S : List α} {l r pos : ℕ}
    (hl_lt : l < pos) (hpos_lt : pos < r) (hr_le : r ≤ l + List.lcpLen S (S.drop l)) :
    min (r - pos) (List.lcpLen S (S.drop (pos - l))) ≤ List.lcpLen S (S.drop pos) := by
  set k := min (r - pos) (List.lcpLen S (S.drop (pos - l)))
  have h1 := (List.le_lcpLen_iff).mp (show r - l ≤ List.lcpLen S (S.drop l) by omega)
  have h2 := (List.le_lcpLen_iff).mp
    (show k ≤ List.lcpLen S (S.drop (pos - l)) from min_le_right _ _)
  simp only [List.length_drop] at h1 h2
  rw [List.le_lcpLen_iff]
  refine ⟨by omega, by simp only [List.length_drop]; omega, ?_⟩
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]; omega
  · intro t ht1 ht2
    simp only [List.length_take] at ht1
    simp only [List.getElem_take, List.getElem_drop]
    have h2_len : t < (S.take k).length := by simp only [List.length_take]; omega
    have hg2 := congrArg (fun u : List α ↦ u[t]?) h2.2.2
    rw [List.getElem?_eq_getElem h2_len, List.getElem?_eq_getElem (h2.2.2 ▸ h2_len)] at hg2
    have hv2 := Option.some.inj hg2
    simp only [List.getElem_take, List.getElem_drop] at hv2
    have h1_len : pos - l + t < (S.take (r - l)).length := by simp only [List.length_take]; omega
    have hg1 := congrArg (fun u : List α ↦ u[pos - l + t]?) h1.2.2
    rw [List.getElem?_eq_getElem h1_len, List.getElem?_eq_getElem (h1.2.2 ▸ h1_len)] at hg1
    have hv1 := Option.some.inj hg1
    simp only [List.getElem_take, List.getElem_drop,
      show l + (pos - l + t) = pos + t by omega] at hv1
    exact hv2.trans hv1

/-- Standard Z-box exact equality: when `pos + List.lcpLen S (S.drop (pos - l)) < r`,
`List.lcpLen S (S.drop pos) = List.lcpLen S (S.drop (pos - l))`. -/
theorem zbox_exact_of_lt {α : Type*} [DecidableEq α] {S : List α} {l r pos : ℕ}
    (hl_lt : l < pos) (hr_le : r ≤ l + List.lcpLen S (S.drop l))
    (hlt : pos + List.lcpLen S (S.drop (pos - l)) < r) :
    List.lcpLen S (S.drop pos) = List.lcpLen S (S.drop (pos - l)) := by
  set z := List.lcpLen S (S.drop (pos - l))
  have hge : z ≤ List.lcpLen S (S.drop pos) := by
    have hlb : min (r - pos) z ≤ List.lcpLen S (S.drop pos) :=
      zbox_lower_bound (S := S) hl_lt (by omega) hr_le
    simpa only [Nat.min_eq_right (by omega : z ≤ r - pos)] using hlb
  apply Nat.le_antisymm _ hge
  by_contra hgt
  have h1 := (List.le_lcpLen_iff).mp (show r - l ≤ List.lcpLen S (S.drop l) by omega)
  have h3 := (List.le_lcpLen_iff).mp (show z + 1 ≤ List.lcpLen S (S.drop pos) by omega)
  simp only [List.length_drop] at h1 h3
  have hz_le : z + 1 ≤ List.lcpLen S (S.drop (pos - l)) := by
    rw [List.le_lcpLen_iff]
    refine ⟨by omega, by simp only [List.length_drop]; omega, ?_⟩
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro t ht1 ht2
      simp only [List.length_take] at ht1
      simp only [List.getElem_take, List.getElem_drop]
      have h3_len : t < (S.take (z + 1)).length := by simp only [List.length_take]; omega
      have hg3 := congrArg (fun u : List α ↦ u[t]?) h3.2.2
      rw [List.getElem?_eq_getElem h3_len, List.getElem?_eq_getElem (h3.2.2 ▸ h3_len)] at hg3
      have hv3 := Option.some.inj hg3
      simp only [List.getElem_take, List.getElem_drop] at hv3
      have h1_len : pos - l + t < (S.take (r - l)).length := by simp only [List.length_take]; omega
      have hg1 := congrArg (fun u : List α ↦ u[pos - l + t]?) h1.2.2
      rw [List.getElem?_eq_getElem h1_len, List.getElem?_eq_getElem (h1.2.2 ▸ h1_len)] at hg1
      have hv1 := Option.some.inj hg1
      simp only [List.getElem_take, List.getElem_drop,
        show l + (pos - l + t) = pos + t by omega] at hv1
      exact hv3.trans hv1.symm
  omega

/-- Period characterization via `lcpLen`: for `p ≤ S.length`, `IsPeriod S p` iff
`List.lcpLen S (S.drop p) = S.length - p`. -/
theorem isPeriod_iff_lcpLen_eq_sub {α : Type*} [DecidableEq α] {S : List α} {p : ℕ}
    (hp : p ≤ S.length) :
    IsPeriod S p ↔ List.lcpLen S (S.drop p) = S.length - p := by
  constructor
  · intro hper
    apply Nat.le_antisymm
    · simpa only [List.length_drop] using List.lcpLen_le_length_right S (S.drop p)
    · rw [List.le_lcpLen_iff]
      refine ⟨by omega, by simp only [List.length_drop]; omega, ?_⟩
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop]; omega
      · intro i hi1 hi2
        simp only [List.length_take] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        simpa only [Nat.add_comm] using hper i (by omega)
  · intro heq i hi
    have htake := ((List.le_lcpLen_iff).mp (le_of_eq heq.symm)).2.2
    have hi_len : i < (S.take (S.length - p)).length := by simp only [List.length_take]; omega
    have hg := congrArg (fun u : List α ↦ u[i]?) htake
    rw [List.getElem?_eq_getElem hi_len, List.getElem?_eq_getElem (htake ▸ hi_len)] at hg
    have hv := Option.some.inj hg
    simp only [List.getElem_take, List.getElem_drop] at hv
    simpa only [Nat.add_comm] using hv

/-- `packChunk b S pos τ = packChunk b S 0 τ` iff `S.take τ <+: S.drop pos` when
`pos + τ ≤ S.length`. -/
theorem packChunk_eq_pattern_iff {b τ pos : ℕ} {S : List ℕ}
    (hS : ∀ c ∈ S, c < 2 ^ b) (hpos : pos + τ ≤ S.length) :
    packChunk b S pos τ = packChunk b S 0 τ ↔ S.take τ <+: S.drop pos := by
  rw [packChunk_eq_iff hS, List.prefix_iff_eq_take]
  constructor
  · intro hall
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop]; omega
    · intro j hj1 hj2
      simp only [List.length_take] at hj1
      have hjτ : j < τ := by omega
      simp only [List.getElem_take, List.getElem_drop]
      have h1 := hall j hjτ
      have hp1 : pos + j < S.length := by omega
      have hp2 : j < S.length := by omega
      simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
        List.getElem?_eq_getElem hp2, Option.getD_some] using h1.symm
  · intro htake j hj
    have hj_len : j < (S.take τ).length := by simp only [List.length_take]; omega
    have hget := congrArg (fun l : List ℕ ↦ l[j]?) htake
    rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem (htake ▸ hj_len)] at hget
    have hval := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop] at hval
    have hp1 : pos + j < S.length := by omega
    have hp2 : j < S.length := by omega
    simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
      List.getElem?_eq_getElem hp2, Option.getD_some] using hval.symm

/-! ## `O(n / τ + τ)` block occurrence finder (`findBlockOccsCode`) -/

/-- Specification predicate for `occPos[0..numBlk)`: for every block `k < numBlk`, `mem[occPos + k]`
stores an occurrence of `S.take τ` in `[k * s, (k + 1) * s)`, or `|S|` if none exists. -/
@[expose] def BlockOccsHolds (occBase τ s : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ k < (S.length + s - 1) / s,
    let p := mem (occBase + k)
    (p = S.length ∧ ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ S.length →
      ¬ (S.take τ <+: S.drop pos)) ∨
    (k * s ≤ p ∧ p < (k + 1) * s ∧ p + τ ≤ S.length ∧ S.take τ <+: S.drop p)

namespace FindOccReg

/-- Input: base of `packString b τ S`. -/
abbrev rA : Fin 34 := 0
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 34 := 1
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 34 := 2
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 34 := 3
/-- Input: block width `s = τ / 3`. -/
abbrev rS : Fin 34 := 4
/-- Input: packed pattern `P0 = packChunk b S 0 τ`. -/
abbrev rP0 : Fin 34 := 5
/-- Input: base of `findPatFn b τ s P0` table. -/
abbrev rFpTbl : Fin 34 := 6
/-- Input: output array base `occPos[0..numBlk)`. -/
abbrev rOccPos : Fin 34 := 7
private abbrev rNumBlk : Fin 34 := 8
private abbrev rNumW : Fin 34 := 9
private abbrev rK : Fin 34 := 10
private abbrev rPos : Fin 34 := 11
private abbrev rHi : Fin 34 := 12
private abbrev rFound : Fin 34 := 13
private abbrev c0 : Fin 34 := 14
private abbrev c1 : Fin 34 := 15
private abbrev c2 : Fin 34 := 16
private abbrev c3 : Fin 34 := 17
private abbrev c4 : Fin 34 := 18
private abbrev c5 : Fin 34 := 19
private abbrev c6 : Fin 34 := 20

end FindOccReg

private def foWinMap (r : Fin 20) : Fin 34 := ⟨r.val + 14, by omega⟩
private def foExtMap (r : Fin 14) : Fin 34 := ⟨r.val + 14, by omega⟩

private theorem foWinMap_inj : Function.Injective foWinMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [foWinMap] at this; omega)

private theorem foExtMap_inj : Function.Injective foExtMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [foExtMap] at this; omega)

private theorem foWinMap_ne_low (r : Fin 34) (hr : r.val < 14) : ∀ j : Fin 20, foWinMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [foWinMap] at this; omega

private theorem foExtMap_ne_low (r : Fin 34) (hr : r.val < 14) : ∀ j : Fin 14, foExtMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [foExtMap] at this; omega

private def findOccTailIter : Code .standard 34 :=
  open FindOccReg in
  .seq (ram[ c0 ← rA; c1 ← rNumW; c2 ← rTau; c3 ← rB; c4 ← rPos; c5 ← rTau ])
    (.seq (extractPackedCode.rename foExtMap)
      (ram[ if c6 = rP0 then [ rFound ← rPos ] else [ c0 ← #0 ];
            c0 ← #1; rPos ← rPos + c0 ]))

private def findOccTailBlock : Code .standard 34 :=
  open FindOccReg in
  .seq (ram[ rFound ← rN; rHi ← rPos + rS; c0 ← rN - rTau; c1 ← #1; c0 ← c0 + c1;
             if c0 < rHi then [ rHi ← c0 ] else [ c1 ← #0 ] ])
    (.loop (.lt rPos rHi) findOccTailIter)

private def findOccFastBlock : Code .standard 34 :=
  open FindOccReg in
  .seq (ram[ c0 ← rA; c1 ← rNumW; c2 ← rB; c3 ← rTau; c4 ← rS; c5 ← rPos ])
    (.seq (extractWindowCode.rename foWinMap)
      (ram[ c0 ← rFpTbl + c6; c0 ← *c0;
            if c0 < rS then [ rFound ← rPos + c0 ] else [ rFound ← rN ] ]))

private def findOccBody : Code .standard 34 :=
  open FindOccReg in
  .seq (ram[ rPos ← rK * rS; c0 ← rPos + rTau; c0 ← c0 + rS ])
    (.seq (.branch (.lt rN c0) findOccTailBlock findOccFastBlock)
      (ram[ c0 ← rOccPos + rK; *c0 ← rFound; c1 ← #1; rK ← rK + c1 ]))

/-- Populates `occPos[0..numBlk)` in `O(n / τ + τ)` Word-RAM time for Branch 1 (`s < per(P₀)`). -/
def findBlockOccsCode : Code .standard 34 :=
  open FindOccReg in
  .seq (ram[ c0 ← #1; rNumBlk ← rN + rS; rNumBlk ← rNumBlk - c0; rNumBlk ← rNumBlk / rS ])
    (.seq (ram[ rNumW ← rN + rTau; rNumW ← rNumW - c0; rNumW ← rNumW / rTau; rK ← #0 ])
      (.loop (.lt rK rNumBlk) findOccBody))

private theorem findOccTailBlock_exec {w b τ s arr k : ℕ} {S : List ℕ} (z : Data 34)
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length) (hb : 1 ≤ b) (hs : s = τ / 3)
    (hS : ∀ c ∈ S, c < 2 ^ b)
    (hA_reg : z.regs FindOccReg.rA = arr) (hN_reg : z.regs FindOccReg.rN = S.length)
    (hB_reg : z.regs FindOccReg.rB = b) (hT_reg : z.regs FindOccReg.rTau = τ)
    (hS_reg : z.regs FindOccReg.rS = s) (hP0_reg : z.regs FindOccReg.rP0 = packChunk b S 0 τ)
    (hNW_reg : z.regs FindOccReg.rNumW = (S.length + τ - 1) / τ)
    (hPos_reg : z.regs FindOccReg.rPos = k * s)
    (hk_lt : k < (S.length + s - 1) / s)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_n : Fits w (S.length + τ + s))
    (hτb_lt_w : τ * b < w) :
    let hi := min ((k + 1) * s) (S.length - τ + 1)
    let iters := hi - k * s
    ∃ z', ExecWithin w findOccTailBlock z z' (55 * iters + 15) ∧
      (∀ r : Fin 34, r.val < 11 → z'.regs r = z.regs r) ∧
      ((z'.regs FindOccReg.rFound = S.length ∧
          ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ S.length →
            ¬ (S.take τ <+: S.drop pos)) ∨
        (k * s ≤ z'.regs FindOccReg.rFound ∧ z'.regs FindOccReg.rFound < (k + 1) * s ∧
          z'.regs FindOccReg.rFound + τ ≤ S.length ∧
          S.take τ <+: S.drop (z'.regs FindOccReg.rFound))) ∧
      z'.mem = z.mem := by
  set n := S.length
  set numBlk := (n + s - 1) / s
  set numW := (n + τ - 1) / τ
  set hi := min ((k + 1) * s) (n - τ + 1)
  have hs_pos : 0 < s := by omega
  have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have hks_lt : k * s < n := by
    have hmul : (k + 1) * s ≤ numBlk * s := Nat.mul_le_mul_right s hk_lt
    have hdiv : numBlk * s ≤ n + s - 1 := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le (n + s - 1) s
    omega
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  let I (u : Data 34) : Prop :=
    (∀ r : Fin 34, r.val < 11 → u.regs r = z.regs r) ∧
    u.regs FindOccReg.rHi = hi ∧
    k * s ≤ u.regs FindOccReg.rPos ∧ u.regs FindOccReg.rPos ≤ max (k * s) hi ∧
    ((u.regs FindOccReg.rFound = n ∧
        ∀ pos, k * s ≤ pos → pos < u.regs FindOccReg.rPos → pos + τ ≤ n →
          ¬ (S.take τ <+: S.drop pos)) ∨
      (k * s ≤ u.regs FindOccReg.rFound ∧ u.regs FindOccReg.rFound < u.regs FindOccReg.rPos ∧
        u.regs FindOccReg.rFound + τ ≤ n ∧ S.take τ <+: S.drop (u.regs FindOccReg.rFound))) ∧
    u.mem = z.mem
  let Φ (u : Data 34) : ℕ := 55 * (max (k * s) hi - u.regs FindOccReg.rPos)
  have hinit : ∃ u₀, ExecWithin (B := .standard) w (ram[
      FindOccReg.rFound ← FindOccReg.rN; FindOccReg.rHi ← FindOccReg.rPos + FindOccReg.rS;
      FindOccReg.c0 ← FindOccReg.rN - FindOccReg.rTau; FindOccReg.c1 ← #1;
      FindOccReg.c0 ← FindOccReg.c0 + FindOccReg.c1;
      if FindOccReg.c0 < FindOccReg.rHi then [ FindOccReg.rHi ← FindOccReg.c0 ]
      else [ FindOccReg.c1 ← #0 ] ]) z u₀ 10 ∧ I u₀ ∧ u₀.regs FindOccReg.rPos = k * s := by
    by_cases hlt : n - τ + 1 < k * s + s <;> refine WP.exists_execWithin ?_
    · wram_exec [hN_reg, hPos_reg, hS_reg, hT_reg, hf1, hlt,
        hf_n.of_le (by omega : k * s + s ≤ _), hf_n.of_le (by omega : n - τ ≤ _),
        hf_n.of_le (by omega : n - τ + 1 ≤ _)]
      refine ⟨⟨fun r hr ↦ ?_, by wram_simp [hi]; omega,
        by wram_simp [hPos_reg]; exact le_rfl,
        by wram_simp [hPos_reg]; exact le_max_left _ _,
        Or.inl ⟨by wram_simp, fun pos hp1 hp2 ↦ by wram_simp [hPos_reg] at hp2; omega⟩, rfl⟩,
        by wram_simp [hPos_reg]⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    · wram_exec [hN_reg, hPos_reg, hS_reg, hT_reg, hf0, hf1, hlt,
        hf_n.of_le (by omega : k * s + s ≤ _), hf_n.of_le (by omega : n - τ ≤ _),
        hf_n.of_le (by omega : n - τ + 1 ≤ _)]
      refine ⟨⟨fun r hr ↦ ?_, by wram_simp [hi]; omega,
        by wram_simp [hPos_reg]; exact le_rfl,
        by wram_simp [hPos_reg]; exact le_max_left _ _,
        Or.inl ⟨by wram_simp, fun pos hp1 hp2 ↦ by wram_simp [hPos_reg] at hp2; omega⟩, rfl⟩,
        by wram_simp [hPos_reg]⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨u₀, he_init, hIu₀, hu₀_p⟩ := hinit
  have hstep : ∀ u, I u → (Cond.lt FindOccReg.rPos FindOccReg.rHi).Holds u →
      ∃ u' T, ExecWithin w findOccTailIter u u' T ∧ I u' ∧ T + 2 + Φ u' ≤ Φ u := by
    rintro u ⟨hu_fr, hu_hi, hu_pge, hu_ple, hu_fnd, hu_mem⟩ hc
    set pos := u.regs FindOccReg.rPos
    have hp_lt : pos < hi := by simpa only [Cond.holds_lt, hu_hi] using hc
    have hp_τ : pos + τ ≤ n := by omega
    have hu_A : u.regs FindOccReg.rA = arr := (hu_fr _ (by decide)).trans hA_reg
    have hu_NW : u.regs FindOccReg.rNumW = numW := (hu_fr _ (by decide)).trans hNW_reg
    have hu_T : u.regs FindOccReg.rTau = τ := (hu_fr _ (by decide)).trans hT_reg
    have hu_B : u.regs FindOccReg.rB = b := (hu_fr _ (by decide)).trans hB_reg
    have hu_P0 : u.regs FindOccReg.rP0 = packChunk b S 0 τ :=
      (hu_fr _ (by decide)).trans hP0_reg
    have hs1 : ∃ u₁, ExecWithin (B := .standard) w (ram[
        FindOccReg.c0 ← FindOccReg.rA; FindOccReg.c1 ← FindOccReg.rNumW;
        FindOccReg.c2 ← FindOccReg.rTau; FindOccReg.c3 ← FindOccReg.rB;
        FindOccReg.c4 ← FindOccReg.rPos; FindOccReg.c5 ← FindOccReg.rTau ]) u u₁ 6 ∧
        (∀ r : Fin 34, r.val < 14 → u₁.regs r = u.regs r) ∧
        u₁.regs FindOccReg.c0 = arr ∧ u₁.regs FindOccReg.c1 = numW ∧
        u₁.regs FindOccReg.c2 = τ ∧ u₁.regs FindOccReg.c3 = b ∧
        u₁.regs FindOccReg.c4 = pos ∧ u₁.regs FindOccReg.c5 = τ ∧ u₁.mem = z.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hu_A, hu_NW, hu_T, hu_B]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp [pos], by wram_simp, hu_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨u₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_mem⟩ := hs1
    obtain ⟨u₂, he2, ⟨h2_c6, h2_mem, _⟩, h2_rfr⟩ :=
      ExecWithin.rename_post foExtMap_inj
        (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := τ) (S := S)
          (u₁.comap foExtMap) (by omega) hb (le_of_lt hτb_lt_w) le_rfl hS
          (by change u₁.regs FindOccReg.c1 = numW; exact h1_c1)
          (by change u₁.regs FindOccReg.c2 = τ; exact h1_c2)
          (by change u₁.regs FindOccReg.c3 = b; exact h1_c3)
          (by change u₁.regs FindOccReg.c5 = τ; exact h1_c5)
          (by change Block.HoldsList (u₁.regs FindOccReg.c0) _ u₁.mem; rwa [h1_c0, h1_mem])
          (by change Fits w (u₁.regs FindOccReg.c0 + numW); rwa [h1_c0])
          (by change Fits w (u₁.regs FindOccReg.c4 + 1); rw [h1_c4]; exact hf_n.of_le (by omega)))
    change u₂.regs FindOccReg.c6 = packChunk b S (u₁.regs FindOccReg.c4) τ at h2_c6
    rw [h1_c4] at h2_c6
    have h2_low : ∀ r : Fin 34, r.val < 14 → u₂.regs r = u.regs r := fun r hr ↦
      (h2_rfr r (foExtMap_ne_low r hr)).trans (h1_fr r hr)
    have h2_mem' : u₂.mem = z.mem := h2_mem.trans h1_mem
    have h2_P0 : u₂.regs FindOccReg.rP0 = packChunk b S 0 τ :=
      (h2_low _ (by decide)).trans hu_P0
    have h2_pos : u₂.regs FindOccReg.rPos = pos := h2_low _ (by decide)
    have hs3 : ∃ u', ExecWithin (B := .standard) w (ram[
        if FindOccReg.c6 = FindOccReg.rP0 then [ FindOccReg.rFound ← FindOccReg.rPos ]
        else [ FindOccReg.c0 ← #0 ];
        FindOccReg.c0 ← #1; FindOccReg.rPos ← FindOccReg.rPos + FindOccReg.c0 ]) u₂ u' 6 ∧
        I u' ∧ u'.regs FindOccReg.rPos = pos + 1 := by
      clear he1 he2 h2_rfr hA
      by_cases hmat : packChunk b S pos τ = packChunk b S 0 τ
      · have hpref : S.take τ <+: S.drop pos := (packChunk_eq_pattern_iff hS hp_τ).mp hmat
        refine WP.exists_execWithin ?_
        wram_exec [h2_c6, h2_P0, h2_pos, hmat, hf1, hf_n.of_le (by omega : pos + 1 ≤ _)]
        refine ⟨⟨fun r hr ↦ ?_, by wram_simp [(h2_low _ (by decide)).trans hu_hi],
          by wram_simp; omega, by wram_simp; omega,
          Or.inr ⟨by wram_simp; omega, by wram_simp; omega,
            by wram_simp; omega, by wram_simp; exact hpref⟩,
          h2_mem'⟩, by wram_simp⟩
        have h := (h2_low r (by omega)).trans (hu_fr r hr)
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      · have hnpref : ¬ (S.take τ <+: S.drop pos) := fun hp ↦
          hmat ((packChunk_eq_pattern_iff hS hp_τ).mpr hp)
        refine WP.exists_execWithin ?_
        wram_exec [h2_c6, h2_P0, h2_pos, hmat, hf0, hf1, hf_n.of_le (by omega : pos + 1 ≤ _)]
        refine ⟨⟨fun r hr ↦ ?_, by wram_simp [(h2_low _ (by decide)).trans hu_hi],
          by wram_simp; omega, by wram_simp; omega, ?_, h2_mem'⟩, by wram_simp⟩
        · have h := (h2_low r (by omega)).trans (hu_fr r hr)
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
        · rcases hu_fnd with ⟨hf_n', hno⟩ | ⟨h1, h2, h3, h4⟩
          · left
            refine ⟨by wram_simp [(h2_low _ (by decide)).trans hf_n'], fun p hp1 hp2 hp3 ↦ ?_⟩
            wram_simp at hp2
            by_cases hpe : p = pos
            · subst hpe; exact hnpref
            · exact hno p hp1 (by omega) hp3
          · right
            have hf_eq : u₂.regs FindOccReg.rFound = u.regs FindOccReg.rFound :=
              h2_low _ (by decide)
            exact ⟨by wram_simp [hf_eq]; omega, by wram_simp [hf_eq]; omega,
              by wram_simp [hf_eq]; omega, by wram_simp [hf_eq]; exact h4⟩
    obtain ⟨u', he3, hIu', hu'p⟩ := hs3
    exact ⟨u', 52, (he1.seq (he2.seq he3)).mono (by omega), hIu',
      by dsimp only [Φ]; rw [hu'p]; omega⟩
  obtain ⟨z', hloop, ⟨hz'_fr, hz'_hi, hz'_pge, hz'_ple, hz'_fnd, hz'_mem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIu₀
  have hp_ge : hi ≤ z'.regs FindOccReg.rPos := by
    simp only [Cond.holds_lt, hz'_hi, not_lt] at hstop; exact hstop
  have hΦ0 : Φ u₀ = 55 * (hi - k * s) := by dsimp only [Φ]; rw [hu₀_p]; omega
  refine ⟨z', (he_init.seq hloop).mono (by omega), hz'_fr, ?_, hz'_mem⟩
  rcases hz'_fnd with ⟨hfn, hno⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨hfn, fun pos hp1 hp2 hp3 ↦ hno pos hp1 (by omega) hp3⟩
  · exact Or.inr ⟨h1, by omega, h3, h4⟩

private theorem findOccFastBlock_exec {w b τ s arr fpTbl k : ℕ} {S : List ℕ} (z : Data 34)
    (hτ : 3 ≤ τ) (hb : 1 ≤ b) (hs : s = τ / 3) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hfast : k * s + τ + s ≤ S.length)
    (hA_reg : z.regs FindOccReg.rA = arr) (hN_reg : z.regs FindOccReg.rN = S.length)
    (hB_reg : z.regs FindOccReg.rB = b) (hT_reg : z.regs FindOccReg.rTau = τ)
    (hS_reg : z.regs FindOccReg.rS = s)
    (hFp_reg : z.regs FindOccReg.rFpTbl = fpTbl)
    (hNW_reg : z.regs FindOccReg.rNumW = (S.length + τ - 1) / τ)
    (hPos_reg : z.regs FindOccReg.rPos = k * s)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hFp : ∀ W < 2 ^ ((τ + s) * b), z.mem (fpTbl + W) = findPatFn b τ s (packChunk b S 0 τ) W)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_fp : Fits w (fpTbl + 2 ^ ((τ + s) * b)))
    (hf_n : Fits w (S.length + τ + s)) :
    ∃ z', ExecWithin w findOccFastBlock z z' 108 ∧
      (∀ r : Fin 34, r.val < 11 → z'.regs r = z.regs r) ∧
      ((z'.regs FindOccReg.rFound = S.length ∧
          ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ S.length →
            ¬ (S.take τ <+: S.drop pos)) ∨
        (k * s ≤ z'.regs FindOccReg.rFound ∧ z'.regs FindOccReg.rFound < (k + 1) * s ∧
          z'.regs FindOccReg.rFound + τ ≤ S.length ∧
          S.take τ <+: S.drop (z'.regs FindOccReg.rFound))) ∧
      z'.mem = z.mem := by
  set n := S.length
  set numW := (n + τ - 1) / τ
  set W := packChunk b S (k * s) (τ + s)
  have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have htsb_lt_w : (τ + s) * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_fp.of_le (by omega))
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      FindOccReg.c0 ← FindOccReg.rA; FindOccReg.c1 ← FindOccReg.rNumW;
      FindOccReg.c2 ← FindOccReg.rB; FindOccReg.c3 ← FindOccReg.rTau;
      FindOccReg.c4 ← FindOccReg.rS; FindOccReg.c5 ← FindOccReg.rPos ]) z z₁ 6 ∧
      (∀ r : Fin 34, r.val < 14 → z₁.regs r = z.regs r) ∧
      z₁.regs FindOccReg.c0 = arr ∧ z₁.regs FindOccReg.c1 = numW ∧
      z₁.regs FindOccReg.c2 = b ∧ z₁.regs FindOccReg.c3 = τ ∧
      z₁.regs FindOccReg.c4 = s ∧ z₁.regs FindOccReg.c5 = k * s ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hA_reg, hNW_reg, hB_reg, hT_reg, hS_reg, hPos_reg]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_mem⟩ := hs1
  obtain ⟨z₂, he2, ⟨h2_W, h2_mem, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post foWinMap_inj
      (extractWindowCode_exec (w := w) (b := b) (τ := τ) (s := s) (S := S)
        (z₁.comap foWinMap) hb (by omega) (by omega) (le_of_lt htsb_lt_w) hS
        (by change z₁.regs FindOccReg.c1 = numW; exact h1_c1)
        (by change z₁.regs FindOccReg.c2 = b; exact h1_c2)
        (by change z₁.regs FindOccReg.c3 = τ; exact h1_c3)
        (by change z₁.regs FindOccReg.c4 = s; exact h1_c4)
        (by change Block.HoldsList (z₁.regs FindOccReg.c0) _ z₁.mem; rwa [h1_c0, h1_mem])
        (by change Fits w (z₁.regs FindOccReg.c0 + numW); rwa [h1_c0])
        (by change Fits w (z₁.regs FindOccReg.c5 + τ + 1); rw [h1_c5]; exact hf_n.of_le (by omega)))
  change z₂.regs FindOccReg.c6 = packChunk b S (z₁.regs FindOccReg.c5) (τ + s) at h2_W
  rw [h1_c5] at h2_W
  have h2_low : ∀ r : Fin 34, r.val < 14 → z₂.regs r = z.regs r := fun r hr ↦
    (h2_rfr r (foWinMap_ne_low r hr)).trans (h1_fr r hr)
  have h2_mem' : z₂.mem = z.mem := h2_mem.trans h1_mem
  have hW_lt : W < 2 ^ ((τ + s) * b) := packChunk_lt hS (k * s) (τ + s)
  have hfp_read : z.mem (fpTbl + W) = findPatFn b τ s (packChunk b S 0 τ) W := hFp W hW_lt
  set rVal := findPatFn b τ s (packChunk b S 0 τ) W
  have hspec := findPatFn_spec b τ s (packChunk b S 0 τ) W
  have h2_fp : z₂.regs FindOccReg.rFpTbl = fpTbl := (h2_low _ (by decide)).trans hFp_reg
  have h2_s : z₂.regs FindOccReg.rS = s := (h2_low _ (by decide)).trans hS_reg
  have h2_pos : z₂.regs FindOccReg.rPos = k * s := (h2_low _ (by decide)).trans hPos_reg
  have h2_n : z₂.regs FindOccReg.rN = n := (h2_low _ (by decide)).trans hN_reg
  have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
      FindOccReg.c0 ← FindOccReg.rFpTbl + FindOccReg.c6; FindOccReg.c0 ← *FindOccReg.c0;
      if FindOccReg.c0 < FindOccReg.rS then [ FindOccReg.rFound ← FindOccReg.rPos + FindOccReg.c0 ]
      else [ FindOccReg.rFound ← FindOccReg.rN ] ]) z₂ z' 6 ∧
      (∀ r : Fin 34, r.val < 11 → z'.regs r = z.regs r) ∧
      ((z'.regs FindOccReg.rFound = n ∧
          ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ n → ¬ (S.take τ <+: S.drop pos)) ∨
        (k * s ≤ z'.regs FindOccReg.rFound ∧ z'.regs FindOccReg.rFound < (k + 1) * s ∧
          z'.regs FindOccReg.rFound + τ ≤ n ∧
          S.take τ <+: S.drop (z'.regs FindOccReg.rFound))) ∧
      z'.mem = z.mem := by
    clear he1 he2 h2_rfr hA
    by_cases hlt : rVal < s
    · have hpref : S.take τ <+: S.drop (k * s + rVal) :=
        (window_match_iff_prefix_drop hS hlt hfast).mp (hspec.2 hlt)
      have hfp_read' : z.mem (fpTbl + packChunk b S (k * s) (τ + s)) = rVal := hfp_read
      refine WP.exists_execWithin ?_
      wram_exec [h2_fp, h2_W, h2_s, h2_pos, h2_mem', hfp_read, hlt,
        hf_fp.of_le (by omega : fpTbl + W ≤ _), hf_n.of_le (by omega : k * s + rVal ≤ _)]
      refine ⟨fun r hr ↦ ?_, Or.inr ⟨by wram_simp [hfp_read']; omega,
        by wram_simp [hfp_read']; omega,
        by wram_simp [hfp_read']; omega,
        by wram_simp [hfp_read']; exact hpref⟩, h2_mem'⟩
      have h := h2_low r (by omega)
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    · have hge : rVal = s := by have := findPatFn_le b τ s (packChunk b S 0 τ) W; omega
      have hno : ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ n →
          ¬ (S.take τ <+: S.drop pos) := by
        intro pos hp1 hp2 _ hp
        have hr_lt : pos - k * s < s := by omega
        have hmat := (window_match_iff_prefix_drop hS hr_lt hfast).mpr
          (by simpa only [Nat.add_sub_of_le hp1] using hp)
        exact hspec.1 (pos - k * s) (by omega) hmat
      refine WP.exists_execWithin ?_
      wram_exec [h2_fp, h2_W, h2_s, h2_n, h2_mem', hfp_read, hlt,
        hf_fp.of_le (by omega : fpTbl + W ≤ _)]
      refine ⟨fun r hr ↦ ?_, Or.inl ⟨by wram_simp, hno⟩, h2_mem'⟩
      have h := h2_low r (by omega)
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z', he3, rest⟩ := hs3
  exact ⟨z', (he1.seq (he2.seq he3)).mono (by omega), rest⟩

/-- `findBlockOccsCode` populates `BlockOccsHolds` at `rOccPos` in at most
`140 * numBlk + 60 * τ + 30` Word-RAM instructions, preserving outside memory and inputs `0..7`. -/
theorem findBlockOccsCode_exec {w b τ s : ℕ} {S : List ℕ} (x : Data 34)
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length) (hb : 1 ≤ b) (hs : s = τ / 3)
    (hS : ∀ c ∈ S, c < 2 ^ b)
    (hN_reg : x.regs FindOccReg.rN = S.length)
    (hB_reg : x.regs FindOccReg.rB = b)
    (hT_reg : x.regs FindOccReg.rTau = τ)
    (hS_reg : x.regs FindOccReg.rS = s)
    (hP0_reg : x.regs FindOccReg.rP0 = packChunk b S 0 τ)
    (hA : Block.HoldsList (x.regs FindOccReg.rA) (packString b τ S) x.mem)
    (hFp : ∀ W < 2 ^ ((τ + s) * b),
      x.mem (x.regs FindOccReg.rFpTbl + W) = findPatFn b τ s (packChunk b S 0 τ) W)
    (hf_A : Fits w (x.regs FindOccReg.rA + (S.length + τ - 1) / τ))
    (hf_fp : Fits w (x.regs FindOccReg.rFpTbl + 2 ^ ((τ + s) * b)))
    (hf_occ : Fits w (x.regs FindOccReg.rOccPos + (S.length + s - 1) / s))
    (hf_n : Fits w (S.length + τ + s))
    (hdisj_A : x.regs FindOccReg.rA + (S.length + τ - 1) / τ ≤ x.regs FindOccReg.rOccPos ∨
               x.regs FindOccReg.rOccPos + (S.length + s - 1) / s ≤ x.regs FindOccReg.rA)
    (hdisj_fp : x.regs FindOccReg.rFpTbl + 2 ^ ((τ + s) * b) ≤ x.regs FindOccReg.rOccPos ∨
                x.regs FindOccReg.rOccPos + (S.length + s - 1) / s ≤ x.regs FindOccReg.rFpTbl) :
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w findBlockOccsCode x y (140 * numBlk + 60 * τ + 30) ∧
      BlockOccsHolds (x.regs FindOccReg.rOccPos) τ s S y.mem ∧
      (∀ a, a < x.regs FindOccReg.rOccPos ∨ x.regs FindOccReg.rOccPos + numBlk ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 34, r.val < 8 → y.regs r = x.regs r := by
  set arr := x.regs FindOccReg.rA
  set fpTbl := x.regs FindOccReg.rFpTbl
  set occPos := x.regs FindOccReg.rOccPos
  set n := S.length
  set numBlk := (n + s - 1) / s
  set numW := (n + τ - 1) / τ
  have hs_pos : 0 < s := by omega
  have hτb_lt_w : τ * b < w := by
    have hts : (τ + s) * b < w :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_fp.of_le (by omega))
    have : τ * b ≤ (τ + s) * b := Nat.mul_le_mul_right b (Nat.le_add_right τ s)
    omega
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  let tailRem (k : ℕ) : ℕ := (n - τ + 1) - max (k * s) (n - τ - s + 1)
  let I (z : Data 34) : Prop :=
    z.regs FindOccReg.rA = arr ∧ z.regs FindOccReg.rN = n ∧ z.regs FindOccReg.rB = b ∧
    z.regs FindOccReg.rTau = τ ∧ z.regs FindOccReg.rS = s ∧
    z.regs FindOccReg.rP0 = packChunk b S 0 τ ∧ z.regs FindOccReg.rFpTbl = fpTbl ∧
    z.regs FindOccReg.rOccPos = occPos ∧ z.regs FindOccReg.rNumBlk = numBlk ∧
    z.regs FindOccReg.rNumW = numW ∧ z.regs FindOccReg.rK ≤ numBlk ∧
    (∀ j < z.regs FindOccReg.rK,
      (z.mem (occPos + j) = n ∧ ∀ pos, j * s ≤ pos → pos < (j + 1) * s → pos + τ ≤ n →
        ¬ (S.take τ <+: S.drop pos)) ∨
      (j * s ≤ z.mem (occPos + j) ∧ z.mem (occPos + j) < (j + 1) * s ∧
        z.mem (occPos + j) + τ ≤ n ∧ S.take τ <+: S.drop (z.mem (occPos + j)))) ∧
    (∀ a, a < occPos ∨ occPos + numBlk ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 34) : ℕ :=
    140 * (numBlk - z.regs FindOccReg.rK) + 55 * tailRem (z.regs FindOccReg.rK)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      FindOccReg.c0 ← #1; FindOccReg.rNumBlk ← FindOccReg.rN + FindOccReg.rS;
      FindOccReg.rNumBlk ← FindOccReg.rNumBlk - FindOccReg.c0;
      FindOccReg.rNumBlk ← FindOccReg.rNumBlk / FindOccReg.rS ]) x x₁ 4 ∧
      (∀ r : Fin 34, r.val < 8 → x₁.regs r = x.regs r) ∧
      x₁.regs FindOccReg.rNumBlk = numBlk ∧ x₁.regs FindOccReg.c0 = 1 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hN_reg, hS_reg, hf1, hf_n.of_le (by omega : n + s ≤ _),
      hf_n.of_le (by omega : n + s - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [numBlk], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨x₁, he_i1, h1_fr, h1_nb, h1_c0, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      FindOccReg.rNumW ← FindOccReg.rN + FindOccReg.rTau;
      FindOccReg.rNumW ← FindOccReg.rNumW - FindOccReg.c0;
      FindOccReg.rNumW ← FindOccReg.rNumW / FindOccReg.rTau; FindOccReg.rK ← #0 ]) x₁ x₀ 4 ∧
      I x₀ ∧ x₀.regs FindOccReg.rK = 0 := by
    clear he_i1 hA
    have h1_a : x₁.regs FindOccReg.rA = arr := h1_fr FindOccReg.rA (by decide)
    have h1_n : x₁.regs FindOccReg.rN = n := (h1_fr FindOccReg.rN (by decide)).trans hN_reg
    have h1_b : x₁.regs FindOccReg.rB = b := (h1_fr FindOccReg.rB (by decide)).trans hB_reg
    have h1_t : x₁.regs FindOccReg.rTau = τ := (h1_fr FindOccReg.rTau (by decide)).trans hT_reg
    have h1_s : x₁.regs FindOccReg.rS = s := (h1_fr FindOccReg.rS (by decide)).trans hS_reg
    have h1_p0 : x₁.regs FindOccReg.rP0 = packChunk b S 0 τ :=
      (h1_fr FindOccReg.rP0 (by decide)).trans hP0_reg
    have h1_fp : x₁.regs FindOccReg.rFpTbl = fpTbl := h1_fr FindOccReg.rFpTbl (by decide)
    have h1_occ : x₁.regs FindOccReg.rOccPos = occPos := h1_fr FindOccReg.rOccPos (by decide)
    refine WP.exists_execWithin ?_
    wram_exec [h1_n, h1_t, h1_c0, hf0, hf_n.of_le (by omega : n + τ ≤ _),
      hf_n.of_le (by omega : n + τ - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _)]
    exact ⟨⟨by wram_simp [h1_a], by wram_simp [h1_n], by wram_simp [h1_b], by wram_simp [h1_t],
      by wram_simp [h1_s], by wram_simp [h1_p0], by wram_simp [h1_fp], by wram_simp [h1_occ],
      by wram_simp [h1_nb], by wram_simp [numW], by wram_simp; exact Nat.zero_le _,
      fun _ hj ↦ by wram_simp at hj, fun a _ ↦ congrFun h1_mem a⟩, by wram_simp⟩
  obtain ⟨x₀, he_i2, hIx₀, hx₀_k⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt FindOccReg.rK FindOccReg.rNumBlk).Holds z →
      ∃ z' T, ExecWithin w findOccBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hAr, hNr, hBr, hTr, hSr, hP0r, hFpr, hOccr, hNBr, hNWr, hkle, hdone, hmfr⟩ hc
    set k := z.regs FindOccReg.rK
    have hk_lt : k < numBlk := by simpa only [Cond.holds_lt, hNBr] using hc
    have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
    have hks_lt : k * s < n := by
      have hmul : (k + 1) * s ≤ numBlk * s := Nat.mul_le_mul_right s hk_lt
      have hdiv : numBlk * s ≤ n + s - 1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n + s - 1) s
      omega
    have hA_z : Block.HoldsList arr (packString b τ S) z.mem :=
      hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        change a < arr + numW at ha2
        have hd : arr + numW ≤ occPos ∨ occPos + numBlk ≤ arr := hdisj_A
        exact hmfr a (by omega)
    have hFp_z : ∀ W < 2 ^ ((τ + s) * b),
        z.mem (fpTbl + W) = findPatFn b τ s (packChunk b S 0 τ) W :=
      fun W hW ↦ by
        have hd : fpTbl + 2 ^ ((τ + s) * b) ≤ occPos ∨ occPos + numBlk ≤ fpTbl := hdisj_fp
        rw [hmfr _ (by omega)]; exact hFp W hW
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
        FindOccReg.rPos ← FindOccReg.rK * FindOccReg.rS;
        FindOccReg.c0 ← FindOccReg.rPos + FindOccReg.rTau;
        FindOccReg.c0 ← FindOccReg.c0 + FindOccReg.rS ]) z z₁ 3 ∧
        (∀ r : Fin 34, r.val < 11 → z₁.regs r = z.regs r) ∧
        z₁.regs FindOccReg.rPos = k * s ∧ z₁.regs FindOccReg.c0 = k * s + τ + s ∧
        z₁.mem = z.mem := by
      have hk_eq : z.regs FindOccReg.rK = k := rfl
      refine WP.exists_execWithin ?_
      wram_exec [hk_eq, hSr, hTr, hf_n.of_le (by omega : k * s ≤ _),
        hf_n.of_le (by omega : k * s + τ ≤ _), hf_n.of_le (by omega : k * s + τ + s ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, rfl⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨z₁, he1, h1_fr, h1_pos, h1_c0, h1_mem⟩ := hs1
    have hmid : ∃ z₂ Tmid, ExecWithin w
        (.branch (.lt FindOccReg.rN FindOccReg.c0) findOccTailBlock findOccFastBlock) z₁ z₂ Tmid ∧
        (∀ r : Fin 34, r.val < 11 → z₂.regs r = z.regs r) ∧
        ((z₂.regs FindOccReg.rFound = n ∧
            ∀ pos, k * s ≤ pos → pos < (k + 1) * s → pos + τ ≤ n →
              ¬ (S.take τ <+: S.drop pos)) ∨
          (k * s ≤ z₂.regs FindOccReg.rFound ∧ z₂.regs FindOccReg.rFound < (k + 1) * s ∧
            z₂.regs FindOccReg.rFound + τ ≤ n ∧
            S.take τ <+: S.drop (z₂.regs FindOccReg.rFound))) ∧
        z₂.mem = z.mem ∧ Tmid + 55 * tailRem (k + 1) ≤ 125 + 55 * tailRem k := by
      clear he1
      have h1_N : z₁.regs FindOccReg.rN = n := (h1_fr _ (by decide)).trans hNr
      by_cases htail : n < k * s + τ + s
      · have hct : (Cond.lt FindOccReg.rN FindOccReg.c0).Holds z₁ := by
          simp only [Cond.holds_lt, h1_N, h1_c0]; exact htail
        obtain ⟨z₂, he2, h2_fr, h2_fnd, h2_mem⟩ :=
          findOccTailBlock_exec (k := k) z₁ hτ h2τ hb hs hS
            ((h1_fr _ (by decide)).trans hAr) h1_N ((h1_fr _ (by decide)).trans hBr)
            ((h1_fr _ (by decide)).trans hTr) ((h1_fr _ (by decide)).trans hSr)
            ((h1_fr _ (by decide)).trans hP0r) ((h1_fr _ (by decide)).trans hNWr)
            h1_pos hk_lt (h1_mem.symm ▸ hA_z) hf_A hf_n hτb_lt_w
        have hdrop : (min ((k + 1) * s) (n - τ + 1) - k * s) + tailRem (k + 1) ≤ tailRem k := by
          dsimp only [tailRem]; omega
        exact ⟨z₂, 55 * (min ((k + 1) * s) (n - τ + 1) - k * s) + 16,
          (ExecWithin.branch_pos hct he2).mono (by omega),
          fun r hr ↦ (h2_fr r hr).trans (h1_fr r hr), h2_fnd, h2_mem.trans h1_mem, by omega⟩
      · have hnct : ¬ (Cond.lt FindOccReg.rN FindOccReg.c0).Holds z₁ := by
          simp only [Cond.holds_lt, h1_N, h1_c0]; exact htail
        obtain ⟨z₂, he2, h2_fr, h2_fnd, h2_mem⟩ :=
          findOccFastBlock_exec z₁ hτ hb hs hS (by omega)
            ((h1_fr _ (by decide)).trans hAr) h1_N ((h1_fr _ (by decide)).trans hBr)
            ((h1_fr _ (by decide)).trans hTr) ((h1_fr _ (by decide)).trans hSr)
            ((h1_fr _ (by decide)).trans hFpr) ((h1_fr _ (by decide)).trans hNWr)
            h1_pos (h1_mem.symm ▸ hA_z) (h1_mem.symm ▸ hFp_z) hf_A hf_fp hf_n
        have hmono : tailRem (k + 1) ≤ tailRem k := by dsimp only [tailRem]; omega
        exact ⟨z₂, 110, (ExecWithin.branch_neg hnct he2).mono (by omega),
          fun r hr ↦ (h2_fr r hr).trans (h1_fr r hr), h2_fnd, h2_mem.trans h1_mem, by omega⟩
    obtain ⟨z₂, Tmid, he_mid, h2_fr, h2_fnd, h2_mem, hTmid⟩ := hmid
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        FindOccReg.c0 ← FindOccReg.rOccPos + FindOccReg.rK;
        *FindOccReg.c0 ← FindOccReg.rFound;
        FindOccReg.c1 ← #1; FindOccReg.rK ← FindOccReg.rK + FindOccReg.c1 ]) z₂ z' 4 ∧
        I z' ∧ z'.regs FindOccReg.rK = k + 1 := by
      clear he1 he_mid hA hA_z hFp_z
      have h2_occ : z₂.regs FindOccReg.rOccPos = occPos := (h2_fr _ (by decide)).trans hOccr
      have h2_k : z₂.regs FindOccReg.rK = k := h2_fr _ (by decide)
      refine WP.exists_execWithin ?_
      wram_exec [h2_occ, h2_k, hf1, hf_occ.of_le (by omega : occPos + k ≤ _),
        hf_occ.of_le (by omega : k + 1 ≤ _)]
      refine ⟨⟨by wram_simp [(h2_fr _ (by decide)).trans hAr],
        by wram_simp [(h2_fr _ (by decide)).trans hNr],
        by wram_simp [(h2_fr _ (by decide)).trans hBr],
        by wram_simp [(h2_fr _ (by decide)).trans hTr],
        by wram_simp [(h2_fr _ (by decide)).trans hSr],
        by wram_simp [(h2_fr _ (by decide)).trans hP0r],
        by wram_simp [(h2_fr _ (by decide)).trans hFpr],
        by wram_simp [h2_occ], by wram_simp [(h2_fr _ (by decide)).trans hNBr],
        by wram_simp [(h2_fr _ (by decide)).trans hNWr], by wram_simp; omega,
        fun j hj ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
      · wram_simp at hj
        by_cases hjeq : j = k
        · subst hjeq; wram_simp; exact h2_fnd
        · wram_simp [Function.update_of_ne (by omega : occPos + j ≠ occPos + k), h2_mem]
          exact hdone j (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ occPos + k), h2_mem]
        exact hmfr a ha
    obtain ⟨z', he3, hIz', hz'k⟩ := hs3
    have hzk : z.regs FindOccReg.rK = k := rfl
    exact ⟨z', 3 + (Tmid + 4), he1.seq (he_mid.seq he3), hIz',
      by dsimp only [Φ]; rw [hz'k, hzk]; omega⟩
  obtain ⟨y, hloop, ⟨hAr, hNr, hBr, hTr, hSr, hP0r, hFpr, hOccr, hNBr, _, hkle, hdone, hmfr⟩,
    hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hkeq : y.regs FindOccReg.rK = numBlk := by
    simp only [Cond.holds_lt, hNBr, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ ≤ 140 * numBlk + 60 * τ := by dsimp only [Φ, tailRem]; rw [hx₀_k]; omega
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    fun k hk ↦ hdone k (by change k < numBlk at hk; omega), hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢ <;>
    first | exact hAr | exact hNr.trans hN_reg.symm | exact hBr.trans hB_reg.symm
          | exact hTr.trans hT_reg.symm | exact hSr.trans hS_reg.symm
          | exact hP0r.trans hP0_reg.symm | exact hFpr | exact hOccr | omega

end Papers.arxiv_2411_03784
