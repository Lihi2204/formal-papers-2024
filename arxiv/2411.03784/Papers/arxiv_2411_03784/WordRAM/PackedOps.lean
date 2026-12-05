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

public import Papers.arxiv_2411_03784.PackedZSpec
public import Papers.arxiv_2411_03784.WordRAM.ZArray

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# Packed Word-RAM Extraction and Four-Russians Table Builders

This module implements and proves the core packed-string Word-RAM primitives used in Theorem 1
(`arXiv:2411.03784`, `main.tex:55-58`):
* `extractPackedCode`: `O(1)` 2-word extraction of any `m ≤ K`-letter chunk from `packString b K S`
  (works up to the tightest word packing `K * b ≤ w`).
* `unpackStringCode`: `O(|S|)` unpacking of a `K`-packed string into one letter per word (Regime 1).
* `buildRevChunkCode`: `O(2^(τ * b))` DP table builder for `revChunkFn b τ`.
* `buildFirstDiffCode`: `O(2^(τ * b))` DP table builder for `firstDiffFn b τ`.
* `buildFindPatCode`: `O(2^((τ + s) * b))` DP table builder for `findPatFn b τ s P₀`.

## Main definitions

* `Papers.arxiv_2411_03784.ExtractReg`, `extractPackedCode`.
* `Papers.arxiv_2411_03784.UnpackReg`, `unpackStringCode`.
* `Papers.arxiv_2411_03784.RevTblReg`, `buildRevChunkCode`.
* `Papers.arxiv_2411_03784.FdTblReg`, `buildFirstDiffCode`.
* `Papers.arxiv_2411_03784.FpTblReg`, `buildFindPatCode`.

## Main results

* `Papers.arxiv_2411_03784.extractPackedCode_exec`: `O(1)` (`≤ 40` steps), zero memory writes.
* `Papers.arxiv_2411_03784.unpackStringCode_exec`: `≤ 55 * |S| + 10` steps.
* `Papers.arxiv_2411_03784.buildRevChunkCode_exec`: `≤ 18 * 2^(τ * b) + 14` steps.
* `Papers.arxiv_2411_03784.buildFirstDiffCode_exec`: `≤ 18 * 2^(τ * b) + 14` steps.
* `Papers.arxiv_2411_03784.buildFindPatCode_exec`: `≤ 24 * 2^((τ + s) * b) + 18` steps.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.DataStructure

/-! ## `O(1)` 2-word packed substring extraction (`extractPackedCode`) -/

namespace ExtractReg

/-- Input: base address of `packString b K S`. -/
abbrev rArr : Fin 14 := 0
/-- Input: word count `numW = (|S| + K - 1) / K`. -/
abbrev rNumW : Fin 14 := 1
/-- Input: letters per word `K`. -/
abbrev rK : Fin 14 := 2
/-- Input: bits per letter `b`. -/
abbrev rB : Fin 14 := 3
/-- Input: character start position `pos`. -/
abbrev rPos : Fin 14 := 4
/-- Input: chunk length `m ≤ K`. -/
abbrev rM : Fin 14 := 5
/-- Output: `packChunk b S pos m`. -/
abbrev rOut : Fin 14 := 6
private abbrev tIdx : Fin 14 := 7
private abbrev tOff : Fin 14 := 8
private abbrev tR0 : Fin 14 := 9
private abbrev tW0 : Fin 14 := 10
private abbrev tW1 : Fin 14 := 11
private abbrev t0 : Fin 14 := 12
private abbrev t1 : Fin 14 := 13

end ExtractReg

private def extractLoadWordsCode : Code .standard 14 :=
  open ExtractReg in
  .seq (ram[ tIdx ← rPos / rK; tOff ← rPos % rK; tR0 ← rK - tOff; tW0 ← #0; tW1 ← #0 ])
    (.seq (.branch (.lt tIdx rNumW)
        (ram[ t0 ← rArr + tIdx; tW0 ← *t0 ])
        (ram[ t0 ← #0 ]))
      (.seq (ram[ t0 ← #1; t0 ← tIdx + t0 ])
        (.branch (.lt t0 rNumW)
          (ram[ t0 ← rArr + t0; tW1 ← *t0 ])
          (ram[ t0 ← #0 ]))))

private def extractCombineCode : Code .standard 14 :=
  open ExtractReg in
  .seq (ram[ t0 ← #0 ])
    (.branch (.eq tOff t0)
      (.branch (.eq rM rK)
        (ram[ rOut ← tW0 ])
        (ram[ t0 ← rM * rB; t1 ← #1; t1 ← t1 <<< t0; rOut ← tW0 % t1 ]))
      (.seq (ram[ t0 ← tOff * rB; t0 ← tW0 >>> t0 ])
        (.branch (.lt tR0 rM)
          (.seq (ram[ t1 ← rM - tR0; t1 ← t1 * rB; rOut ← #1; rOut ← rOut <<< t1; t1 ← tW1 % rOut ])
            (ram[ rOut ← tR0 * rB; t1 ← t1 <<< rOut; rOut ← t0 + t1 ]))
          (ram[ t1 ← rM * rB; rOut ← #1; rOut ← rOut <<< t1; rOut ← t0 % rOut ]))))

/-- `O(1)` Word-RAM routine extracting `packChunk b S pos m` (`m ≤ K`) from `packString b K S`
without modifying memory and preserving input registers `0..5`. -/
def extractPackedCode : Code .standard 14 :=
  .seq extractLoadWordsCode extractCombineCode

private theorem extractLoadWordsCode_exec {w b K : ℕ} {S : List ℕ} (x : Data 14)
    (hb : 0 < b) (hKb : K * b ≤ w)
    (hnumW : x.regs ExtractReg.rNumW = (S.length + K - 1) / K)
    (hK_reg : x.regs ExtractReg.rK = K)
    (hArr : Block.HoldsList (x.regs ExtractReg.rArr) (packString b K S) x.mem)
    (hf_arr : Fits w (x.regs ExtractReg.rArr + (S.length + K - 1) / K))
    (hf_pos : Fits w (x.regs ExtractReg.rPos + 1)) :
    let pos := x.regs ExtractReg.rPos
    let idx := pos / K
    let off := pos % K
    ∃ x₁, ExecWithin w extractLoadWordsCode x x₁ 18 ∧
      (∀ r : Fin 14, r.val < 6 → x₁.regs r = x.regs r) ∧
      x₁.regs ExtractReg.tIdx = idx ∧
      x₁.regs ExtractReg.tOff = off ∧
      x₁.regs ExtractReg.tR0 = K - off ∧
      x₁.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
      x₁.regs ExtractReg.tW1 = (packString b K S).getD (idx + 1) 0 ∧
      x₁.mem = x.mem := by
  set arr := x.regs ExtractReg.rArr
  set numW := (S.length + K - 1) / K
  set pos := x.regs ExtractReg.rPos
  set idx := pos / K
  set off := pos % K
  have hK_le_w : K ≤ w := (Nat.le_mul_of_pos_right K hb).trans hKb
  have hf0 : Fits w 0 := hf_pos.of_le (by omega)
  have hf1 : Fits w 1 := hf_pos.of_le (by omega)
  have hf_idx : Fits w idx := hf_pos.of_le (by have := Nat.div_le_self pos K; omega)
  have hf_idx1 : Fits w (idx + 1) := hf_pos.of_le (by have := Nat.div_le_self pos K; omega)
  have hf_off : Fits w off := hf_pos.of_le (by have := Nat.mod_le pos K; omega)
  have hf_r0 : Fits w (K - off) := by
    have : K - off ≤ w := by omega
    exact this.trans_lt Nat.lt_two_pow_self
  have hp1 : ∃ xa, ExecWithin (B := .standard) w (ram[
      ExtractReg.tIdx ← ExtractReg.rPos / ExtractReg.rK;
      ExtractReg.tOff ← ExtractReg.rPos % ExtractReg.rK;
      ExtractReg.tR0 ← ExtractReg.rK - ExtractReg.tOff;
      ExtractReg.tW0 ← #0; ExtractReg.tW1 ← #0 ]) x xa 5 ∧
      (∀ r : Fin 14, r.val < 6 → xa.regs r = x.regs r) ∧
      xa.regs ExtractReg.tIdx = idx ∧ xa.regs ExtractReg.tOff = off ∧
      xa.regs ExtractReg.tR0 = K - off ∧ xa.regs ExtractReg.tW0 = 0 ∧
      xa.regs ExtractReg.tW1 = 0 ∧ xa.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hK_reg, hf0, hf_idx, hf_off, hf_r0]
    refine ⟨fun r hr ↦ ?_, by wram_simp [pos, idx], by wram_simp [pos, off],
      by wram_simp [pos, off], by wram_simp, by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨xa, he1, ha_fr, ha_idx, ha_off, ha_r0, ha_w0, ha_w1, ha_mem⟩ := hp1
  have ha_arr : xa.regs ExtractReg.rArr = arr := ha_fr _ (by decide)
  have ha_nw : xa.regs ExtractReg.rNumW = numW := (ha_fr _ (by decide)).trans hnumW
  have hp2 : ∃ xb, ExecWithin w
      (.branch (.lt ExtractReg.tIdx ExtractReg.rNumW)
        (ram[ ExtractReg.t0 ← ExtractReg.rArr + ExtractReg.tIdx;
              ExtractReg.tW0 ← *ExtractReg.t0 ])
        (ram[ ExtractReg.t0 ← #0 ])) xa xb 4 ∧
      (∀ r : Fin 14, r.val < 6 → xb.regs r = x.regs r) ∧
      xb.regs ExtractReg.tIdx = idx ∧ xb.regs ExtractReg.tOff = off ∧
      xb.regs ExtractReg.tR0 = K - off ∧
      xb.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
      xb.regs ExtractReg.tW1 = 0 ∧ xb.mem = x.mem := by
    clear he1
    by_cases hlt : idx < numW
    · have hc : (Cond.lt ExtractReg.tIdx ExtractReg.rNumW).Holds xa := by
        simp only [Cond.holds_lt, ha_idx, ha_nw]; exact hlt
      have hread : x.mem (arr + idx) = (packString b K S).getD idx 0 := by
        have hlt' : idx < (packString b K S).length := by rw [length_packString]; exact hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
        exact hArr.get idx hlt'
      have hb : ∃ xb, ExecWithin (B := .standard) w (ram[
          ExtractReg.t0 ← ExtractReg.rArr + ExtractReg.tIdx;
          ExtractReg.tW0 ← *ExtractReg.t0 ]) xa xb 2 ∧
          (∀ r : Fin 14, r.val < 6 → xb.regs r = x.regs r) ∧
          xb.regs ExtractReg.tIdx = idx ∧ xb.regs ExtractReg.tOff = off ∧
          xb.regs ExtractReg.tR0 = K - off ∧
          xb.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
          xb.regs ExtractReg.tW1 = 0 ∧ xb.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [ha_arr, ha_idx, ha_mem, hread, hf_arr.of_le (by omega : arr + idx ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp [ha_idx], by wram_simp [ha_off], by wram_simp [ha_r0],
          by wram_simp, by wram_simp [ha_w1], ha_mem⟩
        have h := ha_fr r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨xb, heb, rest⟩ := hb
      exact ⟨xb, (ExecWithin.branch_pos hc heb).mono (by omega), rest⟩
    · have hnc : ¬ (Cond.lt ExtractReg.tIdx ExtractReg.rNumW).Holds xa := by
        simp only [Cond.holds_lt, ha_idx, ha_nw]; exact hlt
      have hget0 : (packString b K S).getD idx 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_packString]; omega),
          Option.getD_none]
      have hnoop : ExecWithin (B := .standard) w (ram[ ExtractReg.t0 ← #0 ]) xa
          (xa.set ExtractReg.t0 0) 1 := (Exec.const hf0).within
      refine ⟨xa.set ExtractReg.t0 0, (ExecWithin.branch_neg hnc hnoop).mono (by omega),
        fun r hr ↦ by
          simp only [Data.set_regs, Function.update_of_ne (show r ≠ ExtractReg.t0 by
            rintro rfl; simp only [ExtractReg.t0] at hr; omega)]
          exact ha_fr r hr,
        by simp +decide [ha_idx], by simp +decide [ha_off], by simp +decide [ha_r0],
        by rw [hget0]; simp +decide [ha_w0], by simp +decide [ha_w1], ha_mem⟩
  obtain ⟨xb, he2, hb_fr, hb_idx, hb_off, hb_r0, hb_w0, hb_w1, hb_mem⟩ := hp2
  have hb_arr : xb.regs ExtractReg.rArr = arr := hb_fr _ (by decide)
  have hb_nw : xb.regs ExtractReg.rNumW = numW := (hb_fr _ (by decide)).trans hnumW
  have hp3 : ∃ xc, ExecWithin (B := .standard) w (ram[
      ExtractReg.t0 ← #1; ExtractReg.t0 ← ExtractReg.tIdx + ExtractReg.t0 ]) xb xc 2 ∧
      (∀ r : Fin 14, r.val < 6 → xc.regs r = x.regs r) ∧
      xc.regs ExtractReg.tIdx = idx ∧ xc.regs ExtractReg.tOff = off ∧
      xc.regs ExtractReg.tR0 = K - off ∧
      xc.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
      xc.regs ExtractReg.tW1 = 0 ∧ xc.regs ExtractReg.t0 = idx + 1 ∧ xc.mem = x.mem := by
    clear he1 he2
    refine WP.exists_execWithin ?_
    wram_exec [hb_idx, hf1, hf_idx1]
    refine ⟨fun r hr ↦ ?_, by wram_simp [hb_idx], by wram_simp [hb_off], by wram_simp [hb_r0],
      by wram_simp [hb_w0], by wram_simp [hb_w1], by wram_simp, hb_mem⟩
    have h := hb_fr r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨xc, he3, hc_fr, hc_idx, hc_off, hc_r0, hc_w0, hc_w1, hc_t0, hc_mem⟩ := hp3
  have hc_arr : xc.regs ExtractReg.rArr = arr := hc_fr _ (by decide)
  have hc_nw : xc.regs ExtractReg.rNumW = numW := (hc_fr _ (by decide)).trans hnumW
  have hp4 : ∃ x₁, ExecWithin w
      (.branch (.lt ExtractReg.t0 ExtractReg.rNumW)
        (ram[ ExtractReg.t0 ← ExtractReg.rArr + ExtractReg.t0;
              ExtractReg.tW1 ← *ExtractReg.t0 ])
        (ram[ ExtractReg.t0 ← #0 ])) xc x₁ 4 ∧
      (∀ r : Fin 14, r.val < 6 → x₁.regs r = x.regs r) ∧
      x₁.regs ExtractReg.tIdx = idx ∧ x₁.regs ExtractReg.tOff = off ∧
      x₁.regs ExtractReg.tR0 = K - off ∧
      x₁.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
      x₁.regs ExtractReg.tW1 = (packString b K S).getD (idx + 1) 0 ∧ x₁.mem = x.mem := by
    clear he1 he2 he3
    by_cases hlt : idx + 1 < numW
    · have hc : (Cond.lt ExtractReg.t0 ExtractReg.rNumW).Holds xc := by
        simp only [Cond.holds_lt, hc_t0, hc_nw]; exact hlt
      have hread : x.mem (arr + (idx + 1)) = (packString b K S).getD (idx + 1) 0 := by
        have hlt' : idx + 1 < (packString b K S).length := by rw [length_packString]; exact hlt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
        exact hArr.get (idx + 1) hlt'
      have hb : ∃ x₁, ExecWithin (B := .standard) w (ram[
          ExtractReg.t0 ← ExtractReg.rArr + ExtractReg.t0;
          ExtractReg.tW1 ← *ExtractReg.t0 ]) xc x₁ 2 ∧
          (∀ r : Fin 14, r.val < 6 → x₁.regs r = x.regs r) ∧
          x₁.regs ExtractReg.tIdx = idx ∧ x₁.regs ExtractReg.tOff = off ∧
          x₁.regs ExtractReg.tR0 = K - off ∧
          x₁.regs ExtractReg.tW0 = (packString b K S).getD idx 0 ∧
          x₁.regs ExtractReg.tW1 = (packString b K S).getD (idx + 1) 0 ∧ x₁.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hc_arr, hc_t0, hc_mem, hread, hf_arr.of_le (by omega : arr + (idx + 1) ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hc_idx], by wram_simp [hc_off], by wram_simp [hc_r0],
          by wram_simp [hc_w0], by wram_simp, hc_mem⟩
        have h := hc_fr r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨x₁, heb, rest⟩ := hb
      exact ⟨x₁, (ExecWithin.branch_pos hc heb).mono (by omega), rest⟩
    · have hnc : ¬ (Cond.lt ExtractReg.t0 ExtractReg.rNumW).Holds xc := by
        simp only [Cond.holds_lt, hc_t0, hc_nw]; exact hlt
      have hget0 : (packString b K S).getD (idx + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [length_packString]; omega),
          Option.getD_none]
      have hnoop : ExecWithin (B := .standard) w (ram[ ExtractReg.t0 ← #0 ]) xc
          (xc.set ExtractReg.t0 0) 1 := (Exec.const hf0).within
      refine ⟨xc.set ExtractReg.t0 0, (ExecWithin.branch_neg hnc hnoop).mono (by omega),
        fun r hr ↦ by
          simp only [Data.set_regs, Function.update_of_ne (show r ≠ ExtractReg.t0 by
            rintro rfl; simp only [ExtractReg.t0] at hr; omega)]
          exact hc_fr r hr,
        by simp +decide [hc_idx], by simp +decide [hc_off], by simp +decide [hc_r0],
        by simp +decide [hc_w0], by rw [hget0]; simp +decide [hc_w1], hc_mem⟩
  obtain ⟨x₁, he4, rest⟩ := hp4
  exact ⟨x₁, (he1.seq (he2.seq (he3.seq he4))).mono (by omega), rest⟩

private theorem extractCombineCode_exec {w b K m pos : ℕ} {S : List ℕ} (x₁ : Data 14)
    (hK : 0 < K) (hb : 0 < b) (hKb : K * b ≤ w) (hm : m ≤ K) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hK_reg : x₁.regs ExtractReg.rK = K)
    (hB_reg : x₁.regs ExtractReg.rB = b)
    (hM_reg : x₁.regs ExtractReg.rM = m)
    (hoff_reg : x₁.regs ExtractReg.tOff = pos % K)
    (hr0_reg : x₁.regs ExtractReg.tR0 = K - pos % K)
    (hW0_reg : x₁.regs ExtractReg.tW0 = (packString b K S).getD (pos / K) 0)
    (hW1_reg : x₁.regs ExtractReg.tW1 = (packString b K S).getD (pos / K + 1) 0) :
    ∃ y, ExecWithin w extractCombineCode x₁ y 22 ∧
      (∀ r : Fin 14, r.val < 6 → y.regs r = x₁.regs r) ∧
      y.regs ExtractReg.rOut = packChunk b S pos m ∧
      y.mem = x₁.mem := by
  set idx := pos / K
  set off := pos % K
  set r0 := K - off
  set W0 := (packString b K S).getD idx 0
  set W1 := (packString b K S).getD (idx + 1) 0
  have hw_pos : 0 < w := by
    have : 1 ≤ K * b := Nat.mul_pos hK hb; omega
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fits_one (by omega)
  have hoff_lt : off < K := Nat.mod_lt pos hK
  have hW0_lt : W0 < 2 ^ (K * b) := by
    change (packString b K S).getD idx 0 < 2 ^ (K * b)
    rw [getD_packString hK idx]
    exact packChunk_lt hS _ K
  have hW0_fit : Fits w W0 :=
    hW0_lt.trans_le (Nat.pow_le_pow_right (by decide) hKb)
  have hext := extract_packString hK hm hS pos
  dsimp only at hext
  have h0 : ExecWithin (B := .standard) w (ram[ ExtractReg.t0 ← #0 ]) x₁
      (x₁.set ExtractReg.t0 0) 1 := (Exec.const hf0).within
  set xa := x₁.set ExtractReg.t0 0
  have ha_low : ∀ r : Fin 14, r.val < 6 → xa.regs r = x₁.regs r := fun r hr ↦ by
    simp only [xa, Data.set_regs, Function.update_of_ne (show r ≠ ExtractReg.t0 by
      rintro rfl; simp only [ExtractReg.t0] at hr; omega)]
  have ha_K : xa.regs ExtractReg.rK = K := (ha_low _ (by decide)).trans hK_reg
  have ha_B : xa.regs ExtractReg.rB = b := (ha_low _ (by decide)).trans hB_reg
  have ha_M : xa.regs ExtractReg.rM = m := (ha_low _ (by decide)).trans hM_reg
  have ha_off : xa.regs ExtractReg.tOff = off := by simp +decide [xa, hoff_reg]
  have ha_r0 : xa.regs ExtractReg.tR0 = r0 := by simp +decide [xa, hr0_reg]
  have ha_W0 : xa.regs ExtractReg.tW0 = W0 := by simp +decide [xa, hW0_reg]
  have ha_W1 : xa.regs ExtractReg.tW1 = W1 := by simp +decide [xa, hW1_reg]
  have ha_t0 : xa.regs ExtractReg.t0 = 0 := by simp +decide [xa]
  by_cases hoff0 : off = 0
  · have hc0 : (Cond.eq ExtractReg.tOff ExtractReg.t0).Holds xa := by
      simp only [Cond.holds_eq, ha_off, ha_t0, hoff0]
    have hpos_mod0 : pos % K = 0 := hoff0
    have hext' : packChunk b S pos m = W0 % 2 ^ (m * b) := by
      rw [hext]
      simp only [W0, idx, hpos_mod0, Nat.sub_zero, hm, ↓reduceIte, Nat.zero_mul, pow_zero,
        Nat.div_one]
    by_cases hmK : m = K
    · have hcK : (Cond.eq ExtractReg.rM ExtractReg.rK).Holds xa := by
        simp only [Cond.holds_eq, ha_M, ha_K, hmK]
      have hres : packChunk b S pos m = W0 := by
        rw [hext', hmK, Nat.mod_eq_of_lt hW0_lt]
      have hb : ∃ y, ExecWithin (B := .standard) w
          (ram[ ExtractReg.rOut ← ExtractReg.tW0 ]) xa y 1 ∧
          (∀ r : Fin 14, r.val < 6 → y.regs r = x₁.regs r) ∧
          y.regs ExtractReg.rOut = packChunk b S pos m ∧ y.mem = x₁.mem := by
        clear h0
        refine WP.exists_execWithin ?_
        wram_exec [ha_W0, hW0_fit]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hres], rfl⟩
        have h := ha_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨y, heb, rest⟩ := hb
      exact ⟨y, (h0.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_pos hcK heb))).mono
        (by omega), rest⟩
    · have hncK : ¬ (Cond.eq ExtractReg.rM ExtractReg.rK).Holds xa := by
        simp only [Cond.holds_eq, ha_M, ha_K]; exact hmK
      have hmb_lt : m * b < w := by
        have hltK : m < K := by omega
        have : m * b < K * b := Nat.mul_lt_mul_of_pos_right hltK hb
        omega
      have hf_mb : Fits w (m * b) := hmb_lt.trans Nat.lt_two_pow_self
      have hf_pow : Fits w (1 <<< (m * b)) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hmb_lt
      have hf_mod : Fits w (W0 % (1 <<< (m * b))) :=
        hf_pow.of_le (le_of_lt (Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, Nat.one_mul]; positivity)))
      have hb : ∃ y, ExecWithin (B := .standard) w (ram[
          ExtractReg.t0 ← ExtractReg.rM * ExtractReg.rB; ExtractReg.t1 ← #1;
          ExtractReg.t1 ← ExtractReg.t1 <<< ExtractReg.t0;
          ExtractReg.rOut ← ExtractReg.tW0 % ExtractReg.t1 ]) xa y 4 ∧
          (∀ r : Fin 14, r.val < 6 → y.regs r = x₁.regs r) ∧
          y.regs ExtractReg.rOut = packChunk b S pos m ∧ y.mem = x₁.mem := by
        clear h0
        refine WP.exists_execWithin ?_
        wram_exec [ha_M, ha_B, ha_W0, hf1, hf_mb, hf_pow, hf_mod]
        refine ⟨fun r hr ↦ ?_, ?_, rfl⟩
        · have h := ha_low r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
        · wram_simp [hext', Nat.shiftLeft_eq, Nat.one_mul]
      obtain ⟨y, heb, rest⟩ := hb
      exact ⟨y, (h0.seq (ExecWithin.branch_pos hc0 (ExecWithin.branch_neg hncK heb))).mono
        (by omega), rest⟩
  · have hnc0 : ¬ (Cond.eq ExtractReg.tOff ExtractReg.t0).Holds xa := by
      simp only [Cond.holds_eq, ha_off, ha_t0]; exact hoff0
    have hoffb_lt : off * b < w := by
      have : off * b < K * b := Nat.mul_lt_mul_of_pos_right hoff_lt hb
      omega
    have hf_offb : Fits w (off * b) := hoffb_lt.trans Nat.lt_two_pow_self
    have hf_lo : Fits w (W0 >>> (off * b)) := by
      rw [Nat.shiftRight_eq_div_pow]
      exact hW0_fit.of_le (Nat.div_le_self _ _)
    have hshift : ∃ xb, ExecWithin (B := .standard) w (ram[
        ExtractReg.t0 ← ExtractReg.tOff * ExtractReg.rB;
        ExtractReg.t0 ← ExtractReg.tW0 >>> ExtractReg.t0 ]) xa xb 2 ∧
        (∀ r : Fin 14, r.val < 6 → xb.regs r = x₁.regs r) ∧
        xb.regs ExtractReg.tR0 = r0 ∧ xb.regs ExtractReg.tW1 = W1 ∧
        xb.regs ExtractReg.t0 = W0 / 2 ^ (off * b) ∧ xb.mem = x₁.mem := by
      clear h0
      refine WP.exists_execWithin ?_
      wram_exec [ha_off, ha_B, ha_W0, hf_offb, hf_lo]
      refine ⟨fun r hr ↦ ?_, by wram_simp [ha_r0], by wram_simp [ha_W1],
        by wram_simp [Nat.shiftRight_eq_div_pow], rfl⟩
      have h := ha_low r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    obtain ⟨xb, he_sh, hb_low, hb_r0, hb_W1, hb_t0, hb_mem⟩ := hshift
    have hb_B : xb.regs ExtractReg.rB = b := (hb_low _ (by decide)).trans hB_reg
    have hb_M : xb.regs ExtractReg.rM = m := (hb_low _ (by decide)).trans hM_reg
    by_cases hlt : r0 < m
    · have hcr : (Cond.lt ExtractReg.tR0 ExtractReg.rM).Holds xb := by
        simp only [Cond.holds_lt, hb_r0, hb_M]; exact hlt
      have hr0_lt_K : r0 < K := by omega
      have hmr0_lt_K : m - r0 < K := by omega
      have hr0b_lt : r0 * b < w := (Nat.mul_lt_mul_of_pos_right hr0_lt_K hb).trans_le hKb
      have hmr0b_lt : (m - r0) * b < w := (Nat.mul_lt_mul_of_pos_right hmr0_lt_K hb).trans_le hKb
      have hf_mr0 : Fits w (m - r0) := by
        have : m - r0 < w := by
          have : m - r0 ≤ (m - r0) * b := Nat.le_mul_of_pos_right _ hb
          omega
        exact this.trans Nat.lt_two_pow_self
      have hf_mr0b : Fits w ((m - r0) * b) := hmr0b_lt.trans Nat.lt_two_pow_self
      have hf_r0b : Fits w (r0 * b) := hr0b_lt.trans Nat.lt_two_pow_self
      have hf_pow1 : Fits w (1 <<< ((m - r0) * b)) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hmr0b_lt
      have hhi_lt : W1 % (1 <<< ((m - r0) * b)) < 2 ^ ((m - r0) * b) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_lt _ (by positivity)
      have hf_hi : Fits w (W1 % (1 <<< ((m - r0) * b))) :=
        hhi_lt.trans (Nat.pow_lt_pow_right (by decide) hmr0b_lt)
      have hhi_sh_lt : (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b) < 2 ^ (m * b) := by
        have hpow : 2 ^ ((m - r0) * b) * 2 ^ (r0 * b) = 2 ^ (m * b) := by
          rw [← pow_add, ← Nat.add_mul, show m - r0 + r0 = m by omega]
        rw [← hpow]
        exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
      have hf_hi_sh : Fits w ((W1 % 2 ^ ((m - r0) * b)) <<< (r0 * b)) := by
        rw [Nat.shiftLeft_eq]
        exact hhi_sh_lt.trans_le (Nat.pow_le_pow_right (by decide)
          ((Nat.mul_le_mul_right b hm).trans hKb))
      have hext' : packChunk b S pos m =
          W0 / 2 ^ (off * b) + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b) := by
        rw [hext]
        simp only [idx, off, r0, W0, W1, show ¬ (m ≤ r0) by omega, ↓reduceIte]
      have hf_res : Fits w (W0 / 2 ^ (off * b) + (W1 % 2 ^ ((m - r0) * b)) * 2 ^ (r0 * b)) := by
        rw [← hext']
        exact (packChunk_lt hS pos m).trans_le
          (Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_right b hm).trans hKb))
      have hbr1 : ∃ xc, ExecWithin (B := .standard) w (ram[
          ExtractReg.t1 ← ExtractReg.rM - ExtractReg.tR0;
          ExtractReg.t1 ← ExtractReg.t1 * ExtractReg.rB;
          ExtractReg.rOut ← #1; ExtractReg.rOut ← ExtractReg.rOut <<< ExtractReg.t1;
          ExtractReg.t1 ← ExtractReg.tW1 % ExtractReg.rOut ]) xb xc 5 ∧
          (∀ r : Fin 14, r.val < 6 → xc.regs r = x₁.regs r) ∧
          xc.regs ExtractReg.tR0 = r0 ∧ xc.regs ExtractReg.t0 = W0 / 2 ^ (off * b) ∧
          xc.regs ExtractReg.t1 = W1 % 2 ^ ((m - r0) * b) ∧ xc.mem = x₁.mem := by
        clear h0 he_sh
        refine WP.exists_execWithin ?_
        wram_exec [hb_M, hb_B, hb_r0, hb_W1, hf1, hf_mr0, hf_mr0b, hf_pow1, hf_hi]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hb_r0], by wram_simp [hb_t0],
          by wram_simp [Nat.shiftLeft_eq, Nat.one_mul], hb_mem⟩
        have h := hb_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨xc, he_b1, hc_low, hc_r0, hc_t0, hc_t1, hc_mem⟩ := hbr1
      have hc_B : xc.regs ExtractReg.rB = b := (hc_low _ (by decide)).trans hB_reg
      have hf_res_sh : Fits w (W0 / 2 ^ (off * b) +
          (W1 % 2 ^ ((m - r0) * b)) <<< (r0 * b)) := by
        simpa only [Nat.shiftLeft_eq] using hf_res
      have hbr2 : ∃ y, ExecWithin (B := .standard) w (ram[
          ExtractReg.rOut ← ExtractReg.tR0 * ExtractReg.rB;
          ExtractReg.t1 ← ExtractReg.t1 <<< ExtractReg.rOut;
          ExtractReg.rOut ← ExtractReg.t0 + ExtractReg.t1 ]) xc y 3 ∧
          (∀ r : Fin 14, r.val < 6 → y.regs r = x₁.regs r) ∧
          y.regs ExtractReg.rOut = packChunk b S pos m ∧ y.mem = x₁.mem := by
        clear h0 he_sh he_b1
        refine WP.exists_execWithin ?_
        wram_exec [hc_r0, hc_B, hc_t0, hc_t1, hf_r0b, hf_hi_sh, hf_res_sh]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hext', Nat.shiftLeft_eq], hc_mem⟩
        have h := hc_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨y, he_b2, rest⟩ := hbr2
      exact ⟨y, (h0.seq (ExecWithin.branch_neg hnc0 (he_sh.seq
        (ExecWithin.branch_pos hcr (he_b1.seq he_b2))))).mono (by omega), rest⟩
    · have hncr : ¬ (Cond.lt ExtractReg.tR0 ExtractReg.rM).Holds xb := by
        simp only [Cond.holds_lt, hb_r0, hb_M]; exact hlt
      have hm_lt_K : m < K := by omega
      have hmb_lt : m * b < w := (Nat.mul_lt_mul_of_pos_right hm_lt_K hb).trans_le hKb
      have hf_mb : Fits w (m * b) := hmb_lt.trans Nat.lt_two_pow_self
      have hf_pow : Fits w (1 <<< (m * b)) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.pow_lt_pow_right (by decide) hmb_lt
      have hf_mod : Fits w ((W0 / 2 ^ (off * b)) % (1 <<< (m * b))) :=
        hf_pow.of_le (le_of_lt (Nat.mod_lt _ (by rw [Nat.shiftLeft_eq, Nat.one_mul]; positivity)))
      have hext' : packChunk b S pos m = (W0 / 2 ^ (off * b)) % 2 ^ (m * b) := by
        rw [hext]
        simp only [idx, off, r0, W0, show m ≤ r0 by omega, ↓reduceIte]
      have hbr : ∃ y, ExecWithin (B := .standard) w (ram[
          ExtractReg.t1 ← ExtractReg.rM * ExtractReg.rB;
          ExtractReg.rOut ← #1; ExtractReg.rOut ← ExtractReg.rOut <<< ExtractReg.t1;
          ExtractReg.rOut ← ExtractReg.t0 % ExtractReg.rOut ]) xb y 4 ∧
          (∀ r : Fin 14, r.val < 6 → y.regs r = x₁.regs r) ∧
          y.regs ExtractReg.rOut = packChunk b S pos m ∧ y.mem = x₁.mem := by
        clear h0 he_sh
        refine WP.exists_execWithin ?_
        wram_exec [hb_M, hb_B, hb_t0, hf1, hf_mb, hf_pow, hf_mod]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hext', Nat.shiftLeft_eq, Nat.one_mul], hb_mem⟩
        have h := hb_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨y, he_b, rest⟩ := hbr
      exact ⟨y, (h0.seq (ExecWithin.branch_neg hnc0 (he_sh.seq
        (ExecWithin.branch_neg hncr he_b)))).mono (by omega), rest⟩

/-- `extractPackedCode` extracts `packChunk b S pos m` (`m ≤ K`) from `packString b K S` in at
most `40` Word-RAM instructions without modifying memory, preserving input registers `0..5`. -/
theorem extractPackedCode_exec {w b K m : ℕ} {S : List ℕ} (x : Data 14)
    (hK : 0 < K) (hb : 0 < b) (hKb : K * b ≤ w) (hm : m ≤ K) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hnumW : x.regs ExtractReg.rNumW = (S.length + K - 1) / K)
    (hK_reg : x.regs ExtractReg.rK = K)
    (hB_reg : x.regs ExtractReg.rB = b)
    (hM_reg : x.regs ExtractReg.rM = m)
    (hArr : Block.HoldsList (x.regs ExtractReg.rArr) (packString b K S) x.mem)
    (hf_arr : Fits w (x.regs ExtractReg.rArr + (S.length + K - 1) / K))
    (hf_pos : Fits w (x.regs ExtractReg.rPos + 1)) :
    ∃ y, ExecWithin w extractPackedCode x y 40 ∧
      y.regs ExtractReg.rOut = packChunk b S (x.regs ExtractReg.rPos) m ∧
      y.mem = x.mem ∧
      ∀ r : Fin 14, r.val < 6 → y.regs r = x.regs r := by
  obtain ⟨x₁, he1, h1_fr, _, h1_off, h1_r0, h1_W0, h1_W1, h1_mem⟩ :=
    extractLoadWordsCode_exec x hb hKb hnumW hK_reg hArr hf_arr hf_pos
  obtain ⟨y, he2, h2_fr, hy_out, hy_mem⟩ :=
    extractCombineCode_exec x₁ hK hb hKb hm hS
      ((h1_fr _ (by decide)).trans hK_reg)
      ((h1_fr _ (by decide)).trans hB_reg)
      ((h1_fr _ (by decide)).trans hM_reg)
      h1_off h1_r0 h1_W0 h1_W1
  exact ⟨y, (he1.seq he2).mono (by omega), hy_out, hy_mem.trans h1_mem,
    fun r hr ↦ (h2_fr r hr).trans (h1_fr r hr)⟩

/-! ## `O(|S|)` string unpacking (`unpackStringCode`) -/

namespace UnpackReg

/-- Input: base address of `packString b K S`. -/
abbrev rArr : Fin 18 := 0
/-- Input: word count `(n + K - 1) / K`. -/
abbrev rNumW : Fin 18 := 1
/-- Input: letters per word `K`. -/
abbrev rK : Fin 18 := 2
/-- Input: bits per letter `b`. -/
abbrev rB : Fin 18 := 3
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 18 := 4
/-- Input: output unpacked array base address `[rOut, rOut + n)`. -/
abbrev rOut : Fin 18 := 5
private abbrev rPos : Fin 18 := 6
private abbrev rM : Fin 18 := 7
private abbrev rCh : Fin 18 := 8
private abbrev t0 : Fin 18 := 9
private abbrev t1 : Fin 18 := 10
private abbrev t2 : Fin 18 := 11
private abbrev t3 : Fin 18 := 12
private abbrev t4 : Fin 18 := 13
private abbrev t5 : Fin 18 := 14
private abbrev t6 : Fin 18 := 15
private abbrev rOne : Fin 18 := 16
private abbrev tAddr : Fin 18 := 17

end UnpackReg

private def unpackExtMap (r : Fin 14) : Fin 18 :=
  match r.val with
  | 0 => UnpackReg.rArr
  | 1 => UnpackReg.rNumW
  | 2 => UnpackReg.rK
  | 3 => UnpackReg.rB
  | 4 => UnpackReg.rPos
  | 5 => UnpackReg.rM
  | 6 => UnpackReg.rCh
  | 7 => UnpackReg.t0
  | 8 => UnpackReg.t1
  | 9 => UnpackReg.t2
  | 10 => UnpackReg.t3
  | 11 => UnpackReg.t4
  | 12 => UnpackReg.t5
  | _ => UnpackReg.t6

private theorem unpackExtMap_inj : unpackExtMap.Injective := by
  intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

private theorem unpackExtMap_ne_n (j : Fin 14) : unpackExtMap j ≠ UnpackReg.rN := by
  fin_cases j <;> decide
private theorem unpackExtMap_ne_out (j : Fin 14) : unpackExtMap j ≠ UnpackReg.rOut := by
  fin_cases j <;> decide
private theorem unpackExtMap_ne_one (j : Fin 14) : unpackExtMap j ≠ UnpackReg.rOne := by
  fin_cases j <;> decide

private def unpackBody : Code .standard 18 :=
  open UnpackReg in
  .seq (extractPackedCode.rename unpackExtMap)
    (ram[ tAddr ← rOut + rPos; *tAddr ← rCh; rPos ← rPos + rOne ])

/-- Unpacks `packString b K S` into `[rOut, rOut + |S|)` in `O(|S|)` Word-RAM instructions. -/
def unpackStringCode : Code .standard 18 :=
  open UnpackReg in
  .seq (ram[ rPos ← #0; rM ← #1; rOne ← #1 ]) (.loop (.lt rPos rN) unpackBody)

/-- `unpackStringCode` unpacks `packString b K S` into `[rOut, rOut + |S|)` within
`50 * |S| + 10` instructions, preserving outside memory and registers `0..5`. -/
theorem unpackStringCode_exec {w b K : ℕ} {S : List ℕ} (x : Data 18)
    (hK : 0 < K) (hb : 0 < b) (hKb : K * b ≤ w) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hnumW : x.regs UnpackReg.rNumW = (S.length + K - 1) / K)
    (hK_reg : x.regs UnpackReg.rK = K)
    (hB_reg : x.regs UnpackReg.rB = b)
    (hN_reg : x.regs UnpackReg.rN = S.length)
    (hArr : Block.HoldsList (x.regs UnpackReg.rArr) (packString b K S) x.mem)
    (hf_arr : Fits w (x.regs UnpackReg.rArr + (S.length + K - 1) / K))
    (hf_out : Fits w (x.regs UnpackReg.rOut + S.length))
    (hdisj : x.regs UnpackReg.rArr + (S.length + K - 1) / K ≤ x.regs UnpackReg.rOut ∨
             x.regs UnpackReg.rOut + S.length ≤ x.regs UnpackReg.rArr) :
    ∃ y, ExecWithin w unpackStringCode x y (50 * S.length + 10) ∧
      Block.HoldsList (x.regs UnpackReg.rOut) S y.mem ∧
      (∀ a, a < x.regs UnpackReg.rOut ∨ x.regs UnpackReg.rOut + S.length ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 18, r.val < 6 → y.regs r = x.regs r := by
  set arr := x.regs UnpackReg.rArr
  set out := x.regs UnpackReg.rOut
  set n := S.length
  set numW := (n + K - 1) / K
  have hw_pos : 0 < w := by have : 1 ≤ K * b := Nat.mul_pos hK hb; omega
  have hf0 : Fits w 0 := fits_zero w
  have hf1 : Fits w 1 := fits_one (by omega)
  let I (z : Data 18) : Prop :=
    z.regs UnpackReg.rArr = arr ∧ z.regs UnpackReg.rNumW = numW ∧
    z.regs UnpackReg.rK = K ∧ z.regs UnpackReg.rB = b ∧
    z.regs UnpackReg.rN = n ∧ z.regs UnpackReg.rOut = out ∧
    z.regs UnpackReg.rM = 1 ∧ z.regs UnpackReg.rOne = 1 ∧
    z.regs UnpackReg.rPos ≤ n ∧
    (∀ (j : ℕ) (hj : j < n), j < z.regs UnpackReg.rPos → z.mem (out + j) = S[j]'hj) ∧
    (∀ a, a < out ∨ out + n ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 18) : ℕ := 50 * (n - z.regs UnpackReg.rPos)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w
      (ram[ UnpackReg.rPos ← #0; UnpackReg.rM ← #1; UnpackReg.rOne ← #1 ]) x x₀ 3 ∧
      I x₀ ∧ x₀.regs UnpackReg.rPos = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    exact ⟨⟨by wram_simp [arr], by wram_simp [hnumW], by wram_simp [hK_reg], by wram_simp [hB_reg],
      by wram_simp [hN_reg], by wram_simp [out], by wram_simp, by wram_simp, by wram_simp; omega,
      fun _ _ h ↦ by wram_simp at h, fun _ _ ↦ rfl⟩, by wram_simp⟩
  obtain ⟨x₀, he_init, hIx₀, hx₀_p⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt UnpackReg.rPos UnpackReg.rN).Holds z →
      ∃ z' T, ExecWithin w unpackBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨harr, hnw, hKr, hBr, hNr, hout, hMr, hOr, hple, hdone, hmfr⟩ hc
    set pos := z.regs UnpackReg.rPos
    have hplt : pos < n := by simpa only [Cond.holds_lt, hNr] using hc
    have hArr_z : Block.HoldsList arr (packString b K S) z.mem :=
      hArr.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        have hdisj' : arr + (S.length + K - 1) / K ≤ out ∨ out + n ≤ arr := hdisj
        exact hmfr a (by omega)
    obtain ⟨z₁, he1, ⟨h1_ch, h1_mem, h1_fr⟩, h1_rfr⟩ :=
      ExecWithin.rename_post unpackExtMap_inj
        (extractPackedCode_exec (w := w) (b := b) (K := K) (m := 1) (S := S)
          (z.comap unpackExtMap) hK hb hKb (by omega) hS
          (by change z.regs UnpackReg.rNumW = numW; exact hnw)
          (by change z.regs UnpackReg.rK = K; exact hKr)
          (by change z.regs UnpackReg.rB = b; exact hBr)
          (by change z.regs UnpackReg.rM = 1; exact hMr)
          (by change Block.HoldsList (z.regs UnpackReg.rArr) _ z.mem; rwa [harr])
          (by change Fits w (z.regs UnpackReg.rArr + numW); rwa [harr])
          (by change Fits w (z.regs UnpackReg.rPos + 1); exact hf_out.of_le (by omega)))
    change z₁.regs UnpackReg.rCh = packChunk b S (z.regs UnpackReg.rPos) 1 at h1_ch
    change z₁.mem = z.mem at h1_mem
    have hch_eq : z₁.regs UnpackReg.rCh = S[pos]'hplt := by
      rw [h1_ch]
      have hlt : packChunk b S pos 1 < 2 ^ b := by
        simpa only [Nat.one_mul] using packChunk_lt hS pos 1
      have hlg := laneGet_packChunk hS pos 1 0
      simp only [Nat.lt_one_iff, ↓reduceIte, Nat.add_zero, laneGet_eq_div_mod, Nat.zero_mul,
        pow_zero, Nat.div_one, Nat.mod_eq_of_lt hlt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hplt, Option.getD_some] at hlg
      exact hlg
    have h1_arr : z₁.regs UnpackReg.rArr = arr :=
      (show z₁.regs UnpackReg.rArr = z.regs UnpackReg.rArr from h1_fr 0 (by decide)).trans harr
    have h1_nw : z₁.regs UnpackReg.rNumW = numW :=
      (show z₁.regs UnpackReg.rNumW = z.regs UnpackReg.rNumW from h1_fr 1 (by decide)).trans hnw
    have h1_K : z₁.regs UnpackReg.rK = K :=
      (show z₁.regs UnpackReg.rK = z.regs UnpackReg.rK from h1_fr 2 (by decide)).trans hKr
    have h1_B : z₁.regs UnpackReg.rB = b :=
      (show z₁.regs UnpackReg.rB = z.regs UnpackReg.rB from h1_fr 3 (by decide)).trans hBr
    have h1_pos : z₁.regs UnpackReg.rPos = pos :=
      (show z₁.regs UnpackReg.rPos = z.regs UnpackReg.rPos from h1_fr 4 (by decide))
    have h1_M : z₁.regs UnpackReg.rM = 1 :=
      (show z₁.regs UnpackReg.rM = z.regs UnpackReg.rM from h1_fr 5 (by decide)).trans hMr
    have h1_N : z₁.regs UnpackReg.rN = n :=
      (h1_rfr UnpackReg.rN unpackExtMap_ne_n).trans hNr
    have h1_out : z₁.regs UnpackReg.rOut = out :=
      (h1_rfr UnpackReg.rOut unpackExtMap_ne_out).trans hout
    have h1_one : z₁.regs UnpackReg.rOne = 1 :=
      (h1_rfr UnpackReg.rOne unpackExtMap_ne_one).trans hOr
    have hst : ∃ z', ExecWithin (B := .standard) w (ram[
        UnpackReg.tAddr ← UnpackReg.rOut + UnpackReg.rPos;
        *UnpackReg.tAddr ← UnpackReg.rCh;
        UnpackReg.rPos ← UnpackReg.rPos + UnpackReg.rOne ]) z₁ z' 3 ∧
        I z' ∧ z'.regs UnpackReg.rPos = pos + 1 := by
      clear he1 h1_fr h1_rfr hArr_z hArr
      refine WP.exists_execWithin ?_
      wram_exec [h1_out, h1_pos, h1_one, hch_eq, hf_out.of_le (by omega : out + pos ≤ _),
        hf_out.of_le (by omega : pos + 1 ≤ _)]
      refine ⟨⟨by wram_simp [h1_arr], by wram_simp [h1_nw], by wram_simp [h1_K],
        by wram_simp [h1_B], by wram_simp [h1_N], by wram_simp [h1_out], by wram_simp [h1_M],
        by wram_simp [h1_one], by wram_simp; omega, fun j hj hlt ↦ ?_, fun a ha ↦ ?_⟩,
        by wram_simp⟩
      · wram_simp at hlt
        by_cases hjeq : j = pos
        · subst hjeq; wram_simp [hch_eq]
        · wram_simp [Function.update_of_ne (by omega : out + j ≠ out + pos), h1_mem]
          exact hdone j hj (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ out + pos), h1_mem]
        exact hmfr a ha
    obtain ⟨z', he2, hIz', hz'p⟩ := hst
    exact ⟨z', 43, he1.seq he2, hIz', by dsimp only [Φ]; rw [hz'p]; omega⟩
  obtain ⟨y, hloop, ⟨harr, hnw, hKr, hBr, hNr, hout, _, _, hple, hdone, hmfr⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hp_eq : y.regs UnpackReg.rPos = n := by
    simp only [Cond.holds_lt, hNr, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ = 50 * n := by dsimp only [Φ]; rw [hx₀_p]; omega
  refine ⟨y, (he_init.seq hloop).mono (by omega), ?_, hmfr, fun r hr ↦ ?_⟩
  · intro ⟨j, hj⟩
    have hj' : j < n := hj
    change y.mem (out + j) = S[j]'hj'
    exact hdone j hj' (by omega)
  · fin_cases r <;> dsimp only at hr ⊢
    · exact harr
    · exact hnw.trans hnumW.symm
    · exact hKr.trans hK_reg.symm
    · exact hBr.trans hB_reg.symm
    · exact hNr.trans hN_reg.symm
    · exact hout
    all_goals omega

/-! ## Four-Russians DP table builders (`buildRevChunk`, `buildFirstDiff`, `buildFindPat`) -/

namespace RevTblReg

/-- Input: destination table base `[rTbl, rTbl + 2^(τ * b))`. -/
abbrev rTbl : Fin 10 := 0
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 10 := 1
/-- Input: chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 10 := 2
private abbrev rSize : Fin 10 := 3
private abbrev rMask : Fin 10 := 4
private abbrev rHiSh : Fin 10 := 5
private abbrev rX : Fin 10 := 6
private abbrev t0 : Fin 10 := 7
private abbrev t1 : Fin 10 := 8
private abbrev rOne : Fin 10 := 9

end RevTblReg

private def buildRevChunkBody : Code .standard 10 :=
  open RevTblReg in
  .seq (ram[ t0 ← rX >>> rB; t0 ← rTbl + t0; t0 ← *t0; t0 ← t0 >>> rB ])
    (.seq (ram[ t1 ← rX % rMask; t1 ← t1 <<< rHiSh; t0 ← t0 + t1 ])
      (ram[ t1 ← rTbl + rX; *t1 ← t0; rX ← rX + rOne ]))

/-- Builds `revChunkFn b τ` table of size `2^(τ * b)` at `[rTbl, rTbl + 2^(τ * b))` in
`O(2^(τ * b))` Word-RAM instructions. -/
def buildRevChunkCode : Code .standard 10 :=
  open RevTblReg in
  .seq (ram[ rOne ← #1; t0 ← rTau * rB; rSize ← rOne <<< t0; rMask ← rOne <<< rB ])
    (.seq (ram[ t0 ← rTau - rOne; rHiSh ← t0 * rB; t0 ← #0; *rTbl ← t0; rX ← #1 ])
      (.loop (.lt rX rSize) buildRevChunkBody))

/-- `buildRevChunkCode` populates `mem[tbl + x] = revChunkFn b τ x` for all `x < 2^(τ * b)` in
at most `16 * 2^(τ * b) + 14` instructions, preserving outside memory and registers `0..2`. -/
theorem buildRevChunkCode_exec {w b τ : ℕ} (x : Data 10)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hB_reg : x.regs RevTblReg.rB = b)
    (hTau_reg : x.regs RevTblReg.rTau = τ)
    (hf_tbl : Fits w (x.regs RevTblReg.rTbl + 2 ^ (τ * b))) :
    let tbl := x.regs RevTblReg.rTbl
    let sz := 2 ^ (τ * b)
    ∃ y, ExecWithin w buildRevChunkCode x y (16 * sz + 14) ∧
      (∀ k < sz, y.mem (tbl + k) = revChunkFn b τ k) ∧
      (∀ a, a < tbl ∨ tbl + sz ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 10, r.val < 3 → y.regs r = x.regs r := by
  set tbl := x.regs RevTblReg.rTbl
  set sz := 2 ^ (τ * b)
  have hsz_pos : 0 < sz := by positivity
  have htb_lt_w : τ * b < w := by
    have : 2 ^ (τ * b) < 2 ^ w := hf_tbl.of_le (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp this
  have hf0 : Fits w 0 := hf_tbl.of_le (by omega)
  have hf1 : Fits w 1 := hf_tbl.of_le (by omega)
  have hf_tb : Fits w (τ * b) := htb_lt_w.trans Nat.lt_two_pow_self
  have hf_sz : Fits w (1 <<< (τ * b)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hf_tbl.of_le (by omega)
  have hf_mask : Fits w (1 <<< b) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact hf_tbl.of_le (by
      have : 2 ^ b ≤ 2 ^ (τ * b) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left b hτ)
      omega)
  have hf_tm1 : Fits w (τ - 1) := by
    have : τ - 1 < τ * b := by have := Nat.le_mul_of_pos_right τ hb; omega
    exact (this.trans htb_lt_w).trans Nat.lt_two_pow_self
  have hf_hish : Fits w ((τ - 1) * b) := by
    have : (τ - 1) * b ≤ τ * b := Nat.mul_le_mul_right b (Nat.sub_le τ 1)
    exact (this.trans_lt htb_lt_w).trans Nat.lt_two_pow_self
  let I (z : Data 10) : Prop :=
    z.regs RevTblReg.rTbl = tbl ∧ z.regs RevTblReg.rB = b ∧ z.regs RevTblReg.rTau = τ ∧
    z.regs RevTblReg.rSize = sz ∧ z.regs RevTblReg.rMask = 2 ^ b ∧
    z.regs RevTblReg.rHiSh = (τ - 1) * b ∧ z.regs RevTblReg.rOne = 1 ∧
    1 ≤ z.regs RevTblReg.rX ∧ z.regs RevTblReg.rX ≤ sz ∧
    (∀ k < z.regs RevTblReg.rX, z.mem (tbl + k) = revChunkFn b τ k) ∧
    (∀ a, a < tbl ∨ tbl + sz ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 10) : ℕ := 16 * (sz - z.regs RevTblReg.rX)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      RevTblReg.rOne ← #1; RevTblReg.t0 ← RevTblReg.rTau * RevTblReg.rB;
      RevTblReg.rSize ← RevTblReg.rOne <<< RevTblReg.t0;
      RevTblReg.rMask ← RevTblReg.rOne <<< RevTblReg.rB ]) x x₁ 4 ∧
      x₁.regs RevTblReg.rTbl = tbl ∧ x₁.regs RevTblReg.rB = b ∧ x₁.regs RevTblReg.rTau = τ ∧
      x₁.regs RevTblReg.rSize = sz ∧ x₁.regs RevTblReg.rMask = 2 ^ b ∧
      x₁.regs RevTblReg.rOne = 1 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hB_reg, hTau_reg, hf1, hf_tb, hf_sz, hf_mask]
    exact ⟨by wram_simp [tbl], by wram_simp [hB_reg], by wram_simp [hTau_reg],
      by wram_simp [sz, Nat.shiftLeft_eq, Nat.one_mul],
      by wram_simp [Nat.shiftLeft_eq, Nat.one_mul], by wram_simp, rfl⟩
  obtain ⟨x₁, he_i1, h1_t, h1_b, h1_tau, h1_sz, h1_m, h1_o, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      RevTblReg.t0 ← RevTblReg.rTau - RevTblReg.rOne;
      RevTblReg.rHiSh ← RevTblReg.t0 * RevTblReg.rB;
      RevTblReg.t0 ← #0; *RevTblReg.rTbl ← RevTblReg.t0; RevTblReg.rX ← #1 ]) x₁ x₀ 5 ∧
      I x₀ ∧ x₀.regs RevTblReg.rX = 1 := by
    clear he_i1
    refine WP.exists_execWithin ?_
    wram_exec [h1_t, h1_b, h1_tau, h1_o, hf0, hf1, hf_tm1, hf_hish]
    refine ⟨⟨by wram_simp [h1_t], by wram_simp [h1_b], by wram_simp [h1_tau],
      by wram_simp [h1_sz], by wram_simp [h1_m], by wram_simp, by wram_simp [h1_o],
      by wram_simp, by wram_simp; omega, fun k hk ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
    · wram_simp at hk
      have hk0 : k = 0 := by omega
      subst hk0; wram_simp [revChunkFn_zero]
    · wram_simp [Function.update_of_ne (by omega : a ≠ tbl), h1_mem]
  obtain ⟨x₀, he_i2, hIx₀, hx₀_x⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt RevTblReg.rX RevTblReg.rSize).Holds z →
      ∃ z' T, ExecWithin w buildRevChunkBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨ht, hb_r, htau_r, hsz_r, hm_r, hhish_r, ho_r, hxge, hxle, hdone, hmfr⟩ hc
    set xv := z.regs RevTblReg.rX
    have hxlt : xv < sz := by simpa only [Cond.holds_lt, hsz_r] using hc
    have hdiv_lt : xv / 2 ^ b < xv :=
      Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by decide))
    have hrec := revChunkFn_rec (b := b) (τ := τ) (x := xv) hτ
    have hprev_eq : z.mem (tbl + xv / 2 ^ b) = revChunkFn b τ (xv / 2 ^ b) := hdone _ hdiv_lt
    have hlo_lt : revChunkFn b τ (xv / 2 ^ b) / 2 ^ b < sz :=
      (Nat.div_le_self _ _).trans_lt (revChunkFn_lt b τ _)
    have hhi_lt : (xv % 2 ^ b) * 2 ^ ((τ - 1) * b) < sz := by
      have hpow : 2 ^ b * 2 ^ ((τ - 1) * b) = 2 ^ (τ * b) := by
        rw [← pow_add, show b + (τ - 1) * b = (1 + (τ - 1)) * b by ring, Nat.add_sub_of_le hτ]
      rw [show sz = 2 ^ (τ * b) from rfl, ← hpow]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
    have hsum_lt : revChunkFn b τ (xv / 2 ^ b) / 2 ^ b + (xv % 2 ^ b) * 2 ^ ((τ - 1) * b) < sz := by
      rw [← hrec]; exact revChunkFn_lt b τ xv
    have hf_s1a : Fits w (xv >>> b) := by
      rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
    have hf_s1b : Fits w (tbl + (xv >>> b)) := by
      rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
    have hf_s1c : Fits w (z.mem (tbl + (xv >>> b)) >>> b) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hprev_eq]
      exact hf_tbl.of_le (by omega)
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
        RevTblReg.t0 ← RevTblReg.rX >>> RevTblReg.rB;
        RevTblReg.t0 ← RevTblReg.rTbl + RevTblReg.t0;
        RevTblReg.t0 ← *RevTblReg.t0;
        RevTblReg.t0 ← RevTblReg.t0 >>> RevTblReg.rB ]) z z₁ 4 ∧
        (∀ r : Fin 10, r ≠ RevTblReg.t0 → z₁.regs r = z.regs r) ∧
        z₁.regs RevTblReg.t0 = revChunkFn b τ (xv / 2 ^ b) / 2 ^ b ∧ z₁.mem = z.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [ht, hb_r, hf_s1a, hf_s1b, hf_s1c]
      refine ⟨fun r hr ↦ ?_, by wram_simp [xv, Nat.shiftRight_eq_div_pow, hprev_eq], rfl⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | contradiction | wram_simp)
    obtain ⟨z₁, he1, h1_fr, h1_t0, h1_mem⟩ := hs1
    have hf_s2a : Fits w ((xv % 2 ^ b) <<< ((τ - 1) * b)) := by
      rw [Nat.shiftLeft_eq]; exact hf_tbl.of_le (by omega)
    have hf_s2b : Fits w (revChunkFn b τ (xv / 2 ^ b) / 2 ^ b +
        ((xv % 2 ^ b) <<< ((τ - 1) * b))) := by
      rw [Nat.shiftLeft_eq]; exact hf_tbl.of_le (by omega)
    have hs2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
        RevTblReg.t1 ← RevTblReg.rX % RevTblReg.rMask;
        RevTblReg.t1 ← RevTblReg.t1 <<< RevTblReg.rHiSh;
        RevTblReg.t0 ← RevTblReg.t0 + RevTblReg.t1 ]) z₁ z₂ 3 ∧
        (∀ r : Fin 10, r ≠ RevTblReg.t0 → r ≠ RevTblReg.t1 → z₂.regs r = z.regs r) ∧
        z₂.regs RevTblReg.t0 = revChunkFn b τ xv ∧ z₂.mem = z.mem := by
      clear he1
      have h1_x : z₁.regs RevTblReg.rX = xv := h1_fr _ (by decide)
      have h1_m : z₁.regs RevTblReg.rMask = 2 ^ b := (h1_fr _ (by decide)).trans hm_r
      have h1_hs : z₁.regs RevTblReg.rHiSh = (τ - 1) * b := (h1_fr _ (by decide)).trans hhish_r
      refine WP.exists_execWithin ?_
      wram_exec [h1_x, h1_m, h1_hs, h1_t0,
        hf_tbl.of_le (by have := Nat.mod_le xv (2 ^ b); omega : xv % 2 ^ b ≤ _),
        hf_s2a, hf_s2b]
      refine ⟨fun r hr1 hr2 ↦ ?_, by wram_simp [Nat.shiftLeft_eq, ← hrec], h1_mem⟩
      have h := h1_fr r hr1
      fin_cases r <;> (dsimp only at hr1 hr2 ⊢; first | contradiction | wram_simp [h])
    obtain ⟨z₂, he2, h2_fr, h2_t0, h2_mem⟩ := hs2
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        RevTblReg.t1 ← RevTblReg.rTbl + RevTblReg.rX;
        *RevTblReg.t1 ← RevTblReg.t0;
        RevTblReg.rX ← RevTblReg.rX + RevTblReg.rOne ]) z₂ z' 3 ∧
        I z' ∧ z'.regs RevTblReg.rX = xv + 1 := by
      clear he1 he2
      have h2_t : z₂.regs RevTblReg.rTbl = tbl := (h2_fr _ (by decide) (by decide)).trans ht
      have h2_x : z₂.regs RevTblReg.rX = xv := h2_fr _ (by decide) (by decide)
      have h2_o : z₂.regs RevTblReg.rOne = 1 := (h2_fr _ (by decide) (by decide)).trans ho_r
      refine WP.exists_execWithin ?_
      wram_exec [h2_t, h2_x, h2_o, h2_t0, hf_tbl.of_le (by omega : tbl + xv ≤ _),
        hf_tbl.of_le (by omega : xv + 1 ≤ _)]
      refine ⟨⟨by wram_simp [h2_t], by wram_simp [(h2_fr _ (by decide) (by decide)).trans hb_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans htau_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hsz_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hm_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hhish_r],
        by wram_simp [h2_o], by wram_simp, by wram_simp; omega, fun k hk ↦ ?_,
        fun a ha ↦ ?_⟩, by wram_simp⟩
      · wram_simp at hk
        by_cases hkeq : k = xv
        · subst hkeq; wram_simp
        · wram_simp [Function.update_of_ne (by omega : tbl + k ≠ tbl + xv), h2_mem]
          exact hdone k (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ tbl + xv), h2_mem]
        exact hmfr a ha
    obtain ⟨z', he3, hIz', hz'x⟩ := hs3
    exact ⟨z', 10, he1.seq (he2.seq he3), hIz', by dsimp only [Φ]; rw [hz'x]; omega⟩
  obtain ⟨y, hloop, ⟨ht, hb_r, htau_r, hsz_r, _, _, _, _, hxle, hdone, hmfr⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hxeq : y.regs RevTblReg.rX = sz := by
    simp only [Cond.holds_lt, hsz_r, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ ≤ 16 * sz := by dsimp only [Φ]; rw [hx₀_x]; omega
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    fun k hk ↦ hdone k (by omega), hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢
  · exact ht
  · exact hb_r.trans hB_reg.symm
  · exact htau_r.trans hTau_reg.symm
  all_goals omega

namespace FdTblReg

/-- Input: destination table base `[rTbl, rTbl + 2^(τ * b))`. -/
abbrev rTbl : Fin 10 := 0
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 10 := 1
/-- Input: chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 10 := 2
private abbrev rSize : Fin 10 := 3
private abbrev rMask : Fin 10 := 4
private abbrev rX : Fin 10 := 5
private abbrev t0 : Fin 10 := 6
private abbrev t1 : Fin 10 := 7
private abbrev rOne : Fin 10 := 8
private abbrev rZero : Fin 10 := 9

end FdTblReg

private def buildFirstDiffBody : Code .standard 10 :=
  open FdTblReg in
  .seq (ram[ t0 ← rX % rMask ])
    (.seq (.branch (.eq t0 rZero)
        (ram[ t0 ← rX >>> rB; t0 ← rTbl + t0; t0 ← *t0; t0 ← t0 + rOne ])
        (ram[ t0 ← #0 ]))
      (ram[ t1 ← rTbl + rX; *t1 ← t0; rX ← rX + rOne ]))

/-- Builds `firstDiffFn b τ` table of size `2^(τ * b)` at `[rTbl, rTbl + 2^(τ * b))` in
`O(2^(τ * b))` Word-RAM instructions. -/
def buildFirstDiffCode : Code .standard 10 :=
  open FdTblReg in
  .seq (ram[ rZero ← #0; rOne ← #1; t0 ← rTau * rB; rSize ← rOne <<< t0; rMask ← rOne <<< rB ])
    (.seq (ram[ *rTbl ← rTau; rX ← #1 ])
      (.loop (.lt rX rSize) buildFirstDiffBody))

/-- `buildFirstDiffCode` populates `mem[tbl + x] = firstDiffFn b τ x` for all `x < 2^(τ * b)` in
at most `16 * 2^(τ * b) + 14` instructions, preserving outside memory and registers `0..2`. -/
theorem buildFirstDiffCode_exec {w b τ : ℕ} (x : Data 10)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hB_reg : x.regs FdTblReg.rB = b)
    (hTau_reg : x.regs FdTblReg.rTau = τ)
    (hf_tbl : Fits w (x.regs FdTblReg.rTbl + 2 ^ (τ * b))) :
    let tbl := x.regs FdTblReg.rTbl
    let sz := 2 ^ (τ * b)
    ∃ y, ExecWithin w buildFirstDiffCode x y (16 * sz + 14) ∧
      (∀ k < sz, y.mem (tbl + k) = firstDiffFn b τ k) ∧
      (∀ a, a < tbl ∨ tbl + sz ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 10, r.val < 3 → y.regs r = x.regs r := by
  set tbl := x.regs FdTblReg.rTbl
  set sz := 2 ^ (τ * b)
  have hsz_pos : 0 < sz := by positivity
  have htb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_tbl.of_le (by omega))
  have hf0 : Fits w 0 := hf_tbl.of_le (by omega)
  have hf1 : Fits w 1 := hf_tbl.of_le (by omega)
  have hf_tb : Fits w (τ * b) := htb_lt_w.trans Nat.lt_two_pow_self
  have hf_sz : Fits w (1 <<< (τ * b)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hf_tbl.of_le (by omega)
  have hf_mask : Fits w (1 <<< b) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact hf_tbl.of_le (by
      have : 2 ^ b ≤ 2 ^ (τ * b) := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left b hτ)
      omega)
  let I (z : Data 10) : Prop :=
    z.regs FdTblReg.rTbl = tbl ∧ z.regs FdTblReg.rB = b ∧ z.regs FdTblReg.rTau = τ ∧
    z.regs FdTblReg.rSize = sz ∧ z.regs FdTblReg.rMask = 2 ^ b ∧
    z.regs FdTblReg.rOne = 1 ∧ z.regs FdTblReg.rZero = 0 ∧
    1 ≤ z.regs FdTblReg.rX ∧ z.regs FdTblReg.rX ≤ sz ∧
    (∀ k < z.regs FdTblReg.rX, z.mem (tbl + k) = firstDiffFn b τ k) ∧
    (∀ a, a < tbl ∨ tbl + sz ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 10) : ℕ := 16 * (sz - z.regs FdTblReg.rX)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      FdTblReg.rZero ← #0; FdTblReg.rOne ← #1;
      FdTblReg.t0 ← FdTblReg.rTau * FdTblReg.rB;
      FdTblReg.rSize ← FdTblReg.rOne <<< FdTblReg.t0;
      FdTblReg.rMask ← FdTblReg.rOne <<< FdTblReg.rB ]) x x₁ 5 ∧
      x₁.regs FdTblReg.rTbl = tbl ∧ x₁.regs FdTblReg.rB = b ∧ x₁.regs FdTblReg.rTau = τ ∧
      x₁.regs FdTblReg.rSize = sz ∧ x₁.regs FdTblReg.rMask = 2 ^ b ∧
      x₁.regs FdTblReg.rOne = 1 ∧ x₁.regs FdTblReg.rZero = 0 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hB_reg, hTau_reg, hf0, hf1, hf_tb, hf_sz, hf_mask]
    exact ⟨by wram_simp [tbl], by wram_simp [hB_reg], by wram_simp [hTau_reg],
      by wram_simp [sz, Nat.shiftLeft_eq, Nat.one_mul],
      by wram_simp [Nat.shiftLeft_eq, Nat.one_mul], by wram_simp,
      by wram_simp, rfl⟩
  obtain ⟨x₁, he_i1, h1_t, h1_b, h1_tau, h1_sz, h1_m, h1_o, h1_z, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      *FdTblReg.rTbl ← FdTblReg.rTau; FdTblReg.rX ← #1 ]) x₁ x₀ 2 ∧
      I x₀ ∧ x₀.regs FdTblReg.rX = 1 := by
    clear he_i1
    refine WP.exists_execWithin ?_
    wram_exec [h1_t, h1_tau, hf1]
    refine ⟨⟨by wram_simp [h1_t], by wram_simp [h1_b], by wram_simp [h1_tau],
      by wram_simp [h1_sz], by wram_simp [h1_m], by wram_simp [h1_o], by wram_simp [h1_z],
      by wram_simp, by wram_simp; omega, fun k hk ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
    · wram_simp at hk
      have hk0 : k = 0 := by omega
      subst hk0
      wram_simp [firstDiffFn_zero]
    · wram_simp [Function.update_of_ne (by omega : a ≠ tbl), h1_mem]
  obtain ⟨x₀, he_i2, hIx₀, hx₀_x⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt FdTblReg.rX FdTblReg.rSize).Holds z →
      ∃ z' T, ExecWithin w buildFirstDiffBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨ht, hb_r, htau_r, hsz_r, hm_r, ho_r, hz_r, hxge, hxle, hdone, hmfr⟩ hc
    set xv := z.regs FdTblReg.rX
    have hxlt : xv < sz := by simpa only [Cond.holds_lt, hsz_r] using hc
    have hrec := firstDiffFn_rec (b := b) (τ := τ) (x := xv) hτ (by omega) hxlt
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w
        (ram[ FdTblReg.t0 ← FdTblReg.rX % FdTblReg.rMask ]) z z₁ 1 ∧
        (∀ r : Fin 10, r ≠ FdTblReg.t0 → z₁.regs r = z.regs r) ∧
        z₁.regs FdTblReg.t0 = xv % 2 ^ b ∧ z₁.mem = z.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [hm_r, hf_tbl.of_le (by have := Nat.mod_le xv (2 ^ b); omega : xv % 2 ^ b ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [xv], rfl⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | contradiction | wram_simp)
    obtain ⟨z₁, he1, h1_fr, h1_t0, h1_mem⟩ := hs1
    have h1_z : z₁.regs FdTblReg.rZero = 0 := (h1_fr _ (by decide)).trans hz_r
    have hs2 : ∃ z₂, ExecWithin w
        (.branch (.eq FdTblReg.t0 FdTblReg.rZero)
          (ram[ FdTblReg.t0 ← FdTblReg.rX >>> FdTblReg.rB;
                FdTblReg.t0 ← FdTblReg.rTbl + FdTblReg.t0;
                FdTblReg.t0 ← *FdTblReg.t0; FdTblReg.t0 ← FdTblReg.t0 + FdTblReg.rOne ])
          (ram[ FdTblReg.t0 ← #0 ])) z₁ z₂ 6 ∧
        (∀ r : Fin 10, r ≠ FdTblReg.t0 → z₂.regs r = z.regs r) ∧
        z₂.regs FdTblReg.t0 = firstDiffFn b τ xv ∧ z₂.mem = z.mem := by
      clear he1
      by_cases hmod0 : xv % 2 ^ b = 0
      · have hce : (Cond.eq FdTblReg.t0 FdTblReg.rZero).Holds z₁ := by
          simp only [Cond.holds_eq, h1_t0, h1_z, hmod0]
        have hdiv_lt : xv / 2 ^ b < xv :=
          Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by decide))
        have hprev : z.mem (tbl + xv / 2 ^ b) = firstDiffFn b τ (xv / 2 ^ b) := hdone _ hdiv_lt
        have hval : firstDiffFn b τ xv = firstDiffFn b τ (xv / 2 ^ b) + 1 := by
          rw [hrec]; simp only [hmod0, ne_eq, not_true_eq_false, ↓reduceIte]; omega
        have hval_le : firstDiffFn b τ xv ≤ τ := firstDiffFn_le b τ xv
        have hτ_le_sz : τ ≤ sz :=
          (Nat.le_mul_of_pos_right τ hb).trans (Nat.le_of_lt Nat.lt_two_pow_self)
        have h1_t : z₁.regs FdTblReg.rTbl = tbl := (h1_fr _ (by decide)).trans ht
        have h1_x : z₁.regs FdTblReg.rX = xv := h1_fr _ (by decide)
        have h1_b : z₁.regs FdTblReg.rB = b := (h1_fr _ (by decide)).trans hb_r
        have h1_o : z₁.regs FdTblReg.rOne = 1 := (h1_fr _ (by decide)).trans ho_r
        have hf_fd1 : Fits w (xv >>> b) := by
          rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
        have hf_fd2 : Fits w (tbl + (xv >>> b)) := by
          rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
        have hf_fd3 : Fits w (z.mem (tbl + (xv >>> b)) + 1) := by
          rw [Nat.shiftRight_eq_div_pow, hprev]; exact hf_tbl.of_le (by omega)
        have hb2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
            FdTblReg.t0 ← FdTblReg.rX >>> FdTblReg.rB;
            FdTblReg.t0 ← FdTblReg.rTbl + FdTblReg.t0;
            FdTblReg.t0 ← *FdTblReg.t0; FdTblReg.t0 ← FdTblReg.t0 + FdTblReg.rOne ]) z₁ z₂ 4 ∧
            (∀ r : Fin 10, r ≠ FdTblReg.t0 → z₂.regs r = z.regs r) ∧
            z₂.regs FdTblReg.t0 = firstDiffFn b τ xv ∧ z₂.mem = z.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [h1_t, h1_x, h1_b, h1_o, h1_mem, hf_fd1, hf_fd2, hf_fd3]
          refine ⟨fun r hr ↦ ?_, by wram_simp [Nat.shiftRight_eq_div_pow, hprev, hval], h1_mem⟩
          have h := h1_fr r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | contradiction | wram_simp [h])
        obtain ⟨z₂, heb, rest⟩ := hb2
        exact ⟨z₂, (ExecWithin.branch_pos hce heb).mono (by omega), rest⟩
      · have hnce : ¬ (Cond.eq FdTblReg.t0 FdTblReg.rZero).Holds z₁ := by
          simp only [Cond.holds_eq, h1_t0, h1_z]; exact hmod0
        have hval : firstDiffFn b τ xv = 0 := by
          rw [hrec]; simp only [hmod0, ne_eq, not_false_eq_true, ↓reduceIte]
        have hnoop : ExecWithin (B := .standard) w (ram[ FdTblReg.t0 ← #0 ]) z₁
            (z₁.set FdTblReg.t0 0) 1 := (Exec.const hf0).within
        refine ⟨z₁.set FdTblReg.t0 0, (ExecWithin.branch_neg hnce hnoop).mono (by omega),
          fun r hr ↦ by simp only [Data.set_regs, Function.update_of_ne hr]; exact h1_fr r hr,
          by simp +decide [hval], h1_mem⟩
    obtain ⟨z₂, he2, h2_fr, h2_t0, h2_mem⟩ := hs2
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        FdTblReg.t1 ← FdTblReg.rTbl + FdTblReg.rX; *FdTblReg.t1 ← FdTblReg.t0;
        FdTblReg.rX ← FdTblReg.rX + FdTblReg.rOne ]) z₂ z' 3 ∧
        I z' ∧ z'.regs FdTblReg.rX = xv + 1 := by
      clear he1 he2
      have h2_t : z₂.regs FdTblReg.rTbl = tbl := (h2_fr _ (by decide)).trans ht
      have h2_x : z₂.regs FdTblReg.rX = xv := h2_fr _ (by decide)
      have h2_o : z₂.regs FdTblReg.rOne = 1 := (h2_fr _ (by decide)).trans ho_r
      refine WP.exists_execWithin ?_
      wram_exec [h2_t, h2_x, h2_o, h2_t0, hf_tbl.of_le (by omega : tbl + xv ≤ _),
        hf_tbl.of_le (by omega : xv + 1 ≤ _)]
      refine ⟨⟨by wram_simp [h2_t], by wram_simp [(h2_fr _ (by decide)).trans hb_r],
        by wram_simp [(h2_fr _ (by decide)).trans htau_r],
        by wram_simp [(h2_fr _ (by decide)).trans hsz_r],
        by wram_simp [(h2_fr _ (by decide)).trans hm_r], by wram_simp [h2_o],
        by wram_simp [(h2_fr _ (by decide)).trans hz_r], by wram_simp, by wram_simp; omega,
        fun k hk ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
      · wram_simp at hk
        by_cases hkeq : k = xv
        · subst hkeq; wram_simp
        · wram_simp [Function.update_of_ne (by omega : tbl + k ≠ tbl + xv), h2_mem]
          exact hdone k (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ tbl + xv), h2_mem]
        exact hmfr a ha
    obtain ⟨z', he3, hIz', hz'x⟩ := hs3
    exact ⟨z', 10, he1.seq (he2.seq he3), hIz', by dsimp only [Φ]; rw [hz'x]; omega⟩
  obtain ⟨y, hloop, ⟨ht, hb_r, htau_r, hsz_r, _, _, _, _, hxle, hdone, hmfr⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hxeq : y.regs FdTblReg.rX = sz := by
    simp only [Cond.holds_lt, hsz_r, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ ≤ 16 * sz := by dsimp only [Φ]; rw [hx₀_x]; omega
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    fun k hk ↦ hdone k (by omega), hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢
  · exact ht
  · exact hb_r.trans hB_reg.symm
  · exact htau_r.trans hTau_reg.symm
  all_goals omega

namespace FpTblReg

/-- Input: destination table base `[rTbl, rTbl + 2^((τ + s) * b))`. -/
abbrev rTbl : Fin 12 := 0
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 12 := 1
/-- Input: chunk length `τ ≥ 1`. -/
abbrev rTau : Fin 12 := 2
/-- Input: window shift count `s ≥ 1`. -/
abbrev rS : Fin 12 := 3
/-- Input: packed `τ`-letter pattern `P0 < 2^(τ * b)`. -/
abbrev rP0 : Fin 12 := 4
private abbrev rSize : Fin 12 := 5
private abbrev rTauMask : Fin 12 := 6
private abbrev rW : Fin 12 := 7
private abbrev t0 : Fin 12 := 8
private abbrev t1 : Fin 12 := 9
private abbrev rOne : Fin 12 := 10
private abbrev rZero : Fin 12 := 11

end FpTblReg

private def buildFindPatBody : Code .standard 12 :=
  open FpTblReg in
  .seq (ram[ t0 ← rW % rTauMask ])
    (.seq (.branch (.eq t0 rP0)
        (ram[ t0 ← #0 ])
        (.seq (ram[ t0 ← rW >>> rB; t0 ← rTbl + t0; t0 ← *t0; t0 ← t0 + rOne ])
          (.branch (.lt t0 rS) (ram[ t1 ← #0 ]) (ram[ t0 ← rS ]))))
      (ram[ t1 ← rTbl + rW; *t1 ← t0; rW ← rW + rOne ]))

/-- Builds `findPatFn b τ s P0` table of size `2^((τ + s) * b)` at `[rTbl, rTbl + 2^((τ + s) * b))`
in `O(2^((τ + s) * b))` Word-RAM instructions. -/
def buildFindPatCode : Code .standard 12 :=
  open FpTblReg in
  .seq (ram[ rZero ← #0; rOne ← #1; t0 ← rTau * rB; rTauMask ← rOne <<< t0 ])
    (.seq (ram[ t0 ← rTau + rS; t0 ← t0 * rB; rSize ← rOne <<< t0; rW ← #1 ])
      (.seq (.branch (.eq rP0 rZero) (ram[ *rTbl ← rZero ]) (ram[ *rTbl ← rS ]))
        (.loop (.lt rW rSize) buildFindPatBody)))

private theorem findPatFn_zero_arg (b τ s P0 : ℕ) :
    findPatFn b τ s P0 0 = if P0 = 0 then 0 else s := by
  obtain ⟨hne, heq⟩ := findPatFn_spec b τ s P0 0
  have hle := findPatFn_le b τ s P0 0
  split_ifs with hp0
  · by_contra hpos
    have h0 := hne 0 (by omega)
    simp only [Nat.zero_div, Nat.zero_mod, hp0, ne_eq, not_true_eq_false] at h0
  · by_contra hlt
    have h0 := heq (by omega)
    simp only [Nat.zero_div, Nat.zero_mod] at h0
    exact hp0 h0.symm

/-- `buildFindPatCode` populates `mem[tbl + W] = findPatFn b τ s P0 W` for all
`W < 2^((τ + s) * b)` in at most `22 * 2^((τ + s) * b) + 18` instructions, preserving outside
memory and registers `0..4`. -/
theorem buildFindPatCode_exec {w b τ s P0 : ℕ} (x : Data 12)
    (hb : 1 ≤ b) (hτ : 1 ≤ τ) (hs : 1 ≤ s)
    (hB_reg : x.regs FpTblReg.rB = b)
    (hTau_reg : x.regs FpTblReg.rTau = τ)
    (hS_reg : x.regs FpTblReg.rS = s)
    (hP0_reg : x.regs FpTblReg.rP0 = P0)
    (hf_tbl : Fits w (x.regs FpTblReg.rTbl + 2 ^ ((τ + s) * b))) :
    let tbl := x.regs FpTblReg.rTbl
    let sz := 2 ^ ((τ + s) * b)
    ∃ y, ExecWithin w buildFindPatCode x y (22 * sz + 18) ∧
      (∀ W < sz, y.mem (tbl + W) = findPatFn b τ s P0 W) ∧
      (∀ a, a < tbl ∨ tbl + sz ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r := by
  set tbl := x.regs FpTblReg.rTbl
  set sz := 2 ^ ((τ + s) * b)
  have hsz_pos : 0 < sz := by positivity
  have htsb_lt_w : (τ + s) * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_tbl.of_le (by omega))
  have hf0 : Fits w 0 := hf_tbl.of_le (by omega)
  have hf1 : Fits w 1 := hf_tbl.of_le (by omega)
  have hf_ts : Fits w (τ + s) :=
    ((Nat.le_mul_of_pos_right (τ + s) hb).trans_lt htsb_lt_w).trans Nat.lt_two_pow_self
  have hf_tb : Fits w (τ * b) :=
    ((Nat.mul_le_mul_right b (Nat.le_add_right τ s)).trans_lt htsb_lt_w).trans Nat.lt_two_pow_self
  have hf_tsb : Fits w ((τ + s) * b) := htsb_lt_w.trans Nat.lt_two_pow_self
  have hf_sz : Fits w (1 <<< ((τ + s) * b)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact hf_tbl.of_le (by omega)
  have hf_tmask : Fits w (1 <<< (τ * b)) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact hf_tbl.of_le (by
      have : 2 ^ (τ * b) ≤ 2 ^ ((τ + s) * b) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (Nat.le_add_right τ s))
      omega)
  let I (z : Data 12) : Prop :=
    z.regs FpTblReg.rTbl = tbl ∧ z.regs FpTblReg.rB = b ∧ z.regs FpTblReg.rTau = τ ∧
    z.regs FpTblReg.rS = s ∧ z.regs FpTblReg.rP0 = P0 ∧
    z.regs FpTblReg.rSize = sz ∧ z.regs FpTblReg.rTauMask = 2 ^ (τ * b) ∧
    z.regs FpTblReg.rOne = 1 ∧ z.regs FpTblReg.rZero = 0 ∧
    1 ≤ z.regs FpTblReg.rW ∧ z.regs FpTblReg.rW ≤ sz ∧
    (∀ W < z.regs FpTblReg.rW, z.mem (tbl + W) = findPatFn b τ s P0 W) ∧
    (∀ a, a < tbl ∨ tbl + sz ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 12) : ℕ := 22 * (sz - z.regs FpTblReg.rW)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      FpTblReg.rZero ← #0; FpTblReg.rOne ← #1;
      FpTblReg.t0 ← FpTblReg.rTau * FpTblReg.rB;
      FpTblReg.rTauMask ← FpTblReg.rOne <<< FpTblReg.t0 ]) x x₁ 4 ∧
      x₁.regs FpTblReg.rTbl = tbl ∧ x₁.regs FpTblReg.rB = b ∧ x₁.regs FpTblReg.rTau = τ ∧
      x₁.regs FpTblReg.rS = s ∧ x₁.regs FpTblReg.rP0 = P0 ∧
      x₁.regs FpTblReg.rTauMask = 2 ^ (τ * b) ∧ x₁.regs FpTblReg.rOne = 1 ∧
      x₁.regs FpTblReg.rZero = 0 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hB_reg, hTau_reg, hf0, hf1, hf_tb, hf_tmask]
    exact ⟨by wram_simp [tbl], by wram_simp [hB_reg], by wram_simp [hTau_reg],
      by wram_simp [hS_reg], by wram_simp [hP0_reg],
      by wram_simp [Nat.shiftLeft_eq, Nat.one_mul],
      by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, he_i1, h1_t, h1_b, h1_tau, h1_s, h1_p0, h1_tm, h1_o, h1_z, h1_mem⟩ := hi1
  have hi2 : ∃ x₂, ExecWithin (B := .standard) w (ram[
      FpTblReg.t0 ← FpTblReg.rTau + FpTblReg.rS;
      FpTblReg.t0 ← FpTblReg.t0 * FpTblReg.rB;
      FpTblReg.rSize ← FpTblReg.rOne <<< FpTblReg.t0; FpTblReg.rW ← #1 ]) x₁ x₂ 4 ∧
      x₂.regs FpTblReg.rTbl = tbl ∧ x₂.regs FpTblReg.rB = b ∧ x₂.regs FpTblReg.rTau = τ ∧
      x₂.regs FpTblReg.rS = s ∧ x₂.regs FpTblReg.rP0 = P0 ∧ x₂.regs FpTblReg.rSize = sz ∧
      x₂.regs FpTblReg.rTauMask = 2 ^ (τ * b) ∧ x₂.regs FpTblReg.rOne = 1 ∧
      x₂.regs FpTblReg.rZero = 0 ∧ x₂.regs FpTblReg.rW = 1 ∧ x₂.mem = x.mem := by
    clear he_i1
    refine WP.exists_execWithin ?_
    wram_exec [h1_b, h1_tau, h1_s, h1_o, hf1, hf_ts, hf_tsb, hf_sz]
    exact ⟨by wram_simp [h1_t], by wram_simp [h1_b], by wram_simp [h1_tau],
      by wram_simp [h1_s], by wram_simp [h1_p0],
      by wram_simp [sz, Nat.shiftLeft_eq, Nat.one_mul],
      by wram_simp [h1_tm], by wram_simp [h1_o], by wram_simp [h1_z], by wram_simp, h1_mem⟩
  obtain ⟨x₂, he_i2, h2_t, h2_b, h2_tau, h2_s, h2_p0, h2_sz, h2_tm, h2_o, h2_z, h2_w, h2_mem⟩ := hi2
  have hi3 : ∃ x₀, ExecWithin (B := .standard) w
      (.branch (.eq FpTblReg.rP0 FpTblReg.rZero)
        (ram[ *FpTblReg.rTbl ← FpTblReg.rZero ]) (ram[ *FpTblReg.rTbl ← FpTblReg.rS ])) x₂ x₀ 3 ∧
      I x₀ ∧ x₀.regs FpTblReg.rW = 1 := by
    clear he_i1 he_i2
    by_cases hp0 : P0 = 0
    · have hc : (Cond.eq FpTblReg.rP0 FpTblReg.rZero).Holds x₂ := by
        simp only [Cond.holds_eq, h2_p0, h2_z, hp0]
      have hst : ∃ x₀, ExecWithin (B := .standard) w (ram[ *FpTblReg.rTbl ← FpTblReg.rZero ])
          x₂ x₀ 1 ∧ I x₀ ∧ x₀.regs FpTblReg.rW = 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [h2_t, h2_z]
        refine ⟨⟨by wram_simp [h2_t], by wram_simp [h2_b], by wram_simp [h2_tau],
          by wram_simp [h2_s], by wram_simp [h2_p0], by wram_simp [h2_sz], by wram_simp [h2_tm],
          by wram_simp [h2_o], by wram_simp [h2_z], by wram_simp [h2_w], by wram_simp [h2_w]; omega,
          fun W hW ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp [h2_w]⟩
        · wram_simp [h2_w] at hW
          have hW0 : W = 0 := by omega
          subst hW0
          wram_simp [findPatFn_zero_arg, hp0]
        · wram_simp [Function.update_of_ne (by omega : a ≠ tbl), h2_mem]
      obtain ⟨x₀, hest, rest⟩ := hst
      exact ⟨x₀, (ExecWithin.branch_pos hc hest).mono (by omega), rest⟩
    · have hnc : ¬ (Cond.eq FpTblReg.rP0 FpTblReg.rZero).Holds x₂ := by
        simp only [Cond.holds_eq, h2_p0, h2_z]; exact hp0
      have hst : ∃ x₀, ExecWithin (B := .standard) w (ram[ *FpTblReg.rTbl ← FpTblReg.rS ])
          x₂ x₀ 1 ∧ I x₀ ∧ x₀.regs FpTblReg.rW = 1 := by
        refine WP.exists_execWithin ?_
        wram_exec [h2_t, h2_s]
        refine ⟨⟨by wram_simp [h2_t], by wram_simp [h2_b], by wram_simp [h2_tau],
          by wram_simp [h2_s], by wram_simp [h2_p0], by wram_simp [h2_sz], by wram_simp [h2_tm],
          by wram_simp [h2_o], by wram_simp [h2_z], by wram_simp [h2_w], by wram_simp [h2_w]; omega,
          fun W hW ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp [h2_w]⟩
        · wram_simp [h2_w] at hW
          have hW0 : W = 0 := by omega
          subst hW0
          wram_simp [findPatFn_zero_arg, hp0]
        · wram_simp [Function.update_of_ne (by omega : a ≠ tbl), h2_mem]
      obtain ⟨x₀, hest, rest⟩ := hst
      exact ⟨x₀, (ExecWithin.branch_neg hnc hest).mono (by omega), rest⟩
  obtain ⟨x₀, he_i3, hIx₀, hx₀_w⟩ := hi3
  have hstep : ∀ z, I z → (Cond.lt FpTblReg.rW FpTblReg.rSize).Holds z →
      ∃ z' T, ExecWithin w buildFindPatBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨ht, hb_r, htau_r, hs_r, hp0_r, hsz_r, htm_r, ho_r, hz_r, hwge, hwle, hdone, hmfr⟩ hc
    set Wv := z.regs FpTblReg.rW
    have hWlt : Wv < sz := by simpa only [Cond.holds_lt, hsz_r] using hc
    have hrec := findPatFn_rec (b := b) (τ := τ) (s := s) (P0 := P0) (W := Wv) hs
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w
        (ram[ FpTblReg.t0 ← FpTblReg.rW % FpTblReg.rTauMask ]) z z₁ 1 ∧
        (∀ r : Fin 12, r ≠ FpTblReg.t0 → z₁.regs r = z.regs r) ∧
        z₁.regs FpTblReg.t0 = Wv % 2 ^ (τ * b) ∧ z₁.mem = z.mem := by
      refine WP.exists_execWithin ?_
      wram_exec [htm_r,
        hf_tbl.of_le (by have := Nat.mod_le Wv (2 ^ (τ * b)); omega : Wv % 2 ^ (τ * b) ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [Wv], rfl⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | contradiction | wram_simp)
    obtain ⟨z₁, he1, h1_fr, h1_t0, h1_mem⟩ := hs1
    have h1_p0 : z₁.regs FpTblReg.rP0 = P0 := (h1_fr _ (by decide)).trans hp0_r
    have hs2 : ∃ z₂, ExecWithin w
        (.branch (.eq FpTblReg.t0 FpTblReg.rP0)
          (ram[ FpTblReg.t0 ← #0 ])
          (.seq (ram[ FpTblReg.t0 ← FpTblReg.rW >>> FpTblReg.rB;
                      FpTblReg.t0 ← FpTblReg.rTbl + FpTblReg.t0;
                      FpTblReg.t0 ← *FpTblReg.t0; FpTblReg.t0 ← FpTblReg.t0 + FpTblReg.rOne ])
            (.branch (.lt FpTblReg.t0 FpTblReg.rS)
              (ram[ FpTblReg.t1 ← #0 ]) (ram[ FpTblReg.t0 ← FpTblReg.rS ])))) z₁ z₂ 11 ∧
        (∀ r : Fin 12, r ≠ FpTblReg.t0 → r ≠ FpTblReg.t1 → z₂.regs r = z.regs r) ∧
        z₂.regs FpTblReg.t0 = findPatFn b τ s P0 Wv ∧ z₂.mem = z.mem := by
      clear he1
      by_cases hmat : Wv % 2 ^ (τ * b) = P0
      · have hce : (Cond.eq FpTblReg.t0 FpTblReg.rP0).Holds z₁ := by
          simp only [Cond.holds_eq, h1_t0, h1_p0, hmat]
        have hval : findPatFn b τ s P0 Wv = 0 := by rw [hrec]; simp only [hmat, ↓reduceIte]
        have hnoop : ExecWithin (B := .standard) w (ram[ FpTblReg.t0 ← #0 ]) z₁
            (z₁.set FpTblReg.t0 0) 1 := (Exec.const hf0).within
        refine ⟨z₁.set FpTblReg.t0 0, (ExecWithin.branch_pos hce hnoop).mono (by omega),
          fun r hr1 _ ↦ by simp only [Data.set_regs, Function.update_of_ne hr1]; exact h1_fr r hr1,
          by simp +decide [hval], h1_mem⟩
      · have hnce : ¬ (Cond.eq FpTblReg.t0 FpTblReg.rP0).Holds z₁ := by
          simp only [Cond.holds_eq, h1_t0, h1_p0]; exact hmat
        have hdiv_lt : Wv / 2 ^ b < Wv :=
          Nat.div_lt_self (by omega) (Nat.one_lt_pow (by omega) (by decide))
        have hprev : z.mem (tbl + Wv / 2 ^ b) = findPatFn b τ s P0 (Wv / 2 ^ b) := hdone _ hdiv_lt
        have hprev_le : findPatFn b τ s P0 (Wv / 2 ^ b) ≤ s := findPatFn_le b τ s P0 _
        have hs_le_sz : s + 1 ≤ sz := by
          have h1 : τ + s ≤ (τ + s) * b := Nat.le_mul_of_pos_right _ hb
          have h2 : (τ + s) * b < 2 ^ ((τ + s) * b) := Nat.lt_two_pow_self
          omega
        have h1_t : z₁.regs FpTblReg.rTbl = tbl := (h1_fr _ (by decide)).trans ht
        have h1_w : z₁.regs FpTblReg.rW = Wv := h1_fr _ (by decide)
        have h1_b : z₁.regs FpTblReg.rB = b := (h1_fr _ (by decide)).trans hb_r
        have h1_o : z₁.regs FpTblReg.rOne = 1 := (h1_fr _ (by decide)).trans ho_r
        have h1_s : z₁.regs FpTblReg.rS = s := (h1_fr _ (by decide)).trans hs_r
        have hf_fp1 : Fits w (Wv >>> b) := by
          rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
        have hf_fp2 : Fits w (tbl + (Wv >>> b)) := by
          rw [Nat.shiftRight_eq_div_pow]; exact hf_tbl.of_le (by omega)
        have hf_fp3 : Fits w (z.mem (tbl + (Wv >>> b)) + 1) := by
          rw [Nat.shiftRight_eq_div_pow, hprev]; exact hf_tbl.of_le (by omega)
        have hb2a : ∃ za, ExecWithin (B := .standard) w (ram[
            FpTblReg.t0 ← FpTblReg.rW >>> FpTblReg.rB;
            FpTblReg.t0 ← FpTblReg.rTbl + FpTblReg.t0;
            FpTblReg.t0 ← *FpTblReg.t0; FpTblReg.t0 ← FpTblReg.t0 + FpTblReg.rOne ]) z₁ za 4 ∧
            (∀ r : Fin 12, r ≠ FpTblReg.t0 → za.regs r = z.regs r) ∧
            za.regs FpTblReg.t0 = findPatFn b τ s P0 (Wv / 2 ^ b) + 1 ∧ za.mem = z.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [h1_t, h1_w, h1_b, h1_o, h1_mem, hf_fp1, hf_fp2, hf_fp3]
          refine ⟨fun r hr ↦ ?_, by wram_simp [Nat.shiftRight_eq_div_pow, hprev], h1_mem⟩
          have h := h1_fr r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | contradiction | wram_simp [h])
        obtain ⟨za, he_ba, ha_fr, ha_t0, ha_mem⟩ := hb2a
        have ha_s : za.regs FpTblReg.rS = s := (ha_fr _ (by decide)).trans hs_r
        have hval : findPatFn b τ s P0 Wv = min s (findPatFn b τ s P0 (Wv / 2 ^ b) + 1) := by
          rw [hrec]; simp only [hmat, ↓reduceIte]
        by_cases hlt_s : findPatFn b τ s P0 (Wv / 2 ^ b) + 1 < s
        · have hcl : (Cond.lt FpTblReg.t0 FpTblReg.rS).Holds za := by
            simp only [Cond.holds_lt, ha_t0, ha_s]; exact hlt_s
          have hnoop : ExecWithin (B := .standard) w (ram[ FpTblReg.t1 ← #0 ]) za
              (za.set FpTblReg.t1 0) 1 := (Exec.const hf0).within
          refine ⟨za.set FpTblReg.t1 0,
            (ExecWithin.branch_neg hnce (he_ba.seq (ExecWithin.branch_pos hcl hnoop))).mono
              (by omega),
            fun r hr1 hr2 ↦ by
              simp only [Data.set_regs, Function.update_of_ne hr2]; exact ha_fr r hr1,
            by simp +decide [ha_t0, hval, Nat.min_eq_right (le_of_lt hlt_s)], ha_mem⟩
        · have hncl : ¬ (Cond.lt FpTblReg.t0 FpTblReg.rS).Holds za := by
            simp only [Cond.holds_lt, ha_t0, ha_s]; exact hlt_s
          have hcp : ExecWithin (B := .standard) w (ram[ FpTblReg.t0 ← FpTblReg.rS ]) za
              (za.set FpTblReg.t0 s) 1 := by
            have h := (Exec.copy (B := .standard) (w := w) (x := za)
              (d := FpTblReg.t0) (s := FpTblReg.rS)).within
            simpa only [ha_s] using h
          refine ⟨za.set FpTblReg.t0 s,
            (ExecWithin.branch_neg hnce (he_ba.seq (ExecWithin.branch_neg hncl hcp))).mono
              (by omega),
            fun r hr1 _ ↦ by
              simp only [Data.set_regs, Function.update_of_ne hr1]; exact ha_fr r hr1,
            by simp +decide [hval,
              Nat.min_eq_left (by omega : s ≤ findPatFn b τ s P0 (Wv / 2 ^ b) + 1)],
            ha_mem⟩
    obtain ⟨z₂, he2, h2_fr, h2_t0, h2_mem⟩ := hs2
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        FpTblReg.t1 ← FpTblReg.rTbl + FpTblReg.rW; *FpTblReg.t1 ← FpTblReg.t0;
        FpTblReg.rW ← FpTblReg.rW + FpTblReg.rOne ]) z₂ z' 3 ∧
        I z' ∧ z'.regs FpTblReg.rW = Wv + 1 := by
      clear he1 he2
      have h2_t : z₂.regs FpTblReg.rTbl = tbl := (h2_fr _ (by decide) (by decide)).trans ht
      have h2_w : z₂.regs FpTblReg.rW = Wv := h2_fr _ (by decide) (by decide)
      have h2_o : z₂.regs FpTblReg.rOne = 1 := (h2_fr _ (by decide) (by decide)).trans ho_r
      refine WP.exists_execWithin ?_
      wram_exec [h2_t, h2_w, h2_o, h2_t0, hf_tbl.of_le (by omega : tbl + Wv ≤ _),
        hf_tbl.of_le (by omega : Wv + 1 ≤ _)]
      refine ⟨⟨by wram_simp [h2_t], by wram_simp [(h2_fr _ (by decide) (by decide)).trans hb_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans htau_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hs_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hp0_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hsz_r],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans htm_r], by wram_simp [h2_o],
        by wram_simp [(h2_fr _ (by decide) (by decide)).trans hz_r],
        by wram_simp, by wram_simp; omega, fun W hW ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
      · wram_simp at hW
        by_cases hWeq : W = Wv
        · subst hWeq; wram_simp
        · wram_simp [Function.update_of_ne (by omega : tbl + W ≠ tbl + Wv), h2_mem]
          exact hdone W (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ tbl + Wv), h2_mem]
        exact hmfr a ha
    obtain ⟨z', he3, hIz', hz'w⟩ := hs3
    exact ⟨z', 15, he1.seq (he2.seq he3), hIz', by dsimp only [Φ]; rw [hz'w]; omega⟩
  obtain ⟨y, hloop, ⟨ht, hb_r, htau_r, hs_r, hp0_r, hsz_r, _, _, _, _, _, hdone, hmfr⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hweq : y.regs FpTblReg.rW = sz := by
    simp only [Cond.holds_lt, hsz_r, not_lt] at hstop; omega
  have hΦ0 : Φ x₀ ≤ 22 * sz := by dsimp only [Φ]; rw [hx₀_w]; omega
  refine ⟨y, (he_i1.seq (he_i2.seq (he_i3.seq hloop))).mono (by omega),
    fun W hW ↦ hdone W (by omega), hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢
  · exact ht
  · exact hb_r.trans hB_reg.symm
  · exact htau_r.trans hTau_reg.symm
  · exact hs_r.trans hS_reg.symm
  · exact hp0_r.trans hP0_reg.symm
  all_goals omega

end Papers.arxiv_2411_03784
