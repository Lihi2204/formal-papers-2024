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

public import Papers.arxiv_2411_03784.WordRAM.PackedLcp

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases

/-!
# `O(1)`-Time Packed Z-Function Query Data Structure

This module defines the `O(n / τ)`-word Word-RAM memory layout (`PackedZRep` and its prefix form
`PackedZRepPrefix`) for answering Z-function queries `Z[L] = List.lcpLen S (S.drop L)` (`1 ≤ L < n`)
on a `τ`-packed string `S` in `O(1)` worst-case Word-RAM time (`queryPackedZCode`).

The prefix invariant `PackedZRepPrefix` parameterizes the array completeness up to a position
`bound ≤ |S|`, allowing `queryPackedZCode` to be reused directly inside the sparse Z-box loops of
`WordRAM.PackedZBuild` (for `O(1)` lookup of `Z[pos - l]` at earlier positions) as well as for
full post-build `O(1)` queries (`bound = |S|`).

## Main definitions

* `Papers.arxiv_2411_03784.PackedZRepPrefix`: partial Word-RAM representation of the packed
  Z-query data structure valid for all query positions `1 ≤ L < bound`.
* `Papers.arxiv_2411_03784.PackedZRep`: complete Word-RAM representation (`bound = |S|`).
* `Papers.arxiv_2411_03784.PackedZFits`: word-size fit invariants for `queryPackedZCode`.
* `Papers.arxiv_2411_03784.PackedZQReg`: register convention for `queryPackedZCode`.
* `Papers.arxiv_2411_03784.queryPackedZCode`: `O(1)`-time Word-RAM Z-query routine.

## Main results

* `Papers.arxiv_2411_03784.queryPackedZCode_exec_prefix`: evaluates `List.lcpLen S (S.drop L)`
  in at most `150` Word-RAM instructions without modifying memory for any `1 ≤ L < bound`.
* `Papers.arxiv_2411_03784.queryPackedZCode_exec`: specialization to a complete `PackedZRep`
  for all `1 ≤ L < |S|`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Packed Z-query data structure representation -/

/-- Partial Word-RAM representation of the `O(n / τ)`-word packed Z-query data structure for `S`,
valid for all query positions `1 ≤ L < bound`.

Header layout at `[dsBase, dsBase + 12)`:
* `dsBase + 0`: `n = S.length`
* `dsBase + 1`: `b` (bits per letter, `1 ≤ b`)
* `dsBase + 2`: `τ` (chunk length, `3 ≤ τ`, `2 * τ ≤ n`)
* `dsBase + 3`: `s = τ / 3`
* `dsBase + 4`: `P0 = packChunk b S 0 τ`
* `dsBase + 5`: `mode ∈ {0, 1, 2}` (`0`: aperiodic `s < q`; `1`: periodic `m₀ = n`; `2`: `m₀ < n`)
* `dsBase + 6`: `q = minPeriod (S.take τ)`
* `dsBase + 7`: `m₀ = maxPeriodPrefixLen S q`
* `dsBase + 8`: `truncMinPeriod` (`minPeriod S` if `2 * minPeriod S ≤ n`, else `n`)
* `dsBase + 9`: `ptrA` (base of `packString b τ S`)
* `dsBase + 10`: `ptrFd` (base of `firstDiffFn b τ` lookup table)
* `dsBase + 11`: `ptrArr` (mode 0: `occZ[0..numBlk)`; mode 2: `nextBreak[0..numBlk)` +
  `specialZ[0..numBlk)`) -/
@[expose] def PackedZRepPrefix (dsBase b τ bound : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop :=
  let n := S.length
  let s := τ / 3
  let numBlk := (n + s - 1) / s
  let q := minPeriod (S.take τ)
  let m₀ := maxPeriodPrefixLen S q
  let mode := if s < q then 0 else if m₀ = n then 1 else 2
  let ptrA := mem (dsBase + 9)
  let ptrFd := mem (dsBase + 10)
  let ptrArr := mem (dsBase + 11)
  3 ≤ τ ∧ 2 * τ ≤ n ∧ 1 ≤ b ∧ (∀ c ∈ S, c < 2 ^ b) ∧
  mem (dsBase + 0) = n ∧
  mem (dsBase + 1) = b ∧
  mem (dsBase + 2) = τ ∧
  mem (dsBase + 3) = s ∧
  mem (dsBase + 4) = packChunk b S 0 τ ∧
  mem (dsBase + 5) = mode ∧
  mem (dsBase + 6) = q ∧
  mem (dsBase + 7) = m₀ ∧
  Block.HoldsList ptrA (packString b τ S) mem ∧
  (∀ x < 2 ^ (τ * b), mem (ptrFd + x) = firstDiffFn b τ x) ∧
  (mode = 0 → ∀ L, 1 ≤ L → L < bound → L + τ ≤ n → S.take τ <+: S.drop L →
    mem (ptrArr + L / s) = List.lcpLen S (S.drop L)) ∧
  (mode = 2 →
    (∀ k < numBlk, mem (ptrArr + k) = nextBreakFn S q s k) ∧
    (∀ L, 1 ≤ L → L < bound → L + τ ≤ n → S.take τ <+: S.drop L →
      nextBreakFn S q s (L / s) + q - L = m₀ →
      mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L)))

/-- Complete Word-RAM representation of the packed Z-query data structure for `S`, including the
stored truncated minimum period at `dsBase + 8`. -/
@[expose] def PackedZRep (dsBase b τ : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop :=
  PackedZRepPrefix dsBase b τ S.length S mem ∧
  mem (dsBase + 8) = (if 2 * minPeriod S ≤ S.length then minPeriod S else S.length)

/-- Word-size fit invariants required to run `queryPackedZCode` on `dsBase`. -/
structure PackedZFits (w dsBase b τ : ℕ) (S : List ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header `[dsBase, dsBase + 12)` addresses fit in `w` bits. -/
  fit_ds : Fits w (dsBase + 12)
  /-- `|S| + τ` fits in `w` bits. -/
  fit_n : Fits w (S.length + τ)
  /-- Packed string array `[ptrA, ptrA + ⌈|S|/τ⌉)` addresses fit in `w` bits. -/
  fit_A : Fits w (mem (dsBase + 9) + (S.length + τ - 1) / τ)
  /-- `firstDiffFn b τ` table `[ptrFd, ptrFd + 2^(τ * b))` addresses fit in `w` bits. -/
  fit_fd : Fits w (mem (dsBase + 10) + 2 ^ (τ * b))
  /-- Block array `[ptrArr, ptrArr + 2 * numBlk)` addresses fit in `w` bits. -/
  fit_arr : Fits w (mem (dsBase + 11) + 2 * ((S.length + τ / 3 - 1) / (τ / 3)))

/-! ## Register convention and `O(1)`-time `queryPackedZCode` -/

namespace PackedZQReg

/-- Input: base address `dsBase` of the 12-word `PackedZRep` header. -/
abbrev rDs : Fin 24 := 0
/-- Input: query position `L` (`1 ≤ L < |S|`). -/
abbrev rL : Fin 24 := 1
/-- Output: `List.lcpLen S (S.drop L)`. -/
abbrev rOut : Fin 24 := 2
private abbrev rN : Fin 24 := 3
private abbrev rTau : Fin 24 := 4
private abbrev rRem : Fin 24 := 5
private abbrev rChk : Fin 24 := 6
private abbrev rP0 : Fin 24 := 7
private abbrev rTmp0 : Fin 24 := 8
private abbrev rTmp1 : Fin 24 := 9
-- Shifted `extractPackedCode` callee window (`10..23`):
private abbrev eArr : Fin 24 := 10
private abbrev eNumW : Fin 24 := 11
private abbrev eTau : Fin 24 := 12
private abbrev eB : Fin 24 := 13
private abbrev ePos : Fin 24 := 14
private abbrev eM : Fin 24 := 15
private abbrev eOut : Fin 24 := 16

end PackedZQReg

private def pzExtMap (r : Fin 14) : Fin 24 := ⟨r.val + 10, by omega⟩

private theorem pzExtMap_inj : Function.Injective pzExtMap := by
  intro a b h
  exact Fin.ext (by have := congrArg Fin.val h; dsimp only [pzExtMap] at this; omega)

private theorem pzExtMap_ne_low (r : Fin 24) (hr : r.val < 10) : ∀ j : Fin 14, pzExtMap j ≠ r := by
  intro j h
  have := congrArg Fin.val h
  dsimp only [pzExtMap] at this
  omega

private def queryShortCode : Code .standard 24 :=
  open PackedZQReg in
  .seq (ram[ ePos ← #0 ])
    (.seq (extractPackedCode.rename pzExtMap)
      (.seq (ram[ rTmp0 ← rChk ^^^ eOut; rTmp1 ← #10; rTmp1 ← rDs + rTmp1;
                  rTmp1 ← *rTmp1; rTmp0 ← rTmp1 + rTmp0 ])
        (ram[ rOut ← *rTmp0;
              if rRem < rOut then [ rOut ← rRem ] else [ rTmp0 ← #0 ] ])))

private def queryMode2Code : Code .standard 24 :=
  open PackedZQReg in
  .seq (ram[ rTmp0 ← #3; rTmp1 ← rDs + rTmp0; eB ← *rTmp1;
             rTmp0 ← #11; rTmp1 ← rDs + rTmp0; eArr ← *rTmp1 ])
    (.seq (ram[ ePos ← rL / eB; rTmp0 ← eArr + ePos; rTmp0 ← *rTmp0;
                rTmp1 ← #6; rTmp1 ← rDs + rTmp1; rTmp1 ← *rTmp1 ])
      (.seq (ram[ rTmp0 ← rTmp0 + rTmp1; rTmp0 ← rTmp0 - rL;
                  rTmp1 ← #7; rTmp1 ← rDs + rTmp1; rTmp1 ← *rTmp1 ])
        (.branch (.lt rTmp0 rTmp1)
          (ram[ rOut ← rTmp0 ])
          (.branch (.lt rTmp1 rTmp0)
            (ram[ rOut ← rTmp1 ])
            (.seq (ram[ eNumW ← #1; rTmp0 ← rN + eB; rTmp0 ← rTmp0 - eNumW;
                        rTmp0 ← rTmp0 / eB ])
              (ram[ rTmp1 ← eArr + rTmp0; rTmp1 ← rTmp1 + ePos; rOut ← *rTmp1 ]))))))

private def queryLongCode : Code .standard 24 :=
  open PackedZQReg in
  .seq (ram[ rTmp0 ← #5; rTmp1 ← rDs + rTmp0; rTmp0 ← *rTmp1; rTmp1 ← #0 ])
    (.branch (.eq rTmp0 rTmp1)
      (.seq (ram[ rTmp0 ← #3; rTmp1 ← rDs + rTmp0; rTmp0 ← *rTmp1; rTmp0 ← rL / rTmp0 ])
        (ram[ rTmp1 ← #11; rTmp1 ← rDs + rTmp1; rTmp1 ← *rTmp1;
              rTmp1 ← rTmp1 + rTmp0; rOut ← *rTmp1 ]))
      (.seq (ram[ rTmp1 ← #1 ])
        (.branch (.eq rTmp0 rTmp1)
          (ram[ rOut ← rN - rL ])
          queryMode2Code)))

private def queryHeaderCode : Code .standard 24 :=
  open PackedZQReg in
  .seq (ram[ rN ← *rDs; rTmp0 ← #1; rTmp1 ← rDs + rTmp0; eB ← *rTmp1;
             rTmp0 ← #2; rTmp1 ← rDs + rTmp0 ])
    (.seq (ram[ rTau ← *rTmp1; eTau ← rTau; rTmp0 ← #9; rTmp1 ← rDs + rTmp0; eArr ← *rTmp1 ])
      (.seq (ram[ rTmp0 ← #1; eNumW ← rN + rTau; eNumW ← eNumW - rTmp0; eNumW ← eNumW / rTau ])
        (.seq (ram[ rRem ← rN - rL;
                    if rTau < rRem then [ rRem ← rTau ] else [ rTmp0 ← #0 ];
                    ePos ← rL; eM ← rRem ])
          (.seq (extractPackedCode.rename pzExtMap)
            (ram[ rChk ← eOut; rTmp0 ← #4; rTmp1 ← rDs + rTmp0; rP0 ← *rTmp1 ])))))

/-- `O(1)`-time Word-RAM Z-query routine: given `dsBase` (`rDs`) pointing to a `PackedZRep` and
`1 ≤ L < |S|` (`rL`), writes `List.lcpLen S (S.drop L)` to `rOut` without modifying memory. -/
def queryPackedZCode : Code .standard 24 :=
  open PackedZQReg in
  .seq queryHeaderCode
    (.branch (.lt rRem rTau)
      queryShortCode
      (.branch (.eq rChk rP0) queryLongCode queryShortCode))

/-! ## Helper lemmas for `queryPackedZCode_exec_prefix` -/

private theorem packChunk_eq_zero_iff_prefix_drop {b τ L : ℕ} {S : List ℕ}
    (hS : ∀ c ∈ S, c < 2 ^ b) (hLτ : L + τ ≤ S.length) :
    packChunk b S L τ = packChunk b S 0 τ ↔ S.take τ <+: S.drop L := by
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
      have hp1 : L + j < S.length := by omega
      have hp2 : j < S.length := by omega
      simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
        List.getElem?_eq_getElem hp2, Option.getD_some] using h1.symm
  · intro htake j hj
    have hj_len : j < (S.take τ).length := by simp only [List.length_take]; omega
    have hget := congrArg (fun l : List ℕ ↦ l[j]?) htake
    rw [List.getElem?_eq_getElem hj_len, List.getElem?_eq_getElem (htake ▸ hj_len)] at hget
    have hval := Option.some.inj hget
    simp only [List.getElem_take, List.getElem_drop] at hval
    have hp1 : L + j < S.length := by omega
    have hp2 : j < S.length := by omega
    simpa only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1,
      List.getElem?_eq_getElem hp2, Option.getD_some] using hval.symm

private theorem queryHeaderCode_exec {w dsBase b τ bound L : ℕ} {S : List ℕ} (x : Data 24)
    (hL1 : 1 ≤ L) (hLn : L < S.length)
    (hrep : PackedZRepPrefix dsBase b τ bound S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hDs : x.regs PackedZQReg.rDs = dsBase)
    (hL : x.regs PackedZQReg.rL = L) :
    let n := S.length
    let rem := min τ (n - L)
    ∃ x₁, ExecWithin w queryHeaderCode x x₁ 75 ∧
      x₁.regs PackedZQReg.rDs = dsBase ∧
      x₁.regs PackedZQReg.rL = L ∧
      x₁.regs PackedZQReg.rN = n ∧
      x₁.regs PackedZQReg.rTau = τ ∧
      x₁.regs PackedZQReg.rRem = rem ∧
      x₁.regs PackedZQReg.rChk = packChunk b S L rem ∧
      x₁.regs PackedZQReg.rP0 = packChunk b S 0 τ ∧
      x₁.regs PackedZQReg.eArr = x.mem (dsBase + 9) ∧
      x₁.regs PackedZQReg.eNumW = (n + τ - 1) / τ ∧
      x₁.regs PackedZQReg.eTau = τ ∧
      x₁.regs PackedZQReg.eB = b ∧
      x₁.regs PackedZQReg.eM = rem ∧
      x₁.mem = x.mem := by
  set n := S.length
  set rem := min τ (n - L)
  set ptrA := x.mem (dsBase + 9)
  set numW := (n + τ - 1) / τ
  obtain ⟨hτ, h2τ, hb, hS, hm0, hm1, hm2, _, hm4, _, _, _, hA, _, _, _⟩ := hrep
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hfit.fit_fd.of_le (by omega))
  have hm0' : x.mem dsBase = n := by simpa only [Nat.add_zero] using hm0
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf2 : Fits w 2 := hfit.fit_ds.of_le (by omega)
  have hf4 : Fits w 4 := hfit.fit_ds.of_le (by omega)
  have hf9 : Fits w 9 := hfit.fit_ds.of_le (by omega)
  have hp1 : ∃ xa, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rN ← *PackedZQReg.rDs; PackedZQReg.rTmp0 ← #1;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0; PackedZQReg.eB ← *PackedZQReg.rTmp1;
      PackedZQReg.rTmp0 ← #2; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0 ]) x xa 6 ∧
      xa.regs PackedZQReg.rDs = dsBase ∧ xa.regs PackedZQReg.rL = L ∧
      xa.regs PackedZQReg.rN = n ∧ xa.regs PackedZQReg.eB = b ∧
      xa.regs PackedZQReg.rTmp1 = dsBase + 2 ∧ xa.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hm0', hm1, hf1, hf2, hfit.fit_ds.of_le (by omega : dsBase + 1 ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 2 ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hL], by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨xa, he1, ha_ds, ha_L, ha_n, ha_b, ha_t1, ha_mem⟩ := hp1
  have hp2 : ∃ xb, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTau ← *PackedZQReg.rTmp1; PackedZQReg.eTau ← PackedZQReg.rTau;
      PackedZQReg.rTmp0 ← #9; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
      PackedZQReg.eArr ← *PackedZQReg.rTmp1 ]) xa xb 5 ∧
      xb.regs PackedZQReg.rDs = dsBase ∧ xb.regs PackedZQReg.rL = L ∧
      xb.regs PackedZQReg.rN = n ∧ xb.regs PackedZQReg.rTau = τ ∧
      xb.regs PackedZQReg.eArr = ptrA ∧ xb.regs PackedZQReg.eTau = τ ∧
      xb.regs PackedZQReg.eB = b ∧ xb.mem = x.mem := by
    clear he1 hA
    refine WP.exists_execWithin ?_
    wram_exec [ha_ds, ha_t1, ha_mem, hm2, hf9, hfit.fit_ds.of_le (by omega : dsBase + 9 ≤ _)]
    exact ⟨by wram_simp [ha_ds], by wram_simp [ha_L], by wram_simp [ha_n], by wram_simp,
      by wram_simp [ptrA], by wram_simp, by wram_simp [ha_b], ha_mem⟩
  obtain ⟨xb, he2, hb_ds, hb_L, hb_n, hb_tau, hb_arr, hb_etau, hb_b, hb_mem⟩ := hp2
  have hp3 : ∃ xc, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTmp0 ← #1; PackedZQReg.eNumW ← PackedZQReg.rN + PackedZQReg.rTau;
      PackedZQReg.eNumW ← PackedZQReg.eNumW - PackedZQReg.rTmp0;
      PackedZQReg.eNumW ← PackedZQReg.eNumW / PackedZQReg.rTau ]) xb xc 4 ∧
      xc.regs PackedZQReg.rDs = dsBase ∧ xc.regs PackedZQReg.rL = L ∧
      xc.regs PackedZQReg.rN = n ∧ xc.regs PackedZQReg.rTau = τ ∧
      xc.regs PackedZQReg.eArr = ptrA ∧ xc.regs PackedZQReg.eNumW = numW ∧
      xc.regs PackedZQReg.eTau = τ ∧ xc.regs PackedZQReg.eB = b ∧ xc.mem = x.mem := by
    clear he1 he2 hA
    refine WP.exists_execWithin ?_
    wram_exec [hb_n, hb_tau, hf1, hfit.fit_n.of_le (by omega : n + τ ≤ _),
      hfit.fit_n.of_le (by omega : n + τ - 1 ≤ _),
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _)]
    exact ⟨by wram_simp [hb_ds], by wram_simp [hb_L], by wram_simp [hb_n], by wram_simp [hb_tau],
      by wram_simp [hb_arr], by wram_simp [numW], by wram_simp [hb_etau], by wram_simp [hb_b],
      hb_mem⟩
  obtain ⟨xc, he3, hc_ds, hc_L, hc_n, hc_tau, hc_arr, hc_nw, hc_etau, hc_b, hc_mem⟩ := hp3
  have hp4 : ∃ xd, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rRem ← PackedZQReg.rN - PackedZQReg.rL;
      if PackedZQReg.rTau < PackedZQReg.rRem then [ PackedZQReg.rRem ← PackedZQReg.rTau ]
      else [ PackedZQReg.rTmp0 ← #0 ];
      PackedZQReg.ePos ← PackedZQReg.rL; PackedZQReg.eM ← PackedZQReg.rRem ]) xc xd 7 ∧
      xd.regs PackedZQReg.rDs = dsBase ∧ xd.regs PackedZQReg.rL = L ∧
      xd.regs PackedZQReg.rN = n ∧ xd.regs PackedZQReg.rTau = τ ∧
      xd.regs PackedZQReg.rRem = rem ∧ xd.regs PackedZQReg.eArr = ptrA ∧
      xd.regs PackedZQReg.eNumW = numW ∧ xd.regs PackedZQReg.eTau = τ ∧
      xd.regs PackedZQReg.eB = b ∧ xd.regs PackedZQReg.ePos = L ∧
      xd.regs PackedZQReg.eM = rem ∧ xd.mem = x.mem := by
    clear he1 he2 he3 hA
    by_cases hlt : τ < n - L
    · refine WP.exists_execWithin ?_
      wram_exec [hc_n, hc_L, hc_tau, hlt, hfit.fit_n.of_le (by omega : n - L ≤ _)]
      exact ⟨by wram_simp [hc_ds], by wram_simp [hc_L], by wram_simp [hc_n], by wram_simp [hc_tau],
        by wram_simp [rem]; omega, by wram_simp [hc_arr], by wram_simp [hc_nw],
        by wram_simp [hc_etau], by wram_simp [hc_b], by wram_simp [hc_L],
        by wram_simp [rem]; omega, hc_mem⟩
    · refine WP.exists_execWithin ?_
      wram_exec [hc_n, hc_L, hc_tau, hlt, hf0, hfit.fit_n.of_le (by omega : n - L ≤ _)]
      exact ⟨by wram_simp [hc_ds], by wram_simp [hc_L], by wram_simp [hc_n], by wram_simp [hc_tau],
        by wram_simp [rem]; omega, by wram_simp [hc_arr], by wram_simp [hc_nw],
        by wram_simp [hc_etau], by wram_simp [hc_b], by wram_simp [hc_L],
        by wram_simp [rem]; omega, hc_mem⟩
  obtain ⟨xd, he4, hd_ds, hd_L, hd_n, hd_tau, hd_rem, hd_arr, hd_nw, hd_etau, hd_b, hd_pos, hd_m,
    hd_mem⟩ := hp4
  obtain ⟨xe, he5, ⟨he_out, he_mem, he_efr⟩, he_rfr⟩ :=
    ExecWithin.rename_post pzExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := rem) (S := S)
        (xd.comap pzExtMap) (by omega) (by omega) (le_of_lt hτb_lt_w) (min_le_left _ _) hS
        (by change xd.regs PackedZQReg.eNumW = numW; exact hd_nw)
        (by change xd.regs PackedZQReg.eTau = τ; exact hd_etau)
        (by change xd.regs PackedZQReg.eB = b; exact hd_b)
        (by change xd.regs PackedZQReg.eM = rem; exact hd_m)
        (by change Block.HoldsList (xd.regs PackedZQReg.eArr) _ xd.mem; rwa [hd_arr, hd_mem])
        (by change Fits w (xd.regs PackedZQReg.eArr + numW); rw [hd_arr]; exact hfit.fit_A)
        (by
          change Fits w (xd.regs PackedZQReg.ePos + 1)
          rw [hd_pos]; exact hfit.fit_n.of_le (by omega)))
  change xe.regs PackedZQReg.eOut = packChunk b S (xd.regs PackedZQReg.ePos) rem at he_out
  rw [hd_pos] at he_out
  have he_mem' : xe.mem = x.mem := he_mem.trans hd_mem
  have he_ds : xe.regs PackedZQReg.rDs = dsBase :=
    (he_rfr _ (pzExtMap_ne_low _ (by decide))).trans hd_ds
  have he_L : xe.regs PackedZQReg.rL = L := (he_rfr _ (pzExtMap_ne_low _ (by decide))).trans hd_L
  have he_n : xe.regs PackedZQReg.rN = n := (he_rfr _ (pzExtMap_ne_low _ (by decide))).trans hd_n
  have he_tau : xe.regs PackedZQReg.rTau = τ :=
    (he_rfr _ (pzExtMap_ne_low _ (by decide))).trans hd_tau
  have he_rem : xe.regs PackedZQReg.rRem = rem :=
    (he_rfr _ (pzExtMap_ne_low _ (by decide))).trans hd_rem
  have he_arr : xe.regs PackedZQReg.eArr = ptrA :=
    (show xe.regs PackedZQReg.eArr = xd.regs PackedZQReg.eArr from
      he_efr 0 (by decide)).trans hd_arr
  have he_nw : xe.regs PackedZQReg.eNumW = numW :=
    (show xe.regs PackedZQReg.eNumW = xd.regs PackedZQReg.eNumW from
      he_efr 1 (by decide)).trans hd_nw
  have he_etau : xe.regs PackedZQReg.eTau = τ :=
    (show xe.regs PackedZQReg.eTau = xd.regs PackedZQReg.eTau from
      he_efr 2 (by decide)).trans hd_etau
  have he_b : xe.regs PackedZQReg.eB = b :=
    (show xe.regs PackedZQReg.eB = xd.regs PackedZQReg.eB from he_efr 3 (by decide)).trans hd_b
  have he_m : xe.regs PackedZQReg.eM = rem :=
    (show xe.regs PackedZQReg.eM = xd.regs PackedZQReg.eM from he_efr 5 (by decide)).trans hd_m
  have hp6 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rChk ← PackedZQReg.eOut; PackedZQReg.rTmp0 ← #4;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
      PackedZQReg.rP0 ← *PackedZQReg.rTmp1 ]) xe x₁ 4 ∧
      x₁.regs PackedZQReg.rDs = dsBase ∧ x₁.regs PackedZQReg.rL = L ∧
      x₁.regs PackedZQReg.rN = n ∧ x₁.regs PackedZQReg.rTau = τ ∧
      x₁.regs PackedZQReg.rRem = rem ∧ x₁.regs PackedZQReg.rChk = packChunk b S L rem ∧
      x₁.regs PackedZQReg.rP0 = packChunk b S 0 τ ∧ x₁.regs PackedZQReg.eArr = ptrA ∧
      x₁.regs PackedZQReg.eNumW = numW ∧ x₁.regs PackedZQReg.eTau = τ ∧
      x₁.regs PackedZQReg.eB = b ∧ x₁.regs PackedZQReg.eM = rem ∧ x₁.mem = x.mem := by
    clear he1 he2 he3 he4 he5 he_efr he_rfr hA
    refine WP.exists_execWithin ?_
    wram_exec [he_ds, he_out, he_mem', hm4, hf4, hfit.fit_ds.of_le (by omega : dsBase + 4 ≤ _)]
    exact ⟨by wram_simp [he_ds], by wram_simp [he_L], by wram_simp [he_n], by wram_simp [he_tau],
      by wram_simp [he_rem], by wram_simp, by wram_simp, by wram_simp [he_arr],
      by wram_simp [he_nw], by wram_simp [he_etau], by wram_simp [he_b], by wram_simp [he_m],
      he_mem'⟩
  obtain ⟨x₁, he6, rest⟩ := hp6
  exact ⟨x₁, (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq he6))))).mono (by omega), rest⟩

private theorem queryShortCode_exec {w dsBase b τ bound L : ℕ} {S : List ℕ} (x₁ : Data 24)
    (hLn : L < S.length)
    (hrep : PackedZRepPrefix dsBase b τ bound S x₁.mem)
    (hfit : PackedZFits w dsBase b τ S x₁.mem)
    (hDs : x₁.regs PackedZQReg.rDs = dsBase)
    (hL : x₁.regs PackedZQReg.rL = L)
    (hRem : x₁.regs PackedZQReg.rRem = min τ (S.length - L))
    (hChk : x₁.regs PackedZQReg.rChk = packChunk b S L (min τ (S.length - L)))
    (hArr : x₁.regs PackedZQReg.eArr = x₁.mem (dsBase + 9))
    (hNumW : x₁.regs PackedZQReg.eNumW = (S.length + τ - 1) / τ)
    (hETau : x₁.regs PackedZQReg.eTau = τ)
    (hEB : x₁.regs PackedZQReg.eB = b)
    (hEM : x₁.regs PackedZQReg.eM = min τ (S.length - L))
    (hshort : min τ (S.length - L) < τ ∨
      packChunk b S L (min τ (S.length - L)) ≠ packChunk b S 0 τ) :
    ∃ y, ExecWithin w queryShortCode x₁ y 60 ∧
      y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
  set n := S.length
  set rem := min τ (n - L)
  set ptrA := x₁.mem (dsBase + 9)
  set ptrFd := x₁.mem (dsBase + 10)
  obtain ⟨hτ, h2τ, hb, hS, _, _, _, _, _, _, _, _, hA, hFd, _, _⟩ := hrep
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hfit.fit_fd.of_le (by omega))
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf10 : Fits w 10 := hfit.fit_ds.of_le (by omega)
  have h1 : ExecWithin (B := .standard) w (ram[ PackedZQReg.ePos ← #0 ]) x₁
      (x₁.set PackedZQReg.ePos 0) 1 := (Exec.const hf0).within
  set xa := x₁.set PackedZQReg.ePos 0
  obtain ⟨xb, he2, ⟨hb_out, hb_mem, _⟩, hb_rfr⟩ :=
    ExecWithin.rename_post pzExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := rem) (S := S)
        (xa.comap pzExtMap) (by omega) (by omega) (le_of_lt hτb_lt_w) (min_le_left _ _) hS
        (by change xa.regs PackedZQReg.eNumW = (n + τ - 1) / τ; simp +decide [xa, hNumW])
        (by change xa.regs PackedZQReg.eTau = τ; simp +decide [xa, hETau])
        (by change xa.regs PackedZQReg.eB = b; simp +decide [xa, hEB])
        (by change xa.regs PackedZQReg.eM = rem; simp +decide [xa, hEM])
        (by
          change Block.HoldsList (xa.regs PackedZQReg.eArr) _ xa.mem
          simpa +decide [xa, hArr, ptrA] using hA)
        (by
          have heq : xa.regs PackedZQReg.eArr = x₁.mem (dsBase + 9) := by
            simp +decide [xa, hArr, ptrA]
          change Fits w (xa.regs PackedZQReg.eArr + (n + τ - 1) / τ)
          rw [heq]; exact hfit.fit_A)
        (by
          have heq : xa.regs PackedZQReg.ePos = 0 := by simp +decide [xa]
          change Fits w (xa.regs PackedZQReg.ePos + 1)
          rw [heq]; exact hfit.fit_ds.of_le (by omega)))
  change xb.regs PackedZQReg.eOut = packChunk b S (xa.regs PackedZQReg.ePos) rem at hb_out
  have ha_pos : xa.regs PackedZQReg.ePos = 0 := by simp +decide [xa]
  rw [ha_pos] at hb_out
  have hb_mem' : xb.mem = x₁.mem := hb_mem
  have hb_ds : xb.regs PackedZQReg.rDs = dsBase :=
    (hb_rfr _ (pzExtMap_ne_low _ (by decide))).trans (by simp +decide [xa, hDs])
  have hb_L : xb.regs PackedZQReg.rL = L :=
    (hb_rfr _ (pzExtMap_ne_low _ (by decide))).trans (by simp +decide [xa, hL])
  have hb_rem : xb.regs PackedZQReg.rRem = rem :=
    (hb_rfr _ (pzExtMap_ne_low _ (by decide))).trans (by simp +decide [xa, hRem])
  have hb_chk : xb.regs PackedZQReg.rChk = packChunk b S L rem :=
    (hb_rfr _ (pzExtMap_ne_low _ (by decide))).trans (by simp +decide [xa, hChk])
  set u := packChunk b S L rem
  set v := packChunk b S 0 rem
  have hu_lt : u < 2 ^ (τ * b) := (packChunk_lt hS L rem).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (min_le_left _ _)))
  have hv_lt : v < 2 ^ (τ * b) := (packChunk_lt hS 0 rem).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (min_le_left _ _)))
  have hxor_lt : u ^^^ v < 2 ^ (τ * b) := Nat.xor_lt_two_pow hu_lt hv_lt
  have hfd_val : x₁.mem (ptrFd + (u ^^^ v)) = firstDiffFn b τ (u ^^^ v) := hFd _ hxor_lt
  have hlcp_eq : min rem (firstDiffFn b τ (u ^^^ v)) = List.lcpLen S (S.drop L) := by
    have hmin := min_firstDiffFn_xor_eq_lcpLen (b := b) (τ := τ) (m := rem) (pos₁ := L) (pos₂ := 0)
      (min_le_left _ _) hS (by omega) (by omega)
    rw [List.drop_zero, List.lcpLen_comm] at hmin
    rw [hmin]
    rcases hshort with hlt_τ | hne_p0
    · have hrem_eq : rem = n - L := by omega
      have hle : List.lcpLen S (S.drop L) ≤ n - L := by
        simpa only [List.length_drop] using List.lcpLen_le_length_right S (S.drop L)
      omega
    · by_cases hlt_τ : rem < τ
      · have hrem_eq : rem = n - L := by omega
        have hle : List.lcpLen S (S.drop L) ≤ n - L := by
          simpa only [List.length_drop] using List.lcpLen_le_length_right S (S.drop L)
        omega
      · have hrem_eq : rem = τ := by omega
        have hLτ : L + τ ≤ n := by omega
        have hnot_pref : ¬ (S.take τ <+: S.drop L) := by
          intro hp
          exact hne_p0 (by
            dsimp only [u]; rw [hrem_eq]
            exact (packChunk_eq_zero_iff_prefix_drop hS hLτ).mpr hp)
        have hlcp_lt : List.lcpLen S (S.drop L) < τ := by
          by_contra hge
          have htake := ((List.le_lcpLen_iff).mp (Nat.le_of_not_lt hge)).2.2
          have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
          exact hnot_pref (List.prefix_iff_eq_take.mpr (by rw [hlen]; exact htake))
        omega
  have hp3 : ∃ xc, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTmp0 ← PackedZQReg.rChk ^^^ PackedZQReg.eOut;
      PackedZQReg.rTmp1 ← #10;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp1;
      PackedZQReg.rTmp1 ← *PackedZQReg.rTmp1;
      PackedZQReg.rTmp0 ← PackedZQReg.rTmp1 + PackedZQReg.rTmp0 ]) xb xc 5 ∧
      xc.regs PackedZQReg.rDs = dsBase ∧ xc.regs PackedZQReg.rL = L ∧
      xc.regs PackedZQReg.rRem = rem ∧ xc.regs PackedZQReg.rTmp0 = ptrFd + (u ^^^ v) ∧
      xc.mem = x₁.mem := by
    clear h1 he2 hb_rfr hA
    have hfit_fd_xor : Fits w (x₁.mem (dsBase + 10) + (u ^^^ v)) :=
      hfit.fit_fd.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hb_chk, hb_out, hb_ds, hb_mem', hf10,
      hfit.fit_fd.of_le (by omega : u ^^^ v ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 10 ≤ _), hfit_fd_xor]
    exact ⟨by wram_simp [hb_ds], by wram_simp [hb_L], by wram_simp [hb_rem],
      by wram_simp [ptrFd], hb_mem'⟩
  obtain ⟨xc, he3, hc_ds, hc_L, hc_rem, hc_t0, hc_mem⟩ := hp3
  have hp4 : ∃ y, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rOut ← *PackedZQReg.rTmp0;
      if PackedZQReg.rRem < PackedZQReg.rOut then [ PackedZQReg.rOut ← PackedZQReg.rRem ]
      else [ PackedZQReg.rTmp0 ← #0 ] ]) xc y 5 ∧
      y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
    clear h1 he2 he3 hb_rfr hA
    by_cases hlt : rem < firstDiffFn b τ (u ^^^ v)
    · refine WP.exists_execWithin ?_
      wram_exec [hc_t0, hc_rem, hc_mem, hfd_val, hlt]
      exact ⟨by wram_simp [hc_ds], by wram_simp [hc_L], by wram_simp; omega, hc_mem⟩
    · refine WP.exists_execWithin ?_
      wram_exec [hc_t0, hc_rem, hc_mem, hfd_val, hlt, hf0]
      exact ⟨by wram_simp [hc_ds], by wram_simp [hc_L], by wram_simp; omega, hc_mem⟩
  obtain ⟨y, he4, rest⟩ := hp4
  exact ⟨y, (h1.seq (he2.seq (he3.seq he4))).mono (by omega), rest⟩

private theorem queryMode2Code_exec {w dsBase b τ bound L : ℕ} {S : List ℕ} (x₁ : Data 24)
    (hL1 : 1 ≤ L) (hLb : L < bound) (hLτ : L + τ ≤ S.length)
    (hpref : S.take τ <+: S.drop L)
    (hrep : PackedZRepPrefix dsBase b τ bound S x₁.mem)
    (hfit : PackedZFits w dsBase b τ S x₁.mem)
    (hmode2 : (if τ / 3 < minPeriod (S.take τ) then 0
               else if maxPeriodPrefixLen S (minPeriod (S.take τ)) = S.length then 1 else 2) = 2)
    (hDs : x₁.regs PackedZQReg.rDs = dsBase)
    (hL : x₁.regs PackedZQReg.rL = L)
    (hN : x₁.regs PackedZQReg.rN = S.length) :
    ∃ y, ExecWithin w queryMode2Code x₁ y 35 ∧
      y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set ptrArr := x₁.mem (dsBase + 11)
  obtain ⟨hτ, h2τ, _, _, _, _, _, hm3, _, _, hm6, hm7, _, _, _, hArr2⟩ := hrep
  change x₁.mem (dsBase + 3) = s at hm3
  change x₁.mem (dsBase + 6) = q at hm6
  change x₁.mem (dsBase + 7) = m₀ at hm7
  have hs_pos : 0 < s := by omega
  have hq_le : q ≤ s := by split_ifs at hmode2 <;> omega
  have hm0_lt : m₀ < n := by
    have hm0_le : m₀ ≤ n := maxPeriodPrefixLen_le_length (by
      have := minPeriod_add_maxBorderLen (S.take τ); simp only [List.length_take] at this; omega)
    split_ifs at hmode2 <;> omega
  obtain ⟨hnb_arr, hsp_arr⟩ := hArr2 hmode2
  have hk_lt : L / s < numBlk := by
    have h1 : L + s ≤ n + s - 1 := by omega
    have h2 := Nat.div_le_div_right (c := s) h1
    rw [Nat.add_div_right L hs_pos] at h2
    omega
  have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt hLτ hpref
  set nb := nextBreakFn S q s (L / s)
  set bL := nb + q
  have hbL_le_n : nb + q ≤ n := hb2.2.1
  have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
  have hnb_read : x₁.mem (ptrArr + L / s) = nb := hnb_arr (L / s) hk_lt
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hfit.fit_ds.of_le (by omega)
  have hf6 : Fits w 6 := hfit.fit_ds.of_le (by omega)
  have hf7 : Fits w 7 := hfit.fit_ds.of_le (by omega)
  have hf11 : Fits w 11 := hfit.fit_ds.of_le (by omega)
  have hp1 : ∃ xa, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTmp0 ← #3; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
      PackedZQReg.eB ← *PackedZQReg.rTmp1; PackedZQReg.rTmp0 ← #11;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
      PackedZQReg.eArr ← *PackedZQReg.rTmp1 ]) x₁ xa 6 ∧
      xa.regs PackedZQReg.rDs = dsBase ∧ xa.regs PackedZQReg.rL = L ∧
      xa.regs PackedZQReg.rN = n ∧ xa.regs PackedZQReg.eB = s ∧
      xa.regs PackedZQReg.eArr = ptrArr ∧ xa.mem = x₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hm3, hf3, hf11, hfit.fit_ds.of_le (by omega : dsBase + 3 ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 11 ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hL], by wram_simp [hN], by wram_simp,
      by wram_simp [ptrArr], rfl⟩
  obtain ⟨xa, he1, ha_ds, ha_L, ha_n, ha_s, ha_arr, ha_mem⟩ := hp1
  have hp2 : ∃ xb, ExecWithin (B := .standard) w (ram[
      PackedZQReg.ePos ← PackedZQReg.rL / PackedZQReg.eB;
      PackedZQReg.rTmp0 ← PackedZQReg.eArr + PackedZQReg.ePos;
      PackedZQReg.rTmp0 ← *PackedZQReg.rTmp0; PackedZQReg.rTmp1 ← #6;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp1;
      PackedZQReg.rTmp1 ← *PackedZQReg.rTmp1 ]) xa xb 6 ∧
      xb.regs PackedZQReg.rDs = dsBase ∧ xb.regs PackedZQReg.rL = L ∧
      xb.regs PackedZQReg.rN = n ∧ xb.regs PackedZQReg.eB = s ∧
      xb.regs PackedZQReg.eArr = ptrArr ∧ xb.regs PackedZQReg.ePos = L / s ∧
      xb.regs PackedZQReg.rTmp0 = nb ∧ xb.regs PackedZQReg.rTmp1 = q ∧ xb.mem = x₁.mem := by
    clear he1
    refine WP.exists_execWithin ?_
    wram_exec [ha_ds, ha_L, ha_s, ha_arr, ha_mem, hnb_read, hm6, hf6,
      hfit.fit_n.of_le (by have := Nat.div_le_self L s; omega : L / s ≤ _),
      hfit_arr'.of_le (by omega : ptrArr + L / s ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 6 ≤ _)]
    exact ⟨by wram_simp [ha_ds], by wram_simp [ha_L], by wram_simp [ha_n], by wram_simp [ha_s],
      by wram_simp [ha_arr], by wram_simp, by wram_simp, by wram_simp, ha_mem⟩
  obtain ⟨xb, he2, hb_ds, hb_L, hb_n, hb_s, hb_arr, hb_k, hb_nb, hb_q, hb_mem⟩ := hp2
  have hp3 : ∃ xc, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTmp0 ← PackedZQReg.rTmp0 + PackedZQReg.rTmp1;
      PackedZQReg.rTmp0 ← PackedZQReg.rTmp0 - PackedZQReg.rL;
      PackedZQReg.rTmp1 ← #7;
      PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp1;
      PackedZQReg.rTmp1 ← *PackedZQReg.rTmp1 ]) xb xc 5 ∧
      xc.regs PackedZQReg.rDs = dsBase ∧ xc.regs PackedZQReg.rL = L ∧
      xc.regs PackedZQReg.rN = n ∧ xc.regs PackedZQReg.eB = s ∧
      xc.regs PackedZQReg.eArr = ptrArr ∧ xc.regs PackedZQReg.ePos = L / s ∧
      xc.regs PackedZQReg.rTmp0 = bL - L ∧ xc.regs PackedZQReg.rTmp1 = m₀ ∧ xc.mem = x₁.mem := by
    clear he1 he2
    refine WP.exists_execWithin ?_
    wram_exec [hb_ds, hb_L, hb_nb, hb_q, hb_mem, hm7, hf7,
      hfit.fit_n.of_le (by omega : nb + q ≤ _),
      hfit.fit_n.of_le (by omega : nb + q - L ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 7 ≤ _)]
    exact ⟨by wram_simp [hb_ds], by wram_simp [hb_L], by wram_simp [hb_n], by wram_simp [hb_s],
      by wram_simp [hb_arr], by wram_simp [hb_k], by wram_simp [bL], by wram_simp, hb_mem⟩
  obtain ⟨xc, he3, hc_ds, hc_L, hc_n, hc_s, hc_arr, hc_k, hc_diff, hc_m0, hc_mem⟩ := hp3
  by_cases hlt1 : bL - L < m₀
  · have hcond : (Cond.lt PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xc := by
      simp only [Cond.holds_lt, hc_diff, hc_m0]; exact hlt1
    have hval : List.lcpLen S (S.drop L) = bL - L := hb2.2.2.1 hlt1
    have hcp : ExecWithin (B := .standard) w (ram[ PackedZQReg.rOut ← PackedZQReg.rTmp0 ]) xc
        (xc.set PackedZQReg.rOut (bL - L)) 1 := by
      have h := (Exec.copy (B := .standard) (w := w) (x := xc)
        (d := PackedZQReg.rOut) (s := PackedZQReg.rTmp0)).within
      simpa only [hc_diff] using h
    refine ⟨xc.set PackedZQReg.rOut (bL - L),
      (he1.seq (he2.seq (he3.seq (ExecWithin.branch_pos hcond hcp)))).mono (by omega),
      by simp +decide [hc_ds], by simp +decide [hc_L], by simp +decide [hval], hc_mem⟩
  · have hnc1 : ¬ (Cond.lt PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xc := by
      simp only [Cond.holds_lt, hc_diff, hc_m0]; exact hlt1
    by_cases hlt2 : m₀ < bL - L
    · have hcond2 : (Cond.lt PackedZQReg.rTmp1 PackedZQReg.rTmp0).Holds xc := by
        simp only [Cond.holds_lt, hc_diff, hc_m0]; exact hlt2
      have hval : List.lcpLen S (S.drop L) = m₀ := hb2.2.2.2.1 hlt2
      have hcp : ExecWithin (B := .standard) w (ram[ PackedZQReg.rOut ← PackedZQReg.rTmp1 ]) xc
          (xc.set PackedZQReg.rOut m₀) 1 := by
        have h := (Exec.copy (B := .standard) (w := w) (x := xc)
          (d := PackedZQReg.rOut) (s := PackedZQReg.rTmp1)).within
        simpa only [hc_m0] using h
      refine ⟨xc.set PackedZQReg.rOut m₀,
        (he1.seq (he2.seq (he3.seq (ExecWithin.branch_neg hnc1
          (ExecWithin.branch_pos hcond2 hcp))))).mono (by omega),
        by simp +decide [hc_ds], by simp +decide [hc_L], by simp +decide [hval], hc_mem⟩
    · have hnc2 : ¬ (Cond.lt PackedZQReg.rTmp1 PackedZQReg.rTmp0).Holds xc := by
        simp only [Cond.holds_lt, hc_diff, hc_m0]; exact hlt2
      have heq_m0 : nb + q - L = m₀ := by omega
      have hsp_read : x₁.mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L) :=
        hsp_arr L hL1 hLb hLτ hpref heq_m0
      have hp4 : ∃ xd, ExecWithin (B := .standard) w (ram[
          PackedZQReg.eNumW ← #1; PackedZQReg.rTmp0 ← PackedZQReg.rN + PackedZQReg.eB;
          PackedZQReg.rTmp0 ← PackedZQReg.rTmp0 - PackedZQReg.eNumW;
          PackedZQReg.rTmp0 ← PackedZQReg.rTmp0 / PackedZQReg.eB ]) xc xd 4 ∧
          xd.regs PackedZQReg.rDs = dsBase ∧ xd.regs PackedZQReg.rL = L ∧
          xd.regs PackedZQReg.eArr = ptrArr ∧ xd.regs PackedZQReg.ePos = L / s ∧
          xd.regs PackedZQReg.rTmp0 = numBlk ∧ xd.mem = x₁.mem := by
        clear he1 he2 he3
        refine WP.exists_execWithin ?_
        wram_exec [hc_n, hc_s, hf1, hfit.fit_n.of_le (by omega : n + s ≤ _),
          hfit.fit_n.of_le (by omega : n + s - 1 ≤ _),
          hfit.fit_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _)]
        exact ⟨by wram_simp [hc_ds], by wram_simp [hc_L], by wram_simp [hc_arr],
          by wram_simp [hc_k], by wram_simp [numBlk], hc_mem⟩
      obtain ⟨xd, he4, hd_ds, hd_L, hd_arr, hd_k, hd_nb, hd_mem⟩ := hp4
      have hp5 : ∃ y, ExecWithin (B := .standard) w (ram[
          PackedZQReg.rTmp1 ← PackedZQReg.eArr + PackedZQReg.rTmp0;
          PackedZQReg.rTmp1 ← PackedZQReg.rTmp1 + PackedZQReg.ePos;
          PackedZQReg.rOut ← *PackedZQReg.rTmp1 ]) xd y 3 ∧
          y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
          y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
        clear he1 he2 he3 he4
        refine WP.exists_execWithin ?_
        wram_exec [hd_arr, hd_nb, hd_k, hd_mem, hsp_read,
          hfit_arr'.of_le (by omega : ptrArr + numBlk ≤ _),
          hfit_arr'.of_le (by omega : ptrArr + numBlk + L / s ≤ _)]
        exact ⟨by wram_simp [hd_ds], by wram_simp [hd_L], by wram_simp, hd_mem⟩
      obtain ⟨y, he5, rest⟩ := hp5
      exact ⟨y, (he1.seq (he2.seq (he3.seq (ExecWithin.branch_neg hnc1
        (ExecWithin.branch_neg hnc2 (he4.seq he5)))))).mono (by omega), rest⟩

private theorem queryLongCode_exec {w dsBase b τ bound L : ℕ} {S : List ℕ} (x₁ : Data 24)
    (hL1 : 1 ≤ L) (hLb : L < bound) (hLτ : L + τ ≤ S.length)
    (hpref : S.take τ <+: S.drop L)
    (hrep : PackedZRepPrefix dsBase b τ bound S x₁.mem)
    (hfit : PackedZFits w dsBase b τ S x₁.mem)
    (hDs : x₁.regs PackedZQReg.rDs = dsBase)
    (hL : x₁.regs PackedZQReg.rL = L)
    (hN : x₁.regs PackedZQReg.rN = S.length) :
    ∃ y, ExecWithin w queryLongCode x₁ y 55 ∧
      y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
  set n := S.length
  set s := τ / 3
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set mode := if s < q then 0 else if m₀ = n then 1 else 2
  set ptrArr := x₁.mem (dsBase + 11)
  have hrep0 := hrep
  obtain ⟨hτ, h2τ, _, _, _, _, _, hm3, _, hm5, _, _, _, _, hArr0, _⟩ := hrep0
  change x₁.mem (dsBase + 3) = s at hm3
  change x₁.mem (dsBase + 5) = mode at hm5
  have hs_pos : 0 < s := by omega
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hfit.fit_ds.of_le (by omega)
  have hf5 : Fits w 5 := hfit.fit_ds.of_le (by omega)
  have hf11 : Fits w 11 := hfit.fit_ds.of_le (by omega)
  have hp0 : ∃ xa, ExecWithin (B := .standard) w (ram[
      PackedZQReg.rTmp0 ← #5; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
      PackedZQReg.rTmp0 ← *PackedZQReg.rTmp1; PackedZQReg.rTmp1 ← #0 ]) x₁ xa 4 ∧
      xa.regs PackedZQReg.rDs = dsBase ∧ xa.regs PackedZQReg.rL = L ∧
      xa.regs PackedZQReg.rN = n ∧ xa.regs PackedZQReg.rTmp0 = mode ∧
      xa.regs PackedZQReg.rTmp1 = 0 ∧ xa.mem = x₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hm5, hf0, hf5, hfit.fit_ds.of_le (by omega : dsBase + 5 ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hL], by wram_simp [hN], by wram_simp [mode],
      by wram_simp, rfl⟩
  obtain ⟨xa, he0, ha_ds, ha_L, ha_n, ha_mode, ha_t1, ha_mem⟩ := hp0
  by_cases hm0_eq : mode = 0
  · have hc0 : (Cond.eq PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xa := by
      simp only [Cond.holds_eq, ha_mode, ha_t1, hm0_eq]
    have hread : x₁.mem (ptrArr + L / s) = List.lcpLen S (S.drop L) :=
      hArr0 hm0_eq L hL1 hLb hLτ hpref
    have hk_lt : L / s < (n + s - 1) / s := by
      have h1 : L + s ≤ n + s - 1 := by omega
      have h2 := Nat.div_le_div_right (c := s) h1
      rw [Nat.add_div_right L hs_pos] at h2
      omega
    have hp1 : ∃ xb, ExecWithin (B := .standard) w (ram[
        PackedZQReg.rTmp0 ← #3; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp0;
        PackedZQReg.rTmp0 ← *PackedZQReg.rTmp1;
        PackedZQReg.rTmp0 ← PackedZQReg.rL / PackedZQReg.rTmp0 ]) xa xb 4 ∧
        xb.regs PackedZQReg.rDs = dsBase ∧ xb.regs PackedZQReg.rL = L ∧
        xb.regs PackedZQReg.rTmp0 = L / s ∧ xb.mem = x₁.mem := by
      clear he0
      refine WP.exists_execWithin ?_
      wram_exec [ha_ds, ha_L, ha_mem, hm3, hf3,
        hfit.fit_ds.of_le (by omega : dsBase + 3 ≤ _),
        hfit.fit_n.of_le (by have := Nat.div_le_self L s; omega : L / s ≤ _)]
      exact ⟨by wram_simp [ha_ds], by wram_simp [ha_L], by wram_simp, ha_mem⟩
    obtain ⟨xb, he1, hb_ds, hb_L, hb_k, hb_mem⟩ := hp1
    have hp2 : ∃ y, ExecWithin (B := .standard) w (ram[
        PackedZQReg.rTmp1 ← #11; PackedZQReg.rTmp1 ← PackedZQReg.rDs + PackedZQReg.rTmp1;
        PackedZQReg.rTmp1 ← *PackedZQReg.rTmp1;
        PackedZQReg.rTmp1 ← PackedZQReg.rTmp1 + PackedZQReg.rTmp0;
        PackedZQReg.rOut ← *PackedZQReg.rTmp1 ]) xb y 5 ∧
        y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
        y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
      clear he0 he1
      have hfit_arr' : Fits w (x₁.mem (dsBase + 11) + 2 * ((n + s - 1) / s)) := hfit.fit_arr
      have hfit_arr_k : Fits w (x₁.mem (dsBase + 11) + L / s) :=
        hfit_arr'.of_le (by omega)
      have hread' : x₁.mem (x₁.mem (dsBase + 11) + L / s) = List.lcpLen S (S.drop L) := hread
      refine WP.exists_execWithin ?_
      wram_exec [hb_ds, hb_k, hb_mem, hread', hf11,
        hfit.fit_ds.of_le (by omega : dsBase + 11 ≤ _), hfit_arr_k]
      exact ⟨by wram_simp [hb_ds], by wram_simp [hb_L], by wram_simp, hb_mem⟩
    obtain ⟨y, he2, rest⟩ := hp2
    exact ⟨y, (he0.seq (ExecWithin.branch_pos hc0 (he1.seq he2))).mono (by omega), rest⟩
  · have hnc0 : ¬ (Cond.eq PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xa := by
      simp only [Cond.holds_eq, ha_mode, ha_t1]; exact hm0_eq
    have hset1 : ExecWithin (B := .standard) w (ram[ PackedZQReg.rTmp1 ← #1 ]) xa
        (xa.set PackedZQReg.rTmp1 1) 1 := (Exec.const hf1).within
    set xb := xa.set PackedZQReg.rTmp1 1
    have hb_ds : xb.regs PackedZQReg.rDs = dsBase := by simp +decide [xb, ha_ds]
    have hb_L : xb.regs PackedZQReg.rL = L := by simp +decide [xb, ha_L]
    have hb_n : xb.regs PackedZQReg.rN = n := by simp +decide [xb, ha_n]
    have hb_mode : xb.regs PackedZQReg.rTmp0 = mode := by simp +decide [xb, ha_mode]
    have hb_t1 : xb.regs PackedZQReg.rTmp1 = 1 := by simp +decide [xb]
    have hb_mem : xb.mem = x₁.mem := ha_mem
    by_cases hm1_eq : mode = 1
    · have hc1 : (Cond.eq PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xb := by
        simp only [Cond.holds_eq, hb_mode, hb_t1, hm1_eq]
      have hq_le : q ≤ s := by dsimp only [mode] at hm1_eq; split_ifs at hm1_eq <;> omega
      have hfull : m₀ = n := by dsimp only [mode] at hm1_eq; split_ifs at hm1_eq <;> omega
      have hb1 := (branch2_mode1_lcp hτ (by omega) hq_le hfull).2.2 L hL1 (by omega)
      have hlcp_ge_τ : τ ≤ List.lcpLen S (S.drop L) := by
        rw [List.le_lcpLen_iff]
        have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
        exact ⟨by omega, by simp only [List.length_drop]; omega,
          by simpa only [hlen] using List.prefix_iff_eq_take.mp hpref⟩
      have hval : List.lcpLen S (S.drop L) = n - L := by
        split_ifs at hb1 with hdiv
        · exact hb1
        · omega
      have hsub : ∃ y, ExecWithin (B := .standard) w
          (ram[ PackedZQReg.rOut ← PackedZQReg.rN - PackedZQReg.rL ]) xb y 1 ∧
          y.regs PackedZQReg.rDs = dsBase ∧ y.regs PackedZQReg.rL = L ∧
          y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧ y.mem = x₁.mem := by
        clear he0 hset1
        refine WP.exists_execWithin ?_
        wram_exec [hb_n, hb_L, hfit.fit_n.of_le (by omega : n - L ≤ _)]
        exact ⟨by wram_simp [hb_ds], by wram_simp [hb_L], by wram_simp [hval], hb_mem⟩
      obtain ⟨y, he1, rest⟩ := hsub
      exact ⟨y, (he0.seq (ExecWithin.branch_neg hnc0
        (hset1.seq (ExecWithin.branch_pos hc1 he1)))).mono (by omega), rest⟩
    · have hnc1 : ¬ (Cond.eq PackedZQReg.rTmp0 PackedZQReg.rTmp1).Holds xb := by
        simp only [Cond.holds_eq, hb_mode, hb_t1]; exact hm1_eq
      have hm2_eq : mode = 2 := by
        dsimp only [mode] at hm0_eq hm1_eq ⊢
        split_ifs at hm0_eq hm1_eq ⊢ <;> omega
      obtain ⟨y, he2, hy_ds, hy_L, hy_out, hy_mem⟩ :=
        queryMode2Code_exec xb hL1 hLb hLτ hpref (hb_mem.symm ▸ hrep) (hb_mem.symm ▸ hfit)
          hm2_eq hb_ds hb_L hb_n
      exact ⟨y, (he0.seq (ExecWithin.branch_neg hnc0
        (hset1.seq (ExecWithin.branch_neg hnc1 he2)))).mono (by omega),
        hy_ds, hy_L, hy_out, hy_mem.trans hb_mem⟩

/-! ## Public `O(1)` Z-query execution theorems -/

/-- `queryPackedZCode` computes `List.lcpLen S (S.drop L)` in at most `150` Word-RAM instructions
without modifying memory, given `PackedZRepPrefix` valid up to `bound` and `1 ≤ L < bound`. -/
theorem queryPackedZCode_exec_prefix {w dsBase b τ bound L : ℕ} {S : List ℕ} (x : Data 24)
    (hL1 : 1 ≤ L) (hLn : L < S.length) (hLb : L < bound)
    (hrep : PackedZRepPrefix dsBase b τ bound S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hDs : x.regs PackedZQReg.rDs = dsBase)
    (hL : x.regs PackedZQReg.rL = L) :
    ∃ y, ExecWithin w queryPackedZCode x y 150 ∧
      y.regs PackedZQReg.rDs = dsBase ∧
      y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧
      y.mem = x.mem := by
  obtain ⟨x₁, he1, h1_ds, h1_L, h1_n, h1_tau, h1_rem, h1_chk, h1_p0, h1_arr, h1_nw, h1_etau, h1_b,
    h1_m, h1_mem⟩ := queryHeaderCode_exec x hL1 hLn hrep hfit hDs hL
  have hrep1 : PackedZRepPrefix dsBase b τ bound S x₁.mem := h1_mem.symm ▸ hrep
  have hfit1 : PackedZFits w dsBase b τ S x₁.mem := h1_mem.symm ▸ hfit
  by_cases hlt : min τ (S.length - L) < τ
  · have hc : (Cond.lt PackedZQReg.rRem PackedZQReg.rTau).Holds x₁ := by
      simp only [Cond.holds_lt, h1_rem, h1_tau]; exact hlt
    obtain ⟨y, he2, hy_ds, hy_L, hy_out, hy_mem⟩ :=
      queryShortCode_exec x₁ hLn hrep1 hfit1 h1_ds h1_L h1_rem h1_chk (h1_mem.symm ▸ h1_arr)
        h1_nw h1_etau h1_b h1_m (Or.inl hlt)
    exact ⟨y, (he1.seq (ExecWithin.branch_pos hc he2)).mono (by omega),
      hy_ds, hy_L, hy_out, hy_mem.trans h1_mem⟩
  · have hnc : ¬ (Cond.lt PackedZQReg.rRem PackedZQReg.rTau).Holds x₁ := by
      simp only [Cond.holds_lt, h1_rem, h1_tau]; exact hlt
    have hrem_eq : min τ (S.length - L) = τ := by omega
    have hLτ : L + τ ≤ S.length := by omega
    by_cases hchk : packChunk b S L (min τ (S.length - L)) = packChunk b S 0 τ
    · have hceq : (Cond.eq PackedZQReg.rChk PackedZQReg.rP0).Holds x₁ := by
        simp only [Cond.holds_eq, h1_chk, h1_p0, hchk]
      have hS := hrep.2.2.2.1
      have hpref : S.take τ <+: S.drop L :=
        (packChunk_eq_zero_iff_prefix_drop hS hLτ).mp (by rwa [hrem_eq] at hchk)
      obtain ⟨y, he2, hy_ds, hy_L, hy_out, hy_mem⟩ :=
        queryLongCode_exec x₁ hL1 hLb hLτ hpref hrep1 hfit1 h1_ds h1_L h1_n
      exact ⟨y, (he1.seq (ExecWithin.branch_neg hnc (ExecWithin.branch_pos hceq he2))).mono
        (by omega), hy_ds, hy_L, hy_out, hy_mem.trans h1_mem⟩
    · have hnceq : ¬ (Cond.eq PackedZQReg.rChk PackedZQReg.rP0).Holds x₁ := by
        simp only [Cond.holds_eq, h1_chk, h1_p0]; exact hchk
      obtain ⟨y, he2, hy_ds, hy_L, hy_out, hy_mem⟩ :=
        queryShortCode_exec x₁ hLn hrep1 hfit1 h1_ds h1_L h1_rem h1_chk (h1_mem.symm ▸ h1_arr)
          h1_nw h1_etau h1_b h1_m (Or.inr hchk)
      exact ⟨y, (he1.seq (ExecWithin.branch_neg hnc (ExecWithin.branch_neg hnceq he2))).mono
        (by omega), hy_ds, hy_L, hy_out, hy_mem.trans h1_mem⟩

/-- `queryPackedZCode` answers `List.lcpLen S (S.drop L)` for any `1 ≤ L < |S|` in at most `150`
Word-RAM instructions without modifying memory, given a complete `PackedZRep`. -/
theorem queryPackedZCode_exec {w dsBase b τ L : ℕ} {S : List ℕ} (x : Data 24)
    (hL1 : 1 ≤ L) (hLn : L < S.length)
    (hrep : PackedZRep dsBase b τ S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hDs : x.regs PackedZQReg.rDs = dsBase)
    (hL : x.regs PackedZQReg.rL = L) :
    ∃ y, ExecWithin w queryPackedZCode x y 150 ∧
      y.regs PackedZQReg.rDs = dsBase ∧
      y.regs PackedZQReg.rL = L ∧
      y.regs PackedZQReg.rOut = List.lcpLen S (S.drop L) ∧
      y.mem = x.mem :=
  queryPackedZCode_exec_prefix x hL1 hLn hLn hrep.1 hfit hDs hL

end Papers.arxiv_2411_03784
