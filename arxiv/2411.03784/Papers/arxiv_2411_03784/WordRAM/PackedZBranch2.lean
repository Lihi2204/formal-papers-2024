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

public import Papers.arxiv_2411_03784.WordRAM.PackedZBr2Special

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Packed Z-Structure Construction: Branch 2 Mode 2 Period Extraction (`br2TruncPeriodCode`)

This module implements and verifies `br2TruncPeriodCode`, evaluating all three Branch 2 Mode 2
period candidate classes — Case (i) `[pStart, pStart + q)`, Case (ii) `n - m₀`, and Case (iii)
special positions — and storing the exact truncated minimum period at `mem[dsBase + 8]` in
`O(n / τ + τ)` Word-RAM time.

## Main definitions

* `Papers.arxiv_2411_03784.Br2PerReg`, `Papers.arxiv_2411_03784.br2TruncPeriodCode`:
  `O(n / τ + τ)`-time truncated minimum period extractor for Branch 2 Mode 2.

## Main results

* `Papers.arxiv_2411_03784.br2TruncPeriodCode_exec`: proves exact truncated minimum period
  extraction in `≤ 110 * numBlk + 85 * τ + 220` steps.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Step 3: `O(n / τ + τ)` Branch 2 Mode 2 truncated minimum period (`br2TruncPeriodCode`) -/

namespace Br2PerReg

/-- Input: `dsBase` (writes `mem[dsBase + 8]`). -/
abbrev rDs : Fin 38 := 0
/-- Input: rightmost `q`-break `lastBreakFn S q`. -/
abbrev rLastBrk : Fin 38 := 1
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 38 := 2
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 38 := 3
/-- Input: base of `nextBreak[0..numBlk)` + `specialZ[0..numBlk)` (`mem[dsBase + 11]`). -/
abbrev rArr : Fin 38 := 4
private abbrev rBest : Fin 38 := 5
private abbrev rHalf : Fin 38 := 6
private abbrev rS : Fin 38 := 7
private abbrev rNumBlk : Fin 38 := 8
private abbrev rQ : Fin 38 := 9
private abbrev rM0 : Fin 38 := 10
private abbrev rK : Fin 38 := 11
private abbrev rPos : Fin 38 := 12
private abbrev rPStart : Fin 38 := 13
private abbrev c0 : Fin 38 := 14
private abbrev c1 : Fin 38 := 15
private abbrev c2 : Fin 38 := 16
private abbrev c3 : Fin 38 := 17
private abbrev c4 : Fin 38 := 18
private abbrev c5 : Fin 38 := 19
private abbrev c6 : Fin 38 := 20
private abbrev c7 : Fin 38 := 21
private abbrev c9 : Fin 38 := 23

end Br2PerReg

private def br2PSubMap (r : Fin 24) : Fin 38 := ⟨r.val + 14, by omega⟩
private def br2PExtMap (r : Fin 14) : Fin 38 := ⟨r.val + 14, by omega⟩

private theorem br2PSubMap_inj : Function.Injective br2PSubMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br2PSubMap] at this; omega)

private theorem br2PExtMap_inj : Function.Injective br2PExtMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br2PExtMap] at this; omega)

private theorem br2PSubMap_ne_low (r : Fin 38) (hr : r.val < 14) :
    ∀ j : Fin 24, br2PSubMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br2PSubMap] at this; omega

private theorem br2PExtMap_ne_low (r : Fin 38) (hr : r.val < 14) :
    ∀ j : Fin 14, br2PExtMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br2PExtMap] at this; omega

/-- Helper: sets `c7 = 1` iff `extractPacked(A, rPos, τ) = mem[dsBase + 4]`. -/
private def br2PMatchP0 : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ c9 ← #9; c9 ← rDs + c9; c0 ← *c9; c1 ← #1; c2 ← rN + rTau; c2 ← c2 - c1 ])
    (.seq (ram[ c1 ← c2 / rTau; c2 ← rTau; c9 ← #1; c9 ← rDs + c9; c3 ← *c9;
                c4 ← rPos; c5 ← rTau ])
      (.seq (extractPackedCode.rename br2PExtMap)
        (ram[ c9 ← #4; c9 ← rDs + c9; c0 ← *c9;
              if c6 = c0 then [ c7 ← #1 ] else [ c7 ← #0 ] ])))

private def br2PerCase1Body : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ rPos ← rPStart + rK ])
    (.seq (.branch (.lt rHalf rPos)
        (ram[ c0 ← #0 ])
        (.branch (.lt rPos rBest)
          (.seq br2PMatchP0 (ram[ c0 ← #0; if c0 < c7 then [ rBest ← rPos ] else [ c0 ← #0 ] ]))
          (ram[ c0 ← #0 ])))
      (ram[ c0 ← #1; rK ← rK + c0 ]))

private def br2PerCase1Code : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ c0 ← #1; rPStart ← rLastBrk + c0; c1 ← rN - rM0; c1 ← c1 + c0;
             if rPStart < c1 then [ rPStart ← c1 ] else [ c0 ← #0 ]; rK ← #0 ])
    (.loop (.lt rK rQ) br2PerCase1Body)

private def br2PerCase2Code : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ rPos ← rN - rM0 ])
    (.branch (.lt rHalf rPos)
      (ram[ c0 ← #0 ])
      (.branch (.lt rPos rBest)
        (.seq (ram[ c0 ← rDs; c1 ← rPos ])
          (.seq (queryPackedZCode.rename br2PSubMap)
            (ram[ if c2 = rM0 then [ rBest ← rPos ] else [ c0 ← #0 ] ])))
        (ram[ c0 ← #0 ])))

private def br2PerCase3Check : Code .standard 38 :=
  open Br2PerReg in
  .seq br2PMatchP0
    (ram[ c0 ← #0;
          if c0 < c7 then [ c9 ← rArr + rNumBlk; c9 ← c9 + rK; c2 ← *c9; c3 ← rN - rPos;
                            if c2 = c3 then [ rBest ← rPos ] else [ c0 ← #0 ] ]
          else [ c0 ← #0 ] ])

private def br2PerCase3Body : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ c0 ← rArr + rK; c0 ← *c0; c0 ← c0 + rQ ])
    (.seq (.branch (.lt c0 rM0)
        (ram[ c0 ← #0 ])
        (.seq (ram[ rPos ← c0 - rM0; c1 ← #0 ])
          (.branch (.lt c1 rPos)
            (.branch (.lt rHalf rPos)
              (ram[ c0 ← #0 ])
              (.branch (.lt rPos rBest)
                (.seq (ram[ c1 ← rPos / rS ])
                  (.branch (.eq c1 rK) br2PerCase3Check (ram[ c0 ← #0 ])))
                (ram[ c0 ← #0 ])))
            (ram[ c0 ← #0 ]))))
      (ram[ c0 ← #1; rK ← rK + c0 ]))

private def br2PerCase3Code : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ rK ← #0 ]) (.loop (.lt rK rNumBlk) br2PerCase3Body)

/-- Computes the exact truncated minimum period (`minPeriod S` if `2 * minPeriod S ≤ |S|`, else
`|S|`) for Branch 2 Mode 2 and stores it at `mem[dsBase + 8]` in `O(n / τ + τ)` Word-RAM time. -/
def br2TruncPeriodCode : Code .standard 38 :=
  open Br2PerReg in
  .seq (ram[ c0 ← #2; rHalf ← rN / c0; rBest ← rN; c0 ← #3; c0 ← rDs + c0; rS ← *c0;
             c0 ← #1; rNumBlk ← rN + rS; rNumBlk ← rNumBlk - c0; rNumBlk ← rNumBlk / rS ])
    (.seq (ram[ c0 ← #6; c0 ← rDs + c0; rQ ← *c0; c0 ← #7; c0 ← rDs + c0; rM0 ← *c0 ])
      (.seq br2PerCase1Code
        (.seq br2PerCase2Code
          (.seq br2PerCase3Code
            (ram[ c0 ← #8; c0 ← rDs + c0; *c0 ← rBest ])))))

private theorem br2PMatchP0_exec {w dsBase b τ pos : ℕ} {S : List ℕ} (z : Data 38)
    (hrep : PackedZRepPrefix dsBase b τ S.length S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2PerReg.rDs = dsBase) (hN : z.regs Br2PerReg.rN = S.length)
    (hT : z.regs Br2PerReg.rTau = τ) (hPos : z.regs Br2PerReg.rPos = pos)
    (hpos_τ : pos + τ ≤ S.length) :
    ∃ z', ExecWithin w br2PMatchP0 z z' 65 ∧
      (∀ r : Fin 38, r.val < 14 → z'.regs r = z.regs r) ∧
      z'.regs Br2PerReg.c7 = (if S.take τ <+: S.drop pos then 1 else 0) ∧
      z'.mem = z.mem := by
  set n := S.length
  set numW := (n + τ - 1) / τ
  set ptrA := z.mem (dsBase + 9)
  obtain ⟨hτ, h2τ, hb, hS, _, hm1, _, _, hm4, _, _, _, hA, _, _, _⟩ := hrep
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hfit.fit_fd.of_le (by omega))
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf4 : Fits w 4 := hfit.fit_ds.of_le (by omega)
  have hf9 : Fits w 9 := hfit.fit_ds.of_le (by omega)
  have hp1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c9 ← #9; Br2PerReg.c9 ← Br2PerReg.rDs + Br2PerReg.c9; Br2PerReg.c0 ← *Br2PerReg.c9;
      Br2PerReg.c1 ← #1; Br2PerReg.c2 ← Br2PerReg.rN + Br2PerReg.rTau;
      Br2PerReg.c2 ← Br2PerReg.c2 - Br2PerReg.c1 ]) z z₁ 6 ∧
      (∀ r : Fin 38, r.val < 14 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2PerReg.c0 = ptrA ∧ z₁.regs Br2PerReg.c2 = n + τ - 1 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hT, hf1, hf9, hfit.fit_ds.of_le (by omega : dsBase + 9 ≤ _),
      hfit.fit_n.of_le (by omega : n + τ ≤ _), hfit.fit_n.of_le (by omega : n + τ - 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrA], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c2, h1_mem⟩ := hp1
  have hp2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c1 ← Br2PerReg.c2 / Br2PerReg.rTau; Br2PerReg.c2 ← Br2PerReg.rTau;
      Br2PerReg.c9 ← #1; Br2PerReg.c9 ← Br2PerReg.rDs + Br2PerReg.c9; Br2PerReg.c3 ← *Br2PerReg.c9;
      Br2PerReg.c4 ← Br2PerReg.rPos; Br2PerReg.c5 ← Br2PerReg.rTau ]) z₁ z₂ 7 ∧
      (∀ r : Fin 38, r.val < 14 → z₂.regs r = z.regs r) ∧
      z₂.regs Br2PerReg.c0 = ptrA ∧ z₂.regs Br2PerReg.c1 = numW ∧
      z₂.regs Br2PerReg.c2 = τ ∧ z₂.regs Br2PerReg.c3 = b ∧
      z₂.regs Br2PerReg.c4 = pos ∧ z₂.regs Br2PerReg.c5 = τ ∧ z₂.mem = z.mem := by
    clear he1 hA
    have h1_ds := (h1_fr _ (by decide)).trans hDs
    have h1_t := (h1_fr _ (by decide)).trans hT
    have h1_p := (h1_fr _ (by decide)).trans hPos
    refine WP.exists_execWithin ?_
    wram_exec [h1_c2, h1_ds, h1_t, h1_p, h1_mem, hm1, hf1,
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h1_c0], by wram_simp [numW], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, h1_mem⟩
    have h := h1_fr r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z₂, he2, h2_fr, h2_c0, h2_c1, h2_c2, h2_c3, h2_c4, h2_c5, h2_mem⟩ := hp2
  obtain ⟨z₃, he3, ⟨h3_c6, h3_mem, _⟩, h3_rfr⟩ :=
    ExecWithin.rename_post br2PExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := τ) (S := S)
        (z₂.comap br2PExtMap) (by omega) hb (le_of_lt hτb_lt_w) le_rfl hS
        (by change z₂.regs Br2PerReg.c1 = numW; exact h2_c1)
        (by change z₂.regs Br2PerReg.c2 = τ; exact h2_c2)
        (by change z₂.regs Br2PerReg.c3 = b; exact h2_c3)
        (by change z₂.regs Br2PerReg.c5 = τ; exact h2_c5)
        (by change Block.HoldsList (z₂.regs Br2PerReg.c0) _ z₂.mem; rwa [h2_c0, h2_mem])
        (by change Fits w (z₂.regs Br2PerReg.c0 + numW); rw [h2_c0]; exact hfit.fit_A)
        (by change Fits w (z₂.regs Br2PerReg.c4 + 1); rw [h2_c4]
            exact hfit.fit_n.of_le (by omega)))
  change z₃.regs Br2PerReg.c6 = packChunk b S (z₂.regs Br2PerReg.c4) τ at h3_c6
  rw [h2_c4] at h3_c6
  have h3_low : ∀ r : Fin 38, r.val < 14 → z₃.regs r = z.regs r := fun r hr ↦
    (h3_rfr r (br2PExtMap_ne_low r hr)).trans (h2_fr r hr)
  have h3_mem' : z₃.mem = z.mem := h3_mem.trans h2_mem
  have hiff := packChunk_eq_pattern_iff hS hpos_τ
  have hp4 : ∃ z', ExecWithin (B := .standard) w (ram[
      Br2PerReg.c9 ← #4; Br2PerReg.c9 ← Br2PerReg.rDs + Br2PerReg.c9; Br2PerReg.c0 ← *Br2PerReg.c9;
      if Br2PerReg.c6 = Br2PerReg.c0 then [ Br2PerReg.c7 ← #1 ]
      else [ Br2PerReg.c7 ← #0 ] ]) z₃ z' 7 ∧
      (∀ r : Fin 38, r.val < 14 → z'.regs r = z.regs r) ∧
      z'.regs Br2PerReg.c7 = (if S.take τ <+: S.drop pos then 1 else 0) ∧
      z'.mem = z.mem := by
    clear he1 he2 he3 h3_rfr hA
    have h3_ds := (h3_low _ (by decide)).trans hDs
    by_cases hmat : packChunk b S pos τ = packChunk b S 0 τ
    · have hpr : S.take τ <+: S.drop pos := hiff.mp hmat
      refine WP.exists_execWithin ?_
      wram_exec [h3_ds, h3_c6, h3_mem', hm4, hmat, hf1, hf4,
        hfit.fit_ds.of_le (by omega : dsBase + 4 ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [hpr], h3_mem'⟩
      have h := h3_low r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    · have hnpr : ¬ (S.take τ <+: S.drop pos) := fun h ↦ hmat (hiff.mpr h)
      refine WP.exists_execWithin ?_
      wram_exec [h3_ds, h3_c6, h3_mem', hm4, hmat, hf0, hf4,
        hfit.fit_ds.of_le (by omega : dsBase + 4 ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [hnpr], h3_mem'⟩
      have h := h3_low r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z', he4, rest⟩ := hp4
  exact ⟨z', (he1.seq (he2.seq (he3.seq he4))).mono (by omega), rest⟩

private theorem br2PerCase1Code_exec {w dsBase b τ : ℕ} {S : List ℕ} (z : Data 38)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ S.length S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2PerReg.rDs = dsBase)
    (hLB : z.regs Br2PerReg.rLastBrk = lastBreakFn S (minPeriod (S.take τ)))
    (hN : z.regs Br2PerReg.rN = S.length) (hT : z.regs Br2PerReg.rTau = τ)
    (_hArr : z.regs Br2PerReg.rArr = z.mem (dsBase + 11))
    (hBest : z.regs Br2PerReg.rBest = S.length)
    (hHalf : z.regs Br2PerReg.rHalf = S.length / 2)
    (_hS_r : z.regs Br2PerReg.rS = τ / 3)
    (_hNB : z.regs Br2PerReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hQ_r : z.regs Br2PerReg.rQ = minPeriod (S.take τ))
    (hM0_r : z.regs Br2PerReg.rM0 = maxPeriodPrefixLen S (minPeriod (S.take τ))) :
    let q := minPeriod (S.take τ)
    let m₀ := maxPeriodPrefixLen S q
    ∃ z', ExecWithin w br2PerCase1Code z z' (80 * q + 15) ∧
      (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
      z'.regs Br2PerReg.rBest ≤ S.length ∧
      (z'.regs Br2PerReg.rBest < S.length → 0 < z'.regs Br2PerReg.rBest ∧
        2 * z'.regs Br2PerReg.rBest ≤ S.length ∧ IsPeriod S (z'.regs Br2PerReg.rBest)) ∧
      (∀ p, 1 ≤ p → 2 * p ≤ S.length → S.length - m₀ < p → IsPeriod S p →
        z'.regs Br2PerReg.rBest ≤ p) ∧
      z'.mem = z.mem := by
  set n := S.length
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set pStart := max (lastBreakFn S q + 1) (n - m₀ + 1)
  have hτ : 3 ≤ τ := hrep.1
  have h2τ : 2 * τ ≤ n := hrep.2.1
  have hq_pos : 0 < q := minPeriod_pos (by simp only [List.length_take]; omega)
  have hm0_pos : 1 ≤ m₀ := by have := le_maxPeriodPrefixLen S q; omega
  have hlast_lt : lastBreakFn S q < n - q := (lastBreakFn_spec (by omega) hm0_lt).1
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  let I (u : Data 38) : Prop :=
    (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → u.regs r = z.regs r) ∧
    u.regs Br2PerReg.rPStart = pStart ∧ u.regs Br2PerReg.rK ≤ q ∧
    u.regs Br2PerReg.rBest ≤ n ∧
    (u.regs Br2PerReg.rBest < n → 0 < u.regs Br2PerReg.rBest ∧
      2 * u.regs Br2PerReg.rBest ≤ n ∧ IsPeriod S (u.regs Br2PerReg.rBest)) ∧
    (∀ r < u.regs Br2PerReg.rK, 2 * (pStart + r) ≤ n → S.take τ <+: S.drop (pStart + r) →
      u.regs Br2PerReg.rBest ≤ pStart + r) ∧
    u.mem = z.mem
  let Φ (u : Data 38) : ℕ := 80 * (q - u.regs Br2PerReg.rK)
  have hinit : ∃ u₀, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c0 ← #1; Br2PerReg.rPStart ← Br2PerReg.rLastBrk + Br2PerReg.c0;
      Br2PerReg.c1 ← Br2PerReg.rN - Br2PerReg.rM0; Br2PerReg.c1 ← Br2PerReg.c1 + Br2PerReg.c0;
      if Br2PerReg.rPStart < Br2PerReg.c1 then [ Br2PerReg.rPStart ← Br2PerReg.c1 ]
      else [ Br2PerReg.c0 ← #0 ]; Br2PerReg.rK ← #0 ]) z u₀ 10 ∧
      I u₀ ∧ u₀.regs Br2PerReg.rK = 0 := by
    by_cases hlt : lastBreakFn S q + 1 < n - m₀ + 1 <;> refine WP.exists_execWithin ?_
    · wram_exec [hLB, hN, hM0_r, hlt, hf0, hf1,
        hfit.fit_n.of_le (by omega : lastBreakFn S q + 1 ≤ _),
        hfit.fit_n.of_le (by omega : n - m₀ ≤ _), hfit.fit_n.of_le (by omega : n - m₀ + 1 ≤ _)]
      refine ⟨⟨fun r hr _ ↦ ?_, by wram_simp [pStart]; omega, by wram_simp; exact Nat.zero_le _,
        by wram_simp [hBest]; exact le_rfl, fun h ↦ by wram_simp [hBest] at h,
        fun _ hr ↦ by wram_simp at hr, rfl⟩, by wram_simp⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    · wram_exec [hLB, hN, hM0_r, hlt, hf0, hf1,
        hfit.fit_n.of_le (by omega : lastBreakFn S q + 1 ≤ _),
        hfit.fit_n.of_le (by omega : n - m₀ ≤ _), hfit.fit_n.of_le (by omega : n - m₀ + 1 ≤ _)]
      refine ⟨⟨fun r hr _ ↦ ?_, by wram_simp [pStart]; omega, by wram_simp; exact Nat.zero_le _,
        by wram_simp [hBest]; exact le_rfl, fun h ↦ by wram_simp [hBest] at h,
        fun _ hr ↦ by wram_simp at hr, rfl⟩, by wram_simp⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨u₀, he_init, hIu₀, hu₀_k⟩ := hinit
  have hstep : ∀ u, I u → (Cond.lt Br2PerReg.rK Br2PerReg.rQ).Holds u →
      ∃ u' T, ExecWithin w br2PerCase1Body u u' T ∧ I u' ∧ T + 2 + Φ u' ≤ Φ u := by
    rintro u ⟨hu_fr, hu_ps, hu_kle, hu_ble, hu_val, hu_min, hu_mem⟩ hc
    have hu_q := (hu_fr _ (by decide) (by decide)).trans hQ_r
    have hu_half := (hu_fr _ (by decide) (by decide)).trans hHalf
    set kv := u.regs Br2PerReg.rK
    set best := u.regs Br2PerReg.rBest
    have hk_lt : kv < q := by simpa only [Cond.holds_lt, hu_q] using hc
    set pos := pStart + kv
    have hs1 : ∃ u₁, ExecWithin (B := .standard) w
        (ram[ Br2PerReg.rPos ← Br2PerReg.rPStart + Br2PerReg.rK ]) u u₁ 1 ∧
        (∀ r : Fin 38, r.val < 12 → u₁.regs r = u.regs r) ∧
        u₁.regs Br2PerReg.rPStart = pStart ∧ u₁.regs Br2PerReg.rPos = pos ∧ u₁.mem = z.mem := by
      have hk_eq : u.regs Br2PerReg.rK = kv := rfl
      refine WP.exists_execWithin ?_
      wram_exec [hu_ps, hk_eq, hfit.fit_n.of_le (by omega : pStart + kv ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [hu_ps], by wram_simp [pos], hu_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨u₁, he1, h1_fr, h1_ps, h1_pos, h1_mem⟩ := hs1
    have h1_half : u₁.regs Br2PerReg.rHalf = n / 2 := (h1_fr _ (by decide)).trans hu_half
    have h1_best : u₁.regs Br2PerReg.rBest = best := h1_fr _ (by decide)
    have h1_k : u₁.regs Br2PerReg.rK = kv := h1_fr _ (by decide)
    have hnoop : ExecWithin (B := .standard) w (ram[ Br2PerReg.c0 ← #0 ]) u₁
        (u₁.set Br2PerReg.c0 0) 1 := (Exec.const hf0).within
    have hmid : ∃ u₂, ExecWithin w
        (.branch (.lt Br2PerReg.rHalf Br2PerReg.rPos)
          (ram[ Br2PerReg.c0 ← #0 ])
          (.branch (.lt Br2PerReg.rPos Br2PerReg.rBest)
            (.seq br2PMatchP0 (ram[ Br2PerReg.c0 ← #0;
              if Br2PerReg.c0 < Br2PerReg.c7 then [ Br2PerReg.rBest ← Br2PerReg.rPos ]
              else [ Br2PerReg.c0 ← #0 ] ]))
            (ram[ Br2PerReg.c0 ← #0 ]))) u₁ u₂ 74 ∧
        (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → u₂.regs r = z.regs r) ∧
        u₂.regs Br2PerReg.rPStart = pStart ∧ u₂.regs Br2PerReg.rK = kv ∧
        u₂.regs Br2PerReg.rBest ≤ n ∧
        (u₂.regs Br2PerReg.rBest < n → 0 < u₂.regs Br2PerReg.rBest ∧
          2 * u₂.regs Br2PerReg.rBest ≤ n ∧ IsPeriod S (u₂.regs Br2PerReg.rBest)) ∧
        (∀ r < kv + 1, 2 * (pStart + r) ≤ n → S.take τ <+: S.drop (pStart + r) →
          u₂.regs Br2PerReg.rBest ≤ pStart + r) ∧ u₂.mem = z.mem := by
      clear he1
      by_cases hgt_h : n / 2 < pos
      · have hc1 : (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds u₁ := by
          simp only [Cond.holds_lt, h1_half, h1_pos]; exact hgt_h
        refine ⟨u₁.set Br2PerReg.c0 0, (ExecWithin.branch_pos hc1 hnoop).mono (by omega),
          fun r hr hne ↦ by
            rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
            exact (h1_fr r (by omega)).trans (hu_fr r hr hne),
          by simp +decide [h1_ps], by simp +decide [h1_k],
          by simp +decide [h1_best, hu_ble], by simpa +decide [h1_best] using hu_val,
          fun r hr h2p hpr ↦ by
            simp only [Data.set_regs,
              Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h1_best]
            by_cases hrk : r < kv
            · exact hu_min r hrk h2p hpr
            · have : r = kv := by omega
              subst this; omega,
          by simp [h1_mem]⟩
      · have hnc1 : ¬ (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds u₁ := by
          simp only [Cond.holds_lt, h1_half, h1_pos]; exact hgt_h
        by_cases hlt_b : pos < best
        · have hc2 : (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds u₁ := by
            simp only [Cond.holds_lt, h1_pos, h1_best]; exact hlt_b
          obtain ⟨uₐ, heM, ha_fr, ha_c7, ha_mem⟩ :=
            br2PMatchP0_exec u₁ (h1_mem.symm ▸ hrep) (h1_mem.symm ▸ hfit)
              ((h1_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hDs))
              ((h1_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hN))
              ((h1_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hT))
              h1_pos (by omega)
          have ha_pos : uₐ.regs Br2PerReg.rPos = pos := (ha_fr _ (by decide)).trans h1_pos
          have ha_best : uₐ.regs Br2PerReg.rBest = best := (ha_fr _ (by decide)).trans h1_best
          have hs_upd : ∃ u₂, ExecWithin (B := .standard) w (ram[
              Br2PerReg.c0 ← #0;
              if Br2PerReg.c0 < Br2PerReg.c7 then [ Br2PerReg.rBest ← Br2PerReg.rPos ]
              else [ Br2PerReg.c0 ← #0 ] ]) uₐ u₂ 5 ∧
              (∀ r : Fin 38, r.val < 14 → r ≠ Br2PerReg.rBest → u₂.regs r = uₐ.regs r) ∧
              u₂.regs Br2PerReg.rBest = (if S.take τ <+: S.drop pos then pos else best) ∧
              u₂.mem = z.mem := by
            by_cases hpr : S.take τ <+: S.drop pos <;> refine WP.exists_execWithin ?_
            · have hc7_1 : uₐ.regs Br2PerReg.c7 = 1 := by simp only [ha_c7, hpr, ↓reduceIte]
              wram_exec [hc7_1, ha_pos, hf0, show (0 : ℕ) < 1 by decide]
              refine ⟨fun r hr hne ↦ ?_, by wram_simp [hpr], ha_mem.trans h1_mem⟩
              fin_cases r <;>
                (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp)
            · have hc7_0 : uₐ.regs Br2PerReg.c7 = 0 := by simp only [ha_c7, hpr, ↓reduceIte]
              wram_exec [hc7_0, hf0, show ¬ ((0 : ℕ) < 0) by decide]
              refine ⟨fun r hr hne ↦ ?_, by wram_simp [hpr, ha_best], ha_mem.trans h1_mem⟩
              fin_cases r <;>
                (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp)
          obtain ⟨u₂, heU, h2_fr, h2_best, h2_mem⟩ := hs_upd
          refine ⟨u₂, (ExecWithin.branch_neg hnc1 (ExecWithin.branch_pos hc2 (heM.seq heU))).mono
            (by omega),
            fun r hr hne ↦ (h2_fr r (by omega) hne).trans
              ((ha_fr r (by omega)).trans ((h1_fr r (by omega)).trans (hu_fr r hr hne))),
            (h2_fr _ (by decide) (by decide)).trans ((ha_fr _ (by decide)).trans h1_ps),
            (h2_fr _ (by decide) (by decide)).trans
              ((ha_fr _ (by decide)).trans (h1_fr _ (by decide))),
            by rw [h2_best]; split_ifs <;> omega,
            by
              rw [h2_best]; split_ifs with hpr
              · intro _
                exact ⟨by omega, by omega,
                  branch2_mode2_case1_isPeriod hτ h2τ hq_le hm0_lt
                    (by change lastBreakFn S q + 1 ≤ pos; omega)
                    (by change n - m₀ + 1 ≤ pos; omega)
                    (by change 2 * pos ≤ n; omega) hpr⟩
              · exact hu_val,
            fun r hr h2p hpr ↦ by
              rw [h2_best]; split_ifs with hpr0
              · by_cases hrk : r < kv
                · have := hu_min r hrk h2p hpr; omega
                · have : r = kv := by omega
                  subst this; exact le_rfl
              · by_cases hrk : r < kv
                · exact hu_min r hrk h2p hpr
                · have : r = kv := by omega
                  subst this; exact absurd hpr hpr0,
            h2_mem⟩
        · have hnc2 : ¬ (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds u₁ := by
            simp only [Cond.holds_lt, h1_pos, h1_best]; exact hlt_b
          refine ⟨u₁.set Br2PerReg.c0 0,
            (ExecWithin.branch_neg hnc1 (ExecWithin.branch_neg hnc2 hnoop)).mono (by omega),
            fun r hr hne ↦ by
              rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
              exact (h1_fr r (by omega)).trans (hu_fr r hr hne),
            by simp +decide [h1_ps], by simp +decide [h1_k],
            by simp +decide [h1_best, hu_ble], by simpa +decide [h1_best] using hu_val,
            fun r hr h2p hpr ↦ by
              simp only [Data.set_regs,
                Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h1_best]
              by_cases hrk : r < kv
              · exact hu_min r hrk h2p hpr
              · have : r = kv := by omega
                subst this; omega,
            by simp [h1_mem]⟩
    obtain ⟨u₂, he_mid, h2_fr, h2_ps, h2_k, h2_ble, h2_val, h2_min, h2_mem⟩ := hmid
    have hs3 : ∃ u', ExecWithin (B := .standard) w (ram[
        Br2PerReg.c0 ← #1; Br2PerReg.rK ← Br2PerReg.rK + Br2PerReg.c0 ]) u₂ u' 2 ∧
        I u' ∧ u'.regs Br2PerReg.rK = kv + 1 := by
      clear he1 he_mid
      refine WP.exists_execWithin ?_
      wram_exec [h2_k, hf1, hfit.fit_n.of_le (by omega : kv + 1 ≤ _)]
      refine ⟨⟨fun r hr hne ↦ ?_, by wram_simp [h2_ps], by wram_simp; omega,
        by wram_simp [h2_ble], by wram_simp; exact h2_val, by wram_simp; exact h2_min, h2_mem⟩,
        by wram_simp⟩
      have h := h2_fr r hr hne
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | wram_simp [h])
    obtain ⟨u', he3, hIu', hu'k⟩ := hs3
    exact ⟨u', 77, (he1.seq (he_mid.seq he3)).mono (by omega), hIu',
      by dsimp only [Φ]; rw [hu'k]; omega⟩
  obtain ⟨z', hloop, ⟨hz'_fr, _, hz'_kle, hz'_ble, hz'_val, hz'_min, hz'_mem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIu₀
  have hkq : z'.regs Br2PerReg.rK = q := by
    have hz'_q := (hz'_fr _ (by decide) (by decide)).trans hQ_r
    simp only [Cond.holds_lt, hz'_q, not_lt] at hstop; omega
  have hΦ0 : Φ u₀ = 80 * q := by dsimp only [Φ]; rw [hu₀_k]; omega
  refine ⟨z', (he_init.seq hloop).mono (by omega), hz'_fr, hz'_ble, hz'_val, ?_, hz'_mem⟩
  intro p hp1 hp2 hgt hper
  have hp_lb : lastBreakFn S q + 1 ≤ p :=
    branch2_mode2_case1_ge_lastBreak hτ h2τ hq_le hm0_lt hp1 hp2 hper hgt
  have hlcp := (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
  have hpref : S.take τ <+: S.drop p := by
    have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
    exact List.prefix_iff_eq_take.mpr (by
      rw [hlen]; exact ((List.le_lcpLen_iff).mp (by omega : τ ≤ List.lcpLen S (S.drop p))).2.2)
  obtain ⟨r, hr_lt, hpr_pref, hpr_le, _⟩ :=
    branch2_mode2_case1_min_period hτ h2τ hq_le hm0_lt p
      (by change pStart ≤ p; omega) (by change p ≤ n / 2; omega) hpref
  change S.take τ <+: S.drop (pStart + r) at hpr_pref
  change pStart + r ≤ p at hpr_le
  have := hz'_min r (by omega) (by omega) hpr_pref
  omega

private theorem br2PerCase2Code_exec {w dsBase b τ best : ℕ} {S : List ℕ} (z : Data 38)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ S.length S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2PerReg.rDs = dsBase) (hN : z.regs Br2PerReg.rN = S.length)
    (hBest : z.regs Br2PerReg.rBest = best) (hHalf : z.regs Br2PerReg.rHalf = S.length / 2)
    (hM0 : z.regs Br2PerReg.rM0 = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hble : best ≤ S.length)
    (hval : best < S.length → 0 < best ∧ 2 * best ≤ S.length ∧ IsPeriod S best) :
    let m₀ := maxPeriodPrefixLen S (minPeriod (S.take τ))
    ∃ z', ExecWithin w br2PerCase2Code z z' 165 ∧
      (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
      z'.regs Br2PerReg.rBest ≤ best ∧
      z'.regs Br2PerReg.rBest ≤ S.length ∧
      (z'.regs Br2PerReg.rBest < S.length → 0 < z'.regs Br2PerReg.rBest ∧
        2 * z'.regs Br2PerReg.rBest ≤ S.length ∧ IsPeriod S (z'.regs Br2PerReg.rBest)) ∧
      (2 * (S.length - m₀) ≤ S.length → IsPeriod S (S.length - m₀) →
        z'.regs Br2PerReg.rBest ≤ S.length - m₀) ∧
      z'.mem = z.mem := by
  set n := S.length
  set m₀ := maxPeriodPrefixLen S (minPeriod (S.take τ))
  set p2 := n - m₀
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w
      (ram[ Br2PerReg.rPos ← Br2PerReg.rN - Br2PerReg.rM0 ]) z z₁ 1 ∧
      (∀ r : Fin 38, r.val < 11 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2PerReg.rPos = p2 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hN, hM0, hfit.fit_n.of_le (by omega : n - m₀ ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [p2], rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_pos, h1_mem⟩ := hs1
  have h1_half : z₁.regs Br2PerReg.rHalf = n / 2 := (h1_fr _ (by decide)).trans hHalf
  have h1_best : z₁.regs Br2PerReg.rBest = best := (h1_fr _ (by decide)).trans hBest
  have hnoop : ExecWithin (B := .standard) w (ram[ Br2PerReg.c0 ← #0 ]) z₁
      (z₁.set Br2PerReg.c0 0) 1 := (Exec.const hf0).within
  by_cases hgt_h : n / 2 < p2
  · have hc1 : (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds z₁ := by
      simp only [Cond.holds_lt, h1_half, h1_pos]; exact hgt_h
    refine ⟨z₁.set Br2PerReg.c0 0, (he1.seq (ExecWithin.branch_pos hc1 hnoop)).mono (by omega),
      fun r hr _ ↦ by
        rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
        exact h1_fr r hr,
      by simp +decide [h1_best], by simp +decide [h1_best, hble],
      by simpa +decide [h1_best] using hval, fun h2p _ ↦ by omega, by simp [h1_mem]⟩
  · have hnc1 : ¬ (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds z₁ := by
      simp only [Cond.holds_lt, h1_half, h1_pos]; exact hgt_h
    by_cases hlt_b : p2 < best
    · have hc2 : (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds z₁ := by
        simp only [Cond.holds_lt, h1_pos, h1_best]; exact hlt_b
      have hqa : ∃ za, ExecWithin (B := .standard) w (ram[
          Br2PerReg.c0 ← Br2PerReg.rDs; Br2PerReg.c1 ← Br2PerReg.rPos ]) z₁ za 2 ∧
          (∀ r : Fin 38, r.val < 14 → za.regs r = z₁.regs r) ∧
          za.regs Br2PerReg.c0 = dsBase ∧ za.regs Br2PerReg.c1 = p2 ∧ za.mem = z.mem := by
        clear he1
        have h1_ds := (h1_fr _ (by decide)).trans hDs
        refine WP.exists_execWithin ?_
        wram_exec [h1_ds, h1_pos]
        refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, h1_mem⟩
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
      obtain ⟨za, hea, ha_fr, ha_c0, ha_c1, ha_mem⟩ := hqa
      have hm0_pos : 0 < m₀ := by
        have := le_maxPeriodPrefixLen S (minPeriod (S.take τ))
        have hτ3 := hrep.1
        have h2τ := hrep.2.1
        have := minPeriod_pos (by simp only [List.length_take]; omega : 0 < (S.take τ).length)
        omega
      change m₀ < n at hm0_lt
      obtain ⟨zb, heb, ⟨_, _, hb_z, hb_mem⟩, hb_rfr⟩ :=
        ExecWithin.rename_post br2PSubMap_inj
          (queryPackedZCode_exec_prefix (S := S) (bound := S.length) (L := p2)
            (za.comap br2PSubMap) (by omega) (by omega) (by omega)
            (by rw [Data.comap_mem, ha_mem]; exact hrep)
            (by rw [Data.comap_mem, ha_mem]; exact hfit)
            (by change za.regs Br2PerReg.c0 = dsBase; exact ha_c0)
            (by change za.regs Br2PerReg.c1 = p2; exact ha_c1))
      change zb.regs Br2PerReg.c2 = List.lcpLen S (S.drop p2) at hb_z
      have hb_low : ∀ r : Fin 38, r.val < 14 → zb.regs r = z₁.regs r := fun r hr ↦
        (hb_rfr r (br2PSubMap_ne_low r hr)).trans (ha_fr r hr)
      have hb_mem' : zb.mem = z.mem := hb_mem.trans ha_mem
      have hs_upd : ∃ z', ExecWithin (B := .standard) w (ram[
          if Br2PerReg.c2 = Br2PerReg.rM0 then [ Br2PerReg.rBest ← Br2PerReg.rPos ]
          else [ Br2PerReg.c0 ← #0 ] ]) zb z' 4 ∧
          (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
          z'.regs Br2PerReg.rBest = (if List.lcpLen S (S.drop p2) = m₀ then p2 else best) ∧
          z'.mem = z.mem := by
        clear he1 hea heb hb_rfr
        have hb_m0 := (hb_low _ (by decide)).trans ((h1_fr _ (by decide)).trans hM0)
        have hb_p := (hb_low _ (by decide)).trans h1_pos
        have hb_b := (hb_low _ (by decide)).trans h1_best
        by_cases heq : List.lcpLen S (S.drop p2) = m₀ <;> refine WP.exists_execWithin ?_
        · wram_exec [hb_z, hb_m0, hb_p, heq]
          refine ⟨fun r hr hne ↦ ?_, by wram_simp [heq], hb_mem'⟩
          have h := (hb_low r (by omega)).trans (h1_fr r hr)
          fin_cases r <;>
            (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
        · wram_exec [hb_z, hb_m0, heq, hf0]
          refine ⟨fun r hr hne ↦ ?_, by wram_simp [heq, hb_b], hb_mem'⟩
          have h := (hb_low r (by omega)).trans (h1_fr r hr)
          fin_cases r <;>
            (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
      obtain ⟨z', heU, hz'_fr, hz'_best, hz'_mem⟩ := hs_upd
      refine ⟨z', (he1.seq (ExecWithin.branch_neg hnc1
        (ExecWithin.branch_pos hc2 (hea.seq (heb.seq heU))))).mono (by omega),
        hz'_fr, by rw [hz'_best]; split_ifs <;> omega, by rw [hz'_best]; split_ifs <;> omega,
        by
          rw [hz'_best]; split_ifs with heq
          · intro _
            exact ⟨by omega, by omega, (isPeriod_iff_lcpLen_eq_sub (by omega)).mpr (by omega)⟩
          · exact hval,
        fun _ hper ↦ by
          have hlcp : List.lcpLen S (S.drop p2) = n - p2 :=
            (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
          rw [hz'_best]; split_ifs <;> omega,
        hz'_mem⟩
    · have hnc2 : ¬ (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds z₁ := by
        simp only [Cond.holds_lt, h1_pos, h1_best]; exact hlt_b
      refine ⟨z₁.set Br2PerReg.c0 0,
        (he1.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_neg hnc2 hnoop))).mono (by omega),
        fun r hr _ ↦ by
          rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
          exact h1_fr r hr,
        by simp +decide [h1_best], by simp +decide [h1_best, hble],
        by simpa +decide [h1_best] using hval, fun _ _ ↦ by simp +decide [h1_best]; omega,
        by simp [h1_mem]⟩

private theorem br2PerCase3Check_exec {w dsBase b τ k pos best : ℕ} {S : List ℕ} (z : Data 38)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ S.length S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2PerReg.rDs = dsBase) (hN : z.regs Br2PerReg.rN = S.length)
    (hT : z.regs Br2PerReg.rTau = τ) (hArr : z.regs Br2PerReg.rArr = z.mem (dsBase + 11))
    (hBest : z.regs Br2PerReg.rBest = best)
    (hNB : z.regs Br2PerReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hK : z.regs Br2PerReg.rK = k) (hPos : z.regs Br2PerReg.rPos = pos)
    (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3))
    (hpos1 : 1 ≤ pos) (hpos_half : 2 * pos ≤ S.length) (hpos_div : pos / (τ / 3) = k)
    (hbL_eq : nextBreakFn S (minPeriod (S.take τ)) (τ / 3) k + minPeriod (S.take τ) - pos =
      maxPeriodPrefixLen S (minPeriod (S.take τ))) :
    ∃ z', ExecWithin w br2PerCase3Check z z' 80 ∧
      (∀ r : Fin 38, r.val < 12 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
      ((IsPeriod S pos → z'.regs Br2PerReg.rBest = pos) ∧
        (¬ IsPeriod S pos → z'.regs Br2PerReg.rBest = best)) ∧
      z'.mem = z.mem := by
  set s := τ / 3
  set n := S.length
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  set ptrArr := z.mem (dsBase + 11)
  have hτ : 3 ≤ τ := hrep.1
  have h2τ : 2 * τ ≤ n := hrep.2.1
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
  obtain ⟨z₁, heM, h1_fr, h1_c7, h1_mem⟩ :=
    br2PMatchP0_exec z hrep hfit hDs hN hT hPos (by omega)
  have h1_arr := (h1_fr _ (by decide)).trans hArr
  have h1_nb := (h1_fr _ (by decide)).trans hNB
  have h1_k := (h1_fr _ (by decide)).trans hK
  have h1_n := (h1_fr _ (by decide)).trans hN
  have h1_pos := (h1_fr _ (by decide)).trans hPos
  have h1_best := (h1_fr _ (by decide)).trans hBest
  by_cases hpr : S.take τ <+: S.drop pos
  · have hc7_1 : z₁.regs Br2PerReg.c7 = 1 := by simp only [h1_c7, hpr, ↓reduceIte]
    have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
      simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
    have hz_read : z₁.mem (ptrArr + numBlk + k) = List.lcpLen S (S.drop pos) := by
      rw [h1_mem, ← hpos_div]
      exact (hrep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hmode_eq).2 pos hpos1 (by omega) (by omega) hpr
        (by rwa [hpos_div])
    have hper_iff : List.lcpLen S (S.drop pos) = n - pos ↔ IsPeriod S pos :=
      (isPeriod_iff_lcpLen_eq_sub (by omega)).symm
    have hs2 : ∃ z', ExecWithin (B := .standard) w (ram[
        Br2PerReg.c0 ← #0;
        if Br2PerReg.c0 < Br2PerReg.c7 then
          [ Br2PerReg.c9 ← Br2PerReg.rArr + Br2PerReg.rNumBlk;
            Br2PerReg.c9 ← Br2PerReg.c9 + Br2PerReg.rK;
            Br2PerReg.c2 ← *Br2PerReg.c9; Br2PerReg.c3 ← Br2PerReg.rN - Br2PerReg.rPos;
            if Br2PerReg.c2 = Br2PerReg.c3 then [ Br2PerReg.rBest ← Br2PerReg.rPos ]
            else [ Br2PerReg.c0 ← #0 ] ]
        else [ Br2PerReg.c0 ← #0 ] ]) z₁ z' 12 ∧
        (∀ r : Fin 38, r.val < 12 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
        ((IsPeriod S pos → z'.regs Br2PerReg.rBest = pos) ∧
          (¬ IsPeriod S pos → z'.regs Br2PerReg.rBest = best)) ∧
        z'.mem = z.mem := by
      clear heM
      by_cases hlcp_eq : List.lcpLen S (S.drop pos) = n - pos <;> refine WP.exists_execWithin ?_
      · wram_exec [hc7_1, h1_arr, h1_nb, h1_k, h1_n, h1_pos, hz_read, hf0,
          show (0 : ℕ) < 1 by decide, hlcp_eq,
          hfit_arr'.of_le (by omega : ptrArr + numBlk ≤ _),
          hfit_arr'.of_le (by omega : ptrArr + numBlk + k ≤ _),
          hfit.fit_n.of_le (by omega : n - pos ≤ _)]
        refine ⟨fun r hr hne ↦ ?_, ⟨fun _ ↦ by wram_simp,
          fun hnp ↦ absurd (hper_iff.mp hlcp_eq) hnp⟩, h1_mem⟩
        have h := h1_fr r (by omega)
        fin_cases r <;>
          (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
      · wram_exec [hc7_1, h1_arr, h1_nb, h1_k, h1_n, h1_pos, hz_read, hf0,
          show (0 : ℕ) < 1 by decide, hlcp_eq,
          hfit_arr'.of_le (by omega : ptrArr + numBlk ≤ _),
          hfit_arr'.of_le (by omega : ptrArr + numBlk + k ≤ _),
          hfit.fit_n.of_le (by omega : n - pos ≤ _)]
        refine ⟨fun r hr hne ↦ ?_, ⟨fun hp ↦ absurd (hper_iff.mpr hp) hlcp_eq,
          fun _ ↦ by wram_simp [h1_best]⟩, h1_mem⟩
        have h := h1_fr r (by omega)
        fin_cases r <;>
          (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
    obtain ⟨z', he2, rest⟩ := hs2
    exact ⟨z', (heM.seq he2).mono (by omega), rest⟩
  · have hc7_0 : z₁.regs Br2PerReg.c7 = 0 := by simp only [h1_c7, hpr, ↓reduceIte]
    have hnper : ¬ IsPeriod S pos := fun hper ↦ by
      have hlcp := (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
      have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
      exact hpr (List.prefix_iff_eq_take.mpr (by
        rw [hlen]
        exact ((List.le_lcpLen_iff).mp (by omega : τ ≤ List.lcpLen S (S.drop pos))).2.2))
    have hs2 : ∃ z', ExecWithin (B := .standard) w (ram[
        Br2PerReg.c0 ← #0;
        if Br2PerReg.c0 < Br2PerReg.c7 then
          [ Br2PerReg.c9 ← Br2PerReg.rArr + Br2PerReg.rNumBlk;
            Br2PerReg.c9 ← Br2PerReg.c9 + Br2PerReg.rK;
            Br2PerReg.c2 ← *Br2PerReg.c9; Br2PerReg.c3 ← Br2PerReg.rN - Br2PerReg.rPos;
            if Br2PerReg.c2 = Br2PerReg.c3 then [ Br2PerReg.rBest ← Br2PerReg.rPos ]
            else [ Br2PerReg.c0 ← #0 ] ]
        else [ Br2PerReg.c0 ← #0 ] ]) z₁ z' 12 ∧
        (∀ r : Fin 38, r.val < 12 → r ≠ Br2PerReg.rBest → z'.regs r = z.regs r) ∧
        ((IsPeriod S pos → z'.regs Br2PerReg.rBest = pos) ∧
          (¬ IsPeriod S pos → z'.regs Br2PerReg.rBest = best)) ∧
        z'.mem = z.mem := by
      clear heM
      refine WP.exists_execWithin ?_
      wram_exec [hc7_0, hf0, show ¬ ((0 : ℕ) < 0) by decide]
      refine ⟨fun r hr hne ↦ ?_, ⟨fun hp ↦ absurd hp hnper, fun _ ↦ by wram_simp [h1_best]⟩,
        h1_mem⟩
      have h := h1_fr r (by omega)
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
    obtain ⟨z', he2, rest⟩ := hs2
    exact ⟨z', (heM.seq he2).mono (by omega), rest⟩

private theorem br2PerCase3Code_exec {w dsBase b τ best0 : ℕ} {S : List ℕ} (z : Data 38)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ S.length S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2PerReg.rDs = dsBase) (hN : z.regs Br2PerReg.rN = S.length)
    (hT : z.regs Br2PerReg.rTau = τ) (hArr : z.regs Br2PerReg.rArr = z.mem (dsBase + 11))
    (hBest : z.regs Br2PerReg.rBest = best0) (hHalf : z.regs Br2PerReg.rHalf = S.length / 2)
    (hS_r : z.regs Br2PerReg.rS = τ / 3)
    (hNB : z.regs Br2PerReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hQ_r : z.regs Br2PerReg.rQ = minPeriod (S.take τ))
    (hM0_r : z.regs Br2PerReg.rM0 = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hble0 : best0 ≤ S.length)
    (hval0 : best0 < S.length → 0 < best0 ∧ 2 * best0 ≤ S.length ∧ IsPeriod S best0) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    let m₀ := maxPeriodPrefixLen S (minPeriod (S.take τ))
    ∃ z', ExecWithin w br2PerCase3Code z z' (105 * numBlk + 10) ∧
      z'.regs Br2PerReg.rDs = dsBase ∧
      z'.regs Br2PerReg.rBest ≤ best0 ∧
      z'.regs Br2PerReg.rBest ≤ S.length ∧
      (z'.regs Br2PerReg.rBest < S.length → 0 < z'.regs Br2PerReg.rBest ∧
        2 * z'.regs Br2PerReg.rBest ≤ S.length ∧ IsPeriod S (z'.regs Br2PerReg.rBest)) ∧
      (∀ p, 1 ≤ p → 2 * p ≤ S.length → p < S.length - m₀ → IsPeriod S p →
        z'.regs Br2PerReg.rBest ≤ p) ∧
      z'.mem = z.mem := by
  set n := S.length
  set s := τ / 3
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  set ptrArr := z.mem (dsBase + 11)
  have hτ : 3 ≤ τ := hrep.1
  have h2τ : 2 * τ ≤ n := hrep.2.1
  have hs_pos : 0 < s := by omega
  have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
    simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  let I (u : Data 38) : Prop :=
    (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → u.regs r = z.regs r) ∧
    u.regs Br2PerReg.rK ≤ numBlk ∧
    u.regs Br2PerReg.rBest ≤ best0 ∧ u.regs Br2PerReg.rBest ≤ n ∧
    (u.regs Br2PerReg.rBest < n → 0 < u.regs Br2PerReg.rBest ∧
      2 * u.regs Br2PerReg.rBest ≤ n ∧ IsPeriod S (u.regs Br2PerReg.rBest)) ∧
    (∀ p, 1 ≤ p → 2 * p ≤ n → p < n - m₀ → p < u.regs Br2PerReg.rK * s → IsPeriod S p →
      u.regs Br2PerReg.rBest ≤ p) ∧
    u.mem = z.mem
  let Φ (u : Data 38) : ℕ := 105 * (numBlk - u.regs Br2PerReg.rK)
  have hinit : ∃ u₀, ExecWithin (B := .standard) w (ram[ Br2PerReg.rK ← #0 ]) z u₀ 1 ∧
      I u₀ ∧ u₀.regs Br2PerReg.rK = 0 := by
    refine ⟨z.set Br2PerReg.rK 0, (Exec.const hf0).within, ?_, by simp⟩
    refine ⟨fun r hr _ ↦ by
      rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)],
      by simp, by simp +decide [hBest], by simp +decide [hBest, hble0],
      by simpa +decide [hBest] using hval0, fun _ _ _ _ h ↦ by simp at h, rfl⟩
  obtain ⟨u₀, he_init, hIu₀, hu₀_k⟩ := hinit
  have hstep : ∀ u, I u → (Cond.lt Br2PerReg.rK Br2PerReg.rNumBlk).Holds u →
      ∃ u' T, ExecWithin w br2PerCase3Body u u' T ∧ I u' ∧ T + 2 + Φ u' ≤ Φ u := by
    rintro u ⟨hu_fr, hu_kle, hu_b0, hu_ble, hu_val, hu_min, hu_mem⟩ hc
    have hu_nb := (hu_fr _ (by decide) (by decide)).trans hNB
    have hu_arr := (hu_fr _ (by decide) (by decide)).trans hArr
    have hu_q := (hu_fr _ (by decide) (by decide)).trans hQ_r
    have hu_m0 := (hu_fr _ (by decide) (by decide)).trans hM0_r
    have hu_half := (hu_fr _ (by decide) (by decide)).trans hHalf
    have hu_s := (hu_fr _ (by decide) (by decide)).trans hS_r
    set k := u.regs Br2PerReg.rK
    set best := u.regs Br2PerReg.rBest
    have hk_lt : k < numBlk := by simpa only [Cond.holds_lt, hu_nb] using hc
    set nb := nextBreakFn S q s k
    set bL := nb + q
    have hnb_read : u.mem (ptrArr + k) = nb := by
      rw [hu_mem]; exact (hrep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hmode_eq).1 k hk_lt
    have hnb_le : nb ≤ n - q := by
      change firstBreakFrom S q ((k + 1) * s) ≤ n - q
      by_cases h1 : (k + 1) * s ≤ n - q
      · exact (firstBreakFrom_spec S q _ h1).2.1
      · rw [firstBreakFrom_eq_of_ge (by omega)]
    have hblk_only : ∀ p, 1 ≤ p → 2 * p ≤ n → p < n - m₀ → k * s ≤ p → p < (k + 1) * s →
        IsPeriod S p → m₀ ≤ bL ∧ p = bL - m₀ ∧ (bL - m₀) / s = k := by
      intro p hp1 hp2 hpm hplo hphi hper
      have hp_div : p / s = k := by
        have h1 := Nat.div_le_div_right (c := s) hplo
        rw [Nat.mul_div_cancel k hs_pos] at h1
        have h2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hphi
        omega
      have hlcp := (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
      have hpref : S.take τ <+: S.drop p := by
        have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
        exact List.prefix_iff_eq_take.mpr (by
          rw [hlen]; exact ((List.le_lcpLen_iff).mp (by omega : τ ≤ List.lcpLen S (S.drop p))).2.2)
      have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt (L := p) (by omega) hpref
      dsimp only at hb2
      rw [hp_div] at hb2
      change p + τ ≤ bL ∧ bL ≤ n ∧ (bL - p < m₀ → List.lcpLen S (S.drop p) = bL - p) ∧
        (m₀ < bL - p → List.lcpLen S (S.drop p) = m₀) ∧
        (bL - p = m₀ → p = bL - m₀ ∧ m₀ ≤ List.lcpLen S (S.drop p)) at hb2
      have hne_lt : ¬ (bL - p < m₀) := fun hlt ↦ by have := hb2.2.2.1 hlt; omega
      have hne_gt : ¬ (m₀ < bL - p) := fun hgt ↦ by have := hb2.2.2.2.1 hgt; omega
      have hpeq : p = bL - m₀ := by omega
      exact ⟨by omega, hpeq, hpeq ▸ hp_div⟩
    have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
    have hs1 : ∃ u₁, ExecWithin (B := .standard) w (ram[
        Br2PerReg.c0 ← Br2PerReg.rArr + Br2PerReg.rK; Br2PerReg.c0 ← *Br2PerReg.c0;
        Br2PerReg.c0 ← Br2PerReg.c0 + Br2PerReg.rQ ]) u u₁ 3 ∧
        (∀ r : Fin 38, r.val < 12 → u₁.regs r = u.regs r) ∧
        u₁.regs Br2PerReg.c0 = bL ∧ u₁.mem = z.mem := by
      have hk_eq : u.regs Br2PerReg.rK = k := rfl
      refine WP.exists_execWithin ?_
      wram_exec [hu_arr, hk_eq, hu_q, hnb_read, hfit_arr'.of_le (by omega : ptrArr + k ≤ _),
        hfit.fit_n.of_le (by omega : nb + q ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [bL], hu_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨u₁, he1, h1_fr, h1_c0, h1_mem⟩ := hs1
    have h1_m0 : u₁.regs Br2PerReg.rM0 = m₀ := (h1_fr _ (by decide)).trans hu_m0
    have h1_k : u₁.regs Br2PerReg.rK = k := h1_fr _ (by decide)
    have h1_best : u₁.regs Br2PerReg.rBest = best := h1_fr _ (by decide)
    have hmid : ∃ u₂, ExecWithin w
        (.branch (.lt Br2PerReg.c0 Br2PerReg.rM0)
          (ram[ Br2PerReg.c0 ← #0 ])
          (.seq (ram[ Br2PerReg.rPos ← Br2PerReg.c0 - Br2PerReg.rM0; Br2PerReg.c1 ← #0 ])
            (.branch (.lt Br2PerReg.c1 Br2PerReg.rPos)
              (.branch (.lt Br2PerReg.rHalf Br2PerReg.rPos)
                (ram[ Br2PerReg.c0 ← #0 ])
                (.branch (.lt Br2PerReg.rPos Br2PerReg.rBest)
                  (.seq (ram[ Br2PerReg.c1 ← Br2PerReg.rPos / Br2PerReg.rS ])
                    (.branch (.eq Br2PerReg.c1 Br2PerReg.rK) br2PerCase3Check
                      (ram[ Br2PerReg.c0 ← #0 ])))
                  (ram[ Br2PerReg.c0 ← #0 ])))
              (ram[ Br2PerReg.c0 ← #0 ])))) u₁ u₂ 95 ∧
        (∀ r : Fin 38, r.val < 11 → r ≠ Br2PerReg.rBest → u₂.regs r = z.regs r) ∧
        u₂.regs Br2PerReg.rK = k ∧
        u₂.regs Br2PerReg.rBest ≤ best0 ∧ u₂.regs Br2PerReg.rBest ≤ n ∧
        (u₂.regs Br2PerReg.rBest < n → 0 < u₂.regs Br2PerReg.rBest ∧
          2 * u₂.regs Br2PerReg.rBest ≤ n ∧ IsPeriod S (u₂.regs Br2PerReg.rBest)) ∧
        (∀ p, 1 ≤ p → 2 * p ≤ n → p < n - m₀ → p < (k + 1) * s → IsPeriod S p →
          u₂.regs Br2PerReg.rBest ≤ p) ∧ u₂.mem = z.mem := by
      clear he1
      have hkeep : (∀ p, 1 ≤ p → 2 * p ≤ n → p < n - m₀ → k * s ≤ p → p < (k + 1) * s →
            IsPeriod S p → best ≤ p) →
          ∀ p, 1 ≤ p → 2 * p ≤ n → p < n - m₀ → p < (k + 1) * s → IsPeriod S p → best ≤ p := by
        intro hb p hp1 hp2 hpm hphi hper
        by_cases hpk : p < k * s
        · exact hu_min p hp1 hp2 hpm hpk hper
        · exact hb p hp1 hp2 hpm (by omega) hphi hper
      by_cases hbm : bL < m₀
      · have hc1 : (Cond.lt Br2PerReg.c0 Br2PerReg.rM0).Holds u₁ := by
          simp only [Cond.holds_lt, h1_c0, h1_m0]; exact hbm
        have hnoop : ExecWithin (B := .standard) w (ram[ Br2PerReg.c0 ← #0 ]) u₁
            (u₁.set Br2PerReg.c0 0) 1 := (Exec.const hf0).within
        refine ⟨u₁.set Br2PerReg.c0 0, (ExecWithin.branch_pos hc1 hnoop).mono (by omega),
          fun r hr hne ↦ by
            rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
            exact (h1_fr r (by omega)).trans (hu_fr r hr hne),
          by simp +decide [h1_k], by simp +decide [h1_best, hu_b0],
          by simp +decide [h1_best, hu_ble],
          by simpa +decide [h1_best] using hu_val,
          by
            simp only [Data.set_regs,
              Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h1_best]
            exact hkeep fun p hp1 hp2 hpm hplo hphi hper ↦ by
              have := (hblk_only p hp1 hp2 hpm hplo hphi hper).1; omega,
          by simp [h1_mem]⟩
      · have hnc1 : ¬ (Cond.lt Br2PerReg.c0 Br2PerReg.rM0).Holds u₁ := by
          simp only [Cond.holds_lt, h1_c0, h1_m0]; exact hbm
        set pos := bL - m₀
        have hs2 : ∃ u₂, ExecWithin (B := .standard) w (ram[
            Br2PerReg.rPos ← Br2PerReg.c0 - Br2PerReg.rM0; Br2PerReg.c1 ← #0 ]) u₁ u₂ 2 ∧
            (∀ r : Fin 38, r.val < 12 → u₂.regs r = u.regs r) ∧
            u₂.regs Br2PerReg.rPos = pos ∧ u₂.regs Br2PerReg.c1 = 0 ∧ u₂.mem = z.mem := by
          refine WP.exists_execWithin ?_
          wram_exec [h1_c0, h1_m0, hf0, hfit.fit_n.of_le (by omega : bL - m₀ ≤ _)]
          refine ⟨fun r hr ↦ ?_, by wram_simp [pos], by wram_simp, h1_mem⟩
          have h := h1_fr r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
        obtain ⟨u₂, he2, h2_fr, h2_pos, h2_c1, h2_mem⟩ := hs2
        have h2_half : u₂.regs Br2PerReg.rHalf = n / 2 := (h2_fr _ (by decide)).trans hu_half
        have h2_best : u₂.regs Br2PerReg.rBest = best := h2_fr _ (by decide)
        have h2_k : u₂.regs Br2PerReg.rK = k := h2_fr _ (by decide)
        have hnoop2 : ExecWithin (B := .standard) w (ram[ Br2PerReg.c0 ← #0 ]) u₂
            (u₂.set Br2PerReg.c0 0) 1 := (Exec.const hf0).within
        by_cases hp0 : 0 < pos
        · have hc2 : (Cond.lt Br2PerReg.c1 Br2PerReg.rPos).Holds u₂ := by
            simp only [Cond.holds_lt, h2_c1, h2_pos]; exact hp0
          by_cases hph : n / 2 < pos
          · have hc3 : (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds u₂ := by
              simp only [Cond.holds_lt, h2_half, h2_pos]; exact hph
            refine ⟨u₂.set Br2PerReg.c0 0,
              (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
                (ExecWithin.branch_pos hc3 hnoop2)))).mono (by omega),
              fun r hr hne ↦ by
                rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
                exact (h2_fr r (by omega)).trans (hu_fr r hr hne),
              by simp +decide [h2_k], by simp +decide [h2_best, hu_b0],
              by simp +decide [h2_best, hu_ble], by simpa +decide [h2_best] using hu_val,
              by
                simp only [Data.set_regs,
                  Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h2_best]
                exact hkeep fun p hp1 hp2 hpm hplo hphi hper ↦ by
                  have := (hblk_only p hp1 hp2 hpm hplo hphi hper).2.1; omega,
              by simp [h2_mem]⟩
          · have hnc3 : ¬ (Cond.lt Br2PerReg.rHalf Br2PerReg.rPos).Holds u₂ := by
              simp only [Cond.holds_lt, h2_half, h2_pos]; exact hph
            by_cases hpb : pos < best
            · have hc4 : (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds u₂ := by
                simp only [Cond.holds_lt, h2_pos, h2_best]; exact hpb
              have hs3 : ∃ u₃, ExecWithin (B := .standard) w
                  (ram[ Br2PerReg.c1 ← Br2PerReg.rPos / Br2PerReg.rS ]) u₂ u₃ 1 ∧
                  (∀ r : Fin 38, r.val < 12 → u₃.regs r = u.regs r) ∧
                  u₃.regs Br2PerReg.rPos = pos ∧ u₃.regs Br2PerReg.c1 = pos / s ∧
                  u₃.mem = z.mem := by
                clear he2
                have h2_s := (h2_fr _ (by decide)).trans hu_s
                refine WP.exists_execWithin ?_
                wram_exec [h2_pos, h2_s,
                  hfit.fit_n.of_le (by have := Nat.div_le_self pos s; omega : pos / s ≤ _)]
                refine ⟨fun r hr ↦ ?_, by wram_simp [h2_pos], by wram_simp, h2_mem⟩
                have h := h2_fr r hr
                fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
              obtain ⟨u₃, he3, h3_fr, h3_pos, h3_c1, h3_mem⟩ := hs3
              have h3_k : u₃.regs Br2PerReg.rK = k := h3_fr _ (by decide)
              have h3_best : u₃.regs Br2PerReg.rBest = best := h3_fr _ (by decide)
              by_cases hdivk : pos / s = k
              · have hc5 : (Cond.eq Br2PerReg.c1 Br2PerReg.rK).Holds u₃ := by
                  simp only [Cond.holds_eq, h3_c1, h3_k, hdivk]
                obtain ⟨u', heChk, h'_fr, ⟨h'_per, h'_nper⟩, h'_mem⟩ :=
                  br2PerCase3Check_exec u₃ hq_le hm0_lt (h3_mem.symm ▸ hrep) (h3_mem.symm ▸ hfit)
                    ((h3_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hDs))
                    ((h3_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hN))
                    ((h3_fr _ (by decide)).trans ((hu_fr _ (by decide) (by decide)).trans hT))
                    (h3_mem.symm ▸ (h3_fr _ (by decide)).trans hu_arr)
                    h3_best ((h3_fr _ (by decide)).trans hu_nb) h3_k h3_pos
                    hk_lt (by omega) (by omega) hdivk (by change nb + q - pos = m₀; omega)
                refine ⟨u',
                  (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
                    (ExecWithin.branch_neg hnc3 (ExecWithin.branch_pos hc4
                      (he3.seq (ExecWithin.branch_pos hc5 heChk))))))).mono (by omega),
                  fun r hr hne ↦ (h'_fr r (by omega) hne).trans
                    ((h3_fr r (by omega)).trans (hu_fr r hr hne)),
                  (h'_fr _ (by decide) (by decide)).trans h3_k,
                  by by_cases hper : IsPeriod S pos <;>
                      [rw [h'_per hper]; rw [h'_nper hper]] <;> omega,
                  by by_cases hper : IsPeriod S pos <;>
                      [rw [h'_per hper]; rw [h'_nper hper]] <;> omega,
                  by
                    by_cases hper : IsPeriod S pos
                    · rw [h'_per hper]; intro _; exact ⟨by omega, by omega, hper⟩
                    · rw [h'_nper hper]; exact hu_val,
                  by
                    by_cases hper : IsPeriod S pos
                    · rw [h'_per hper]
                      intro p hp1 hp2 hpm hphi hp_per
                      by_cases hpk : p < k * s
                      · have := hu_min p hp1 hp2 hpm hpk hp_per; omega
                      · have := (hblk_only p hp1 hp2 hpm (by omega) hphi hp_per).2.1; omega
                    · rw [h'_nper hper]
                      exact hkeep fun p hp1 hp2 hpm hplo hphi hp_per ↦ by
                        have heq := (hblk_only p hp1 hp2 hpm hplo hphi hp_per).2.1
                        subst heq; exact absurd hp_per hper,
                  h'_mem.trans h3_mem⟩
              · have hnc5 : ¬ (Cond.eq Br2PerReg.c1 Br2PerReg.rK).Holds u₃ := by
                  simp only [Cond.holds_eq, h3_c1, h3_k]; exact hdivk
                have hnoop3 : ExecWithin (B := .standard) w (ram[ Br2PerReg.c0 ← #0 ]) u₃
                    (u₃.set Br2PerReg.c0 0) 1 := (Exec.const hf0).within
                refine ⟨u₃.set Br2PerReg.c0 0,
                  (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
                    (ExecWithin.branch_neg hnc3 (ExecWithin.branch_pos hc4
                      (he3.seq (ExecWithin.branch_neg hnc5 hnoop3))))))).mono (by omega),
                  fun r hr hne ↦ by
                    rw [Data.set_regs,
                      Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
                    exact (h3_fr r (by omega)).trans (hu_fr r hr hne),
                  by simp +decide [h3_k], by simp +decide [h3_best, hu_b0],
                  by simp +decide [h3_best, hu_ble],
                  by simpa +decide [h3_best] using hu_val,
                  by
                    simp only [Data.set_regs,
                      Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h3_best]
                    exact hkeep fun p hp1 hp2 hpm hplo hphi hper ↦
                      absurd (hblk_only p hp1 hp2 hpm hplo hphi hper).2.2 hdivk,
                  by simp [h3_mem]⟩
            · have hnc4 : ¬ (Cond.lt Br2PerReg.rPos Br2PerReg.rBest).Holds u₂ := by
                simp only [Cond.holds_lt, h2_pos, h2_best]; exact hpb
              refine ⟨u₂.set Br2PerReg.c0 0,
                (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
                  (ExecWithin.branch_neg hnc3 (ExecWithin.branch_neg hnc4 hnoop2))))).mono
                  (by omega),
                fun r hr hne ↦ by
                  rw [Data.set_regs,
                    Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
                  exact (h2_fr r (by omega)).trans (hu_fr r hr hne),
                by simp +decide [h2_k], by simp +decide [h2_best, hu_b0],
                by simp +decide [h2_best, hu_ble], by simpa +decide [h2_best] using hu_val,
                by
                  simp only [Data.set_regs,
                    Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h2_best]
                  exact hkeep fun p hp1 hp2 hpm hplo hphi hper ↦ by
                    have := (hblk_only p hp1 hp2 hpm hplo hphi hper).2.1; omega,
                by simp [h2_mem]⟩
        · have hnc2 : ¬ (Cond.lt Br2PerReg.c1 Br2PerReg.rPos).Holds u₂ := by
            simp only [Cond.holds_lt, h2_c1, h2_pos]; exact hp0
          refine ⟨u₂.set Br2PerReg.c0 0,
            (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_neg hnc2 hnoop2))).mono
              (by omega),
            fun r hr hne ↦ by
              rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
              exact (h2_fr r (by omega)).trans (hu_fr r hr hne),
            by simp +decide [h2_k], by simp +decide [h2_best, hu_b0],
            by simp +decide [h2_best, hu_ble], by simpa +decide [h2_best] using hu_val,
            by
              simp only [Data.set_regs,
                Function.update_of_ne (by decide : Br2PerReg.rBest ≠ Br2PerReg.c0), h2_best]
              exact hkeep fun p hp1 hp2 hpm hplo hphi hper ↦ by
                have := (hblk_only p hp1 hp2 hpm hplo hphi hper).2.1; omega,
            by simp [h2_mem]⟩
    obtain ⟨u₂, he_mid, h2_fr, h2_k, h2_b0, h2_ble, h2_val, h2_min, h2_mem⟩ := hmid
    have hs3 : ∃ u', ExecWithin (B := .standard) w (ram[
        Br2PerReg.c0 ← #1; Br2PerReg.rK ← Br2PerReg.rK + Br2PerReg.c0 ]) u₂ u' 2 ∧
        I u' ∧ u'.regs Br2PerReg.rK = k + 1 := by
      clear he1 he_mid
      refine WP.exists_execWithin ?_
      wram_exec [h2_k, hf1, hfit_arr'.of_le (by omega : k + 1 ≤ _)]
      refine ⟨⟨fun r hr hne ↦ ?_, by wram_simp; omega, by wram_simp [h2_b0], by wram_simp [h2_ble],
        by wram_simp; exact h2_val, by wram_simp; exact h2_min, h2_mem⟩, by wram_simp⟩
      have h := h2_fr r hr hne
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | wram_simp [h])
    obtain ⟨u', he3, hIu', hu'k⟩ := hs3
    have huk : u.regs Br2PerReg.rK = k := rfl
    exact ⟨u', 100, (he1.seq (he_mid.seq he3)).mono (by omega), hIu',
      by dsimp only [Φ]; rw [hu'k, huk]; omega⟩
  obtain ⟨z', hloop, ⟨hz'_fr, hz'_kle, hz'_b0, hz'_ble, hz'_val, hz'_min, hz'_mem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIu₀
  have hkeq : z'.regs Br2PerReg.rK = numBlk := by
    have hz'_nb := (hz'_fr _ (by decide) (by decide)).trans hNB
    simp only [Cond.holds_lt, hz'_nb, not_lt] at hstop; omega
  have hbound : n ≤ numBlk * s := by
    have hdiv : s * numBlk + (n + s - 1) % s = n + s - 1 := Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs_pos
    have hcomm : s * numBlk = numBlk * s := Nat.mul_comm s numBlk
    omega
  have hΦ0 : Φ u₀ = 105 * numBlk := by dsimp only [Φ]; rw [hu₀_k]; omega
  exact ⟨z', (he_init.seq hloop).mono (by omega),
    (hz'_fr _ (by decide) (by decide)).trans hDs, hz'_b0, hz'_ble, hz'_val,
    fun p hp1 hp2 hpm hper ↦ hz'_min p hp1 hp2 hpm (by rw [hkeq]; omega) hper, hz'_mem⟩

/-- `br2TruncPeriodCode` writes the exact truncated minimum period of `S` at `mem[dsBase + 8]` in
at most `110 * numBlk + 85 * τ + 220` Word-RAM instructions, preserving all other addresses. -/
theorem br2TruncPeriodCode_exec {w dsBase b τ : ℕ} {S : List ℕ} (x : Data 38)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ S.length S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hDs : x.regs Br2PerReg.rDs = dsBase)
    (hLB : x.regs Br2PerReg.rLastBrk = lastBreakFn S (minPeriod (S.take τ)))
    (hN : x.regs Br2PerReg.rN = S.length) (hT : x.regs Br2PerReg.rTau = τ)
    (hArr : x.regs Br2PerReg.rArr = x.mem (dsBase + 11)) :
    let numBlk := (S.length + τ / 3 - 1) / (τ / 3)
    ∃ y, ExecWithin w br2TruncPeriodCode x y (110 * numBlk + 85 * τ + 220) ∧
      y.mem (dsBase + 8) = (if 2 * minPeriod S ≤ S.length then minPeriod S else S.length) ∧
      (∀ a, a ≠ dsBase + 8 → y.mem a = x.mem a) := by
  set n := S.length
  set s := τ / 3
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  set ptrArr := x.mem (dsBase + 11)
  have ⟨hτ, h2τ, _, _, _, _, _, hm3, _, _, hm6, hm7, _, _, _, _⟩ := hrep
  change x.mem (dsBase + 3) = s at hm3
  change x.mem (dsBase + 6) = q at hm6
  change x.mem (dsBase + 7) = m₀ at hm7
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf2 : Fits w 2 := hfit.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hfit.fit_ds.of_le (by omega)
  have hf6 : Fits w 6 := hfit.fit_ds.of_le (by omega)
  have hf7 : Fits w 7 := hfit.fit_ds.of_le (by omega)
  have hf8 : Fits w 8 := hfit.fit_ds.of_le (by omega)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c0 ← #2; Br2PerReg.rHalf ← Br2PerReg.rN / Br2PerReg.c0;
      Br2PerReg.rBest ← Br2PerReg.rN;
      Br2PerReg.c0 ← #3; Br2PerReg.c0 ← Br2PerReg.rDs + Br2PerReg.c0;
      Br2PerReg.rS ← *Br2PerReg.c0; Br2PerReg.c0 ← #1;
      Br2PerReg.rNumBlk ← Br2PerReg.rN + Br2PerReg.rS;
      Br2PerReg.rNumBlk ← Br2PerReg.rNumBlk - Br2PerReg.c0;
      Br2PerReg.rNumBlk ← Br2PerReg.rNumBlk / Br2PerReg.rS ]) x x₁ 10 ∧
      x₁.regs Br2PerReg.rDs = dsBase ∧ x₁.regs Br2PerReg.rLastBrk = lastBreakFn S q ∧
      x₁.regs Br2PerReg.rN = n ∧ x₁.regs Br2PerReg.rTau = τ ∧ x₁.regs Br2PerReg.rArr = ptrArr ∧
      x₁.regs Br2PerReg.rBest = n ∧ x₁.regs Br2PerReg.rHalf = n / 2 ∧
      x₁.regs Br2PerReg.rS = s ∧ x₁.regs Br2PerReg.rNumBlk = numBlk ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hm3, hf1, hf2, hf3,
      hfit.fit_n.of_le (by have := Nat.div_le_self n 2; omega : n / 2 ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 3 ≤ _),
      hfit.fit_n.of_le (by omega : n + s ≤ _), hfit.fit_n.of_le (by omega : n + s - 1 ≤ _),
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hLB], by wram_simp [hN], by wram_simp [hT],
      by wram_simp [hArr], by wram_simp, by wram_simp, by wram_simp, by wram_simp [numBlk], rfl⟩
  obtain ⟨x₁, he_i1, h1_ds, h1_lb, h1_n, h1_t, h1_arr, h1_best, h1_half, h1_s, h1_nb, h1_mem⟩ := hi1
  have hi2 : ∃ x₂, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c0 ← #6; Br2PerReg.c0 ← Br2PerReg.rDs + Br2PerReg.c0;
      Br2PerReg.rQ ← *Br2PerReg.c0;
      Br2PerReg.c0 ← #7; Br2PerReg.c0 ← Br2PerReg.rDs + Br2PerReg.c0;
      Br2PerReg.rM0 ← *Br2PerReg.c0 ]) x₁ x₂ 6 ∧
      x₂.regs Br2PerReg.rDs = dsBase ∧ x₂.regs Br2PerReg.rLastBrk = lastBreakFn S q ∧
      x₂.regs Br2PerReg.rN = n ∧ x₂.regs Br2PerReg.rTau = τ ∧ x₂.regs Br2PerReg.rArr = ptrArr ∧
      x₂.regs Br2PerReg.rBest = n ∧ x₂.regs Br2PerReg.rHalf = n / 2 ∧
      x₂.regs Br2PerReg.rS = s ∧ x₂.regs Br2PerReg.rNumBlk = numBlk ∧
      x₂.regs Br2PerReg.rQ = q ∧ x₂.regs Br2PerReg.rM0 = m₀ ∧ x₂.mem = x.mem := by
    clear he_i1
    refine WP.exists_execWithin ?_
    wram_exec [h1_ds, h1_mem, hm6, hm7, hf6, hf7,
      hfit.fit_ds.of_le (by omega : dsBase + 6 ≤ _), hfit.fit_ds.of_le (by omega : dsBase + 7 ≤ _)]
    exact ⟨by wram_simp [h1_ds], by wram_simp [h1_lb], by wram_simp [h1_n], by wram_simp [h1_t],
      by wram_simp [h1_arr], by wram_simp [h1_best], by wram_simp [h1_half], by wram_simp [h1_s],
      by wram_simp [h1_nb], by wram_simp, by wram_simp, h1_mem⟩
  obtain ⟨x₂, he_i2, h2_ds, h2_lb, h2_n, h2_t, h2_arr, h2_best, h2_half, h2_s, h2_nb, h2_q,
    h2_m0, h2_mem⟩ := hi2
  obtain ⟨x₃, he_c1, h3_fr, h3_ble, h3_val, h3_c1, h3_mem⟩ :=
    br2PerCase1Code_exec x₂ hq_le hm0_lt (h2_mem.symm ▸ hrep) (h2_mem.symm ▸ hfit)
      h2_ds h2_lb h2_n h2_t (h2_mem.symm ▸ h2_arr) h2_best h2_half h2_s h2_nb h2_q h2_m0
  have h3_mem' : x₃.mem = x.mem := h3_mem.trans h2_mem
  obtain ⟨x₄, he_c2, h4_fr, h4_le3, h4_ble, h4_val, h4_c2, h4_mem⟩ :=
    br2PerCase2Code_exec x₃ hm0_lt (h3_mem'.symm ▸ hrep) (h3_mem'.symm ▸ hfit)
      ((h3_fr _ (by decide) (by decide)).trans h2_ds)
      ((h3_fr _ (by decide) (by decide)).trans h2_n) rfl
      ((h3_fr _ (by decide) (by decide)).trans h2_half)
      ((h3_fr _ (by decide) (by decide)).trans h2_m0) h3_ble h3_val
  have h4_mem' : x₄.mem = x.mem := h4_mem.trans h3_mem'
  obtain ⟨x₅, he_c3, h5_ds, h5_le4, h5_ble, h5_val, h5_c3, h5_mem⟩ :=
    br2PerCase3Code_exec x₄ hq_le hm0_lt (h4_mem'.symm ▸ hrep) (h4_mem'.symm ▸ hfit)
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_ds))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_n))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_t))
      (h4_mem'.symm ▸ (h4_fr _ (by decide) (by decide)).trans
        ((h3_fr _ (by decide) (by decide)).trans h2_arr)) rfl
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_half))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_s))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_nb))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_q))
      ((h4_fr _ (by decide) (by decide)).trans ((h3_fr _ (by decide) (by decide)).trans h2_m0))
      h4_ble h4_val
  have h5_mem' : x₅.mem = x.mem := h5_mem.trans h4_mem'
  set best := x₅.regs Br2PerReg.rBest
  have hbest_le_all : ∀ p, 1 ≤ p → 2 * p ≤ n → IsPeriod S p → best ≤ p := by
    intro p hp1 hp2 hper
    rcases lt_trichotomy p (n - m₀) with hlt | heq | hgt
    · exact h5_c3 p hp1 hp2 hlt hper
    · subst heq; exact h5_le4.trans (h4_c2 hp2 hper)
    · exact h5_le4.trans (h4_le3.trans (h3_c1 p hp1 hp2 hgt hper))
  have hbest_eq : best = if 2 * minPeriod S ≤ n then minPeriod S else n := by
    split_ifs with hmp
    · have hmp_pos : 1 ≤ minPeriod S := minPeriod_pos (by omega)
      have hmp_per : IsPeriod S (minPeriod S) := isPeriod_minPeriod (by omega)
      have hle : best ≤ minPeriod S := hbest_le_all (minPeriod S) hmp_pos hmp hmp_per
      obtain ⟨hb_pos, _, hb_per⟩ := h5_val (by omega)
      have hge : minPeriod S ≤ best := minPeriod_le_of_isPeriod hb_pos hb_per
      omega
    · by_contra hne
      obtain ⟨hb_pos, hb2, hb_per⟩ := h5_val (by omega)
      have hge : minPeriod S ≤ best := minPeriod_le_of_isPeriod hb_pos hb_per
      omega
  have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
      Br2PerReg.c0 ← #8; Br2PerReg.c0 ← Br2PerReg.rDs + Br2PerReg.c0;
      *Br2PerReg.c0 ← Br2PerReg.rBest ]) x₅ y 3 ∧
      y.mem (dsBase + 8) = best ∧ ∀ a, a ≠ dsBase + 8 → y.mem a = x.mem a := by
    clear he_i1 he_i2 he_c1 he_c2 he_c3
    have hbest_r : x₅.regs Br2PerReg.rBest = best := rfl
    refine WP.exists_execWithin ?_
    wram_exec [h5_ds, hbest_r, hf8, hfit.fit_ds.of_le (by omega : dsBase + 8 ≤ _)]
    exact ⟨by wram_simp, fun a ha ↦ by wram_simp [Function.update_of_ne ha, h5_mem']⟩
  obtain ⟨y, he_fin, hy_val, hy_fr⟩ := hfin
  exact ⟨y, (he_i1.seq (he_i2.seq (he_c1.seq (he_c2.seq (he_c3.seq he_fin))))).mono
    (by dsimp only [numBlk, n, s, q]; omega), hy_val.trans hbest_eq, hy_fr⟩

end Papers.arxiv_2411_03784
