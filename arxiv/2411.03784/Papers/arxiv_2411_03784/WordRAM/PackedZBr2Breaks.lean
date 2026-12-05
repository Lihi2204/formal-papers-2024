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

public import Papers.arxiv_2411_03784.WordRAM.PackedZOccs

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Packed Z-Structure Construction: Branch 2 Break Scan (`br2NextBreakCode`)

This module implements and verifies the `O(n / τ + τ)`-time backward break scanner
`br2NextBreakCode` for Branch 2 Mode 2 (`q = minPeriod (S.take τ) ≤ s = τ / 3`,
`m₀ = maxPeriodPrefixLen S q < |S|`), computing both:
1. `nextBreak[k] = nextBreakFn S q s k = firstBreakFrom S q ((k + 1) * s)` for all `k < numBlk`
   in `[ptrArr, ptrArr + numBlk)`, and
2. `lastBrk = lastBreakFn S q`, returned in register `Br2NbReg.rLastBrk`.

## Main definitions

* `Papers.arxiv_2411_03784.Br2NbReg`, `Papers.arxiv_2411_03784.br2NextBreakCode`:
  `O(n / τ + τ)`-time backward `q`-break scanner.

## Main results

* `Papers.arxiv_2411_03784.firstBreakFrom_eq_of_ge`,
  `Papers.arxiv_2411_03784.firstBreakFrom_eq_of_lcp`,
  `Papers.arxiv_2411_03784.lastBreakFn_eq_of_spec`: pure `firstBreakFrom` / `lastBreakFn`
  characterization lemmas.
* `Papers.arxiv_2411_03784.br2NextBreakCode_exec`: proves `nextBreak[0..numBlk)` and
  `lastBreakFn S q` computation in at most `160 * numBlk + 100 * (τ / 3) + 30` Word-RAM
  instructions.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Cslib.DataStructure

/-! ## Pure `q`-break recurrence lemmas -/

/-- Block-step recurrence for `firstBreakFrom` via `lcpLen`: if `pos + len ≤ S.length - q`, then
`firstBreakFrom S q pos` is `pos + d` when `d = min len (lcpLen (S.drop pos) (S.drop (pos + q)))`
is `< len`, and equals `firstBreakFrom S q (pos + len)` otherwise. -/
theorem firstBreakFrom_eq_of_lcp {α : Type*} [DecidableEq α] {S : List α} {q pos len : ℕ}
    (hpos : pos + len ≤ S.length - q) :
    let d := min len (List.lcpLen (S.drop pos) (S.drop (pos + q)))
    firstBreakFrom S q pos = if d < len then pos + d else firstBreakFrom S q (pos + len) := by
  intro d
  have hd_le_len : d ≤ len := min_le_left _ _
  have hd_le_lcp : d ≤ List.lcpLen (S.drop pos) (S.drop (pos + q)) := min_le_right _ _
  have hno_d : ∀ x, pos ≤ x → x < pos + d → ¬ IsBreak S q x := by
    intro x hx1 hx2 ⟨hxq, hne⟩
    have htake := ((List.le_lcpLen_iff).mp hd_le_lcp).2.2
    have hlen : x - pos < ((S.drop pos).take d).length := by
      simp only [List.length_take, List.length_drop]; omega
    have hg := congrArg (fun u : List α ↦ u[x - pos]?) htake
    rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem (htake ▸ hlen)] at hg
    have hv := Option.some.inj hg
    simp only [List.getElem_take, List.getElem_drop,
      show pos + (x - pos) = x by omega, show pos + q + (x - pos) = x + q by omega] at hv
    exact hne hv
  have hsp1 := firstBreakFrom_spec S q pos (by omega)
  split_ifs with hlt
  · have hbr_d : IsBreak S q (pos + d) := by
      refine ⟨by omega, fun heq ↦ ?_⟩
      have hd1 : d + 1 ≤ List.lcpLen (S.drop pos) (S.drop (pos + q)) := by
        rw [List.le_lcpLen_iff]
        refine ⟨by simp only [List.length_drop]; omega,
          by simp only [List.length_drop]; omega, ?_⟩
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop]; omega
        · intro t ht1 ht2
          simp only [List.length_take, List.length_drop] at ht1
          simp only [List.getElem_take, List.getElem_drop]
          by_cases htd : t < d
          · by_contra hne
            exact hno_d (pos + t) (by omega) (by omega)
              ⟨by omega, by simpa only [show pos + t + q = pos + q + t by omega] using hne⟩
          · have hteq : t = d := by omega
            subst hteq
            simpa only [show pos + q + d = pos + d + q by omega] using heq
      have : List.lcpLen (S.drop pos) (S.drop (pos + q)) = d := by omega
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hno_d _ hsp1.1 h1 (hsp1.2.2.2 (by omega))
    · exact hsp1.2.2.1 (pos + d) (by omega) h2 hbr_d
  · have hd_eq : d = len := by omega
    have hsp2 := firstBreakFrom_spec S q (pos + len) hpos
    have hge : pos + len ≤ firstBreakFrom S q pos := by
      by_contra hlt'
      exact hno_d _ hsp1.1 (by omega) (hsp1.2.2.2 (by omega))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact hsp2.2.2.1 _ hge h1 (hsp1.2.2.2 (by omega))
    · exact hsp1.2.2.1 _ (by omega) h2 (hsp2.2.2.2 (by omega))

/-- Uniqueness characterization of `lastBreakFn`: if `IsBreak S q x` and no `y > x` is a
`q`-break, then `x = lastBreakFn S q`. -/
theorem lastBreakFn_eq_of_spec {α : Type*} [DecidableEq α] {S : List α} {q x : ℕ}
    (hq : q ≤ S.length) (hbr : IsBreak S q x) (hmax : ∀ y, x < y → ¬ IsBreak S q y) :
    x = lastBreakFn S q := by
  have hm0_lt : maxPeriodPrefixLen S q < S.length := by
    by_contra hge
    have hm0_eq : maxPeriodPrefixLen S q = S.length :=
      Nat.le_antisymm (maxPeriodPrefixLen_le_length hq) (Nat.le_of_not_lt hge)
    have hper : IsPeriod S q := by
      have := (isPeriod_take_iff_le_maxPeriodPrefixLen hq le_rfl).mpr (le_of_eq hm0_eq.symm)
      simpa only [List.take_length] using this
    exact hbr.2 (hper x hbr.1)
  have hsp := lastBreakFn_spec hq hm0_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact hmax _ h1 hsp.2.1
  · exact hsp.2.2 _ h2 hbr

/-! ## `O(n / τ + τ)` backward `q`-break scanner (`br2NextBreakCode`) -/

namespace Br2NbReg

/-- Input: base of `packString b τ S`. -/
abbrev rA : Fin 34 := 0
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 34 := 1
/-- Input: bits per letter `b ≥ 1`. -/
abbrev rB : Fin 34 := 2
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 34 := 3
/-- Input: short prefix period `q = minPeriod (S.take τ) ≤ τ / 3`. -/
abbrev rQ : Fin 34 := 4
/-- Input: base of `firstDiffFn b τ` lookup table. -/
abbrev rFdTbl : Fin 34 := 5
/-- Input: output base `ptrArr` (`nextBreak[0..numBlk)` written here). -/
abbrev rArr : Fin 34 := 6
/-- Output: rightmost `q`-break `lastBreakFn S q`. -/
abbrev rLastBrk : Fin 34 := 7
private abbrev rS : Fin 34 := 8
private abbrev rNumW : Fin 34 := 9
private abbrev rK : Fin 34 := 10
private abbrev rCurNB : Fin 34 := 11
private abbrev rNQ : Fin 34 := 12
private abbrev rPos : Fin 34 := 13
private abbrev rLen : Fin 34 := 14
private abbrev rZero : Fin 34 := 15
private abbrev rD : Fin 34 := 16
private abbrev rU : Fin 34 := 17
private abbrev rT : Fin 34 := 18
private abbrev rOne : Fin 34 := 19
private abbrev c0 : Fin 34 := 20
private abbrev c1 : Fin 34 := 21
private abbrev c2 : Fin 34 := 22
private abbrev c3 : Fin 34 := 23
private abbrev c4 : Fin 34 := 24
private abbrev c5 : Fin 34 := 25
private abbrev c6 : Fin 34 := 26

end Br2NbReg

private def br2NbExtMap (r : Fin 14) : Fin 34 := ⟨r.val + 20, by omega⟩

private theorem br2NbExtMap_inj : Function.Injective br2NbExtMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br2NbExtMap] at this; omega)

private theorem br2NbExtMap_ne_low (r : Fin 34) (hr : r.val < 20) :
    ∀ j : Fin 14, br2NbExtMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br2NbExtMap] at this; omega

private def br2NbBlockDiffCode : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ c0 ← rA; c1 ← rNumW; c2 ← rTau; c3 ← rB; c4 ← rPos; c5 ← rLen ])
    (.seq (extractPackedCode.rename br2NbExtMap)
      (.seq (ram[ rU ← c6; c0 ← rA; c1 ← rNumW; c2 ← rTau; c3 ← rB;
                  c4 ← rPos + rQ; c5 ← rLen ])
        (.seq (extractPackedCode.rename br2NbExtMap)
          (ram[ rD ← rU ^^^ c6; rD ← rFdTbl + rD; rD ← *rD;
                if rLen < rD then [ rD ← rLen ] else [ c0 ← #0 ] ]))))

private def br2NbFindLastIter : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ rT ← rT - rOne; c0 ← rA; c1 ← rNumW; c2 ← rTau; c3 ← rB;
             c4 ← rPos + rT; c5 ← rOne ])
    (.seq (extractPackedCode.rename br2NbExtMap)
      (.seq (ram[ rU ← c6; c0 ← rA; c1 ← rNumW; c2 ← rTau; c3 ← rB;
                  c4 ← rPos + rT; c4 ← c4 + rQ; c5 ← rOne ])
        (.seq (extractPackedCode.rename br2NbExtMap)
          (ram[ if rU = c6 then [ c0 ← #0 ]
                else [ rLastBrk ← rPos + rT; rT ← #0 ] ]))))

private def br2NbFindLastCode : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ rT ← rLen ]) (.loop (.lt rZero rT) br2NbFindLastIter)

private def br2NbCheckBlockCode : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ rLen ← rNQ - rPos; if rS < rLen then [ rLen ← rS ] else [ c0 ← #0 ] ])
    (.seq br2NbBlockDiffCode
      (.branch (.lt rD rLen)
        (.seq (ram[ rCurNB ← rPos + rD ])
          (.branch (.eq rLastBrk rN) br2NbFindLastCode (ram[ c0 ← #0 ])))
        (ram[ c0 ← #0 ])))

private def br2NbBody : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ rK ← rK - rOne; c0 ← rArr + rK; *c0 ← rCurNB; rPos ← rK * rS ])
    (.branch (.lt rPos rNQ) br2NbCheckBlockCode (ram[ c0 ← #0 ]))

/-- Computes `nextBreak[0..numBlk)` at `rArr` and returns `lastBreakFn S q` in `rLastBrk` in
`O(n / τ + τ)` Word-RAM time. -/
def br2NextBreakCode : Code .standard 34 :=
  open Br2NbReg in
  .seq (ram[ rZero ← #0; rOne ← #1; c0 ← #3; rS ← rTau / c0;
             rNumW ← rN + rTau; rNumW ← rNumW - rOne; rNumW ← rNumW / rTau ])
    (.seq (ram[ rK ← rN + rS; rK ← rK - rOne; rK ← rK / rS;
                rNQ ← rN - rQ; rCurNB ← rNQ; rLastBrk ← rN ])
      (.loop (.lt rZero rK) br2NbBody))

private theorem br2NbBlockDiffCode_exec {w b τ q arr fdTbl pos len : ℕ} {S : List ℕ} (z : Data 34)
    (hτ : 1 ≤ τ) (hb : 1 ≤ b) (hlen_le : len ≤ τ) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hpos_len : pos + len ≤ S.length - q) (hq_le : q ≤ S.length)
    (hA_r : z.regs Br2NbReg.rA = arr) (hN_r : z.regs Br2NbReg.rN = S.length)
    (hB_r : z.regs Br2NbReg.rB = b) (hT_r : z.regs Br2NbReg.rTau = τ)
    (hQ_r : z.regs Br2NbReg.rQ = q) (hFd_r : z.regs Br2NbReg.rFdTbl = fdTbl)
    (hNW_r : z.regs Br2NbReg.rNumW = (S.length + τ - 1) / τ)
    (hPos_r : z.regs Br2NbReg.rPos = pos) (hLen_r : z.regs Br2NbReg.rLen = len)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (fdTbl + d) = firstDiffFn b τ d)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_fd : Fits w (fdTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (S.length + τ)) :
    ∃ z', ExecWithin w br2NbBlockDiffCode z z' 102 ∧
      (∀ r : Fin 34, r.val < 16 → z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rOne = z.regs Br2NbReg.rOne ∧
      z'.regs Br2NbReg.rD = min len (List.lcpLen (S.drop pos) (S.drop (pos + q))) ∧
      z'.mem = z.mem := by
  set n := S.length
  set numW := (n + τ - 1) / τ
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_fd.of_le (by omega))
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br2NbReg.c0 ← Br2NbReg.rA; Br2NbReg.c1 ← Br2NbReg.rNumW;
      Br2NbReg.c2 ← Br2NbReg.rTau; Br2NbReg.c3 ← Br2NbReg.rB;
      Br2NbReg.c4 ← Br2NbReg.rPos; Br2NbReg.c5 ← Br2NbReg.rLen ]) z z₁ 6 ∧
      (∀ r : Fin 34, r.val < 20 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2NbReg.c0 = arr ∧ z₁.regs Br2NbReg.c1 = numW ∧
      z₁.regs Br2NbReg.c2 = τ ∧ z₁.regs Br2NbReg.c3 = b ∧
      z₁.regs Br2NbReg.c4 = pos ∧ z₁.regs Br2NbReg.c5 = len ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hA_r, hNW_r, hT_r, hB_r, hPos_r, hLen_r]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_mem⟩ := hs1
  obtain ⟨z₂, he2, ⟨h2_c6, h2_mem, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post br2NbExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := len) (S := S)
        (z₁.comap br2NbExtMap) hτ hb (le_of_lt hτb_lt_w) hlen_le hS
        (by change z₁.regs Br2NbReg.c1 = numW; exact h1_c1)
        (by change z₁.regs Br2NbReg.c2 = τ; exact h1_c2)
        (by change z₁.regs Br2NbReg.c3 = b; exact h1_c3)
        (by change z₁.regs Br2NbReg.c5 = len; exact h1_c5)
        (by change Block.HoldsList (z₁.regs Br2NbReg.c0) _ z₁.mem; rwa [h1_c0, h1_mem])
        (by change Fits w (z₁.regs Br2NbReg.c0 + numW); rwa [h1_c0])
        (by change Fits w (z₁.regs Br2NbReg.c4 + 1); rw [h1_c4]; exact hf_n.of_le (by omega)))
  change z₂.regs Br2NbReg.c6 = packChunk b S (z₁.regs Br2NbReg.c4) len at h2_c6
  rw [h1_c4] at h2_c6
  have h2_low : ∀ r : Fin 34, r.val < 20 → z₂.regs r = z.regs r := fun r hr ↦
    (h2_rfr r (br2NbExtMap_ne_low r hr)).trans (h1_fr r hr)
  have h2_mem' : z₂.mem = z.mem := h2_mem.trans h1_mem
  have hs3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rU ← Br2NbReg.c6; Br2NbReg.c0 ← Br2NbReg.rA; Br2NbReg.c1 ← Br2NbReg.rNumW;
      Br2NbReg.c2 ← Br2NbReg.rTau; Br2NbReg.c3 ← Br2NbReg.rB;
      Br2NbReg.c4 ← Br2NbReg.rPos + Br2NbReg.rQ; Br2NbReg.c5 ← Br2NbReg.rLen ]) z₂ z₃ 7 ∧
      (∀ r : Fin 34, r.val < 16 → z₃.regs r = z.regs r) ∧
      z₃.regs Br2NbReg.rOne = z.regs Br2NbReg.rOne ∧
      z₃.regs Br2NbReg.rU = packChunk b S pos len ∧
      z₃.regs Br2NbReg.c0 = arr ∧ z₃.regs Br2NbReg.c1 = numW ∧
      z₃.regs Br2NbReg.c2 = τ ∧ z₃.regs Br2NbReg.c3 = b ∧
      z₃.regs Br2NbReg.c4 = pos + q ∧ z₃.regs Br2NbReg.c5 = len ∧ z₃.mem = z.mem := by
    clear he1 he2 h2_rfr hA
    have h2_A := (h2_low _ (by decide)).trans hA_r
    have h2_NW := (h2_low _ (by decide)).trans hNW_r
    have h2_T := (h2_low _ (by decide)).trans hT_r
    have h2_B := (h2_low _ (by decide)).trans hB_r
    have h2_Pos := (h2_low _ (by decide)).trans hPos_r
    have h2_Q := (h2_low _ (by decide)).trans hQ_r
    have h2_Len := (h2_low _ (by decide)).trans hLen_r
    have h2_One : z₂.regs Br2NbReg.rOne = z.regs Br2NbReg.rOne := h2_low _ (by decide)
    refine WP.exists_execWithin ?_
    wram_exec [h2_c6, h2_A, h2_NW, h2_T, h2_B, h2_Pos, h2_Q, h2_Len,
      hf_n.of_le (by omega : pos + q ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h2_One], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, h2_mem'⟩
    have h := h2_low r (by omega)
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z₃, he3, h3_fr, h3_one, h3_u, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_mem⟩ := hs3
  obtain ⟨z₄, he4, ⟨h4_c6, h4_mem, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post br2NbExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := len) (S := S)
        (z₃.comap br2NbExtMap) hτ hb (le_of_lt hτb_lt_w) hlen_le hS
        (by change z₃.regs Br2NbReg.c1 = numW; exact h3_c1)
        (by change z₃.regs Br2NbReg.c2 = τ; exact h3_c2)
        (by change z₃.regs Br2NbReg.c3 = b; exact h3_c3)
        (by change z₃.regs Br2NbReg.c5 = len; exact h3_c5)
        (by change Block.HoldsList (z₃.regs Br2NbReg.c0) _ z₃.mem; rwa [h3_c0, h3_mem])
        (by change Fits w (z₃.regs Br2NbReg.c0 + numW); rwa [h3_c0])
        (by change Fits w (z₃.regs Br2NbReg.c4 + 1); rw [h3_c4]; exact hf_n.of_le (by omega)))
  change z₄.regs Br2NbReg.c6 = packChunk b S (z₃.regs Br2NbReg.c4) len at h4_c6
  rw [h3_c4] at h4_c6
  have h4_low : ∀ r : Fin 34, r.val < 16 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (br2NbExtMap_ne_low r (by omega))).trans (h3_fr r hr)
  have h4_one : z₄.regs Br2NbReg.rOne = z.regs Br2NbReg.rOne :=
    (h4_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h3_one
  have h4_u : z₄.regs Br2NbReg.rU = packChunk b S pos len :=
    (h4_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h3_u
  have h4_mem' : z₄.mem = z.mem := h4_mem.trans h3_mem
  set uVal := packChunk b S pos len
  set vVal := packChunk b S (pos + q) len
  have hu_lt : uVal < 2 ^ (τ * b) := (packChunk_lt hS pos len).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hlen_le))
  have hv_lt : vVal < 2 ^ (τ * b) := (packChunk_lt hS (pos + q) len).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b hlen_le))
  have hxor_lt : uVal ^^^ vVal < 2 ^ (τ * b) := Nat.xor_lt_two_pow hu_lt hv_lt
  have hfd_read : z.mem (fdTbl + (uVal ^^^ vVal)) = firstDiffFn b τ (uVal ^^^ vVal) :=
    hFd _ hxor_lt
  have hmin_eq : min len (firstDiffFn b τ (uVal ^^^ vVal)) =
      min len (List.lcpLen (S.drop pos) (S.drop (pos + q))) :=
    min_firstDiffFn_xor_eq_lcpLen hlen_le hS (by omega) (by omega)
  have hs5 : ∃ z', ExecWithin (B := .standard) w (ram[
      Br2NbReg.rD ← Br2NbReg.rU ^^^ Br2NbReg.c6;
      Br2NbReg.rD ← Br2NbReg.rFdTbl + Br2NbReg.rD;
      Br2NbReg.rD ← *Br2NbReg.rD;
      if Br2NbReg.rLen < Br2NbReg.rD then [ Br2NbReg.rD ← Br2NbReg.rLen ]
      else [ Br2NbReg.c0 ← #0 ] ]) z₄ z' 7 ∧
      (∀ r : Fin 34, r.val < 16 → z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rOne = z.regs Br2NbReg.rOne ∧
      z'.regs Br2NbReg.rD = min len (List.lcpLen (S.drop pos) (S.drop (pos + q))) ∧
      z'.mem = z.mem := by
    clear he1 he2 he3 he4 h2_rfr h4_rfr hA
    have h4_fd := (h4_low _ (by decide)).trans hFd_r
    have h4_len := (h4_low _ (by decide)).trans hLen_r
    by_cases hlt : len < firstDiffFn b τ (uVal ^^^ vVal) <;> refine WP.exists_execWithin ?_
    · wram_exec [h4_u, h4_c6, h4_fd, h4_len, h4_mem', hfd_read, hlt,
        hf_fd.of_le (by omega : uVal ^^^ vVal ≤ _),
        hf_fd.of_le (by omega : fdTbl + (uVal ^^^ vVal) ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [h4_one],
        by wram_simp [← hmin_eq]; omega, h4_mem'⟩
      have h := h4_low r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    · wram_exec [h4_u, h4_c6, h4_fd, h4_len, h4_mem', hfd_read, hlt, hf0,
        hf_fd.of_le (by omega : uVal ^^^ vVal ≤ _),
        hf_fd.of_le (by omega : fdTbl + (uVal ^^^ vVal) ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [h4_one],
        by wram_simp [← hmin_eq]; omega, h4_mem'⟩
      have h := h4_low r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z', he5, rest⟩ := hs5
  exact ⟨z', (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), rest⟩

private theorem br2NbFindLastIter_exec {w b τ q arr pos len tv : ℕ} {S : List ℕ} (z : Data 34)
    (hτ : 1 ≤ τ) (hb : 1 ≤ b) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hpos_len : pos + len ≤ S.length - q) (hq_le : q ≤ S.length)
    (ht_pos : 0 < tv) (ht_le : tv ≤ len)
    (hA_r : z.regs Br2NbReg.rA = arr) (hN_r : z.regs Br2NbReg.rN = S.length)
    (hB_r : z.regs Br2NbReg.rB = b) (hT_r : z.regs Br2NbReg.rTau = τ)
    (hQ_r : z.regs Br2NbReg.rQ = q) (hNW_r : z.regs Br2NbReg.rNumW = (S.length + τ - 1) / τ)
    (hPos_r : z.regs Br2NbReg.rPos = pos) (hT_var : z.regs Br2NbReg.rT = tv)
    (hOne_r : z.regs Br2NbReg.rOne = 1)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_n : Fits w (S.length + τ)) (hτb_le : τ * b ≤ w) :
    let idx := pos + (tv - 1)
    ∃ z', ExecWithin w br2NbFindLastIter z z' 102 ∧
      (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLastBrk → z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rOne = 1 ∧
      z'.regs Br2NbReg.rLastBrk =
        (if S[idx]'(by omega) = S[idx + q]'(by omega) then z.regs Br2NbReg.rLastBrk else idx) ∧
      z'.regs Br2NbReg.rT =
        (if S[idx]'(by omega) = S[idx + q]'(by omega) then tv - 1 else 0) ∧
      z'.mem = z.mem := by
  set n := S.length
  set numW := (n + τ - 1) / τ
  set t' := tv - 1
  set idx := pos + t'
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have h1_char : ∀ p (hp : p < n), packChunk b S p 1 = S[p]'hp := fun p hp ↦ by
    have hlt1 : packChunk b S p 1 < 2 ^ (1 * b) := packChunk_lt hS p 1
    have hlt2 : S[p]'hp < 2 ^ (1 * b) := by
      rw [Nat.one_mul]; exact hS _ (List.getElem_mem hp)
    refine eq_of_forall_laneGet_eq_of_lt hlt1 hlt2 fun j hj ↦ ?_
    have hj0 : j = 0 := by omega
    subst hj0
    rw [laneGet_packChunk hS]
    simp only [Nat.lt_one_iff, ↓reduceIte, Nat.add_zero, laneGet_eq_div_mod, Nat.zero_mul,
      pow_zero, Nat.div_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
      Option.getD_some, Nat.mod_eq_of_lt (hS _ (List.getElem_mem hp))]
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rT ← Br2NbReg.rT - Br2NbReg.rOne;
      Br2NbReg.c0 ← Br2NbReg.rA; Br2NbReg.c1 ← Br2NbReg.rNumW;
      Br2NbReg.c2 ← Br2NbReg.rTau; Br2NbReg.c3 ← Br2NbReg.rB;
      Br2NbReg.c4 ← Br2NbReg.rPos + Br2NbReg.rT; Br2NbReg.c5 ← Br2NbReg.rOne ]) z z₁ 7 ∧
      (∀ r : Fin 34, r.val < 16 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2NbReg.rOne = 1 ∧ z₁.regs Br2NbReg.rT = t' ∧
      z₁.regs Br2NbReg.c0 = arr ∧ z₁.regs Br2NbReg.c1 = numW ∧
      z₁.regs Br2NbReg.c2 = τ ∧ z₁.regs Br2NbReg.c3 = b ∧
      z₁.regs Br2NbReg.c4 = idx ∧ z₁.regs Br2NbReg.c5 = 1 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hT_var, hOne_r, hA_r, hNW_r, hT_r, hB_r, hPos_r,
      hf_n.of_le (by omega : t' ≤ _), hf_n.of_le (by omega : idx ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [hOne_r], by wram_simp [t'], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [idx, t'], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_one, h1_t, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_mem⟩ := hs1
  obtain ⟨z₂, he2, ⟨h2_c6, h2_mem, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post br2NbExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := 1) (S := S)
        (z₁.comap br2NbExtMap) hτ hb hτb_le hτ hS
        (by change z₁.regs Br2NbReg.c1 = numW; exact h1_c1)
        (by change z₁.regs Br2NbReg.c2 = τ; exact h1_c2)
        (by change z₁.regs Br2NbReg.c3 = b; exact h1_c3)
        (by change z₁.regs Br2NbReg.c5 = 1; exact h1_c5)
        (by change Block.HoldsList (z₁.regs Br2NbReg.c0) _ z₁.mem; rwa [h1_c0, h1_mem])
        (by change Fits w (z₁.regs Br2NbReg.c0 + numW); rwa [h1_c0])
        (by change Fits w (z₁.regs Br2NbReg.c4 + 1); rw [h1_c4]; exact hf_n.of_le (by omega)))
  change z₂.regs Br2NbReg.c6 = packChunk b S (z₁.regs Br2NbReg.c4) 1 at h2_c6
  rw [h1_c4, h1_char idx (by omega)] at h2_c6
  have h2_low : ∀ r : Fin 34, r.val < 16 → z₂.regs r = z.regs r := fun r hr ↦
    (h2_rfr r (br2NbExtMap_ne_low r (by omega))).trans (h1_fr r hr)
  have h2_t : z₂.regs Br2NbReg.rT = t' := (h2_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h1_t
  have h2_one : z₂.regs Br2NbReg.rOne = 1 :=
    (h2_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h1_one
  have h2_mem' : z₂.mem = z.mem := h2_mem.trans h1_mem
  have hs3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rU ← Br2NbReg.c6; Br2NbReg.c0 ← Br2NbReg.rA; Br2NbReg.c1 ← Br2NbReg.rNumW;
      Br2NbReg.c2 ← Br2NbReg.rTau; Br2NbReg.c3 ← Br2NbReg.rB;
      Br2NbReg.c4 ← Br2NbReg.rPos + Br2NbReg.rT; Br2NbReg.c4 ← Br2NbReg.c4 + Br2NbReg.rQ;
      Br2NbReg.c5 ← Br2NbReg.rOne ]) z₂ z₃ 8 ∧
      (∀ r : Fin 34, r.val < 16 → z₃.regs r = z.regs r) ∧
      z₃.regs Br2NbReg.rOne = 1 ∧ z₃.regs Br2NbReg.rT = t' ∧
      z₃.regs Br2NbReg.rU = S[idx]'(by omega) ∧
      z₃.regs Br2NbReg.c0 = arr ∧ z₃.regs Br2NbReg.c1 = numW ∧
      z₃.regs Br2NbReg.c2 = τ ∧ z₃.regs Br2NbReg.c3 = b ∧
      z₃.regs Br2NbReg.c4 = idx + q ∧ z₃.regs Br2NbReg.c5 = 1 ∧ z₃.mem = z.mem := by
    clear he1 he2 h2_rfr hA
    have h2_A := (h2_low _ (by decide)).trans hA_r
    have h2_NW := (h2_low _ (by decide)).trans hNW_r
    have h2_T := (h2_low _ (by decide)).trans hT_r
    have h2_B := (h2_low _ (by decide)).trans hB_r
    have h2_Pos := (h2_low _ (by decide)).trans hPos_r
    have h2_Q := (h2_low _ (by decide)).trans hQ_r
    refine WP.exists_execWithin ?_
    wram_exec [h2_c6, h2_A, h2_NW, h2_T, h2_B, h2_Pos, h2_t, h2_Q, h2_one,
      hf_n.of_le (by omega : idx ≤ _), hf_n.of_le (by omega : idx + q ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h2_one], by wram_simp [h2_t], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp [idx], by wram_simp, h2_mem'⟩
    have h := h2_low r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z₃, he3, h3_fr, h3_one, h3_t, h3_u, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_mem⟩ :=
    hs3
  obtain ⟨z₄, he4, ⟨h4_c6, h4_mem, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post br2NbExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := 1) (S := S)
        (z₃.comap br2NbExtMap) hτ hb hτb_le hτ hS
        (by change z₃.regs Br2NbReg.c1 = numW; exact h3_c1)
        (by change z₃.regs Br2NbReg.c2 = τ; exact h3_c2)
        (by change z₃.regs Br2NbReg.c3 = b; exact h3_c3)
        (by change z₃.regs Br2NbReg.c5 = 1; exact h3_c5)
        (by change Block.HoldsList (z₃.regs Br2NbReg.c0) _ z₃.mem; rwa [h3_c0, h3_mem])
        (by change Fits w (z₃.regs Br2NbReg.c0 + numW); rwa [h3_c0])
        (by change Fits w (z₃.regs Br2NbReg.c4 + 1); rw [h3_c4]; exact hf_n.of_le (by omega)))
  change z₄.regs Br2NbReg.c6 = packChunk b S (z₃.regs Br2NbReg.c4) 1 at h4_c6
  rw [h3_c4, h1_char (idx + q) (by omega)] at h4_c6
  have h4_low : ∀ r : Fin 34, r.val < 16 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (br2NbExtMap_ne_low r (by omega))).trans (h3_fr r hr)
  have h4_one : z₄.regs Br2NbReg.rOne = 1 :=
    (h4_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h3_one
  have h4_t : z₄.regs Br2NbReg.rT = t' := (h4_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h3_t
  have h4_u : z₄.regs Br2NbReg.rU = S[idx]'(by omega) :=
    (h4_rfr _ (br2NbExtMap_ne_low _ (by decide))).trans h3_u
  have h4_mem' : z₄.mem = z.mem := h4_mem.trans h3_mem
  have hs5 : ∃ z', ExecWithin (B := .standard) w (ram[
      if Br2NbReg.rU = Br2NbReg.c6 then [ Br2NbReg.c0 ← #0 ]
      else [ Br2NbReg.rLastBrk ← Br2NbReg.rPos + Br2NbReg.rT; Br2NbReg.rT ← #0 ] ]) z₄ z' 5 ∧
      (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLastBrk → z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rOne = 1 ∧
      z'.regs Br2NbReg.rLastBrk =
        (if S[idx]'(by omega) = S[idx + q]'(by omega) then z.regs Br2NbReg.rLastBrk else idx) ∧
      z'.regs Br2NbReg.rT =
        (if S[idx]'(by omega) = S[idx + q]'(by omega) then t' else 0) ∧
      z'.mem = z.mem := by
    clear he1 he2 he3 he4 h2_rfr h4_rfr hA
    have h4_pos := (h4_low _ (by decide)).trans hPos_r
    have h4_lb : z₄.regs Br2NbReg.rLastBrk = z.regs Br2NbReg.rLastBrk := h4_low _ (by decide)
    by_cases heq : S[idx]'(by omega) = S[idx + q]'(by omega) <;> refine WP.exists_execWithin ?_
    · wram_exec [h4_u, h4_c6, heq, hf0]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp [h4_one], by wram_simp [heq, h4_lb],
        by wram_simp [heq, h4_t], h4_mem'⟩
      have h := h4_low r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | wram_simp [h])
    · wram_exec [h4_u, h4_c6, h4_pos, h4_t, heq, hf0, hf_n.of_le (by omega : idx ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp [h4_one], by wram_simp [heq, idx],
        by wram_simp [heq], h4_mem'⟩
      have h := h4_low r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp [h])
  obtain ⟨z', he5, rest⟩ := hs5
  exact ⟨z', (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), rest⟩

private theorem br2NbFindLastCode_exec {w b τ q arr pos len : ℕ} {S : List ℕ} (z : Data 34)
    (hτ : 1 ≤ τ) (hb : 1 ≤ b) (hS : ∀ c ∈ S, c < 2 ^ b)
    (hpos_len : pos + len ≤ S.length - q) (hq_le : q ≤ S.length)
    (hex_br : ∃ d < len, IsBreak S q (pos + d))
    (hno_after : ∀ x, pos + len ≤ x → ¬ IsBreak S q x)
    (hA_r : z.regs Br2NbReg.rA = arr) (hN_r : z.regs Br2NbReg.rN = S.length)
    (hB_r : z.regs Br2NbReg.rB = b) (hT_r : z.regs Br2NbReg.rTau = τ)
    (hQ_r : z.regs Br2NbReg.rQ = q) (hLB_r : z.regs Br2NbReg.rLastBrk = S.length)
    (hNW_r : z.regs Br2NbReg.rNumW = (S.length + τ - 1) / τ)
    (hPos_r : z.regs Br2NbReg.rPos = pos) (hLen_r : z.regs Br2NbReg.rLen = len)
    (hZero_r : z.regs Br2NbReg.rZero = 0) (hOne_r : z.regs Br2NbReg.rOne = 1)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_n : Fits w (S.length + τ)) (hτb_le : τ * b ≤ w) :
    ∃ z', ExecWithin w br2NbFindLastCode z z' (105 * len + 10) ∧
      (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLastBrk → z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rOne = 1 ∧
      z'.regs Br2NbReg.rLastBrk = lastBreakFn S q ∧
      z'.mem = z.mem := by
  set n := S.length
  let I (u : Data 34) : Prop :=
    (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLastBrk → u.regs r = z.regs r) ∧
    u.regs Br2NbReg.rOne = 1 ∧
    u.regs Br2NbReg.rT ≤ len ∧
    ((u.regs Br2NbReg.rLastBrk = n ∧ ∀ x, pos + u.regs Br2NbReg.rT ≤ x → ¬ IsBreak S q x) ∨
     (u.regs Br2NbReg.rLastBrk < n ∧ u.regs Br2NbReg.rT = 0 ∧
       u.regs Br2NbReg.rLastBrk = lastBreakFn S q)) ∧
    u.mem = z.mem
  let Φ (u : Data 34) : ℕ := 105 * u.regs Br2NbReg.rT
  have hinit : ∃ u₀, ExecWithin (B := .standard) w
      (ram[ Br2NbReg.rT ← Br2NbReg.rLen ]) z u₀ 1 ∧ I u₀ ∧ u₀.regs Br2NbReg.rT = len := by
    refine ⟨z.set Br2NbReg.rT len, ?_, ?_, by simp⟩
    · have h := (Exec.copy (B := .standard) (w := w) (x := z)
        (d := Br2NbReg.rT) (s := Br2NbReg.rLen)).within
      simpa only [hLen_r] using h
    · refine ⟨fun r hr _ ↦ ?_, by simp +decide [hOne_r], by simp,
        Or.inl ⟨by simp +decide [hLB_r], by simpa using hno_after⟩, rfl⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | simp +decide)
  obtain ⟨u₀, he_init, hIu₀, hu₀_t⟩ := hinit
  have hstep : ∀ u, I u → (Cond.lt Br2NbReg.rZero Br2NbReg.rT).Holds u →
      ∃ u' T, ExecWithin w br2NbFindLastIter u u' T ∧ I u' ∧ T + 2 + Φ u' ≤ Φ u := by
    rintro u ⟨hu_fr, hu_one, hu_tle, hu_lb, hu_mem⟩ hc
    have hu_zero : u.regs Br2NbReg.rZero = 0 := (hu_fr _ (by decide) (by decide)).trans hZero_r
    have ht_pos : 0 < u.regs Br2NbReg.rT := by simpa only [Cond.holds_lt, hu_zero] using hc
    set tv := u.regs Br2NbReg.rT
    obtain ⟨h_lbn, hno_t⟩ : u.regs Br2NbReg.rLastBrk = n ∧ ∀ x, pos + tv ≤ x → ¬ IsBreak S q x := by
      rcases hu_lb with h1 | ⟨_, ht0, _⟩
      · exact h1
      · omega
    obtain ⟨u', heIt, hu'_fr, hu'_one, hu'_lb, hu'_t, hu'_mem⟩ :=
      br2NbFindLastIter_exec u hτ hb hS hpos_len hq_le ht_pos hu_tle
        ((hu_fr _ (by decide) (by decide)).trans hA_r)
        ((hu_fr _ (by decide) (by decide)).trans hN_r)
        ((hu_fr _ (by decide) (by decide)).trans hB_r)
        ((hu_fr _ (by decide) (by decide)).trans hT_r)
        ((hu_fr _ (by decide) (by decide)).trans hQ_r)
        ((hu_fr _ (by decide) (by decide)).trans hNW_r)
        ((hu_fr _ (by decide) (by decide)).trans hPos_r) rfl hu_one
        (hu_mem.symm ▸ hA) hf_A hf_n hτb_le
    refine ⟨u', 102, heIt, ⟨fun r hr hne ↦ (hu'_fr r hr hne).trans (hu_fr r hr hne), hu'_one,
      by rw [hu'_t]; split_ifs <;> omega, ?_, hu'_mem.trans hu_mem⟩,
      by dsimp only [Φ]; rw [hu'_t]; split_ifs <;> omega⟩
    by_cases heq : S[pos + (tv - 1)]'(by omega) = S[pos + (tv - 1) + q]'(by omega)
    · simp only [heq, ↓reduceIte] at hu'_lb hu'_t
      left
      refine ⟨hu'_lb.trans h_lbn, fun x hx ↦ ?_⟩
      rw [hu'_t] at hx
      by_cases hxe : x = pos + (tv - 1)
      · subst hxe; intro ⟨_, hne⟩; exact hne heq
      · exact hno_t x (by omega)
    · simp only [heq, ↓reduceIte] at hu'_lb hu'_t
      right
      have hbr_idx : IsBreak S q (pos + (tv - 1)) := ⟨by omega, heq⟩
      have hmax_idx : ∀ y, pos + (tv - 1) < y → ¬ IsBreak S q y := fun y hy ↦ hno_t y (by omega)
      exact ⟨by omega, hu'_t, hu'_lb.trans (lastBreakFn_eq_of_spec hq_le hbr_idx hmax_idx)⟩
  obtain ⟨z', hloop, ⟨hz'_fr, hz'_one, _, hz'_lb, hz'_mem⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIu₀
  have ht0 : z'.regs Br2NbReg.rT = 0 := by
    have hz0 : z'.regs Br2NbReg.rZero = 0 := (hz'_fr _ (by decide) (by decide)).trans hZero_r
    simp only [Cond.holds_lt, hz0, not_lt] at hstop; omega
  have hlb_eq : z'.regs Br2NbReg.rLastBrk = lastBreakFn S q := by
    rcases hz'_lb with ⟨_, hno⟩ | ⟨_, _, hlast⟩
    · obtain ⟨d, hd, hbr⟩ := hex_br
      exact absurd hbr (hno (pos + d) (by omega))
    · exact hlast
  have hΦ0 : Φ u₀ = 105 * len := by dsimp only [Φ]; rw [hu₀_t]
  exact ⟨z', (he_init.seq hloop).mono (by omega), hz'_fr, hz'_one, hlb_eq, hz'_mem⟩

private theorem br2NbCheckBlockCode_exec {w b τ q s arr fdTbl k curNB lastBrk : ℕ} {S : List ℕ}
    (z : Data 34)
    (hτ : 3 ≤ τ) (hb : 1 ≤ b) (hs : s = τ / 3) (hq_pos : 0 < q) (hq_le : q ≤ s)
    (hS : ∀ c ∈ S, c < 2 ^ b) (_hk_lt : k < (S.length + s - 1) / s)
    (hpos_lt_nq : k * s < S.length - q)
    (hcurNB_eq : curNB = firstBreakFrom S q ((k + 1) * s))
    (hlb_inv : (lastBrk = S.length ∧ ∀ x, (k + 1) * s ≤ x → ¬ IsBreak S q x) ∨
               (lastBrk < S.length ∧ lastBrk = lastBreakFn S q))
    (hA_r : z.regs Br2NbReg.rA = arr) (hN_r : z.regs Br2NbReg.rN = S.length)
    (hB_r : z.regs Br2NbReg.rB = b) (hT_r : z.regs Br2NbReg.rTau = τ)
    (hQ_r : z.regs Br2NbReg.rQ = q) (hFd_r : z.regs Br2NbReg.rFdTbl = fdTbl)
    (_hArr_r : z.regs Br2NbReg.rArr = z.regs Br2NbReg.rArr)
    (hLB_r : z.regs Br2NbReg.rLastBrk = lastBrk) (hS_r : z.regs Br2NbReg.rS = s)
    (hNW_r : z.regs Br2NbReg.rNumW = (S.length + τ - 1) / τ)
    (_hK_r : z.regs Br2NbReg.rK = k) (hCur_r : z.regs Br2NbReg.rCurNB = curNB)
    (hNQ_r : z.regs Br2NbReg.rNQ = S.length - q) (hPos_r : z.regs Br2NbReg.rPos = k * s)
    (hZero_r : z.regs Br2NbReg.rZero = 0) (hOne_r : z.regs Br2NbReg.rOne = 1)
    (hA : Block.HoldsList arr (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (fdTbl + d) = firstDiffFn b τ d)
    (hf_A : Fits w (arr + (S.length + τ - 1) / τ))
    (hf_fd : Fits w (fdTbl + 2 ^ (τ * b)))
    (hf_n : Fits w (S.length + τ)) :
    let n := S.length
    ∃ z' T, ExecWithin w br2NbCheckBlockCode z z' T ∧
      (∀ r : Fin 34, r.val < 13 → r ≠ Br2NbReg.rLastBrk → r ≠ Br2NbReg.rCurNB →
        z'.regs r = z.regs r) ∧
      z'.regs Br2NbReg.rZero = 0 ∧ z'.regs Br2NbReg.rOne = 1 ∧
      z'.regs Br2NbReg.rCurNB = firstBreakFrom S q (k * s) ∧
      ((z'.regs Br2NbReg.rLastBrk = n ∧ ∀ x, k * s ≤ x → ¬ IsBreak S q x) ∨
       (z'.regs Br2NbReg.rLastBrk < n ∧ z'.regs Br2NbReg.rLastBrk = lastBreakFn S q)) ∧
      z'.mem = z.mem ∧
      T + (if z'.regs Br2NbReg.rLastBrk = n then 115 * s else 0) ≤
        130 + (if lastBrk = n then 115 * s else 0) := by
  set n := S.length
  set pos := k * s
  set len := min s (n - q - pos)
  have hexp : (k + 1) * s = pos + s := by rw [Nat.add_mul, Nat.one_mul]
  have hτb_lt_w : τ * b < w :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hf_fd.of_le (by omega))
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hlen_le_τ : len ≤ τ := by omega
  have hpos_len_eq : firstBreakFrom S q (pos + len) = firstBreakFrom S q ((k + 1) * s) := by
    by_cases h1 : s ≤ n - q - pos
    · have : pos + len = (k + 1) * s := by omega
      rw [this]
    · have h2 : pos + len = n - q := by omega
      rw [h2, firstBreakFrom_eq_of_ge le_rfl, firstBreakFrom_eq_of_ge (by omega)]
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rLen ← Br2NbReg.rNQ - Br2NbReg.rPos;
      if Br2NbReg.rS < Br2NbReg.rLen then [ Br2NbReg.rLen ← Br2NbReg.rS ]
      else [ Br2NbReg.c0 ← #0 ] ]) z z₁ 5 ∧
      (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLen → z₁.regs r = z.regs r) ∧
      z₁.regs Br2NbReg.rOne = 1 ∧ z₁.regs Br2NbReg.rLen = len ∧ z₁.mem = z.mem := by
    by_cases hlt : s < n - q - pos <;> refine WP.exists_execWithin ?_
    · wram_exec [hNQ_r, hPos_r, hS_r, hlt, hf_n.of_le (by omega : n - q - pos ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp [hOne_r], by wram_simp [len]; omega, rfl⟩
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp)
    · wram_exec [hNQ_r, hPos_r, hS_r, hlt, hf0, hf_n.of_le (by omega : n - q - pos ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp [hOne_r], by wram_simp [len]; omega, rfl⟩
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | exact absurd rfl hne | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_one, h1_len, h1_mem⟩ := hs1
  obtain ⟨z₂, he2, h2_fr, h2_one, h2_d, h2_mem⟩ :=
    br2NbBlockDiffCode_exec z₁ (by omega) hb hlen_le_τ hS (by omega) (by omega)
      ((h1_fr _ (by decide) (by decide)).trans hA_r)
      ((h1_fr _ (by decide) (by decide)).trans hN_r)
      ((h1_fr _ (by decide) (by decide)).trans hB_r)
      ((h1_fr _ (by decide) (by decide)).trans hT_r)
      ((h1_fr _ (by decide) (by decide)).trans hQ_r)
      ((h1_fr _ (by decide) (by decide)).trans hFd_r)
      ((h1_fr _ (by decide) (by decide)).trans hNW_r)
      ((h1_fr _ (by decide) (by decide)).trans hPos_r) h1_len
      (h1_mem.symm ▸ hA) (h1_mem.symm ▸ hFd) hf_A hf_fd hf_n
  set d := min len (List.lcpLen (S.drop pos) (S.drop (pos + q)))
  have h2_low : ∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rLen → z₂.regs r = z.regs r :=
    fun r hr hne ↦ (h2_fr r hr).trans (h1_fr r hr hne)
  have h2_len : z₂.regs Br2NbReg.rLen = len := (h2_fr _ (by decide)).trans h1_len
  have h2_one' : z₂.regs Br2NbReg.rOne = 1 := h2_one.trans h1_one
  have h2_mem' : z₂.mem = z.mem := h2_mem.trans h1_mem
  have hfb_step : firstBreakFrom S q pos =
      if d < len then pos + d else firstBreakFrom S q (pos + len) :=
    firstBreakFrom_eq_of_lcp (S := S) (q := q) (pos := pos) (len := len) (by omega)
  by_cases hd_lt : d < len
  · have hc1 : (Cond.lt Br2NbReg.rD Br2NbReg.rLen).Holds z₂ := by
      simp only [Cond.holds_lt, h2_d, h2_len]; exact hd_lt
    have hfb_eq : firstBreakFrom S q pos = pos + d := by
      simpa only [hd_lt, ↓reduceIte] using hfb_step
    have hbr_d : IsBreak S q (pos + d) := by
      have hsp := firstBreakFrom_spec S q pos (by omega)
      rw [hfb_eq] at hsp
      exact hsp.2.2.2 (by omega)
    have hset_nb : ∃ z₃, ExecWithin (B := .standard) w
        (ram[ Br2NbReg.rCurNB ← Br2NbReg.rPos + Br2NbReg.rD ]) z₂ z₃ 1 ∧
        (∀ r : Fin 34, r.val < 16 → r ≠ Br2NbReg.rCurNB → r ≠ Br2NbReg.rLen →
          z₃.regs r = z.regs r) ∧
        z₃.regs Br2NbReg.rLen = len ∧ z₃.regs Br2NbReg.rOne = 1 ∧
        z₃.regs Br2NbReg.rCurNB = pos + d ∧ z₃.mem = z.mem := by
      clear he1 he2 hA
      have h2_pos := (h2_low _ (by decide) (by decide)).trans hPos_r
      refine WP.exists_execWithin ?_
      wram_exec [h2_pos, h2_d, hf_n.of_le (by omega : pos + d ≤ _)]
      refine ⟨fun r hr h1 h2 ↦ ?_, by wram_simp [h2_len], by wram_simp [h2_one'],
        by wram_simp, h2_mem'⟩
      have h := h2_low r hr h2
      fin_cases r <;>
        (dsimp only at hr h1 h2 ⊢; first | omega | exact absurd rfl h1 | wram_simp [h])
    obtain ⟨z₃, he3, h3_fr, h3_len, h3_one, h3_cur, h3_mem⟩ := hset_nb
    have h3_lb : z₃.regs Br2NbReg.rLastBrk = lastBrk :=
      (h3_fr _ (by decide) (by decide) (by decide)).trans hLB_r
    have h3_n : z₃.regs Br2NbReg.rN = n :=
      (h3_fr _ (by decide) (by decide) (by decide)).trans hN_r
    by_cases hlb_n : lastBrk = n
    · have hc2 : (Cond.eq Br2NbReg.rLastBrk Br2NbReg.rN).Holds z₃ := by
        simp only [Cond.holds_eq, h3_lb, h3_n, hlb_n]
      have hno_after : ∀ x, pos + len ≤ x → ¬ IsBreak S q x := by
        rcases hlb_inv with ⟨_, hno⟩ | ⟨hlt', _⟩
        · intro x hx
          by_cases hxs : (k + 1) * s ≤ x
          · exact hno x hxs
          · intro ⟨hxq, _⟩; omega
        · omega
      obtain ⟨z', he4, h4_fr, h4_one, h4_lb, h4_mem⟩ :=
        br2NbFindLastCode_exec z₃ (by omega) hb hS (by omega) (by omega) ⟨d, hd_lt, hbr_d⟩
          hno_after
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hA_r) h3_n
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hB_r)
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hT_r)
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hQ_r) (h3_lb.trans hlb_n)
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hNW_r)
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hPos_r) h3_len
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hZero_r) h3_one
          (h3_mem.symm ▸ hA) hf_A hf_n (le_of_lt hτb_lt_w)
      have hlb_lt_n : lastBreakFn S q < n := by
        have hm0_lt : maxPeriodPrefixLen S q < n := by
          by_contra hge
          have heq : maxPeriodPrefixLen S q = n :=
            Nat.le_antisymm (maxPeriodPrefixLen_le_length (by omega)) (Nat.le_of_not_lt hge)
          have hper : IsPeriod S q := by
            have := (isPeriod_take_iff_le_maxPeriodPrefixLen (by omega) le_rfl).mpr
              (le_of_eq heq.symm)
            simpa only [List.take_length] using this
          exact hbr_d.2 (hper (pos + d) hbr_d.1)
        have := (lastBreakFn_spec (by omega) hm0_lt).1
        omega
      refine ⟨z', 105 * len + 125,
        (he1.seq (he2.seq (ExecWithin.branch_pos hc1
          (he3.seq (ExecWithin.branch_pos hc2 he4))))).mono (by omega),
        fun r hr h1 h2 ↦ (h4_fr r (by omega) h1).trans
          (h3_fr r (by omega) h2 (by intro h; subst h; simp +decide at hr)),
        (h4_fr _ (by decide) (by decide)).trans
          ((h3_fr _ (by decide) (by decide) (by decide)).trans hZero_r),
        h4_one, ((h4_fr _ (by decide) (by decide)).trans h3_cur).trans hfb_eq.symm,
        Or.inr ⟨h4_lb.symm ▸ hlb_lt_n, h4_lb⟩, h4_mem.trans h3_mem, ?_⟩
      simp only [show z'.regs Br2NbReg.rLastBrk ≠ n by omega, hlb_n, ↓reduceIte]; omega
    · have hnc2 : ¬ (Cond.eq Br2NbReg.rLastBrk Br2NbReg.rN).Holds z₃ := by
        simp only [Cond.holds_eq, h3_lb, h3_n]; exact hlb_n
      have hnoop : ExecWithin (B := .standard) w (ram[ Br2NbReg.c0 ← #0 ]) z₃
          (z₃.set Br2NbReg.c0 0) 1 := (Exec.const hf0).within
      refine ⟨z₃.set Br2NbReg.c0 0, 118,
        (he1.seq (he2.seq (ExecWithin.branch_pos hc1
          (he3.seq (ExecWithin.branch_neg hnc2 hnoop))))).mono (by omega),
        fun r hr h1 h2 ↦ by
          rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
          exact h3_fr r (by omega) h2 (by intro h; subst h; simp +decide at hr),
        by simp +decide [(h3_fr _ (by decide) (by decide) (by decide)).trans hZero_r],
        by simp +decide [h3_one],
        by simp +decide [h3_cur, hfb_eq],
        by simpa +decide [h3_lb] using Or.inr (hlb_inv.resolve_left (fun h ↦ hlb_n h.1)),
        by simp [h3_mem],
        by simp +decide [h3_lb, hlb_n]⟩
  · have hnc1 : ¬ (Cond.lt Br2NbReg.rD Br2NbReg.rLen).Holds z₂ := by
      simp only [Cond.holds_lt, h2_d, h2_len]; exact hd_lt
    have hfb_eq : firstBreakFrom S q pos = curNB := by
      simpa only [hd_lt, ↓reduceIte, hpos_len_eq, ← hcurNB_eq] using hfb_step
    have hno_in : ∀ x, pos ≤ x → x < (k + 1) * s → ¬ IsBreak S q x := by
      intro x hx1 hx2 hbr
      have hxl : x < pos + len := by have := hbr.1; omega
      have htake := ((List.le_lcpLen_iff).mp (show len ≤ List.lcpLen (S.drop pos)
        (S.drop (pos + q)) by omega)).2.2
      have hlen' : x - pos < ((S.drop pos).take len).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hg := congrArg (fun u : List ℕ ↦ u[x - pos]?) htake
      rw [List.getElem?_eq_getElem hlen', List.getElem?_eq_getElem (htake ▸ hlen')] at hg
      have hv := Option.some.inj hg
      simp only [List.getElem_take, List.getElem_drop,
        show pos + (x - pos) = x by omega, show pos + q + (x - pos) = x + q by omega] at hv
      exact hbr.2 hv
    have hnoop : ExecWithin (B := .standard) w (ram[ Br2NbReg.c0 ← #0 ]) z₂
        (z₂.set Br2NbReg.c0 0) 1 := (Exec.const hf0).within
    refine ⟨z₂.set Br2NbReg.c0 0, 115,
      (he1.seq (he2.seq (ExecWithin.branch_neg hnc1 hnoop))).mono (by omega),
      fun r hr _ _ ↦ by
        rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
        exact h2_low r (by omega) (by intro h; subst h; simp +decide at hr),
      by simp +decide [(h2_low _ (by decide) (by decide)).trans hZero_r],
      by simp +decide [h2_one'],
      by simp +decide [(h2_low _ (by decide) (by decide)).trans hCur_r, hfb_eq],
      by
        simp only [Data.set_regs,
          Function.update_of_ne (by decide : Br2NbReg.rLastBrk ≠ Br2NbReg.c0),
          (h2_low _ (by decide) (by decide)).trans hLB_r]
        rcases hlb_inv with ⟨h1, h2⟩ | h2
        · left; refine ⟨h1, fun x hx ↦ ?_⟩
          by_cases hlt : x < (k + 1) * s
          · exact hno_in x hx hlt
          · exact h2 x (Nat.le_of_not_lt hlt)
        · exact Or.inr h2,
      by simp [h2_mem'],
      by simp +decide [(h2_low _ (by decide) (by decide)).trans hLB_r]⟩

/-- `br2NextBreakCode` populates `nextBreak[0..numBlk)` at `rArr` and returns `lastBreakFn S q` in
`rLastBrk` in at most `160 * numBlk + 120 * (τ / 3) + 30` Word-RAM instructions, preserving inputs
`0..6` and all memory outside `[rArr, rArr + numBlk)`. -/
theorem br2NextBreakCode_exec {w b τ q : ℕ} {S : List ℕ} (x : Data 34)
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length) (hb : 1 ≤ b)
    (hq_pos : 0 < q) (hq_le : q ≤ τ / 3) (hm0_lt : maxPeriodPrefixLen S q < S.length)
    (hS : ∀ c ∈ S, c < 2 ^ b)
    (hN_r : x.regs Br2NbReg.rN = S.length) (hB_r : x.regs Br2NbReg.rB = b)
    (hT_r : x.regs Br2NbReg.rTau = τ) (hQ_r : x.regs Br2NbReg.rQ = q)
    (hA : Block.HoldsList (x.regs Br2NbReg.rA) (packString b τ S) x.mem)
    (hFd : ∀ d < 2 ^ (τ * b), x.mem (x.regs Br2NbReg.rFdTbl + d) = firstDiffFn b τ d)
    (hf_A : Fits w (x.regs Br2NbReg.rA + (S.length + τ - 1) / τ))
    (hf_fd : Fits w (x.regs Br2NbReg.rFdTbl + 2 ^ (τ * b)))
    (hf_arr : Fits w (x.regs Br2NbReg.rArr + (S.length + τ / 3 - 1) / (τ / 3)))
    (hf_n : Fits w (S.length + τ))
    (hdisj_A : x.regs Br2NbReg.rA + (S.length + τ - 1) / τ ≤ x.regs Br2NbReg.rArr ∨
               x.regs Br2NbReg.rArr + (S.length + τ / 3 - 1) / (τ / 3) ≤ x.regs Br2NbReg.rA)
    (hdisj_fd : x.regs Br2NbReg.rFdTbl + 2 ^ (τ * b) ≤ x.regs Br2NbReg.rArr ∨
                x.regs Br2NbReg.rArr + (S.length + τ / 3 - 1) / (τ / 3) ≤ x.regs Br2NbReg.rFdTbl) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w br2NextBreakCode x y (160 * numBlk + 120 * s + 30) ∧
      (∀ k < numBlk, y.mem (x.regs Br2NbReg.rArr + k) = nextBreakFn S q s k) ∧
      y.regs Br2NbReg.rLastBrk = lastBreakFn S q ∧
      (∀ a, a < x.regs Br2NbReg.rArr ∨ x.regs Br2NbReg.rArr + numBlk ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 34, r.val < 7 → y.regs r = x.regs r := by
  set arr := x.regs Br2NbReg.rA
  set fdTbl := x.regs Br2NbReg.rFdTbl
  set outArr := x.regs Br2NbReg.rArr
  set n := S.length
  set s := τ / 3
  set numW := (n + τ - 1) / τ
  set numBlk := (n + s - 1) / s
  have hs_pos : 0 < s := by omega
  have hbound : n ≤ numBlk * s := by
    have hdiv : s * numBlk + (n + s - 1) % s = n + s - 1 := Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs_pos
    have hcomm : s * numBlk = numBlk * s := Nat.mul_comm s numBlk
    omega
  have hf0 : Fits w 0 := hf_n.of_le (by omega)
  have hf1 : Fits w 1 := hf_n.of_le (by omega)
  have hf3 : Fits w 3 := hf_n.of_le (by omega)
  let I (z : Data 34) : Prop :=
    z.regs Br2NbReg.rA = arr ∧ z.regs Br2NbReg.rN = n ∧ z.regs Br2NbReg.rB = b ∧
    z.regs Br2NbReg.rTau = τ ∧ z.regs Br2NbReg.rQ = q ∧ z.regs Br2NbReg.rFdTbl = fdTbl ∧
    z.regs Br2NbReg.rArr = outArr ∧ z.regs Br2NbReg.rS = s ∧ z.regs Br2NbReg.rNumW = numW ∧
    z.regs Br2NbReg.rNQ = n - q ∧ z.regs Br2NbReg.rZero = 0 ∧ z.regs Br2NbReg.rOne = 1 ∧
    z.regs Br2NbReg.rK ≤ numBlk ∧
    z.regs Br2NbReg.rCurNB = firstBreakFrom S q (z.regs Br2NbReg.rK * s) ∧
    ((z.regs Br2NbReg.rLastBrk = n ∧ ∀ y, z.regs Br2NbReg.rK * s ≤ y → ¬ IsBreak S q y) ∨
     (z.regs Br2NbReg.rLastBrk < n ∧ z.regs Br2NbReg.rLastBrk = lastBreakFn S q)) ∧
    (∀ j, z.regs Br2NbReg.rK ≤ j → j < numBlk → z.mem (outArr + j) = nextBreakFn S q s j) ∧
    (∀ a, a < outArr ∨ outArr + numBlk ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 34) : ℕ :=
    160 * z.regs Br2NbReg.rK + (if z.regs Br2NbReg.rLastBrk = n then 115 * s else 0)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rZero ← #0; Br2NbReg.rOne ← #1; Br2NbReg.c0 ← #3;
      Br2NbReg.rS ← Br2NbReg.rTau / Br2NbReg.c0;
      Br2NbReg.rNumW ← Br2NbReg.rN + Br2NbReg.rTau;
      Br2NbReg.rNumW ← Br2NbReg.rNumW - Br2NbReg.rOne;
      Br2NbReg.rNumW ← Br2NbReg.rNumW / Br2NbReg.rTau ]) x x₁ 7 ∧
      (∀ r : Fin 34, r.val < 7 → x₁.regs r = x.regs r) ∧
      x₁.regs Br2NbReg.rS = s ∧ x₁.regs Br2NbReg.rNumW = numW ∧
      x₁.regs Br2NbReg.rZero = 0 ∧ x₁.regs Br2NbReg.rOne = 1 ∧ x₁.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hT_r, hN_r, hf0, hf1, hf3, hf_n.of_le (by omega : s ≤ _),
      hf_n.of_le (by omega : n + τ ≤ _), hf_n.of_le (by omega : n + τ - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [s], by wram_simp [numW], by wram_simp, by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨x₁, he_i1, h1_fr, h1_s, h1_nw, h1_z, h1_o, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      Br2NbReg.rK ← Br2NbReg.rN + Br2NbReg.rS;
      Br2NbReg.rK ← Br2NbReg.rK - Br2NbReg.rOne;
      Br2NbReg.rK ← Br2NbReg.rK / Br2NbReg.rS;
      Br2NbReg.rNQ ← Br2NbReg.rN - Br2NbReg.rQ;
      Br2NbReg.rCurNB ← Br2NbReg.rNQ; Br2NbReg.rLastBrk ← Br2NbReg.rN ]) x₁ x₀ 6 ∧
      I x₀ ∧ x₀.regs Br2NbReg.rK = numBlk ∧ x₀.regs Br2NbReg.rLastBrk = n := by
    clear he_i1 hA
    have h1_a : x₁.regs Br2NbReg.rA = arr := h1_fr Br2NbReg.rA (by decide)
    have h1_n : x₁.regs Br2NbReg.rN = n := (h1_fr Br2NbReg.rN (by decide)).trans hN_r
    have h1_b : x₁.regs Br2NbReg.rB = b := (h1_fr Br2NbReg.rB (by decide)).trans hB_r
    have h1_t : x₁.regs Br2NbReg.rTau = τ := (h1_fr Br2NbReg.rTau (by decide)).trans hT_r
    have h1_q : x₁.regs Br2NbReg.rQ = q := (h1_fr Br2NbReg.rQ (by decide)).trans hQ_r
    have h1_fd : x₁.regs Br2NbReg.rFdTbl = fdTbl := h1_fr Br2NbReg.rFdTbl (by decide)
    have h1_arr : x₁.regs Br2NbReg.rArr = outArr := h1_fr Br2NbReg.rArr (by decide)
    refine WP.exists_execWithin ?_
    wram_exec [h1_n, h1_s, h1_o, h1_q, hf_n.of_le (by omega : n + s ≤ _),
      hf_n.of_le (by omega : n + s - 1 ≤ _),
      hf_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _),
      hf_n.of_le (by omega : n - q ≤ _)]
    exact ⟨⟨by wram_simp [h1_a], by wram_simp [h1_n], by wram_simp [h1_b], by wram_simp [h1_t],
      by wram_simp [h1_q], by wram_simp [h1_fd], by wram_simp [h1_arr],
      by wram_simp [h1_s], by wram_simp [h1_nw], by wram_simp, by wram_simp [h1_z],
      by wram_simp [h1_o], by wram_simp [numBlk]; exact le_rfl,
      by wram_simp [numBlk]; exact (firstBreakFrom_eq_of_ge
          (by change n - q ≤ numBlk * s; omega)).symm,
      Or.inl ⟨by wram_simp, fun y hy ⟨hyq, _⟩ ↦ by
        wram_simp [numBlk] at hy; change numBlk * s ≤ y at hy; omega⟩,
      fun _ hj1 hj2 ↦ by wram_simp [numBlk] at hj1; omega, fun a _ ↦ congrFun h1_mem a⟩,
      by wram_simp [numBlk], by wram_simp⟩
  obtain ⟨x₀, he_i2, hIx₀, hx₀_k, hx₀_lb⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt Br2NbReg.rZero Br2NbReg.rK).Holds z →
      ∃ z' T, ExecWithin w br2NbBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz_A, hz_N, hz_B, hz_T, hz_Q, hz_Fd, hz_Arr, hz_S, hz_NW, hz_NQ, hz_Z, hz_O,
      hz_kle, hz_cur, hz_lb, hz_done, hmfr⟩ hc
    have hk_pos : 0 < z.regs Br2NbReg.rK := by simpa only [Cond.holds_lt, hz_Z] using hc
    set k := z.regs Br2NbReg.rK - 1
    have hzk : z.regs Br2NbReg.rK = k + 1 := by omega
    have hk_lt : k < numBlk := by omega
    have hcur_eq : z.regs Br2NbReg.rCurNB = firstBreakFrom S q ((k + 1) * s) := by
      simpa only [hzk] using hz_cur
    have hks_lt : k * s < n := by
      have hmul : (k + 1) * s ≤ numBlk * s := Nat.mul_le_mul_right s hk_lt
      have hdiv : numBlk * s ≤ n + s - 1 := by
        rw [Nat.mul_comm]; exact Nat.mul_div_le (n + s - 1) s
      have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
      omega
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
        Br2NbReg.rK ← Br2NbReg.rK - Br2NbReg.rOne;
        Br2NbReg.c0 ← Br2NbReg.rArr + Br2NbReg.rK; *Br2NbReg.c0 ← Br2NbReg.rCurNB;
        Br2NbReg.rPos ← Br2NbReg.rK * Br2NbReg.rS ]) z z₁ 4 ∧
        z₁.regs Br2NbReg.rA = arr ∧ z₁.regs Br2NbReg.rN = n ∧ z₁.regs Br2NbReg.rB = b ∧
        z₁.regs Br2NbReg.rTau = τ ∧ z₁.regs Br2NbReg.rQ = q ∧ z₁.regs Br2NbReg.rFdTbl = fdTbl ∧
        z₁.regs Br2NbReg.rArr = outArr ∧ z₁.regs Br2NbReg.rLastBrk = z.regs Br2NbReg.rLastBrk ∧
        z₁.regs Br2NbReg.rS = s ∧ z₁.regs Br2NbReg.rNumW = numW ∧ z₁.regs Br2NbReg.rK = k ∧
        z₁.regs Br2NbReg.rCurNB = z.regs Br2NbReg.rCurNB ∧ z₁.regs Br2NbReg.rNQ = n - q ∧
        z₁.regs Br2NbReg.rPos = k * s ∧ z₁.regs Br2NbReg.rZero = 0 ∧ z₁.regs Br2NbReg.rOne = 1 ∧
        z₁.mem = Function.update z.mem (outArr + k) (nextBreakFn S q s k) := by
      have hf_arr' : Fits w (outArr + numBlk) := hf_arr
      refine WP.exists_execWithin ?_
      wram_exec [hzk, hz_O, hz_Arr, hz_S, hf_arr'.of_le (by omega : k ≤ _),
        hf_arr'.of_le (by omega : outArr + k ≤ _), hf_n.of_le (by omega : k * s ≤ _)]
      exact ⟨by wram_simp [hz_A], by wram_simp [hz_N], by wram_simp [hz_B], by wram_simp [hz_T],
        by wram_simp [hz_Q], by wram_simp [hz_Fd], by wram_simp [hz_Arr], by wram_simp,
        by wram_simp [hz_S], by wram_simp [hz_NW], by wram_simp, by wram_simp, by wram_simp [hz_NQ],
        by wram_simp, by wram_simp [hz_Z], by wram_simp [hz_O],
        by wram_simp [hcur_eq, nextBreakFn]⟩
    obtain ⟨z₁, he1, h1_A, h1_N, h1_B, h1_T, h1_Q, h1_Fd, h1_Arr, h1_LB, h1_S, h1_NW, h1_K, h1_Cur,
      h1_NQ, h1_Pos, h1_Z, h1_O, h1_mem⟩ := hs1
    have h1_done : ∀ j, k ≤ j → j < numBlk → z₁.mem (outArr + j) = nextBreakFn S q s j := by
      intro j hj1 hj2
      rw [h1_mem]
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]
      · rw [Function.update_of_ne (by omega : outArr + j ≠ outArr + k)]
        exact hz_done j (by omega) hj2
    have h1_mfr : ∀ a, a < outArr ∨ outArr + numBlk ≤ a → z₁.mem a = x.mem a := fun a ha ↦ by
      rw [h1_mem, Function.update_of_ne (by omega : a ≠ outArr + k)]; exact hmfr a ha
    have hA_z1 : Block.HoldsList arr (packString b τ S) z₁.mem :=
      hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        change a < arr + numW at ha2
        have hd : arr + numW ≤ outArr ∨ outArr + numBlk ≤ arr := hdisj_A
        exact h1_mfr a (by omega)
    have hFd_z1 : ∀ d < 2 ^ (τ * b), z₁.mem (fdTbl + d) = firstDiffFn b τ d := fun d hd ↦ by
      have hdd : fdTbl + 2 ^ (τ * b) ≤ outArr ∨ outArr + numBlk ≤ fdTbl := hdisj_fd
      rw [h1_mfr _ (by omega)]; exact hFd d hd
    by_cases hpos_lt : k * s < n - q
    · have hc1 : (Cond.lt Br2NbReg.rPos Br2NbReg.rNQ).Holds z₁ := by
        simp only [Cond.holds_lt, h1_Pos, h1_NQ]; exact hpos_lt
      obtain ⟨z', Tblk, heBlk, h2_fr, h2_z, h2_o, h2_cur, h2_lb, h2_mem, h2_T⟩ :=
        br2NbCheckBlockCode_exec z₁ hτ hb rfl hq_pos hq_le hS hk_lt hpos_lt hcur_eq
          (by simpa only [hzk] using hz_lb)
          h1_A h1_N h1_B h1_T h1_Q h1_Fd rfl h1_LB h1_S h1_NW h1_K h1_Cur h1_NQ h1_Pos h1_Z h1_O
          hA_z1 hFd_z1 hf_A hf_fd hf_n
      have h2_K : z'.regs Br2NbReg.rK = k :=
        (h2_fr _ (by decide) (by decide) (by decide)).trans h1_K
      change Tblk + (if z'.regs Br2NbReg.rLastBrk = n then 115 * s else 0) ≤
        130 + (if z.regs Br2NbReg.rLastBrk = n then 115 * s else 0) at h2_T
      refine ⟨z', 4 + Tblk + 1, (he1.seq (ExecWithin.branch_pos hc1 heBlk)).mono (by omega),
        ⟨(h2_fr _ (by decide) (by decide) (by decide)).trans h1_A,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_N,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_B,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_T,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_Q,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_Fd,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_Arr,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_S,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_NW,
         (h2_fr _ (by decide) (by decide) (by decide)).trans h1_NQ,
         h2_z, h2_o, by omega, by rw [h2_K]; exact h2_cur, by rw [h2_K]; exact h2_lb,
         fun j hj1 hj2 ↦ by rw [h2_mem]; exact h1_done j (by omega) hj2,
         fun a ha ↦ by rw [h2_mem]; exact h1_mfr a ha⟩,
        by dsimp only [Φ]; rw [h2_K, hzk]; omega⟩
    · have hnc1 : ¬ (Cond.lt Br2NbReg.rPos Br2NbReg.rNQ).Holds z₁ := by
        simp only [Cond.holds_lt, h1_Pos, h1_NQ]; exact hpos_lt
      have hnoop : ExecWithin (B := .standard) w (ram[ Br2NbReg.c0 ← #0 ]) z₁
          (z₁.set Br2NbReg.c0 0) 1 := (Exec.const hf0).within
      have hfb_eq : firstBreakFrom S q (k * s) = z.regs Br2NbReg.rCurNB := by
        have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
        rw [hcur_eq, firstBreakFrom_eq_of_ge (by omega), firstBreakFrom_eq_of_ge (by omega)]
      refine ⟨z₁.set Br2NbReg.c0 0, 10,
        (he1.seq (ExecWithin.branch_neg hnc1 hnoop)).mono (by omega),
        ⟨by simp +decide [h1_A], by simp +decide [h1_N], by simp +decide [h1_B],
         by simp +decide [h1_T], by simp +decide [h1_Q], by simp +decide [h1_Fd],
         by simp +decide [h1_Arr], by simp +decide [h1_S], by simp +decide [h1_NW],
         by simp +decide [h1_NQ], by simp +decide [h1_Z], by simp +decide [h1_O],
         by simp +decide [h1_K]; omega, by simp +decide [h1_K, h1_Cur, hfb_eq],
         by
           simp only [Data.set_regs,
             Function.update_of_ne (by decide : Br2NbReg.rK ≠ Br2NbReg.c0),
             Function.update_of_ne (by decide : Br2NbReg.rLastBrk ≠ Br2NbReg.c0), h1_K, h1_LB]
           rcases hz_lb with ⟨hlbn, _⟩ | h2
           · exact Or.inl ⟨hlbn, fun y hy ⟨hyq, _⟩ ↦ by omega⟩
           · exact Or.inr h2,
         fun j hj1 hj2 ↦ by
           simp only [Data.set_regs,
             Function.update_of_ne (by decide : Br2NbReg.rK ≠ Br2NbReg.c0), h1_K,
             Data.set_mem] at hj1 ⊢
           exact h1_done j hj1 hj2,
         fun a ha ↦ by simp only [Data.set_mem]; exact h1_mfr a ha⟩,
        by dsimp only [Φ]; simp +decide [h1_K, h1_LB, hzk]; omega⟩
  obtain ⟨y, hloop, ⟨hy_A, hy_N, hy_B, hy_T, hy_Q, hy_Fd, hy_Arr, _, _, _, hy_Z, _, _, _,
    hy_lb, hy_done, hy_mfr⟩, hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hk0 : y.regs Br2NbReg.rK = 0 := by
    simp only [Cond.holds_lt, hy_Z, not_lt] at hstop; omega
  have hlb_final : y.regs Br2NbReg.rLastBrk = lastBreakFn S q := by
    rcases hy_lb with ⟨_, hno⟩ | ⟨_, hlast⟩
    · have hsp := lastBreakFn_spec (q := q) (by omega) hm0_lt
      exact absurd hsp.2.1 (hno (lastBreakFn S q) (by rw [hk0]; simp))
    · exact hlast
  have hΦ0 : Φ x₀ = 160 * numBlk + 115 * s := by
    dsimp only [Φ]; simp only [hx₀_k, hx₀_lb, ↓reduceIte]
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    fun k hk ↦ hy_done k (by omega) hk, hlb_final, hy_mfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢ <;>
    first | exact hy_A | exact hy_N.trans hN_r.symm | exact hy_B.trans hB_r.symm
          | exact hy_T.trans hT_r.symm | exact hy_Q.trans hQ_r.symm
          | exact hy_Fd | exact hy_Arr | omega

end Papers.arxiv_2411_03784
