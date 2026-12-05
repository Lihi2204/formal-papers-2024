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
# Packed Z-Structure Construction: Branch 1 (Aperiodic `τ`-Prefix, `per(P₀) > τ / 3`)

This module implements and verifies the Branch 1 (`s = τ / 3 < minPeriod (S.take τ)`) sparse Z-box
evaluator and truncated minimum-period extractor:
1. `branch1SparseZCode`: evaluates `occZ[k] = List.lcpLen S (S.drop occPos[k])` for every block `k`
   containing an occurrence `1 ≤ occPos[k] < n` via a sparse Z-box algorithm calling
   `queryPackedZCode` (`O(1)`) and `extendLcpCode` (`O(1 + Δ / τ)`), running in `O(n / τ)` total
   Word-RAM time.
2. `branch1TruncPeriodCode`: scans `occPos[0..numBlk)` and `occZ[0..numBlk)` in `O(n / τ)` time to
   write the truncated minimum period (`minPeriod S` if `2 * minPeriod S ≤ |S|`, else `|S|`) into
   `mem[dsBase + 8]`.

## Main definitions

* `Papers.arxiv_2411_03784.Br1ZReg`, `Papers.arxiv_2411_03784.branch1SparseZCode`:
  `O(n / τ)`-time sparse Z-box evaluator for Branch 1.
* `Papers.arxiv_2411_03784.Br1PerReg`, `Papers.arxiv_2411_03784.branch1TruncPeriodCode`:
  `O(n / τ)`-time truncated minimum period extractor for Branch 1.

## Main results

* `Papers.arxiv_2411_03784.branch1SparseZCode_exec`: proves `PackedZRepPrefix` completion up to
  `|S|` in `≤ 420 * numBlk + 120 * (|S| / τ) + 30` steps.
* `Papers.arxiv_2411_03784.branch1TruncPeriodCode_exec`: proves exact truncated minimum period
  extraction in `≤ 30 * numBlk + 20` steps.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Step 2: `O(n / τ)` Branch 1 sparse Z-box loop (`branch1SparseZCode`) -/

namespace Br1ZReg

/-- Input: base address `dsBase` of the `PackedZRep` header (fields `0..7, 9..11` initialized). -/
abbrev rDs : Fin 34 := 0
/-- Input: base address of `occPos[0..numBlk)` from `findBlockOccsCode`. -/
abbrev rOccPos : Fin 34 := 1
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 34 := 2
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 34 := 3
/-- Input: block Z-output base `ptrArr = mem[dsBase + 11]`. -/
abbrev rArr : Fin 34 := 4
private abbrev rNumBlk : Fin 34 := 5
private abbrev rK : Fin 34 := 6
private abbrev rL : Fin 34 := 7
private abbrev rR : Fin 34 := 8
private abbrev rPos : Fin 34 := 9
private abbrev c0 : Fin 34 := 10
private abbrev c1 : Fin 34 := 11
private abbrev c2 : Fin 34 := 12
private abbrev c3 : Fin 34 := 13
private abbrev c4 : Fin 34 := 14
private abbrev c5 : Fin 34 := 15
private abbrev c6 : Fin 34 := 16
private abbrev c7 : Fin 34 := 17
private abbrev c8 : Fin 34 := 18
private abbrev c9 : Fin 34 := 19

end Br1ZReg

private def br1SubMap (r : Fin 24) : Fin 34 := ⟨r.val + 10, by omega⟩

private theorem br1SubMap_inj : Function.Injective br1SubMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br1SubMap] at this; omega)

private theorem br1SubMap_ne_low (r : Fin 34) (hr : r.val < 10) :
    ∀ j : Fin 24, br1SubMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br1SubMap] at this; omega

private def br1ExtendAndStore : Code .standard 34 :=
  open Br1ZReg in
  .seq (ram[ c9 ← #9; c9 ← rDs + c9; c0 ← *c9; c1 ← #1; c2 ← rN + rTau; c2 ← c2 - c1 ])
    (.seq (ram[ c1 ← c2 / rTau; c9 ← #1; c9 ← rDs + c9; c2 ← *c9; c3 ← rTau; c4 ← rN ])
      (.seq (ram[ c9 ← #10; c9 ← rDs + c9; c5 ← *c9; c6 ← #0; c7 ← rPos ])
        (.seq (extendLcpCode.rename br1SubMap)
          (ram[ rL ← rPos; rR ← rPos + c8; c9 ← rArr + rK; *c9 ← c8 ]))))

private def br1ZBoxStep : Code .standard 34 :=
  open Br1ZReg in
  .seq (ram[ c0 ← rDs; c1 ← rPos - rL ])
    (.seq (queryPackedZCode.rename br1SubMap)
      (.seq (ram[ c3 ← rR - rPos ])
        (.branch (.lt c2 c3)
          (ram[ c9 ← rArr + rK; *c9 ← c2 ])
          (.seq (ram[ c8 ← c3; if c8 < rTau then [ c8 ← rTau ] else [ c9 ← #0 ] ])
            br1ExtendAndStore))))

private def br1ZStepBody : Code .standard 34 :=
  open Br1ZReg in
  .seq (ram[ c0 ← rOccPos + rK; rPos ← *c0; c0 ← #0 ])
    (.seq (.branch (.lt c0 rPos)
        (.branch (.lt rPos rN)
          (.branch (.lt rPos rR)
            br1ZBoxStep
            (.seq (ram[ c8 ← rTau ]) br1ExtendAndStore))
          (ram[ c0 ← #0 ]))
        (ram[ c0 ← #0 ]))
      (ram[ c0 ← #1; rK ← rK + c0 ]))

/-- Computes `occZ[0..numBlk)` for Branch 1 (`s < per(P₀)`) in `O(n / τ)` Word-RAM time using a
sparse Z-box loop over `occPos[0..numBlk)`. -/
def branch1SparseZCode : Code .standard 34 :=
  open Br1ZReg in
  .seq (ram[ c0 ← #3; c0 ← rDs + c0; c0 ← *c0; c1 ← #1; rNumBlk ← rN + c0; rNumBlk ← rNumBlk - c1 ])
    (.seq (ram[ rNumBlk ← rNumBlk / c0; rK ← #0; rL ← #0; rR ← #0 ])
      (.loop (.lt rK rNumBlk) br1ZStepBody))

private theorem br1ExtendAndStore_exec {w dsBase occPos b τ k pos k0 : ℕ} {S : List ℕ}
    (z : Data 34)
    (hrep : PackedZRepPrefix dsBase b τ pos S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br1ZReg.rDs = dsBase) (hOcc : z.regs Br1ZReg.rOccPos = occPos)
    (hN : z.regs Br1ZReg.rN = S.length) (hT : z.regs Br1ZReg.rTau = τ)
    (hArr : z.regs Br1ZReg.rArr = z.mem (dsBase + 11))
    (hNB : z.regs Br1ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hK : z.regs Br1ZReg.rK = k) (hPos : z.regs Br1ZReg.rPos = pos)
    (hC8 : z.regs Br1ZReg.c8 = k0)
    (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3))
    (hpos_lt : pos < S.length) (hk0_le : k0 ≤ List.lcpLen S (S.drop pos)) :
    let zVal := List.lcpLen S (S.drop pos)
    ∃ z', ExecWithin w br1ExtendAndStore z z' (120 * ((zVal - k0) / τ + 1) + 40) ∧
      z'.regs Br1ZReg.rDs = dsBase ∧ z'.regs Br1ZReg.rOccPos = occPos ∧
      z'.regs Br1ZReg.rN = S.length ∧ z'.regs Br1ZReg.rTau = τ ∧
      z'.regs Br1ZReg.rArr = z.mem (dsBase + 11) ∧
      z'.regs Br1ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3) ∧
      z'.regs Br1ZReg.rK = k ∧ z'.regs Br1ZReg.rL = pos ∧
      z'.regs Br1ZReg.rR = pos + zVal ∧
      z'.mem = Function.update z.mem (z.mem (dsBase + 11) + k) zVal := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set numW := (n + τ - 1) / τ
  set ptrA := z.mem (dsBase + 9)
  set ptrFd := z.mem (dsBase + 10)
  set ptrArr := z.mem (dsBase + 11)
  set zVal := List.lcpLen S (S.drop pos)
  obtain ⟨hτ, h2τ, hb, hS, _, hm1, _, _, _, _, _, _, hA, hFd, _, _⟩ := hrep
  have hz_le : pos + zVal ≤ n := by
    have := List.lcpLen_le_length_right S (S.drop pos)
    simp only [List.length_drop] at this; omega
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf9 : Fits w 9 := hfit.fit_ds.of_le (by omega)
  have hf10 : Fits w 10 := hfit.fit_ds.of_le (by omega)
  have hp1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br1ZReg.c9 ← #9; Br1ZReg.c9 ← Br1ZReg.rDs + Br1ZReg.c9; Br1ZReg.c0 ← *Br1ZReg.c9;
      Br1ZReg.c1 ← #1; Br1ZReg.c2 ← Br1ZReg.rN + Br1ZReg.rTau;
      Br1ZReg.c2 ← Br1ZReg.c2 - Br1ZReg.c1 ]) z z₁ 6 ∧
      (∀ r : Fin 34, r.val < 10 → z₁.regs r = z.regs r) ∧
      z₁.regs Br1ZReg.c0 = ptrA ∧ z₁.regs Br1ZReg.c2 = n + τ - 1 ∧
      z₁.regs Br1ZReg.c8 = k0 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hT, hf1, hf9, hfit.fit_ds.of_le (by omega : dsBase + 9 ≤ _),
      hfit.fit_n.of_le (by omega : n + τ ≤ _), hfit.fit_n.of_le (by omega : n + τ - 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrA], by wram_simp, by wram_simp [hC8], rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c2, h1_c8, h1_mem⟩ := hp1
  have hp2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      Br1ZReg.c1 ← Br1ZReg.c2 / Br1ZReg.rTau; Br1ZReg.c9 ← #1;
      Br1ZReg.c9 ← Br1ZReg.rDs + Br1ZReg.c9; Br1ZReg.c2 ← *Br1ZReg.c9;
      Br1ZReg.c3 ← Br1ZReg.rTau; Br1ZReg.c4 ← Br1ZReg.rN ]) z₁ z₂ 6 ∧
      (∀ r : Fin 34, r.val < 10 → z₂.regs r = z.regs r) ∧
      z₂.regs Br1ZReg.c0 = ptrA ∧ z₂.regs Br1ZReg.c1 = numW ∧
      z₂.regs Br1ZReg.c2 = b ∧ z₂.regs Br1ZReg.c3 = τ ∧
      z₂.regs Br1ZReg.c4 = n ∧ z₂.regs Br1ZReg.c8 = k0 ∧ z₂.mem = z.mem := by
    clear he1 hA
    have h1_ds : z₁.regs Br1ZReg.rDs = dsBase := (h1_fr _ (by decide)).trans hDs
    have h1_t : z₁.regs Br1ZReg.rTau = τ := (h1_fr _ (by decide)).trans hT
    have h1_n : z₁.regs Br1ZReg.rN = n := (h1_fr _ (by decide)).trans hN
    refine WP.exists_execWithin ?_
    wram_exec [h1_c2, h1_ds, h1_t, h1_n, h1_mem, hm1, hf1,
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + τ - 1) τ; omega : (n + τ - 1) / τ ≤ _),
      hfit.fit_ds.of_le (by omega : dsBase + 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h1_c0], by wram_simp [numW], by wram_simp,
      by wram_simp, by wram_simp, by wram_simp [h1_c8], h1_mem⟩
    have h := h1_fr r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z₂, he2, h2_fr, h2_c0, h2_c1, h2_c2, h2_c3, h2_c4, h2_c8, h2_mem⟩ := hp2
  have hp3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      Br1ZReg.c9 ← #10; Br1ZReg.c9 ← Br1ZReg.rDs + Br1ZReg.c9; Br1ZReg.c5 ← *Br1ZReg.c9;
      Br1ZReg.c6 ← #0; Br1ZReg.c7 ← Br1ZReg.rPos ]) z₂ z₃ 5 ∧
      (∀ r : Fin 34, r.val < 10 → z₃.regs r = z.regs r) ∧
      z₃.regs Br1ZReg.c0 = ptrA ∧ z₃.regs Br1ZReg.c1 = numW ∧
      z₃.regs Br1ZReg.c2 = b ∧ z₃.regs Br1ZReg.c3 = τ ∧
      z₃.regs Br1ZReg.c4 = n ∧ z₃.regs Br1ZReg.c5 = ptrFd ∧
      z₃.regs Br1ZReg.c6 = 0 ∧ z₃.regs Br1ZReg.c7 = pos ∧
      z₃.regs Br1ZReg.c8 = k0 ∧ z₃.mem = z.mem := by
    clear he1 he2 hA
    have h2_ds : z₂.regs Br1ZReg.rDs = dsBase := (h2_fr _ (by decide)).trans hDs
    have h2_pos : z₂.regs Br1ZReg.rPos = pos := (h2_fr _ (by decide)).trans hPos
    refine WP.exists_execWithin ?_
    wram_exec [h2_ds, h2_pos, h2_mem, hf0, hf10, hfit.fit_ds.of_le (by omega : dsBase + 10 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [h2_c0], by wram_simp [h2_c1], by wram_simp [h2_c2],
      by wram_simp [h2_c3], by wram_simp [h2_c4], by wram_simp [ptrFd], by wram_simp,
      by wram_simp, by wram_simp [h2_c8], h2_mem⟩
    have h := h2_fr r hr
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z₃, he3, h3_fr, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_c6, h3_c7, h3_c8, h3_mem⟩ :=
    hp3
  obtain ⟨z₄, he4, ⟨h4_k, h4_mem, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post br1SubMap_inj
      (extendLcpCode_exec (w := w) (b := b) (τ := τ) (i := 0) (j := pos) (k0 := k0) (S := S)
        (z₃.comap br1SubMap) hb (by omega) hS (by omega) (by omega)
        (by change z₃.regs Br1ZReg.c1 = numW; exact h3_c1)
        (by change z₃.regs Br1ZReg.c2 = b; exact h3_c2)
        (by change z₃.regs Br1ZReg.c3 = τ; exact h3_c3)
        (by change z₃.regs Br1ZReg.c4 = n; exact h3_c4)
        (by change z₃.regs Br1ZReg.c6 = 0; exact h3_c6)
        (by change z₃.regs Br1ZReg.c7 = pos; exact h3_c7)
        (by change z₃.regs Br1ZReg.c8 = k0; exact h3_c8)
        (by change Block.HoldsList (z₃.regs Br1ZReg.c0) _ z₃.mem; rwa [h3_c0, h3_mem])
        (by intro d hd; change z₃.mem (z₃.regs Br1ZReg.c5 + d) = _
            rw [h3_c5, h3_mem]; exact hFd d hd)
        (by change Fits w (z₃.regs Br1ZReg.c0 + numW); rw [h3_c0]; exact hfit.fit_A)
        (by change Fits w (z₃.regs Br1ZReg.c5 + 2 ^ (τ * b)); rw [h3_c5]; exact hfit.fit_fd)
        (hfit.fit_n.of_le (by omega)))
  have hΔ_eq : List.lcpLen (S.drop (0 + k0)) (S.drop (pos + k0)) = zVal - k0 := by
    have h1 := lcpLen_drop_add S (pos1 := 0) (pos2 := pos) (d := k0)
      (by simpa only [List.drop_zero])
    rw [List.drop_zero] at h1; omega
  change z₄.regs Br1ZReg.c8 = k0 + List.lcpLen (S.drop (0 + k0)) (S.drop (pos + k0)) at h4_k
  rw [hΔ_eq] at h4_k he4
  have h4_zVal : z₄.regs Br1ZReg.c8 = zVal := by omega
  have h4_low : ∀ r : Fin 34, r.val < 10 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (br1SubMap_ne_low r hr)).trans (h3_fr r hr)
  have h4_mem' : z₄.mem = z.mem := h4_mem.trans h3_mem
  have hp5 : ∃ z', ExecWithin (B := .standard) w (ram[
      Br1ZReg.rL ← Br1ZReg.rPos; Br1ZReg.rR ← Br1ZReg.rPos + Br1ZReg.c8;
      Br1ZReg.c9 ← Br1ZReg.rArr + Br1ZReg.rK; *Br1ZReg.c9 ← Br1ZReg.c8 ]) z₄ z' 4 ∧
      z'.regs Br1ZReg.rDs = dsBase ∧ z'.regs Br1ZReg.rOccPos = occPos ∧
      z'.regs Br1ZReg.rN = n ∧ z'.regs Br1ZReg.rTau = τ ∧
      z'.regs Br1ZReg.rArr = ptrArr ∧ z'.regs Br1ZReg.rNumBlk = numBlk ∧
      z'.regs Br1ZReg.rK = k ∧ z'.regs Br1ZReg.rL = pos ∧
      z'.regs Br1ZReg.rR = pos + zVal ∧
      z'.mem = Function.update z.mem (ptrArr + k) zVal := by
    clear he1 he2 he3 he4 h4_rfr hA
    have h4_pos : z₄.regs Br1ZReg.rPos = pos := (h4_low _ (by decide)).trans hPos
    have h4_arr : z₄.regs Br1ZReg.rArr = ptrArr := (h4_low _ (by decide)).trans hArr
    have h4_k_r : z₄.regs Br1ZReg.rK = k := (h4_low _ (by decide)).trans hK
    have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
    refine WP.exists_execWithin ?_
    wram_exec [h4_pos, h4_zVal, h4_arr, h4_k_r, hfit.fit_n.of_le (by omega : pos + zVal ≤ _),
      hfit_arr'.of_le (by omega : ptrArr + k ≤ _)]
    exact ⟨by wram_simp [(h4_low _ (by decide)).trans hDs],
      by wram_simp [(h4_low _ (by decide)).trans hOcc],
      by wram_simp [(h4_low _ (by decide)).trans hN],
      by wram_simp [(h4_low _ (by decide)).trans hT],
      by wram_simp [h4_arr], by wram_simp [(h4_low _ (by decide)).trans hNB],
      by wram_simp [h4_k_r], by wram_simp, by wram_simp, by wram_simp [h4_mem']⟩
  obtain ⟨z', he5, rest⟩ := hp5
  exact ⟨z', (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), rest⟩

private theorem br1ZBoxStep_exec {w dsBase occPos b τ k l r pos : ℕ} {S : List ℕ} (z₁ : Data 34)
    (hrep : PackedZRepPrefix dsBase b τ pos S z₁.mem)
    (hfit : PackedZFits w dsBase b τ S z₁.mem)
    (hDs : z₁.regs Br1ZReg.rDs = dsBase) (hOcc : z₁.regs Br1ZReg.rOccPos = occPos)
    (hN : z₁.regs Br1ZReg.rN = S.length) (hT : z₁.regs Br1ZReg.rTau = τ)
    (hArr : z₁.regs Br1ZReg.rArr = z₁.mem (dsBase + 11))
    (hNB : z₁.regs Br1ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hK : z₁.regs Br1ZReg.rK = k) (hL : z₁.regs Br1ZReg.rL = l)
    (hR : z₁.regs Br1ZReg.rR = r) (hPos : z₁.regs Br1ZReg.rPos = pos)
    (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3))
    (hl_pos : 0 < l) (hl_lt_pos : l < pos) (hpos_lt_r : pos < r) (hr_le_n : r ≤ S.length)
    (hr_le_lcp : r ≤ l + List.lcpLen S (S.drop l))
    (hpos_hi : pos < (k + 1) * (τ / 3))
    (hτ_le_z : τ ≤ List.lcpLen S (S.drop pos)) :
    let n := S.length
    let ptrArr := z₁.mem (dsBase + 11)
    let zVal := List.lcpLen S (S.drop pos)
    ∃ z₂ T, ExecWithin w br1ZBoxStep z₁ z₂ T ∧
      z₂.regs Br1ZReg.rDs = dsBase ∧ z₂.regs Br1ZReg.rOccPos = occPos ∧
      z₂.regs Br1ZReg.rN = n ∧ z₂.regs Br1ZReg.rTau = τ ∧
      z₂.regs Br1ZReg.rArr = ptrArr ∧
      z₂.regs Br1ZReg.rNumBlk = (n + τ / 3 - 1) / (τ / 3) ∧
      z₂.regs Br1ZReg.rK = k ∧ z₂.regs Br1ZReg.rR ≤ n ∧
      (0 < z₂.regs Br1ZReg.rR → 0 < z₂.regs Br1ZReg.rL ∧
        z₂.regs Br1ZReg.rL < (k + 1) * (τ / 3) ∧
        z₂.regs Br1ZReg.rR ≤ z₂.regs Br1ZReg.rL + List.lcpLen S (S.drop (z₂.regs Br1ZReg.rL))) ∧
      z₂.mem = Function.update z₁.mem (ptrArr + k) zVal ∧
      T + 120 * ((n - z₂.regs Br1ZReg.rR) / τ) ≤ 390 + 120 * ((n - r) / τ) := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set ptrArr := z₁.mem (dsBase + 11)
  set zVal := List.lcpLen S (S.drop pos)
  have hτ : 3 ≤ τ := hrep.1
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hqa : ∃ za, ExecWithin (B := .standard) w (ram[
      Br1ZReg.c0 ← Br1ZReg.rDs; Br1ZReg.c1 ← Br1ZReg.rPos - Br1ZReg.rL ]) z₁ za 2 ∧
      (∀ rv : Fin 34, rv.val < 10 → za.regs rv = z₁.regs rv) ∧
      za.regs Br1ZReg.c0 = dsBase ∧ za.regs Br1ZReg.c1 = pos - l ∧ za.mem = z₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hPos, hL, hfit.fit_n.of_le (by omega : pos - l ≤ _)]
    refine ⟨fun rv hrv ↦ ?_, by wram_simp, by wram_simp, rfl⟩
    fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp)
  obtain ⟨za, hea, ha_fr, ha_c0, ha_c1, ha_mem⟩ := hqa
  obtain ⟨zb, heb, ⟨_, _, hb_zprev, hb_mem⟩, hb_rfr⟩ :=
    ExecWithin.rename_post br1SubMap_inj
      (queryPackedZCode_exec_prefix (S := S) (bound := pos) (L := pos - l)
        (za.comap br1SubMap) (by omega) (by omega) (by omega)
        (by rw [Data.comap_mem, ha_mem]; exact hrep)
        (by rw [Data.comap_mem, ha_mem]; exact hfit)
        (by change za.regs Br1ZReg.c0 = dsBase; exact ha_c0)
        (by change za.regs Br1ZReg.c1 = pos - l; exact ha_c1))
  set zPrev := List.lcpLen S (S.drop (pos - l))
  change zb.regs Br1ZReg.c2 = zPrev at hb_zprev
  have hb_low : ∀ rv : Fin 34, rv.val < 10 → zb.regs rv = z₁.regs rv := fun rv hrv ↦
    (hb_rfr rv (br1SubMap_ne_low rv hrv)).trans (ha_fr rv hrv)
  have hb_mem' : zb.mem = z₁.mem := hb_mem.trans ha_mem
  have hqc : ∃ zc, ExecWithin (B := .standard) w
      (ram[ Br1ZReg.c3 ← Br1ZReg.rR - Br1ZReg.rPos ]) zb zc 1 ∧
      (∀ rv : Fin 34, rv.val < 10 → zc.regs rv = z₁.regs rv) ∧
      zc.regs Br1ZReg.c2 = zPrev ∧ zc.regs Br1ZReg.c3 = r - pos ∧ zc.mem = z₁.mem := by
    clear hea heb hb_rfr
    have hb_r : zb.regs Br1ZReg.rR = r := (hb_low _ (by decide)).trans hR
    have hb_p : zb.regs Br1ZReg.rPos = pos := (hb_low _ (by decide)).trans hPos
    refine WP.exists_execWithin ?_
    wram_exec [hb_r, hb_p, hfit.fit_n.of_le (by omega : r - pos ≤ _)]
    refine ⟨fun rv hrv ↦ ?_, by wram_simp [hb_zprev], by wram_simp, hb_mem'⟩
    have h := hb_low rv hrv
    fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
  obtain ⟨zc, hec, hc_fr, hc_c2, hc_c3, hc_mem⟩ := hqc
  by_cases hlt_box : zPrev < r - pos
  · have hc4 : (Cond.lt Br1ZReg.c2 Br1ZReg.c3).Holds zc := by
      simp only [Cond.holds_lt, hc_c2, hc_c3]; exact hlt_box
    have hz_exact : zVal = zPrev := zbox_exact_of_lt hl_lt_pos hr_le_lcp (by omega)
    have hst : ∃ z₂, ExecWithin (B := .standard) w (ram[
        Br1ZReg.c9 ← Br1ZReg.rArr + Br1ZReg.rK; *Br1ZReg.c9 ← Br1ZReg.c2 ]) zc z₂ 2 ∧
        z₂.regs Br1ZReg.rDs = dsBase ∧ z₂.regs Br1ZReg.rOccPos = occPos ∧
        z₂.regs Br1ZReg.rN = n ∧ z₂.regs Br1ZReg.rTau = τ ∧ z₂.regs Br1ZReg.rArr = ptrArr ∧
        z₂.regs Br1ZReg.rNumBlk = numBlk ∧ z₂.regs Br1ZReg.rK = k ∧
        z₂.regs Br1ZReg.rL = l ∧ z₂.regs Br1ZReg.rR = r ∧
        z₂.mem = Function.update z₁.mem (ptrArr + k) zPrev := by
      clear hea heb hec hb_rfr
      have hc_arr : zc.regs Br1ZReg.rArr = ptrArr := (hc_fr _ (by decide)).trans hArr
      have hc_k : zc.regs Br1ZReg.rK = k := (hc_fr _ (by decide)).trans hK
      have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
      refine WP.exists_execWithin ?_
      wram_exec [hc_arr, hc_k, hc_c2, hfit_arr'.of_le (by omega : ptrArr + k ≤ _)]
      exact ⟨by wram_simp [(hc_fr _ (by decide)).trans hDs],
        by wram_simp [(hc_fr _ (by decide)).trans hOcc],
        by wram_simp [(hc_fr _ (by decide)).trans hN],
        by wram_simp [(hc_fr _ (by decide)).trans hT],
        by wram_simp [hc_arr], by wram_simp [(hc_fr _ (by decide)).trans hNB],
        by wram_simp [hc_k], by wram_simp [(hc_fr _ (by decide)).trans hL],
        by wram_simp [(hc_fr _ (by decide)).trans hR], by wram_simp [hc_mem]⟩
    obtain ⟨z₂, hed, hd_ds, hd_occ, hd_n, hd_t, hd_arr, hd_nb, hd_k, hd_l, hd_r, hd_mem⟩ := hst
    refine ⟨z₂, 165, (hea.seq (heb.seq (hec.seq (ExecWithin.branch_pos hc4 hed)))).mono (by omega),
      hd_ds, hd_occ, hd_n, hd_t, hd_arr, hd_nb, hd_k, by omega,
      fun _ ↦ by rw [hd_l, hd_r]; exact ⟨hl_pos, by omega, hr_le_lcp⟩,
      hz_exact.symm ▸ hd_mem, by rw [hd_r]; omega⟩
  · have hnc4 : ¬ (Cond.lt Br1ZReg.c2 Br1ZReg.c3).Holds zc := by
      simp only [Cond.holds_lt, hc_c2, hc_c3]; exact hlt_box
    have hlb_r : r - pos ≤ zVal := by
      have hlb : min (r - pos) zPrev ≤ zVal :=
        zbox_lower_bound (S := S) hl_lt_pos hpos_lt_r hr_le_lcp
      simpa only [Nat.min_eq_left (Nat.le_of_not_lt hlt_box)] using hlb
    set k0 := max τ (r - pos)
    have hk0_le : k0 ≤ zVal := max_le hτ_le_z hlb_r
    have hqd : ∃ zd, ExecWithin (B := .standard) w (ram[
        Br1ZReg.c8 ← Br1ZReg.c3;
        if Br1ZReg.c8 < Br1ZReg.rTau then [ Br1ZReg.c8 ← Br1ZReg.rTau ]
        else [ Br1ZReg.c9 ← #0 ] ]) zc zd 5 ∧
        (∀ rv : Fin 34, rv.val < 10 → zd.regs rv = z₁.regs rv) ∧
        zd.regs Br1ZReg.c8 = k0 ∧ zd.mem = z₁.mem := by
      clear hea heb hec hb_rfr
      have hc_t : zc.regs Br1ZReg.rTau = τ := (hc_fr _ (by decide)).trans hT
      by_cases hlt_t : r - pos < τ <;> refine WP.exists_execWithin ?_
      · wram_exec [hc_c3, hc_t, hlt_t]
        refine ⟨fun rv hrv ↦ ?_, by wram_simp [k0]; omega, hc_mem⟩
        have h := hc_fr rv hrv
        fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
      · wram_exec [hc_c3, hc_t, hlt_t, hf0]
        refine ⟨fun rv hrv ↦ ?_, by wram_simp [k0]; omega, hc_mem⟩
        have h := hc_fr rv hrv
        fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
    obtain ⟨zd, hed, hd_fr, hd_c8, hd_mem⟩ := hqd
    obtain ⟨z₂, hee, he_ds, he_occ, he_n, he_t, he_arr, he_nb, he_k, he_l, he_r, he_mem⟩ :=
      br1ExtendAndStore_exec zd (hd_mem.symm ▸ hrep) (hd_mem.symm ▸ hfit)
        ((hd_fr _ (by decide)).trans hDs) ((hd_fr _ (by decide)).trans hOcc)
        ((hd_fr _ (by decide)).trans hN) ((hd_fr _ (by decide)).trans hT)
        (hd_mem.symm ▸ (hd_fr _ (by decide)).trans hArr)
        ((hd_fr _ (by decide)).trans hNB) ((hd_fr _ (by decide)).trans hK)
        ((hd_fr _ (by decide)).trans hPos) hd_c8 hk_lt (by omega) hk0_le
    have hz_le_n : pos + zVal ≤ n := by
      have := List.lcpLen_le_length_right S (S.drop pos)
      simp only [List.length_drop] at this; omega
    have hdiv_le : (zVal - k0) / τ + (n - (pos + zVal)) / τ ≤ (n - r) / τ := by
      have h1 := Nat.div_add_div_le_add_div (x := zVal - k0) (y := n - (pos + zVal)) (z := τ)
      have h2 : (zVal - k0) + (n - (pos + zVal)) ≤ n - r := by omega
      exact h1.trans (Nat.div_le_div_right h2)
    rw [hd_mem] at he_arr he_mem
    change ExecWithin w br1ExtendAndStore zd z₂ (120 * ((zVal - k0) / τ + 1) + 40) at hee
    change z₂.regs Br1ZReg.rR = pos + zVal at he_r
    refine ⟨z₂, 120 * ((zVal - k0) / τ + 1) + 210,
      (hea.seq (heb.seq (hec.seq (ExecWithin.branch_neg hnc4 (hed.seq hee))))).mono (by omega),
      he_ds, he_occ, he_n, he_t, he_arr, he_nb, he_k, by rw [he_r]; omega,
      fun _ ↦ by rw [he_l, he_r]; exact ⟨by omega, hpos_hi, le_rfl⟩,
      he_mem, by rw [he_r]; omega⟩

/-- `branch1SparseZCode` populates `occZ[0..numBlk)` and completes `PackedZRepPrefix` up to `|S|`
in at most `420 * numBlk + 120 * (|S| / τ) + 30` Word-RAM instructions. -/
theorem branch1SparseZCode_exec {w dsBase occPos b τ : ℕ} {S : List ℕ} (x : Data 34)
    (hbr1 : τ / 3 < minPeriod (S.take τ))
    (hrep0 : PackedZRepPrefix dsBase b τ 0 S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hocc : BlockOccsHolds occPos τ (τ / 3) S x.mem)
    (hDs : x.regs Br1ZReg.rDs = dsBase) (hOcc : x.regs Br1ZReg.rOccPos = occPos)
    (hN : x.regs Br1ZReg.rN = S.length) (hT : x.regs Br1ZReg.rTau = τ)
    (hArr : x.regs Br1ZReg.rArr = x.mem (dsBase + 11))
    (hf_occ : Fits w (occPos + (S.length + τ / 3 - 1) / (τ / 3)))
    (hdisj_ds : dsBase + 12 ≤ x.mem (dsBase + 11) ∨
                x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ≤ dsBase)
    (hdisj_A : x.mem (dsBase + 9) + (S.length + τ - 1) / τ ≤ x.mem (dsBase + 11) ∨
               x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ≤ x.mem (dsBase + 9))
    (hdisj_fd : x.mem (dsBase + 10) + 2 ^ (τ * b) ≤ x.mem (dsBase + 11) ∨
                x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ≤ x.mem (dsBase + 10))
    (hdisj_occ : occPos + (S.length + τ / 3 - 1) / (τ / 3) ≤ x.mem (dsBase + 11) ∨
                 x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ≤ occPos) :
    let numBlk := (S.length + τ / 3 - 1) / (τ / 3)
    ∃ y, ExecWithin w branch1SparseZCode x y (420 * numBlk + 120 * (S.length / τ) + 30) ∧
      PackedZRepPrefix dsBase b τ S.length S y.mem ∧
      (∀ a, a < x.mem (dsBase + 11) ∨ x.mem (dsBase + 11) + numBlk ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 34, r.val < 5 → y.regs r = x.regs r := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set ptrA := x.mem (dsBase + 9)
  set ptrFd := x.mem (dsBase + 10)
  set ptrArr := x.mem (dsBase + 11)
  obtain ⟨hτ, h2τ, hb, hS, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hA, hFd, _, _⟩ := hrep0
  have hs_pos : 0 < s := by omega
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hfit.fit_ds.of_le (by omega)
  have hframe_rep : ∀ (mem : ℕ → ℕ) (bound : ℕ),
      (∀ a, a < ptrArr ∨ ptrArr + numBlk ≤ a → mem a = x.mem a) →
      (∀ L, 1 ≤ L → L < bound → L + τ ≤ n → S.take τ <+: S.drop L →
        mem (ptrArr + L / s) = List.lcpLen S (S.drop L)) →
      PackedZRepPrefix dsBase b τ bound S mem ∧ PackedZFits w dsBase b τ S mem := by
    intro mem bound hmfr hL_ok
    have hhdr : ∀ d < 12, mem (dsBase + d) = x.mem (dsBase + d) := fun d hd ↦ hmfr _ (by omega)
    have hpA : mem (dsBase + 9) = ptrA := hhdr 9 (by omega)
    have hpFd : mem (dsBase + 10) = ptrFd := hhdr 10 (by omega)
    have hpArr : mem (dsBase + 11) = ptrArr := hhdr 11 (by omega)
    refine ⟨⟨hτ, h2τ, hb, hS, (hhdr 0 (by omega)).trans hm0, (hhdr 1 (by omega)).trans hm1,
      (hhdr 2 (by omega)).trans hm2, (hhdr 3 (by omega)).trans hm3, (hhdr 4 (by omega)).trans hm4,
      (hhdr 5 (by omega)).trans hm5, (hhdr 6 (by omega)).trans hm6, (hhdr 7 (by omega)).trans hm7,
      ?_, ?_, fun _ L hL1 hLb hLτ hp ↦ hpArr.symm ▸ hL_ok L hL1 hLb hLτ hp,
      fun h2 ↦ by simp only [show τ / 3 < minPeriod (S.take τ) from hbr1, ↓reduceIte] at h2; omega⟩,
      ⟨hfit.fit_ds, hfit.fit_n, hpA.symm ▸ hfit.fit_A, hpFd.symm ▸ hfit.fit_fd,
       hpArr.symm ▸ hfit.fit_arr⟩⟩
    · rw [hpA]
      exact hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2
        change a < ptrA + (n + τ - 1) / τ at ha2
        exact hmfr a (by omega)
    · intro d hd; rw [hpFd, hmfr _ (by omega)]; exact hFd d hd
  let I (z : Data 34) : Prop :=
    z.regs Br1ZReg.rDs = dsBase ∧ z.regs Br1ZReg.rOccPos = occPos ∧
    z.regs Br1ZReg.rN = n ∧ z.regs Br1ZReg.rTau = τ ∧
    z.regs Br1ZReg.rArr = ptrArr ∧ z.regs Br1ZReg.rNumBlk = numBlk ∧
    z.regs Br1ZReg.rK ≤ numBlk ∧ z.regs Br1ZReg.rR ≤ n ∧
    (0 < z.regs Br1ZReg.rR → 0 < z.regs Br1ZReg.rL ∧ z.regs Br1ZReg.rL < z.regs Br1ZReg.rK * s ∧
      z.regs Br1ZReg.rR ≤ z.regs Br1ZReg.rL + List.lcpLen S (S.drop (z.regs Br1ZReg.rL))) ∧
    (∀ L, 1 ≤ L → L < z.regs Br1ZReg.rK * s → L + τ ≤ n → S.take τ <+: S.drop L →
      z.mem (ptrArr + L / s) = List.lcpLen S (S.drop L)) ∧
    (∀ a, a < ptrArr ∨ ptrArr + numBlk ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 34) : ℕ :=
    420 * (numBlk - z.regs Br1ZReg.rK) + 120 * ((n - z.regs Br1ZReg.rR) / τ)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      Br1ZReg.c0 ← #3; Br1ZReg.c0 ← Br1ZReg.rDs + Br1ZReg.c0; Br1ZReg.c0 ← *Br1ZReg.c0;
      Br1ZReg.c1 ← #1; Br1ZReg.rNumBlk ← Br1ZReg.rN + Br1ZReg.c0;
      Br1ZReg.rNumBlk ← Br1ZReg.rNumBlk - Br1ZReg.c1 ]) x x₁ 6 ∧
      x₁.regs Br1ZReg.rDs = dsBase ∧ x₁.regs Br1ZReg.rOccPos = occPos ∧
      x₁.regs Br1ZReg.rN = n ∧ x₁.regs Br1ZReg.rTau = τ ∧ x₁.regs Br1ZReg.rArr = ptrArr ∧
      x₁.regs Br1ZReg.c0 = s ∧ x₁.regs Br1ZReg.rNumBlk = n + s - 1 ∧ x₁.mem = x.mem := by
    change x.mem (dsBase + 3) = s at hm3
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hm3, hf1, hf3, hfit.fit_ds.of_le (by omega : dsBase + 3 ≤ _),
      hfit.fit_n.of_le (by omega : n + s ≤ _), hfit.fit_n.of_le (by omega : n + s - 1 ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hOcc], by wram_simp [hN], by wram_simp [hT],
      by wram_simp [hArr], by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₁, he_i1, h1_ds, h1_occ, h1_n, h1_t, h1_arr, h1_c0, h1_nb, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      Br1ZReg.rNumBlk ← Br1ZReg.rNumBlk / Br1ZReg.c0;
      Br1ZReg.rK ← #0; Br1ZReg.rL ← #0; Br1ZReg.rR ← #0 ]) x₁ x₀ 4 ∧
      I x₀ ∧ x₀.regs Br1ZReg.rK = 0 ∧ x₀.regs Br1ZReg.rR = 0 := by
    clear he_i1 hA hFd hframe_rep
    refine WP.exists_execWithin ?_
    wram_exec [h1_nb, h1_c0, hf0,
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _)]
    exact ⟨⟨by wram_simp [h1_ds], by wram_simp [h1_occ], by wram_simp [h1_n], by wram_simp [h1_t],
      by wram_simp [h1_arr], by wram_simp [numBlk], by wram_simp; exact Nat.zero_le _,
      by wram_simp; exact Nat.zero_le _, fun h ↦ by wram_simp at h,
      fun _ _ h ↦ by wram_simp at h; omega, fun a _ ↦ congrFun h1_mem a⟩,
      by wram_simp, by wram_simp⟩
  obtain ⟨x₀, he_i2, hIx₀, hx₀_k, hx₀_r⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt Br1ZReg.rK Br1ZReg.rNumBlk).Holds z →
      ∃ z' T, ExecWithin w br1ZStepBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz_ds, hz_occ, hz_n, hz_t, hz_arr, hz_nb, hz_kle, hz_rle, hz_zbox, hz_done, hmfr⟩ hc
    set k := z.regs Br1ZReg.rK
    set l := z.regs Br1ZReg.rL
    set r := z.regs Br1ZReg.rR
    have hk_lt : k < numBlk := by simpa only [Cond.holds_lt, hz_nb] using hc
    have hocc_read : z.mem (occPos + k) = x.mem (occPos + k) := hmfr _ (by omega)
    set pos := x.mem (occPos + k)
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
        Br1ZReg.c0 ← Br1ZReg.rOccPos + Br1ZReg.rK; Br1ZReg.rPos ← *Br1ZReg.c0;
        Br1ZReg.c0 ← #0 ]) z z₁ 3 ∧
        z₁.regs Br1ZReg.rDs = dsBase ∧ z₁.regs Br1ZReg.rOccPos = occPos ∧
        z₁.regs Br1ZReg.rN = n ∧ z₁.regs Br1ZReg.rTau = τ ∧ z₁.regs Br1ZReg.rArr = ptrArr ∧
        z₁.regs Br1ZReg.rNumBlk = numBlk ∧ z₁.regs Br1ZReg.rK = k ∧
        z₁.regs Br1ZReg.rL = l ∧ z₁.regs Br1ZReg.rR = r ∧
        z₁.regs Br1ZReg.rPos = pos ∧ z₁.regs Br1ZReg.c0 = 0 ∧ z₁.mem = z.mem := by
      have hk_eq : z.regs Br1ZReg.rK = k := rfl
      refine WP.exists_execWithin ?_
      wram_exec [hz_occ, hk_eq, hocc_read, hf0, hf_occ.of_le (by omega : occPos + k ≤ _)]
      exact ⟨by wram_simp [hz_ds], by wram_simp [hz_occ], by wram_simp [hz_n], by wram_simp [hz_t],
        by wram_simp [hz_arr], by wram_simp [hz_nb], by wram_simp [hk_eq], by wram_simp [l],
        by wram_simp [r], by wram_simp [pos], by wram_simp, rfl⟩
    obtain ⟨z₁, he1, h1_ds, h1_occ, h1_n, h1_t, h1_arr, h1_nb, h1_k, h1_l, h1_r, h1_pos, h1_c0,
      h1_mem⟩ := hs1
    have hmid : ∃ z₂ Tmid, ExecWithin w
        (.branch (.lt Br1ZReg.c0 Br1ZReg.rPos)
          (.branch (.lt Br1ZReg.rPos Br1ZReg.rN)
            (.branch (.lt Br1ZReg.rPos Br1ZReg.rR)
              br1ZBoxStep
              (.seq (ram[ Br1ZReg.c8 ← Br1ZReg.rTau ]) br1ExtendAndStore))
            (ram[ Br1ZReg.c0 ← #0 ]))
          (ram[ Br1ZReg.c0 ← #0 ])) z₁ z₂ Tmid ∧
        z₂.regs Br1ZReg.rDs = dsBase ∧ z₂.regs Br1ZReg.rOccPos = occPos ∧
        z₂.regs Br1ZReg.rN = n ∧ z₂.regs Br1ZReg.rTau = τ ∧ z₂.regs Br1ZReg.rArr = ptrArr ∧
        z₂.regs Br1ZReg.rNumBlk = numBlk ∧ z₂.regs Br1ZReg.rK = k ∧
        z₂.regs Br1ZReg.rR ≤ n ∧
        (0 < z₂.regs Br1ZReg.rR → 0 < z₂.regs Br1ZReg.rL ∧ z₂.regs Br1ZReg.rL < (k + 1) * s ∧
          z₂.regs Br1ZReg.rR ≤ z₂.regs Br1ZReg.rL + List.lcpLen S (S.drop (z₂.regs Br1ZReg.rL))) ∧
        (∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
          z₂.mem (ptrArr + L / s) = List.lcpLen S (S.drop L)) ∧
        (∀ a, a < ptrArr ∨ ptrArr + numBlk ≤ a → z₂.mem a = x.mem a) ∧
        Tmid + 120 * ((n - z₂.regs Br1ZReg.rR) / τ) ≤ 405 + 120 * ((n - r) / τ) := by
      clear he1
      have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
      by_cases hpos_valid : 0 < pos ∧ pos < n
      · obtain ⟨hpos_gt0, hpos_ltn⟩ := hpos_valid
        have hc1 : (Cond.lt Br1ZReg.c0 Br1ZReg.rPos).Holds z₁ := by
          simp only [Cond.holds_lt, h1_c0, h1_pos]; exact hpos_gt0
        have hc2 : (Cond.lt Br1ZReg.rPos Br1ZReg.rN).Holds z₁ := by
          simp only [Cond.holds_lt, h1_pos, h1_n]; exact hpos_ltn
        have hocc_k : k * s ≤ pos ∧ pos < (k + 1) * s ∧ pos + τ ≤ n ∧ S.take τ <+: S.drop pos := by
          rcases hocc k hk_lt with ⟨hpn, _⟩ | hok
          · exfalso; omega
          · exact hok
        have hpos_div : pos / s = k := by
          have h1 := Nat.div_le_div_right (c := s) hocc_k.1
          rw [Nat.mul_div_cancel k hs_pos] at h1
          have h2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hocc_k.2.1
          omega
        have hτ_le_z : τ ≤ List.lcpLen S (S.drop pos) := by
          rw [List.le_lcpLen_iff]
          have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
          exact ⟨by omega, by simp only [List.length_drop]; omega,
            by simpa only [hlen] using List.prefix_iff_eq_take.mp hocc_k.2.2.2⟩
        have hrep_pos_ok : ∀ L, 1 ≤ L → L < pos → L + τ ≤ n → S.take τ <+: S.drop L →
            z.mem (ptrArr + L / s) = List.lcpLen S (S.drop L) := by
          intro L hL1 hLp hLτ hLp_pref
          have hgap := branch1_block_unique (by omega) hbr1 hLτ hocc_k.2.2.1 hLp_pref
            hocc_k.2.2.2 hLp
          exact hz_done L hL1 (by omega) hLτ hLp_pref
        have ⟨hrep_z1, hfit_z1⟩ := hframe_rep z₁.mem pos (h1_mem ▸ hmfr) (h1_mem ▸ hrep_pos_ok)
        have hds11_out : dsBase + 11 < ptrArr ∨ ptrArr + numBlk ≤ dsBase + 11 := by
          rcases hdisj_ds with h | h <;> omega
        have hz1_arr : z₁.mem (dsBase + 11) = ptrArr := by
          rw [h1_mem]; exact hmfr (dsBase + 11) hds11_out
        have hdone_after : ∀ zVal_mem : ℕ → ℕ,
            zVal_mem = Function.update z.mem (ptrArr + k) (List.lcpLen S (S.drop pos)) →
            ∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
              zVal_mem (ptrArr + L / s) = List.lcpLen S (S.drop L) := by
          intro zm hzm L hL1 hL_hi hLτ hL_pref
          rw [hzm]
          by_cases hLk : L < k * s
          · have hLdiv_lt : L / s < k := (Nat.div_lt_iff_lt_mul hs_pos).mpr hLk
            rw [Function.update_of_ne (by omega : ptrArr + L / s ≠ ptrArr + k)]
            exact hz_done L hL1 hLk hLτ hL_pref
          · have hLeq : L = pos := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt' | hgt'
              · have := branch1_block_unique (by omega) hbr1 hLτ hocc_k.2.2.1 hL_pref
                  hocc_k.2.2.2 hlt'
                omega
              · have := branch1_block_unique (by omega) hbr1 hocc_k.2.2.1 hLτ hocc_k.2.2.2
                  hL_pref hgt'
                omega
            subst hLeq; rw [hpos_div, Function.update_self]
        by_cases hpos_lt_r : pos < r
        · have hc3 : (Cond.lt Br1ZReg.rPos Br1ZReg.rR).Holds z₁ := by
            simp only [Cond.holds_lt, h1_pos, h1_r]; exact hpos_lt_r
          obtain ⟨hl_pos, hl_lt_ks, hr_le_lcp⟩ := hz_zbox (by omega)
          obtain ⟨z₂, Tbox, heBox, hb_ds, hb_occ, hb_n, hb_t, hb_arr, hb_nb, hb_k, hb_rle, hb_zbox,
            hb_mem, hb_T⟩ :=
            br1ZBoxStep_exec z₁ hrep_z1 hfit_z1 h1_ds h1_occ h1_n h1_t (hz1_arr.symm ▸ h1_arr)
              h1_nb h1_k h1_l h1_r h1_pos hk_lt hl_pos (by omega) hpos_lt_r hz_rle hr_le_lcp
              hocc_k.2.1 hτ_le_z
          rw [hz1_arr] at hb_arr hb_mem
          rw [h1_mem] at hb_mem
          change Tbox + 120 * ((n - z₂.regs Br1ZReg.rR) / τ) ≤ 390 + 120 * ((n - r) / τ) at hb_T
          refine ⟨z₂, Tbox + 6,
            (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2
              (ExecWithin.branch_pos hc3 heBox))).mono (by omega),
            hb_ds, hb_occ, hb_n, hb_t, hb_arr, hb_nb, hb_k, hb_rle, hb_zbox,
            hdone_after z₂.mem hb_mem,
            fun a ha ↦ by
              rw [hb_mem, Function.update_of_ne (by omega : a ≠ ptrArr + k)]; exact hmfr a ha,
            by omega⟩
        · have hnc3 : ¬ (Cond.lt Br1ZReg.rPos Br1ZReg.rR).Holds z₁ := by
            simp only [Cond.holds_lt, h1_pos, h1_r]; exact hpos_lt_r
          have hcp : ExecWithin (B := .standard) w (ram[ Br1ZReg.c8 ← Br1ZReg.rTau ]) z₁
              (z₁.set Br1ZReg.c8 τ) 1 := by
            have h := (Exec.copy (B := .standard) (w := w) (x := z₁)
              (d := Br1ZReg.c8) (s := Br1ZReg.rTau)).within
            simpa only [h1_t] using h
          set zd := z₁.set Br1ZReg.c8 τ
          obtain ⟨z₂, hee, he_ds, he_occ, he_n, he_t, he_arr, he_nb, he_k, he_l, he_r, he_mem⟩ :=
            br1ExtendAndStore_exec (occPos := occPos) (k := k) (pos := pos) (k0 := τ)
              zd hrep_z1 hfit_z1
              (by simp +decide [zd, h1_ds]) (by simp +decide [zd, h1_occ])
              (by simp +decide [zd, h1_n, n]) (by simp +decide [zd, h1_t])
              (by simp +decide [zd, h1_arr, hz1_arr])
              (by simp +decide [zd, h1_nb, numBlk, n, s]) (by simp +decide [zd, h1_k])
              (by simp +decide [zd, h1_pos]) (by simp +decide [zd]) hk_lt hpos_ltn hτ_le_z
          set zVal := List.lcpLen S (S.drop pos)
          have hz_le_n : pos + zVal ≤ n := by
            have := List.lcpLen_le_length_right S (S.drop pos)
            simp only [List.length_drop] at this; omega
          have hdiv_le : (zVal - τ) / τ + (n - (pos + zVal)) / τ ≤ (n - r) / τ := by
            have h1 := Nat.div_add_div_le_add_div (x := zVal - τ) (y := n - (pos + zVal)) (z := τ)
            have h2 : (zVal - τ) + (n - (pos + zVal)) ≤ n - r := by omega
            exact h1.trans (Nat.div_le_div_right h2)
          have hzd_mem : zd.mem = z.mem := h1_mem
          rw [hzd_mem, hmfr _ hds11_out] at he_arr
          rw [hzd_mem, hmfr _ hds11_out] at he_mem
          change ExecWithin w br1ExtendAndStore zd z₂ (120 * ((zVal - τ) / τ + 1) + 40) at hee
          change z₂.regs Br1ZReg.rR = pos + zVal at he_r
          refine ⟨z₂, 120 * ((zVal - τ) / τ + 1) + 50,
            (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2
              (ExecWithin.branch_neg hnc3 (hcp.seq hee)))).mono (by omega),
            he_ds, he_occ, he_n, he_t, he_arr, he_nb, he_k, by rw [he_r]; omega,
            fun _ ↦ by rw [he_l, he_r]; exact ⟨hpos_gt0, hocc_k.2.1, le_rfl⟩,
            hdone_after z₂.mem he_mem,
            fun a ha ↦ by
              rw [he_mem, Function.update_of_ne (by omega : a ≠ ptrArr + k)]; exact hmfr a ha,
            by rw [he_r]; omega⟩
      · have hno_in_blk : ∀ L, 1 ≤ L → k * s ≤ L → L < (k + 1) * s → L + τ ≤ n →
            ¬ (S.take τ <+: S.drop L) := by
          intro L hL1 hL_lo hL_hi hLτ hL_pref
          rcases hocc k hk_lt with ⟨_, hno⟩ | ⟨hp1, hp2, hp3, hp4⟩
          · exact hno L hL_lo hL_hi hLτ hL_pref
          · have hpos0 : pos = 0 := by omega
            have hgap := branch1_block_unique (by omega) hbr1 hp3 hLτ hp4 hL_pref (by omega)
            omega
        have hdone_same : ∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
            z.mem (ptrArr + L / s) = List.lcpLen S (S.drop L) := by
          intro L hL1 hL_hi hLτ hL_pref
          by_cases hLk : L < k * s
          · exact hz_done L hL1 hLk hLτ hL_pref
          · exact absurd hL_pref (hno_in_blk L hL1 (by omega) hL_hi hLτ)
        have hnoop : ExecWithin (B := .standard) w (ram[ Br1ZReg.c0 ← #0 ]) z₁
            (z₁.set Br1ZReg.c0 0) 1 := (Exec.const hf0).within
        by_cases hpos0 : 0 < pos
        · have hc1 : (Cond.lt Br1ZReg.c0 Br1ZReg.rPos).Holds z₁ := by
            simp only [Cond.holds_lt, h1_c0, h1_pos]; exact hpos0
          have hnc2 : ¬ (Cond.lt Br1ZReg.rPos Br1ZReg.rN).Holds z₁ := by
            simp only [Cond.holds_lt, h1_pos, h1_n]; omega
          refine ⟨z₁.set Br1ZReg.c0 0, 10,
            (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hnc2 hnoop)).mono (by omega),
            by simp +decide [h1_ds], by simp +decide [h1_occ], by simp +decide [h1_n],
            by simp +decide [h1_t], by simp +decide [h1_arr], by simp +decide [h1_nb],
            by simp +decide [h1_k], by simp +decide [h1_r, hz_rle],
            fun hrp ↦ by
              simp only [Data.set_regs,
                Function.update_of_ne (by decide : Br1ZReg.rL ≠ Br1ZReg.c0),
                Function.update_of_ne (by decide : Br1ZReg.rR ≠ Br1ZReg.c0), h1_l, h1_r] at hrp ⊢
              obtain ⟨a, b', c⟩ := hz_zbox hrp
              exact ⟨a, by omega, c⟩,
            by simpa only [Data.set_mem, h1_mem] using hdone_same,
            by simpa only [Data.set_mem, h1_mem] using hmfr,
            by simp +decide [h1_r]⟩
        · have hnc1 : ¬ (Cond.lt Br1ZReg.c0 Br1ZReg.rPos).Holds z₁ := by
            simp only [Cond.holds_lt, h1_c0, h1_pos]; exact hpos0
          refine ⟨z₁.set Br1ZReg.c0 0, 10,
            (ExecWithin.branch_neg hnc1 hnoop).mono (by omega),
            by simp +decide [h1_ds], by simp +decide [h1_occ], by simp +decide [h1_n],
            by simp +decide [h1_t], by simp +decide [h1_arr], by simp +decide [h1_nb],
            by simp +decide [h1_k], by simp +decide [h1_r, hz_rle],
            fun hrp ↦ by
              simp only [Data.set_regs,
                Function.update_of_ne (by decide : Br1ZReg.rL ≠ Br1ZReg.c0),
                Function.update_of_ne (by decide : Br1ZReg.rR ≠ Br1ZReg.c0), h1_l, h1_r] at hrp ⊢
              obtain ⟨a, b', c⟩ := hz_zbox hrp
              exact ⟨a, by omega, c⟩,
            by simpa only [Data.set_mem, h1_mem] using hdone_same,
            by simpa only [Data.set_mem, h1_mem] using hmfr,
            by simp +decide [h1_r]⟩
    obtain ⟨z₂, Tmid, he_mid, h2_ds, h2_occ, h2_n, h2_t, h2_arr, h2_nb, h2_k, h2_rle, h2_zbox,
      h2_done, h2_mfr, hTmid⟩ := hmid
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        Br1ZReg.c0 ← #1; Br1ZReg.rK ← Br1ZReg.rK + Br1ZReg.c0 ]) z₂ z' 2 ∧
        I z' ∧ z'.regs Br1ZReg.rK = k + 1 ∧ z'.regs Br1ZReg.rR = z₂.regs Br1ZReg.rR := by
      clear he1 he_mid hA hFd hframe_rep hocc
      refine WP.exists_execWithin ?_
      wram_exec [h2_k, hf1, hf_occ.of_le (by omega : k + 1 ≤ _)]
      exact ⟨⟨by wram_simp [h2_ds], by wram_simp [h2_occ], by wram_simp [h2_n], by wram_simp [h2_t],
        by wram_simp [h2_arr], by wram_simp [h2_nb], by wram_simp; omega, by wram_simp [h2_rle],
        by wram_simp; exact h2_zbox, by wram_simp; exact h2_done, h2_mfr⟩,
        by wram_simp, by wram_simp⟩
    obtain ⟨z', he3, hIz', hz'k, hz'r⟩ := hs3
    have hzk : z.regs Br1ZReg.rK = k := rfl
    have hzr : z.regs Br1ZReg.rR = r := rfl
    exact ⟨z', 3 + (Tmid + 2), he1.seq (he_mid.seq he3), hIz',
      by dsimp only [Φ]; rw [hz'k, hz'r, hzk, hzr]; omega⟩
  obtain ⟨y, hloop, ⟨hy_ds, hy_occ, hy_n, hy_t, hy_arr, hy_nb, hy_kle, _, _, hy_done, hmfr⟩,
    hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hkeq : y.regs Br1ZReg.rK = numBlk := by
    simp only [Cond.holds_lt, hy_nb, not_lt] at hstop; omega
  have hbound : n ≤ numBlk * s := by
    have hdiv : s * numBlk + (n + s - 1) % s = n + s - 1 := Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs_pos
    have hcomm : s * numBlk = numBlk * s := Nat.mul_comm s numBlk
    omega
  have hΦ0 : Φ x₀ = 420 * numBlk + 120 * (n / τ) := by
    dsimp only [Φ]; rw [hx₀_k, hx₀_r, Nat.sub_zero, Nat.sub_zero]
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    (hframe_rep y.mem n hmfr
      (fun L hL1 hLn hLτ hp ↦ hy_done L hL1 (by rw [hkeq]; omega) hLτ hp)).1,
    hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢ <;>
    first | exact hy_ds.trans hDs.symm | exact hy_occ.trans hOcc.symm
          | exact hy_n.trans hN.symm | exact hy_t.trans hT.symm
          | exact hy_arr.trans hArr.symm | omega

/-! ## Step 3: `O(n / τ)` Branch 1 truncated minimum period (`branch1TruncPeriodCode`) -/

namespace Br1PerReg

/-- Input: `dsBase` (writes `mem[dsBase + 8]`). -/
abbrev rDs : Fin 14 := 0
/-- Input: base of `occPos[0..numBlk)`. -/
abbrev rOccPos : Fin 14 := 1
/-- Input: base of `occZ[0..numBlk)`. -/
abbrev rArr : Fin 14 := 2
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 14 := 3
/-- Input: block count `numBlk = (n + s - 1) / s`. -/
abbrev rNumBlk : Fin 14 := 4
private abbrev rHalf : Fin 14 := 5
private abbrev rBest : Fin 14 := 6
private abbrev rK : Fin 14 := 7
private abbrev rP : Fin 14 := 8
private abbrev rZ : Fin 14 := 9
private abbrev rRem : Fin 14 := 10
private abbrev t0 : Fin 14 := 11
private abbrev rZero : Fin 14 := 12
private abbrev rOne : Fin 14 := 13

end Br1PerReg

private def br1PerCheckCode : Code .standard 14 :=
  open Br1PerReg in
  .seq (ram[ t0 ← rArr + rK; rZ ← *t0; rRem ← rN - rP ])
    (ram[ if rZ = rRem then [ rBest ← rP ] else [ t0 ← #0 ] ])

private def br1PerBody : Code .standard 14 :=
  open Br1PerReg in
  .seq (ram[ t0 ← rOccPos + rK; rP ← *t0 ])
    (.seq (.branch (.lt rZero rP)
        (.branch (.lt rHalf rP)
          (ram[ t0 ← #0 ])
          (.branch (.lt rP rBest) br1PerCheckCode (ram[ t0 ← #0 ])))
        (ram[ t0 ← #0 ]))
      (ram[ rK ← rK + rOne ]))

/-- Scans `occPos[0..numBlk)` and `occZ[0..numBlk)` in `O(n / τ)` time and stores
`if 2 * minPeriod S ≤ |S| then minPeriod S else |S|` at `mem[dsBase + 8]`. -/
def branch1TruncPeriodCode : Code .standard 14 :=
  open Br1PerReg in
  .seq (ram[ rZero ← #0; rOne ← #1; t0 ← #2; rHalf ← rN / t0; rBest ← rN; rK ← #0 ])
    (.seq (.loop (.lt rK rNumBlk) br1PerBody)
      (ram[ t0 ← #8; t0 ← rDs + t0; *t0 ← rBest ]))

private theorem br1PerCheckCode_exec {w dsBase occPos arr n numBlk best k p zVal : ℕ}
    (z₁ : Data 14)
    (h1_ds : z₁.regs Br1PerReg.rDs = dsBase) (h1_occ : z₁.regs Br1PerReg.rOccPos = occPos)
    (h1_arr : z₁.regs Br1PerReg.rArr = arr) (h1_n : z₁.regs Br1PerReg.rN = n)
    (h1_nb : z₁.regs Br1PerReg.rNumBlk = numBlk) (h1_half : z₁.regs Br1PerReg.rHalf = n / 2)
    (h1_best : z₁.regs Br1PerReg.rBest = best) (h1_k : z₁.regs Br1PerReg.rK = k)
    (h1_p : z₁.regs Br1PerReg.rP = p) (h1_z : z₁.regs Br1PerReg.rZero = 0)
    (h1_o : z₁.regs Br1PerReg.rOne = 1) (hz_read : z₁.mem (arr + k) = zVal)
    (hf0 : Fits w 0) (hf_arr : Fits w (arr + k)) (hf_rem : Fits w (n - p)) :
    ∃ z₂, ExecWithin w br1PerCheckCode z₁ z₂ 8 ∧
      z₂.regs Br1PerReg.rDs = dsBase ∧ z₂.regs Br1PerReg.rOccPos = occPos ∧
      z₂.regs Br1PerReg.rArr = arr ∧ z₂.regs Br1PerReg.rN = n ∧
      z₂.regs Br1PerReg.rNumBlk = numBlk ∧ z₂.regs Br1PerReg.rHalf = n / 2 ∧
      z₂.regs Br1PerReg.rK = k ∧ z₂.regs Br1PerReg.rZero = 0 ∧ z₂.regs Br1PerReg.rOne = 1 ∧
      z₂.regs Br1PerReg.rBest = (if zVal = n - p then p else best) ∧
      z₂.mem = z₁.mem := by
  unfold br1PerCheckCode
  by_cases heq : zVal = n - p <;> refine WP.exists_execWithin ?_
  · wram_exec [h1_arr, h1_k, h1_n, h1_p, hz_read, heq, hf_arr, hf_rem]
    exact ⟨by wram_simp [h1_ds], by wram_simp [h1_occ], by wram_simp [h1_arr], by wram_simp [h1_n],
      by wram_simp [h1_nb], by wram_simp [h1_half], by wram_simp [h1_k], by wram_simp [h1_z],
      by wram_simp [h1_o], by wram_simp [heq], rfl⟩
  · wram_exec [h1_arr, h1_k, h1_n, h1_p, hz_read, heq, hf0, hf_arr, hf_rem]
    exact ⟨by wram_simp [h1_ds], by wram_simp [h1_occ], by wram_simp [h1_arr], by wram_simp [h1_n],
      by wram_simp [h1_nb], by wram_simp [h1_half], by wram_simp [h1_k], by wram_simp [h1_z],
      by wram_simp [h1_o], by wram_simp [heq, h1_best], rfl⟩

/-- `branch1TruncPeriodCode` writes the exact truncated minimum period of `S` at `mem[dsBase + 8]`
in at most `30 * numBlk + 20` Word-RAM instructions, preserving all other memory addresses. -/
theorem branch1TruncPeriodCode_exec {w dsBase occPos arr τ s : ℕ} {S : List ℕ} (x : Data 14)
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length) (hs : s = τ / 3)
    (hbr1 : s < minPeriod (S.take τ))
    (hocc : BlockOccsHolds occPos τ s S x.mem)
    (hoccZ : ∀ L, 1 ≤ L → L + τ ≤ S.length → S.take τ <+: S.drop L →
      x.mem (arr + L / s) = List.lcpLen S (S.drop L))
    (hDs : x.regs Br1PerReg.rDs = dsBase) (hOcc : x.regs Br1PerReg.rOccPos = occPos)
    (hArr : x.regs Br1PerReg.rArr = arr) (hN : x.regs Br1PerReg.rN = S.length)
    (hNB : x.regs Br1PerReg.rNumBlk = (S.length + s - 1) / s)
    (hf_ds : Fits w (dsBase + 12)) (hf_n : Fits w (S.length + 1))
    (hf_occ : Fits w (occPos + (S.length + s - 1) / s))
    (hf_arr : Fits w (arr + (S.length + s - 1) / s)) :
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w branch1TruncPeriodCode x y (30 * numBlk + 20) ∧
      y.mem (dsBase + 8) = (if 2 * minPeriod S ≤ S.length then minPeriod S else S.length) ∧
      (∀ a, a ≠ dsBase + 8 → y.mem a = x.mem a) := by
  set n := S.length
  set numBlk := (n + s - 1) / s
  have hs_pos : 0 < s := by omega
  have hf0 : Fits w 0 := hf_ds.of_le (by omega)
  have hf1 : Fits w 1 := hf_ds.of_le (by omega)
  have hf2 : Fits w 2 := hf_ds.of_le (by omega)
  have hf8 : Fits w 8 := hf_ds.of_le (by omega)
  let I (z : Data 14) : Prop :=
    z.regs Br1PerReg.rDs = dsBase ∧ z.regs Br1PerReg.rOccPos = occPos ∧
    z.regs Br1PerReg.rArr = arr ∧ z.regs Br1PerReg.rN = n ∧
    z.regs Br1PerReg.rNumBlk = numBlk ∧ z.regs Br1PerReg.rHalf = n / 2 ∧
    z.regs Br1PerReg.rZero = 0 ∧ z.regs Br1PerReg.rOne = 1 ∧
    z.regs Br1PerReg.rK ≤ numBlk ∧ z.regs Br1PerReg.rBest ≤ n ∧
    (z.regs Br1PerReg.rBest < n → 0 < z.regs Br1PerReg.rBest ∧
      2 * z.regs Br1PerReg.rBest ≤ n ∧ IsPeriod S (z.regs Br1PerReg.rBest)) ∧
    (∀ q, 1 ≤ q → 2 * q ≤ n → q < z.regs Br1PerReg.rK * s → IsPeriod S q →
      z.regs Br1PerReg.rBest ≤ q) ∧
    z.mem = x.mem
  let Φ (z : Data 14) : ℕ := 30 * (numBlk - z.regs Br1PerReg.rK)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[
      Br1PerReg.rZero ← #0; Br1PerReg.rOne ← #1; Br1PerReg.t0 ← #2;
      Br1PerReg.rHalf ← Br1PerReg.rN / Br1PerReg.t0;
      Br1PerReg.rBest ← Br1PerReg.rN; Br1PerReg.rK ← #0 ]) x x₀ 6 ∧
      I x₀ ∧ x₀.regs Br1PerReg.rK = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hN, hf0, hf1, hf2, hf_n.of_le (by have := Nat.div_le_self n 2; omega : n / 2 ≤ _)]
    exact ⟨⟨by wram_simp [hDs], by wram_simp [hOcc], by wram_simp [hArr], by wram_simp [hN],
      by wram_simp [hNB], by wram_simp, by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _, by wram_simp; exact le_rfl,
      fun h ↦ by wram_simp at h, fun _ _ _ h ↦ by wram_simp at h; omega, rfl⟩, by wram_simp⟩
  obtain ⟨x₀, he_init, hIx₀, hx₀_k⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt Br1PerReg.rK Br1PerReg.rNumBlk).Holds z →
      ∃ z' T, ExecWithin w br1PerBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz_ds, hz_occ, hz_arr, hz_n, hz_nb, hz_half, hz_z, hz_o, hz_kle, hz_ble, hz_valid,
      hz_min, hz_mem⟩ hc
    set k := z.regs Br1PerReg.rK
    set best := z.regs Br1PerReg.rBest
    have hk_lt : k < numBlk := by simpa only [Cond.holds_lt, hz_nb] using hc
    set p := x.mem (occPos + k)
    have hread_p : z.mem (occPos + k) = p := by rw [hz_mem]
    have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
        Br1PerReg.t0 ← Br1PerReg.rOccPos + Br1PerReg.rK; Br1PerReg.rP ← *Br1PerReg.t0 ]) z z₁ 2 ∧
        z₁.regs Br1PerReg.rDs = dsBase ∧ z₁.regs Br1PerReg.rOccPos = occPos ∧
        z₁.regs Br1PerReg.rArr = arr ∧ z₁.regs Br1PerReg.rN = n ∧
        z₁.regs Br1PerReg.rNumBlk = numBlk ∧ z₁.regs Br1PerReg.rHalf = n / 2 ∧
        z₁.regs Br1PerReg.rBest = best ∧ z₁.regs Br1PerReg.rK = k ∧
        z₁.regs Br1PerReg.rP = p ∧ z₁.regs Br1PerReg.rZero = 0 ∧
        z₁.regs Br1PerReg.rOne = 1 ∧ z₁.mem = x.mem := by
      have hk_eq : z.regs Br1PerReg.rK = k := rfl
      refine WP.exists_execWithin ?_
      wram_exec [hz_occ, hk_eq, hread_p, hf_occ.of_le (by omega : occPos + k ≤ _)]
      exact ⟨by wram_simp [hz_ds], by wram_simp [hz_occ], by wram_simp [hz_arr],
        by wram_simp [hz_n], by wram_simp [hz_nb], by wram_simp [hz_half], by wram_simp [best],
        by wram_simp [hk_eq], by wram_simp, by wram_simp [hz_z], by wram_simp [hz_o], hz_mem⟩
    obtain ⟨z₁, he1, h1_ds, h1_occ, h1_arr, h1_n, h1_nb, h1_half, h1_best, h1_k, h1_p, h1_z, h1_o,
      h1_mem⟩ := hs1
    have hmid : ∃ z₂, ExecWithin w
        (.branch (.lt Br1PerReg.rZero Br1PerReg.rP)
          (.branch (.lt Br1PerReg.rHalf Br1PerReg.rP)
            (ram[ Br1PerReg.t0 ← #0 ])
            (.branch (.lt Br1PerReg.rP Br1PerReg.rBest) br1PerCheckCode
              (ram[ Br1PerReg.t0 ← #0 ])))
          (ram[ Br1PerReg.t0 ← #0 ])) z₁ z₂ 20 ∧
        z₂.regs Br1PerReg.rDs = dsBase ∧ z₂.regs Br1PerReg.rOccPos = occPos ∧
        z₂.regs Br1PerReg.rArr = arr ∧ z₂.regs Br1PerReg.rN = n ∧
        z₂.regs Br1PerReg.rNumBlk = numBlk ∧ z₂.regs Br1PerReg.rHalf = n / 2 ∧
        z₂.regs Br1PerReg.rK = k ∧ z₂.regs Br1PerReg.rZero = 0 ∧ z₂.regs Br1PerReg.rOne = 1 ∧
        z₂.regs Br1PerReg.rBest ≤ n ∧
        (z₂.regs Br1PerReg.rBest < n → 0 < z₂.regs Br1PerReg.rBest ∧
          2 * z₂.regs Br1PerReg.rBest ≤ n ∧ IsPeriod S (z₂.regs Br1PerReg.rBest)) ∧
        (∀ q, 1 ≤ q → 2 * q ≤ n → q < (k + 1) * s → IsPeriod S q →
          z₂.regs Br1PerReg.rBest ≤ q) ∧ z₂.mem = x.mem := by
      clear he1
      have hblk_only_p : ∀ q, 1 ≤ q → 2 * q ≤ n → k * s ≤ q → q < (k + 1) * s →
          IsPeriod S q → p = q := by
        intro q hq1 hq2 hq_lo hq_hi hper
        have hlcp := (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
        have hpref : S.take τ <+: S.drop q := by
          have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
          exact List.prefix_iff_eq_take.mpr (by
            rw [hlen]
            exact ((List.le_lcpLen_iff).mp (by omega : τ ≤ List.lcpLen S (S.drop q))).2.2)
        rcases hocc k hk_lt with ⟨_, hno⟩ | ⟨hp1, hp2, hp3, hp4⟩
        · exact absurd hpref (hno q hq_lo hq_hi (by omega))
        · by_contra hne
          have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
          rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have := branch1_block_unique (by omega) hbr1 hp3 (by omega) hp4 hpref hlt'; omega
          · have := branch1_block_unique (by omega) hbr1 (by omega) hp3 hpref hp4 hgt'; omega
      have hnoop : ExecWithin (B := .standard) w (ram[ Br1PerReg.t0 ← #0 ]) z₁
          (z₁.set Br1PerReg.t0 0) 1 := (Exec.const hf0).within
      have hkeep_min : (∀ q, 1 ≤ q → 2 * q ≤ n → k * s ≤ q → q < (k + 1) * s →
            IsPeriod S q → best ≤ q) →
          ∀ q, 1 ≤ q → 2 * q ≤ n → q < (k + 1) * s → IsPeriod S q → best ≤ q := by
        intro hblk q hq1 hq2 hq_hi hper
        by_cases hqk : q < k * s
        · exact hz_min q hq1 hq2 hqk hper
        · exact hblk q hq1 hq2 (by omega) hq_hi hper
      by_cases hp0 : 0 < p
      · have hc1 : (Cond.lt Br1PerReg.rZero Br1PerReg.rP).Holds z₁ := by
          simp only [Cond.holds_lt, h1_z, h1_p]; exact hp0
        by_cases hph : n / 2 < p
        · have hc2 : (Cond.lt Br1PerReg.rHalf Br1PerReg.rP).Holds z₁ := by
            simp only [Cond.holds_lt, h1_half, h1_p]; exact hph
          refine ⟨z₁.set Br1PerReg.t0 0,
            (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 hnoop)).mono (by omega),
            by simp +decide [h1_ds], by simp +decide [h1_occ], by simp +decide [h1_arr],
            by simp +decide [h1_n], by simp +decide [h1_nb], by simp +decide [h1_half],
            by simp +decide [h1_k], by simp +decide [h1_z], by simp +decide [h1_o],
            by simp +decide [h1_best, hz_ble], by simpa +decide [h1_best] using hz_valid,
            by
              simp only [Data.set_regs,
                Function.update_of_ne (by decide : Br1PerReg.rBest ≠ Br1PerReg.t0), h1_best]
              exact hkeep_min fun q hq1 hq2 hq_lo hq_hi hper ↦ by
                have := hblk_only_p q hq1 hq2 hq_lo hq_hi hper; omega,
            by simp [h1_mem]⟩
        · have hnc2 : ¬ (Cond.lt Br1PerReg.rHalf Br1PerReg.rP).Holds z₁ := by
            simp only [Cond.holds_lt, h1_half, h1_p]; exact hph
          by_cases hpb : p < best
          · have hc3 : (Cond.lt Br1PerReg.rP Br1PerReg.rBest).Holds z₁ := by
              simp only [Cond.holds_lt, h1_p, h1_best]; exact hpb
            have hocc_k : k * s ≤ p ∧ p < (k + 1) * s ∧ p + τ ≤ n ∧ S.take τ <+: S.drop p := by
              rcases hocc k hk_lt with ⟨hpn, _⟩ | hok
              · exfalso; omega
              · exact hok
            have hp_div : p / s = k := by
              have h1 := Nat.div_le_div_right (c := s) hocc_k.1
              rw [Nat.mul_div_cancel k hs_pos] at h1
              have h2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hocc_k.2.1
              omega
            have hz_read : z₁.mem (arr + k) = List.lcpLen S (S.drop p) := by
              rw [h1_mem, ← hp_div]; exact hoccZ p (by omega) hocc_k.2.2.1 hocc_k.2.2.2
            obtain ⟨z₂, heChk, h2_ds, h2_occ, h2_arr, h2_n, h2_nb, h2_half, h2_k, h2_z, h2_o,
              h2_best, h2_mem⟩ :=
              br1PerCheckCode_exec z₁ h1_ds h1_occ h1_arr h1_n h1_nb h1_half h1_best h1_k h1_p
                h1_z h1_o hz_read hf0 (hf_arr.of_le (by omega)) (hf_n.of_le (by omega))
            refine ⟨z₂,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hnc2
                (ExecWithin.branch_pos hc3 heChk))).mono (by omega),
              h2_ds, h2_occ, h2_arr, h2_n, h2_nb, h2_half, h2_k, h2_z, h2_o, ?_, ?_, ?_,
              h2_mem.trans h1_mem⟩
            · rw [h2_best]; split_ifs <;> omega
            · rw [h2_best]; split_ifs with hlcp_eq
              · intro _
                exact ⟨hp0, by omega, (isPeriod_iff_lcpLen_eq_sub (by omega)).mpr hlcp_eq⟩
              · exact hz_valid
            · rw [h2_best]; split_ifs with hlcp_eq
              · intro q hq1 hq2 hq_hi hper
                by_cases hqk : q < k * s
                · have := hz_min q hq1 hq2 hqk hper; omega
                · have := hblk_only_p q hq1 hq2 (by omega) hq_hi hper; omega
              · exact hkeep_min fun q hq1 hq2 hq_lo hq_hi hper ↦ by
                  have hpq := hblk_only_p q hq1 hq2 hq_lo hq_hi hper
                  subst hpq
                  exact absurd ((isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper) hlcp_eq
          · have hnc3 : ¬ (Cond.lt Br1PerReg.rP Br1PerReg.rBest).Holds z₁ := by
              simp only [Cond.holds_lt, h1_p, h1_best]; exact hpb
            refine ⟨z₁.set Br1PerReg.t0 0,
              (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hnc2
                (ExecWithin.branch_neg hnc3 hnoop))).mono (by omega),
              by simp +decide [h1_ds], by simp +decide [h1_occ], by simp +decide [h1_arr],
              by simp +decide [h1_n], by simp +decide [h1_nb], by simp +decide [h1_half],
              by simp +decide [h1_k], by simp +decide [h1_z], by simp +decide [h1_o],
              by simp +decide [h1_best, hz_ble], by simpa +decide [h1_best] using hz_valid,
              by
                simp only [Data.set_regs,
                  Function.update_of_ne (by decide : Br1PerReg.rBest ≠ Br1PerReg.t0), h1_best]
                exact hkeep_min fun q hq1 hq2 hq_lo hq_hi hper ↦ by
                  have := hblk_only_p q hq1 hq2 hq_lo hq_hi hper; omega,
              by simp [h1_mem]⟩
      · have hnc1 : ¬ (Cond.lt Br1PerReg.rZero Br1PerReg.rP).Holds z₁ := by
          simp only [Cond.holds_lt, h1_z, h1_p]; exact hp0
        refine ⟨z₁.set Br1PerReg.t0 0, (ExecWithin.branch_neg hnc1 hnoop).mono (by omega),
          by simp +decide [h1_ds], by simp +decide [h1_occ], by simp +decide [h1_arr],
          by simp +decide [h1_n], by simp +decide [h1_nb], by simp +decide [h1_half],
          by simp +decide [h1_k], by simp +decide [h1_z], by simp +decide [h1_o],
          by simp +decide [h1_best, hz_ble], by simpa +decide [h1_best] using hz_valid,
          by
            simp only [Data.set_regs,
              Function.update_of_ne (by decide : Br1PerReg.rBest ≠ Br1PerReg.t0), h1_best]
            exact hkeep_min fun q hq1 hq2 hq_lo hq_hi hper ↦ by
              have := hblk_only_p q hq1 hq2 hq_lo hq_hi hper; omega,
          by simp [h1_mem]⟩
    obtain ⟨z₂, he_mid, h2_ds, h2_occ, h2_arr, h2_n, h2_nb, h2_half, h2_k, h2_z, h2_o,
      h2_ble, h2_valid, h2_min, h2_mem⟩ := hmid
    have hs3 : ∃ z', ExecWithin (B := .standard) w
        (ram[ Br1PerReg.rK ← Br1PerReg.rK + Br1PerReg.rOne ]) z₂ z' 1 ∧
        I z' ∧ z'.regs Br1PerReg.rK = k + 1 := by
      clear he1 he_mid
      refine WP.exists_execWithin ?_
      wram_exec [h2_k, h2_o, hf_arr.of_le (by omega : k + 1 ≤ _)]
      exact ⟨⟨by wram_simp [h2_ds], by wram_simp [h2_occ], by wram_simp [h2_arr],
        by wram_simp [h2_n], by wram_simp [h2_nb], by wram_simp [h2_half], by wram_simp [h2_z],
        by wram_simp [h2_o], by wram_simp; omega, by wram_simp [h2_ble],
        by wram_simp; exact h2_valid, by wram_simp; exact h2_min, h2_mem⟩, by wram_simp⟩
    obtain ⟨z', he3, hIz', hz'k⟩ := hs3
    have hzk : z.regs Br1PerReg.rK = k := rfl
    exact ⟨z', 25, (he1.seq (he_mid.seq he3)).mono (by omega), hIz',
      by dsimp only [Φ]; rw [hz'k, hzk]; omega⟩
  obtain ⟨zEnd, hloop, ⟨he_ds, _, _, _, he_nb, _, _, _, he_kle, he_ble, he_valid, he_min, he_mem⟩,
    hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hkeq : zEnd.regs Br1PerReg.rK = numBlk := by
    simp only [Cond.holds_lt, he_nb, not_lt] at hstop; omega
  have hbound : n ≤ numBlk * s := by
    have hdiv : s * numBlk + (n + s - 1) % s = n + s - 1 := Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs_pos
    have hcomm : s * numBlk = numBlk * s := Nat.mul_comm s numBlk
    omega
  set best := zEnd.regs Br1PerReg.rBest
  have hbest_eq : best = if 2 * minPeriod S ≤ n then minPeriod S else n := by
    split_ifs with hmp
    · have hmp_pos : 1 ≤ minPeriod S := minPeriod_pos (by omega)
      have hmp_per : IsPeriod S (minPeriod S) := isPeriod_minPeriod (by omega)
      have hle : best ≤ minPeriod S :=
        he_min (minPeriod S) hmp_pos hmp (by rw [hkeq]; omega) hmp_per
      have hlt : best < n := by omega
      obtain ⟨hb_pos, _, hb_per⟩ := he_valid hlt
      have hge : minPeriod S ≤ best := minPeriod_le_of_isPeriod hb_pos hb_per
      omega
    · by_contra hne
      obtain ⟨hb_pos, hb2, hb_per⟩ := he_valid (by omega)
      have hge : minPeriod S ≤ best := minPeriod_le_of_isPeriod hb_pos hb_per
      omega
  have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
      Br1PerReg.t0 ← #8; Br1PerReg.t0 ← Br1PerReg.rDs + Br1PerReg.t0;
      *Br1PerReg.t0 ← Br1PerReg.rBest ]) zEnd y 3 ∧
      y.mem (dsBase + 8) = best ∧ ∀ a, a ≠ dsBase + 8 → y.mem a = x.mem a := by
    clear he_init hloop
    have hbest_r : zEnd.regs Br1PerReg.rBest = best := rfl
    refine WP.exists_execWithin ?_
    wram_exec [he_ds, hbest_r, hf8, hf_ds.of_le (by omega : dsBase + 8 ≤ _)]
    exact ⟨by wram_simp, fun a ha ↦ by wram_simp [Function.update_of_ne ha, he_mem]⟩
  obtain ⟨y, he_fin, hy_val, hy_fr⟩ := hfin
  have hΦ0 : Φ x₀ = 30 * numBlk := by dsimp only [Φ]; rw [hx₀_k]; omega
  exact ⟨y, (he_init.seq (hloop.seq he_fin)).mono (by omega), hy_val.trans hbest_eq, hy_fr⟩

end Papers.arxiv_2411_03784
