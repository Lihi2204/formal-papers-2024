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

public import Papers.arxiv_2411_03784.WordRAM.PackedZBr2Breaks

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Packed Z-Structure Construction: Branch 2 Mode 2 Sparse Z-Box (`br2SpecialZCode`)

This module proves pure Branch 2 Mode 2 period classification lemmas and implements/verifies
`br2SpecialZCode`, which populates `specialZ[0..numBlk)` at `ptrArr + numBlk` via an `O(n / τ)`-time
sparse Z-box loop, completing `PackedZRepPrefix` up to `|S|`.

## Main definitions

* `Papers.arxiv_2411_03784.Br2ZReg`, `Papers.arxiv_2411_03784.br2SpecialZCode`:
  `O(n / τ)`-time sparse Z-box evaluator for Branch 2 Mode 2.

## Main results

* `Papers.arxiv_2411_03784.branch2_mode2_case1_ge_lastBreak`,
  `Papers.arxiv_2411_03784.branch2_mode2_case1_isPeriod`: Case (i) period classification.
* `Papers.arxiv_2411_03784.br2SpecialZCode_exec`: proves `PackedZRepPrefix` completion up to
  `|S|` in `≤ 520 * numBlk + 120 * (|S| / τ) + 40` steps.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Pure Branch 2 Mode 2 period classification lemmas -/

/-- If `q = minPeriod (S.take τ) ≤ τ / 3`, `m₀ = maxPeriodPrefixLen S q < |S|`, `1 ≤ p ≤ |S| / 2`,
`IsPeriod S p`, and `|S| - m₀ < p`, then `lastBreakFn S q + 1 ≤ p`. -/
theorem branch2_mode2_case1_ge_lastBreak {α : Type*} [DecidableEq α] {S : List α} {τ p : ℕ}
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hp1 : 1 ≤ p) (hp2 : 2 * p ≤ S.length) (hper : IsPeriod S p)
    (hgt : S.length - maxPeriodPrefixLen S (minPeriod (S.take τ)) < p) :
    lastBreakFn S (minPeriod (S.take τ)) + 1 ≤ p := by
  set q := minPeriod (S.take τ)
  set s := τ / 3
  set m₀ := maxPeriodPrefixLen S q
  have hq_pos : 0 < q := minPeriod_pos (by simp only [List.length_take]; omega)
  have hs_pos : 0 < s := by omega
  have hlcp := (isPeriod_iff_lcpLen_eq_sub (by omega)).mp hper
  have hpref : S.take τ <+: S.drop p := by
    have hlen : (S.take τ).length = τ := List.length_take_of_le (by omega)
    exact List.prefix_iff_eq_take.mpr (by
      rw [hlen]; exact ((List.le_lcpLen_iff).mp (by omega : τ ≤ List.lcpLen S (S.drop p))).2.2)
  have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt (L := p) (by omega) hpref
  have hbL_le : nextBreakFn S q s (p / s) + q ≤ S.length := hb2.2.1
  have hlt_m0 : nextBreakFn S q s (p / s) + q - p < m₀ := by omega
  have hlcp_eq : List.lcpLen S (S.drop p) = nextBreakFn S q s (p / s) + q - p := hb2.2.2.1 hlt_m0
  have hnb_end : nextBreakFn S q s (p / s) = S.length - q := by omega
  have hlast := lastBreakFn_spec (q := q) (by omega) hm0_lt
  have hdiv_p : p / s * s + p % s = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p s
  have hmod_p : p % s < s := Nat.mod_lt p hs_pos
  have hblk_exp : (p / s + 1) * s = p / s * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have hno_local : ∀ x, p ≤ x → x < p + τ - q → ¬ IsBreak S q x := by
    intro x hx1 hx2 ⟨hxq, hne⟩
    have hq_per : IsPeriod (S.take τ) q :=
      isPeriod_minPeriod (by simp only [List.length_take]; omega)
    have hocc : IsOccurrence (S.take τ) S p := by
      rw [isOccurrence_iff]; simp only [List.length_take]; exact ⟨by omega, hpref⟩
    have hm1 := (isOccurrence_iff_getElem.mp hocc).2 (x - p)
      (by simp only [List.length_take]; omega)
    have hm2 := (isOccurrence_iff_getElem.mp hocc).2 (x - p + q)
      (by simp only [List.length_take]; omega)
    have hpq := hq_per (x - p) (by simp only [List.length_take]; omega)
    simp only [List.getElem_take] at hm1 hm2 hpq
    have hx_eq : S[x]'(by omega) = S[p + (x - p)]'(by omega) := by congr 1; omega
    have hxq_eq : S[x + q]'hxq = S[p + (x - p + q)]'(by omega) := by congr 1; omega
    rw [hx_eq, hxq_eq, hm1, hpq, ← hm2] at hne; exact hne rfl
  have hsp := firstBreakFrom_spec S q ((p / s + 1) * s) (by omega)
  change firstBreakFrom S q ((p / s + 1) * s) = S.length - q at hnb_end
  by_contra hlt'
  have hge_p : p ≤ lastBreakFn S q := by omega
  by_cases h1 : lastBreakFn S q < (p / s + 1) * s
  · exact hno_local _ hge_p (by omega) hlast.2.1
  · exact hsp.2.2.1 _ (Nat.le_of_not_lt h1) (by rw [hnb_end]; exact hlast.1) hlast.2.1

/-- If `q = minPeriod (S.take τ) ≤ τ / 3`, `m₀ = maxPeriodPrefixLen S q < |S|`,
`max (lastBreakFn S q + 1) (|S| - m₀ + 1) ≤ p ≤ |S| / 2`, and `S.take τ <+: S.drop p`,
then `IsPeriod S p`. -/
theorem branch2_mode2_case1_isPeriod {α : Type*} [DecidableEq α] {S : List α} {τ p : ℕ}
    (hτ : 3 ≤ τ) (h2τ : 2 * τ ≤ S.length)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hp_lb : lastBreakFn S (minPeriod (S.take τ)) + 1 ≤ p)
    (hp_m0 : S.length - maxPeriodPrefixLen S (minPeriod (S.take τ)) + 1 ≤ p)
    (hp_half : 2 * p ≤ S.length) (hpref : S.take τ <+: S.drop p) :
    IsPeriod S p := by
  set q := minPeriod (S.take τ)
  set s := τ / 3
  set m₀ := maxPeriodPrefixLen S q
  have hq_pos : 0 < q := minPeriod_pos (by simp only [List.length_take]; omega)
  have hs_pos : 0 < s := by omega
  have hlast := lastBreakFn_spec (q := q) (by omega) hm0_lt
  have hdiv_p : p / s * s + p % s = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p s
  have hmod_p : p % s < s := Nat.mod_lt p hs_pos
  have hblk_exp : (p / s + 1) * s = p / s * s + s := by rw [Nat.add_mul, Nat.one_mul]
  have hsp := firstBreakFrom_spec S q ((p / s + 1) * s) (by omega)
  have hnb_end : nextBreakFn S q s (p / s) = S.length - q := by
    change firstBreakFrom S q ((p / s + 1) * s) = S.length - q
    by_contra hne
    have hlt' : firstBreakFrom S q ((p / s + 1) * s) < S.length - q := by have := hsp.2.1; omega
    exact hlast.2.2 _ (by have := hsp.1; omega) (hsp.2.2.2 hlt')
  have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt (L := p) (by omega) hpref
  have hlt_m0 : nextBreakFn S q s (p / s) + q - p < m₀ := by omega
  have hlcp : List.lcpLen S (S.drop p) = nextBreakFn S q s (p / s) + q - p := hb2.2.2.1 hlt_m0
  rw [hnb_end] at hlcp
  exact (isPeriod_iff_lcpLen_eq_sub (by omega)).mpr (by omega)

/-! ## Step 2: `O(n / τ)` Branch 2 Mode 2 sparse Z-box loop (`br2SpecialZCode`) -/

namespace Br2ZReg

/-- Input: base address `dsBase` of the `PackedZRep` header (fields `0..7, 9..11` initialized). -/
abbrev rDs : Fin 36 := 0
/-- Input: string length `n = |S|`. -/
abbrev rN : Fin 36 := 1
/-- Input: chunk length `τ ≥ 3`. -/
abbrev rTau : Fin 36 := 2
/-- Input: base of `nextBreak[0..numBlk)` + `specialZ[0..numBlk)` (`mem[dsBase + 11]`). -/
abbrev rArr : Fin 36 := 3
private abbrev rS : Fin 36 := 4
private abbrev rNumBlk : Fin 36 := 5
private abbrev rQ : Fin 36 := 6
private abbrev rM0 : Fin 36 := 7
private abbrev rK : Fin 36 := 8
private abbrev rL : Fin 36 := 9
private abbrev rR : Fin 36 := 10
private abbrev rPos : Fin 36 := 11
private abbrev c0 : Fin 36 := 12
private abbrev c1 : Fin 36 := 13
private abbrev c2 : Fin 36 := 14
private abbrev c3 : Fin 36 := 15
private abbrev c4 : Fin 36 := 16
private abbrev c5 : Fin 36 := 17
private abbrev c6 : Fin 36 := 18
private abbrev c7 : Fin 36 := 19
private abbrev c8 : Fin 36 := 20
private abbrev c9 : Fin 36 := 21

end Br2ZReg

private def br2ZSubMap (r : Fin 24) : Fin 36 := ⟨r.val + 12, by omega⟩
private def br2ZExtMap (r : Fin 14) : Fin 36 := ⟨r.val + 12, by omega⟩

private theorem br2ZSubMap_inj : Function.Injective br2ZSubMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br2ZSubMap] at this; omega)

private theorem br2ZExtMap_inj : Function.Injective br2ZExtMap := fun _ _ h ↦
  Fin.ext (by have := congrArg Fin.val h; dsimp only [br2ZExtMap] at this; omega)

private theorem br2ZSubMap_ne_low (r : Fin 36) (hr : r.val < 12) :
    ∀ j : Fin 24, br2ZSubMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br2ZSubMap] at this; omega

private theorem br2ZExtMap_ne_low (r : Fin 36) (hr : r.val < 12) :
    ∀ j : Fin 14, br2ZExtMap j ≠ r := by
  intro j h; have := congrArg Fin.val h; dsimp only [br2ZExtMap] at this; omega

/-- Checks whether `rPos` (with `rPos + τ ≤ n`) matches `P₀ = mem[dsBase + 4]`; sets `c7 = 1` if
so and `c7 = 0` otherwise. -/
private def br2ZMatchP0 : Code .standard 36 :=
  open Br2ZReg in
  .seq (ram[ c9 ← #9; c9 ← rDs + c9; c0 ← *c9; c1 ← #1; c2 ← rN + rTau; c2 ← c2 - c1 ])
    (.seq (ram[ c1 ← c2 / rTau; c2 ← rTau; c9 ← #1; c9 ← rDs + c9; c3 ← *c9;
                c4 ← rPos; c5 ← rTau ])
      (.seq (extractPackedCode.rename br2ZExtMap)
        (ram[ c9 ← #4; c9 ← rDs + c9; c0 ← *c9;
              if c6 = c0 then [ c7 ← #1 ] else [ c7 ← #0 ] ])))

/-- Tests if block `rK` has a valid special position `pos = nextBreak[k] + q - m₀`: sets
`rPos = pos` and `c7 = 1` iff `m₀ ≤ bL`, `1 ≤ pos`, `pos / s = k`, `pos + τ ≤ n`, and
`S.take τ <+: S.drop pos`; otherwise sets `c7 = 0`. -/
private def br2ZCandCheck : Code .standard 36 :=
  open Br2ZReg in
  .seq (ram[ c7 ← #0; c0 ← rArr + rK; c0 ← *c0; c0 ← c0 + rQ ])
    (.branch (.lt c0 rM0)
      (ram[ c7 ← #0 ])
      (.seq (ram[ rPos ← c0 - rM0; c1 ← #0 ])
        (.branch (.lt c1 rPos)
          (.seq (ram[ c1 ← rPos / rS ])
            (.branch (.eq c1 rK)
              (.seq (ram[ c1 ← rPos + rTau ])
                (.branch (.lt rN c1) (ram[ c7 ← #0 ]) br2ZMatchP0))
              (ram[ c7 ← #0 ])))
          (ram[ c7 ← #0 ]))))

private def br2ZExtendAndStore : Code .standard 36 :=
  open Br2ZReg in
  .seq (ram[ c9 ← #9; c9 ← rDs + c9; c0 ← *c9; c1 ← #1; c2 ← rN + rTau; c2 ← c2 - c1 ])
    (.seq (ram[ c1 ← c2 / rTau; c9 ← #1; c9 ← rDs + c9; c2 ← *c9; c3 ← rTau; c4 ← rN ])
      (.seq (ram[ c9 ← #10; c9 ← rDs + c9; c5 ← *c9; c6 ← #0; c7 ← rPos ])
        (.seq (extendLcpCode.rename br2ZSubMap)
          (ram[ rL ← rPos; rR ← rPos + c8; c9 ← rArr + rNumBlk; c9 ← c9 + rK; *c9 ← c8 ]))))

private def br2ZBoxStep : Code .standard 36 :=
  open Br2ZReg in
  .seq (ram[ c0 ← rDs; c1 ← rPos - rL ])
    (.seq (queryPackedZCode.rename br2ZSubMap)
      (.seq (ram[ c3 ← rR - rPos ])
        (.branch (.lt c2 c3)
          (ram[ c9 ← rArr + rNumBlk; c9 ← c9 + rK; *c9 ← c2 ])
          (.seq (ram[ c8 ← c3; if c8 < rM0 then [ c8 ← rM0 ] else [ c9 ← #0 ] ])
            br2ZExtendAndStore))))

private def br2ZBody : Code .standard 36 :=
  open Br2ZReg in
  .seq br2ZCandCheck
    (.seq (ram[ c0 ← #0 ])
      (.seq (.branch (.lt c0 c7)
          (.branch (.lt rPos rR) br2ZBoxStep (.seq (ram[ c8 ← rM0 ]) br2ZExtendAndStore))
          (ram[ c0 ← #0 ]))
        (ram[ c0 ← #1; rK ← rK + c0 ])))

/-- Populates `specialZ[0..numBlk)` at `rArr + numBlk` in `O(n / τ)` Word-RAM time for Branch 2
Mode 2 (`q ≤ τ / 3`, `m₀ < n`). -/
def br2SpecialZCode : Code .standard 36 :=
  open Br2ZReg in
  .seq (ram[ c0 ← #3; c0 ← rDs + c0; rS ← *c0; c0 ← #1;
             rNumBlk ← rN + rS; rNumBlk ← rNumBlk - c0; rNumBlk ← rNumBlk / rS ])
    (.seq (ram[ c0 ← #6; c0 ← rDs + c0; rQ ← *c0; c0 ← #7; c0 ← rDs + c0; rM0 ← *c0;
                rK ← #0; rL ← #0; rR ← #0 ])
      (.loop (.lt rK rNumBlk) br2ZBody))

private theorem br2ZMatchP0_exec {w dsBase b τ pos : ℕ} {S : List ℕ} (z : Data 36)
    (hrep : PackedZRepPrefix dsBase b τ 0 S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2ZReg.rDs = dsBase) (hN : z.regs Br2ZReg.rN = S.length)
    (hT : z.regs Br2ZReg.rTau = τ) (hPos : z.regs Br2ZReg.rPos = pos)
    (hpos_τ : pos + τ ≤ S.length) :
    ∃ z', ExecWithin w br2ZMatchP0 z z' 65 ∧
      (∀ r : Fin 36, r.val < 12 → z'.regs r = z.regs r) ∧
      z'.regs Br2ZReg.c7 = (if S.take τ <+: S.drop pos then 1 else 0) ∧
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
      Br2ZReg.c9 ← #9; Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c0 ← *Br2ZReg.c9;
      Br2ZReg.c1 ← #1; Br2ZReg.c2 ← Br2ZReg.rN + Br2ZReg.rTau;
      Br2ZReg.c2 ← Br2ZReg.c2 - Br2ZReg.c1 ]) z z₁ 6 ∧
      (∀ r : Fin 36, r.val < 12 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2ZReg.c0 = ptrA ∧ z₁.regs Br2ZReg.c2 = n + τ - 1 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hT, hf1, hf9, hfit.fit_ds.of_le (by omega : dsBase + 9 ≤ _),
      hfit.fit_n.of_le (by omega : n + τ ≤ _), hfit.fit_n.of_le (by omega : n + τ - 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrA], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c2, h1_mem⟩ := hp1
  have hp2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c1 ← Br2ZReg.c2 / Br2ZReg.rTau; Br2ZReg.c2 ← Br2ZReg.rTau;
      Br2ZReg.c9 ← #1; Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c3 ← *Br2ZReg.c9;
      Br2ZReg.c4 ← Br2ZReg.rPos; Br2ZReg.c5 ← Br2ZReg.rTau ]) z₁ z₂ 7 ∧
      (∀ r : Fin 36, r.val < 12 → z₂.regs r = z.regs r) ∧
      z₂.regs Br2ZReg.c0 = ptrA ∧ z₂.regs Br2ZReg.c1 = numW ∧
      z₂.regs Br2ZReg.c2 = τ ∧ z₂.regs Br2ZReg.c3 = b ∧
      z₂.regs Br2ZReg.c4 = pos ∧ z₂.regs Br2ZReg.c5 = τ ∧ z₂.mem = z.mem := by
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
    ExecWithin.rename_post br2ZExtMap_inj
      (extractPackedCode_exec (w := w) (b := b) (K := τ) (m := τ) (S := S)
        (z₂.comap br2ZExtMap) (by omega) hb (le_of_lt hτb_lt_w) le_rfl hS
        (by change z₂.regs Br2ZReg.c1 = numW; exact h2_c1)
        (by change z₂.regs Br2ZReg.c2 = τ; exact h2_c2)
        (by change z₂.regs Br2ZReg.c3 = b; exact h2_c3)
        (by change z₂.regs Br2ZReg.c5 = τ; exact h2_c5)
        (by change Block.HoldsList (z₂.regs Br2ZReg.c0) _ z₂.mem; rwa [h2_c0, h2_mem])
        (by change Fits w (z₂.regs Br2ZReg.c0 + numW); rw [h2_c0]; exact hfit.fit_A)
        (by change Fits w (z₂.regs Br2ZReg.c4 + 1); rw [h2_c4]; exact hfit.fit_n.of_le (by omega)))
  change z₃.regs Br2ZReg.c6 = packChunk b S (z₂.regs Br2ZReg.c4) τ at h3_c6
  rw [h2_c4] at h3_c6
  have h3_low : ∀ r : Fin 36, r.val < 12 → z₃.regs r = z.regs r := fun r hr ↦
    (h3_rfr r (br2ZExtMap_ne_low r hr)).trans (h2_fr r hr)
  have h3_mem' : z₃.mem = z.mem := h3_mem.trans h2_mem
  have hiff := packChunk_eq_pattern_iff hS hpos_τ
  have hp4 : ∃ z', ExecWithin (B := .standard) w (ram[
      Br2ZReg.c9 ← #4; Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c0 ← *Br2ZReg.c9;
      if Br2ZReg.c6 = Br2ZReg.c0 then [ Br2ZReg.c7 ← #1 ] else [ Br2ZReg.c7 ← #0 ] ]) z₃ z' 7 ∧
      (∀ r : Fin 36, r.val < 12 → z'.regs r = z.regs r) ∧
      z'.regs Br2ZReg.c7 = (if S.take τ <+: S.drop pos then 1 else 0) ∧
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

private theorem br2ZCandCheck_exec {w dsBase b τ k : ℕ} {S : List ℕ} (z : Data 36)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep : PackedZRepPrefix dsBase b τ 0 S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2ZReg.rDs = dsBase) (hN : z.regs Br2ZReg.rN = S.length)
    (hT : z.regs Br2ZReg.rTau = τ) (hArr : z.regs Br2ZReg.rArr = z.mem (dsBase + 11))
    (hS_r : z.regs Br2ZReg.rS = τ / 3)
    (_hNB : z.regs Br2ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hQ_r : z.regs Br2ZReg.rQ = minPeriod (S.take τ))
    (hM0_r : z.regs Br2ZReg.rM0 = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hK_r : z.regs Br2ZReg.rK = k) (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3)) :
    let q := minPeriod (S.take τ)
    let s := τ / 3
    let m₀ := maxPeriodPrefixLen S q
    let bL := nextBreakFn S q s k + q
    let valid := m₀ ≤ bL ∧ 1 ≤ bL - m₀ ∧ (bL - m₀) / s = k ∧ bL - m₀ + τ ≤ S.length ∧
      S.take τ <+: S.drop (bL - m₀)
    ∃ z', ExecWithin w br2ZCandCheck z z' 90 ∧
      (∀ r : Fin 36, r.val < 11 → z'.regs r = z.regs r) ∧
      (valid → z'.regs Br2ZReg.c7 = 1 ∧ z'.regs Br2ZReg.rPos = bL - m₀) ∧
      (¬ valid → z'.regs Br2ZReg.c7 = 0) ∧
      z'.mem = z.mem := by
  set n := S.length
  set q := minPeriod (S.take τ)
  set s := τ / 3
  set m₀ := maxPeriodPrefixLen S q
  set ptrArr := z.mem (dsBase + 11)
  set nb := nextBreakFn S q s k
  set bL := nb + q
  have hrep0 := hrep
  obtain ⟨hτ, h2τ, hb, hS, _, _, _, _, _, _, _, _, _, _, _, hmode2⟩ := hrep0
  have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
    simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
  have hnb_read : z.mem (ptrArr + k) = nb := (hmode2 hmode_eq).1 k hk_lt
  have hnb_le : nb ≤ n - q := by
    change firstBreakFrom S q ((k + 1) * s) ≤ n - q
    by_cases h1 : (k + 1) * s ≤ n - q
    · exact (firstBreakFrom_spec S q _ h1).2.1
    · rw [firstBreakFrom_eq_of_ge (by omega)]
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hfit_arr' : Fits w (ptrArr + 2 * ((n + s - 1) / s)) := hfit.fit_arr
  have hs1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c7 ← #0; Br2ZReg.c0 ← Br2ZReg.rArr + Br2ZReg.rK;
      Br2ZReg.c0 ← *Br2ZReg.c0; Br2ZReg.c0 ← Br2ZReg.c0 + Br2ZReg.rQ ]) z z₁ 4 ∧
      (∀ r : Fin 36, r.val < 12 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2ZReg.c0 = bL ∧ z₁.regs Br2ZReg.c7 = 0 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hArr, hK_r, hQ_r, hnb_read, hf0,
      hfit_arr'.of_le (by omega : ptrArr + k ≤ _), hfit.fit_n.of_le (by omega : nb + q ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [bL], by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c7, h1_mem⟩ := hs1
  have h1_m0 : z₁.regs Br2ZReg.rM0 = m₀ := (h1_fr _ (by decide)).trans hM0_r
  by_cases hbm : bL < m₀
  · have hc1 : (Cond.lt Br2ZReg.c0 Br2ZReg.rM0).Holds z₁ := by
      simp only [Cond.holds_lt, h1_c0, h1_m0]; exact hbm
    have hset0 : ExecWithin (B := .standard) w (ram[ Br2ZReg.c7 ← #0 ]) z₁
        (z₁.set Br2ZReg.c7 0) 1 := (Exec.const hf0).within
    refine ⟨z₁.set Br2ZReg.c7 0, (he1.seq (ExecWithin.branch_pos hc1 hset0)).mono (by omega),
      fun r hr ↦ by
        rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
        exact h1_fr r (by omega),
      fun hv ↦ by omega, fun _ ↦ by simp, h1_mem⟩
  · have hnc1 : ¬ (Cond.lt Br2ZReg.c0 Br2ZReg.rM0).Holds z₁ := by
      simp only [Cond.holds_lt, h1_c0, h1_m0]; exact hbm
    set pos := bL - m₀
    have hs2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
        Br2ZReg.rPos ← Br2ZReg.c0 - Br2ZReg.rM0; Br2ZReg.c1 ← #0 ]) z₁ z₂ 2 ∧
        (∀ r : Fin 36, r.val < 11 → z₂.regs r = z.regs r) ∧
        z₂.regs Br2ZReg.rPos = pos ∧ z₂.regs Br2ZReg.c1 = 0 ∧ z₂.mem = z.mem := by
      clear he1
      refine WP.exists_execWithin ?_
      wram_exec [h1_c0, h1_m0, hf0, hfit.fit_n.of_le (by omega : bL - m₀ ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [pos], by wram_simp, h1_mem⟩
      have h := h1_fr r (by omega)
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    obtain ⟨z₂, he2, h2_fr, h2_pos, h2_c1, h2_mem⟩ := hs2
    by_cases hpos0 : 0 < pos
    · have hc2 : (Cond.lt Br2ZReg.c1 Br2ZReg.rPos).Holds z₂ := by
        simp only [Cond.holds_lt, h2_c1, h2_pos]; exact hpos0
      have hs3 : ∃ z₃, ExecWithin (B := .standard) w
          (ram[ Br2ZReg.c1 ← Br2ZReg.rPos / Br2ZReg.rS ]) z₂ z₃ 1 ∧
          (∀ r : Fin 36, r.val < 11 → z₃.regs r = z.regs r) ∧
          z₃.regs Br2ZReg.rPos = pos ∧ z₃.regs Br2ZReg.c1 = pos / s ∧ z₃.mem = z.mem := by
        clear he1 he2
        have h2_s := (h2_fr _ (by decide)).trans hS_r
        refine WP.exists_execWithin ?_
        wram_exec [h2_pos, h2_s,
          hfit.fit_n.of_le (by have := Nat.div_le_self pos s; omega : pos / s ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp [h2_pos], by wram_simp, h2_mem⟩
        have h := h2_fr r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨z₃, he3, h3_fr, h3_pos, h3_c1, h3_mem⟩ := hs3
      have h3_k := (h3_fr _ (by decide)).trans hK_r
      by_cases hdivk : pos / s = k
      · have hc3 : (Cond.eq Br2ZReg.c1 Br2ZReg.rK).Holds z₃ := by
          simp only [Cond.holds_eq, h3_c1, h3_k, hdivk]
        have hs4 : ∃ z₄, ExecWithin (B := .standard) w
            (ram[ Br2ZReg.c1 ← Br2ZReg.rPos + Br2ZReg.rTau ]) z₃ z₄ 1 ∧
            (∀ r : Fin 36, r.val < 11 → z₄.regs r = z.regs r) ∧
            z₄.regs Br2ZReg.rPos = pos ∧ z₄.regs Br2ZReg.c1 = pos + τ ∧ z₄.mem = z.mem := by
          clear he1 he2 he3
          have h3_t := (h3_fr _ (by decide)).trans hT
          refine WP.exists_execWithin ?_
          wram_exec [h3_pos, h3_t, hfit.fit_n.of_le (by omega : pos + τ ≤ _)]
          refine ⟨fun r hr ↦ ?_, by wram_simp [h3_pos], by wram_simp, h3_mem⟩
          have h := h3_fr r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
        obtain ⟨z₄, he4, h4_fr, h4_pos, h4_c1, h4_mem⟩ := hs4
        have h4_n := (h4_fr _ (by decide)).trans hN
        by_cases hgt_n : n < pos + τ
        · have hc4 : (Cond.lt Br2ZReg.rN Br2ZReg.c1).Holds z₄ := by
            simp only [Cond.holds_lt, h4_n, h4_c1]; exact hgt_n
          have hset0 : ExecWithin (B := .standard) w (ram[ Br2ZReg.c7 ← #0 ]) z₄
              (z₄.set Br2ZReg.c7 0) 1 := (Exec.const hf0).within
          refine ⟨z₄.set Br2ZReg.c7 0,
            (he1.seq (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
              (he3.seq (ExecWithin.branch_pos hc3
                (he4.seq (ExecWithin.branch_pos hc4 hset0)))))))).mono (by omega),
            fun r hr ↦ by
              rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
              exact h4_fr r hr,
            fun hv ↦ by omega, fun _ ↦ by simp, h4_mem⟩
        · have hnc4 : ¬ (Cond.lt Br2ZReg.rN Br2ZReg.c1).Holds z₄ := by
            simp only [Cond.holds_lt, h4_n, h4_c1]; exact hgt_n
          obtain ⟨z', he5, h5_fr, h5_c7, h5_mem⟩ :=
            br2ZMatchP0_exec z₄ (h4_mem.symm ▸ hrep) (h4_mem.symm ▸ hfit)
              ((h4_fr _ (by decide)).trans hDs) h4_n ((h4_fr _ (by decide)).trans hT)
              h4_pos (by omega)
          refine ⟨z',
            (he1.seq (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
              (he3.seq (ExecWithin.branch_pos hc3
                (he4.seq (ExecWithin.branch_neg hnc4 he5)))))))).mono (by omega),
            fun r hr ↦ (h5_fr r (by omega)).trans (h4_fr r hr),
            fun hv ↦ ⟨by
              have hpr : S.take τ <+: S.drop pos := hv.2.2.2.2
              simp only [h5_c7, hpr, ↓reduceIte],
              (h5_fr _ (by decide)).trans h4_pos⟩,
            fun hnv ↦ by
              have hnpr : ¬ (S.take τ <+: S.drop pos) := fun hpr ↦
                hnv ⟨by omega, by omega, hdivk, by omega, hpr⟩
              simp only [h5_c7, hnpr, ↓reduceIte],
            h5_mem.trans h4_mem⟩
      · have hnc3 : ¬ (Cond.eq Br2ZReg.c1 Br2ZReg.rK).Holds z₃ := by
          simp only [Cond.holds_eq, h3_c1, h3_k]; exact hdivk
        have hset0 : ExecWithin (B := .standard) w (ram[ Br2ZReg.c7 ← #0 ]) z₃
            (z₃.set Br2ZReg.c7 0) 1 := (Exec.const hf0).within
        refine ⟨z₃.set Br2ZReg.c7 0,
          (he1.seq (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_pos hc2
            (he3.seq (ExecWithin.branch_neg hnc3 hset0)))))).mono (by omega),
          fun r hr ↦ by
            rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
            exact h3_fr r hr,
          fun hv ↦ absurd hv.2.2.1 hdivk, fun _ ↦ by simp, h3_mem⟩
    · have hnc2 : ¬ (Cond.lt Br2ZReg.c1 Br2ZReg.rPos).Holds z₂ := by
        simp only [Cond.holds_lt, h2_c1, h2_pos]; exact hpos0
      have hset0 : ExecWithin (B := .standard) w (ram[ Br2ZReg.c7 ← #0 ]) z₂
          (z₂.set Br2ZReg.c7 0) 1 := (Exec.const hf0).within
      refine ⟨z₂.set Br2ZReg.c7 0,
        (he1.seq (ExecWithin.branch_neg hnc1 (he2.seq (ExecWithin.branch_neg hnc2 hset0)))).mono
          (by omega),
        fun r hr ↦ by
          rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hr)]
          exact h2_fr r hr,
        fun hv ↦ by omega, fun _ ↦ by simp, h2_mem⟩

private theorem br2ZExtendAndStore_exec {w dsBase b τ k pos k0 : ℕ} {S : List ℕ} (z : Data 36)
    (hrep : PackedZRepPrefix dsBase b τ pos S z.mem)
    (hfit : PackedZFits w dsBase b τ S z.mem)
    (hDs : z.regs Br2ZReg.rDs = dsBase) (hN : z.regs Br2ZReg.rN = S.length)
    (hT : z.regs Br2ZReg.rTau = τ) (hArr : z.regs Br2ZReg.rArr = z.mem (dsBase + 11))
    (hNB : z.regs Br2ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hK : z.regs Br2ZReg.rK = k) (hPos : z.regs Br2ZReg.rPos = pos)
    (hC8 : z.regs Br2ZReg.c8 = k0)
    (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3))
    (hpos_lt : pos < S.length) (hk0_le : k0 ≤ List.lcpLen S (S.drop pos)) :
    let numBlk := (S.length + τ / 3 - 1) / (τ / 3)
    let zVal := List.lcpLen S (S.drop pos)
    ∃ z', ExecWithin w br2ZExtendAndStore z z' (120 * ((zVal - k0) / τ + 1) + 45) ∧
      (∀ r : Fin 36, r.val < 9 → z'.regs r = z.regs r) ∧
      z'.regs Br2ZReg.rL = pos ∧ z'.regs Br2ZReg.rR = pos + zVal ∧
      z'.mem = Function.update z.mem (z.mem (dsBase + 11) + numBlk + k) zVal := by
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
      Br2ZReg.c9 ← #9; Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c0 ← *Br2ZReg.c9;
      Br2ZReg.c1 ← #1; Br2ZReg.c2 ← Br2ZReg.rN + Br2ZReg.rTau;
      Br2ZReg.c2 ← Br2ZReg.c2 - Br2ZReg.c1 ]) z z₁ 6 ∧
      (∀ r : Fin 36, r.val < 12 → z₁.regs r = z.regs r) ∧
      z₁.regs Br2ZReg.c0 = ptrA ∧ z₁.regs Br2ZReg.c2 = n + τ - 1 ∧
      z₁.regs Br2ZReg.c8 = k0 ∧ z₁.mem = z.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hT, hf1, hf9, hfit.fit_ds.of_le (by omega : dsBase + 9 ≤ _),
      hfit.fit_n.of_le (by omega : n + τ ≤ _), hfit.fit_n.of_le (by omega : n + τ - 1 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [ptrA], by wram_simp, by wram_simp [hC8], rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c2, h1_c8, h1_mem⟩ := hp1
  have hp2 : ∃ z₂, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c1 ← Br2ZReg.c2 / Br2ZReg.rTau; Br2ZReg.c9 ← #1;
      Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c2 ← *Br2ZReg.c9;
      Br2ZReg.c3 ← Br2ZReg.rTau; Br2ZReg.c4 ← Br2ZReg.rN ]) z₁ z₂ 6 ∧
      (∀ r : Fin 36, r.val < 12 → z₂.regs r = z.regs r) ∧
      z₂.regs Br2ZReg.c0 = ptrA ∧ z₂.regs Br2ZReg.c1 = numW ∧
      z₂.regs Br2ZReg.c2 = b ∧ z₂.regs Br2ZReg.c3 = τ ∧
      z₂.regs Br2ZReg.c4 = n ∧ z₂.regs Br2ZReg.c8 = k0 ∧ z₂.mem = z.mem := by
    clear he1 hA
    have h1_ds := (h1_fr _ (by decide)).trans hDs
    have h1_t := (h1_fr _ (by decide)).trans hT
    have h1_n := (h1_fr _ (by decide)).trans hN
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
      Br2ZReg.c9 ← #10; Br2ZReg.c9 ← Br2ZReg.rDs + Br2ZReg.c9; Br2ZReg.c5 ← *Br2ZReg.c9;
      Br2ZReg.c6 ← #0; Br2ZReg.c7 ← Br2ZReg.rPos ]) z₂ z₃ 5 ∧
      (∀ r : Fin 36, r.val < 12 → z₃.regs r = z.regs r) ∧
      z₃.regs Br2ZReg.c0 = ptrA ∧ z₃.regs Br2ZReg.c1 = numW ∧
      z₃.regs Br2ZReg.c2 = b ∧ z₃.regs Br2ZReg.c3 = τ ∧
      z₃.regs Br2ZReg.c4 = n ∧ z₃.regs Br2ZReg.c5 = ptrFd ∧
      z₃.regs Br2ZReg.c6 = 0 ∧ z₃.regs Br2ZReg.c7 = pos ∧
      z₃.regs Br2ZReg.c8 = k0 ∧ z₃.mem = z.mem := by
    clear he1 he2 hA
    have h2_ds := (h2_fr _ (by decide)).trans hDs
    have h2_pos := (h2_fr _ (by decide)).trans hPos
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
    ExecWithin.rename_post br2ZSubMap_inj
      (extendLcpCode_exec (w := w) (b := b) (τ := τ) (i := 0) (j := pos) (k0 := k0) (S := S)
        (z₃.comap br2ZSubMap) hb (by omega) hS (by omega) (by omega)
        (by change z₃.regs Br2ZReg.c1 = numW; exact h3_c1)
        (by change z₃.regs Br2ZReg.c2 = b; exact h3_c2)
        (by change z₃.regs Br2ZReg.c3 = τ; exact h3_c3)
        (by change z₃.regs Br2ZReg.c4 = n; exact h3_c4)
        (by change z₃.regs Br2ZReg.c6 = 0; exact h3_c6)
        (by change z₃.regs Br2ZReg.c7 = pos; exact h3_c7)
        (by change z₃.regs Br2ZReg.c8 = k0; exact h3_c8)
        (by change Block.HoldsList (z₃.regs Br2ZReg.c0) _ z₃.mem; rwa [h3_c0, h3_mem])
        (by intro d hd; change z₃.mem (z₃.regs Br2ZReg.c5 + d) = _
            rw [h3_c5, h3_mem]; exact hFd d hd)
        (by change Fits w (z₃.regs Br2ZReg.c0 + numW); rw [h3_c0]; exact hfit.fit_A)
        (by change Fits w (z₃.regs Br2ZReg.c5 + 2 ^ (τ * b)); rw [h3_c5]; exact hfit.fit_fd)
        (hfit.fit_n.of_le (by omega)))
  have hΔ_eq : List.lcpLen (S.drop (0 + k0)) (S.drop (pos + k0)) = zVal - k0 := by
    have h1 := lcpLen_drop_add S (pos1 := 0) (pos2 := pos) (d := k0)
      (by simpa only [List.drop_zero])
    rw [List.drop_zero] at h1; omega
  change z₄.regs Br2ZReg.c8 = k0 + List.lcpLen (S.drop (0 + k0)) (S.drop (pos + k0)) at h4_k
  rw [hΔ_eq] at h4_k he4
  have h4_zVal : z₄.regs Br2ZReg.c8 = zVal := by omega
  have h4_low : ∀ r : Fin 36, r.val < 12 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (br2ZSubMap_ne_low r hr)).trans (h3_fr r hr)
  have h4_mem' : z₄.mem = z.mem := h4_mem.trans h3_mem
  have hp5 : ∃ z', ExecWithin (B := .standard) w (ram[
      Br2ZReg.rL ← Br2ZReg.rPos; Br2ZReg.rR ← Br2ZReg.rPos + Br2ZReg.c8;
      Br2ZReg.c9 ← Br2ZReg.rArr + Br2ZReg.rNumBlk; Br2ZReg.c9 ← Br2ZReg.c9 + Br2ZReg.rK;
      *Br2ZReg.c9 ← Br2ZReg.c8 ]) z₄ z' 5 ∧
      (∀ r : Fin 36, r.val < 9 → z'.regs r = z.regs r) ∧
      z'.regs Br2ZReg.rL = pos ∧ z'.regs Br2ZReg.rR = pos + zVal ∧
      z'.mem = Function.update z.mem (ptrArr + numBlk + k) zVal := by
    clear he1 he2 he3 he4 h4_rfr hA
    have h4_pos := (h4_low _ (by decide)).trans hPos
    have h4_arr := (h4_low _ (by decide)).trans hArr
    have h4_nb := (h4_low _ (by decide)).trans hNB
    have h4_k_r := (h4_low _ (by decide)).trans hK
    have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
    refine WP.exists_execWithin ?_
    wram_exec [h4_pos, h4_zVal, h4_arr, h4_nb, h4_k_r,
      hfit.fit_n.of_le (by omega : pos + zVal ≤ _),
      hfit_arr'.of_le (by omega : ptrArr + numBlk ≤ _),
      hfit_arr'.of_le (by omega : ptrArr + numBlk + k ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp [h4_mem']⟩
    have h := h4_low r (by omega)
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
  obtain ⟨z', he5, rest⟩ := hp5
  exact ⟨z', (he1.seq (he2.seq (he3.seq (he4.seq he5)))).mono (by omega), rest⟩

private theorem br2ZBoxStep_exec {w dsBase b τ k l r pos : ℕ} {S : List ℕ} (z₁ : Data 36)
    (hrep : PackedZRepPrefix dsBase b τ pos S z₁.mem)
    (hfit : PackedZFits w dsBase b τ S z₁.mem)
    (hDs : z₁.regs Br2ZReg.rDs = dsBase) (hN : z₁.regs Br2ZReg.rN = S.length)
    (hT : z₁.regs Br2ZReg.rTau = τ) (hArr : z₁.regs Br2ZReg.rArr = z₁.mem (dsBase + 11))
    (hNB : z₁.regs Br2ZReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hM0 : z₁.regs Br2ZReg.rM0 = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hK : z₁.regs Br2ZReg.rK = k) (hL : z₁.regs Br2ZReg.rL = l)
    (hR : z₁.regs Br2ZReg.rR = r) (hPos : z₁.regs Br2ZReg.rPos = pos)
    (hk_lt : k < (S.length + τ / 3 - 1) / (τ / 3))
    (hl_pos : 0 < l) (hl_lt_pos : l < pos) (hpos_lt_r : pos < r) (hr_le_n : r ≤ S.length)
    (hr_le_lcp : r ≤ l + List.lcpLen S (S.drop l))
    (hpos_hi : pos < (k + 1) * (τ / 3))
    (hm0_le_z : maxPeriodPrefixLen S (minPeriod (S.take τ)) ≤ List.lcpLen S (S.drop pos)) :
    let n := S.length
    let numBlk := (n + τ / 3 - 1) / (τ / 3)
    let ptrArr := z₁.mem (dsBase + 11)
    let zVal := List.lcpLen S (S.drop pos)
    ∃ z₂ T, ExecWithin w br2ZBoxStep z₁ z₂ T ∧
      (∀ rv : Fin 36, rv.val < 9 → z₂.regs rv = z₁.regs rv) ∧
      z₂.regs Br2ZReg.rR ≤ n ∧
      (0 < z₂.regs Br2ZReg.rR → 0 < z₂.regs Br2ZReg.rL ∧
        z₂.regs Br2ZReg.rL < (k + 1) * (τ / 3) ∧
        z₂.regs Br2ZReg.rR ≤ z₂.regs Br2ZReg.rL + List.lcpLen S (S.drop (z₂.regs Br2ZReg.rL))) ∧
      z₂.mem = Function.update z₁.mem (ptrArr + numBlk + k) zVal ∧
      T + 120 * ((n - z₂.regs Br2ZReg.rR) / τ) ≤ 400 + 120 * ((n - r) / τ) := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set ptrArr := z₁.mem (dsBase + 11)
  set m₀ := maxPeriodPrefixLen S (minPeriod (S.take τ))
  set zVal := List.lcpLen S (S.drop pos)
  have hτ : 3 ≤ τ := hrep.1
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hqa : ∃ za, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c0 ← Br2ZReg.rDs; Br2ZReg.c1 ← Br2ZReg.rPos - Br2ZReg.rL ]) z₁ za 2 ∧
      (∀ rv : Fin 36, rv.val < 12 → za.regs rv = z₁.regs rv) ∧
      za.regs Br2ZReg.c0 = dsBase ∧ za.regs Br2ZReg.c1 = pos - l ∧ za.mem = z₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hPos, hL, hfit.fit_n.of_le (by omega : pos - l ≤ _)]
    refine ⟨fun rv hrv ↦ ?_, by wram_simp, by wram_simp, rfl⟩
    fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp)
  obtain ⟨za, hea, ha_fr, ha_c0, ha_c1, ha_mem⟩ := hqa
  obtain ⟨zb, heb, ⟨_, _, hb_zprev, hb_mem⟩, hb_rfr⟩ :=
    ExecWithin.rename_post br2ZSubMap_inj
      (queryPackedZCode_exec_prefix (S := S) (bound := pos) (L := pos - l)
        (za.comap br2ZSubMap) (by omega) (by omega) (by omega)
        (by rw [Data.comap_mem, ha_mem]; exact hrep)
        (by rw [Data.comap_mem, ha_mem]; exact hfit)
        (by change za.regs Br2ZReg.c0 = dsBase; exact ha_c0)
        (by change za.regs Br2ZReg.c1 = pos - l; exact ha_c1))
  set zPrev := List.lcpLen S (S.drop (pos - l))
  change zb.regs Br2ZReg.c2 = zPrev at hb_zprev
  have hb_low : ∀ rv : Fin 36, rv.val < 12 → zb.regs rv = z₁.regs rv := fun rv hrv ↦
    (hb_rfr rv (br2ZSubMap_ne_low rv hrv)).trans (ha_fr rv hrv)
  have hb_mem' : zb.mem = z₁.mem := hb_mem.trans ha_mem
  have hqc : ∃ zc, ExecWithin (B := .standard) w
      (ram[ Br2ZReg.c3 ← Br2ZReg.rR - Br2ZReg.rPos ]) zb zc 1 ∧
      (∀ rv : Fin 36, rv.val < 12 → zc.regs rv = z₁.regs rv) ∧
      zc.regs Br2ZReg.c2 = zPrev ∧ zc.regs Br2ZReg.c3 = r - pos ∧ zc.mem = z₁.mem := by
    clear hea heb hb_rfr
    have hb_r := (hb_low _ (by decide)).trans hR
    have hb_p := (hb_low _ (by decide)).trans hPos
    refine WP.exists_execWithin ?_
    wram_exec [hb_r, hb_p, hfit.fit_n.of_le (by omega : r - pos ≤ _)]
    refine ⟨fun rv hrv ↦ ?_, by wram_simp [hb_zprev], by wram_simp, hb_mem'⟩
    have h := hb_low rv hrv
    fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
  obtain ⟨zc, hec, hc_fr, hc_c2, hc_c3, hc_mem⟩ := hqc
  by_cases hlt_box : zPrev < r - pos
  · have hc4 : (Cond.lt Br2ZReg.c2 Br2ZReg.c3).Holds zc := by
      simp only [Cond.holds_lt, hc_c2, hc_c3]; exact hlt_box
    have hz_exact : zVal = zPrev := zbox_exact_of_lt hl_lt_pos hr_le_lcp (by omega)
    have hst : ∃ z₂, ExecWithin (B := .standard) w (ram[
        Br2ZReg.c9 ← Br2ZReg.rArr + Br2ZReg.rNumBlk; Br2ZReg.c9 ← Br2ZReg.c9 + Br2ZReg.rK;
        *Br2ZReg.c9 ← Br2ZReg.c2 ]) zc z₂ 3 ∧
        (∀ rv : Fin 36, rv.val < 9 → z₂.regs rv = z₁.regs rv) ∧
        z₂.regs Br2ZReg.rL = l ∧ z₂.regs Br2ZReg.rR = r ∧
        z₂.mem = Function.update z₁.mem (ptrArr + numBlk + k) zPrev := by
      clear hea heb hec hb_rfr
      have hc_arr := (hc_fr _ (by decide)).trans hArr
      have hc_nb := (hc_fr _ (by decide)).trans hNB
      have hc_k := (hc_fr _ (by decide)).trans hK
      have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
      refine WP.exists_execWithin ?_
      wram_exec [hc_arr, hc_nb, hc_k, hc_c2,
        hfit_arr'.of_le (by omega : ptrArr + numBlk ≤ _),
        hfit_arr'.of_le (by omega : ptrArr + numBlk + k ≤ _)]
      refine ⟨fun rv hrv ↦ ?_, by wram_simp [(hc_fr _ (by decide)).trans hL],
        by wram_simp [(hc_fr _ (by decide)).trans hR], by wram_simp [hc_mem]⟩
      have h := hc_fr rv (by omega)
      fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
    obtain ⟨z₂, hed, hd_fr, hd_l, hd_r, hd_mem⟩ := hst
    refine ⟨z₂, 168, (hea.seq (heb.seq (hec.seq (ExecWithin.branch_pos hc4 hed)))).mono (by omega),
      hd_fr, by omega, fun _ ↦ by rw [hd_l, hd_r]; exact ⟨hl_pos, by omega, hr_le_lcp⟩,
      hz_exact.symm ▸ hd_mem, by rw [hd_r]; omega⟩
  · have hnc4 : ¬ (Cond.lt Br2ZReg.c2 Br2ZReg.c3).Holds zc := by
      simp only [Cond.holds_lt, hc_c2, hc_c3]; exact hlt_box
    have hlb_r : r - pos ≤ zVal := by
      have hlb : min (r - pos) zPrev ≤ zVal :=
        zbox_lower_bound (S := S) hl_lt_pos hpos_lt_r hr_le_lcp
      simpa only [Nat.min_eq_left (Nat.le_of_not_lt hlt_box)] using hlb
    set k0 := max m₀ (r - pos)
    have hk0_le : k0 ≤ zVal := max_le hm0_le_z hlb_r
    have hqd : ∃ zd, ExecWithin (B := .standard) w (ram[
        Br2ZReg.c8 ← Br2ZReg.c3;
        if Br2ZReg.c8 < Br2ZReg.rM0 then [ Br2ZReg.c8 ← Br2ZReg.rM0 ]
        else [ Br2ZReg.c9 ← #0 ] ]) zc zd 5 ∧
        (∀ rv : Fin 36, rv.val < 12 → zd.regs rv = z₁.regs rv) ∧
        zd.regs Br2ZReg.c8 = k0 ∧ zd.mem = z₁.mem := by
      clear hea heb hec hb_rfr
      have hc_m0 : zc.regs Br2ZReg.rM0 = m₀ := (hc_fr _ (by decide)).trans hM0
      by_cases hlt_m : r - pos < m₀ <;> refine WP.exists_execWithin ?_
      · wram_exec [hc_c3, hc_m0, hlt_m]
        refine ⟨fun rv hrv ↦ ?_, by wram_simp [k0]; omega, hc_mem⟩
        have h := hc_fr rv hrv
        fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
      · wram_exec [hc_c3, hc_m0, hlt_m, hf0]
        refine ⟨fun rv hrv ↦ ?_, by wram_simp [k0]; omega, hc_mem⟩
        have h := hc_fr rv hrv
        fin_cases rv <;> (dsimp only at hrv ⊢; first | omega | wram_simp [h])
    obtain ⟨zd, hed, hd_fr, hd_c8, hd_mem⟩ := hqd
    obtain ⟨z₂, hee, he_fr, he_l, he_r, he_mem⟩ :=
      br2ZExtendAndStore_exec zd (hd_mem.symm ▸ hrep) (hd_mem.symm ▸ hfit)
        ((hd_fr _ (by decide)).trans hDs) ((hd_fr _ (by decide)).trans hN)
        ((hd_fr _ (by decide)).trans hT) (hd_mem.symm ▸ (hd_fr _ (by decide)).trans hArr)
        ((hd_fr _ (by decide)).trans hNB) ((hd_fr _ (by decide)).trans hK)
        ((hd_fr _ (by decide)).trans hPos) hd_c8 hk_lt (by omega) hk0_le
    have hz_le_n : pos + zVal ≤ n := by
      have := List.lcpLen_le_length_right S (S.drop pos)
      simp only [List.length_drop] at this; omega
    have hdiv_le : (zVal - k0) / τ + (n - (pos + zVal)) / τ ≤ (n - r) / τ := by
      have h1 := Nat.div_add_div_le_add_div (x := zVal - k0) (y := n - (pos + zVal)) (z := τ)
      have h2 : (zVal - k0) + (n - (pos + zVal)) ≤ n - r := by omega
      exact h1.trans (Nat.div_le_div_right h2)
    rw [hd_mem] at he_mem
    change ExecWithin w br2ZExtendAndStore zd z₂ (120 * ((zVal - k0) / τ + 1) + 45) at hee
    change z₂.regs Br2ZReg.rR = pos + zVal at he_r
    refine ⟨z₂, 120 * ((zVal - k0) / τ + 1) + 215,
      (hea.seq (heb.seq (hec.seq (ExecWithin.branch_neg hnc4 (hed.seq hee))))).mono (by omega),
      fun rv hrv ↦ (he_fr rv hrv).trans (hd_fr rv (by omega)), by rw [he_r]; omega,
      fun _ ↦ by rw [he_l, he_r]; exact ⟨by omega, hpos_hi, le_rfl⟩,
      he_mem, by rw [he_r]; omega⟩

/-- `br2SpecialZCode` populates `specialZ[0..numBlk)` at `ptrArr + numBlk` and completes
`PackedZRepPrefix` up to `|S|` in at most `520 * numBlk + 120 * (|S| / τ) + 40` Word-RAM
instructions, preserving inputs `0..3` and memory outside `[ptrArr + numBlk, ptrArr + 2*numBlk)`. -/
theorem br2SpecialZCode_exec {w dsBase b τ : ℕ} {S : List ℕ} (x : Data 36)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hrep0 : PackedZRepPrefix dsBase b τ 0 S x.mem)
    (hfit : PackedZFits w dsBase b τ S x.mem)
    (hDs : x.regs Br2ZReg.rDs = dsBase) (hN : x.regs Br2ZReg.rN = S.length)
    (hT : x.regs Br2ZReg.rTau = τ) (hArr : x.regs Br2ZReg.rArr = x.mem (dsBase + 11))
    (hdisj_ds : dsBase + 12 ≤ x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ∨
                x.mem (dsBase + 11) + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ dsBase)
    (hdisj_A : x.mem (dsBase + 9) + (S.length + τ - 1) / τ ≤
                 x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ∨
               x.mem (dsBase + 11) + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤ x.mem (dsBase + 9))
    (hdisj_fd : x.mem (dsBase + 10) + 2 ^ (τ * b) ≤
                  x.mem (dsBase + 11) + (S.length + τ / 3 - 1) / (τ / 3) ∨
                x.mem (dsBase + 11) + 2 * ((S.length + τ / 3 - 1) / (τ / 3)) ≤
                  x.mem (dsBase + 10)) :
    let numBlk := (S.length + τ / 3 - 1) / (τ / 3)
    let ptrArr := x.mem (dsBase + 11)
    ∃ y, ExecWithin w br2SpecialZCode x y (520 * numBlk + 120 * (S.length / τ) + 40) ∧
      PackedZRepPrefix dsBase b τ S.length S y.mem ∧
      (∀ a, a < ptrArr + numBlk ∨ ptrArr + 2 * numBlk ≤ a → y.mem a = x.mem a) ∧
      ∀ r : Fin 36, r.val < 4 → y.regs r = x.regs r := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set ptrA := x.mem (dsBase + 9)
  set ptrFd := x.mem (dsBase + 10)
  set ptrArr := x.mem (dsBase + 11)
  obtain ⟨hτ, h2τ, hb, hS, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hA, hFd, _, hmode2⟩ := hrep0
  have hs_pos : 0 < s := by omega
  have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
    simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
  have hnb_all : ∀ k < numBlk, x.mem (ptrArr + k) = nextBreakFn S q s k := (hmode2 hmode_eq).1
  have hf0 : Fits w 0 := hfit.fit_ds.of_le (by omega)
  have hf1 : Fits w 1 := hfit.fit_ds.of_le (by omega)
  have hf3 : Fits w 3 := hfit.fit_ds.of_le (by omega)
  have hf6 : Fits w 6 := hfit.fit_ds.of_le (by omega)
  have hf7 : Fits w 7 := hfit.fit_ds.of_le (by omega)
  have hframe_rep : ∀ (mem : ℕ → ℕ) (bound : ℕ),
      (∀ a, a < ptrArr + numBlk ∨ ptrArr + 2 * numBlk ≤ a → mem a = x.mem a) →
      (∀ L, 1 ≤ L → L < bound → L + τ ≤ n → S.take τ <+: S.drop L →
        nextBreakFn S q s (L / s) + q - L = m₀ →
        mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L)) →
      PackedZRepPrefix dsBase b τ bound S mem ∧ PackedZFits w dsBase b τ S mem := by
    intro mem bound hmfr hL_ok
    have hhdr : ∀ d < 12, mem (dsBase + d) = x.mem (dsBase + d) := fun d hd ↦ hmfr _ (by omega)
    have hpA : mem (dsBase + 9) = ptrA := hhdr 9 (by omega)
    have hpFd : mem (dsBase + 10) = ptrFd := hhdr 10 (by omega)
    have hpArr : mem (dsBase + 11) = ptrArr := hhdr 11 (by omega)
    refine ⟨⟨hτ, h2τ, hb, hS, (hhdr 0 (by omega)).trans hm0, (hhdr 1 (by omega)).trans hm1,
      (hhdr 2 (by omega)).trans hm2, (hhdr 3 (by omega)).trans hm3, (hhdr 4 (by omega)).trans hm4,
      (hhdr 5 (by omega)).trans hm5, (hhdr 6 (by omega)).trans hm6, (hhdr 7 (by omega)).trans hm7,
      ?_, ?_,
      fun h0 ↦ by
        change (if s < q then 0 else if m₀ = n then 1 else 2) = 0 at h0
        rw [hmode_eq] at h0; omega,
      fun _ ↦ ⟨fun k hk ↦ by
        rw [hpArr, hmfr _ (by change k < numBlk at hk; omega)]; exact hnb_all k hk,
               fun L hL1 hLb hLτ hp hm ↦ hpArr.symm ▸ hL_ok L hL1 hLb hLτ hp hm⟩⟩,
      ⟨hfit.fit_ds, hfit.fit_n, hpA.symm ▸ hfit.fit_A, hpFd.symm ▸ hfit.fit_fd,
       hpArr.symm ▸ hfit.fit_arr⟩⟩
    · rw [hpA]
      exact hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2; change a < ptrA + (n + τ - 1) / τ at ha2
        exact hmfr a (by omega)
    · intro d hd; rw [hpFd, hmfr _ (by omega)]; exact hFd d hd
  let I (z : Data 36) : Prop :=
    z.regs Br2ZReg.rDs = dsBase ∧ z.regs Br2ZReg.rN = n ∧ z.regs Br2ZReg.rTau = τ ∧
    z.regs Br2ZReg.rArr = ptrArr ∧ z.regs Br2ZReg.rS = s ∧ z.regs Br2ZReg.rNumBlk = numBlk ∧
    z.regs Br2ZReg.rQ = q ∧ z.regs Br2ZReg.rM0 = m₀ ∧
    z.regs Br2ZReg.rK ≤ numBlk ∧ z.regs Br2ZReg.rR ≤ n ∧
    (0 < z.regs Br2ZReg.rR → 0 < z.regs Br2ZReg.rL ∧ z.regs Br2ZReg.rL < z.regs Br2ZReg.rK * s ∧
      z.regs Br2ZReg.rR ≤ z.regs Br2ZReg.rL + List.lcpLen S (S.drop (z.regs Br2ZReg.rL))) ∧
    (∀ L, 1 ≤ L → L < z.regs Br2ZReg.rK * s → L + τ ≤ n → S.take τ <+: S.drop L →
      nextBreakFn S q s (L / s) + q - L = m₀ →
      z.mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L)) ∧
    (∀ a, a < ptrArr + numBlk ∨ ptrArr + 2 * numBlk ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 36) : ℕ :=
    520 * (numBlk - z.regs Br2ZReg.rK) + 120 * ((n - z.regs Br2ZReg.rR) / τ)
  have hi1 : ∃ x₁, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c0 ← #3; Br2ZReg.c0 ← Br2ZReg.rDs + Br2ZReg.c0; Br2ZReg.rS ← *Br2ZReg.c0;
      Br2ZReg.c0 ← #1; Br2ZReg.rNumBlk ← Br2ZReg.rN + Br2ZReg.rS;
      Br2ZReg.rNumBlk ← Br2ZReg.rNumBlk - Br2ZReg.c0;
      Br2ZReg.rNumBlk ← Br2ZReg.rNumBlk / Br2ZReg.rS ]) x x₁ 7 ∧
      x₁.regs Br2ZReg.rDs = dsBase ∧ x₁.regs Br2ZReg.rN = n ∧ x₁.regs Br2ZReg.rTau = τ ∧
      x₁.regs Br2ZReg.rArr = ptrArr ∧ x₁.regs Br2ZReg.rS = s ∧
      x₁.regs Br2ZReg.rNumBlk = numBlk ∧ x₁.mem = x.mem := by
    change x.mem (dsBase + 3) = s at hm3
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hN, hm3, hf1, hf3, hfit.fit_ds.of_le (by omega : dsBase + 3 ≤ _),
      hfit.fit_n.of_le (by omega : n + s ≤ _), hfit.fit_n.of_le (by omega : n + s - 1 ≤ _),
      hfit.fit_n.of_le (by have := Nat.div_le_self (n + s - 1) s; omega : (n + s - 1) / s ≤ _)]
    exact ⟨by wram_simp [hDs], by wram_simp [hN], by wram_simp [hT], by wram_simp [hArr],
      by wram_simp, by wram_simp [numBlk], rfl⟩
  obtain ⟨x₁, he_i1, h1_ds, h1_n, h1_t, h1_arr, h1_s, h1_nb, h1_mem⟩ := hi1
  have hi2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      Br2ZReg.c0 ← #6; Br2ZReg.c0 ← Br2ZReg.rDs + Br2ZReg.c0; Br2ZReg.rQ ← *Br2ZReg.c0;
      Br2ZReg.c0 ← #7; Br2ZReg.c0 ← Br2ZReg.rDs + Br2ZReg.c0; Br2ZReg.rM0 ← *Br2ZReg.c0;
      Br2ZReg.rK ← #0; Br2ZReg.rL ← #0; Br2ZReg.rR ← #0 ]) x₁ x₀ 9 ∧
      I x₀ ∧ x₀.regs Br2ZReg.rK = 0 ∧ x₀.regs Br2ZReg.rR = 0 := by
    clear he_i1 hA hFd hframe_rep
    change x.mem (dsBase + 6) = q at hm6
    change x.mem (dsBase + 7) = m₀ at hm7
    refine WP.exists_execWithin ?_
    wram_exec [h1_ds, h1_mem, hm6, hm7, hf0, hf6, hf7,
      hfit.fit_ds.of_le (by omega : dsBase + 6 ≤ _), hfit.fit_ds.of_le (by omega : dsBase + 7 ≤ _)]
    exact ⟨⟨by wram_simp [h1_ds], by wram_simp [h1_n], by wram_simp [h1_t], by wram_simp [h1_arr],
      by wram_simp [h1_s], by wram_simp [h1_nb], by wram_simp, by wram_simp,
      by wram_simp; exact Nat.zero_le _, by wram_simp; exact Nat.zero_le _,
      fun h ↦ by wram_simp at h, fun _ _ h ↦ by wram_simp at h; omega,
      fun a _ ↦ congrFun h1_mem a⟩,
      by wram_simp, by wram_simp⟩
  obtain ⟨x₀, he_i2, hIx₀, hx₀_k, hx₀_r⟩ := hi2
  have hstep : ∀ z, I z → (Cond.lt Br2ZReg.rK Br2ZReg.rNumBlk).Holds z →
      ∃ z' T, ExecWithin w br2ZBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz_ds, hz_n, hz_t, hz_arr, hz_s, hz_nb, hz_q, hz_m0, hz_kle, hz_rle, hz_zbox,
      hz_done, hmfr⟩ hc
    set k := z.regs Br2ZReg.rK
    set l := z.regs Br2ZReg.rL
    set r := z.regs Br2ZReg.rR
    have hk_lt : k < numBlk := by simpa only [Cond.holds_lt, hz_nb] using hc
    have ⟨hrep0_z, hfit_z⟩ := hframe_rep z.mem 0 hmfr (fun _ _ h ↦ by omega)
    have hz_arr_mem : z.mem (dsBase + 11) = ptrArr := hmfr _ (by omega)
    obtain ⟨z₁, he1, h1_fr, h1_pos_ok, h1_neg_ok, h1_mem⟩ :=
      br2ZCandCheck_exec z hq_le hm0_lt hrep0_z hfit_z hz_ds hz_n hz_t (hz_arr_mem.symm ▸ hz_arr)
        hz_s hz_nb hz_q hz_m0 rfl hk_lt
    set bL := nextBreakFn S q s k + q
    set pos := bL - m₀
    set valid := m₀ ≤ bL ∧ 1 ≤ pos ∧ pos / s = k ∧ pos + τ ≤ n ∧ S.take τ <+: S.drop pos
    have hset0_c0 : ExecWithin (B := .standard) w (ram[ Br2ZReg.c0 ← #0 ]) z₁
        (z₁.set Br2ZReg.c0 0) 1 := (Exec.const hf0).within
    set z₁' := z₁.set Br2ZReg.c0 0
    have h1'_low : ∀ rv : Fin 36, rv.val < 11 → z₁'.regs rv = z.regs rv := fun rv hrv ↦ by
      rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hrv)]
      exact h1_fr rv hrv
    have h1'_c7 : z₁'.regs Br2ZReg.c7 = z₁.regs Br2ZReg.c7 := by simp +decide [z₁']
    have h1'_pos : z₁'.regs Br2ZReg.rPos = z₁.regs Br2ZReg.rPos := by simp +decide [z₁']
    have h1'_c0 : z₁'.regs Br2ZReg.c0 = 0 := by simp [z₁']
    have h1'_mem : z₁'.mem = z.mem := h1_mem
    have hmid : ∃ z₂ Tmid, ExecWithin w
        (.branch (.lt Br2ZReg.c0 Br2ZReg.c7)
          (.branch (.lt Br2ZReg.rPos Br2ZReg.rR) br2ZBoxStep
            (.seq (ram[ Br2ZReg.c8 ← Br2ZReg.rM0 ]) br2ZExtendAndStore))
          (ram[ Br2ZReg.c0 ← #0 ])) z₁' z₂ Tmid ∧
        (∀ rv : Fin 36, rv.val < 9 → z₂.regs rv = z.regs rv) ∧
        z₂.regs Br2ZReg.rR ≤ n ∧
        (0 < z₂.regs Br2ZReg.rR → 0 < z₂.regs Br2ZReg.rL ∧ z₂.regs Br2ZReg.rL < (k + 1) * s ∧
          z₂.regs Br2ZReg.rR ≤ z₂.regs Br2ZReg.rL + List.lcpLen S (S.drop (z₂.regs Br2ZReg.rL))) ∧
        (∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
          nextBreakFn S q s (L / s) + q - L = m₀ →
          z₂.mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L)) ∧
        (∀ a, a < ptrArr + numBlk ∨ ptrArr + 2 * numBlk ≤ a → z₂.mem a = x.mem a) ∧
        Tmid + 120 * ((n - z₂.regs Br2ZReg.rR) / τ) ≤ 415 + 120 * ((n - r) / τ) := by
      clear he1
      have huniq_blk : ∀ L, 1 ≤ L → k * s ≤ L → L < (k + 1) * s → L + τ ≤ n →
          S.take τ <+: S.drop L → nextBreakFn S q s (L / s) + q - L = m₀ →
          L = pos ∧ valid := by
        intro L hL1 hL_lo hL_hi hLτ hLp hmL
        have hLdiv : L / s = k := by
          have h1 := Nat.div_le_div_right (c := s) hL_lo
          rw [Nat.mul_div_cancel k hs_pos] at h1
          have h2 := (Nat.div_lt_iff_lt_mul hs_pos).mpr hL_hi
          omega
        rw [hLdiv] at hmL
        have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt hLτ hLp
        have hLeq : L = pos := by
          have := hb2.2.2.2.2 (by simpa only [show L / (τ / 3) = k from hLdiv] using hmL)
          have h1 : L = nextBreakFn S q s (L / s) + q - m₀ := this.1
          rw [hLdiv] at h1; exact h1
        exact ⟨hLeq, by omega, by omega, hLeq ▸ hLdiv, hLeq ▸ hLτ, hLeq ▸ hLp⟩
      by_cases hval : valid
      · obtain ⟨h1_c7_1, h1_pos_eq⟩ := h1_pos_ok hval
        obtain ⟨hm0_le_bL, hpos1, hpos_div, hpos_τ, hpos_pref⟩ := hval
        have hpos_bounds : k * s ≤ pos ∧ pos < (k + 1) * s := by
          have hdiv := Nat.div_add_mod pos s
          have hmod := Nat.mod_lt pos hs_pos
          have hcomm : s * (pos / s) = pos / s * s := Nat.mul_comm s (pos / s)
          have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
          rw [hpos_div] at hdiv hcomm
          omega
        have hb2 := branch2_mode2_lcp hτ (by omega) hq_le hm0_lt hpos_τ hpos_pref
        have hm0_le_z : m₀ ≤ List.lcpLen S (S.drop pos) :=
          (hb2.2.2.2.2 (by
            change nextBreakFn S q s (pos / s) + q - pos = m₀
            rw [hpos_div]; omega)).2
        have hrep_pos_ok : ∀ L, 1 ≤ L → L < pos → L + τ ≤ n → S.take τ <+: S.drop L →
            nextBreakFn S q s (L / s) + q - L = m₀ →
            z.mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L) := by
          intro L hL1 hLp hLτ hLp_pref hmL
          by_cases hLk : L < k * s
          · exact hz_done L hL1 hLk hLτ hLp_pref hmL
          · have ⟨hLeq, _⟩ := huniq_blk L hL1 (by omega) (by omega) hLτ hLp_pref hmL
            omega
        have ⟨hrep_z1', hfit_z1'⟩ := hframe_rep z₁'.mem pos (h1'_mem ▸ hmfr) (h1'_mem ▸ hrep_pos_ok)
        have hdone_after : ∀ zm : ℕ → ℕ,
            zm = Function.update z.mem (ptrArr + numBlk + k) (List.lcpLen S (S.drop pos)) →
            ∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
              nextBreakFn S q s (L / s) + q - L = m₀ →
              zm (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L) := by
          intro zm hzm L hL1 hL_hi hLτ hLp hmL
          rw [hzm]
          by_cases hLk : L < k * s
          · have hLdiv_lt : L / s < k := (Nat.div_lt_iff_lt_mul hs_pos).mpr hLk
            rw [Function.update_of_ne (by omega : ptrArr + numBlk + L / s ≠ ptrArr + numBlk + k)]
            exact hz_done L hL1 hLk hLτ hLp hmL
          · have ⟨hLeq, _⟩ := huniq_blk L hL1 (by omega) hL_hi hLτ hLp hmL
            subst hLeq; rw [hpos_div, Function.update_self]
        have hc1 : (Cond.lt Br2ZReg.c0 Br2ZReg.c7).Holds z₁' := by
          simp only [Cond.holds_lt, h1'_c0, h1'_c7, h1_c7_1]; decide
        have h1'_r : z₁'.regs Br2ZReg.rR = r := h1'_low _ (by decide)
        have h1'_p : z₁'.regs Br2ZReg.rPos = pos := h1'_pos.trans h1_pos_eq
        have hz1'_arr : z₁'.mem (dsBase + 11) = ptrArr := h1'_mem.symm ▸ hz_arr_mem
        by_cases hpr : pos < r
        · have hc2 : (Cond.lt Br2ZReg.rPos Br2ZReg.rR).Holds z₁' := by
            simp only [Cond.holds_lt, h1'_p, h1'_r]; exact hpr
          obtain ⟨hl_pos, hl_lt_ks, hr_le_lcp⟩ := hz_zbox (by omega)
          obtain ⟨z₂, Tbox, heBox, hb_fr, hb_rle, hb_zbox, hb_mem, hb_T⟩ :=
            br2ZBoxStep_exec z₁' hrep_z1' hfit_z1' ((h1'_low _ (by decide)).trans hz_ds)
              ((h1'_low _ (by decide)).trans hz_n) ((h1'_low _ (by decide)).trans hz_t)
              (hz1'_arr.symm ▸ (h1'_low _ (by decide)).trans hz_arr)
              ((h1'_low _ (by decide)).trans hz_nb) ((h1'_low _ (by decide)).trans hz_m0)
              (h1'_low _ (by decide)) (h1'_low _ (by decide)) h1'_r h1'_p hk_lt hl_pos (by omega)
              hpr hz_rle hr_le_lcp hpos_bounds.2 hm0_le_z
          rw [hz1'_arr, h1'_mem] at hb_mem
          change Tbox + 120 * ((n - z₂.regs Br2ZReg.rR) / τ) ≤ 400 + 120 * ((n - r) / τ) at hb_T
          refine ⟨z₂, Tbox + 4, (ExecWithin.branch_pos hc1 (ExecWithin.branch_pos hc2 heBox)).mono
            (by omega), fun rv hrv ↦ (hb_fr rv hrv).trans (h1'_low rv (by omega)), hb_rle, hb_zbox,
            hdone_after z₂.mem hb_mem,
            fun a ha ↦ by
              rw [hb_mem, Function.update_of_ne (by omega : a ≠ ptrArr + numBlk + k)]
              exact hmfr a ha,
            by omega⟩
        · have hnc2 : ¬ (Cond.lt Br2ZReg.rPos Br2ZReg.rR).Holds z₁' := by
            simp only [Cond.holds_lt, h1'_p, h1'_r]; exact hpr
          have h1'_m0 : z₁'.regs Br2ZReg.rM0 = m₀ := (h1'_low _ (by decide)).trans hz_m0
          have hcp : ExecWithin (B := .standard) w (ram[ Br2ZReg.c8 ← Br2ZReg.rM0 ]) z₁'
              (z₁'.set Br2ZReg.c8 m₀) 1 := by
            have h := (Exec.copy (B := .standard) (w := w) (x := z₁')
              (d := Br2ZReg.c8) (s := Br2ZReg.rM0)).within
            simpa only [h1'_m0] using h
          set zd := z₁'.set Br2ZReg.c8 m₀
          obtain ⟨z₂, hee, he_fr, he_l, he_r, he_mem⟩ :=
            br2ZExtendAndStore_exec (k := k) (pos := pos) (k0 := m₀) zd hrep_z1' hfit_z1'
              (by simp +decide [zd, (h1'_low _ (by decide)).trans hz_ds])
              (by simp +decide [zd, (h1'_low _ (by decide)).trans hz_n, n])
              (by simp +decide [zd, (h1'_low _ (by decide)).trans hz_t])
              (by simp +decide [zd, (h1'_low _ (by decide)).trans hz_arr, hz1'_arr])
              (by simp +decide [zd, (h1'_low _ (by decide)).trans hz_nb, numBlk, n, s])
              (by simp +decide [zd, h1'_low Br2ZReg.rK (by decide), k])
              (by simp +decide [zd, h1'_p]) (by simp +decide [zd]) hk_lt (by omega) hm0_le_z
          set zVal := List.lcpLen S (S.drop pos)
          have hz_le_n : pos + zVal ≤ n := by
            have := List.lcpLen_le_length_right S (S.drop pos)
            simp only [List.length_drop] at this; omega
          have hdiv_le : (zVal - m₀) / τ + (n - (pos + zVal)) / τ ≤ (n - r) / τ := by
            have h1 := Nat.div_add_div_le_add_div (x := zVal - m₀) (y := n - (pos + zVal)) (z := τ)
            have h2 : (zVal - m₀) + (n - (pos + zVal)) ≤ n - r := by omega
            exact h1.trans (Nat.div_le_div_right h2)
          have hzd_mem : zd.mem = z.mem := h1'_mem
          rw [hzd_mem, hz_arr_mem] at he_mem
          change ExecWithin w br2ZExtendAndStore zd z₂ (120 * ((zVal - m₀) / τ + 1) + 45) at hee
          change z₂.regs Br2ZReg.rR = pos + zVal at he_r
          refine ⟨z₂, 120 * ((zVal - m₀) / τ + 1) + 55,
            (ExecWithin.branch_pos hc1 (ExecWithin.branch_neg hnc2 (hcp.seq hee))).mono (by omega),
            fun rv hrv ↦ (he_fr rv hrv).trans (by
              rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hrv)]
              exact h1'_low rv (by omega)),
            by rw [he_r]; omega,
            fun _ ↦ by rw [he_l, he_r]; exact ⟨by omega, hpos_bounds.2, le_rfl⟩,
            hdone_after z₂.mem he_mem,
            fun a ha ↦ by
              rw [he_mem, Function.update_of_ne (by omega : a ≠ ptrArr + numBlk + k)]
              exact hmfr a ha,
            by rw [he_r]; omega⟩
      · have h1_c7_0 := h1_neg_ok hval
        have hnc1 : ¬ (Cond.lt Br2ZReg.c0 Br2ZReg.c7).Holds z₁' := by
          simp only [Cond.holds_lt, h1'_c0, h1'_c7, h1_c7_0]; decide
        have hnoop : ExecWithin (B := .standard) w (ram[ Br2ZReg.c0 ← #0 ]) z₁'
            (z₁'.set Br2ZReg.c0 0) 1 := (Exec.const hf0).within
        have hdone_same : ∀ L, 1 ≤ L → L < (k + 1) * s → L + τ ≤ n → S.take τ <+: S.drop L →
            nextBreakFn S q s (L / s) + q - L = m₀ →
            z.mem (ptrArr + numBlk + L / s) = List.lcpLen S (S.drop L) := by
          intro L hL1 hL_hi hLτ hLp hmL
          by_cases hLk : L < k * s
          · exact hz_done L hL1 hLk hLτ hLp hmL
          · exact absurd (huniq_blk L hL1 (by omega) hL_hi hLτ hLp hmL).2 hval
        have h1'_l : z₁'.regs Br2ZReg.rL = l := h1'_low Br2ZReg.rL (by decide)
        have h1'_r : z₁'.regs Br2ZReg.rR = r := h1'_low Br2ZReg.rR (by decide)
        refine ⟨z₁'.set Br2ZReg.c0 0, 10, (ExecWithin.branch_neg hnc1 hnoop).mono (by omega),
          fun rv hrv ↦ by
            rw [Data.set_regs, Function.update_of_ne (by intro h; subst h; simp +decide at hrv)]
            exact h1'_low rv (by omega),
          by simp +decide [h1'_r, hz_rle],
          fun hrp ↦ by
            simp only [Data.set_regs,
              Function.update_of_ne (by decide : Br2ZReg.rL ≠ Br2ZReg.c0),
              Function.update_of_ne (by decide : Br2ZReg.rR ≠ Br2ZReg.c0), h1'_l, h1'_r] at hrp ⊢
            obtain ⟨a, b', c⟩ := hz_zbox hrp
            have hexp : (k + 1) * s = k * s + s := by rw [Nat.add_mul, Nat.one_mul]
            exact ⟨a, by omega, c⟩,
          by simpa only [Data.set_mem, h1'_mem] using hdone_same,
          by simpa only [Data.set_mem, h1'_mem] using hmfr,
          by simp +decide [h1'_r]⟩
    obtain ⟨z₂, Tmid, he_mid, h2_fr, h2_rle, h2_zbox, h2_done, h2_mfr, hTmid⟩ := hmid
    have hs3 : ∃ z', ExecWithin (B := .standard) w (ram[
        Br2ZReg.c0 ← #1; Br2ZReg.rK ← Br2ZReg.rK + Br2ZReg.c0 ]) z₂ z' 2 ∧
        I z' ∧ z'.regs Br2ZReg.rK = k + 1 ∧ z'.regs Br2ZReg.rR = z₂.regs Br2ZReg.rR := by
      clear he1 he_mid hA hFd hframe_rep
      have h2_k : z₂.regs Br2ZReg.rK = k := h2_fr _ (by decide)
      have hfit_arr' : Fits w (ptrArr + 2 * numBlk) := hfit.fit_arr
      refine WP.exists_execWithin ?_
      wram_exec [h2_k, hf1, hfit_arr'.of_le (by omega : k + 1 ≤ _)]
      exact ⟨⟨by wram_simp [(h2_fr _ (by decide)).trans hz_ds],
        by wram_simp [(h2_fr _ (by decide)).trans hz_n],
        by wram_simp [(h2_fr _ (by decide)).trans hz_t],
        by wram_simp [(h2_fr _ (by decide)).trans hz_arr],
        by wram_simp [(h2_fr _ (by decide)).trans hz_s],
        by wram_simp [(h2_fr _ (by decide)).trans hz_nb],
        by wram_simp [(h2_fr _ (by decide)).trans hz_q],
        by wram_simp [(h2_fr _ (by decide)).trans hz_m0],
        by wram_simp; omega, by wram_simp [h2_rle],
        by wram_simp; exact h2_zbox, by wram_simp; exact h2_done, h2_mfr⟩,
        by wram_simp, by wram_simp⟩
    obtain ⟨z', he3, hIz', hz'k, hz'r⟩ := hs3
    have hzk : z.regs Br2ZReg.rK = k := rfl
    have hzr : z.regs Br2ZReg.rR = r := rfl
    exact ⟨z', 90 + 1 + Tmid + 2, (he1.seq (hset0_c0.seq (he_mid.seq he3))).mono (by omega), hIz',
      by dsimp only [Φ]; rw [hz'k, hz'r, hzk, hzr]; omega⟩
  obtain ⟨y, hloop, ⟨hy_ds, hy_n, hy_t, hy_arr, _, hy_nb, _, _, hy_kle, _, _, hy_done, hmfr⟩,
    hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  have hkeq : y.regs Br2ZReg.rK = numBlk := by
    simp only [Cond.holds_lt, hy_nb, not_lt] at hstop; omega
  have hbound : n ≤ numBlk * s := by
    have hdiv : s * numBlk + (n + s - 1) % s = n + s - 1 := Nat.div_add_mod (n + s - 1) s
    have hmod := Nat.mod_lt (n + s - 1) hs_pos
    have hcomm : s * numBlk = numBlk * s := Nat.mul_comm s numBlk
    omega
  have hΦ0 : Φ x₀ = 520 * numBlk + 120 * (n / τ) := by
    dsimp only [Φ]; rw [hx₀_k, hx₀_r, Nat.sub_zero, Nat.sub_zero]
  refine ⟨y, (he_i1.seq (he_i2.seq hloop)).mono (by omega),
    (hframe_rep y.mem n hmfr
      (fun L hL1 hLn hLτ hp hm ↦ hy_done L hL1 (by rw [hkeq]; omega) hLτ hp hm)).1,
    hmfr, fun r hr ↦ ?_⟩
  fin_cases r <;> dsimp only at hr ⊢ <;>
    first | exact hy_ds.trans hDs.symm | exact hy_n.trans hN.symm
          | exact hy_t.trans hT.symm | exact hy_arr.trans hArr.symm | omega


end Papers.arxiv_2411_03784
