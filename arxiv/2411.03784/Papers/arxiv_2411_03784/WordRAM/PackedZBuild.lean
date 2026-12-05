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

public import Papers.arxiv_2411_03784.WordRAM.PackedZHeader
public import Papers.arxiv_2411_03784.WordRAM.PackedZBranch1
public import Papers.arxiv_2411_03784.WordRAM.PackedZBranch2

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Positivity

/-!
# Top-Level `O(n / τ + 2^((τ + s) * b))` Packed Z-Structure Builder (`buildPackedZCode`)

This module combines Phase 1 (`pzBuildHeaderCode` from `PackedZHeader`), Branch 1
(`buildFindPatCode` + `findBlockOccsCode` + `branch1SparseZCode` + `branch1TruncPeriodCode`),
and Branch 2 Mode 1 / Mode 2 (`br2NextBreakCode` + `br2SpecialZCode` + `br2TruncPeriodCode`)
into the unified Word-RAM constructor `buildPackedZCode` producing a complete `PackedZRep` data
structure for any `τ`-packed string `S` with `3 ≤ τ` and `2 * τ ≤ |S|`.

## Main definitions

* `Papers.arxiv_2411_03784.buildPackedZCode`: unified packed Z-structure builder.

## Main results

* `Papers.arxiv_2411_03784.buildPackedZCode_exec`: builds `PackedZRep dsBase b τ S y.mem` and
  `PackedZFits w dsBase b τ S y.mem` within
  `25 * 2 ^ ((τ + τ / 3) * b) + 820 * numBlk + 250 * (|S| / τ) + 250 * τ + 550` Word-RAM
  instructions, modifying only `[dsBase, dsBase + 12)`, `[ptrArr, ptrArr + 2 * numBlk)`, and
  `[scratch, scratch + 2 * τ + numBlk + 2 ^ ((τ + τ / 3) * b))`.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Cslib.DataStructure

/-! ## Branch sub-programs and top-level `buildPackedZCode` -/

private def pzBuildBranch1OccsCode : Code .standard 53 :=
  open PZBuildReg in
  .seq (ram[ c0 ← #5; c0 ← rDs + c0; c1 ← #0; *c0 ← c1;
             c0 ← rScratch + rTau; c0 ← c0 + rTau; c0 ← c0 + rNumBlk;
             c1 ← rB; c2 ← rTau; c3 ← rS; c4 ← rP0 ])
    (.seq (buildFindPatCode.rename (pzbMap (k := 12) (by decide)))
      (.seq (ram[ c0 ← rA; c1 ← rN; c2 ← rB; c3 ← rTau; c4 ← rS; c5 ← rP0;
                  c7 ← rScratch + rTau; c7 ← c7 + rTau; c6 ← c7 + rNumBlk ])
        (findBlockOccsCode.rename (pzbMap (k := 34) (by decide)))))

private def pzBuildBranch1SparseZCode : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildBranch1OccsCode
    (.seq (ram[ c0 ← rDs; c1 ← rScratch + rTau; c1 ← c1 + rTau;
                c2 ← rN; c3 ← rTau; c4 ← rArr ])
      (branch1SparseZCode.rename (pzbMap (k := 34) (by decide))))

private def pzBuildBranch1Code : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildBranch1SparseZCode
    (.seq (ram[ c0 ← rDs; c1 ← rScratch + rTau; c1 ← c1 + rTau;
                c2 ← rArr; c3 ← rN; c4 ← rNumBlk ])
      (branch1TruncPeriodCode.rename (pzbMap (k := 14) (by decide))))

private def pzBuildBranch2Mode1Code : Code .standard 53 :=
  open PZBuildReg in
  ram[ c0 ← #5; c0 ← rDs + c0; c1 ← #1; *c0 ← c1;
       c0 ← #8; c0 ← rDs + c0; *c0 ← rQ ]

private def pzBuildBr2M2BreaksZCode : Code .standard 53 :=
  open PZBuildReg in
  .seq (ram[ c0 ← #5; c0 ← rDs + c0; c1 ← #2; *c0 ← c1;
             c0 ← rA; c1 ← rN; c2 ← rB; c3 ← rTau; c4 ← rQ; c5 ← rFdTbl; c6 ← rArr ])
    (.seq (br2NextBreakCode.rename (pzbMap (k := 34) (by decide)))
      (.seq (ram[ rLastBrk ← c7; c0 ← rDs; c1 ← rN; c2 ← rTau; c3 ← rArr ])
        (br2SpecialZCode.rename (pzbMap (k := 36) (by decide)))))

private def pzBuildBranch2Mode2Code : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildBr2M2BreaksZCode
    (.seq (ram[ c0 ← rDs; c1 ← rLastBrk; c2 ← rN; c3 ← rTau; c4 ← rArr ])
      (br2TruncPeriodCode.rename (pzbMap (k := 38) (by decide))))

/-- Unified Word-RAM constructor for the `O(n / τ)`-word packed Z-query data structure
(`PackedZRep`). Handles all three cases (Branch 1 aperiodic prefix, Branch 2 Mode 1 fully periodic,
Branch 2 Mode 2 partially periodic) in `O(n / τ + τ + 2^((τ + τ / 3) * b))` time. -/
def buildPackedZCode : Code .standard 53 :=
  open PZBuildReg in
  .seq pzBuildHeaderCode
    (.branch (.lt rS rQ)
      pzBuildBranch1Code
      (.branch (.eq rM0 rN) pzBuildBranch2Mode1Code pzBuildBranch2Mode2Code))

/-! ## Branch 1 sub-proofs -/

private theorem pzBuildBranch1OccsCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ}
    {S : List ℕ} (z : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hDs : z.regs PZBuildReg.rDs = dsBase) (hA_r : z.regs PZBuildReg.rA = ptrA)
    (hN : z.regs PZBuildReg.rN = S.length) (hB : z.regs PZBuildReg.rB = b)
    (hT : z.regs PZBuildReg.rTau = τ) (hScr_r : z.regs PZBuildReg.rScratch = scratch)
    (hS_r : z.regs PZBuildReg.rS = τ / 3)
    (hNB_r : z.regs PZBuildReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hP0_r : z.regs PZBuildReg.rP0 = packChunk b S 0 τ)
    (hA : Block.HoldsList ptrA (packString b τ S) z.mem) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    let occBase := scratch + 2 * τ
    ∃ z₄, ExecWithin w pzBuildBranch1OccsCode z z₄
        (25 * 2 ^ ((τ + s) * b) + 140 * numBlk + 60 * τ + 70) ∧
      (∀ r : Fin 53, r.val < 15 → z₄.regs r = z.regs r) ∧
      BlockOccsHolds occBase τ s S z₄.mem ∧
      z₄.mem (dsBase + 5) = 0 ∧
      (∀ a, a ≠ dsBase + 5 →
        (a < occBase ∨ occBase + numBlk + 2 ^ ((τ + s) * b) ≤ a) → z₄.mem a = z.mem a) := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set P0 := packChunk b S 0 τ
  set occBase := scratch + 2 * τ
  set fpBase := scratch + 2 * τ + numBlk
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hf0 : Fits w 0 := hv.fit_ds.of_le (by omega)
  have hf5 : Fits w 5 := hv.fit_ds.of_le (by omega)
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_scr : Fits w (scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b)) := hv.fit_scr
  have hv_ds_A : dsBase + 12 ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ dsBase := hv.disj_ds_A
  have hv_scr_A : scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrA ∨
      ptrA + (n + τ - 1) / τ ≤ scratch := hv.disj_scr_A
  have hv_ds_scr : dsBase + 12 ≤ scratch ∨
      scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ dsBase := hv.disj_ds_scr
  have hp1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← #5; PZBuildReg.c0 ← PZBuildReg.rDs + PZBuildReg.c0;
      PZBuildReg.c1 ← #0; *PZBuildReg.c0 ← PZBuildReg.c1;
      PZBuildReg.c0 ← PZBuildReg.rScratch + PZBuildReg.rTau;
      PZBuildReg.c0 ← PZBuildReg.c0 + PZBuildReg.rTau;
      PZBuildReg.c0 ← PZBuildReg.c0 + PZBuildReg.rNumBlk;
      PZBuildReg.c1 ← PZBuildReg.rB; PZBuildReg.c2 ← PZBuildReg.rTau;
      PZBuildReg.c3 ← PZBuildReg.rS; PZBuildReg.c4 ← PZBuildReg.rP0 ]) z z₁ 11 ∧
      (∀ r : Fin 53, r.val < 15 → z₁.regs r = z.regs r) ∧
      z₁.regs PZBuildReg.c0 = fpBase ∧ z₁.regs PZBuildReg.c1 = b ∧
      z₁.regs PZBuildReg.c2 = τ ∧ z₁.regs PZBuildReg.c3 = s ∧
      z₁.regs PZBuildReg.c4 = P0 ∧ z₁.mem = Function.update z.mem (dsBase + 5) 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hScr_r, hT, hNB_r, hB, hS_r, hP0_r, hf0, hf5,
      hv.fit_ds.of_le (by omega : dsBase + 5 ≤ _),
      hv_scr.of_le (by omega : scratch + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ + numBlk ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp [fpBase]; omega, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_mem⟩ := hp1
  obtain ⟨z₂, he2, ⟨h2_fp, h2_mfr, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 12) (by decide))
      (buildFindPatCode_exec (w := w) (b := b) (τ := τ) (s := s) (P0 := P0)
        (z₁.comap (pzbMap (k := 12) (by decide))) hb (by omega) (by omega)
        (by change z₁.regs PZBuildReg.c1 = b; exact h1_c1)
        (by change z₁.regs PZBuildReg.c2 = τ; exact h1_c2)
        (by change z₁.regs PZBuildReg.c3 = s; exact h1_c3)
        (by change z₁.regs PZBuildReg.c4 = P0; exact h1_c4)
        (by change Fits w (z₁.regs PZBuildReg.c0 + 2 ^ ((τ + s) * b))
            rw [h1_c0]; exact hv_scr))
  change ∀ W < 2 ^ ((τ + s) * b), z₂.mem (z₁.regs PZBuildReg.c0 + W) = findPatFn b τ s P0 W
    at h2_fp
  change ∀ a, a < z₁.regs PZBuildReg.c0 ∨ z₁.regs PZBuildReg.c0 + 2 ^ ((τ + s) * b) ≤ a →
    z₂.mem a = z₁.mem a at h2_mfr
  rw [h1_c0] at h2_fp h2_mfr
  have h2_low : ∀ r : Fin 53, r.val < 15 → z₂.regs r = z.regs r := fun r hr ↦
    (h2_rfr r (pzbMap_ne_low (k := 12) (by decide) r hr)).trans (h1_fr r hr)
  have hp3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rA; PZBuildReg.c1 ← PZBuildReg.rN;
      PZBuildReg.c2 ← PZBuildReg.rB; PZBuildReg.c3 ← PZBuildReg.rTau;
      PZBuildReg.c4 ← PZBuildReg.rS; PZBuildReg.c5 ← PZBuildReg.rP0;
      PZBuildReg.c7 ← PZBuildReg.rScratch + PZBuildReg.rTau;
      PZBuildReg.c7 ← PZBuildReg.c7 + PZBuildReg.rTau;
      PZBuildReg.c6 ← PZBuildReg.c7 + PZBuildReg.rNumBlk ]) z₂ z₃ 9 ∧
      (∀ r : Fin 53, r.val < 15 → z₃.regs r = z.regs r) ∧
      z₃.regs PZBuildReg.c0 = ptrA ∧ z₃.regs PZBuildReg.c1 = n ∧ z₃.regs PZBuildReg.c2 = b ∧
      z₃.regs PZBuildReg.c3 = τ ∧ z₃.regs PZBuildReg.c4 = s ∧ z₃.regs PZBuildReg.c5 = P0 ∧
      z₃.regs PZBuildReg.c6 = fpBase ∧ z₃.regs PZBuildReg.c7 = occBase ∧ z₃.mem = z₂.mem := by
    clear he1 he2 h2_rfr hA
    have h2_a := (h2_low _ (by decide)).trans hA_r
    have h2_n := (h2_low _ (by decide)).trans hN
    have h2_b := (h2_low _ (by decide)).trans hB
    have h2_t := (h2_low _ (by decide)).trans hT
    have h2_s := (h2_low _ (by decide)).trans hS_r
    have h2_p0 := (h2_low _ (by decide)).trans hP0_r
    have h2_scr := (h2_low _ (by decide)).trans hScr_r
    have h2_nb := (h2_low _ (by decide)).trans hNB_r
    refine WP.exists_execWithin ?_
    wram_exec [h2_a, h2_n, h2_b, h2_t, h2_s, h2_p0, h2_scr, h2_nb,
      hv_scr.of_le (by omega : scratch + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ + numBlk ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp [fpBase]; omega, by wram_simp [occBase]; omega, rfl⟩
    have h := h2_low r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨z₃, he3, h3_fr, h3_c0, h3_c1, h3_c2, h3_c3, h3_c4, h3_c5, h3_c6, h3_c7, h3_mem⟩ := hp3
  have hA_z3 : Block.HoldsList ptrA (packString b τ S) z₃.mem :=
    hA.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; change a < ptrA + (n + τ - 1) / τ at ha2
      rw [h3_mem, h2_mfr a (by omega), h1_mem, Function.update_of_ne (by omega : a ≠ dsBase + 5)]
  obtain ⟨z₄, he4, ⟨h4_occ, h4_mfr, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 34) (by decide))
      (findBlockOccsCode_exec (w := w) (b := b) (τ := τ) (s := s) (S := S)
        (z₃.comap (pzbMap (k := 34) (by decide))) hτ h2τ hb rfl hS
        (by change z₃.regs PZBuildReg.c1 = n; exact h3_c1)
        (by change z₃.regs PZBuildReg.c2 = b; exact h3_c2)
        (by change z₃.regs PZBuildReg.c3 = τ; exact h3_c3)
        (by change z₃.regs PZBuildReg.c4 = s; exact h3_c4)
        (by change z₃.regs PZBuildReg.c5 = P0; exact h3_c5)
        (by change Block.HoldsList (z₃.regs PZBuildReg.c0) _ z₃.mem; rwa [h3_c0])
        (by intro W hW; change z₃.mem (z₃.regs PZBuildReg.c6 + W) = _
            rw [h3_c6, h3_mem]; exact h2_fp W hW)
        (by change Fits w (z₃.regs PZBuildReg.c0 + _); rw [h3_c0]; exact hv.fit_A)
        (by change Fits w (z₃.regs PZBuildReg.c6 + _); rw [h3_c6]; exact hv_scr)
        (by change Fits w (z₃.regs PZBuildReg.c7 + numBlk); rw [h3_c7]
            exact hv_scr.of_le (by omega))
        hv.fit_n
        (by change z₃.regs PZBuildReg.c0 + (n + τ - 1) / τ ≤ z₃.regs PZBuildReg.c7 ∨
              z₃.regs PZBuildReg.c7 + numBlk ≤ z₃.regs PZBuildReg.c0
            rw [h3_c0, h3_c7]; omega)
        (by change z₃.regs PZBuildReg.c6 + _ ≤ z₃.regs PZBuildReg.c7 ∨
              z₃.regs PZBuildReg.c7 + numBlk ≤ z₃.regs PZBuildReg.c6
            rw [h3_c6, h3_c7]; omega))
  change BlockOccsHolds (z₃.regs PZBuildReg.c7) τ s S z₄.mem at h4_occ
  change ∀ a, a < z₃.regs PZBuildReg.c7 ∨ z₃.regs PZBuildReg.c7 + numBlk ≤ a → z₄.mem a = z₃.mem a
    at h4_mfr
  rw [h3_c7] at h4_occ
  rw [h3_c7, h3_mem] at h4_mfr
  have heAll : ExecWithin w pzBuildBranch1OccsCode z z₄
      (25 * 2 ^ ((τ + s) * b) + 140 * numBlk + 60 * τ + 70) :=
    (he1.seq (he2.seq (he3.seq he4))).mono (by dsimp only [numBlk, n, s]; omega)
  have h4_low : ∀ r : Fin 53, r.val < 15 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (pzbMap_ne_low (k := 34) (by decide) r hr)).trans (h3_fr r hr)
  clear he1 he2 he3 he4 h2_rfr h4_rfr hA hA_z3 h2_fp
  refine ⟨z₄, heAll, h4_low, h4_occ,
    by rw [h4_mfr (dsBase + 5) (by omega), h2_mfr (dsBase + 5) (by omega), h1_mem,
           Function.update_self],
    fun a h5 ha ↦ by
      rw [h4_mfr a (by omega), h2_mfr a (by omega), h1_mem, Function.update_of_ne h5]⟩

private theorem pzBuildBranch1SparseZCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ}
    {S : List ℕ} (z : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hbr1 : τ / 3 < minPeriod (S.take τ))
    (hDs : z.regs PZBuildReg.rDs = dsBase) (hA_r : z.regs PZBuildReg.rA = ptrA)
    (hN : z.regs PZBuildReg.rN = S.length) (hB : z.regs PZBuildReg.rB = b)
    (hT : z.regs PZBuildReg.rTau = τ)
    (hArr_r : z.regs PZBuildReg.rArr = ptrArr) (hScr_r : z.regs PZBuildReg.rScratch = scratch)
    (hS_r : z.regs PZBuildReg.rS = τ / 3)
    (hNB_r : z.regs PZBuildReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hP0_r : z.regs PZBuildReg.rP0 = packChunk b S 0 τ)
    (hm0 : z.mem (dsBase + 0) = S.length) (hm1 : z.mem (dsBase + 1) = b)
    (hm2 : z.mem (dsBase + 2) = τ) (hm3 : z.mem (dsBase + 3) = τ / 3)
    (hm4 : z.mem (dsBase + 4) = packChunk b S 0 τ)
    (hm6 : z.mem (dsBase + 6) = minPeriod (S.take τ))
    (hm7 : z.mem (dsBase + 7) = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hm9 : z.mem (dsBase + 9) = ptrA) (hm10 : z.mem (dsBase + 10) = ptrFd)
    (hm11 : z.mem (dsBase + 11) = ptrArr)
    (hA : Block.HoldsList ptrA (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (ptrFd + d) = firstDiffFn b τ d) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    let occBase := scratch + 2 * τ
    ∃ z₆, ExecWithin w pzBuildBranch1SparseZCode z z₆
        (25 * 2 ^ ((τ + s) * b) + 560 * numBlk + 120 * (S.length / τ) + 60 * τ + 110) ∧
      (∀ r : Fin 53, r.val < 15 → z₆.regs r = z.regs r) ∧
      BlockOccsHolds occBase τ s S z₆.mem ∧
      PackedZRepPrefix dsBase b τ S.length S z₆.mem ∧
      z₆.mem (dsBase + 9) = ptrA ∧ z₆.mem (dsBase + 10) = ptrFd ∧ z₆.mem (dsBase + 11) = ptrArr ∧
      (∀ a, a ≠ dsBase + 5 → (a < ptrArr ∨ ptrArr + numBlk ≤ a) →
        (a < occBase ∨ occBase + numBlk + 2 ^ ((τ + s) * b) ≤ a) → z₆.mem a = z.mem a) := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set occBase := scratch + 2 * τ
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hpow_fd : 0 < 2 ^ (τ * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_scr : Fits w (scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b)) := hv.fit_scr
  have hv_ds_scr : dsBase + 12 ≤ scratch ∨
      scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ dsBase := hv.disj_ds_scr
  have hv_ds_arr : dsBase + 12 ≤ ptrArr ∨ ptrArr + 2 * numBlk ≤ dsBase := hv.disj_ds_arr
  have hv_arr_A : ptrArr + 2 * numBlk ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ ptrArr := hv.disj_arr_A
  have hv_arr_fd : ptrArr + 2 * numBlk ≤ ptrFd ∨ ptrFd + 2 ^ (τ * b) ≤ ptrArr := hv.disj_arr_fd
  have hv_arr_scr : ptrArr + 2 * numBlk ≤ scratch ∨
      scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrArr := hv.disj_arr_scr
  have hv_scr_A : scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrA ∨
      ptrA + (n + τ - 1) / τ ≤ scratch := hv.disj_scr_A
  have hv_scr_fd : scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ ptrFd ∨
      ptrFd + 2 ^ (τ * b) ≤ scratch := hv.disj_scr_fd
  have hmode0 : (if τ / 3 < minPeriod (S.take τ) then 0
      else if maxPeriodPrefixLen S (minPeriod (S.take τ)) = S.length then 1 else 2) = 0 := by
    simp only [show τ / 3 < minPeriod (S.take τ) from hbr1, ↓reduceIte]
  obtain ⟨z₄, heOcc, h4_low, h4_occ, h4_m5, h4_mfr⟩ :=
    pzBuildBranch1OccsCode_exec z hv hDs hA_r hN hB hT hScr_r hS_r hNB_r hP0_r hA
  change ∀ a, a ≠ dsBase + 5 → (a < occBase ∨ occBase + numBlk + 2 ^ ((τ + s) * b) ≤ a) →
    z₄.mem a = z.mem a at h4_mfr
  have hp5 : ∃ z₅, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rDs;
      PZBuildReg.c1 ← PZBuildReg.rScratch + PZBuildReg.rTau;
      PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.rTau;
      PZBuildReg.c2 ← PZBuildReg.rN; PZBuildReg.c3 ← PZBuildReg.rTau;
      PZBuildReg.c4 ← PZBuildReg.rArr ]) z₄ z₅ 6 ∧
      (∀ r : Fin 53, r.val < 15 → z₅.regs r = z.regs r) ∧
      z₅.regs PZBuildReg.c0 = dsBase ∧ z₅.regs PZBuildReg.c1 = occBase ∧
      z₅.regs PZBuildReg.c2 = n ∧ z₅.regs PZBuildReg.c3 = τ ∧
      z₅.regs PZBuildReg.c4 = ptrArr ∧ z₅.mem = z₄.mem := by
    clear heOcc hA
    have h4_ds := (h4_low _ (by decide)).trans hDs
    have h4_scr := (h4_low _ (by decide)).trans hScr_r
    have h4_t := (h4_low _ (by decide)).trans hT
    have h4_n := (h4_low _ (by decide)).trans hN
    have h4_arr := (h4_low _ (by decide)).trans hArr_r
    refine WP.exists_execWithin ?_
    wram_exec [h4_ds, h4_scr, h4_t, h4_n, h4_arr,
      hv_scr.of_le (by omega : scratch + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp [occBase]; omega, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
    have h := h4_low r hr
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨z₅, he5, h5_fr, h5_c0, h5_c1, h5_c2, h5_c3, h5_c4, h5_mem⟩ := hp5
  have h5_hdr : ∀ d < 12, d ≠ 5 → z₅.mem (dsBase + d) = z.mem (dsBase + d) := fun d hd h5 ↦ by
    clear heOcc he5; rw [h5_mem, h4_mfr (dsBase + d) (by omega) (by omega)]
  have h5_arr_mem : z₅.mem (dsBase + 11) = ptrArr := (h5_hdr 11 (by omega) (by omega)).trans hm11
  have h5_rep0 : PackedZRepPrefix dsBase b τ 0 S z₅.mem := by
    clear heOcc he5
    refine ⟨hτ, h2τ, hb, hS,
      (h5_hdr 0 (by omega) (by omega)).trans hm0, (h5_hdr 1 (by omega) (by omega)).trans hm1,
      (h5_hdr 2 (by omega) (by omega)).trans hm2, (h5_hdr 3 (by omega) (by omega)).trans hm3,
      (h5_hdr 4 (by omega) (by omega)).trans hm4, (h5_mem ▸ h4_m5).trans hmode0.symm,
      (h5_hdr 6 (by omega) (by omega)).trans hm6, (h5_hdr 7 (by omega) (by omega)).trans hm7,
      ?_, ?_, fun _ _ _ h ↦ by omega, fun h2 ↦ by rw [hmode0] at h2; omega⟩
    · rw [(h5_hdr 9 (by omega) (by omega)).trans hm9]
      exact hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2; change a < ptrA + (n + τ - 1) / τ at ha2
        have : dsBase + 12 ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ dsBase := hv.disj_ds_A
        rw [h5_mem, h4_mfr a (by omega) (by omega)]
    · intro d hd
      rw [(h5_hdr 10 (by omega) (by omega)).trans hm10]
      have h1 := hv.disj_ds_fd
      rw [h5_mem, h4_mfr (ptrFd + d) (by omega) (by omega)]
      exact hFd d hd
  have h5_fit : PackedZFits w dsBase b τ S z₅.mem :=
    ⟨hv.fit_ds, hv.fit_n.of_le (by omega),
     ((h5_hdr 9 (by omega) (by omega)).trans hm9).symm ▸ hv.fit_A,
     ((h5_hdr 10 (by omega) (by omega)).trans hm10).symm ▸ hv.fit_fd,
     h5_arr_mem.symm ▸ hv.fit_arr⟩
  obtain ⟨z₆, he6, ⟨h6_rep, h6_mfr, _⟩, h6_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 34) (by decide))
      (branch1SparseZCode_exec (w := w) (dsBase := dsBase) (occPos := occBase) (b := b) (τ := τ)
        (S := S) (z₅.comap (pzbMap (k := 34) (by decide))) hbr1 h5_rep0 h5_fit
        (h5_mem.symm ▸ h4_occ)
        (by change z₅.regs PZBuildReg.c0 = dsBase; exact h5_c0)
        (by change z₅.regs PZBuildReg.c1 = occBase; exact h5_c1)
        (by change z₅.regs PZBuildReg.c2 = n; exact h5_c2)
        (by change z₅.regs PZBuildReg.c3 = τ; exact h5_c3)
        (by change z₅.regs PZBuildReg.c4 = z₅.mem (dsBase + 11); rw [h5_c4, h5_arr_mem])
        (by change Fits w (occBase + numBlk); exact hv_scr.of_le (by omega))
        (by simp only [Data.comap_mem, h5_arr_mem]; dsimp only [numBlk, n, s] at hv_ds_arr; omega)
        (by simp only [Data.comap_mem, (h5_hdr 9 (by omega) (by omega)).trans hm9, h5_arr_mem]
            dsimp only [numBlk, n, s] at hv_arr_A; omega)
        (by simp only [Data.comap_mem, (h5_hdr 10 (by omega) (by omega)).trans hm10, h5_arr_mem]
            dsimp only [numBlk, n, s] at hv_arr_fd; omega)
        (by simp only [Data.comap_mem, h5_arr_mem]
            dsimp only [occBase, numBlk, n, s] at hv_arr_scr hpow_scr ⊢; omega))
  change PackedZRepPrefix dsBase b τ n S z₆.mem at h6_rep
  change ∀ a, a < z₅.mem (dsBase + 11) ∨ z₅.mem (dsBase + 11) + numBlk ≤ a → z₆.mem a = z₅.mem a
    at h6_mfr
  rw [h5_arr_mem] at h6_mfr
  have h6_low : ∀ r : Fin 53, r.val < 15 → z₆.regs r = z.regs r := fun r hr ↦
    (h6_rfr r (pzbMap_ne_low (k := 34) (by decide) r hr)).trans (h5_fr r hr)
  have heAll : ExecWithin w pzBuildBranch1SparseZCode z z₆
      (25 * 2 ^ ((τ + s) * b) + 560 * numBlk + 120 * (n / τ) + 60 * τ + 110) :=
    (heOcc.seq (he5.seq he6)).mono (by dsimp only [numBlk, n, s]; omega)
  clear heOcc he5 he6 h6_rfr hA h5_rep0
  have h6_occ : BlockOccsHolds occBase τ s S z₆.mem := fun k hk ↦ by
    have hread : z₆.mem (occBase + k) = z₄.mem (occBase + k) := by
      rw [h6_mfr _ (by change k < numBlk at hk; omega), h5_mem]
    simpa only [hread] using h4_occ k hk
  refine ⟨z₆, heAll, h6_low, h6_occ, h6_rep,
    by rw [h6_mfr _ (by omega), (h5_hdr 9 (by omega) (by omega)).trans hm9],
    by rw [h6_mfr _ (by omega), (h5_hdr 10 (by omega) (by omega)).trans hm10],
    by rw [h6_mfr _ (by omega), h5_arr_mem],
    fun a h5 harr hocc ↦ by rw [h6_mfr a harr, h5_mem, h4_mfr a h5 hocc]⟩

private theorem pzBuildBranch1Code_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ} {S : List ℕ}
    (z : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hbr1 : τ / 3 < minPeriod (S.take τ))
    (hDs : z.regs PZBuildReg.rDs = dsBase) (hA_r : z.regs PZBuildReg.rA = ptrA)
    (hN : z.regs PZBuildReg.rN = S.length) (hB : z.regs PZBuildReg.rB = b)
    (hT : z.regs PZBuildReg.rTau = τ)
    (hArr_r : z.regs PZBuildReg.rArr = ptrArr) (hScr_r : z.regs PZBuildReg.rScratch = scratch)
    (hS_r : z.regs PZBuildReg.rS = τ / 3)
    (hNB_r : z.regs PZBuildReg.rNumBlk = (S.length + τ / 3 - 1) / (τ / 3))
    (hP0_r : z.regs PZBuildReg.rP0 = packChunk b S 0 τ)
    (hm0 : z.mem (dsBase + 0) = S.length) (hm1 : z.mem (dsBase + 1) = b)
    (hm2 : z.mem (dsBase + 2) = τ) (hm3 : z.mem (dsBase + 3) = τ / 3)
    (hm4 : z.mem (dsBase + 4) = packChunk b S 0 τ)
    (hm6 : z.mem (dsBase + 6) = minPeriod (S.take τ))
    (hm7 : z.mem (dsBase + 7) = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hm9 : z.mem (dsBase + 9) = ptrA) (hm10 : z.mem (dsBase + 10) = ptrFd)
    (hm11 : z.mem (dsBase + 11) = ptrArr)
    (hA : Block.HoldsList ptrA (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (ptrFd + d) = firstDiffFn b τ d) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w pzBuildBranch1Code z y
        (25 * 2 ^ ((τ + s) * b) + 600 * numBlk + 120 * (S.length / τ) + 65 * τ + 150) ∧
      PackedZRep dsBase b τ S y.mem ∧
      PackedZFits w dsBase b τ S y.mem ∧
      y.mem (dsBase + 9) = ptrA ∧ y.mem (dsBase + 10) = ptrFd ∧ y.mem (dsBase + 11) = ptrArr ∧
      (∀ a, ¬ pzBuildWritable dsBase ptrArr scratch b τ S a → y.mem a = z.mem a) := by
  set n := S.length
  set s := τ / 3
  set numBlk := (n + s - 1) / s
  set occBase := scratch + 2 * τ
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hpow_scr : 0 < 2 ^ ((τ + s) * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_scr : Fits w (scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b)) := hv.fit_scr
  have hv_arr : Fits w (ptrArr + 2 * numBlk) := hv.fit_arr
  have hv_ds_arr : dsBase + 12 ≤ ptrArr ∨ ptrArr + 2 * numBlk ≤ dsBase := hv.disj_ds_arr
  have hmode0 : (if τ / 3 < minPeriod (S.take τ) then 0
      else if maxPeriodPrefixLen S (minPeriod (S.take τ)) = S.length then 1 else 2) = 0 := by
    simp only [show τ / 3 < minPeriod (S.take τ) from hbr1, ↓reduceIte]
  obtain ⟨z₆, heSZ, h6_low, h6_occ, h6_rep, h6_pA, h6_pFd, h6_pArr, h6_mfr⟩ :=
    pzBuildBranch1SparseZCode_exec z hv hbr1 hDs hA_r hN hB hT hArr_r hScr_r hS_r hNB_r hP0_r
      hm0 hm1 hm2 hm3 hm4 hm6 hm7 hm9 hm10 hm11 hA hFd
  change ∀ a, a ≠ dsBase + 5 → (a < ptrArr ∨ ptrArr + numBlk ≤ a) →
    (a < occBase ∨ occBase + numBlk + 2 ^ ((τ + s) * b) ≤ a) → z₆.mem a = z.mem a at h6_mfr
  have hp7 : ∃ z₇, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rDs;
      PZBuildReg.c1 ← PZBuildReg.rScratch + PZBuildReg.rTau;
      PZBuildReg.c1 ← PZBuildReg.c1 + PZBuildReg.rTau;
      PZBuildReg.c2 ← PZBuildReg.rArr; PZBuildReg.c3 ← PZBuildReg.rN;
      PZBuildReg.c4 ← PZBuildReg.rNumBlk ]) z₆ z₇ 6 ∧
      z₇.regs PZBuildReg.c0 = dsBase ∧ z₇.regs PZBuildReg.c1 = occBase ∧
      z₇.regs PZBuildReg.c2 = ptrArr ∧ z₇.regs PZBuildReg.c3 = n ∧
      z₇.regs PZBuildReg.c4 = numBlk ∧ z₇.mem = z₆.mem := by
    clear heSZ hA
    have h6_ds := (h6_low _ (by decide)).trans hDs
    have h6_scr := (h6_low _ (by decide)).trans hScr_r
    have h6_t := (h6_low _ (by decide)).trans hT
    have h6_arr := (h6_low _ (by decide)).trans hArr_r
    have h6_n := (h6_low _ (by decide)).trans hN
    have h6_nb := (h6_low _ (by decide)).trans hNB_r
    refine WP.exists_execWithin ?_
    wram_exec [h6_ds, h6_scr, h6_t, h6_arr, h6_n, h6_nb,
      hv_scr.of_le (by omega : scratch + τ ≤ _),
      hv_scr.of_le (by omega : scratch + τ + τ ≤ _)]
    exact ⟨by wram_simp, by wram_simp [occBase]; omega, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
  obtain ⟨z₇, he7, h7_c0, h7_c1, h7_c2, h7_c3, h7_c4, h7_mem⟩ := hp7
  have h7_occZ : ∀ L, 1 ≤ L → L + τ ≤ n → S.take τ <+: S.drop L →
      z₇.mem (ptrArr + L / s) = List.lcpLen S (S.drop L) := fun L hL1 hLτ hp ↦ by
    clear heSZ he7
    rw [h7_mem, ← h6_pArr]
    exact h6_rep.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hmode0 L hL1 (by omega) hLτ hp
  obtain ⟨y, he8, ⟨hy_mp, hy_mfr⟩, _⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 14) (by decide))
      (branch1TruncPeriodCode_exec (w := w) (dsBase := dsBase) (occPos := occBase) (arr := ptrArr)
        (τ := τ) (s := s) (S := S) (z₇.comap (pzbMap (k := 14) (by decide))) hτ h2τ rfl hbr1
        (h7_mem.symm ▸ h6_occ) h7_occZ
        (by change z₇.regs PZBuildReg.c0 = dsBase; exact h7_c0)
        (by change z₇.regs PZBuildReg.c1 = occBase; exact h7_c1)
        (by change z₇.regs PZBuildReg.c2 = ptrArr; exact h7_c2)
        (by change z₇.regs PZBuildReg.c3 = n; exact h7_c3)
        (by change z₇.regs PZBuildReg.c4 = numBlk; exact h7_c4)
        hv.fit_ds (hv.fit_n.of_le (by omega))
        (by change Fits w (occBase + numBlk); exact hv_scr.of_le (by omega))
        (by change Fits w (ptrArr + numBlk); exact hv_arr.of_le (by omega)))
  change y.mem (dsBase + 8) = _ at hy_mp
  change ∀ a, a ≠ dsBase + 8 → y.mem a = z₇.mem a at hy_mfr
  have heAll : ExecWithin w pzBuildBranch1Code z y
      (25 * 2 ^ ((τ + s) * b) + 600 * numBlk + 120 * (n / τ) + 65 * τ + 150) :=
    (heSZ.seq (he7.seq he8)).mono (by dsimp only [numBlk, n, s]; omega)
  clear heSZ he7 he8 hA h6_occ h7_occZ
  have hy_hdr : ∀ d < 12, d ≠ 8 → y.mem (dsBase + d) = z₆.mem (dsBase + d) := fun d hd h8 ↦ by
    rw [hy_mfr _ (by omega), h7_mem]
  have hy_rep_pre : PackedZRepPrefix dsBase b τ n S y.mem := by
    obtain ⟨_, _, _, _, hm0', hm1', hm2', hm3', hm4', hm5', hm6', hm7', hA', hFd', hm0_ok, _⟩ :=
      h6_rep
    refine ⟨hτ, h2τ, hb, hS,
      (hy_hdr 0 (by omega) (by omega)).trans hm0', (hy_hdr 1 (by omega) (by omega)).trans hm1',
      (hy_hdr 2 (by omega) (by omega)).trans hm2', (hy_hdr 3 (by omega) (by omega)).trans hm3',
      (hy_hdr 4 (by omega) (by omega)).trans hm4', (hy_hdr 5 (by omega) (by omega)).trans hm5',
      (hy_hdr 6 (by omega) (by omega)).trans hm6', (hy_hdr 7 (by omega) (by omega)).trans hm7',
      ?_, ?_, fun h0 L hL1 hLn hLτ hp ↦ by
        have hLdiv : L / s < numBlk := by
          have : L / s ≤ (n - 1) / s := Nat.div_le_div_right (by omega)
          have h1 : n - 1 + s = n + s - 1 := by omega
          have h2 : (n - 1 + s) / s = (n - 1) / s + 1 := Nat.add_div_right _ (by omega : 0 < s)
          rw [h1] at h2; omega
        have hLdiv_nn : 0 ≤ L / s := Nat.zero_le _
        rw [(hy_hdr 11 (by omega) (by omega)).trans h6_pArr,
          hy_mfr _ (by change ptrArr + L / s ≠ dsBase + 8; omega), h7_mem, ← h6_pArr]
        exact hm0_ok h0 L hL1 hLn hLτ hp,
      fun h2 ↦ by rw [hmode0] at h2; omega⟩
    · rw [(hy_hdr 9 (by omega) (by omega)).trans h6_pA]
      rw [h6_pA] at hA'
      exact hA'.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2; have := hv.disj_ds_A
        rw [hy_mfr a (by omega), h7_mem]
    · intro d hd
      rw [(hy_hdr 10 (by omega) (by omega)).trans h6_pFd,
        hy_mfr _ (by have := hv.disj_ds_fd; omega), h7_mem, ← h6_pFd]
      exact hFd' d hd
  have hy_pA : y.mem (dsBase + 9) = ptrA := (hy_hdr 9 (by omega) (by omega)).trans h6_pA
  have hy_pFd : y.mem (dsBase + 10) = ptrFd := (hy_hdr 10 (by omega) (by omega)).trans h6_pFd
  have hy_pArr : y.mem (dsBase + 11) = ptrArr := (hy_hdr 11 (by omega) (by omega)).trans h6_pArr
  have hy_fit : PackedZFits w dsBase b τ S y.mem :=
    ⟨hv.fit_ds, hv.fit_n.of_le (by omega), hy_pA.symm ▸ hv.fit_A, hy_pFd.symm ▸ hv.fit_fd,
     hy_pArr.symm ▸ hv.fit_arr⟩
  refine ⟨y, heAll, ⟨hy_rep_pre, hy_mp⟩, hy_fit, hy_pA, hy_pFd, hy_pArr, fun a ha ↦ ?_⟩
  rw [pzBuildWritable_iff] at ha; change ¬ ((dsBase ≤ a ∧ a < dsBase + 12) ∨
    (ptrArr ≤ a ∧ a < ptrArr + 2 * numBlk) ∨
    (scratch ≤ a ∧ a < scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b))) at ha
  rw [hy_mfr a (by omega), h7_mem, h6_mfr a (by omega) (by omega) (by omega)]

/-! ## Branch 2 Mode 2 sub-proofs -/

private theorem pzBuildBr2M2BreaksZCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ}
    {S : List ℕ} (z : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hDs : z.regs PZBuildReg.rDs = dsBase) (hA_r : z.regs PZBuildReg.rA = ptrA)
    (hN : z.regs PZBuildReg.rN = S.length) (hB : z.regs PZBuildReg.rB = b)
    (hT : z.regs PZBuildReg.rTau = τ) (hFd_r : z.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : z.regs PZBuildReg.rArr = ptrArr)
    (hQ_r : z.regs PZBuildReg.rQ = minPeriod (S.take τ))
    (hm0 : z.mem (dsBase + 0) = S.length) (hm1 : z.mem (dsBase + 1) = b)
    (hm2 : z.mem (dsBase + 2) = τ) (hm3 : z.mem (dsBase + 3) = τ / 3)
    (hm4 : z.mem (dsBase + 4) = packChunk b S 0 τ)
    (hm6 : z.mem (dsBase + 6) = minPeriod (S.take τ))
    (hm7 : z.mem (dsBase + 7) = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hm9 : z.mem (dsBase + 9) = ptrA) (hm10 : z.mem (dsBase + 10) = ptrFd)
    (hm11 : z.mem (dsBase + 11) = ptrArr)
    (hA : Block.HoldsList ptrA (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (ptrFd + d) = firstDiffFn b τ d) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    let q := minPeriod (S.take τ)
    ∃ z₄, ExecWithin w pzBuildBr2M2BreaksZCode z z₄
        (680 * numBlk + 120 * (S.length / τ) + 40 * τ + 90) ∧
      (∀ r : Fin 53, r.val < 14 → z₄.regs r = z.regs r) ∧
      z₄.regs PZBuildReg.rLastBrk = lastBreakFn S q ∧
      PackedZRepPrefix dsBase b τ S.length S z₄.mem ∧
      z₄.mem (dsBase + 9) = ptrA ∧ z₄.mem (dsBase + 10) = ptrFd ∧
      z₄.mem (dsBase + 11) = ptrArr ∧
      (∀ a, a ≠ dsBase + 5 → (a < ptrArr ∨ ptrArr + 2 * numBlk ≤ a) → z₄.mem a = z.mem a) := by
  set n := S.length
  set s := τ / 3
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hq_pos : 0 < q := minPeriod_pos (by simp only [List.length_take]; omega)
  have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
    simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
  have hf2 : Fits w 2 := hv.fit_ds.of_le (by omega)
  have hf5 : Fits w 5 := hv.fit_ds.of_le (by omega)
  have hpow_fd : 0 < 2 ^ (τ * b) := by positivity
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_arr : Fits w (ptrArr + 2 * numBlk) := hv.fit_arr
  have hv_ds_arr : dsBase + 12 ≤ ptrArr ∨ ptrArr + 2 * numBlk ≤ dsBase := hv.disj_ds_arr
  have hv_ds_A : dsBase + 12 ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ dsBase := hv.disj_ds_A
  have hv_arr_A : ptrArr + 2 * numBlk ≤ ptrA ∨ ptrA + (n + τ - 1) / τ ≤ ptrArr := hv.disj_arr_A
  have hv_arr_fd : ptrArr + 2 * numBlk ≤ ptrFd ∨ ptrFd + 2 ^ (τ * b) ≤ ptrArr := hv.disj_arr_fd
  have hp1 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← #5; PZBuildReg.c0 ← PZBuildReg.rDs + PZBuildReg.c0;
      PZBuildReg.c1 ← #2; *PZBuildReg.c0 ← PZBuildReg.c1;
      PZBuildReg.c0 ← PZBuildReg.rA; PZBuildReg.c1 ← PZBuildReg.rN;
      PZBuildReg.c2 ← PZBuildReg.rB; PZBuildReg.c3 ← PZBuildReg.rTau;
      PZBuildReg.c4 ← PZBuildReg.rQ; PZBuildReg.c5 ← PZBuildReg.rFdTbl;
      PZBuildReg.c6 ← PZBuildReg.rArr ]) z z₁ 11 ∧
      (∀ r : Fin 53, r.val < 15 → z₁.regs r = z.regs r) ∧
      z₁.regs PZBuildReg.c0 = ptrA ∧ z₁.regs PZBuildReg.c1 = n ∧ z₁.regs PZBuildReg.c2 = b ∧
      z₁.regs PZBuildReg.c3 = τ ∧ z₁.regs PZBuildReg.c4 = q ∧ z₁.regs PZBuildReg.c5 = ptrFd ∧
      z₁.regs PZBuildReg.c6 = ptrArr ∧ z₁.mem = Function.update z.mem (dsBase + 5) 2 := by
    refine WP.exists_execWithin ?_
    wram_exec [hDs, hA_r, hN, hB, hT, hQ_r, hFd_r, hArr_r, hf2, hf5,
      hv.fit_ds.of_le (by omega : dsBase + 5 ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp⟩
    repeat first
      | rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
      | rw [Data.write_regs]
  obtain ⟨z₁, he1, h1_fr, h1_c0, h1_c1, h1_c2, h1_c3, h1_c4, h1_c5, h1_c6, h1_mem⟩ := hp1
  have hA_z1 : Block.HoldsList ptrA (packString b τ S) z₁.mem :=
    hA.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2; have := hv.disj_ds_A
      rw [h1_mem, Function.update_of_ne (by omega : a ≠ dsBase + 5)]
  have hFd_z1 : ∀ d < 2 ^ (τ * b), z₁.mem (ptrFd + d) = firstDiffFn b τ d := fun d hd ↦ by
    have := hv.disj_ds_fd
    rw [h1_mem, Function.update_of_ne (by omega : ptrFd + d ≠ dsBase + 5)]; exact hFd d hd
  obtain ⟨z₂, he2, ⟨h2_nb, h2_lb, h2_mfr, _⟩, h2_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 34) (by decide))
      (br2NextBreakCode_exec (w := w) (b := b) (τ := τ) (q := q) (S := S)
        (z₁.comap (pzbMap (k := 34) (by decide))) hτ h2τ hb hq_pos hq_le hm0_lt hS
        (by change z₁.regs PZBuildReg.c1 = n; exact h1_c1)
        (by change z₁.regs PZBuildReg.c2 = b; exact h1_c2)
        (by change z₁.regs PZBuildReg.c3 = τ; exact h1_c3)
        (by change z₁.regs PZBuildReg.c4 = q; exact h1_c4)
        (by change Block.HoldsList (z₁.regs PZBuildReg.c0) _ z₁.mem; rwa [h1_c0])
        (by intro d hd; change z₁.mem (z₁.regs PZBuildReg.c5 + d) = _
            rw [h1_c5]; exact hFd_z1 d hd)
        (by change Fits w (z₁.regs PZBuildReg.c0 + _); rw [h1_c0]; exact hv.fit_A)
        (by change Fits w (z₁.regs PZBuildReg.c5 + _); rw [h1_c5]; exact hv.fit_fd)
        (by change Fits w (z₁.regs PZBuildReg.c6 + numBlk); rw [h1_c6]
            exact hv_arr.of_le (by omega))
        (hv.fit_n.of_le (by omega))
        (by change z₁.regs PZBuildReg.c0 + (n + τ - 1) / τ ≤ z₁.regs PZBuildReg.c6 ∨
              z₁.regs PZBuildReg.c6 + numBlk ≤ z₁.regs PZBuildReg.c0
            rw [h1_c0, h1_c6]; omega)
        (by change z₁.regs PZBuildReg.c5 + _ ≤ z₁.regs PZBuildReg.c6 ∨
              z₁.regs PZBuildReg.c6 + numBlk ≤ z₁.regs PZBuildReg.c5
            rw [h1_c5, h1_c6]; omega))
  change ∀ k < numBlk, z₂.mem (z₁.regs PZBuildReg.c6 + k) = nextBreakFn S q s k at h2_nb
  change z₂.regs PZBuildReg.c7 = lastBreakFn S q at h2_lb
  change ∀ a, a < z₁.regs PZBuildReg.c6 ∨ z₁.regs PZBuildReg.c6 + numBlk ≤ a → z₂.mem a = z₁.mem a
    at h2_mfr
  rw [h1_c6] at h2_nb h2_mfr
  have h2_low : ∀ r : Fin 53, r.val < 15 → z₂.regs r = z.regs r := fun r hr ↦
    (h2_rfr r (pzbMap_ne_low (k := 34) (by decide) r hr)).trans (h1_fr r hr)
  have hp3 : ∃ z₃, ExecWithin (B := .standard) w (ram[
      PZBuildReg.rLastBrk ← PZBuildReg.c7;
      PZBuildReg.c0 ← PZBuildReg.rDs; PZBuildReg.c1 ← PZBuildReg.rN;
      PZBuildReg.c2 ← PZBuildReg.rTau; PZBuildReg.c3 ← PZBuildReg.rArr ]) z₂ z₃ 5 ∧
      (∀ r : Fin 53, r.val < 14 → z₃.regs r = z.regs r) ∧
      z₃.regs PZBuildReg.rLastBrk = lastBreakFn S q ∧
      z₃.regs PZBuildReg.c0 = dsBase ∧ z₃.regs PZBuildReg.c1 = n ∧
      z₃.regs PZBuildReg.c2 = τ ∧ z₃.regs PZBuildReg.c3 = ptrArr ∧ z₃.mem = z₂.mem := by
    clear he1 he2 h2_rfr hA
    have h2_ds := (h2_low _ (by decide)).trans hDs
    have h2_n := (h2_low _ (by decide)).trans hN
    have h2_t := (h2_low _ (by decide)).trans hT
    have h2_arr := (h2_low _ (by decide)).trans hArr_r
    refine WP.exists_execWithin ?_
    wram_exec [h2_lb, h2_ds, h2_n, h2_t, h2_arr]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, rfl⟩
    have h := h2_low r (by omega)
    repeat rw [Data.set_regs, Function.update_of_ne (by intro h'; subst h'; simp +decide at hr)]
    exact h
  obtain ⟨z₃, he3, h3_fr, h3_lb, h3_c0, h3_c1, h3_c2, h3_c3, h3_mem⟩ := hp3
  have h3_hdr : ∀ d < 12, d ≠ 5 → z₃.mem (dsBase + d) = z.mem (dsBase + d) := fun d hd h5 ↦ by
    clear he1 he2 he3
    rw [h3_mem, h2_mfr (dsBase + d) (by omega), h1_mem,
      Function.update_of_ne (by omega : dsBase + d ≠ dsBase + 5)]
  have h3_m5 : z₃.mem (dsBase + 5) = 2 := by
    clear he1 he2 he3; rw [h3_mem, h2_mfr (dsBase + 5) (by omega), h1_mem, Function.update_self]
  have h3_arr_mem : z₃.mem (dsBase + 11) = ptrArr := (h3_hdr 11 (by omega) (by omega)).trans hm11
  have h3_rep0 : PackedZRepPrefix dsBase b τ 0 S z₃.mem := by
    clear he1 he2 he3
    refine ⟨hτ, h2τ, hb, hS,
      (h3_hdr 0 (by omega) (by omega)).trans hm0, (h3_hdr 1 (by omega) (by omega)).trans hm1,
      (h3_hdr 2 (by omega) (by omega)).trans hm2, (h3_hdr 3 (by omega) (by omega)).trans hm3,
      (h3_hdr 4 (by omega) (by omega)).trans hm4, h3_m5.trans hmode_eq.symm,
      (h3_hdr 6 (by omega) (by omega)).trans hm6, (h3_hdr 7 (by omega) (by omega)).trans hm7,
      ?_, ?_, fun h0 ↦ by
        change (if s < q then 0 else if m₀ = n then 1 else 2) = 0 at h0
        rw [hmode_eq] at h0; omega,
      fun _ ↦ ⟨fun k hk ↦ by rw [h3_arr_mem, h3_mem]; exact h2_nb k hk,
               fun _ _ h ↦ by omega⟩⟩
    · rw [(h3_hdr 9 (by omega) (by omega)).trans hm9]
      exact hA.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2; change a < ptrA + (n + τ - 1) / τ at ha2
        rw [h3_mem, h2_mfr a (by omega), h1_mem, Function.update_of_ne (by omega : a ≠ dsBase + 5)]
    · intro d hd
      rw [(h3_hdr 10 (by omega) (by omega)).trans hm10]
      have h1 := hv.disj_ds_fd
      rw [h3_mem, h2_mfr (ptrFd + d) (by omega), h1_mem,
        Function.update_of_ne (by omega : ptrFd + d ≠ dsBase + 5)]
      exact hFd d hd
  have h3_fit : PackedZFits w dsBase b τ S z₃.mem :=
    ⟨hv.fit_ds, hv.fit_n.of_le (by omega),
     ((h3_hdr 9 (by omega) (by omega)).trans hm9).symm ▸ hv.fit_A,
     ((h3_hdr 10 (by omega) (by omega)).trans hm10).symm ▸ hv.fit_fd,
     h3_arr_mem.symm ▸ hv.fit_arr⟩
  obtain ⟨z₄, he4, ⟨h4_rep, h4_mfr, _⟩, h4_rfr⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 36) (by decide))
      (br2SpecialZCode_exec (w := w) (dsBase := dsBase) (b := b) (τ := τ) (S := S)
        (z₃.comap (pzbMap (k := 36) (by decide))) hq_le hm0_lt h3_rep0 h3_fit
        (by change z₃.regs PZBuildReg.c0 = dsBase; exact h3_c0)
        (by change z₃.regs PZBuildReg.c1 = n; exact h3_c1)
        (by change z₃.regs PZBuildReg.c2 = τ; exact h3_c2)
        (by change z₃.regs PZBuildReg.c3 = z₃.mem (dsBase + 11); rw [h3_c3, h3_arr_mem])
        (by simp only [Data.comap_mem, h3_arr_mem]; dsimp only [numBlk, n, s] at hv_ds_arr; omega)
        (by simp only [Data.comap_mem, (h3_hdr 9 (by omega) (by omega)).trans hm9, h3_arr_mem]
            dsimp only [numBlk, n, s] at hv_arr_A; omega)
        (by simp only [Data.comap_mem, (h3_hdr 10 (by omega) (by omega)).trans hm10, h3_arr_mem]
            dsimp only [numBlk, n, s] at hv_arr_fd; omega))
  change PackedZRepPrefix dsBase b τ n S z₄.mem at h4_rep
  change ∀ a, a < z₃.mem (dsBase + 11) + numBlk ∨ z₃.mem (dsBase + 11) + 2 * numBlk ≤ a →
    z₄.mem a = z₃.mem a at h4_mfr
  rw [h3_arr_mem] at h4_mfr
  have heAll : ExecWithin w pzBuildBr2M2BreaksZCode z z₄
      (680 * numBlk + 120 * (n / τ) + 40 * τ + 90) :=
    (he1.seq (he2.seq (he3.seq he4))).mono (by dsimp only [numBlk, n, s]; omega)
  have h4_low : ∀ r : Fin 53, r.val < 14 → z₄.regs r = z.regs r := fun r hr ↦
    (h4_rfr r (pzbMap_ne_low (k := 36) (by decide) r (by omega))).trans (h3_fr r hr)
  have h4_lb : z₄.regs PZBuildReg.rLastBrk = lastBreakFn S q :=
    (h4_rfr _ (pzbMap_ne_low (k := 36) (by decide) _ (by decide))).trans h3_lb
  clear he1 he2 he3 he4 h2_rfr h4_rfr hA hA_z1 h3_rep0
  refine ⟨z₄, heAll, h4_low, h4_lb, h4_rep,
    by rw [h4_mfr (dsBase + 9) (by omega), (h3_hdr 9 (by omega) (by omega)).trans hm9],
    by rw [h4_mfr (dsBase + 10) (by omega), (h3_hdr 10 (by omega) (by omega)).trans hm10],
    by rw [h4_mfr (dsBase + 11) (by omega), h3_arr_mem],
    fun a h5 ha ↦ by
      rw [h4_mfr a (by omega), h3_mem, h2_mfr a (by omega), h1_mem, Function.update_of_ne h5]⟩

private theorem pzBuildBranch2Mode2Code_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ}
    {S : List ℕ} (z : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hq_le : minPeriod (S.take τ) ≤ τ / 3)
    (hm0_lt : maxPeriodPrefixLen S (minPeriod (S.take τ)) < S.length)
    (hDs : z.regs PZBuildReg.rDs = dsBase) (hA_r : z.regs PZBuildReg.rA = ptrA)
    (hN : z.regs PZBuildReg.rN = S.length) (hB : z.regs PZBuildReg.rB = b)
    (hT : z.regs PZBuildReg.rTau = τ) (hFd_r : z.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : z.regs PZBuildReg.rArr = ptrArr)
    (hQ_r : z.regs PZBuildReg.rQ = minPeriod (S.take τ))
    (hm0 : z.mem (dsBase + 0) = S.length) (hm1 : z.mem (dsBase + 1) = b)
    (hm2 : z.mem (dsBase + 2) = τ) (hm3 : z.mem (dsBase + 3) = τ / 3)
    (hm4 : z.mem (dsBase + 4) = packChunk b S 0 τ)
    (hm6 : z.mem (dsBase + 6) = minPeriod (S.take τ))
    (hm7 : z.mem (dsBase + 7) = maxPeriodPrefixLen S (minPeriod (S.take τ)))
    (hm9 : z.mem (dsBase + 9) = ptrA) (hm10 : z.mem (dsBase + 10) = ptrFd)
    (hm11 : z.mem (dsBase + 11) = ptrArr)
    (hA : Block.HoldsList ptrA (packString b τ S) z.mem)
    (hFd : ∀ d < 2 ^ (τ * b), z.mem (ptrFd + d) = firstDiffFn b τ d) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w pzBuildBranch2Mode2Code z y
        (790 * numBlk + 120 * (S.length / τ) + 130 * τ + 320) ∧
      PackedZRep dsBase b τ S y.mem ∧
      PackedZFits w dsBase b τ S y.mem ∧
      y.mem (dsBase + 9) = ptrA ∧ y.mem (dsBase + 10) = ptrFd ∧ y.mem (dsBase + 11) = ptrArr ∧
      (∀ a, ¬ pzBuildWritable dsBase ptrArr scratch b τ S a → y.mem a = z.mem a) := by
  set s := τ / 3
  set n := S.length
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  have hmode_eq : (if s < q then 0 else if m₀ = n then 1 else 2) = 2 := by
    simp only [show ¬ (s < q) by omega, show m₀ ≠ n by omega, ↓reduceIte]
  have hnb_nn : 0 ≤ numBlk := Nat.zero_le _
  have hv_ds_arr : dsBase + 12 ≤ ptrArr ∨ ptrArr + 2 * numBlk ≤ dsBase := hv.disj_ds_arr
  obtain ⟨z₄, heBZ, h4_low, h4_lb, h4_rep, h4_pA, h4_pFd, h4_pArr, h4_mfr⟩ :=
    pzBuildBr2M2BreaksZCode_exec z hv hq_le hm0_lt hDs hA_r hN hB hT hFd_r hArr_r hQ_r
      hm0 hm1 hm2 hm3 hm4 hm6 hm7 hm9 hm10 hm11 hA hFd
  change z₄.regs PZBuildReg.rLastBrk = lastBreakFn S q at h4_lb
  change ∀ a, a ≠ dsBase + 5 → (a < ptrArr ∨ ptrArr + 2 * numBlk ≤ a) →
    z₄.mem a = z.mem a at h4_mfr
  have hp5 : ∃ z₅, ExecWithin (B := .standard) w (ram[
      PZBuildReg.c0 ← PZBuildReg.rDs; PZBuildReg.c1 ← PZBuildReg.rLastBrk;
      PZBuildReg.c2 ← PZBuildReg.rN; PZBuildReg.c3 ← PZBuildReg.rTau;
      PZBuildReg.c4 ← PZBuildReg.rArr ]) z₄ z₅ 5 ∧
      z₅.regs PZBuildReg.c0 = dsBase ∧ z₅.regs PZBuildReg.c1 = lastBreakFn S q ∧
      z₅.regs PZBuildReg.c2 = n ∧ z₅.regs PZBuildReg.c3 = τ ∧
      z₅.regs PZBuildReg.c4 = ptrArr ∧ z₅.mem = z₄.mem := by
    clear heBZ hA
    have h4_ds := (h4_low _ (by decide)).trans hDs
    have h4_n := (h4_low _ (by decide)).trans hN
    have h4_t := (h4_low _ (by decide)).trans hT
    have h4_arr := (h4_low _ (by decide)).trans hArr_r
    refine WP.exists_execWithin ?_
    wram_exec [h4_ds, h4_lb, h4_n, h4_t, h4_arr]
    exact ⟨by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨z₅, he5, h5_c0, h5_c1, h5_c2, h5_c3, h5_c4, h5_mem⟩ := hp5
  have h5_fit : PackedZFits w dsBase b τ S z₅.mem := by
    rw [h5_mem]; exact ⟨hv.fit_ds, hv.fit_n.of_le (by omega), h4_pA.symm ▸ hv.fit_A,
      h4_pFd.symm ▸ hv.fit_fd, h4_pArr.symm ▸ hv.fit_arr⟩
  obtain ⟨y, he6, ⟨hy_mp, hy_mfr⟩, _⟩ :=
    ExecWithin.rename_post (pzbMap_inj (k := 38) (by decide))
      (br2TruncPeriodCode_exec (w := w) (dsBase := dsBase) (b := b) (τ := τ) (S := S)
        (z₅.comap (pzbMap (k := 38) (by decide))) hq_le hm0_lt (h5_mem.symm ▸ h4_rep) h5_fit
        (by change z₅.regs PZBuildReg.c0 = dsBase; exact h5_c0)
        (by change z₅.regs PZBuildReg.c1 = lastBreakFn S q; exact h5_c1)
        (by change z₅.regs PZBuildReg.c2 = n; exact h5_c2)
        (by change z₅.regs PZBuildReg.c3 = τ; exact h5_c3)
        (by change z₅.regs PZBuildReg.c4 = z₅.mem (dsBase + 11); rw [h5_c4, h5_mem, h4_pArr]))
  change y.mem (dsBase + 8) = _ at hy_mp
  change ∀ a, a ≠ dsBase + 8 → y.mem a = z₅.mem a at hy_mfr
  have heAll : ExecWithin w pzBuildBranch2Mode2Code z y
      (790 * numBlk + 120 * (n / τ) + 130 * τ + 320) :=
    (heBZ.seq (he5.seq he6)).mono (by dsimp only [numBlk, n, s]; omega)
  clear heBZ he5 he6 hA
  have hy_hdr : ∀ d < 12, d ≠ 8 → y.mem (dsBase + d) = z₄.mem (dsBase + d) := fun d hd h8 ↦ by
    rw [hy_mfr _ (by omega), h5_mem]
  have hy_rep_pre : PackedZRepPrefix dsBase b τ n S y.mem := by
    obtain ⟨_, _, _, _, hm0', hm1', hm2', hm3', hm4', hm5', hm6', hm7', hA', hFd', _, hm2_ok⟩ :=
      h4_rep
    refine ⟨hτ, h2τ, hb, hS,
      (hy_hdr 0 (by omega) (by omega)).trans hm0', (hy_hdr 1 (by omega) (by omega)).trans hm1',
      (hy_hdr 2 (by omega) (by omega)).trans hm2', (hy_hdr 3 (by omega) (by omega)).trans hm3',
      (hy_hdr 4 (by omega) (by omega)).trans hm4', (hy_hdr 5 (by omega) (by omega)).trans hm5',
      (hy_hdr 6 (by omega) (by omega)).trans hm6', (hy_hdr 7 (by omega) (by omega)).trans hm7',
      ?_, ?_, fun h0 ↦ by
        change (if s < q then 0 else if m₀ = n then 1 else 2) = 0 at h0
        rw [hmode_eq] at h0; omega,
      fun h2 ↦ ⟨fun k hk ↦ by
        rw [(hy_hdr 11 (by omega) (by omega)).trans h4_pArr,
          hy_mfr _ (by change k < numBlk at hk; omega), h5_mem, ← h4_pArr]
        exact (hm2_ok h2).1 k hk,
      fun L hL1 hLn hLτ hp hm ↦ by
        have hLdiv : L / s < numBlk := by
          have : L / s ≤ (n - 1) / s := Nat.div_le_div_right (by omega)
          have h1 : n - 1 + s = n + s - 1 := by omega
          have h2 : (n - 1 + s) / s = (n - 1) / s + 1 := Nat.add_div_right _ (by omega : 0 < s)
          rw [h1] at h2; omega
        have hLdiv_nn : 0 ≤ L / s := Nat.zero_le _
        rw [(hy_hdr 11 (by omega) (by omega)).trans h4_pArr,
          hy_mfr _ (by change ptrArr + numBlk + L / s ≠ dsBase + 8; omega), h5_mem, ← h4_pArr]
        exact (hm2_ok h2).2 L hL1 hLn hLτ hp hm⟩⟩
    · rw [(hy_hdr 9 (by omega) (by omega)).trans h4_pA]
      rw [h4_pA] at hA'
      exact hA'.frame fun a ha1 ha2 ↦ by
        rw [length_packString] at ha2; have := hv.disj_ds_A
        rw [hy_mfr a (by omega), h5_mem]
    · intro d hd
      rw [(hy_hdr 10 (by omega) (by omega)).trans h4_pFd,
        hy_mfr _ (by have := hv.disj_ds_fd; omega), h5_mem, ← h4_pFd]
      exact hFd' d hd
  have hy_pA : y.mem (dsBase + 9) = ptrA := (hy_hdr 9 (by omega) (by omega)).trans h4_pA
  have hy_pFd : y.mem (dsBase + 10) = ptrFd := (hy_hdr 10 (by omega) (by omega)).trans h4_pFd
  have hy_pArr : y.mem (dsBase + 11) = ptrArr := (hy_hdr 11 (by omega) (by omega)).trans h4_pArr
  have hy_fit : PackedZFits w dsBase b τ S y.mem :=
    ⟨hv.fit_ds, hv.fit_n.of_le (by omega), hy_pA.symm ▸ hv.fit_A, hy_pFd.symm ▸ hv.fit_fd,
     hy_pArr.symm ▸ hv.fit_arr⟩
  refine ⟨y, heAll, ⟨hy_rep_pre, hy_mp⟩, hy_fit, hy_pA, hy_pFd, hy_pArr, fun a ha ↦ ?_⟩
  rw [pzBuildWritable_iff] at ha; change ¬ ((dsBase ≤ a ∧ a < dsBase + 12) ∨
    (ptrArr ≤ a ∧ a < ptrArr + 2 * numBlk) ∨
    (scratch ≤ a ∧ a < scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b))) at ha
  rw [hy_mfr a (by omega), h5_mem, h4_mfr a (by omega) (by omega)]

/-! ## Top-level theorem (`buildPackedZCode_exec`) -/

/-- `buildPackedZCode` constructs a complete `PackedZRep dsBase b τ S y.mem` (and `PackedZFits`)
within `25 * 2^((τ + τ / 3) * b) + 820 * numBlk + 250 * (|S| / τ) + 250 * τ + 550` Word-RAM
instructions, modifying only `[dsBase, dsBase + 12)`, `[ptrArr, ptrArr + 2 * numBlk)`, and
`[scratch, scratch + 2 * τ + numBlk + 2^((τ + τ / 3) * b))`. -/
theorem buildPackedZCode_exec {w dsBase ptrA ptrFd ptrArr scratch b τ : ℕ} {S : List ℕ}
    (x : Data 53) (hv : PZBuildValid w dsBase ptrA ptrFd ptrArr scratch b τ S)
    (hDs : x.regs PZBuildReg.rDs = dsBase) (hA_r : x.regs PZBuildReg.rA = ptrA)
    (hN : x.regs PZBuildReg.rN = S.length) (hB : x.regs PZBuildReg.rB = b)
    (hT : x.regs PZBuildReg.rTau = τ) (hFd_r : x.regs PZBuildReg.rFdTbl = ptrFd)
    (hArr_r : x.regs PZBuildReg.rArr = ptrArr) (hScr_r : x.regs PZBuildReg.rScratch = scratch)
    (hA : Block.HoldsList ptrA (packString b τ S) x.mem)
    (hFd : ∀ d < 2 ^ (τ * b), x.mem (ptrFd + d) = firstDiffFn b τ d) :
    let s := τ / 3
    let numBlk := (S.length + s - 1) / s
    ∃ y, ExecWithin w buildPackedZCode x y
        (25 * 2 ^ ((τ + s) * b) + 820 * numBlk + 250 * (S.length / τ) + 250 * τ + 550) ∧
      PackedZRep dsBase b τ S y.mem ∧
      PackedZFits w dsBase b τ S y.mem ∧
      y.mem (dsBase + 9) = ptrA ∧ y.mem (dsBase + 10) = ptrFd ∧ y.mem (dsBase + 11) = ptrArr ∧
      (∀ a, (a < dsBase ∨ dsBase + 12 ≤ a) →
            (a < ptrArr ∨ ptrArr + 2 * numBlk ≤ a) →
            (a < scratch ∨ scratch + 2 * τ + numBlk + 2 ^ ((τ + s) * b) ≤ a) →
            y.mem a = x.mem a) := by
  set n := S.length
  set s := τ / 3
  set q := minPeriod (S.take τ)
  set m₀ := maxPeriodPrefixLen S q
  set numBlk := (n + s - 1) / s
  have hτ := hv.hτ; have h2τ := hv.h2τ; have hb := hv.hb; have hS := hv.hS
  obtain ⟨z, heHdr, hz_ds, hz_a, hz_n, hz_b, hz_t, hz_fd, hz_arr, hz_scr, hz_s, _, hz_nb,
    hz_p0, hz_q, hz_m0, hm0, hm1, hm2, hm3, hm4, hm6, hm7, hm9, hm10, hm11, hz_mfr⟩ :=
    pzBuildHeaderCode_exec x hv hDs hA_r hN hB hT hFd_r hArr_r hScr_r hA hFd
  have hA_z : Block.HoldsList ptrA (packString b τ S) z.mem :=
    hA.frame fun a ha1 ha2 ↦ by
      rw [length_packString] at ha2
      have h1 := hv.disj_ds_A; have h2 := hv.disj_arr_A; have h3 := hv.disj_scr_A
      exact hz_mfr a (by rw [pzBuildWritable_iff]; omega)
  have hFd_z : ∀ d < 2 ^ (τ * b), z.mem (ptrFd + d) = firstDiffFn b τ d := fun d hd ↦ by
    have h1 := hv.disj_ds_fd; have h2 := hv.disj_arr_fd; have h3 := hv.disj_scr_fd
    rw [hz_mfr _ (by rw [pzBuildWritable_iff]; omega)]; exact hFd d hd
  by_cases hbr1 : s < q
  · have hc1 : (Cond.lt PZBuildReg.rS PZBuildReg.rQ).Holds z := by
      simp only [Cond.holds_lt, hz_s, hz_q]; exact hbr1
    obtain ⟨y, heB1, hy_rep, hy_fit, hy_pA, hy_pFd, hy_pArr, hy_mfr⟩ :=
      pzBuildBranch1Code_exec z hv hbr1 hz_ds hz_a hz_n hz_b hz_t hz_arr hz_scr hz_s hz_nb
        hz_p0 hm0 hm1 hm2 hm3 hm4 hm6 hm7 hm9 hm10 hm11 hA_z hFd_z
    exact ⟨y, (heHdr.seq (ExecWithin.branch_pos hc1 heB1)).mono
        (by dsimp only [numBlk, n, s]; omega),
      hy_rep, hy_fit, hy_pA, hy_pFd, hy_pArr,
      fun a h1 h2 h3 ↦ by
        have ha : ¬ pzBuildWritable dsBase ptrArr scratch b τ S a := by
          rw [pzBuildWritable_iff]; dsimp only [numBlk, n, s] at h2 h3 ⊢; omega
        exact (hy_mfr a ha).trans (hz_mfr a ha)⟩
  · have hnc1 : ¬ (Cond.lt PZBuildReg.rS PZBuildReg.rQ).Holds z := by
      simp only [Cond.holds_lt, hz_s, hz_q]; exact hbr1
    by_cases hm0_eq : m₀ = n
    · have hc2 : (Cond.eq PZBuildReg.rM0 PZBuildReg.rN).Holds z := by
        simp only [Cond.holds_eq, hz_m0, hz_n]; exact hm0_eq
      have hf1 : Fits w 1 := hv.fit_ds.of_le (by omega)
      have hf5 : Fits w 5 := hv.fit_ds.of_le (by omega)
      have hf8 : Fits w 8 := hv.fit_ds.of_le (by omega)
      have hm1_exec : ∃ y, ExecWithin w pzBuildBranch2Mode1Code z y 7 ∧
          y.mem (dsBase + 5) = 1 ∧ y.mem (dsBase + 8) = q ∧
          (∀ a, a ≠ dsBase + 5 → a ≠ dsBase + 8 → y.mem a = z.mem a) := by
        clear heHdr hA hA_z
        unfold pzBuildBranch2Mode1Code
        refine WP.exists_execWithin ?_
        wram_exec [hz_ds, hz_q, hf1, hf5, hf8,
          hv.fit_ds.of_le (by omega : dsBase + 5 ≤ _), hv.fit_ds.of_le (by omega : dsBase + 8 ≤ _)]
        exact ⟨by wram_simp [Function.update_of_ne (by omega : dsBase + 5 ≠ dsBase + 8)],
          by wram_simp [q],
          fun a h5 h8 ↦ by wram_simp [Function.update_of_ne h8, Function.update_of_ne h5]⟩
      obtain ⟨y, heM1, hy_m5, hy_m8, hy_mfr⟩ := hm1_exec
      have hmode1 : (if s < q then 0 else if m₀ = n then 1 else 2) = 1 := by
        simp only [hbr1, hm0_eq, ↓reduceIte]
      have hmp_eq : minPeriod S = q := (branch2_mode1_lcp hτ (by omega) (by omega) hm0_eq).1
      have hy_hdr : ∀ d < 12, d ≠ 5 → d ≠ 8 → y.mem (dsBase + d) = z.mem (dsBase + d) :=
        fun d hd h5 h8 ↦ hy_mfr _ (by omega) (by omega)
      have hy_pA : y.mem (dsBase + 9) = ptrA :=
        (hy_hdr 9 (by omega) (by omega) (by omega)).trans hm9
      have hy_pFd : y.mem (dsBase + 10) = ptrFd :=
        (hy_hdr 10 (by omega) (by omega) (by omega)).trans hm10
      have hy_pArr : y.mem (dsBase + 11) = ptrArr :=
        (hy_hdr 11 (by omega) (by omega) (by omega)).trans hm11
      have hy_rep : PackedZRep dsBase b τ S y.mem := by
        refine ⟨⟨hτ, h2τ, hb, hS,
          (hy_hdr 0 (by omega) (by omega) (by omega)).trans hm0,
          (hy_hdr 1 (by omega) (by omega) (by omega)).trans hm1,
          (hy_hdr 2 (by omega) (by omega) (by omega)).trans hm2,
          (hy_hdr 3 (by omega) (by omega) (by omega)).trans hm3,
          (hy_hdr 4 (by omega) (by omega) (by omega)).trans hm4,
          hy_m5.trans hmode1.symm,
          (hy_hdr 6 (by omega) (by omega) (by omega)).trans hm6,
          (hy_hdr 7 (by omega) (by omega) (by omega)).trans hm7,
          ?_, ?_, fun h0 ↦ by
            change (if s < q then 0 else if m₀ = n then 1 else 2) = 0 at h0
            rw [hmode1] at h0; omega,
          fun h2 ↦ by
            change (if s < q then 0 else if m₀ = n then 1 else 2) = 2 at h2
            rw [hmode1] at h2; omega⟩,
          hy_m8.trans (by rw [hmp_eq]; simp only [show 2 * q ≤ S.length by omega, ↓reduceIte])⟩
        · rw [hy_pA]
          exact hA_z.frame fun a ha1 ha2 ↦ by
            rw [length_packString] at ha2; have := hv.disj_ds_A
            exact hy_mfr a (by omega) (by omega)
        · intro d hd
          rw [hy_pFd,
            hy_mfr _ (by have := hv.disj_ds_fd; omega) (by have := hv.disj_ds_fd; omega)]
          exact hFd_z d hd
      have hy_fit : PackedZFits w dsBase b τ S y.mem :=
        ⟨hv.fit_ds, hv.fit_n.of_le (by omega),
         hy_pA.symm ▸ hv.fit_A, hy_pFd.symm ▸ hv.fit_fd, hy_pArr.symm ▸ hv.fit_arr⟩
      exact ⟨y,
        (heHdr.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_pos hc2 heM1))).mono
          (by dsimp only [numBlk, n, s]; omega),
        hy_rep, hy_fit, hy_pA, hy_pFd, hy_pArr, fun a h1 h2 h3 ↦ by
          have ha : ¬ pzBuildWritable dsBase ptrArr scratch b τ S a := by
            rw [pzBuildWritable_iff]; dsimp only [numBlk, n, s] at h2 h3 ⊢; omega
          exact (hy_mfr a (by omega) (by omega)).trans (hz_mfr a ha)⟩
    · have hnc2 : ¬ (Cond.eq PZBuildReg.rM0 PZBuildReg.rN).Holds z := by
        simp only [Cond.holds_eq, hz_m0, hz_n]; exact hm0_eq
      have hm0_lt : m₀ < n := by
        have := maxPeriodPrefixLen_le_length (S := S) (q := q) (by omega); omega
      obtain ⟨y, heM2, hy_rep, hy_fit, hy_pA, hy_pFd, hy_pArr, hy_mfr⟩ :=
        pzBuildBranch2Mode2Code_exec z hv (by omega) hm0_lt hz_ds hz_a hz_n hz_b hz_t hz_fd hz_arr
          hz_q hm0 hm1 hm2 hm3 hm4 hm6 hm7 hm9 hm10 hm11 hA_z hFd_z
      exact ⟨y,
        (heHdr.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_neg hnc2 heM2))).mono
          (by dsimp only [numBlk, n, s]; omega),
        hy_rep, hy_fit, hy_pA, hy_pFd, hy_pArr, fun a h1 h2 h3 ↦ by
          have ha : ¬ pzBuildWritable dsBase ptrArr scratch b τ S a := by
            rw [pzBuildWritable_iff]; dsimp only [numBlk, n, s] at h2 h3 ⊢; omega
          exact (hy_mfr a ha).trans (hz_mfr a ha)⟩

end Papers.arxiv_2411_03784
