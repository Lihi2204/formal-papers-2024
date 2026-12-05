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

public import Papers.arxiv_2411_03784.BipartiteSpec
public import Papers.arxiv_2411_03784.WordRAM.ZArray
public import CslibFrontier.Algorithms.Lean.KMP.Search
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Relocatable Word-RAM KMP Prefix-Table Construction and Automaton Scanning

This module provides relocatable `Cslib.WordRAM.Code .standard` implementations of the KMP failure
table builder and forward/reverse automaton scanners over arbitrary memory regions:

* `kmpPrefixCode`: writes `(computePrefix pat.toArray).toList` at any disjoint base address in
  `≤ 35 * |pat| + 10` instructions.
* `kmpScanCode`: scans a text `txt` forward against `pat` and its failure table to compute
  `longestSuffixMatch pat txt` in `≤ 45 * |txt| + 10` instructions with zero memory writes.
* `kmpScanRevCode`: scans `txt` right-to-left against `pat.reverse` and its failure table to
  compute `longestPrefixMatch pat txt` in `≤ 45 * |txt| + 10` instructions with zero memory writes.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Register layout and code definitions -/

namespace KmpReg

/-- Pattern base address. -/
abbrev patBase : Fin 12 := 0
/-- Pattern length (`> 0`). -/
abbrev patLen : Fin 12 := 1
/-- Failure-table base address. -/
abbrev piBase : Fin 12 := 2
/-- Text base address (for scanning). -/
abbrev txtBase : Fin 12 := 3
/-- Text length (for scanning). -/
abbrev txtLen : Fin 12 := 4
/-- Output/state matched prefix length `k`. -/
abbrev regk : Fin 12 := 5
private abbrev zero : Fin 12 := 6
private abbrev one : Fin 12 := 7
private abbrev regidx : Fin 12 := 8
private abbrev regch : Fin 12 := 9
private abbrev go : Fin 12 := 10
private abbrev t0 : Fin 12 := 11

end KmpReg

private def kmpFallbackBody : Code .standard 12 :=
  open KmpReg in
  ram[
    if zero < regk then [
      t0 ← patBase + regk;
      t0 ← *t0;
      if t0 = regch then [
        go ← #0
      ] else [
        t0 ← regk - one;
        t0 ← piBase + t0;
        regk ← *t0
      ]
    ] else [
      go ← #0
    ]
  ]

private def kmpAdvanceCode : Code .standard 12 :=
  open KmpReg in
  ram[
    go ← #1;
    while zero < go do [ ⟪kmpFallbackBody⟫ ];
    t0 ← patBase + regk;
    t0 ← *t0;
    if t0 = regch then [
      regk ← regk + one
    ] else [
      regk ← #0
    ]
  ]

private def kmpPrefixBody : Code .standard 12 :=
  open KmpReg in
  .seq (ram[ t0 ← patBase + regidx; regch ← *t0 ])
    (.seq kmpAdvanceCode (ram[ t0 ← piBase + regidx; *t0 ← regk; regidx ← regidx + one ]))

/-- Relocatable KMP failure-table builder: for `0 < patLen`, writes
`(computePrefix pat.toArray).toList` at `[piBase, piBase + patLen)`. -/
def kmpPrefixCode : Code .standard 12 :=
  open KmpReg in
  .seq (ram[ zero ← #0; one ← #1; *piBase ← zero; regidx ← one; regk ← zero ])
    (.loop (.lt regidx patLen) kmpPrefixBody)

private def kmpScanStepBody : Code .standard 12 :=
  open KmpReg in
  .seq (ram[
      if regk = patLen then [
        t0 ← patLen - one;
        t0 ← piBase + t0;
        regk ← *t0
      ] else [
        go ← #0
      ];
      t0 ← txtBase + regidx;
      regch ← *t0 ])
    (.seq kmpAdvanceCode (ram[ regidx ← regidx + one ]))

/-- Relocatable KMP forward scanner: computes `kmpScanPrefix pat txt = longestSuffixMatch pat txt`
into `KmpReg.regk` without modifying memory. -/
def kmpScanCode : Code .standard 12 :=
  open KmpReg in
  .seq (ram[ zero ← #0; one ← #1; regidx ← zero; regk ← zero ])
    (.loop (.lt regidx txtLen) kmpScanStepBody)

private def kmpScanRevStepBody : Code .standard 12 :=
  open KmpReg in
  .seq (ram[
      if regk = patLen then [
        t0 ← patLen - one;
        t0 ← piBase + t0;
        regk ← *t0
      ] else [
        go ← #0
      ];
      t0 ← txtLen - one;
      t0 ← t0 - regidx;
      t0 ← txtBase + t0;
      regch ← *t0 ])
    (.seq kmpAdvanceCode (ram[ regidx ← regidx + one ]))

/-- Relocatable KMP reverse scanner: scans `txt` right-to-left against `pat` and `pi`, computing
`kmpScanPrefix pat txt.reverse` into `KmpReg.regk` without modifying memory. -/
def kmpScanRevCode : Code .standard 12 :=
  open KmpReg in
  .seq (ram[ zero ← #0; one ← #1; regidx ← zero; regk ← zero ])
    (.loop (.lt regidx txtLen) kmpScanRevStepBody)

/-! ## Correctness and worst-case time proofs -/

private theorem kmpFallback_spec {w : ℕ} (pat : List ℕ) (pi : Array ℕ)
    (hdec : IsDecreasingTable pi) (k : ℕ) :
    ∀ x : Data 12,
      x.regs KmpReg.zero = 0 →
      x.regs KmpReg.one = 1 →
      x.regs KmpReg.go = 1 →
      x.regs KmpReg.regk = k →
      k < pat.length →
      k ≤ pi.size →
      Fits w (x.regs KmpReg.patBase + pat.length) →
      Fits w (x.regs KmpReg.piBase + pi.size) →
      Block.HoldsList (x.regs KmpReg.patBase) pat x.mem →
      Block.HoldsList (x.regs KmpReg.piBase) pi.toList x.mem →
      ∃ y T, ExecWithin w (.loop (.lt KmpReg.zero KmpReg.go) kmpFallbackBody) x y T ∧
        T + 10 * y.regs KmpReg.regk ≤ 10 * k + 10 ∧
        y.regs KmpReg.regk ≤ k ∧
        (∀ hk' : y.regs KmpReg.regk < pat.length,
          advance pat.toArray pi k (x.regs KmpReg.regch) =
            if pat[y.regs KmpReg.regk]'hk' = x.regs KmpReg.regch then y.regs KmpReg.regk + 1
            else 0) ∧
        y.mem = x.mem ∧
        ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 → y.regs r = x.regs r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x hz ho hgo hk hklt hkpi hfpat hfpi hpat hpi
    have hc_go : (Cond.lt KmpReg.zero KmpReg.go).Holds x := by
      simp only [Cond.holds_lt, hz, hgo]; exact Nat.zero_lt_one
    have hf0 : Fits w 0 := hfpat.of_le (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hbody : ∃ x₁, ExecWithin w kmpFallbackBody x x₁ 3 ∧
          x₁.regs KmpReg.go = 0 ∧ x₁.regs KmpReg.regk = 0 ∧ x₁.mem = x.mem ∧
          ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 →
            x₁.regs r = x.regs r := by
        refine WP.exists_execWithin ?_
        unfold kmpFallbackBody
        wram_exec [hz, hk, hf0]
        refine ⟨by wram_simp, by wram_simp [hk], rfl, fun r _ hr2 _ ↦ ?_⟩
        simp only [Data.set_regs, Function.update_of_ne hr2]
      obtain ⟨x₁, hb, hgo1, hk1, hmem1, hfr1⟩ := hbody
      have hstop : ¬ (Cond.lt KmpReg.zero KmpReg.go).Holds x₁ := by
        simp only [Cond.holds_lt, hfr1 KmpReg.zero (by decide) (by decide) (by decide), hz, hgo1]
        omega
      refine ⟨x₁, 7, ExecWithin.loop_once hc_go hb hstop, by omega, by omega, fun hk' ↦ ?_,
        hmem1, hfr1⟩
      rw [advance]
      simp only [List.size_toArray, hklt, ↓reduceDIte, List.getElem_toArray, hk1]
      split_ifs <;> rfl
    · have hread_p : x.mem (x.regs KmpReg.patBase + k) = pat[k]'hklt := hpat.get k hklt
      have hf_pk : Fits w (x.regs KmpReg.patBase + k) := hfpat.of_le (by omega)
      by_cases hmatch : pat[k]'hklt = x.regs KmpReg.regch
      · have hbody : ∃ x₁, ExecWithin w kmpFallbackBody x x₁ 6 ∧
            x₁.regs KmpReg.go = 0 ∧ x₁.regs KmpReg.regk = k ∧ x₁.mem = x.mem ∧
            ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 →
              x₁.regs r = x.regs r := by
          refine WP.exists_execWithin ?_
          unfold kmpFallbackBody
          wram_exec [hz, hk, hread_p, hmatch, hf0, hf_pk]
          refine ⟨by wram_simp, by wram_simp [hk], rfl, fun r _ hr2 hr3 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne hr2, Function.update_of_ne hr3]
        obtain ⟨x₁, hb, hgo1, hk1, hmem1, hfr1⟩ := hbody
        have hstop : ¬ (Cond.lt KmpReg.zero KmpReg.go).Holds x₁ := by
          simp only [Cond.holds_lt, hfr1 KmpReg.zero (by decide) (by decide) (by decide), hz, hgo1]
          omega
        refine ⟨x₁, 10, ExecWithin.loop_once hc_go hb hstop, by omega, by omega, fun hk' ↦ ?_,
          hmem1, hfr1⟩
        rw [advance]
        simp only [List.size_toArray, hklt, ↓reduceDIte, List.getElem_toArray, hk1, hmatch,
          ↓reduceIte]
      · have hk1_lt : k - 1 < pi.size := by omega
        have hread_pi : x.mem (x.regs KmpReg.piBase + (k - 1)) = pi[k - 1]'hk1_lt := by
          have := hpi.get (k - 1) (by simpa only [Array.length_toList] using hk1_lt)
          simpa only [Array.getElem_toList] using this
        have hf_k1 : Fits w (k - 1) := hfpi.of_le (by omega)
        have hf_pik1 : Fits w (x.regs KmpReg.piBase + (k - 1)) := hfpi.of_le (by omega)
        have hbody : ∃ x₁, ExecWithin w kmpFallbackBody x x₁ 8 ∧
            x₁.regs KmpReg.go = 1 ∧ x₁.regs KmpReg.regk = pi[k - 1]'hk1_lt ∧ x₁.mem = x.mem ∧
            ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 →
              x₁.regs r = x.regs r := by
          refine WP.exists_execWithin ?_
          unfold kmpFallbackBody
          wram_exec [hz, ho, hk, hread_p, hmatch, hread_pi, hf_pk, hf_k1, hf_pik1]
          refine ⟨by wram_simp [hgo], by wram_simp, rfl, fun r hr1 _ hr3 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne hr1, Function.update_of_ne hr3]
        obtain ⟨x₁, hb, hgo1, hk1, hmem1, hfr1⟩ := hbody
        have hlt_pi : pi[k - 1]'hk1_lt < k := by
          have := hdec (k - 1) hk1_lt
          omega
        have hz1 : x₁.regs KmpReg.zero = 0 :=
          (hfr1 _ (by decide) (by decide) (by decide)).trans hz
        have ho1 : x₁.regs KmpReg.one = 1 :=
          (hfr1 _ (by decide) (by decide) (by decide)).trans ho
        have hpb1 : x₁.regs KmpReg.patBase = x.regs KmpReg.patBase :=
          hfr1 _ (by decide) (by decide) (by decide)
        have hpib1 : x₁.regs KmpReg.piBase = x.regs KmpReg.piBase :=
          hfr1 _ (by decide) (by decide) (by decide)
        have hch1 : x₁.regs KmpReg.regch = x.regs KmpReg.regch :=
          hfr1 _ (by decide) (by decide) (by decide)
        obtain ⟨y, T', hrest, hT', hyle, hyadv, hymem, hyfr⟩ :=
          ih (pi[k - 1]'hk1_lt) hlt_pi x₁ hz1 ho1 hgo1 hk1 (by omega) (by omega)
            (hpb1.symm ▸ hfpat) (hpib1.symm ▸ hfpi)
            (hpb1.symm ▸ hmem1.symm ▸ hpat) (hpib1.symm ▸ hmem1.symm ▸ hpi)
        refine ⟨y, 8 + T' + 2, ExecWithin.loop_iter hc_go hb hrest, by omega, by omega,
          fun hk' ↦ ?_, hymem.trans hmem1,
          fun r hr1 hr2 hr3 ↦ (hyfr r hr1 hr2 hr3).trans (hfr1 r hr1 hr2 hr3)⟩
        rw [advance]
        simp only [List.size_toArray, hklt, ↓reduceDIte, List.getElem_toArray, hmatch, ↓reduceIte,
          show k ≠ 0 by omega, hk1_lt, hlt_pi]
        simpa only [hch1] using hyadv hk'

private theorem kmpAdvance_spec {w : ℕ} (pat : List ℕ) (pi : Array ℕ)
    (hdec : IsDecreasingTable pi) (k : ℕ) (x : Data 12)
    (hz : x.regs KmpReg.zero = 0)
    (ho : x.regs KmpReg.one = 1)
    (hk : x.regs KmpReg.regk = k)
    (hklt : k < pat.length)
    (hkpi : k ≤ pi.size)
    (hfpat : Fits w (x.regs KmpReg.patBase + pat.length))
    (hfpi : Fits w (x.regs KmpReg.piBase + pi.size))
    (hpat : Block.HoldsList (x.regs KmpReg.patBase) pat x.mem)
    (hpi : Block.HoldsList (x.regs KmpReg.piBase) pi.toList x.mem) :
    ∃ y T, ExecWithin w kmpAdvanceCode x y T ∧
      T + 10 * y.regs KmpReg.regk ≤ 10 * k + 27 ∧
      y.regs KmpReg.regk = advance pat.toArray pi k (x.regs KmpReg.regch) ∧
      y.mem = x.mem ∧
      ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 → y.regs r = x.regs r := by
  have hf1 : Fits w 1 := hfpat.of_le (by omega)
  have hf0 : Fits w 0 := hfpat.of_le (by omega)
  have hfb := kmpFallback_spec pat pi hdec k (x.set KmpReg.go 1)
    (by simp +decide [hz]) (by simp +decide [ho]) (by simp +decide) (by simp +decide [hk])
    hklt hkpi (by simpa +decide using hfpat) (by simpa +decide using hfpi)
    (by simpa +decide using hpat) (by simpa +decide using hpi)
  obtain ⟨x₁, T₁, hloop, hT₁, hx₁k_le, hx₁adv, hx₁mem, hx₁fr⟩ := hfb
  have hx₁_ch : x₁.regs KmpReg.regch = x.regs KmpReg.regch :=
    (hx₁fr _ (by decide) (by decide) (by decide)).trans (by simp +decide)
  have hx₁_pb : x₁.regs KmpReg.patBase = x.regs KmpReg.patBase :=
    (hx₁fr _ (by decide) (by decide) (by decide)).trans (by simp +decide)
  have hx₁_o : x₁.regs KmpReg.one = 1 :=
    (hx₁fr _ (by decide) (by decide) (by decide)).trans (by simp +decide [ho])
  have hx₁k_lt : x₁.regs KmpReg.regk < pat.length := by omega
  have hread : x₁.mem (x.regs KmpReg.patBase + x₁.regs KmpReg.regk) =
      pat[x₁.regs KmpReg.regk]'hx₁k_lt := by
    rw [hx₁mem]
    exact hpat.get _ hx₁k_lt
  have hf_pk : Fits w (x.regs KmpReg.patBase + x₁.regs KmpReg.regk) := hfpat.of_le (by omega)
  have hf_k1 : Fits w (x₁.regs KmpReg.regk + 1) := hfpat.of_le (by omega)
  have hgo_step : ExecWithin (B := .standard) w (ram[ KmpReg.go ← #1 ]) x (x.set KmpReg.go 1) 1 :=
    (Exec.const hf1).within
  have hadv_eq := hx₁adv hx₁k_lt
  simp only [Data.set_regs, Function.update_of_ne (by decide : KmpReg.regch ≠ KmpReg.go)] at hadv_eq
  have hpost : ∃ y, ExecWithin (B := .standard) w (ram[
      KmpReg.t0 ← KmpReg.patBase + KmpReg.regk;
      KmpReg.t0 ← *KmpReg.t0;
      if KmpReg.t0 = KmpReg.regch then [ KmpReg.regk ← KmpReg.regk + KmpReg.one ]
      else [ KmpReg.regk ← #0 ] ]) x₁ y 6 ∧
      y.regs KmpReg.regk = advance pat.toArray pi k (x.regs KmpReg.regch) ∧
      y.regs KmpReg.regk ≤ x₁.regs KmpReg.regk + 1 ∧
      y.mem = x₁.mem ∧
      ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 → y.regs r = x₁.regs r := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₁_pb, hx₁_o, hx₁_ch, hread, hf_pk, hf_k1, hf0]
    · refine ⟨?_, by wram_simp; omega, rfl, fun r hr1 _ hr3 ↦ ?_⟩
      · wram_simp
        rw [hadv_eq]
        simp only [hc, ↓reduceIte]
      · simp only [Data.set_regs, Function.update_of_ne hr1, Function.update_of_ne hr3]
    · refine ⟨?_, by wram_simp, rfl, fun r hr1 _ hr3 ↦ ?_⟩
      · wram_simp
        rw [hadv_eq]
        simp only [hc, ↓reduceIte]
      · simp only [Data.set_regs, Function.update_of_ne hr1, Function.update_of_ne hr3]
  obtain ⟨y, hp, hyk, hyle, hymem, hyfr⟩ := hpost
  refine ⟨y, 1 + (T₁ + 6), hgo_step.seq (hloop.seq hp), by omega, hyk, hymem.trans hx₁mem,
    fun r hr1 hr2 hr3 ↦ (hyfr r hr1 hr2 hr3).trans ((hx₁fr r hr1 hr2 hr3).trans
      (by simp only [Data.set_regs, Function.update_of_ne hr2]))⟩

/-- Relocatable KMP failure-table construction on the Word RAM: for any nonempty `pat` at
`[patBase, patBase + |pat|)` and disjoint `[piBase, piBase + |pat|)`, `kmpPrefixCode` writes
`(computePrefix pat.toArray).toList` at `piBase` within `36 * |pat| + 10` instructions. -/
theorem kmpPrefixCode_exec {w : ℕ} (pat : List ℕ) (hpat_pos : 0 < pat.length) (x : Data 12)
    (hlen : x.regs KmpReg.patLen = pat.length)
    (hf_pat : Fits w (x.regs KmpReg.patBase + pat.length))
    (hf_pi : Fits w (x.regs KmpReg.piBase + pat.length))
    (hpat : Block.HoldsList (x.regs KmpReg.patBase) pat x.mem)
    (hdisj : x.regs KmpReg.patBase + pat.length ≤ x.regs KmpReg.piBase ∨
             x.regs KmpReg.piBase + pat.length ≤ x.regs KmpReg.patBase) :
    ∃ y, ExecWithin w kmpPrefixCode x y (36 * pat.length + 10) ∧
      Block.HoldsList (x.regs KmpReg.piBase) (computePrefix pat.toArray).toList y.mem ∧
      (∀ a, a < x.regs KmpReg.piBase ∨ x.regs KmpReg.piBase + pat.length ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r := by
  set pb := x.regs KmpReg.patBase
  set pib := x.regs KmpReg.piBase
  have hf0 : Fits w 0 := hf_pat.of_le (by omega)
  have hf1 : Fits w 1 := hf_pat.of_le (by omega)
  let I (z : Data 12) : Prop :=
    z.regs KmpReg.zero = 0 ∧
    z.regs KmpReg.one = 1 ∧
    z.regs KmpReg.patBase = pb ∧
    z.regs KmpReg.patLen = pat.length ∧
    z.regs KmpReg.piBase = pib ∧
    z.regs KmpReg.txtBase = x.regs KmpReg.txtBase ∧
    z.regs KmpReg.txtLen = x.regs KmpReg.txtLen ∧
    1 ≤ z.regs KmpReg.regidx ∧
    z.regs KmpReg.regidx ≤ pat.length ∧
    z.regs KmpReg.regk = borderLen pat (z.regs KmpReg.regidx) ∧
    (∀ j < z.regs KmpReg.regidx, z.mem (pib + j) = borderLen pat (j + 1)) ∧
    (∀ a, a < pib ∨ pib + pat.length ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 12) : ℕ := 36 * (pat.length - z.regs KmpReg.regidx) + 10 * z.regs KmpReg.regk
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[
      KmpReg.zero ← #0; KmpReg.one ← #1; *KmpReg.piBase ← KmpReg.zero;
      KmpReg.regidx ← KmpReg.one; KmpReg.regk ← KmpReg.zero ]) x x₀ 5 ∧ I x₀ ∧
      x₀.regs KmpReg.regidx = 1 ∧ x₀.regs KmpReg.regk = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    refine ⟨⟨by wram_simp, by wram_simp, by wram_simp; rfl, by wram_simp [hlen],
      by wram_simp; rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp; omega,
      by wram_simp [borderLen_one], fun j hj ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp, by wram_simp⟩
    · wram_simp at hj
      have hj0 : j = 0 := by omega
      subst hj0
      wram_simp [borderLen_one]
    · wram_simp [Function.update_of_ne (by omega : a ≠ pib)]
  obtain ⟨x₀, hinit_exec, hIx₀, hx₀_i, hx₀_k⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt KmpReg.regidx KmpReg.patLen).Holds z →
      ∃ z' T, ExecWithin w kmpPrefixBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz0, hz1, hpb, hpl, hpib, htb, htl, hge1, hle, hk_eq, hpi_done, hframe⟩ hc
    set q := z.regs KmpReg.regidx
    set k := z.regs KmpReg.regk
    have hq_lt : q < pat.length := by simpa only [Cond.holds_lt, hpl] using hc
    have hk_lt_q : k < q := by
      rw [hk_eq]
      exact borderLen_lt (by omega) (List.ne_nil_of_length_pos hpat_pos)
    have hread : z.mem (pb + q) = pat[q]'hq_lt := by
      rw [hframe _ (by omega)]
      exact hpat.get q hq_lt
    have hf_pq : Fits w (pb + q) := hf_pat.of_le (by omega)
    have hload : ∃ z₁, ExecWithin (B := .standard) w (ram[
        KmpReg.t0 ← KmpReg.patBase + KmpReg.regidx; KmpReg.regch ← *KmpReg.t0 ]) z z₁ 2 ∧
        z₁.regs KmpReg.regch = pat[q]'hq_lt ∧ z₁.mem = z.mem ∧
        ∀ r : Fin 12, r ≠ KmpReg.regch → r ≠ KmpReg.t0 → z₁.regs r = z.regs r := by
      refine WP.exists_execWithin ?_
      wram_exec [hpb, hread, hf_pq]
      refine ⟨by wram_simp; exact hread, rfl, fun r hr1 hr2 ↦ ?_⟩
      simp only [Data.set_regs, Function.update_of_ne hr1, Function.update_of_ne hr2]
    obtain ⟨z₁, hload_exec, hz₁_ch, hz₁_mem, hz₁_fr⟩ := hload
    let piArr : Array ℕ := Array.ofFn fun idx : Fin q ↦ borderLen pat (idx.val + 1)
    have hpiArr_tab : IsPrefixTableFor pat.toArray piArr := by
      refine ⟨by simp only [piArr, Array.size_ofFn, List.size_toArray]; omega, fun j hj ↦ ?_⟩
      simp only [piArr, Array.getElem_ofFn]
    have hpiArr_dec : IsDecreasingTable piArr := hpiArr_tab.isDecreasingTable
    have hpiArr_holds : Block.HoldsList pib piArr.toList z₁.mem := by
      intro ⟨j, hj⟩
      have hjq : j < q := by simpa only [piArr, Array.length_toList, Array.size_ofFn] using hj
      change z₁.mem (pib + j) = piArr.toList[j]
      rw [hz₁_mem, hpi_done j hjq, Array.getElem_toList]
      simp only [piArr, Array.getElem_ofFn]
    have hpat_z₁ : Block.HoldsList pb pat z₁.mem := by
      rw [hz₁_mem]
      exact hpat.frame fun a ha1 ha2 ↦ hframe a (by omega)
    have hz₁_pb : z₁.regs KmpReg.patBase = pb := (hz₁_fr _ (by decide) (by decide)).trans hpb
    have hz₁_pib : z₁.regs KmpReg.piBase = pib := (hz₁_fr _ (by decide) (by decide)).trans hpib
    have hadv := kmpAdvance_spec pat piArr hpiArr_dec k z₁
      ((hz₁_fr _ (by decide) (by decide)).trans hz0)
      ((hz₁_fr _ (by decide) (by decide)).trans hz1)
      (hz₁_fr _ (by decide) (by decide))
      (by omega) (by simp only [piArr, Array.size_ofFn]; omega)
      (hz₁_pb.symm ▸ hf_pat)
      (hz₁_pib.symm ▸ hf_pi.of_le (by simp only [piArr, Array.size_ofFn]; omega))
      (hz₁_pb.symm ▸ hpat_z₁) (hz₁_pib.symm ▸ hpiArr_holds)
    obtain ⟨z₂, Tadv, hadv_exec, hTadv, hz₂_k, hz₂_mem, hz₂_fr⟩ := hadv
    have hz₂_k_eq : z₂.regs KmpReg.regk = borderLen pat (q + 1) := by
      rw [hz₂_k, hz₁_ch, borderLen_succ hge1 hq_lt]
      have hadv_eq := advance_eq_nextLen (k := k) (pat[q]'hq_lt) hpiArr_tab
        (by simp only [piArr, Array.size_ofFn]; omega)
        (by simpa only [List.size_toArray] using Nat.lt_trans hk_lt_q hq_lt)
      simpa only [List.toList_toArray, hk_eq] using hadv_eq
    have hz₂_fr' : ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 →
        r ≠ KmpReg.regch → z₂.regs r = z.regs r := fun r h1 h2 h3 h4 ↦
      (hz₂_fr r h1 h2 h3).trans (hz₁_fr r h4 h3)
    have hf_piq : Fits w (pib + q) := hf_pi.of_le (by omega)
    have hf_q1 : Fits w (q + 1) := hf_pat.of_le (by omega)
    have hstore : ∃ z₃, ExecWithin (B := .standard) w (ram[
        KmpReg.t0 ← KmpReg.piBase + KmpReg.regidx;
        *KmpReg.t0 ← KmpReg.regk;
        KmpReg.regidx ← KmpReg.regidx + KmpReg.one ]) z₂ z₃ 3 ∧ I z₃ ∧
        z₃.regs KmpReg.regidx = q + 1 ∧ z₃.regs KmpReg.regk = z₂.regs KmpReg.regk := by
      have hz₂_pib : z₂.regs KmpReg.piBase = pib :=
        (hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans hpib
      have hz₂_q : z₂.regs KmpReg.regidx = q :=
        hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)
      have hz₂_o : z₂.regs KmpReg.one = 1 :=
        (hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans hz1
      refine WP.exists_execWithin ?_
      wram_exec [hz₂_pib, hz₂_q, hz₂_o, hf_piq, hf_q1]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        by wram_simp, by wram_simp⟩
      · wram_simp [(hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans hz0]
      · wram_simp [hz₂_o]
      · wram_simp [(hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans hpb]
      · wram_simp [(hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans hpl]
      · wram_simp [hz₂_pib]
      · wram_simp [(hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans htb]
      · wram_simp [(hz₂_fr' _ (by decide) (by decide) (by decide) (by decide)).trans htl]
      · wram_simp
      · wram_simp; omega
      · wram_simp [hz₂_k_eq]
      · intro j hj
        wram_simp at hj
        by_cases hjeq : j = q
        · subst hjeq; wram_simp [hz₂_k_eq]
        · wram_simp [Function.update_of_ne (by omega : pib + j ≠ pib + q), hz₂_mem, hz₁_mem]
          exact hpi_done j (by omega)
      · intro a ha
        wram_simp [Function.update_of_ne (by omega : a ≠ pib + q), hz₂_mem, hz₁_mem]
        exact hframe a ha
    obtain ⟨z₃, hstore_exec, hIz₃, hz₃_q, hz₃_k⟩ := hstore
    refine ⟨z₃, 2 + (Tadv + 3), hload_exec.seq (hadv_exec.seq hstore_exec), hIz₃, ?_⟩
    dsimp only [Φ]
    rw [hz₃_q, hz₃_k]
    omega
  obtain ⟨y, hloop_exec, hIy, hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  obtain ⟨_, _, hpb, hpl, hpib, htb, htl, _, hle, _, hpi_done, hframe⟩ := hIy
  have hq_eq : y.regs KmpReg.regidx = pat.length := by
    simp only [Cond.holds_lt, hpl, not_lt] at hstop
    omega
  have hΦ0 : Φ x₀ = 36 * (pat.length - 1) := by
    dsimp only [Φ]; rw [hx₀_i, hx₀_k]; omega
  refine ⟨y, (hinit_exec.seq hloop_exec).mono (by omega), ?_, hframe, fun r hr ↦ ?_⟩
  · intro ⟨j, hj⟩
    have hj_len : j < pat.length := by
      simpa only [Array.length_toList, computePrefix_size, List.size_toArray] using hj
    have hj_cp : j < (computePrefix pat.toArray).size := by
      rw [computePrefix_size, List.size_toArray]; exact hj_len
    change y.mem (pib + j) = (computePrefix pat.toArray).toList[j]'hj
    rw [hpi_done j (by omega), Array.getElem_toList, getElem_computePrefix pat.toArray j hj_cp,
      List.toList_toArray]
  · fin_cases r <;>
      (dsimp only at hr ⊢;
       first | omega | exact hpb | exact hpl.trans hlen.symm | exact hpib | exact htb | exact htl)

/-- Shared execution proof for `kmpScanCode` and `kmpScanRevCode` (`rev = false` scans `txt`,
`rev = true` scans `txt.reverse`). -/
private theorem kmpScan_common_exec {w : ℕ} (rev : Bool) (pat txt : List ℕ)
    (hpat_pos : 0 < pat.length) (x : Data 12)
    (hplen : x.regs KmpReg.patLen = pat.length)
    (htlen : x.regs KmpReg.txtLen = txt.length)
    (hf_pat : Fits w (x.regs KmpReg.patBase + pat.length))
    (hf_pi : Fits w (x.regs KmpReg.piBase + pat.length))
    (hf_txt : Fits w (x.regs KmpReg.txtBase + txt.length))
    (hpat : Block.HoldsList (x.regs KmpReg.patBase) pat x.mem)
    (hpi : Block.HoldsList (x.regs KmpReg.piBase) (computePrefix pat.toArray).toList x.mem)
    (htxt : Block.HoldsList (x.regs KmpReg.txtBase) txt x.mem) :
    ∃ y, ExecWithin w (if rev then kmpScanRevCode else kmpScanCode) x y (45 * txt.length + 10) ∧
      y.regs KmpReg.regk = kmpScanPrefix pat (if rev then txt.reverse else txt) ∧
      y.mem = x.mem ∧
      ∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r := by
  set pb := x.regs KmpReg.patBase
  set pib := x.regs KmpReg.piBase
  set tb := x.regs KmpReg.txtBase
  let piArr : Array ℕ := computePrefix pat.toArray
  have hpi_size : piArr.size = pat.length := by
    simp only [piArr, computePrefix_size, List.size_toArray]
  have hpi_tab : IsPrefixTableFor pat.toArray piArr := by
    refine ⟨by simp only [hpi_size, List.size_toArray, le_rfl], fun j hj ↦ ?_⟩
    exact getElem_computePrefix pat.toArray j hj
  have hpi_dec : IsDecreasingTable piArr := hpi_tab.isDecreasingTable
  have hpi_get : ∀ (j : ℕ) (hj : j < pat.length),
      x.mem (pib + j) = borderLen pat (j + 1) := by
    intro j hj
    have hj1 : j < piArr.toList.length := by rw [Array.length_toList, hpi_size]; exact hj
    have h1 := hpi.get j hj1
    rw [Array.getElem_toList, getElem_computePrefix pat.toArray j (hpi_size.symm ▸ hj),
      List.toList_toArray] at h1
    exact h1
  set scanTxt := if rev then txt.reverse else txt
  have hscan_len : scanTxt.length = txt.length := by
    cases rev <;> simp [scanTxt]
  have hf0 : Fits w 0 := hf_pat.of_le (by omega)
  have hf1 : Fits w 1 := hf_pat.of_le (by omega)
  let I (z : Data 12) : Prop :=
    z.regs KmpReg.zero = 0 ∧
    z.regs KmpReg.one = 1 ∧
    z.regs KmpReg.patBase = pb ∧
    z.regs KmpReg.patLen = pat.length ∧
    z.regs KmpReg.piBase = pib ∧
    z.regs KmpReg.txtBase = tb ∧
    z.regs KmpReg.txtLen = txt.length ∧
    z.regs KmpReg.regidx ≤ txt.length ∧
    z.regs KmpReg.regk = kmpScanPrefix pat (scanTxt.take (z.regs KmpReg.regidx)) ∧
    z.regs KmpReg.regk ≤ pat.length ∧
    z.mem = x.mem
  let Φ (z : Data 12) : ℕ := 45 * (txt.length - z.regs KmpReg.regidx) + 10 * z.regs KmpReg.regk
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[
      KmpReg.zero ← #0; KmpReg.one ← #1; KmpReg.regidx ← KmpReg.zero;
      KmpReg.regk ← KmpReg.zero ]) x x₀ 4 ∧ I x₀ ∧
      x₀.regs KmpReg.regidx = 0 ∧ x₀.regs KmpReg.regk = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    refine ⟨⟨by wram_simp, by wram_simp, by wram_simp; rfl, by wram_simp [hplen],
      by wram_simp; rfl, by wram_simp; rfl, by wram_simp [htlen], by wram_simp; omega,
      by wram_simp [List.take_zero, kmpScanPrefix_nil], by wram_simp; omega, rfl⟩,
      by wram_simp, by wram_simp⟩
  obtain ⟨x₀, hinit_exec, hIx₀, hx₀_i, hx₀_k⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt KmpReg.regidx KmpReg.txtLen).Holds z →
      ∃ z' T, ExecWithin w (if rev then kmpScanRevStepBody else kmpScanStepBody) z z' T ∧
        I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz0, hz1, hpb, hpl, hpib, htb, htl, hile, hk_eq, hk_le, hmem⟩ hc
    set idx := z.regs KmpReg.regidx
    set k := z.regs KmpReg.regk
    have hidx_lt : idx < txt.length := by simpa only [Cond.holds_lt, htl] using hc
    set k' := if k = pat.length then borderLen pat pat.length else k
    have hk'_lt : k' < pat.length := by
      dsimp only [k']
      split_ifs with hfull
      · exact borderLen_lt hpat_pos (List.ne_nil_of_length_pos hpat_pos)
      · omega
    have hk'_le_k : k' ≤ k := by
      dsimp only [k']
      split_ifs with hfull
      · rw [hfull]; exact le_of_lt (borderLen_lt hpat_pos (List.ne_nil_of_length_pos hpat_pos))
      · exact le_rfl
    have hch_eq : scanTxt[idx]'(by omega) =
        if rev then txt[txt.length - 1 - idx]'(by omega) else txt[idx]'hidx_lt := by
      cases rev <;> simp [scanTxt, List.getElem_reverse]
    have hread_pi : z.mem (pib + (pat.length - 1)) = borderLen pat pat.length := by
      rw [hmem, hpi_get (pat.length - 1) (by omega), Nat.sub_add_cancel hpat_pos]
    have hf_pm1 : Fits w (pat.length - 1) := hf_pat.of_le (by omega)
    have hf_pipm1 : Fits w (pib + (pat.length - 1)) := hf_pi.of_le (by omega)
    have hf_tm1 : Fits w (txt.length - 1) := hf_txt.of_le (by omega)
    have hf_tm1i : Fits w (txt.length - 1 - idx) := hf_txt.of_le (by omega)
    have hf_tidx : Fits w (tb + idx) := hf_txt.of_le (by omega)
    have hf_tridx : Fits w (tb + (txt.length - 1 - idx)) := hf_txt.of_le (by omega)
    have hpre : ∃ z₁, ExecWithin (B := .standard) w (if rev then
        ram[
          if KmpReg.regk = KmpReg.patLen then [
            KmpReg.t0 ← KmpReg.patLen - KmpReg.one;
            KmpReg.t0 ← KmpReg.piBase + KmpReg.t0;
            KmpReg.regk ← *KmpReg.t0
          ] else [ KmpReg.go ← #0 ];
          KmpReg.t0 ← KmpReg.txtLen - KmpReg.one;
          KmpReg.t0 ← KmpReg.t0 - KmpReg.regidx;
          KmpReg.t0 ← KmpReg.txtBase + KmpReg.t0;
          KmpReg.regch ← *KmpReg.t0 ]
      else
        ram[
          if KmpReg.regk = KmpReg.patLen then [
            KmpReg.t0 ← KmpReg.patLen - KmpReg.one;
            KmpReg.t0 ← KmpReg.piBase + KmpReg.t0;
            KmpReg.regk ← *KmpReg.t0
          ] else [ KmpReg.go ← #0 ];
          KmpReg.t0 ← KmpReg.txtBase + KmpReg.regidx;
          KmpReg.regch ← *KmpReg.t0 ]) z z₁ 10 ∧
        z₁.regs KmpReg.regk = k' ∧
        z₁.regs KmpReg.regch = scanTxt[idx]'(by omega) ∧
        z₁.mem = z.mem ∧
        ∀ r : Fin 12, r ≠ KmpReg.regk → r ≠ KmpReg.go → r ≠ KmpReg.t0 → r ≠ KmpReg.regch →
          z₁.regs r = z.regs r := by
      cases rev
      · have hread_t : z.mem (tb + idx) = txt[idx]'hidx_lt := by
          rw [hmem]; exact htxt.get idx hidx_lt
        refine WP.exists_execWithin ?_
        simp only [Bool.false_eq_true, ↓reduceIte]
        wram_exec [hz1, hpl, hpib, htb, hread_pi, hread_t, hf0, hf_pm1, hf_pipm1, hf_tidx]
        · refine ⟨by wram_simp [k', k, hc],
            by wram_simp [hch_eq, idx, hread_t, Bool.false_eq_true], rfl,
            fun r h1 _ h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h3,
            Function.update_of_ne h4]
        · refine ⟨by wram_simp [k', k, hc],
            by wram_simp [hch_eq, idx, hread_t, Bool.false_eq_true], rfl,
            fun r _ h2 h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3,
            Function.update_of_ne h4]
      · have hread_t : z.mem (tb + (txt.length - 1 - idx)) =
            txt[txt.length - 1 - idx]'(by omega) := by
          rw [hmem]; exact htxt.get _ (by omega)
        refine WP.exists_execWithin ?_
        simp only [↓reduceIte]
        wram_exec [hz1, hpl, hpib, htb, htl, hread_pi, hread_t, hf0, hf_pm1, hf_pipm1, hf_tm1,
          hf_tm1i, hf_tridx]
        · refine ⟨by wram_simp [k', k, hc],
            by wram_simp [hch_eq, idx, hread_t, Bool.false_eq_true], rfl,
            fun r h1 _ h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h3,
            Function.update_of_ne h4]
        · refine ⟨by wram_simp [k', k, hc],
            by wram_simp [hch_eq, idx, hread_t, Bool.false_eq_true], rfl,
            fun r _ h2 h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3,
            Function.update_of_ne h4]
    obtain ⟨z₁, hpre_exec, hz₁_k, hz₁_ch, hz₁_mem, hz₁_fr⟩ := hpre
    have hz₁_pb : z₁.regs KmpReg.patBase = pb :=
      (hz₁_fr _ (by decide) (by decide) (by decide) (by decide)).trans hpb
    have hz₁_pib : z₁.regs KmpReg.piBase = pib :=
      (hz₁_fr _ (by decide) (by decide) (by decide) (by decide)).trans hpib
    have hadv := kmpAdvance_spec pat piArr hpi_dec k' z₁
      ((hz₁_fr _ (by decide) (by decide) (by decide) (by decide)).trans hz0)
      ((hz₁_fr _ (by decide) (by decide) (by decide) (by decide)).trans hz1)
      hz₁_k hk'_lt (by omega)
      (hz₁_pb.symm ▸ hf_pat) (hz₁_pib.symm ▸ hpi_size.symm ▸ hf_pi)
      (hz₁_pb.symm ▸ hz₁_mem.symm ▸ hmem.symm ▸ hpat)
      (hz₁_pib.symm ▸ hz₁_mem.symm ▸ hmem.symm ▸ hpi)
    obtain ⟨z₂, Tadv, hadv_exec, hTadv, hz₂_k, hz₂_mem, hz₂_fr⟩ := hadv
    have hadv_eq := advance_eq_nextLen (k := k') (scanTxt[idx]'(by omega)) hpi_tab (by omega)
      (by simpa only [List.size_toArray] using hk'_lt)
    have hz₂_k_eq : z₂.regs KmpReg.regk = kmpScanPrefix pat (scanTxt.take (idx + 1)) := by
      rw [hz₂_k, hz₁_ch, hadv_eq, List.toList_toArray, List.take_add_one,
        List.getElem?_eq_getElem (by omega), Option.toList_some, kmpScanPrefix_append_singleton,
        ← hk_eq]
    have hz₂_k_le : z₂.regs KmpReg.regk ≤ pat.length := by
      rw [hz₂_k, hz₁_ch, hadv_eq, List.toList_toArray]
      have := nextLen_le_succ pat k' (scanTxt[idx]'(by omega))
      omega
    have hf_i1 : Fits w (idx + 1) := hf_txt.of_le (by omega)
    have hz₂_i : z₂.regs KmpReg.regidx = idx :=
      (hz₂_fr _ (by decide) (by decide) (by decide)).trans
        (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))
    have hz₂_o : z₂.regs KmpReg.one = 1 :=
      ((hz₂_fr _ (by decide) (by decide) (by decide)).trans
        (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))).trans hz1
    let z₃ := z₂.set KmpReg.regidx (idx + 1)
    have hinc : ExecWithin (B := .standard) w (ram[ KmpReg.regidx ← KmpReg.regidx + KmpReg.one ])
        z₂ z₃ 1 := by
      have h := ExecWithin.bin (w := w) (f := .add) (d := KmpReg.regidx)
        (i := KmpReg.regidx) (j := KmpReg.one) (x := z₂)
        (by simpa only [BinOp.eval, hz₂_i, hz₂_o] using hf_i1)
      simpa only [z₃, BinOp.eval, hz₂_i, hz₂_o] using h
    have hbody_exec : ExecWithin w (if rev then kmpScanRevStepBody else kmpScanStepBody)
        z z₃ (10 + (Tadv + 1)) := by
      cases rev
      · exact hpre_exec.seq (hadv_exec.seq hinc)
      · exact hpre_exec.seq (hadv_exec.seq hinc)
    refine ⟨z₃, 10 + (Tadv + 1), hbody_exec, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.zero ≠ KmpReg.regidx)]
        exact ((hz₂_fr _ (by decide) (by decide) (by decide)).trans
          (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))).trans hz0
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.one ≠ KmpReg.regidx), hz₂_o]
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.patBase ≠ KmpReg.regidx)]
        exact (hz₂_fr _ (by decide) (by decide) (by decide)).trans hz₁_pb
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.patLen ≠ KmpReg.regidx)]
        exact ((hz₂_fr _ (by decide) (by decide) (by decide)).trans
          (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))).trans hpl
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.piBase ≠ KmpReg.regidx)]
        exact (hz₂_fr _ (by decide) (by decide) (by decide)).trans hz₁_pib
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.txtBase ≠ KmpReg.regidx)]
        exact ((hz₂_fr _ (by decide) (by decide) (by decide)).trans
          (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))).trans htb
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.txtLen ≠ KmpReg.regidx)]
        exact ((hz₂_fr _ (by decide) (by decide) (by decide)).trans
          (hz₁_fr _ (by decide) (by decide) (by decide) (by decide))).trans htl
      · simp only [z₃, Data.set_regs, Function.update_self]; omega
      · simp only [z₃, Data.set_regs, Function.update_self,
          Function.update_of_ne (by decide : KmpReg.regk ≠ KmpReg.regidx), hz₂_k_eq]
      · simp only [z₃, Data.set_regs,
          Function.update_of_ne (by decide : KmpReg.regk ≠ KmpReg.regidx)]
        exact hz₂_k_le
      · simp only [z₃, Data.set_mem, hz₂_mem, hz₁_mem, hmem]
    · dsimp only [Φ, z₃]
      simp only [Data.set_regs, Function.update_self,
        Function.update_of_ne (by decide : KmpReg.regk ≠ KmpReg.regidx)]
      omega
  obtain ⟨y, hloop_exec, hIy, hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  obtain ⟨_, _, hpb, hpl, hpib, htb, htl, hile, hk_eq, _, hymem⟩ := hIy
  have hidx_eq : y.regs KmpReg.regidx = txt.length := by
    simp only [Cond.holds_lt, htl, not_lt] at hstop
    omega
  have hΦ0 : Φ x₀ = 45 * txt.length := by
    dsimp only [Φ]; rw [hx₀_i, hx₀_k]; omega
  have hfull_exec : ExecWithin w (if rev then kmpScanRevCode else kmpScanCode) x y
      (4 + (Φ x₀ + 2)) := by
    cases rev
    · exact hinit_exec.seq hloop_exec
    · exact hinit_exec.seq hloop_exec
  refine ⟨y, hfull_exec.mono (by omega), ?_, hymem, fun r hr ↦ ?_⟩
  · rw [hk_eq, hidx_eq, ← hscan_len, List.take_length]
  · fin_cases r <;>
      (dsimp only at hr ⊢;
       first | omega | exact hpb | exact hpl.trans hplen.symm | exact hpib | exact htb |
         exact htl.trans htlen.symm)

/-- Forward KMP scanner execution theorem: computes `longestSuffixMatch pat txt` into
`KmpReg.regk` within `45 * |txt| + 10` instructions without modifying memory. -/
theorem kmpScanCode_exec {w : ℕ} (pat txt : List ℕ) (hpat_pos : 0 < pat.length) (x : Data 12)
    (hplen : x.regs KmpReg.patLen = pat.length)
    (htlen : x.regs KmpReg.txtLen = txt.length)
    (hf_pat : Fits w (x.regs KmpReg.patBase + pat.length))
    (hf_pi : Fits w (x.regs KmpReg.piBase + pat.length))
    (hf_txt : Fits w (x.regs KmpReg.txtBase + txt.length))
    (hpat : Block.HoldsList (x.regs KmpReg.patBase) pat x.mem)
    (hpi : Block.HoldsList (x.regs KmpReg.piBase) (computePrefix pat.toArray).toList x.mem)
    (htxt : Block.HoldsList (x.regs KmpReg.txtBase) txt x.mem) :
    ∃ y, ExecWithin w kmpScanCode x y (45 * txt.length + 10) ∧
      y.regs KmpReg.regk = longestSuffixMatch pat txt ∧
      y.mem = x.mem ∧
      ∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r := by
  obtain ⟨y, he, hk, hm, hfr⟩ :=
    kmpScan_common_exec false pat txt hpat_pos x hplen htlen hf_pat hf_pi hf_txt hpat hpi htxt
  simp only [Bool.false_eq_true, ↓reduceIte] at he hk
  rw [kmpScanPrefix_eq_longestSuffixMatch pat txt hpat_pos] at hk
  exact ⟨y, he, hk, hm, hfr⟩

/-- Reverse KMP scanner execution theorem: scans `txt` right-to-left against `pat.reverse` and
its failure table to compute `longestPrefixMatch pat txt` into `KmpReg.regk` within
`45 * |txt| + 10` instructions without modifying memory. -/
theorem kmpScanRevCode_exec {w : ℕ} (pat txt : List ℕ) (hpat_pos : 0 < pat.length) (x : Data 12)
    (hplen : x.regs KmpReg.patLen = pat.length)
    (htlen : x.regs KmpReg.txtLen = txt.length)
    (hf_pat : Fits w (x.regs KmpReg.patBase + pat.length))
    (hf_pi : Fits w (x.regs KmpReg.piBase + pat.length))
    (hf_txt : Fits w (x.regs KmpReg.txtBase + txt.length))
    (hpat : Block.HoldsList (x.regs KmpReg.patBase) pat.reverse x.mem)
    (hpi : Block.HoldsList (x.regs KmpReg.piBase) (computePrefix pat.reverse.toArray).toList x.mem)
    (htxt : Block.HoldsList (x.regs KmpReg.txtBase) txt x.mem) :
    ∃ y, ExecWithin w kmpScanRevCode x y (45 * txt.length + 10) ∧
      y.regs KmpReg.regk = longestPrefixMatch pat txt ∧
      y.mem = x.mem ∧
      ∀ r : Fin 12, r.val < 5 → y.regs r = x.regs r := by
  have hrev_len : pat.reverse.length = pat.length := List.length_reverse
  obtain ⟨y, he, hk, hm, hfr⟩ :=
    kmpScan_common_exec true pat.reverse txt (by omega) x (hplen.trans hrev_len.symm) htlen
      (hrev_len.symm ▸ hf_pat) (hrev_len.symm ▸ hf_pi) hf_txt hpat hpi htxt
  simp only [↓reduceIte] at he hk
  rw [kmpScanPrefix_reverse_eq_longestPrefixMatch pat txt hpat_pos] at hk
  exact ⟨y, he, hk, hm, hfr⟩

end Papers.arxiv_2411_03784
