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

public import Papers.arxiv_2411_03784.WordRAM.BipartitePrep
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Word-RAM Bipartite Pattern Matching: Edge-Query Subroutines

This module provides the four lazy-cached per-edge Word-RAM subroutines and uncached-label
potential lemmas used by `bpmQueryCode` (`Papers.arxiv_2411_03784.WordRAM.Bipartite`) to
establish Theorem 2 (`\label{the:bpm}`, `main.tex:210-212`).

## Main definitions

* `Papers.arxiv_2411_03784.BpmQReg`: register convention for `bpmQueryCode`.
* `Papers.arxiv_2411_03784.bpmGetUCode`, `bpmGetVCode`: lazy-cached `a(u)` and `b(v)` lookups.
* `Papers.arxiv_2411_03784.bpmComputeEdgeAPCode`: `O(1)` `PrefSuf` dispatch per edge.
* `Papers.arxiv_2411_03784.bpmEmitEdgeCode`: conditional 6-word output emission and counter step.
* `Papers.arxiv_2411_03784.uncachedLenSum`: amortized potential over uncached vertex labels.

## Main results

* `Papers.arxiv_2411_03784.bpmGetUCode_exec`, `bpmGetVCode_exec`: amortized `O(1)` per cached
  lookup, paying `45 * |label|` once on first touch.
* `Papers.arxiv_2411_03784.bpmComputeEdgeAPCode_exec`, `bpmEmitEdgeCode_exec`: `O(1)` edge
  evaluation and emission.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Finset

/-! ## Registers and subroutines for `bpmQueryCode` -/

namespace BpmQReg

/-- Input: 12-word configuration block base address `cfgBase`. -/
abbrev cfgBase : Fin 27 := 0
/-- Output: number of matching edges emitted at `[outBase, outBase + 6 * outCnt)`. -/
abbrev outCnt : Fin 27 := 1
/-- Current edge loop index. -/
abbrev eIdx : Fin 27 := 2
/-- Current edge left vertex `u`. -/
abbrev rU : Fin 27 := 3
/-- Current edge right vertex `v`. -/
abbrev rV : Fin 27 := 4
/-- Cached `longestSuffixMatch P (uLabels[u])`. -/
abbrev rA : Fin 27 := 5
/-- Cached `longestPrefixMatch P (vLabels[v])`. -/
abbrev rB : Fin 27 := 6
/-- Pattern length `m = |P|`. -/
abbrev rM : Fin 27 := 7
/-- Edge count `|E|`. -/
abbrev rECnt : Fin 27 := 8
/-- Scratch / callee argument register `w0`. -/
abbrev w0 : Fin 27 := 9
/-- Scratch / callee argument register `w1`. -/
abbrev w1 : Fin 27 := 10
/-- Scratch / callee argument register `w2`. -/
abbrev w2 : Fin 27 := 11
/-- Output `CompactAP.start` register `w3`. -/
abbrev w3 : Fin 27 := 12
/-- Output `CompactAP.step` register `w4`. -/
abbrev w4 : Fin 27 := 13
/-- Output `CompactAP.count` register `w5`. -/
abbrev w5 : Fin 27 := 14
private abbrev w6 : Fin 27 := 15
private abbrev w7 : Fin 27 := 16

end BpmQReg

private def bpmShiftMap {k : ℕ} (hk : k + 9 ≤ 27) (r : Fin k) : Fin 27 :=
  ⟨r.val + 9, by omega⟩

private theorem bpmShiftMap_inj {k : ℕ} (hk : k + 9 ≤ 27) :
    (bpmShiftMap hk).Injective := by
  intro a b h
  have : a.val + 9 = b.val + 9 := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem bpmShiftMap_ne_low {k : ℕ} (hk : k + 9 ≤ 27) (r : Fin 27) (hr : r.val < 9)
    (j : Fin k) : bpmShiftMap hk j ≠ r := by
  intro h
  have := congrArg Fin.val h
  dsimp only [bpmShiftMap] at this
  omega

private def bpmKmpMap : Fin 12 → Fin 27 := bpmShiftMap (by omega)
private def bpmLinQMap : Fin 18 → Fin 27 := bpmShiftMap (by omega)

/-- Lazy-cached Word-RAM lookup for `a(u) = longestSuffixMatch P (uLabels[u])`. -/
def bpmGetUCode : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← #9; w0 ← cfgBase + w0; w0 ← *w0; w0 ← w0 + rU; w1 ← *w0; w2 ← #0 ])
    (.branch (.eq w1 w2)
      (.seq (ram[ w0 ← *cfgBase; w6 ← #2; w0 ← w0 + w6; w1 ← rM; w2 ← w0 + rM; w2 ← w2 + rM ])
        (.seq (ram[ w6 ← #1; w6 ← cfgBase + w6; w6 ← *w6; w6 ← w6 + rU; w6 ← *w6 ])
          (.seq (ram[ w7 ← #3; w7 ← cfgBase + w7; w7 ← *w7; w3 ← w7 + w6 ])
            (.seq (ram[ w6 ← #2; w6 ← cfgBase + w6; w6 ← *w6; w6 ← w6 + rU; w4 ← *w6 ])
              (.seq (kmpScanCode.rename bpmKmpMap)
                (.seq (ram[ rA ← w5; w6 ← #1; w5 ← rA + w6 ])
                  (ram[ w0 ← #9; w0 ← cfgBase + w0; w0 ← *w0; w0 ← w0 + rU; *w0 ← w5 ])))))))
      (ram[ w6 ← #1; rA ← w1 - w6 ]))

/-- Lazy-cached Word-RAM lookup for `b(v) = longestPrefixMatch P (vLabels[v])`. -/
def bpmGetVCode : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← #10; w0 ← cfgBase + w0; w0 ← *w0; w0 ← w0 + rV; w1 ← *w0; w2 ← #0 ])
    (.branch (.eq w1 w2)
      (.seq (ram[ w0 ← *cfgBase; w6 ← #2; w0 ← w0 + w6; w0 ← w0 + rM; w1 ← rM ])
        (.seq (ram[ w2 ← w0 + rM; w2 ← w2 + rM ])
          (.seq (ram[ w6 ← #4; w6 ← cfgBase + w6; w6 ← *w6; w6 ← w6 + rV; w6 ← *w6 ])
            (.seq (ram[ w7 ← #6; w7 ← cfgBase + w7; w7 ← *w7; w3 ← w7 + w6 ])
              (.seq (ram[ w6 ← #5; w6 ← cfgBase + w6; w6 ← *w6; w6 ← w6 + rV; w4 ← *w6 ])
                (.seq (kmpScanRevCode.rename bpmKmpMap)
                  (.seq (ram[ rB ← w5; w6 ← #1; w5 ← rB + w6 ])
                    (ram[ w0 ← #10; w0 ← cfgBase + w0; w0 ← *w0; w0 ← w0 + rV; *w0 ← w5 ]))))))))
      (ram[ w6 ← #1; rB ← w1 - w6 ]))

/-- `O(1)` Word-RAM dispatch computing `bpmEdgeCompact P rA rB` into `(w3, w4, w5)`. -/
def bpmComputeEdgeAPCode : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← #0 ])
    (.branch (.eq rA w0)
      (ram[
        if rB = rM then [ w3 ← #0; w4 ← #1; w5 ← #1 ]
        else [ w3 ← #0; w4 ← #1; w5 ← #0 ] ])
      (.branch (.eq rB w0)
        (ram[
          if rA = rM then [ w3 ← #0; w4 ← #1; w5 ← #1 ]
          else [ w3 ← #0; w4 ← #1; w5 ← #0 ] ])
        (.seq (ram[ w6 ← #1; w0 ← rA - w6; w1 ← rM - rB; w2 ← *cfgBase ])
          (.seq (ram[ w6 ← #2; w2 ← w2 + w6; w6 ← #4; w6 ← w6 * rM; w2 ← w2 + w6 ])
            (linearPrefSufQueryCode.rename bpmLinQMap)))))

/-- Conditionally writes the 6-word record `(u, v, a, start, step, count)` and increments `eIdx`. -/
def bpmEmitEdgeCode : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← #0 ])
    (.seq (.branch (.lt w0 w5)
        (.seq (ram[ w0 ← #11; w0 ← cfgBase + w0; w0 ← *w0; w1 ← #6; w1 ← w1 * outCnt;
                    w0 ← w0 + w1 ])
          (.seq (ram[ *w0 ← rU; w1 ← #1; w0 ← w0 + w1; *w0 ← rV; w0 ← w0 + w1; *w0 ← rA ])
            (ram[ w0 ← w0 + w1; *w0 ← w3; w0 ← w0 + w1; *w0 ← w4; w0 ← w0 + w1; *w0 ← w5;
                  outCnt ← outCnt + w1 ])))
        (ram[ w0 ← #0 ]))
      (ram[ w1 ← #1; eIdx ← eIdx + w1 ]))

/-! ## Uncached-label potential helpers -/

/-- Sum of lengths of labels whose lazy cache entry is still `0`. -/
def uncachedLenSum (labels : List (List ℕ)) (cacheBase : ℕ) (mem : ℕ → ℕ) : ℕ :=
  ∑ i ∈ (Finset.range labels.length).filter (fun i ↦ mem (cacheBase + i) = 0),
    (labels.getD i []).length

/-- `uncachedLenSum` is bounded by the total label length `(labels.map List.length).sum`. -/
theorem uncachedLenSum_le_total (labels : List (List ℕ)) (cacheBase : ℕ) (mem : ℕ → ℕ) :
    uncachedLenSum labels cacheBase mem ≤ (labels.map List.length).sum := by
  unfold uncachedLenSum
  calc ∑ i ∈ (Finset.range labels.length).filter (fun i ↦ mem (cacheBase + i) = 0),
        (labels.getD i []).length
      ≤ ∑ i ∈ Finset.range labels.length, (labels.getD i []).length :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = (labels.map List.length).sum := by
        induction labels using List.reverseRecOn with
        | nil => simp
        | append_singleton l a ih =>
          rw [List.length_append, List.length_singleton, Finset.sum_range_succ,
            List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          have hlast : ((l ++ [a]).getD l.length []).length = a.length := by
            simp [List.getD_eq_getElem?_getD]
          rw [hlast]
          congr 1
          rw [← ih]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Writing a nonzero cache entry drops `uncachedLenSum` by exactly `labels[idx].length`. -/
theorem uncachedLenSum_update_nonzero (labels : List (List ℕ)) (cacheBase : ℕ)
    (mem : ℕ → ℕ) {idx val : ℕ} (hidx : idx < labels.length)
    (h0 : mem (cacheBase + idx) = 0) (hval : val ≠ 0) :
    uncachedLenSum labels cacheBase (Function.update mem (cacheBase + idx) val) +
      (labels[idx]'hidx).length = uncachedLenSum labels cacheBase mem := by
  unfold uncachedLenSum
  set S := (Finset.range labels.length).filter (fun i ↦ mem (cacheBase + i) = 0)
  set S' := (Finset.range labels.length).filter
    (fun i ↦ Function.update mem (cacheBase + idx) val (cacheBase + i) = 0)
  have hmem : idx ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx, h0⟩
  have hS' : S' = S.erase idx := by
    ext i
    simp only [S', S, Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    by_cases hi : i = idx
    · subst hi; simp [hval]
    · simp [hi]
  have hget : (labels.getD idx []).length = (labels[idx]'hidx).length := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  rw [← hget, hS', Finset.sum_erase_add S _ hmem]

/-- `uncachedLenSum` depends only on memory values at `[cacheBase, cacheBase + labels.length)`. -/
theorem uncachedLenSum_congr (labels : List (List ℕ)) (cacheBase : ℕ)
    (m₁ m₂ : ℕ → ℕ) (h : ∀ i < labels.length, m₁ (cacheBase + i) = m₂ (cacheBase + i)) :
    uncachedLenSum labels cacheBase m₁ = uncachedLenSum labels cacheBase m₂ := by
  unfold uncachedLenSum
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hi ↦ by rw [h i hi]

/-! ## Execution lemmas for the four subroutines -/

/-- Execution and amortized potential bound for `bpmGetUCode`. -/
theorem bpmGetUCode_exec {w cfgBase u : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} (z₁ : Data 27)
    (hmpos : 0 < P.length) (hu_lt : u < G.uLabels.length)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G z₁.mem)
    (hpat : BpmPatternRep g.prepBase P z₁.mem)
    (hG : BipartiteGraphRep g G z₁.mem)
    (hz_ac : ∀ (u' : ℕ) (hu' : u' < G.uLabels.length),
      z₁.mem (g.aCacheBase + u') = 0 ∨
      z₁.mem (g.aCacheBase + u') = longestSuffixMatch P (G.uLabels[u']'hu') + 1)
    (hc_reg : z₁.regs BpmQReg.cfgBase = cfgBase)
    (hm_reg : z₁.regs BpmQReg.rM = P.length)
    (hu_reg : z₁.regs BpmQReg.rU = u) :
    let uLbl := G.uLabels[u]'hu_lt
    let aVal := longestSuffixMatch P uLbl
    ∃ z₂ TU, ExecWithin w bpmGetUCode z₁ z₂ TU ∧
      (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rA → z₂.regs r = z₁.regs r) ∧
      z₂.regs BpmQReg.rA = aVal ∧
      (∀ a, a ≠ g.aCacheBase + u → z₂.mem a = z₁.mem a) ∧
      (∀ (u' : ℕ) (hu' : u' < G.uLabels.length),
        z₂.mem (g.aCacheBase + u') = 0 ∨
        z₂.mem (g.aCacheBase + u') = longestSuffixMatch P (G.uLabels[u']'hu') + 1) ∧
      TU + 45 * uncachedLenSum G.uLabels g.aCacheBase z₂.mem ≤
        55 + 45 * uncachedLenSum G.uLabels g.aCacheBase z₁.mem := by
  intro uLbl aVal
  set m := P.length
  have ha_le_m : aVal ≤ m := longestSuffixMatch_le_length P uLbl
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf1 : Fits w 1 := hvalid.fit_cfg.of_le (by omega)
  have hf2 : Fits w 2 := hvalid.fit_cfg.of_le (by omega)
  have hf3 : Fits w 3 := hvalid.fit_cfg.of_le (by omega)
  have hf9 : Fits w 9 := hvalid.fit_cfg.of_le (by omega)
  have h9 := hcfg.2.2.2.2.2.2.2.2.2.1
  have hpre : ∃ za, ExecWithin (B := .standard) w (ram[
      BpmQReg.w0 ← #9; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
      BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.rU; BpmQReg.w1 ← *BpmQReg.w0;
      BpmQReg.w2 ← #0 ]) z₁ za 6 ∧
      (∀ r : Fin 27, r.val < 9 → za.regs r = z₁.regs r) ∧
      za.regs BpmQReg.w1 = z₁.mem (g.aCacheBase + u) ∧ za.regs BpmQReg.w2 = 0 ∧
      za.mem = z₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hc_reg, hu_reg, h9, hf0, hf9, hvalid.fit_cfg.of_le (by omega : cfgBase + 9 ≤ _),
      hvalid.fit_aCache.of_le (by omega : g.aCacheBase + u ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨za, he_pre, ha_fr, ha_w1, ha_w2, ha_mem⟩ := hpre
  have ha_c : za.regs BpmQReg.cfgBase = cfgBase := (ha_fr _ (by decide)).trans hc_reg
  have ha_m : za.regs BpmQReg.rM = m := (ha_fr _ (by decide)).trans hm_reg
  have ha_u : za.regs BpmQReg.rU = u := (ha_fr _ (by decide)).trans hu_reg
  rcases hz_ac u hu_lt with hac0 | hac_hit
  · have hc0 : (Cond.eq BpmQReg.w1 BpmQReg.w2).Holds za := by
      simp only [Cond.holds_eq, ha_w1, ha_w2, hac0]
    obtain ⟨hP_h, _, hpiP_h, _, _⟩ := hpat.2 hmpos
    obtain ⟨hu_len, hu_off, hu_blk⟩ := hG.1 u hu_lt
    have h0c : z₁.mem cfgBase = g.prepBase := by simpa only [Nat.add_zero] using hcfg.1
    have h1c := hcfg.2.1
    have h2c := hcfg.2.2.1
    have h3c := hcfg.2.2.2.1
    have hs1 : ∃ zb, ExecWithin (B := .standard) w (ram[
        BpmQReg.w0 ← *BpmQReg.cfgBase; BpmQReg.w6 ← #2;
        BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w6; BpmQReg.w1 ← BpmQReg.rM;
        BpmQReg.w2 ← BpmQReg.w0 + BpmQReg.rM; BpmQReg.w2 ← BpmQReg.w2 + BpmQReg.rM ]) za zb 6 ∧
        (∀ r : Fin 27, r.val < 9 → zb.regs r = z₁.regs r) ∧
        zb.regs BpmQReg.w0 = g.prepBase + 2 ∧ zb.regs BpmQReg.w1 = m ∧
        zb.regs BpmQReg.w2 = g.prepBase + 2 + 2 * m ∧ zb.mem = z₁.mem := by
      clear he_pre hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [ha_c, ha_m, ha_mem, h0c, hf2,
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 ≤ _),
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + m ≤ _),
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + m + m ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp; omega, ha_mem⟩
      have h := ha_fr r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    obtain ⟨zb, he1, hb_fr, hb_w0, hb_w1, hb_w2, hb_mem⟩ := hs1
    have hb_c : zb.regs BpmQReg.cfgBase = cfgBase := (hb_fr _ (by decide)).trans hc_reg
    have hb_u : zb.regs BpmQReg.rU = u := (hb_fr _ (by decide)).trans hu_reg
    have hs2 : ∃ zc, ExecWithin (B := .standard) w (ram[
        BpmQReg.w6 ← #1; BpmQReg.w6 ← BpmQReg.cfgBase + BpmQReg.w6; BpmQReg.w6 ← *BpmQReg.w6;
        BpmQReg.w6 ← BpmQReg.w6 + BpmQReg.rU; BpmQReg.w6 ← *BpmQReg.w6 ]) zb zc 5 ∧
        (∀ r : Fin 27, r.val < 12 → zc.regs r = zb.regs r) ∧
        zc.regs BpmQReg.w6 = z₁.mem (g.uOffBase + u) ∧ zc.mem = z₁.mem := by
      clear he_pre he1 hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [hb_c, hb_u, hb_mem, h1c, hf1, hvalid.fit_cfg.of_le (by omega : cfgBase + 1 ≤ _),
        hvalid.fit_uOff.of_le (by omega : g.uOffBase + u ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, hb_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨zc, he2, hc_fr, hc_w6, hc_mem⟩ := hs2
    have hc_c : zc.regs BpmQReg.cfgBase = cfgBase := (hc_fr _ (by decide)).trans hb_c
    have hc_u : zc.regs BpmQReg.rU = u := (hc_fr _ (by decide)).trans hb_u
    have hs3 : ∃ zd, ExecWithin (B := .standard) w (ram[
        BpmQReg.w7 ← #3; BpmQReg.w7 ← BpmQReg.cfgBase + BpmQReg.w7; BpmQReg.w7 ← *BpmQReg.w7;
        BpmQReg.w3 ← BpmQReg.w7 + BpmQReg.w6 ]) zc zd 4 ∧
        (∀ r : Fin 27, r.val < 12 → zd.regs r = zc.regs r) ∧
        zd.regs BpmQReg.w3 = g.uCharBase + z₁.mem (g.uOffBase + u) ∧ zd.mem = z₁.mem := by
      clear he_pre he1 he2 hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [hc_c, hc_w6, hc_mem, h3c, hf3, hvalid.fit_cfg.of_le (by omega : cfgBase + 3 ≤ _),
        hvalid.fit_uChar.of_le (by omega : g.uCharBase + z₁.mem (g.uOffBase + u) ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, hc_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨zd, he3, hd_fr, hd_w3, hd_mem⟩ := hs3
    have hd_c : zd.regs BpmQReg.cfgBase = cfgBase := (hd_fr _ (by decide)).trans hc_c
    have hd_u : zd.regs BpmQReg.rU = u := (hd_fr _ (by decide)).trans hc_u
    have hs4 : ∃ ze, ExecWithin (B := .standard) w (ram[
        BpmQReg.w6 ← #2; BpmQReg.w6 ← BpmQReg.cfgBase + BpmQReg.w6; BpmQReg.w6 ← *BpmQReg.w6;
        BpmQReg.w6 ← BpmQReg.w6 + BpmQReg.rU; BpmQReg.w4 ← *BpmQReg.w6 ]) zd ze 5 ∧
        (∀ r : Fin 27, r.val < 13 → ze.regs r = zd.regs r) ∧
        ze.regs BpmQReg.w4 = uLbl.length ∧ ze.mem = z₁.mem := by
      clear he_pre he1 he2 he3 hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [hd_c, hd_u, hd_mem, h2c, hu_len, hf2,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 2 ≤ _),
        hvalid.fit_uLen.of_le (by omega : g.uLenBase + u ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [uLbl], hd_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨ze, he4, he_fr, he_w4, he_mem⟩ := hs4
    have he_w0 : ze.regs BpmQReg.w0 = g.prepBase + 2 :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans ((hc_fr _ (by decide)).trans hb_w0))
    have he_w1 : ze.regs BpmQReg.w1 = m :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans ((hc_fr _ (by decide)).trans hb_w1))
    have he_w2 : ze.regs BpmQReg.w2 = g.prepBase + 2 + 2 * m :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans ((hc_fr _ (by decide)).trans hb_w2))
    have he_w3 : ze.regs BpmQReg.w3 = g.uCharBase + z₁.mem (g.uOffBase + u) :=
      (he_fr _ (by decide)).trans hd_w3
    have he_low : ∀ r : Fin 27, r.val < 9 → ze.regs r = z₁.regs r := fun r hr ↦
      (he_fr r (by omega)).trans
        ((hd_fr r (by omega)).trans ((hc_fr r (by omega)).trans (hb_fr r hr)))
    obtain ⟨zf, he5, ⟨hf_k, hf_mem, _⟩, hf_rfr⟩ :=
      ExecWithin.rename_post (bpmShiftMap_inj (k := 12) (by omega))
        (kmpScanCode_exec P uLbl hmpos (ze.comap bpmKmpMap)
          (by change ze.regs BpmQReg.w1 = m; exact he_w1)
          (by change ze.regs BpmQReg.w4 = uLbl.length; exact he_w4)
          (by
            change Fits w (ze.regs BpmQReg.w0 + m)
            rw [he_w0]; exact hvalid.fit_prep.of_le (by omega))
          (by
            change Fits w (ze.regs BpmQReg.w2 + m)
            rw [he_w2]; exact hvalid.fit_prep.of_le (by omega))
          (by
            change Fits w (ze.regs BpmQReg.w3 + uLbl.length)
            rw [he_w3]; exact hvalid.fit_uChar.of_le (by dsimp only [uLbl] at *; omega))
          (by change Block.HoldsList (ze.regs BpmQReg.w0) P ze.mem; rwa [he_w0, he_mem])
          (by change Block.HoldsList (ze.regs BpmQReg.w2) _ ze.mem; rwa [he_w2, he_mem])
          (by change Block.HoldsList (ze.regs BpmQReg.w3) uLbl ze.mem; rwa [he_w3, he_mem]))
    change zf.regs BpmQReg.w5 = aVal at hf_k
    have hf_mem' : zf.mem = z₁.mem := hf_mem.trans he_mem
    have hf_low : ∀ r : Fin 27, r.val < 9 → zf.regs r = z₁.regs r := fun r hr ↦
      (hf_rfr r (bpmShiftMap_ne_low _ r hr)).trans (he_low r hr)
    have hs6 : ∃ zg, ExecWithin (B := .standard) w (ram[
        BpmQReg.rA ← BpmQReg.w5; BpmQReg.w6 ← #1; BpmQReg.w5 ← BpmQReg.rA + BpmQReg.w6 ])
        zf zg 3 ∧
        (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rA → zg.regs r = z₁.regs r) ∧
        zg.regs BpmQReg.rA = aVal ∧ zg.regs BpmQReg.w5 = aVal + 1 ∧ zg.mem = z₁.mem := by
      clear he_pre he1 he2 he3 he4 he5 hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [hf_k, hf1, hvalid.fit_prep.of_le (by omega : aVal + 1 ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp, by wram_simp, hf_mem'⟩
      have h := hf_low r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | contradiction | wram_simp [h])
    obtain ⟨zg, he6, hg_fr, hg_A, hg_w5, hg_mem⟩ := hs6
    have hg_c : zg.regs BpmQReg.cfgBase = cfgBase := (hg_fr _ (by decide) (by decide)).trans hc_reg
    have hg_u : zg.regs BpmQReg.rU = u := (hg_fr _ (by decide) (by decide)).trans hu_reg
    have hs7 : ∃ z₂, ExecWithin (B := .standard) w (ram[
        BpmQReg.w0 ← #9; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
        BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.rU; *BpmQReg.w0 ← BpmQReg.w5 ]) zg z₂ 5 ∧
        (∀ r : Fin 27, r.val < 9 → z₂.regs r = zg.regs r) ∧
        z₂.mem = Function.update z₁.mem (g.aCacheBase + u) (aVal + 1) := by
      clear he_pre he1 he2 he3 he4 he5 he6 hP_h hpiP_h hu_blk
      refine WP.exists_execWithin ?_
      wram_exec [hg_c, hg_u, hg_w5, hg_mem, h9, hf9,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 9 ≤ _),
        hvalid.fit_aCache.of_le (by omega : g.aCacheBase + u ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [hg_mem]⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨z₂, he7, h2_fr, h2_mem⟩ := hs7
    have hsum_drop := uncachedLenSum_update_nonzero G.uLabels g.aCacheBase z₁.mem
      hu_lt hac0 (by omega : aVal + 1 ≠ 0)
    refine ⟨z₂, 6 + (6 + (5 + (4 + (5 + ((45 * uLbl.length + 10) + (3 + 5))))) + 1),
      he_pre.seq (ExecWithin.branch_pos hc0
        (he1.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq he7))))))),
      fun r hr hne ↦ (h2_fr r hr).trans (hg_fr r hr hne),
      (h2_fr _ (by decide)).trans hg_A,
      fun a ha ↦ by rw [h2_mem, Function.update_of_ne ha], fun u' hu' ↦ ?_, ?_⟩
    · by_cases huu : u' = u
      · subst huu; right; rw [h2_mem, Function.update_self]
      · rw [h2_mem, Function.update_of_ne (by omega)]; exact hz_ac u' hu'
    · rw [h2_mem]; dsimp only [uLbl] at *; omega
  · have hnc0 : ¬ (Cond.eq BpmQReg.w1 BpmQReg.w2).Holds za := by
      simp only [Cond.holds_eq, ha_w1, ha_w2, hac_hit]; omega
    have hhit : ∃ z₂, ExecWithin (B := .standard) w
        (ram[ BpmQReg.w6 ← #1; BpmQReg.rA ← BpmQReg.w1 - BpmQReg.w6 ]) za z₂ 2 ∧
        (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rA → z₂.regs r = z₁.regs r) ∧
        z₂.regs BpmQReg.rA = aVal ∧ z₂.mem = z₁.mem := by
      clear he_pre
      dsimp only [aVal, uLbl] at *
      refine WP.exists_execWithin ?_
      wram_exec [ha_w1, hac_hit, hf1,
        hvalid.fit_prep.of_le (by omega : longestSuffixMatch P (G.uLabels[u]'hu_lt) ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp, ha_mem⟩
      have h := ha_fr r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | contradiction | wram_simp [h])
    obtain ⟨z₂, heh, h2_fr, h2_A, h2_mem⟩ := hhit
    refine ⟨z₂, 6 + (2 + 2), he_pre.seq (ExecWithin.branch_neg hnc0 heh), h2_fr, h2_A,
      fun a _ ↦ by rw [h2_mem], h2_mem ▸ hz_ac, by rw [h2_mem]; omega⟩

/-- Execution and amortized potential bound for `bpmGetVCode`. -/
theorem bpmGetVCode_exec {w cfgBase v : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} (z₂ : Data 27)
    (hmpos : 0 < P.length) (hv_lt : v < G.vLabels.length)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G z₂.mem)
    (hpat : BpmPatternRep g.prepBase P z₂.mem)
    (hG : BipartiteGraphRep g G z₂.mem)
    (hz_bc : ∀ (v' : ℕ) (hv' : v' < G.vLabels.length),
      z₂.mem (g.bCacheBase + v') = 0 ∨
      z₂.mem (g.bCacheBase + v') = longestPrefixMatch P (G.vLabels[v']'hv') + 1)
    (hc_reg : z₂.regs BpmQReg.cfgBase = cfgBase)
    (hm_reg : z₂.regs BpmQReg.rM = P.length)
    (hv_reg : z₂.regs BpmQReg.rV = v) :
    let vLbl := G.vLabels[v]'hv_lt
    let bVal := longestPrefixMatch P vLbl
    ∃ z₃ TV, ExecWithin w bpmGetVCode z₂ z₃ TV ∧
      (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rB → z₃.regs r = z₂.regs r) ∧
      z₃.regs BpmQReg.rB = bVal ∧
      (∀ a, a ≠ g.bCacheBase + v → z₃.mem a = z₂.mem a) ∧
      (∀ (v' : ℕ) (hv' : v' < G.vLabels.length),
        z₃.mem (g.bCacheBase + v') = 0 ∨
        z₃.mem (g.bCacheBase + v') = longestPrefixMatch P (G.vLabels[v']'hv') + 1) ∧
      TV + 45 * uncachedLenSum G.vLabels g.bCacheBase z₃.mem ≤
        55 + 45 * uncachedLenSum G.vLabels g.bCacheBase z₂.mem := by
  intro vLbl bVal
  set m := P.length
  have hb_le_m : bVal ≤ m := longestPrefixMatch_le_length P vLbl
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf1 : Fits w 1 := hvalid.fit_cfg.of_le (by omega)
  have hf2 : Fits w 2 := hvalid.fit_cfg.of_le (by omega)
  have hf4 : Fits w 4 := hvalid.fit_cfg.of_le (by omega)
  have hf5 : Fits w 5 := hvalid.fit_cfg.of_le (by omega)
  have hf6 : Fits w 6 := hvalid.fit_cfg.of_le (by omega)
  have hf10 : Fits w 10 := hvalid.fit_cfg.of_le (by omega)
  have h10 := hcfg.2.2.2.2.2.2.2.2.2.2.1
  have hpre : ∃ za, ExecWithin (B := .standard) w (ram[
      BpmQReg.w0 ← #10; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
      BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.rV; BpmQReg.w1 ← *BpmQReg.w0;
      BpmQReg.w2 ← #0 ]) z₂ za 6 ∧
      (∀ r : Fin 27, r.val < 9 → za.regs r = z₂.regs r) ∧
      za.regs BpmQReg.w1 = z₂.mem (g.bCacheBase + v) ∧ za.regs BpmQReg.w2 = 0 ∧
      za.mem = z₂.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hc_reg, hv_reg, h10, hf0, hf10, hvalid.fit_cfg.of_le (by omega : cfgBase + 10 ≤ _),
      hvalid.fit_bCache.of_le (by omega : g.bCacheBase + v ≤ _)]
    refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, rfl⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨za, he_pre, ha_fr, ha_w1, ha_w2, ha_mem⟩ := hpre
  have ha_c : za.regs BpmQReg.cfgBase = cfgBase := (ha_fr _ (by decide)).trans hc_reg
  have ha_m : za.regs BpmQReg.rM = m := (ha_fr _ (by decide)).trans hm_reg
  have ha_v : za.regs BpmQReg.rV = v := (ha_fr _ (by decide)).trans hv_reg
  rcases hz_bc v hv_lt with hbc0 | hbc_hit
  · have hc0 : (Cond.eq BpmQReg.w1 BpmQReg.w2).Holds za := by
      simp only [Cond.holds_eq, ha_w1, ha_w2, hbc0]
    obtain ⟨_, hPR_h, _, hpiPR_h, _⟩ := hpat.2 hmpos
    obtain ⟨hv_len, hv_off, hv_blk⟩ := hG.2.1 v hv_lt
    have h0c : z₂.mem cfgBase = g.prepBase := by simpa only [Nat.add_zero] using hcfg.1
    have h4c := hcfg.2.2.2.2.1
    have h5c := hcfg.2.2.2.2.2.1
    have h6c := hcfg.2.2.2.2.2.2.1
    have hs1 : ∃ zb, ExecWithin (B := .standard) w (ram[
        BpmQReg.w0 ← *BpmQReg.cfgBase; BpmQReg.w6 ← #2;
        BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w6; BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.rM;
        BpmQReg.w1 ← BpmQReg.rM ]) za zb 5 ∧
        (∀ r : Fin 27, r.val < 9 → zb.regs r = z₂.regs r) ∧
        zb.regs BpmQReg.w0 = g.prepBase + 2 + m ∧ zb.regs BpmQReg.w1 = m ∧ zb.mem = z₂.mem := by
      clear he_pre hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [ha_c, ha_m, ha_mem, h0c, hf2,
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 ≤ _),
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + m ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, ha_mem⟩
      have h := ha_fr r hr
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    obtain ⟨zb, he1, hb_fr, hb_w0, hb_w1, hb_mem⟩ := hs1
    have hb_m : zb.regs BpmQReg.rM = m := (hb_fr _ (by decide)).trans hm_reg
    have hs1b : ∃ zb', ExecWithin (B := .standard) w (ram[
        BpmQReg.w2 ← BpmQReg.w0 + BpmQReg.rM; BpmQReg.w2 ← BpmQReg.w2 + BpmQReg.rM ]) zb zb' 2 ∧
        (∀ r : Fin 27, r.val < 11 → zb'.regs r = zb.regs r) ∧
        zb'.regs BpmQReg.w2 = g.prepBase + 2 + 3 * m ∧ zb'.mem = z₂.mem := by
      clear he_pre he1 hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hb_w0, hb_m,
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + m + m ≤ _),
        hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + m + m + m ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp; omega, hb_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨zb', he1b, hb'_fr, hb'_w2, hb'_mem⟩ := hs1b
    have hb'_c : zb'.regs BpmQReg.cfgBase = cfgBase :=
      (hb'_fr _ (by decide)).trans ((hb_fr _ (by decide)).trans hc_reg)
    have hb'_v : zb'.regs BpmQReg.rV = v :=
      (hb'_fr _ (by decide)).trans ((hb_fr _ (by decide)).trans hv_reg)
    have hs2 : ∃ zc, ExecWithin (B := .standard) w (ram[
        BpmQReg.w6 ← #4; BpmQReg.w6 ← BpmQReg.cfgBase + BpmQReg.w6; BpmQReg.w6 ← *BpmQReg.w6;
        BpmQReg.w6 ← BpmQReg.w6 + BpmQReg.rV; BpmQReg.w6 ← *BpmQReg.w6 ]) zb' zc 5 ∧
        (∀ r : Fin 27, r.val < 12 → zc.regs r = zb'.regs r) ∧
        zc.regs BpmQReg.w6 = z₂.mem (g.vOffBase + v) ∧ zc.mem = z₂.mem := by
      clear he_pre he1 he1b hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hb'_c, hb'_v, hb'_mem, h4c, hf4,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 4 ≤ _),
        hvalid.fit_vOff.of_le (by omega : g.vOffBase + v ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, hb'_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨zc, he2, hc_fr, hc_w6, hc_mem⟩ := hs2
    have hc_c : zc.regs BpmQReg.cfgBase = cfgBase := (hc_fr _ (by decide)).trans hb'_c
    have hc_v : zc.regs BpmQReg.rV = v := (hc_fr _ (by decide)).trans hb'_v
    have hs3 : ∃ zd, ExecWithin (B := .standard) w (ram[
        BpmQReg.w7 ← #6; BpmQReg.w7 ← BpmQReg.cfgBase + BpmQReg.w7; BpmQReg.w7 ← *BpmQReg.w7;
        BpmQReg.w3 ← BpmQReg.w7 + BpmQReg.w6 ]) zc zd 4 ∧
        (∀ r : Fin 27, r.val < 12 → zd.regs r = zc.regs r) ∧
        zd.regs BpmQReg.w3 = g.vCharBase + z₂.mem (g.vOffBase + v) ∧ zd.mem = z₂.mem := by
      clear he_pre he1 he1b he2 hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hc_c, hc_w6, hc_mem, h6c, hf6,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 6 ≤ _),
        hvalid.fit_vChar.of_le (by omega : g.vCharBase + z₂.mem (g.vOffBase + v) ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp, hc_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨zd, he3, hd_fr, hd_w3, hd_mem⟩ := hs3
    have hd_c : zd.regs BpmQReg.cfgBase = cfgBase := (hd_fr _ (by decide)).trans hc_c
    have hd_v : zd.regs BpmQReg.rV = v := (hd_fr _ (by decide)).trans hc_v
    have hs4 : ∃ ze, ExecWithin (B := .standard) w (ram[
        BpmQReg.w6 ← #5; BpmQReg.w6 ← BpmQReg.cfgBase + BpmQReg.w6; BpmQReg.w6 ← *BpmQReg.w6;
        BpmQReg.w6 ← BpmQReg.w6 + BpmQReg.rV; BpmQReg.w4 ← *BpmQReg.w6 ]) zd ze 5 ∧
        (∀ r : Fin 27, r.val < 13 → ze.regs r = zd.regs r) ∧
        ze.regs BpmQReg.w4 = vLbl.length ∧ ze.mem = z₂.mem := by
      clear he_pre he1 he1b he2 he3 hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hd_c, hd_v, hd_mem, h5c, hv_len, hf5,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 5 ≤ _),
        hvalid.fit_vLen.of_le (by omega : g.vLenBase + v ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [vLbl], hd_mem⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨ze, he4, he_fr, he_w4, he_mem⟩ := hs4
    have he_w0 : ze.regs BpmQReg.w0 = g.prepBase + 2 + m :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans
        ((hc_fr _ (by decide)).trans ((hb'_fr _ (by decide)).trans hb_w0)))
    have he_w1 : ze.regs BpmQReg.w1 = m :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans
        ((hc_fr _ (by decide)).trans ((hb'_fr _ (by decide)).trans hb_w1)))
    have he_w2 : ze.regs BpmQReg.w2 = g.prepBase + 2 + 3 * m :=
      (he_fr _ (by decide)).trans ((hd_fr _ (by decide)).trans ((hc_fr _ (by decide)).trans hb'_w2))
    have he_w3 : ze.regs BpmQReg.w3 = g.vCharBase + z₂.mem (g.vOffBase + v) :=
      (he_fr _ (by decide)).trans hd_w3
    have he_low : ∀ r : Fin 27, r.val < 9 → ze.regs r = z₂.regs r := fun r hr ↦
      (he_fr r (by omega)).trans ((hd_fr r (by omega)).trans
        ((hc_fr r (by omega)).trans ((hb'_fr r (by omega)).trans (hb_fr r hr))))
    obtain ⟨zf, he5, ⟨hf_k, hf_mem, _⟩, hf_rfr⟩ :=
      ExecWithin.rename_post (bpmShiftMap_inj (k := 12) (by omega))
        (kmpScanRevCode_exec P vLbl hmpos (ze.comap bpmKmpMap)
          (by change ze.regs BpmQReg.w1 = m; exact he_w1)
          (by change ze.regs BpmQReg.w4 = vLbl.length; exact he_w4)
          (by
            change Fits w (ze.regs BpmQReg.w0 + m)
            rw [he_w0]; exact hvalid.fit_prep.of_le (by omega))
          (by
            change Fits w (ze.regs BpmQReg.w2 + m)
            rw [he_w2]; exact hvalid.fit_prep.of_le (by omega))
          (by
            change Fits w (ze.regs BpmQReg.w3 + vLbl.length)
            rw [he_w3]; exact hvalid.fit_vChar.of_le (by dsimp only [vLbl] at *; omega))
          (by change Block.HoldsList (ze.regs BpmQReg.w0) P.reverse ze.mem; rwa [he_w0, he_mem])
          (by change Block.HoldsList (ze.regs BpmQReg.w2) _ ze.mem; rwa [he_w2, he_mem])
          (by change Block.HoldsList (ze.regs BpmQReg.w3) vLbl ze.mem; rwa [he_w3, he_mem]))
    change zf.regs BpmQReg.w5 = bVal at hf_k
    have hf_mem' : zf.mem = z₂.mem := hf_mem.trans he_mem
    have hf_low : ∀ r : Fin 27, r.val < 9 → zf.regs r = z₂.regs r := fun r hr ↦
      (hf_rfr r (bpmShiftMap_ne_low _ r hr)).trans (he_low r hr)
    have hs6 : ∃ zg, ExecWithin (B := .standard) w (ram[
        BpmQReg.rB ← BpmQReg.w5; BpmQReg.w6 ← #1; BpmQReg.w5 ← BpmQReg.rB + BpmQReg.w6 ])
        zf zg 3 ∧
        (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rB → zg.regs r = z₂.regs r) ∧
        zg.regs BpmQReg.rB = bVal ∧ zg.regs BpmQReg.w5 = bVal + 1 ∧ zg.mem = z₂.mem := by
      clear he_pre he1 he1b he2 he3 he4 he5 hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hf_k, hf1, hvalid.fit_prep.of_le (by omega : bVal + 1 ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp, by wram_simp, hf_mem'⟩
      have h := hf_low r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | contradiction | wram_simp [h])
    obtain ⟨zg, he6, hg_fr, hg_B, hg_w5, hg_mem⟩ := hs6
    have hg_c : zg.regs BpmQReg.cfgBase = cfgBase := (hg_fr _ (by decide) (by decide)).trans hc_reg
    have hg_v : zg.regs BpmQReg.rV = v := (hg_fr _ (by decide) (by decide)).trans hv_reg
    have hs7 : ∃ z₃, ExecWithin (B := .standard) w (ram[
        BpmQReg.w0 ← #10; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
        BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.rV; *BpmQReg.w0 ← BpmQReg.w5 ]) zg z₃ 5 ∧
        (∀ r : Fin 27, r.val < 9 → z₃.regs r = zg.regs r) ∧
        z₃.mem = Function.update z₂.mem (g.bCacheBase + v) (bVal + 1) := by
      clear he_pre he1 he1b he2 he3 he4 he5 he6 hPR_h hpiPR_h hv_blk
      refine WP.exists_execWithin ?_
      wram_exec [hg_c, hg_v, hg_w5, hg_mem, h10, hf10,
        hvalid.fit_cfg.of_le (by omega : cfgBase + 10 ≤ _),
        hvalid.fit_bCache.of_le (by omega : g.bCacheBase + v ≤ _)]
      refine ⟨fun r hr ↦ ?_, by wram_simp [hg_mem]⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨z₃, he7, h3_fr, h3_mem⟩ := hs7
    have hsum_drop := uncachedLenSum_update_nonzero G.vLabels g.bCacheBase z₂.mem
      hv_lt hbc0 (by omega : bVal + 1 ≠ 0)
    refine ⟨z₃, 6 + (5 + (2 + (5 + (4 + (5 + ((45 * vLbl.length + 10) + (3 + 5)))))) + 1),
      he_pre.seq (ExecWithin.branch_pos hc0
        (he1.seq (he1b.seq (he2.seq (he3.seq (he4.seq (he5.seq (he6.seq he7)))))))),
      fun r hr hne ↦ (h3_fr r hr).trans (hg_fr r hr hne),
      (h3_fr _ (by decide)).trans hg_B,
      fun a ha ↦ by rw [h3_mem, Function.update_of_ne ha], fun v' hv' ↦ ?_, ?_⟩
    · by_cases hvv : v' = v
      · subst hvv; right; rw [h3_mem, Function.update_self]
      · rw [h3_mem, Function.update_of_ne (by omega)]; exact hz_bc v' hv'
    · rw [h3_mem]; dsimp only [vLbl] at *; omega
  · have hnc0 : ¬ (Cond.eq BpmQReg.w1 BpmQReg.w2).Holds za := by
      simp only [Cond.holds_eq, ha_w1, ha_w2, hbc_hit]; omega
    have hhit : ∃ z₃, ExecWithin (B := .standard) w
        (ram[ BpmQReg.w6 ← #1; BpmQReg.rB ← BpmQReg.w1 - BpmQReg.w6 ]) za z₃ 2 ∧
        (∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rB → z₃.regs r = z₂.regs r) ∧
        z₃.regs BpmQReg.rB = bVal ∧ z₃.mem = z₂.mem := by
      clear he_pre
      dsimp only [bVal, vLbl] at *
      refine WP.exists_execWithin ?_
      wram_exec [ha_w1, hbc_hit, hf1,
        hvalid.fit_prep.of_le (by omega : longestPrefixMatch P (G.vLabels[v]'hv_lt) ≤ _)]
      refine ⟨fun r hr hne ↦ ?_, by wram_simp, ha_mem⟩
      have h := ha_fr r hr
      fin_cases r <;> (dsimp only at hr hne ⊢; first | omega | contradiction | wram_simp [h])
    obtain ⟨z₃, heh, h3_fr, h3_B, h3_mem⟩ := hhit
    refine ⟨z₃, 6 + (2 + 2), he_pre.seq (ExecWithin.branch_neg hnc0 heh), h3_fr, h3_B,
      fun a _ ↦ by rw [h3_mem], h3_mem ▸ hz_bc, by rw [h3_mem]; omega⟩

/-- Execution and `O(1)` step bound for `bpmComputeEdgeAPCode`. -/
theorem bpmComputeEdgeAPCode_exec {w cfgBase aVal bVal : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} (z₃ : Data 27)
    (hmpos : 0 < P.length) (ha_le : aVal ≤ P.length) (hb_le : bVal ≤ P.length)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G z₃.mem)
    (hpat : BpmPatternRep g.prepBase P z₃.mem)
    (hc_reg : z₃.regs BpmQReg.cfgBase = cfgBase)
    (hm_reg : z₃.regs BpmQReg.rM = P.length)
    (ha_reg : z₃.regs BpmQReg.rA = aVal)
    (hb_reg : z₃.regs BpmQReg.rB = bVal) :
    let ap := bpmEdgeCompact P aVal bVal
    ∃ z₄, ExecWithin w bpmComputeEdgeAPCode z₃ z₄ 90 ∧
      (∀ r : Fin 27, r.val < 9 → z₄.regs r = z₃.regs r) ∧
      z₄.regs BpmQReg.w3 = ap.start ∧ z₄.regs BpmQReg.w4 = ap.step ∧
      z₄.regs BpmQReg.w5 = ap.count ∧ z₄.mem = z₃.mem := by
  intro ap
  set m := P.length
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf1 : Fits w 1 := hvalid.fit_cfg.of_le (by omega)
  have hf2 : Fits w 2 := hvalid.fit_cfg.of_le (by omega)
  have hf4 : Fits w 4 := hvalid.fit_cfg.of_le (by omega)
  have hz0 : ExecWithin (B := .standard) w (ram[ BpmQReg.w0 ← #0 ]) z₃
      (z₃.set BpmQReg.w0 0) 1 := (Exec.const hf0).within
  set za := z₃.set BpmQReg.w0 0
  have ha_low : ∀ r : Fin 27, r.val < 9 → za.regs r = z₃.regs r := fun r hr ↦ by
    simp only [za, Data.set_regs,
      Function.update_of_ne (show r ≠ BpmQReg.w0 by
        rintro rfl; simp only [BpmQReg.w0] at hr; omega)]
  have ha_c : za.regs BpmQReg.cfgBase = cfgBase := (ha_low _ (by decide)).trans hc_reg
  have ha_m : za.regs BpmQReg.rM = m := (ha_low _ (by decide)).trans hm_reg
  have ha_A : za.regs BpmQReg.rA = aVal := (ha_low _ (by decide)).trans ha_reg
  have ha_B : za.regs BpmQReg.rB = bVal := (ha_low _ (by decide)).trans hb_reg
  have ha_w0 : za.regs BpmQReg.w0 = 0 := by simp +decide [za]
  by_cases ha0 : aVal = 0
  · have hca : (Cond.eq BpmQReg.rA BpmQReg.w0).Holds za := by
      simp only [Cond.holds_eq, ha_A, ha_w0, ha0]
    have hba : ∃ z₄, ExecWithin (B := .standard) w (ram[
        if BpmQReg.rB = BpmQReg.rM then
          [ BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #1 ]
        else [ BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #0 ] ]) za z₄ 6 ∧
        (∀ r : Fin 27, r.val < 9 → z₄.regs r = z₃.regs r) ∧
        z₄.regs BpmQReg.w3 = ap.start ∧ z₄.regs BpmQReg.w4 = ap.step ∧
        z₄.regs BpmQReg.w5 = ap.count ∧ z₄.mem = z₃.mem := by
      clear hz0
      by_cases hbm : bVal = m
      · have hap' : ap = ⟨0, 1, 1⟩ := by
          rw [show ap = bpmEdgeCompact P 0 bVal by simp only [ap, ha0],
            bpmEdgeCompact_of_a_zero (by omega)]
          simp only [hbm, m, ↓reduceIte]
        refine WP.exists_execWithin ?_
        wram_exec [ha_B, ha_m, hbm, hf0, hf1]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl⟩
        have h := ha_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      · have hap' : ap = ⟨0, 1, 0⟩ := by
          rw [show ap = bpmEdgeCompact P 0 bVal by simp only [ap, ha0],
            bpmEdgeCompact_of_a_zero (by omega)]
          simp only [hbm, m, ↓reduceIte]
        refine WP.exists_execWithin ?_
        wram_exec [ha_B, ha_m, hbm, hf0, hf1]
        refine ⟨fun r hr ↦ ?_, by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl⟩
        have h := ha_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
    obtain ⟨z₄, he4, rest⟩ := hba
    exact ⟨z₄, (hz0.seq (ExecWithin.branch_pos hca he4)).mono (by omega), rest⟩
  · have hnca : ¬ (Cond.eq BpmQReg.rA BpmQReg.w0).Holds za := by
      simp only [Cond.holds_eq, ha_A, ha_w0]; exact ha0
    by_cases hb0 : bVal = 0
    · have hcb : (Cond.eq BpmQReg.rB BpmQReg.w0).Holds za := by
        simp only [Cond.holds_eq, ha_B, ha_w0, hb0]
      have hbb : ∃ z₄, ExecWithin (B := .standard) w (ram[
          if BpmQReg.rA = BpmQReg.rM then
            [ BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #1 ]
          else [ BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #0 ] ]) za z₄ 6 ∧
          (∀ r : Fin 27, r.val < 9 → z₄.regs r = z₃.regs r) ∧
          z₄.regs BpmQReg.w3 = ap.start ∧ z₄.regs BpmQReg.w4 = ap.step ∧
          z₄.regs BpmQReg.w5 = ap.count ∧ z₄.mem = z₃.mem := by
        clear hz0
        by_cases ham : aVal = m
        · have hap' : ap = ⟨0, 1, 1⟩ := by
            rw [show ap = bpmEdgeCompact P aVal 0 by simp only [ap, hb0],
              bpmEdgeCompact_of_b_zero (by omega) ha0]
            simp only [ham, m, ↓reduceIte]
          refine WP.exists_execWithin ?_
          wram_exec [ha_A, ha_m, ham, hf0, hf1]
          refine ⟨fun r hr ↦ ?_, by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl⟩
          have h := ha_low r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
        · have hap' : ap = ⟨0, 1, 0⟩ := by
            rw [show ap = bpmEdgeCompact P aVal 0 by simp only [ap, hb0],
              bpmEdgeCompact_of_b_zero (by omega) ha0]
            simp only [ham, m, ↓reduceIte]
          refine WP.exists_execWithin ?_
          wram_exec [ha_A, ha_m, ham, hf0, hf1]
          refine ⟨fun r hr ↦ ?_, by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl⟩
          have h := ha_low r hr
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨z₄, he4, rest⟩ := hbb
      exact ⟨z₄, (hz0.seq (ExecWithin.branch_neg hnca (ExecWithin.branch_pos hcb he4))).mono
        (by omega), rest⟩
    · have hncb : ¬ (Cond.eq BpmQReg.rB BpmQReg.w0).Holds za := by
        simp only [Cond.holds_eq, ha_B, ha_w0]; exact hb0
      have h0c : za.mem cfgBase = g.prepBase := by
        simpa only [za, Data.set_mem, Nat.add_zero] using hcfg.1
      have hq1 : ∃ zb, ExecWithin (B := .standard) w (ram[
          BpmQReg.w6 ← #1; BpmQReg.w0 ← BpmQReg.rA - BpmQReg.w6;
          BpmQReg.w1 ← BpmQReg.rM - BpmQReg.rB; BpmQReg.w2 ← *BpmQReg.cfgBase ]) za zb 4 ∧
          (∀ r : Fin 27, r.val < 9 → zb.regs r = z₃.regs r) ∧
          zb.regs BpmQReg.w0 = aVal - 1 ∧ zb.regs BpmQReg.w1 = m - bVal ∧
          zb.regs BpmQReg.w2 = g.prepBase ∧ zb.mem = z₃.mem := by
        clear hz0
        refine WP.exists_execWithin ?_
        wram_exec [ha_c, ha_A, ha_B, ha_m, h0c, hf1,
          hvalid.fit_prep.of_le (by omega : aVal - 1 ≤ _),
          hvalid.fit_prep.of_le (by omega : m - bVal ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp, rfl⟩
        have h := ha_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨zb, he1, hb_low, hb_w0, hb_w1, hb_w2, hb_mem⟩ := hq1
      have hb_m : zb.regs BpmQReg.rM = m := (hb_low _ (by decide)).trans hm_reg
      have hq2 : ∃ zc, ExecWithin (B := .standard) w (ram[
          BpmQReg.w6 ← #2; BpmQReg.w2 ← BpmQReg.w2 + BpmQReg.w6;
          BpmQReg.w6 ← #4; BpmQReg.w6 ← BpmQReg.w6 * BpmQReg.rM;
          BpmQReg.w2 ← BpmQReg.w2 + BpmQReg.w6 ]) zb zc 5 ∧
          (∀ r : Fin 27, r.val < 11 → zc.regs r = zb.regs r) ∧
          zc.regs BpmQReg.w2 = g.prepBase + 2 + 4 * m ∧ zc.mem = z₃.mem := by
        clear hz0 he1
        refine WP.exists_execWithin ?_
        wram_exec [hb_w2, hb_m, hf2, hf4,
          hvalid.fit_prep.of_le (by omega : g.prepBase + 2 ≤ _),
          hvalid.fit_prep.of_le (by omega : 4 * m ≤ _),
          hvalid.fit_prep.of_le (by omega : g.prepBase + 2 + 4 * m ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp, hb_mem⟩
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
      obtain ⟨zc, he2, hc_fr, hc_w2, hc_mem⟩ := hq2
      have hc_w0 : zc.regs BpmQReg.w0 = aVal - 1 := (hc_fr _ (by decide)).trans hb_w0
      have hc_w1 : zc.regs BpmQReg.w1 = m - bVal := (hc_fr _ (by decide)).trans hb_w1
      obtain ⟨z₄, he3, ⟨h4st, h4sp, h4ct, h4mem, _, _, _⟩, h4rfr⟩ :=
        ExecWithin.rename_post (bpmShiftMap_inj (k := 18) (by omega))
          (linearPrefSufQueryCode_exec P (g.prepBase + 2 + 4 * m) (aVal - 1) (m - bVal)
            (zc.comap bpmLinQMap)
            (by rw [Data.comap_mem, hc_mem]; exact (hpat.2 hmpos).2.2.2.2)
            (by change zc.regs BpmQReg.w2 = g.prepBase + 2 + 4 * m; exact hc_w2)
            (by change zc.regs BpmQReg.w0 = aVal - 1; exact hc_w0)
            (by change zc.regs BpmQReg.w1 = m - bVal; exact hc_w1)
            (by omega) (by omega)
            (hvalid.fit_prep.of_le (by omega)))
      have hap' : ap = prefSufCompact P (aVal - 1) (m - bVal) :=
        bpmEdgeCompact_of_pos (by omega) ha0 hb0
      change z₄.regs BpmQReg.w3 = (prefSufCompact P (aVal - 1) (m - bVal)).start at h4st
      change z₄.regs BpmQReg.w4 = (prefSufCompact P (aVal - 1) (m - bVal)).step at h4sp
      change z₄.regs BpmQReg.w5 = (prefSufCompact P (aVal - 1) (m - bVal)).count at h4ct
      refine ⟨z₄, (hz0.seq (ExecWithin.branch_neg hnca (ExecWithin.branch_neg hncb
        (he1.seq (he2.seq he3))))).mono (by omega),
        fun r hr ↦ (h4rfr r (bpmShiftMap_ne_low _ r hr)).trans
          ((hc_fr r (by omega)).trans (hb_low r hr)),
        hap'.symm ▸ h4st, hap'.symm ▸ h4sp, hap'.symm ▸ h4ct, h4mem.trans hc_mem⟩

/-- Execution and `O(1)` step bound for `bpmEmitEdgeCode`. -/
theorem bpmEmitEdgeCode_exec {w cfgBase e oc u v aVal : ℕ} {ap : CompactAP}
    {g : BipartiteGraphLayout} {P : List ℕ} {G : BipartiteLabeledGraph ℕ} (z₂ : Data 27)
    (he_lt : e < G.edges.length) (hoc_le : oc ≤ e)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G z₂.mem)
    (hc_reg : z₂.regs BpmQReg.cfgBase = cfgBase)
    (he_reg : z₂.regs BpmQReg.eIdx = e)
    (hoc_reg : z₂.regs BpmQReg.outCnt = oc)
    (hu_reg : z₂.regs BpmQReg.rU = u)
    (hv_reg : z₂.regs BpmQReg.rV = v)
    (hA_reg : z₂.regs BpmQReg.rA = aVal)
    (h3_reg : z₂.regs BpmQReg.w3 = ap.start)
    (h4_reg : z₂.regs BpmQReg.w4 = ap.step)
    (h5_reg : z₂.regs BpmQReg.w5 = ap.count) :
    ∃ z₃, ExecWithin w bpmEmitEdgeCode z₂ z₃ 30 ∧
      z₃.regs BpmQReg.cfgBase = cfgBase ∧
      z₃.regs BpmQReg.rM = z₂.regs BpmQReg.rM ∧
      z₃.regs BpmQReg.rECnt = z₂.regs BpmQReg.rECnt ∧
      z₃.regs BpmQReg.eIdx = e + 1 ∧
      z₃.regs BpmQReg.outCnt = (if 0 < ap.count then oc + 1 else oc) ∧
      (∀ a, a < g.outBase + 6 * oc ∨ g.outBase + 6 * oc + 6 ≤ a → z₃.mem a = z₂.mem a) ∧
      (0 < ap.count →
        z₃.mem (g.outBase + 6 * oc) = u ∧
        z₃.mem (g.outBase + 6 * oc + 1) = v ∧
        z₃.mem (g.outBase + 6 * oc + 2) = aVal ∧
        z₃.mem (g.outBase + 6 * oc + 3) = ap.start ∧
        z₃.mem (g.outBase + 6 * oc + 4) = ap.step ∧
        z₃.mem (g.outBase + 6 * oc + 5) = ap.count) ∧
      (¬ 0 < ap.count → z₃.mem = z₂.mem) := by
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf1 : Fits w 1 := hvalid.fit_cfg.of_le (by omega)
  have hf6 : Fits w 6 := hvalid.fit_cfg.of_le (by omega)
  have hf11 : Fits w 11 := hvalid.fit_cfg.of_le (by omega)
  have h0 : ExecWithin (B := .standard) w (ram[ BpmQReg.w0 ← #0 ]) z₂
      (z₂.set BpmQReg.w0 0) 1 := (Exec.const hf0).within
  set za := z₂.set BpmQReg.w0 0
  have ha_low : ∀ r : Fin 27, r.val < 9 → za.regs r = z₂.regs r := fun r hr ↦ by
    simp only [za, Data.set_regs,
      Function.update_of_ne (show r ≠ BpmQReg.w0 by
        rintro rfl; simp only [BpmQReg.w0] at hr; omega)]
  have ha_w0 : za.regs BpmQReg.w0 = 0 := by simp +decide [za]
  have ha_w3 : za.regs BpmQReg.w3 = ap.start := by simp +decide [za, h3_reg]
  have ha_w4 : za.regs BpmQReg.w4 = ap.step := by simp +decide [za, h4_reg]
  have ha_w5 : za.regs BpmQReg.w5 = ap.count := by simp +decide [za, h5_reg]
  have h11 : za.mem (cfgBase + 11) = g.outBase := hcfg.2.2.2.2.2.2.2.2.2.2.2
  have hmid : ∃ zc, ExecWithin w
      (.branch (.lt BpmQReg.w0 BpmQReg.w5)
        (.seq (ram[ BpmQReg.w0 ← #11; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0;
                    BpmQReg.w0 ← *BpmQReg.w0; BpmQReg.w1 ← #6;
                    BpmQReg.w1 ← BpmQReg.w1 * BpmQReg.outCnt;
                    BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1 ])
          (.seq (ram[ *BpmQReg.w0 ← BpmQReg.rU; BpmQReg.w1 ← #1;
                      BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.rV;
                      BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.rA ])
            (ram[ BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w3;
                  BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w4;
                  BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w5;
                  BpmQReg.outCnt ← BpmQReg.outCnt + BpmQReg.w1 ])))
        (ram[ BpmQReg.w0 ← #0 ])) za zc 22 ∧
      zc.regs BpmQReg.cfgBase = cfgBase ∧
      zc.regs BpmQReg.rM = z₂.regs BpmQReg.rM ∧
      zc.regs BpmQReg.rECnt = z₂.regs BpmQReg.rECnt ∧
      zc.regs BpmQReg.eIdx = e ∧
      zc.regs BpmQReg.outCnt = (if 0 < ap.count then oc + 1 else oc) ∧
      (∀ a, a < g.outBase + 6 * oc ∨ g.outBase + 6 * oc + 6 ≤ a → zc.mem a = z₂.mem a) ∧
      (0 < ap.count →
        zc.mem (g.outBase + 6 * oc) = u ∧
        zc.mem (g.outBase + 6 * oc + 1) = v ∧
        zc.mem (g.outBase + 6 * oc + 2) = aVal ∧
        zc.mem (g.outBase + 6 * oc + 3) = ap.start ∧
        zc.mem (g.outBase + 6 * oc + 4) = ap.step ∧
        zc.mem (g.outBase + 6 * oc + 5) = ap.count) ∧
      (¬ 0 < ap.count → zc.mem = z₂.mem) := by
    clear h0
    by_cases hct : 0 < ap.count
    · have hcond : (Cond.lt BpmQReg.w0 BpmQReg.w5).Holds za := by
        simp only [Cond.holds_lt, ha_w0, ha_w5]; exact hct
      have ha_c : za.regs BpmQReg.cfgBase = cfgBase := (ha_low _ (by decide)).trans hc_reg
      have ha_oc : za.regs BpmQReg.outCnt = oc := (ha_low _ (by decide)).trans hoc_reg
      have hs1 : ∃ zb, ExecWithin (B := .standard) w (ram[
          BpmQReg.w0 ← #11; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
          BpmQReg.w1 ← #6; BpmQReg.w1 ← BpmQReg.w1 * BpmQReg.outCnt;
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1 ]) za zb 6 ∧
          (∀ r : Fin 27, r.val < 9 → zb.regs r = z₂.regs r) ∧
          zb.regs BpmQReg.w0 = g.outBase + 6 * oc ∧
          zb.regs BpmQReg.w3 = ap.start ∧ zb.regs BpmQReg.w4 = ap.step ∧
          zb.regs BpmQReg.w5 = ap.count ∧ zb.mem = z₂.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [ha_c, ha_oc, h11, hf6, hf11,
          hvalid.fit_cfg.of_le (by omega : cfgBase + 11 ≤ _),
          hvalid.fit_out.of_le (by omega : 6 * oc ≤ _),
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp [ha_w3], by wram_simp [ha_w4],
          by wram_simp [ha_w5], rfl⟩
        have h := ha_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨zb, he1, hb_low, hb_w0, hb_w3, hb_w4, hb_w5, hb_mem⟩ := hs1
      have hb_u : zb.regs BpmQReg.rU = u := (hb_low _ (by decide)).trans hu_reg
      have hb_v : zb.regs BpmQReg.rV = v := (hb_low _ (by decide)).trans hv_reg
      have hb_A : zb.regs BpmQReg.rA = aVal := (hb_low _ (by decide)).trans hA_reg
      have hs2 : ∃ zb', ExecWithin (B := .standard) w (ram[
          *BpmQReg.w0 ← BpmQReg.rU; BpmQReg.w1 ← #1;
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.rV;
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.rA ]) zb zb' 6 ∧
          (∀ r : Fin 27, r.val < 9 → zb'.regs r = z₂.regs r) ∧
          zb'.regs BpmQReg.w0 = g.outBase + 6 * oc + 2 ∧ zb'.regs BpmQReg.w1 = 1 ∧
          zb'.regs BpmQReg.w3 = ap.start ∧ zb'.regs BpmQReg.w4 = ap.step ∧
          zb'.regs BpmQReg.w5 = ap.count ∧
          zb'.mem (g.outBase + 6 * oc) = u ∧ zb'.mem (g.outBase + 6 * oc + 1) = v ∧
          zb'.mem (g.outBase + 6 * oc + 2) = aVal ∧
          (∀ a, a < g.outBase + 6 * oc ∨ g.outBase + 6 * oc + 3 ≤ a → zb'.mem a = z₂.mem a) := by
        clear he1
        refine WP.exists_execWithin ?_
        wram_exec [hb_w0, hb_u, hb_v, hb_A, hf1,
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc + 1 ≤ _),
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc + 1 + 1 ≤ _)]
        refine ⟨fun r hr ↦ ?_, by wram_simp, by wram_simp, by wram_simp [hb_w3],
          by wram_simp [hb_w4], by wram_simp [hb_w5],
          by wram_simp [
            Function.update_of_ne (by omega : g.outBase + 6 * oc ≠ g.outBase + 6 * oc + 1 + 1),
            Function.update_of_ne (by omega : g.outBase + 6 * oc ≠ g.outBase + 6 * oc + 1)],
          by wram_simp [
            Function.update_of_ne (by omega : g.outBase + 6 * oc + 1 ≠ g.outBase + 6 * oc + 1 + 1)],
          by wram_simp [show g.outBase + 6 * oc + 1 + 1 = g.outBase + 6 * oc + 2 by omega],
          fun a ha ↦ by
            wram_simp [Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc + 1 + 1),
              Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc + 1),
              Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc), hb_mem]⟩
        have h := hb_low r hr
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp [h])
      obtain ⟨zb', he2, hb'_low, hb'_w0, hb'_w1, hb'_w3, hb'_w4, hb'_w5,
        hb'_m0, hb'_m1, hb'_m2, hb'_mfr⟩ := hs2
      have hb'_oc : zb'.regs BpmQReg.outCnt = oc := (hb'_low _ (by decide)).trans hoc_reg
      have hs3 : ∃ zc, ExecWithin (B := .standard) w (ram[
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w3;
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w4;
          BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1; *BpmQReg.w0 ← BpmQReg.w5;
          BpmQReg.outCnt ← BpmQReg.outCnt + BpmQReg.w1 ]) zb' zc 7 ∧
          zc.regs BpmQReg.cfgBase = cfgBase ∧
          zc.regs BpmQReg.rM = z₂.regs BpmQReg.rM ∧
          zc.regs BpmQReg.rECnt = z₂.regs BpmQReg.rECnt ∧
          zc.regs BpmQReg.eIdx = e ∧ zc.regs BpmQReg.outCnt = oc + 1 ∧
          zc.mem (g.outBase + 6 * oc + 3) = ap.start ∧
          zc.mem (g.outBase + 6 * oc + 4) = ap.step ∧
          zc.mem (g.outBase + 6 * oc + 5) = ap.count ∧
          (∀ a, a < g.outBase + 6 * oc + 3 ∨ g.outBase + 6 * oc + 6 ≤ a →
            zc.mem a = zb'.mem a) := by
        clear he1 he2 hb'_m0 hb'_m1 hb'_m2 hb'_mfr
        refine WP.exists_execWithin ?_
        wram_exec [hb'_w0, hb'_w1, hb'_w3, hb'_w4, hb'_w5, hb'_oc,
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc + 2 + 1 ≤ _),
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc + 2 + 1 + 1 ≤ _),
          hvalid.fit_out.of_le (by omega : g.outBase + 6 * oc + 2 + 1 + 1 + 1 ≤ _),
          hvalid.fit_out.of_le (by omega : oc + 1 ≤ _)]
        refine ⟨by wram_simp [(hb'_low _ (by decide)).trans hc_reg],
          by wram_simp [hb'_low BpmQReg.rM (by decide)],
          by wram_simp [hb'_low BpmQReg.rECnt (by decide)],
          by wram_simp [(hb'_low _ (by decide)).trans he_reg], by wram_simp,
          by wram_simp [
            Function.update_of_ne
              (by omega : g.outBase + 6 * oc + 3 ≠ g.outBase + 6 * oc + 2 + 1 + 1 + 1),
            Function.update_of_ne
              (by omega : g.outBase + 6 * oc + 3 ≠ g.outBase + 6 * oc + 2 + 1 + 1),
            show g.outBase + 6 * oc + 2 + 1 = g.outBase + 6 * oc + 3 by omega],
          by wram_simp [
            Function.update_of_ne
              (by omega : g.outBase + 6 * oc + 4 ≠ g.outBase + 6 * oc + 2 + 1 + 1 + 1),
            show g.outBase + 6 * oc + 2 + 1 + 1 = g.outBase + 6 * oc + 4 by omega],
          by wram_simp [show g.outBase + 6 * oc + 2 + 1 + 1 + 1 = g.outBase + 6 * oc + 5 by omega],
          fun a ha ↦ by
            wram_simp [Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc + 2 + 1 + 1 + 1),
              Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc + 2 + 1 + 1),
              Function.update_of_ne (by omega : a ≠ g.outBase + 6 * oc + 2 + 1)]⟩
      obtain ⟨zc, he3, hcc, hcm, hcE, hce, hcoc, hcm3, hcm4, hcm5, hcmfr⟩ := hs3
      refine ⟨zc, (ExecWithin.branch_pos hcond (he1.seq (he2.seq he3))).mono (by omega),
        hcc, hcm, hcE, hce, by simp only [hct, ↓reduceIte, hcoc],
        fun a ha ↦ (hcmfr a (by omega)).trans (hb'_mfr a (by omega)),
        fun _ ↦ ⟨(hcmfr _ (by omega)).trans hb'_m0, (hcmfr _ (by omega)).trans hb'_m1,
          (hcmfr _ (by omega)).trans hb'_m2, hcm3, hcm4, hcm5⟩,
        fun hn ↦ absurd hct hn⟩
    · have hcond : ¬ (Cond.lt BpmQReg.w0 BpmQReg.w5).Holds za := by
        simp only [Cond.holds_lt, ha_w0, ha_w5]; exact hct
      have hnoop : ExecWithin (B := .standard) w (ram[ BpmQReg.w0 ← #0 ]) za
          (za.set BpmQReg.w0 0) 1 := (Exec.const hf0).within
      refine ⟨za.set BpmQReg.w0 0, (ExecWithin.branch_neg hcond hnoop).mono (by omega),
        by simp +decide [za, hc_reg], by simp +decide [za], by simp +decide [za],
        by simp +decide [za, he_reg], by simp +decide [za, hoc_reg, hct],
        fun _ _ ↦ rfl, fun h ↦ absurd h hct, fun _ ↦ rfl⟩
  obtain ⟨zc, he_mid, hcc, hcm, hcE, hce, hcoc, hcmfr, hcpos, hcneg⟩ := hmid
  have hinc : ∃ z₃, ExecWithin (B := .standard) w
      (ram[ BpmQReg.w1 ← #1; BpmQReg.eIdx ← BpmQReg.eIdx + BpmQReg.w1 ]) zc z₃ 2 ∧
      z₃.regs BpmQReg.cfgBase = cfgBase ∧ z₃.regs BpmQReg.rM = z₂.regs BpmQReg.rM ∧
      z₃.regs BpmQReg.rECnt = z₂.regs BpmQReg.rECnt ∧ z₃.regs BpmQReg.eIdx = e + 1 ∧
      z₃.regs BpmQReg.outCnt = (if 0 < ap.count then oc + 1 else oc) ∧ z₃.mem = zc.mem := by
    clear h0 he_mid hcmfr hcpos hcneg
    refine WP.exists_execWithin ?_
    wram_exec [hce, hf1, hvalid.fit_edge.of_le (by omega : e + 1 ≤ _)]
    exact ⟨by wram_simp [hcc], by wram_simp [hcm], by wram_simp [hcE], by wram_simp,
      by wram_simp [hcoc], rfl⟩
  obtain ⟨z₃, he_inc, h3c, h3m, h3E, h3e, h3oc, h3mem⟩ := hinc
  exact ⟨z₃, (h0.seq (he_mid.seq he_inc)).mono (by omega), h3c, h3m, h3E, h3e, h3oc,
    fun a ha ↦ h3mem ▸ hcmfr a ha, fun h ↦ h3mem ▸ hcpos h, fun h ↦ h3mem.trans (hcneg h)⟩

end Papers.arxiv_2411_03784
