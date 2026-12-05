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

public import Papers.arxiv_2411_03784.WordRAM.BipartiteSteps

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Word-RAM Bipartite Pattern Matching (Theorem 2)

This module formalizes Theorem 2 (`\label{the:bpm}`, `main.tex:210-212`) of Solon P. Pissis,
*Optimal prefix-suffix queries with applications* (`arXiv:2411.03784`, Section 3):
given a pattern `P` of length `m` and a node-labeled bipartite graph `G(U, V, E)` with total label
length `N = N_U + N_V`, after `O(m)`-time pattern preprocessing (`bpmPreprocessCode`), bipartite
pattern matching is solved in `O(N + |E|)` Word-RAM time (`bpmQueryCode`), outputting every
matching edge `(u, v) ∈ E` together with an `O(1)`-size (4-word) representation of all spanning
occurrences of `P` across `(u, v)`.

## Main definitions

* `Papers.arxiv_2411_03784.bpmQueryCode`: `O(N + |E|)`-time bipartite pattern matching query
  algorithm on the standard Word RAM.

## Main results

* `Papers.arxiv_2411_03784.bpmQueryCode_exec`: solves bipartite pattern matching in
  `≤ 45 * G.totalLen + 280 * G.edges.length + 30` Word-RAM instructions.
* `Papers.arxiv_2411_03784.theorem_bpm`: full Theorem 2 (`\label{the:bpm}`, `main.tex:210-212`)
  combining `bpmPreprocessCode` and `bpmQueryCode` with exact spanning-occurrence characterization.
* `Papers.arxiv_2411_03784.theorem_bpm_nonvacuous`: unconditional non-degenerate witness on a
  concrete bipartite graph (Figure 2 pattern `P = ACTA`).
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP
open Cslib.Algorithms.Lean.ZFunction

private def bpmEdgeStepBody : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← #7; w0 ← cfgBase + w0; w0 ← *w0; w1 ← eIdx + eIdx; w0 ← w0 + w1 ])
    (.seq (ram[ rU ← *w0; w1 ← #1; w0 ← w0 + w1; rV ← *w0; w0 ← #0 ])
      (.seq (.branch (.eq rM w0)
          (ram[ rA ← #0; w3 ← #0; w4 ← #1; w5 ← #1 ])
          (.seq bpmGetUCode (.seq bpmGetVCode bpmComputeEdgeAPCode)))
        bpmEmitEdgeCode))

/-- Bipartite pattern matching Word-RAM query algorithm (`main.tex:204-212`): given a 12-word
config block at `cfgBase` pointing to `BpmPatternRep`, `BipartiteGraphRep`, `0`-initialized
vertex caches, and an output buffer, emits all matching edges `(u, v, a, start, step, count)`
into `[outBase, outBase + 6 * outCnt)` in `O(N + |E|)` time. -/
def bpmQueryCode : Code .standard 27 :=
  open BpmQReg in
  .seq (ram[ w0 ← *cfgBase; rM ← *w0; w0 ← #8; w0 ← cfgBase + w0 ])
    (.seq (ram[ rECnt ← *w0; eIdx ← #0; outCnt ← #0 ])
      (.loop (.lt eIdx rECnt) bpmEdgeStepBody))

private def bpmIsWritable (g : BipartiteGraphLayout) (G : BipartiteLabeledGraph ℕ) (a : ℕ) : Prop :=
  (g.aCacheBase ≤ a ∧ a < g.aCacheBase + G.uLabels.length) ∨
  (g.bCacheBase ≤ a ∧ a < g.bCacheBase + G.vLabels.length) ∨
  (g.outBase ≤ a ∧ a < g.outBase + 6 * G.edges.length)

private theorem bpmReadOnly_frame {w cfgBase : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} {m₁ m₂ : ℕ → ℕ}
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G m₁)
    (hpat : BpmPatternRep g.prepBase P m₁)
    (hG : BipartiteGraphRep g G m₁)
    (hfr : ∀ a, ¬ bpmIsWritable g G a → m₂ a = m₁ a) :
    BpmConfigRep cfgBase g G m₂ ∧ BpmPatternRep g.prepBase P m₂ ∧
    BipartiteGraphRep g G m₂ := by
  set m := P.length
  set E := G.edges.length
  have hro_of : ∀ a,
      ((cfgBase ≤ a ∧ a < cfgBase + 12) ∨
      (g.prepBase ≤ a ∧ a < g.prepBase + 7 * m + 4) ∨
      (g.uOffBase ≤ a ∧ a < g.uOffBase + G.uLabels.length) ∨
      (g.uLenBase ≤ a ∧ a < g.uLenBase + G.uLabels.length) ∨
      (g.uCharBase ≤ a ∧ a < g.uCharBase + G.totalULen) ∨
      (g.vOffBase ≤ a ∧ a < g.vOffBase + G.vLabels.length) ∨
      (g.vLenBase ≤ a ∧ a < g.vLenBase + G.vLabels.length) ∨
      (g.vCharBase ≤ a ∧ a < g.vCharBase + G.totalVLen) ∨
      (g.edgeBase ≤ a ∧ a < g.edgeBase + 2 * E)) → m₂ a = m₁ a := fun a ha ↦ by
    have hd := hvalid.ro_disj_a a ha
    exact hfr a (by unfold bpmIsWritable; omega)
  have h_cfg : ∀ k < 12, m₂ (cfgBase + k) = m₁ (cfgBase + k) := fun k hk ↦
    hro_of _ (Or.inl ⟨by omega, by omega⟩)
  have h_prep : ∀ a, g.prepBase ≤ a → a < g.prepBase + 7 * m + 4 → m₂ a = m₁ a := fun a h1 h2 ↦
    hro_of _ (Or.inr (Or.inl ⟨h1, h2⟩))
  have h_uOff : ∀ u < G.uLabels.length, m₂ (g.uOffBase + u) = m₁ (g.uOffBase + u) := fun u hu ↦
    hro_of _ (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have h_uLen : ∀ u < G.uLabels.length, m₂ (g.uLenBase + u) = m₁ (g.uLenBase + u) := fun u hu ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  have h_uCh : ∀ a, g.uCharBase ≤ a → a < g.uCharBase + G.totalULen → m₂ a = m₁ a := fun a h1 h2 ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))
  have h_vOff : ∀ v < G.vLabels.length, m₂ (g.vOffBase + v) = m₁ (g.vOffBase + v) := fun v hv ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have h_vLen : ∀ v < G.vLabels.length, m₂ (g.vLenBase + v) = m₁ (g.vLenBase + v) := fun v hv ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  have h_vCh : ∀ a, g.vCharBase ≤ a → a < g.vCharBase + G.totalVLen → m₂ a = m₁ a := fun a h1 h2 ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))))
  have h_edge : ∀ k < 2 * E, m₂ (g.edgeBase + k) = m₁ (g.edgeBase + k) := fun k hk ↦
    hro_of _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by omega, by omega⟩))))))))
  refine ⟨⟨(h_cfg 0 (by omega)).trans hcfg.1, (h_cfg 1 (by omega)).trans hcfg.2.1,
      (h_cfg 2 (by omega)).trans hcfg.2.2.1, (h_cfg 3 (by omega)).trans hcfg.2.2.2.1,
      (h_cfg 4 (by omega)).trans hcfg.2.2.2.2.1, (h_cfg 5 (by omega)).trans hcfg.2.2.2.2.2.1,
      (h_cfg 6 (by omega)).trans hcfg.2.2.2.2.2.2.1,
      (h_cfg 7 (by omega)).trans hcfg.2.2.2.2.2.2.2.1,
      (h_cfg 8 (by omega)).trans hcfg.2.2.2.2.2.2.2.2.1,
      (h_cfg 9 (by omega)).trans hcfg.2.2.2.2.2.2.2.2.2.1,
      (h_cfg 10 (by omega)).trans hcfg.2.2.2.2.2.2.2.2.2.2.1,
      (h_cfg 11 (by omega)).trans hcfg.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨(h_prep _ le_rfl (by omega)).trans hpat.1, fun hm ↦ by
      obtain ⟨h1, h2, h3, h4, ⟨h5p, h5n, h5mp, h5zf, h5zr⟩⟩ := hpat.2 hm
      exact ⟨h1.frame fun a ha1 ha2 ↦ h_prep a (by omega) (by omega),
        h2.frame fun a ha1 ha2 ↦ by
          rw [List.length_reverse] at ha2; exact h_prep a (by omega) (by omega),
        h3.frame fun a ha1 ha2 ↦ by
          simp only [Array.length_toList, computePrefix_size, List.size_toArray] at ha2
          exact h_prep a (by omega) (by omega),
        h4.frame fun a ha1 ha2 ↦ by
          simp only [Array.length_toList, computePrefix_size, List.size_toArray,
            List.length_reverse] at ha2
          exact h_prep a (by omega) (by omega),
        ⟨h5p, (h_prep _ (by omega) (by omega)).trans h5n,
          (h_prep _ (by omega) (by omega)).trans h5mp,
          h5zf.frame fun a ha1 ha2 ↦ by
            rw [length_zFunction] at ha2; exact h_prep a (by omega) (by omega),
          h5zr.frame fun a ha1 ha2 ↦ by
            rw [length_zFunction, List.length_reverse] at ha2
            exact h_prep a (by omega) (by omega)⟩⟩⟩,
    ⟨fun u hu ↦ by
        obtain ⟨hl, ho, hb⟩ := hG.1 u hu
        have ho_eq : m₂ (g.uOffBase + u) = m₁ (g.uOffBase + u) := h_uOff u hu
        refine ⟨(h_uLen u hu).trans hl, ho_eq ▸ ho, ?_⟩
        rw [ho_eq]; exact hb.frame fun a ha1 ha2 ↦ h_uCh a (by omega) (by omega),
      fun v hv ↦ by
        obtain ⟨hl, ho, hb⟩ := hG.2.1 v hv
        have ho_eq : m₂ (g.vOffBase + v) = m₁ (g.vOffBase + v) := h_vOff v hv
        refine ⟨(h_vLen v hv).trans hl, ho_eq ▸ ho, ?_⟩
        rw [ho_eq]; exact hb.frame fun a ha1 ha2 ↦ h_vCh a (by omega) (by omega),
      fun e he ↦
        have he1 : m₂ (g.edgeBase + 2 * e + 1) = m₁ (g.edgeBase + 2 * e + 1) := by
          have h := h_edge (2 * e + 1) (by omega)
          rwa [← Nat.add_assoc] at h
        ⟨(h_edge (2 * e) (by omega)).trans (hG.2.2 e he).1, he1.trans (hG.2.2 e he).2⟩⟩⟩

private theorem bpmEdgeStepBody_exec {w cfgBase : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} {mem0 : ℕ → ℕ} (z : Data 27)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G mem0)
    (hpat : BpmPatternRep g.prepBase P mem0)
    (hG : BipartiteGraphRep g G mem0)
    (hz_cfg : z.regs BpmQReg.cfgBase = cfgBase)
    (hz_m : z.regs BpmQReg.rM = P.length)
    (hz_E : z.regs BpmQReg.rECnt = G.edges.length)
    (he_lt : z.regs BpmQReg.eIdx < G.edges.length)
    (hz_oc : z.regs BpmQReg.outCnt =
      ((G.edges.take (z.regs BpmQReg.eIdx)).filterMap (bpmEdgeRecord P G)).length)
    (hz_out : BpmOutputHolds g.outBase
      ((G.edges.take (z.regs BpmQReg.eIdx)).filterMap (bpmEdgeRecord P G)) z.mem)
    (hz_ac : ∀ (u : ℕ) (hu : u < G.uLabels.length),
      z.mem (g.aCacheBase + u) = 0 ∨
      z.mem (g.aCacheBase + u) = longestSuffixMatch P (G.uLabels[u]'hu) + 1)
    (hz_bc : ∀ (v : ℕ) (hv : v < G.vLabels.length),
      z.mem (g.bCacheBase + v) = 0 ∨
      z.mem (g.bCacheBase + v) = longestPrefixMatch P (G.vLabels[v]'hv) + 1)
    (hz_fr : ∀ a, ¬ bpmIsWritable g G a → z.mem a = mem0 a) :
    let e := z.regs BpmQReg.eIdx
    ∃ z' T, ExecWithin w bpmEdgeStepBody z z' T ∧
      z'.regs BpmQReg.cfgBase = cfgBase ∧
      z'.regs BpmQReg.rM = P.length ∧
      z'.regs BpmQReg.rECnt = G.edges.length ∧
      z'.regs BpmQReg.eIdx = e + 1 ∧
      z'.regs BpmQReg.outCnt =
        ((G.edges.take (e + 1)).filterMap (bpmEdgeRecord P G)).length ∧
      BpmOutputHolds g.outBase
        ((G.edges.take (e + 1)).filterMap (bpmEdgeRecord P G)) z'.mem ∧
      (∀ (u : ℕ) (hu : u < G.uLabels.length),
        z'.mem (g.aCacheBase + u) = 0 ∨
        z'.mem (g.aCacheBase + u) = longestSuffixMatch P (G.uLabels[u]'hu) + 1) ∧
      (∀ (v : ℕ) (hv : v < G.vLabels.length),
        z'.mem (g.bCacheBase + v) = 0 ∨
        z'.mem (g.bCacheBase + v) = longestPrefixMatch P (G.vLabels[v]'hv) + 1) ∧
      (∀ a, ¬ bpmIsWritable g G a → z'.mem a = mem0 a) ∧
      T + 45 * uncachedLenSum G.uLabels g.aCacheBase z'.mem +
        45 * uncachedLenSum G.vLabels g.bCacheBase z'.mem ≤
        270 + 45 * uncachedLenSum G.uLabels g.aCacheBase z.mem +
        45 * uncachedLenSum G.vLabels g.bCacheBase z.mem := by
  set m := P.length
  set E := G.edges.length
  set e := z.regs BpmQReg.eIdx
  set oc := z.regs BpmQReg.outCnt
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf1 : Fits w 1 := hvalid.fit_cfg.of_le (by omega)
  have hf7 : Fits w 7 := hvalid.fit_cfg.of_le (by omega)
  have ⟨hz_cfgRep, hz_patRep, hz_GRep⟩ := bpmReadOnly_frame hvalid hcfg hpat hG hz_fr
  set u := (G.edges[e]'he_lt).1
  set v := (G.edges[e]'he_lt).2
  have huv_valid : u < G.uLabels.length ∧ v < G.vLabels.length :=
    G.edges_valid (G.edges[e]'he_lt) (List.getElem_mem he_lt)
  have hu_lt : u < G.uLabels.length := huv_valid.1
  have hv_lt : v < G.vLabels.length := huv_valid.2
  set uLbl := G.uLabels[u]'hu_lt
  set vLbl := G.vLabels[v]'hv_lt
  set aVal := longestSuffixMatch P uLbl
  set bVal := longestPrefixMatch P vLbl
  set ap := bpmEdgeCompact P aVal bVal
  have hload1 : ∃ z0, ExecWithin (B := .standard) w (ram[
      BpmQReg.w0 ← #7; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0; BpmQReg.w0 ← *BpmQReg.w0;
      BpmQReg.w1 ← BpmQReg.eIdx + BpmQReg.eIdx; BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1 ]) z z0 5 ∧
      z0.regs BpmQReg.cfgBase = cfgBase ∧ z0.regs BpmQReg.rM = m ∧
      z0.regs BpmQReg.rECnt = E ∧ z0.regs BpmQReg.eIdx = e ∧
      z0.regs BpmQReg.outCnt = oc ∧ z0.regs BpmQReg.w0 = g.edgeBase + 2 * e ∧ z0.mem = z.mem := by
    have h7 := hz_cfgRep.2.2.2.2.2.2.2.1
    have he_eq : z.regs BpmQReg.eIdx = e := rfl
    refine WP.exists_execWithin ?_
    wram_exec [hz_cfg, he_eq, h7, hf7, hvalid.fit_cfg.of_le (by omega : cfgBase + 7 ≤ _),
      hvalid.fit_edge.of_le (by omega : e + e ≤ _),
      hvalid.fit_edge.of_le (by omega : g.edgeBase + (e + e) ≤ _)]
    exact ⟨by wram_simp [hz_cfg], by wram_simp [hz_m], by wram_simp [hz_E],
      by wram_simp [he_eq], by wram_simp [oc], by wram_simp; omega, rfl⟩
  obtain ⟨z0, heA1, hz0_c, hz0_m, hz0_E, hz0_e, hz0_oc, hz0_w0, hz0_mem⟩ := hload1
  have hload2 : ∃ z₁, ExecWithin (B := .standard) w (ram[
      BpmQReg.rU ← *BpmQReg.w0; BpmQReg.w1 ← #1; BpmQReg.w0 ← BpmQReg.w0 + BpmQReg.w1;
      BpmQReg.rV ← *BpmQReg.w0; BpmQReg.w0 ← #0 ]) z0 z₁ 5 ∧
      z₁.regs BpmQReg.cfgBase = cfgBase ∧ z₁.regs BpmQReg.rM = m ∧
      z₁.regs BpmQReg.rECnt = E ∧ z₁.regs BpmQReg.eIdx = e ∧
      z₁.regs BpmQReg.outCnt = oc ∧ z₁.regs BpmQReg.rU = u ∧
      z₁.regs BpmQReg.rV = v ∧ z₁.regs BpmQReg.w0 = 0 ∧ z₁.mem = z.mem := by
    clear heA1
    have hgu : z.mem (g.edgeBase + 2 * e) = u := (hz_GRep.2.2 e he_lt).1
    have hgv : z.mem (g.edgeBase + 2 * e + 1) = v := (hz_GRep.2.2 e he_lt).2
    refine WP.exists_execWithin ?_
    wram_exec [hz0_w0, hz0_mem, hgu, hgv, hf0, hf1,
      hvalid.fit_edge.of_le (by omega : g.edgeBase + 2 * e + 1 ≤ _)]
    exact ⟨by wram_simp [hz0_c], by wram_simp [hz0_m], by wram_simp [hz0_E],
      by wram_simp [hz0_e], by wram_simp [hz0_oc], by wram_simp, by wram_simp,
      by wram_simp, hz0_mem⟩
  obtain ⟨z₁, heA2, hz₁_c, hz₁_m, hz₁_E, hz₁_e, hz₁_oc, hz₁_u, hz₁_v, hz₁_w0, hz₁_mem⟩ := hload2
  have hphaseB : ∃ z₂ TB, ExecWithin w (.branch (.eq BpmQReg.rM BpmQReg.w0)
      (ram[ BpmQReg.rA ← #0; BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #1 ])
      (.seq bpmGetUCode (.seq bpmGetVCode bpmComputeEdgeAPCode))) z₁ z₂ TB ∧
      z₂.regs BpmQReg.cfgBase = cfgBase ∧ z₂.regs BpmQReg.rM = m ∧
      z₂.regs BpmQReg.rECnt = E ∧ z₂.regs BpmQReg.eIdx = e ∧
      z₂.regs BpmQReg.outCnt = oc ∧ z₂.regs BpmQReg.rU = u ∧
      z₂.regs BpmQReg.rV = v ∧ z₂.regs BpmQReg.rA = aVal ∧
      z₂.regs BpmQReg.w3 = ap.start ∧ z₂.regs BpmQReg.w4 = ap.step ∧
      z₂.regs BpmQReg.w5 = ap.count ∧
      BpmOutputHolds g.outBase ((G.edges.take e).filterMap (bpmEdgeRecord P G)) z₂.mem ∧
      (∀ (u' : ℕ) (hu' : u' < G.uLabels.length),
        z₂.mem (g.aCacheBase + u') = 0 ∨
        z₂.mem (g.aCacheBase + u') = longestSuffixMatch P (G.uLabels[u']'hu') + 1) ∧
      (∀ (v' : ℕ) (hv' : v' < G.vLabels.length),
        z₂.mem (g.bCacheBase + v') = 0 ∨
        z₂.mem (g.bCacheBase + v') = longestPrefixMatch P (G.vLabels[v']'hv') + 1) ∧
      (∀ a, ¬ bpmIsWritable g G a → z₂.mem a = mem0 a) ∧
      TB + 45 * uncachedLenSum G.uLabels g.aCacheBase z₂.mem +
        45 * uncachedLenSum G.vLabels g.bCacheBase z₂.mem ≤
        230 + 45 * uncachedLenSum G.uLabels g.aCacheBase z.mem +
        45 * uncachedLenSum G.vLabels g.bCacheBase z.mem := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hcm : (Cond.eq BpmQReg.rM BpmQReg.w0).Holds z₁ := by
        simp only [Cond.holds_eq, hz₁_m, hz₁_w0, hm0]
      have ha0 : aVal = 0 := by
        have := longestSuffixMatch_le_length P uLbl; omega
      have hap0 : ap = ⟨0, 1, 1⟩ := bpmEdgeCompact_of_len_zero hm0 aVal bVal
      have hb0 : ∃ z₂, ExecWithin (B := .standard) w (ram[
          BpmQReg.rA ← #0; BpmQReg.w3 ← #0; BpmQReg.w4 ← #1; BpmQReg.w5 ← #1 ]) z₁ z₂ 4 ∧
          z₂.regs BpmQReg.cfgBase = cfgBase ∧ z₂.regs BpmQReg.rM = m ∧
          z₂.regs BpmQReg.rECnt = E ∧ z₂.regs BpmQReg.eIdx = e ∧
          z₂.regs BpmQReg.outCnt = oc ∧ z₂.regs BpmQReg.rU = u ∧
          z₂.regs BpmQReg.rV = v ∧ z₂.regs BpmQReg.rA = 0 ∧
          z₂.regs BpmQReg.w3 = 0 ∧ z₂.regs BpmQReg.w4 = 1 ∧
          z₂.regs BpmQReg.w5 = 1 ∧ z₂.mem = z.mem := by
        clear heA1 heA2
        refine WP.exists_execWithin ?_
        wram_exec [hf0, hf1]
        exact ⟨by wram_simp [hz₁_c], by wram_simp [hz₁_m], by wram_simp [hz₁_E],
          by wram_simp [hz₁_e], by wram_simp [hz₁_oc], by wram_simp [hz₁_u],
          by wram_simp [hz₁_v], by wram_simp, by wram_simp, by wram_simp, by wram_simp, hz₁_mem⟩
      obtain ⟨z₂, heb, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hmem2⟩ := hb0
      refine ⟨z₂, 5, ExecWithin.branch_pos hcm heb, h1, h2, h3, h4, h5, h6, h7,
        h8.trans ha0.symm, by rw [hap0]; exact h9, by rw [hap0]; exact h10,
        by rw [hap0]; exact h11, hmem2 ▸ hz_out, hmem2 ▸ hz_ac, hmem2 ▸ hz_bc, hmem2 ▸ hz_fr,
        by rw [hmem2]; omega⟩
    · have hncm : ¬ (Cond.eq BpmQReg.rM BpmQReg.w0).Holds z₁ := by
        simp only [Cond.holds_eq, hz₁_m, hz₁_w0]; omega
      obtain ⟨z₂, TU, heB1, hz₂_fr_reg, hz₂_A, hz₂_mfr, hz₂_ac, hTU⟩ :=
        bpmGetUCode_exec z₁ hmpos hu_lt hvalid (hz₁_mem ▸ hz_cfgRep) (hz₁_mem ▸ hz_patRep)
          (hz₁_mem ▸ hz_GRep) (hz₁_mem ▸ hz_ac) hz₁_c hz₁_m hz₁_u
      have hz₂_c : z₂.regs BpmQReg.cfgBase = cfgBase :=
        (hz₂_fr_reg _ (by decide) (by decide)).trans hz₁_c
      have hz₂_m : z₂.regs BpmQReg.rM = m := (hz₂_fr_reg _ (by decide) (by decide)).trans hz₁_m
      have hz₂_v : z₂.regs BpmQReg.rV = v := (hz₂_fr_reg _ (by decide) (by decide)).trans hz₁_v
      have hz₂_fr : ∀ a, ¬ bpmIsWritable g G a → z₂.mem a = mem0 a := fun a ha ↦
        (hz₂_mfr a (by unfold bpmIsWritable at ha; omega)).trans (hz₁_mem ▸ hz_fr a ha)
      have hz₂_bc_eq : ∀ (v' : ℕ) (hv' : v' < G.vLabels.length),
          z₂.mem (g.bCacheBase + v') = z.mem (g.bCacheBase + v') := fun v' hv' ↦
        (hz₂_mfr _ (by have := hvalid.a_disj_b; omega)).trans (hz₁_mem ▸ rfl)
      have ⟨hz₂_cfgRep, hz₂_patRep, hz₂_GRep⟩ := bpmReadOnly_frame hvalid hcfg hpat hG hz₂_fr
      obtain ⟨z₃, TV, heB2, hz₃_fr_reg, hz₃_B, hz₃_mfr, hz₃_bc, hTV⟩ :=
        bpmGetVCode_exec z₂ hmpos hv_lt hvalid hz₂_cfgRep hz₂_patRep hz₂_GRep
          (fun v' hv' ↦ hz₂_bc_eq v' hv' ▸ hz_bc v' hv') hz₂_c hz₂_m hz₂_v
      have hz₃_c : z₃.regs BpmQReg.cfgBase = cfgBase :=
        (hz₃_fr_reg _ (by decide) (by decide)).trans hz₂_c
      have hz₃_m : z₃.regs BpmQReg.rM = m := (hz₃_fr_reg _ (by decide) (by decide)).trans hz₂_m
      have hz₃_A : z₃.regs BpmQReg.rA = aVal := (hz₃_fr_reg _ (by decide) (by decide)).trans hz₂_A
      have hz₃_fr : ∀ a, ¬ bpmIsWritable g G a → z₃.mem a = mem0 a := fun a ha ↦
        (hz₃_mfr a (by unfold bpmIsWritable at ha; omega)).trans (hz₂_fr a ha)
      have ⟨hz₃_cfgRep, hz₃_patRep, _⟩ := bpmReadOnly_frame hvalid hcfg hpat hG hz₃_fr
      obtain ⟨z₄, heB3, hz₄_fr_reg, h4st, h4sp, h4ct, h4mem⟩ :=
        bpmComputeEdgeAPCode_exec z₃ hmpos (longestSuffixMatch_le_length P uLbl)
          (longestPrefixMatch_le_length P vLbl) hvalid hz₃_cfgRep hz₃_patRep
          hz₃_c hz₃_m hz₃_A hz₃_B
      have hsumU_eq : uncachedLenSum G.uLabels g.aCacheBase z₄.mem =
          uncachedLenSum G.uLabels g.aCacheBase z₂.mem :=
        uncachedLenSum_congr G.uLabels g.aCacheBase z₄.mem z₂.mem fun u' hu' ↦ by
          rw [h4mem]; exact hz₃_mfr _ (by have := hvalid.a_disj_b; omega)
      have hsumV_eq1 : uncachedLenSum G.vLabels g.bCacheBase z₂.mem =
          uncachedLenSum G.vLabels g.bCacheBase z.mem :=
        uncachedLenSum_congr G.vLabels g.bCacheBase z₂.mem z.mem hz₂_bc_eq
      have hsumV_eq2 : uncachedLenSum G.vLabels g.bCacheBase z₄.mem =
          uncachedLenSum G.vLabels g.bCacheBase z₃.mem := by rw [h4mem]
      have hout4 : BpmOutputHolds g.outBase
          ((G.edges.take e).filterMap (bpmEdgeRecord P G)) z₄.mem := by
        intro k hk
        have hlen_rec : ((G.edges.take e).filterMap (bpmEdgeRecord P G)).length ≤ e :=
          (List.length_filterMap_le _ _).trans (by simp [List.length_take])
        have hmeq : ∀ d < 6, z₄.mem (g.outBase + 6 * k + d) = z.mem (g.outBase + 6 * k + d) :=
          fun d hd ↦ by
            rw [h4mem, hz₃_mfr _ (by have := hvalid.b_disj_out; omega),
              hz₂_mfr _ (by have := hvalid.a_disj_out; omega), hz₁_mem]
        have h0 := hz_out k hk
        have h0m : z₄.mem (g.outBase + 6 * k) = z.mem (g.outBase + 6 * k) := by
          simpa only [Nat.add_zero] using hmeq 0 (by omega)
        refine ⟨h0m.trans h0.1,
          (hmeq 1 (by omega)).trans h0.2.1, (hmeq 2 (by omega)).trans h0.2.2.1,
          (hmeq 3 (by omega)).trans h0.2.2.2.1, (hmeq 4 (by omega)).trans h0.2.2.2.2.1,
          (hmeq 5 (by omega)).trans h0.2.2.2.2.2⟩
      have hac4 : ∀ (u' : ℕ) (hu' : u' < G.uLabels.length),
          z₄.mem (g.aCacheBase + u') = 0 ∨
          z₄.mem (g.aCacheBase + u') = longestSuffixMatch P (G.uLabels[u']'hu') + 1 :=
        fun u' hu' ↦ by
          rw [h4mem, hz₃_mfr _ (by have := hvalid.a_disj_b; omega)]; exact hz₂_ac u' hu'
      have hz₄_low : ∀ r : Fin 27, r.val < 9 → r ≠ BpmQReg.rA → r ≠ BpmQReg.rB →
          z₄.regs r = z₁.regs r := fun r hr h1 h2 ↦
        (hz₄_fr_reg r hr).trans ((hz₃_fr_reg r hr h2).trans (hz₂_fr_reg r hr h1))
      refine ⟨z₄, (TU + (TV + 90)) + 2,
        ExecWithin.branch_neg hncm (heB1.seq (heB2.seq heB3)),
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_c,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_m,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_E,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_e,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_oc,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_u,
        (hz₄_low _ (by decide) (by decide) (by decide)).trans hz₁_v,
        (hz₄_fr_reg _ (by decide)).trans hz₃_A,
        h4st, h4sp, h4ct, hout4, hac4, h4mem ▸ hz₃_bc, h4mem ▸ hz₃_fr,
        by rw [hz₁_mem] at hTU; omega⟩
  obtain ⟨z₂, TB, heB, hz₂_c, hz₂_m, hz₂_E, hz₂_e, hz₂_oc, hz₂_u, hz₂_v, hz₂_A,
    hz₂_st, hz₂_sp, hz₂_ct, hz₂_out, hz₂_ac, hz₂_bc, hz₂_fr, hTB⟩ := hphaseB
  have hoc_le : oc ≤ e := by
    rw [hz_oc]; exact (List.length_filterMap_le _ _).trans (by simp [List.length_take])
  have ⟨hz₂_cfgRep, _, _⟩ := bpmReadOnly_frame hvalid hcfg hpat hG hz₂_fr
  obtain ⟨z₃, heC, h3c, h3m, h3E, h3e, h3oc, h3mfr, h3pos, h3neg⟩ :=
    bpmEmitEdgeCode_exec z₂ he_lt hoc_le hvalid hz₂_cfgRep hz₂_c hz₂_e hz₂_oc hz₂_u hz₂_v
      hz₂_A hz₂_st hz₂_sp hz₂_ct
  have htake_succ : (G.edges.take (e + 1)).filterMap (bpmEdgeRecord P G) =
      (G.edges.take e).filterMap (bpmEdgeRecord P G) ++
        (bpmEdgeRecord P G (G.edges[e]'he_lt)).toList := by
    rw [List.take_add_one, List.getElem?_eq_getElem he_lt, Option.toList_some,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    cases bpmEdgeRecord P G (G.edges[e]'he_lt) <;> simp
  have hu_getD : G.uLabels.getD u [] = uLbl := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu_lt, uLbl]
  have hv_getD : G.vLabels.getD v [] = vLbl := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv_lt, vLbl]
  have hrec_eq : bpmEdgeRecord P G (G.edges[e]'he_lt) =
      if 0 < ap.count then some (u, v, aVal, ap) else none := by
    rw [bpmEdgeRecord_eq]
    simp only [hu_getD, hv_getD, aVal, bVal, ap, u, v]
  have hU3 : uncachedLenSum G.uLabels g.aCacheBase z₃.mem =
      uncachedLenSum G.uLabels g.aCacheBase z₂.mem :=
    uncachedLenSum_congr G.uLabels g.aCacheBase z₃.mem z₂.mem fun u' hu' ↦
      h3mfr _ (by have := hvalid.a_disj_out; omega)
  have hV3 : uncachedLenSum G.vLabels g.bCacheBase z₃.mem =
      uncachedLenSum G.vLabels g.bCacheBase z₂.mem :=
    uncachedLenSum_congr G.vLabels g.bCacheBase z₃.mem z₂.mem fun v' hv' ↦
      h3mfr _ (by have := hvalid.b_disj_out; omega)
  refine ⟨z₃, 5 + (5 + (TB + 30)), heA1.seq (heA2.seq (heB.seq heC)),
    h3c, h3m.trans hz₂_m, h3E.trans hz₂_E, h3e, ?_, ?_,
    fun u' hu' ↦ by rw [h3mfr _ (by have := hvalid.a_disj_out; omega)]; exact hz₂_ac u' hu',
    fun v' hv' ↦ by rw [h3mfr _ (by have := hvalid.b_disj_out; omega)]; exact hz₂_bc v' hv',
    fun a ha ↦ (h3mfr a (by unfold bpmIsWritable at ha; omega)).trans (hz₂_fr a ha),
    by rw [hU3, hV3]; omega⟩
  · rw [h3oc, htake_succ, hrec_eq]
    by_cases hct : 0 < ap.count <;> simp [hct, hz_oc]
  · rw [htake_succ, hrec_eq]
    by_cases hct : 0 < ap.count
    · simp only [hct, ↓reduceIte, Option.toList_some]
      intro k hk
      by_cases hkeq : k = oc
      · subst hkeq
        have hidx : ((G.edges.take e).filterMap (bpmEdgeRecord P G) ++
            [(u, v, aVal, ap)])[oc]'hk = (u, v, aVal, ap) := by
          rw [List.getElem_append_right (by omega)]; simp [hz_oc]
        simpa only [hidx] using h3pos hct
      · have hklt : k < ((G.edges.take e).filterMap (bpmEdgeRecord P G)).length := by
          simp only [List.length_append, List.length_singleton] at hk; omega
        have hidx : ((G.edges.take e).filterMap (bpmEdgeRecord P G) ++
            [(u, v, aVal, ap)])[k]'hk =
            ((G.edges.take e).filterMap (bpmEdgeRecord P G))[k]'hklt :=
          List.getElem_append_left hklt
        simp only [hidx]
        have h0 := hz₂_out k hklt
        exact ⟨(h3mfr _ (by omega)).trans h0.1, (h3mfr _ (by omega)).trans h0.2.1,
          (h3mfr _ (by omega)).trans h0.2.2.1, (h3mfr _ (by omega)).trans h0.2.2.2.1,
          (h3mfr _ (by omega)).trans h0.2.2.2.2.1, (h3mfr _ (by omega)).trans h0.2.2.2.2.2⟩
    · simp only [hct, ↓reduceIte, Option.toList_none, List.append_nil]
      rw [h3neg hct]
      exact hz₂_out

/-- Execution and complexity theorem for `bpmQueryCode`: solves bipartite pattern matching on
`G(U, V, E)` in `≤ 45 * G.totalLen + 280 * G.edges.length + 30` Word-RAM instructions, outputting
all matching edges with their `O(1)`-size occurrence encodings. -/
theorem bpmQueryCode_exec {w cfgBase : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ} (x : Data 27)
    (hcfg_reg : x.regs BpmQReg.cfgBase = cfgBase)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G x.mem)
    (hpat : BpmPatternRep g.prepBase P x.mem)
    (hG : BipartiteGraphRep g G x.mem)
    (ha_zero : ∀ u < G.uLabels.length, x.mem (g.aCacheBase + u) = 0)
    (hb_zero : ∀ v < G.vLabels.length, x.mem (g.bCacheBase + v) = 0) :
    ∃ y, ExecWithin w bpmQueryCode x y (45 * G.totalLen + 280 * G.edges.length + 30) ∧
      y.regs BpmQReg.outCnt = (bpmExpectedRecords P G).length ∧
      BpmOutputHolds g.outBase (bpmExpectedRecords P G) y.mem := by
  set m := P.length
  set E := G.edges.length
  have hf0 : Fits w 0 := hvalid.fit_cfg.of_le (by omega)
  have hf8 : Fits w 8 := hvalid.fit_cfg.of_le (by omega)
  let I (z : Data 27) : Prop :=
    z.regs BpmQReg.cfgBase = cfgBase ∧
    z.regs BpmQReg.rM = m ∧
    z.regs BpmQReg.rECnt = E ∧
    z.regs BpmQReg.eIdx ≤ E ∧
    z.regs BpmQReg.outCnt =
      ((G.edges.take (z.regs BpmQReg.eIdx)).filterMap (bpmEdgeRecord P G)).length ∧
    BpmOutputHolds g.outBase
      ((G.edges.take (z.regs BpmQReg.eIdx)).filterMap (bpmEdgeRecord P G)) z.mem ∧
    (∀ (u : ℕ) (hu : u < G.uLabels.length),
      z.mem (g.aCacheBase + u) = 0 ∨
      z.mem (g.aCacheBase + u) = longestSuffixMatch P (G.uLabels[u]'hu) + 1) ∧
    (∀ (v : ℕ) (hv : v < G.vLabels.length),
      z.mem (g.bCacheBase + v) = 0 ∨
      z.mem (g.bCacheBase + v) = longestPrefixMatch P (G.vLabels[v]'hv) + 1) ∧
    (∀ a, ¬ bpmIsWritable g G a → z.mem a = x.mem a)
  let Φ (z : Data 27) : ℕ :=
    45 * uncachedLenSum G.uLabels g.aCacheBase z.mem +
    45 * uncachedLenSum G.vLabels g.bCacheBase z.mem +
    280 * (E - z.regs BpmQReg.eIdx)
  have hinit1 : ∃ xa, ExecWithin (B := .standard) w (ram[
      BpmQReg.w0 ← *BpmQReg.cfgBase; BpmQReg.rM ← *BpmQReg.w0;
      BpmQReg.w0 ← #8; BpmQReg.w0 ← BpmQReg.cfgBase + BpmQReg.w0 ]) x xa 4 ∧
      xa.regs BpmQReg.cfgBase = cfgBase ∧ xa.regs BpmQReg.rM = m ∧
      xa.regs BpmQReg.w0 = cfgBase + 8 ∧ xa.mem = x.mem := by
    have hm0 : x.mem cfgBase = g.prepBase := by simpa only [Nat.add_zero] using hcfg.1
    refine WP.exists_execWithin ?_
    wram_exec [hcfg_reg, hm0, hpat.1, hf8, hvalid.fit_cfg.of_le (by omega : cfgBase + 8 ≤ _)]
    exact ⟨by wram_simp [hcfg_reg], by wram_simp [m], by wram_simp, rfl⟩
  obtain ⟨xa, he_i1, ha_c, ha_m, ha_w0, ha_mem⟩ := hinit1
  have hinit2 : ∃ x₀, ExecWithin (B := .standard) w (ram[
      BpmQReg.rECnt ← *BpmQReg.w0; BpmQReg.eIdx ← #0; BpmQReg.outCnt ← #0 ]) xa x₀ 3 ∧
      I x₀ ∧ x₀.regs BpmQReg.eIdx = 0 ∧ x₀.mem = x.mem := by
    clear he_i1
    have hme : x.mem (cfgBase + 8) = E := hcfg.2.2.2.2.2.2.2.2.1
    refine WP.exists_execWithin ?_
    wram_exec [ha_w0, ha_mem, hme, hf0]
    exact ⟨⟨by wram_simp [ha_c], by wram_simp [ha_m], by wram_simp,
      by wram_simp; exact Nat.zero_le _,
      by wram_simp; simp, fun k hk ↦ by wram_simp at hk; simp at hk,
      fun u hu ↦ Or.inl (by wram_simp [ha_mem, ha_zero u hu]),
      fun v hv ↦ Or.inl (by wram_simp [ha_mem, hb_zero v hv]),
      fun _ _ ↦ by wram_simp [ha_mem]⟩, by wram_simp, ha_mem⟩
  obtain ⟨x₀, he_i2, hIx₀, hx₀_e, hx₀_mem⟩ := hinit2
  have hstep : ∀ z, I z → (Cond.lt BpmQReg.eIdx BpmQReg.rECnt).Holds z →
      ∃ z' T, ExecWithin w bpmEdgeStepBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz_cfg, hz_m, hz_E, hz_ele, hz_oc, hz_out, hz_ac, hz_bc, hz_fr⟩ hc
    have he_lt : z.regs BpmQReg.eIdx < G.edges.length := by
      simpa only [Cond.holds_lt, hz_E] using hc
    obtain ⟨z', T, heB, h1, h2, h3, h4, h5, h6, h7, h8, h9, hT⟩ :=
      bpmEdgeStepBody_exec z hvalid hcfg hpat hG hz_cfg hz_m hz_E he_lt hz_oc hz_out hz_ac hz_bc
        hz_fr
    refine ⟨z', T, heB, ⟨h1, h2, h3, by omega, h4 ▸ h5, h4 ▸ h6, h7, h8, h9⟩, ?_⟩
    dsimp only [Φ]
    rw [h4]
    omega
  obtain ⟨y, hloop_exec, ⟨_, _, hy_E, hy_ele, hy_oc, hy_out, _, _, _⟩, hstop⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hye : y.regs BpmQReg.eIdx = E := by
    simp only [Cond.holds_lt, hy_E, not_lt] at hstop; omega
  have htake_full : G.edges.take (y.regs BpmQReg.eIdx) = G.edges := by
    rw [hye, List.take_length]
  have hΦ0 : Φ x₀ ≤ 45 * G.totalLen + 280 * E := by
    dsimp only [Φ]
    rw [hx₀_e, hx₀_mem]
    have hU := uncachedLenSum_le_total G.uLabels g.aCacheBase x.mem
    have hV := uncachedLenSum_le_total G.vLabels g.bCacheBase x.mem
    change 45 * uncachedLenSum G.uLabels g.aCacheBase x.mem +
      45 * uncachedLenSum G.vLabels g.bCacheBase x.mem + 280 * (E - 0) ≤
      45 * (G.totalULen + G.totalVLen) + 280 * E
    rw [G.totalULen_eq, G.totalVLen_eq]
    omega
  refine ⟨y, (he_i1.seq (he_i2.seq hloop_exec)).mono (by omega), ?_, ?_⟩
  · rw [bpmExpectedRecords_eq]; simpa only [htake_full] using hy_oc
  · rw [bpmExpectedRecords_eq]; simpa only [htake_full] using hy_out

/-! ## Theorem 2 (`\label{the:bpm}`, `main.tex:210-212`) -/

/-- **Theorem 2** (`\label{the:bpm}`, `main.tex:210-212`):
The bipartite pattern matching problem on a node-labeled bipartite graph `G(U, V, E)` with total
label length `N = N_U + N_V` and pattern `P` of length `m` is solved on the standard Word RAM in:
1. `≤ 250 * m + 120` (`O(m)`) preprocessing instructions (`bpmPreprocessCode`), and
2. `≤ 45 * N + 280 * |E| + 30` (`O(N + |E|)`) query instructions (`bpmQueryCode`),
emitting every matching edge `(u, v) ∈ E` together with an `O(1)`-size (4-word) representation
`(a, start, step, count)` encoding all spanning occurrences of `P` across `(u, v)`. -/
theorem theorem_bpm {w cfgBase : ℕ} {g : BipartiteGraphLayout}
    {P : List ℕ} {G : BipartiteLabeledGraph ℕ}
    (xPrep : Data 21) (hprep_len : xPrep.regs BpmPrepReg.patLen = P.length)
    (hprep_qb : xPrep.regs BpmPrepReg.prepBase = g.prepBase)
    (hf_pat : Fits w (xPrep.regs BpmPrepReg.patBase + P.length))
    (hP_in : Block.HoldsList (xPrep.regs BpmPrepReg.patBase) P xPrep.mem)
    (hprep_disj : xPrep.regs BpmPrepReg.patBase + P.length ≤ g.prepBase ∨
                  g.prepBase + 7 * P.length + 4 ≤ xPrep.regs BpmPrepReg.patBase)
    (hvalid : BpmQueryValid w cfgBase g P G)
    (hcfg : BpmConfigRep cfgBase g G xPrep.mem)
    (hG : BipartiteGraphRep g G xPrep.mem)
    (ha_zero : ∀ u < G.uLabels.length, xPrep.mem (g.aCacheBase + u) = 0)
    (hb_zero : ∀ v < G.vLabels.length, xPrep.mem (g.bCacheBase + v) = 0)
    (hprep_disj_cfg : ∀ a,
      (cfgBase ≤ a ∧ a < cfgBase + 12) ∨
      (g.uOffBase ≤ a ∧ a < g.uOffBase + G.uLabels.length) ∨
      (g.uLenBase ≤ a ∧ a < g.uLenBase + G.uLabels.length) ∨
      (g.uCharBase ≤ a ∧ a < g.uCharBase + G.totalULen) ∨
      (g.vOffBase ≤ a ∧ a < g.vOffBase + G.vLabels.length) ∨
      (g.vLenBase ≤ a ∧ a < g.vLenBase + G.vLabels.length) ∨
      (g.vCharBase ≤ a ∧ a < g.vCharBase + G.totalVLen) ∨
      (g.edgeBase ≤ a ∧ a < g.edgeBase + 2 * G.edges.length) →
      a < g.prepBase ∨ g.prepBase + 7 * P.length + 4 ≤ a) :
    ∃ yPrep, ExecWithin w bpmPreprocessCode xPrep yPrep (250 * P.length + 120) ∧
      ∃ yQ, ExecWithin w bpmQueryCode
          (({ regs := fun _ ↦ 0, mem := yPrep.mem } : Data 27).set BpmQReg.cfgBase cfgBase)
          yQ (45 * G.totalLen + 280 * G.edges.length + 30) ∧
        let outCnt := yQ.regs BpmQReg.outCnt
        (∀ u v, ((u, v) ∈ G.edges ∧
            IsBipartiteMatch P (G.uLabels.getD u []) (G.vLabels.getD v [])) ↔
          ∃ idx < outCnt,
            yQ.mem (g.outBase + 6 * idx) = u ∧ yQ.mem (g.outBase + 6 * idx + 1) = v) ∧
        (∀ idx < outCnt,
          let u := yQ.mem (g.outBase + 6 * idx)
          let v := yQ.mem (g.outBase + 6 * idx + 1)
          let a := yQ.mem (g.outBase + 6 * idx + 2)
          let ap : CompactAP :=
            ⟨yQ.mem (g.outBase + 6 * idx + 3),
             yQ.mem (g.outBase + 6 * idx + 4),
             yQ.mem (g.outBase + 6 * idx + 5)⟩
          (u, v) ∈ G.edges ∧ 0 < ap.step ∧ 0 < ap.count ∧
          ∀ k, HasSpanningOccurrence P (G.uLabels.getD u []) (G.vLabels.getD v []) k ↔
            k ≤ a ∧ ap.Mem (a - k)) := by
  obtain ⟨yPrep, hePrep, hyPrep_rep, hyPrep_mfr, _, _, _⟩ :=
    bpmPreprocessCode_exec P xPrep hprep_len hf_pat (hprep_qb.symm ▸ hvalid.fit_prep) hP_in
      (hprep_qb.symm ▸ hprep_disj)
  rw [hprep_qb] at hyPrep_rep hyPrep_mfr
  have hy_cfg : BpmConfigRep cfgBase g G yPrep.mem :=
    ⟨(hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.2.2.2.2.1,
      (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hcfg.2.2.2.2.2.2.2.2.2.2.2⟩
  have hy_G : BipartiteGraphRep g G yPrep.mem :=
    ⟨fun u hu ↦ by
        obtain ⟨hl, ho, hb⟩ := hG.1 u hu
        have ho_eq : yPrep.mem (g.uOffBase + u) = xPrep.mem (g.uOffBase + u) :=
          hyPrep_mfr _ (hprep_disj_cfg _ (by omega))
        refine ⟨(hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hl, ho_eq ▸ ho, ?_⟩
        rw [ho_eq]; exact hb.frame fun a ha1 ha2 ↦ hyPrep_mfr a (hprep_disj_cfg a (by omega)),
      fun v hv ↦ by
        obtain ⟨hl, ho, hb⟩ := hG.2.1 v hv
        have ho_eq : yPrep.mem (g.vOffBase + v) = xPrep.mem (g.vOffBase + v) :=
          hyPrep_mfr _ (hprep_disj_cfg _ (by omega))
        refine ⟨(hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans hl, ho_eq ▸ ho, ?_⟩
        rw [ho_eq]; exact hb.frame fun a ha1 ha2 ↦ hyPrep_mfr a (hprep_disj_cfg a (by omega)),
      fun e he ↦ ⟨(hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans (hG.2.2 e he).1,
        (hyPrep_mfr _ (hprep_disj_cfg _ (by omega))).trans (hG.2.2 e he).2⟩⟩
  have hdisj_a : ∀ u < G.uLabels.length,
      g.aCacheBase + u < g.prepBase ∨ g.prepBase + 7 * P.length + 4 ≤ g.aCacheBase + u := by
    intro u hu; by_contra h
    have hp : g.prepBase ≤ g.aCacheBase + u ∧ g.aCacheBase + u < g.prepBase + 7 * P.length + 4 :=
      by omega
    have := (hvalid.ro_disj_a (g.aCacheBase + u) (Or.inr (Or.inl hp))).1; omega
  have hdisj_b : ∀ v < G.vLabels.length,
      g.bCacheBase + v < g.prepBase ∨ g.prepBase + 7 * P.length + 4 ≤ g.bCacheBase + v := by
    intro v hv; by_contra h
    have hp : g.prepBase ≤ g.bCacheBase + v ∧ g.bCacheBase + v < g.prepBase + 7 * P.length + 4 :=
      by omega
    have := (hvalid.ro_disj_a (g.bCacheBase + v) (Or.inr (Or.inl hp))).2.1; omega
  obtain ⟨yQ, heQ, hyQ_cnt, hyQ_out⟩ :=
    bpmQueryCode_exec
      (({ regs := fun _ ↦ 0, mem := yPrep.mem } : Data 27).set BpmQReg.cfgBase cfgBase)
      (by simp +decide) hvalid hy_cfg hyPrep_rep hy_G
      (fun u hu ↦ (hyPrep_mfr _ (hdisj_a u hu)).trans (ha_zero u hu))
      (fun v hv ↦ (hyPrep_mfr _ (hdisj_b v hv)).trans (hb_zero v hv))
  refine ⟨yPrep, hePrep, yQ, heQ, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨he_mem, hmatch⟩
      have hpos : 0 < (bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD u []))
          (longestPrefixMatch P (G.vLabels.getD v []))).count :=
        (isBipartiteMatch_iff_bpmEdgeCompact_count_pos ..).mp hmatch
      have hrec_mem : (u, v, longestSuffixMatch P (G.uLabels.getD u []),
          bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD u []))
            (longestPrefixMatch P (G.vLabels.getD v []))) ∈ bpmExpectedRecords P G :=
        (mem_bpmExpectedRecords_iff P G _).mpr ⟨(u, v), he_mem, hpos, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hrec_mem
      have ho := hyQ_out idx hidx
      rw [hget] at ho
      exact ⟨idx, hyQ_cnt.symm ▸ hidx, ho.1, ho.2.1⟩
    · rintro ⟨idx, hidx, hu_eq, hv_eq⟩
      have hidx' : idx < (bpmExpectedRecords P G).length := hyQ_cnt ▸ hidx
      have ho := hyQ_out idx hidx'
      obtain ⟨e, he_mem, hpos, hpair⟩ :=
        (mem_bpmExpectedRecords_iff P G _).mp (List.getElem_mem hidx')
      have he1 : e.1 = u := by rw [← hu_eq, ho.1]; exact (congrArg Prod.fst hpair).symm
      have he2 : e.2 = v := by rw [← hv_eq, ho.2.1]; exact (congrArg (fun x ↦ x.2.1) hpair).symm
      have heq : e = (u, v) := Prod.ext he1 he2
      subst heq
      exact ⟨he_mem, (isBipartiteMatch_iff_bpmEdgeCompact_count_pos ..).mpr hpos⟩
  · intro idx hidx
    have hidx' : idx < (bpmExpectedRecords P G).length := hyQ_cnt ▸ hidx
    have ho := hyQ_out idx hidx'
    obtain ⟨e, he_mem, hpos, hpair⟩ :=
      (mem_bpmExpectedRecords_iff P G _).mp (List.getElem_mem hidx')
    have he1 : yQ.mem (g.outBase + 6 * idx) = e.1 := ho.1.trans (congrArg Prod.fst hpair)
    have he2 : yQ.mem (g.outBase + 6 * idx + 1) = e.2 :=
      ho.2.1.trans (congrArg (fun x ↦ x.2.1) hpair)
    have ha : yQ.mem (g.outBase + 6 * idx + 2) = longestSuffixMatch P (G.uLabels.getD e.1 []) :=
      ho.2.2.1.trans (congrArg (fun x ↦ x.2.2.1) hpair)
    have hst : yQ.mem (g.outBase + 6 * idx + 4) =
        (bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD e.1 []))
          (longestPrefixMatch P (G.vLabels.getD e.2 []))).step :=
      ho.2.2.2.2.1.trans (congrArg (fun x ↦ x.2.2.2.step) hpair)
    have hct : yQ.mem (g.outBase + 6 * idx + 5) =
        (bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD e.1 []))
          (longestPrefixMatch P (G.vLabels.getD e.2 []))).count :=
      ho.2.2.2.2.2.trans (congrArg (fun x ↦ x.2.2.2.count) hpair)
    have hap : CompactAP.mk (yQ.mem (g.outBase + 6 * idx + 3))
        (yQ.mem (g.outBase + 6 * idx + 4)) (yQ.mem (g.outBase + 6 * idx + 5)) =
        bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD e.1 []))
          (longestPrefixMatch P (G.vLabels.getD e.2 [])) := by
      ext
      · exact ho.2.2.2.1.trans (congrArg (fun x ↦ x.2.2.2.start) hpair)
      · exact hst
      · exact hct
    dsimp only
    rw [he1, he2, ha, hap, hst, hct]
    exact ⟨he_mem, bpmEdgeCompact_step_pos .., hpos, fun k ↦
      hasSpanningOccurrence_iff_mem_bpmEdgeCompact P (G.uLabels.getD e.1 [])
        (G.vLabels.getD e.2 []) k⟩

/-! ## Unconditional non-degenerate non-vacuity witness for Theorem 2 (Figure 2, `P = ACTA`) -/

/-- Non-vacuity witness for `theorem_bpm`: on a concrete non-degenerate bipartite graph with
pattern `P = [0, 1, 3, 0]` (`ACTA`, `main.tex:186`) and edge `(0, 0)` labeled `("CGAC", "TAGT")`
(plus a non-matching edge `(0, 1)` labeled `("CGAC", "GGGG")`), all preconditions of `theorem_bpm`
hold simultaneously. -/
theorem theorem_bpm_nonvacuous :
    let P : List ℕ := [0, 1, 3, 0]
    let G : BipartiteLabeledGraph ℕ :=
      ⟨[[1, 2, 0, 1]], [[3, 0, 2, 3], [2, 2, 2, 2]], [(0, 0), (0, 1)], by decide⟩
    ∃ (w cfgBase : ℕ) (g : BipartiteGraphLayout) (xPrep : Data 21),
      xPrep.regs BpmPrepReg.patLen = P.length ∧
      xPrep.regs BpmPrepReg.prepBase = g.prepBase ∧
      Fits w (xPrep.regs BpmPrepReg.patBase + P.length) ∧
      Block.HoldsList (xPrep.regs BpmPrepReg.patBase) P xPrep.mem ∧
      (xPrep.regs BpmPrepReg.patBase + P.length ≤ g.prepBase ∨
       g.prepBase + 7 * P.length + 4 ≤ xPrep.regs BpmPrepReg.patBase) ∧
      BpmQueryValid w cfgBase g P G ∧
      BpmConfigRep cfgBase g G xPrep.mem ∧
      BipartiteGraphRep g G xPrep.mem ∧
      (∀ u < G.uLabels.length, xPrep.mem (g.aCacheBase + u) = 0) ∧
      (∀ v < G.vLabels.length, xPrep.mem (g.bCacheBase + v) = 0) ∧
      (∀ a,
        (cfgBase ≤ a ∧ a < cfgBase + 12) ∨
        (g.uOffBase ≤ a ∧ a < g.uOffBase + G.uLabels.length) ∨
        (g.uLenBase ≤ a ∧ a < g.uLenBase + G.uLabels.length) ∨
        (g.uCharBase ≤ a ∧ a < g.uCharBase + G.totalULen) ∨
        (g.vOffBase ≤ a ∧ a < g.vOffBase + G.vLabels.length) ∨
        (g.vLenBase ≤ a ∧ a < g.vLenBase + G.vLabels.length) ∨
        (g.vCharBase ≤ a ∧ a < g.vCharBase + G.totalVLen) ∨
        (g.edgeBase ≤ a ∧ a < g.edgeBase + 2 * G.edges.length) →
        a < g.prepBase ∨ g.prepBase + 7 * P.length + 4 ≤ a) := by
  intro P G
  let g : BipartiteGraphLayout :=
    { prepBase := 100
      uOffBase := 200
      uLenBase := 210
      uCharBase := 220
      vOffBase := 240
      vLenBase := 250
      vCharBase := 260
      edgeBase := 280
      aCacheBase := 300
      bCacheBase := 310
      outBase := 320 }
  let mem0 : ℕ → ℕ := fun a ↦
    if a = 0 then 100
    else if a = 1 then 200
    else if a = 2 then 210
    else if a = 3 then 220
    else if a = 4 then 240
    else if a = 5 then 250
    else if a = 6 then 260
    else if a = 7 then 280
    else if a = 8 then 2
    else if a = 9 then 300
    else if a = 10 then 310
    else if a = 11 then 320
    else if a = 50 then 0
    else if a = 51 then 1
    else if a = 52 then 3
    else if a = 53 then 0
    else if a = 200 then 0
    else if a = 210 then 4
    else if a = 220 then 1
    else if a = 221 then 2
    else if a = 222 then 0
    else if a = 223 then 1
    else if a = 240 then 0
    else if a = 241 then 4
    else if a = 250 then 4
    else if a = 251 then 4
    else if a = 260 then 3
    else if a = 261 then 0
    else if a = 262 then 2
    else if a = 263 then 3
    else if a = 264 then 2
    else if a = 265 then 2
    else if a = 266 then 2
    else if a = 267 then 2
    else if a = 280 then 0
    else if a = 281 then 0
    else if a = 282 then 0
    else if a = 283 then 1
    else 0
  let xPrep : Data 21 :=
    ((({ regs := fun _ ↦ 0, mem := mem0 } : Data 21).set BpmPrepReg.patBase 50).set
      BpmPrepReg.patLen 4).set BpmPrepReg.prepBase 100
  have htotU : G.totalULen = 4 := by rw [G.totalULen_eq]; decide
  have htotV : G.totalVLen = 8 := by rw [G.totalVLen_eq]; decide
  have hfit400 : Fits 16 400 := by unfold Fits; norm_num
  refine ⟨16, 0, g, xPrep, by simp +decide [xPrep, P], by simp +decide [xPrep, g],
    hfit400.of_le (by simp +decide [xPrep, P]), ?_, Or.inl (by simp +decide [xPrep, P, g]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k < 4 := hk
    change mem0 (50 + k) = P[k]'hk'
    interval_cases k <;> rfl
  · refine ⟨fun a ha ↦ ?_, Or.inl (by decide), Or.inl (by decide), Or.inl (by decide),
      hfit400.of_le (by decide), hfit400.of_le (by decide), hfit400.of_le (by decide),
      hfit400.of_le (by decide), hfit400.of_le (by decide), hfit400.of_le (by decide),
      hfit400.of_le (by decide), hfit400.of_le (by decide), hfit400.of_le (by decide),
      hfit400.of_le (by decide), hfit400.of_le (by decide), hfit400.of_le (by decide)⟩
    simp only [htotU, htotV, g, P, G, List.length_cons, List.length_nil] at ha ⊢
    omega
  · rw [bpmConfigRep_iff]; simp +decide [xPrep, mem0, g, G]
  · refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · have hu0 : u = 0 := by simp only [G, List.length_cons, List.length_nil] at hu; omega
      subst hu0
      refine ⟨rfl, by rw [htotU]; simp +decide [xPrep, mem0, g, G],
        fun ⟨k, hk⟩ ↦ ?_⟩
      have hk' : k < 4 := hk
      change mem0 (220 + 0 + k) = ([1, 2, 0, 1] : List ℕ)[k]'hk'
      interval_cases k <;> rfl
    · have hv' : v < 2 := hv
      interval_cases v
      · refine ⟨rfl, by rw [htotV]; simp +decide [xPrep, mem0, g, G],
          fun ⟨k, hk⟩ ↦ ?_⟩
        have hk' : k < 4 := hk
        change mem0 (260 + 0 + k) = ([3, 0, 2, 3] : List ℕ)[k]'hk'
        interval_cases k <;> rfl
      · refine ⟨rfl, by rw [htotV]; simp +decide [xPrep, mem0, g, G],
          fun ⟨k, hk⟩ ↦ ?_⟩
        have hk' : k < 4 := hk
        change mem0 (260 + 4 + k) = ([2, 2, 2, 2] : List ℕ)[k]'hk'
        interval_cases k <;> rfl
    · have he' : e < 2 := he
      interval_cases e <;> exact ⟨rfl, rfl⟩
  · intro u hu
    have hu0 : u = 0 := by simp only [G, List.length_cons, List.length_nil] at hu; omega
    subst hu0; rfl
  · intro v hv
    have hv' : v < 2 := hv
    interval_cases v <;> rfl
  · intro a ha
    simp only [htotU, htotV, g, P, G, List.length_cons, List.length_nil] at ha ⊢
    omega

end Papers.arxiv_2411_03784
