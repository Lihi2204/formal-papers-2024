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
public import Papers.arxiv_2411_03784.WordRAM.LinearPrefSuf

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Word-RAM Bipartite Pattern Matching: Memory Layouts and `O(m)` Pattern Preprocessing

This module defines the Word-RAM memory layouts for Theorem 2 (`\label{the:bpm}`,
`main.tex:210-212`) of Solon P. Pissis, *Optimal prefix-suffix queries with applications*
(`arXiv:2411.03784`, Section 3), together with the `O(|P|)`-time pattern preprocessing routine
`bpmPreprocessCode` building the KMP tables of `P` and `P^R` and the `LinearPrefSufRep` data
structure of `P`.

## Main definitions

* `Papers.arxiv_2411_03784.BpmPatternRep`: memory layout of the preprocessed pattern `P`
  (`P`, `P^R`, KMP failure tables of `P` and `P^R`, and `LinearPrefSufRep` on `P`).
* `Papers.arxiv_2411_03784.BipartiteGraphLayout`, `BipartiteGraphRep`, `BpmConfigRep`,
  `BpmQueryValid`, `BpmOutputHolds`: Word-RAM layout and output specification for `G(U, V, E)`.
* `Papers.arxiv_2411_03784.bpmEdgeRecord`, `bpmExpectedRecords`: exact record specification.
* `Papers.arxiv_2411_03784.bpmPreprocessCode`: `O(m)`-time pattern preprocessing.

## Main results

* `Papers.arxiv_2411_03784.bpmPreprocessCode_exec`: constructs `BpmPatternRep` in
  `≤ 250 * |P| + 120` instructions using `7 * |P| + 4` words.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.KMP

/-! ## Memory representations for preprocessed pattern and bipartite graph -/

/-- Memory representation of the preprocessed pattern `P` in `[prepBase, prepBase + 7 * |P| + 4)`:
* `mem[prepBase] = |P|`,
* when `0 < |P|`, stores `P`, `P^R`, `computePrefix P`, `computePrefix P^R`, and
  `LinearPrefSufRep (prepBase + 2 + 4 * |P|) P`. -/
@[expose] def BpmPatternRep (prepBase : ℕ) (P : List ℕ) (mem : ℕ → ℕ) : Prop :=
  mem prepBase = P.length ∧
  (0 < P.length →
    Block.HoldsList (prepBase + 2) P mem ∧
    Block.HoldsList (prepBase + 2 + P.length) P.reverse mem ∧
    Block.HoldsList (prepBase + 2 + 2 * P.length) (computePrefix P.toArray).toList mem ∧
    Block.HoldsList (prepBase + 2 + 3 * P.length) (computePrefix P.reverse.toArray).toList mem ∧
    LinearPrefSufRep (prepBase + 2 + 4 * P.length) P mem)

/-- Memory base addresses for a bipartite graph query instance. -/
@[ext]
structure BipartiteGraphLayout where
  /-- Base address of preprocessed pattern `BpmPatternRep`. -/
  prepBase : ℕ
  /-- Base address of `U`-label offsets into `uCharBase`. -/
  uOffBase : ℕ
  /-- Base address of `U`-label lengths. -/
  uLenBase : ℕ
  /-- Base address of concatenated `U`-label characters. -/
  uCharBase : ℕ
  /-- Base address of `V`-label offsets into `vCharBase`. -/
  vOffBase : ℕ
  /-- Base address of `V`-label lengths. -/
  vLenBase : ℕ
  /-- Base address of concatenated `V`-label characters. -/
  vCharBase : ℕ
  /-- Base address of flat edge array `(u₀, v₀, u₁, v₁, ...)`. -/
  edgeBase : ℕ
  /-- Base address of `0`-initialized `U` lazy-cache scratch `[aCacheBase, aCacheBase + |U|)`. -/
  aCacheBase : ℕ
  /-- Base address of `0`-initialized `V` lazy-cache scratch `[bCacheBase, bCacheBase + |V|)`. -/
  bCacheBase : ℕ
  /-- Base address of output buffer `[outBase, outBase + 6 * |E|)`. -/
  outBase : ℕ

/-- Read-only Word-RAM representation of `G(U, V, E)` at layout `g`. -/
@[expose] def BipartiteGraphRep (g : BipartiteGraphLayout) (G : BipartiteLabeledGraph ℕ)
    (mem : ℕ → ℕ) : Prop :=
  (∀ (u : ℕ) (hu : u < G.uLabels.length),
    mem (g.uLenBase + u) = (G.uLabels[u]'hu).length ∧
    mem (g.uOffBase + u) + (G.uLabels[u]'hu).length ≤ G.totalULen ∧
    Block.HoldsList (g.uCharBase + mem (g.uOffBase + u)) (G.uLabels[u]'hu) mem) ∧
  (∀ (v : ℕ) (hv : v < G.vLabels.length),
    mem (g.vLenBase + v) = (G.vLabels[v]'hv).length ∧
    mem (g.vOffBase + v) + (G.vLabels[v]'hv).length ≤ G.totalVLen ∧
    Block.HoldsList (g.vCharBase + mem (g.vOffBase + v)) (G.vLabels[v]'hv) mem) ∧
  (∀ (e : ℕ) (he : e < G.edges.length),
    mem (g.edgeBase + 2 * e) = (G.edges[e]'he).1 ∧
    mem (g.edgeBase + 2 * e + 1) = (G.edges[e]'he).2)

/-- 12-word configuration header at `[cfgBase, cfgBase + 12)` storing all addresses of `g` and
`|E|`. -/
@[expose] def BpmConfigRep (cfgBase : ℕ) (g : BipartiteGraphLayout) (G : BipartiteLabeledGraph ℕ)
    (mem : ℕ → ℕ) : Prop :=
  mem (cfgBase + 0) = g.prepBase ∧
  mem (cfgBase + 1) = g.uOffBase ∧
  mem (cfgBase + 2) = g.uLenBase ∧
  mem (cfgBase + 3) = g.uCharBase ∧
  mem (cfgBase + 4) = g.vOffBase ∧
  mem (cfgBase + 5) = g.vLenBase ∧
  mem (cfgBase + 6) = g.vCharBase ∧
  mem (cfgBase + 7) = g.edgeBase ∧
  mem (cfgBase + 8) = G.edges.length ∧
  mem (cfgBase + 9) = g.aCacheBase ∧
  mem (cfgBase + 10) = g.bCacheBase ∧
  mem (cfgBase + 11) = g.outBase

/-- Exact record emitted for an edge `e = (u, v)` when it has a spanning occurrence of `P`:
`(u, v, a, bpmEdgeCompact P a b)` where `a = longestSuffixMatch P uLbl`. -/
@[expose] def bpmEdgeRecord (P : List ℕ) (G : BipartiteLabeledGraph ℕ) (e : ℕ × ℕ) :
    Option (ℕ × ℕ × ℕ × CompactAP) :=
  let uLbl := G.uLabels.getD e.1 []
  let vLbl := G.vLabels.getD e.2 []
  let a := longestSuffixMatch P uLbl
  let b := longestPrefixMatch P vLbl
  let ap := bpmEdgeCompact P a b
  if 0 < ap.count then some (e.1, e.2, a, ap) else none

/-- Ordered list of all matching edges of `G` with their `O(1)`-size occurrence encodings. -/
@[expose] def bpmExpectedRecords (P : List ℕ) (G : BipartiteLabeledGraph ℕ) :
    List (ℕ × ℕ × ℕ × CompactAP) :=
  G.edges.filterMap (bpmEdgeRecord P G)

/-- Characterization of `BpmConfigRep` by its 12 memory slots. -/
theorem bpmConfigRep_iff (cfgBase : ℕ) (g : BipartiteGraphLayout) (G : BipartiteLabeledGraph ℕ)
    (mem : ℕ → ℕ) :
    BpmConfigRep cfgBase g G mem ↔
      mem (cfgBase + 0) = g.prepBase ∧ mem (cfgBase + 1) = g.uOffBase ∧
      mem (cfgBase + 2) = g.uLenBase ∧ mem (cfgBase + 3) = g.uCharBase ∧
      mem (cfgBase + 4) = g.vOffBase ∧ mem (cfgBase + 5) = g.vLenBase ∧
      mem (cfgBase + 6) = g.vCharBase ∧ mem (cfgBase + 7) = g.edgeBase ∧
      mem (cfgBase + 8) = G.edges.length ∧ mem (cfgBase + 9) = g.aCacheBase ∧
      mem (cfgBase + 10) = g.bCacheBase ∧ mem (cfgBase + 11) = g.outBase := Iff.rfl

/-- Evaluation of `bpmEdgeRecord` on an edge `(u, v)`. -/
theorem bpmEdgeRecord_eq (P : List ℕ) (G : BipartiteLabeledGraph ℕ) (e : ℕ × ℕ) :
    bpmEdgeRecord P G e =
      if 0 < (bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD e.1 []))
          (longestPrefixMatch P (G.vLabels.getD e.2 []))).count then
        some (e.1, e.2, longestSuffixMatch P (G.uLabels.getD e.1 []),
          bpmEdgeCompact P (longestSuffixMatch P (G.uLabels.getD e.1 []))
            (longestPrefixMatch P (G.vLabels.getD e.2 [])))
      else none := rfl

/-- Expansion of `bpmExpectedRecords` as `G.edges.filterMap (bpmEdgeRecord P G)`. -/
theorem bpmExpectedRecords_eq (P : List ℕ) (G : BipartiteLabeledGraph ℕ) :
    bpmExpectedRecords P G = G.edges.filterMap (bpmEdgeRecord P G) := rfl

/-- Membership characterization for `bpmExpectedRecords P G`. -/
theorem mem_bpmExpectedRecords_iff (P : List ℕ) (G : BipartiteLabeledGraph ℕ)
    (r : ℕ × ℕ × ℕ × CompactAP) :
    r ∈ bpmExpectedRecords P G ↔
      ∃ e ∈ G.edges,
        let a := longestSuffixMatch P (G.uLabels.getD e.1 [])
        let b := longestPrefixMatch P (G.vLabels.getD e.2 [])
        let ap := bpmEdgeCompact P a b
        0 < ap.count ∧ r = (e.1, e.2, a, ap) := by
  rw [bpmExpectedRecords_eq, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hrec⟩
    rw [bpmEdgeRecord_eq] at hrec
    split_ifs at hrec with hpos
    exact ⟨e, he, hpos, (Option.some.inj hrec).symm⟩
  · rintro ⟨e, he, hpos, rfl⟩
    refine ⟨e, he, ?_⟩
    rw [bpmEdgeRecord_eq]
    simp only [hpos, ↓reduceIte]

/-- Disjointness and word-size preconditions for `bpmQueryCode`. -/
structure BpmQueryValid (w cfgBase : ℕ) (g : BipartiteGraphLayout)
    (P : List ℕ) (G : BipartiteLabeledGraph ℕ) : Prop where
  /-- Read-only regions (config, pattern, graph) are disjoint from writable regions
  (`aCache`, `bCache`, `out`). -/
  ro_disj_a : ∀ a,
    (cfgBase ≤ a ∧ a < cfgBase + 12) ∨
    (g.prepBase ≤ a ∧ a < g.prepBase + 7 * P.length + 4) ∨
    (g.uOffBase ≤ a ∧ a < g.uOffBase + G.uLabels.length) ∨
    (g.uLenBase ≤ a ∧ a < g.uLenBase + G.uLabels.length) ∨
    (g.uCharBase ≤ a ∧ a < g.uCharBase + G.totalULen) ∨
    (g.vOffBase ≤ a ∧ a < g.vOffBase + G.vLabels.length) ∨
    (g.vLenBase ≤ a ∧ a < g.vLenBase + G.vLabels.length) ∨
    (g.vCharBase ≤ a ∧ a < g.vCharBase + G.totalVLen) ∨
    (g.edgeBase ≤ a ∧ a < g.edgeBase + 2 * G.edges.length) →
    (a < g.aCacheBase ∨ g.aCacheBase + G.uLabels.length ≤ a) ∧
    (a < g.bCacheBase ∨ g.bCacheBase + G.vLabels.length ≤ a) ∧
    (a < g.outBase ∨ g.outBase + 6 * G.edges.length ≤ a)
  /-- `aCache` and `bCache` are disjoint. -/
  a_disj_b : g.aCacheBase + G.uLabels.length ≤ g.bCacheBase ∨
             g.bCacheBase + G.vLabels.length ≤ g.aCacheBase
  /-- `aCache` and `out` are disjoint. -/
  a_disj_out : g.aCacheBase + G.uLabels.length ≤ g.outBase ∨
               g.outBase + 6 * G.edges.length ≤ g.aCacheBase
  /-- `bCache` and `out` are disjoint. -/
  b_disj_out : g.bCacheBase + G.vLabels.length ≤ g.outBase ∨
               g.outBase + 6 * G.edges.length ≤ g.bCacheBase
  /-- Configuration addresses fit in a `w`-bit word. -/
  fit_cfg : Fits w (cfgBase + 12)
  /-- Preprocessed pattern addresses fit in a `w`-bit word. -/
  fit_prep : Fits w (g.prepBase + 7 * P.length + 4)
  /-- `U`-offset addresses fit in a `w`-bit word. -/
  fit_uOff : Fits w (g.uOffBase + G.uLabels.length)
  /-- `U`-length addresses fit in a `w`-bit word. -/
  fit_uLen : Fits w (g.uLenBase + G.uLabels.length)
  /-- `U`-character addresses fit in a `w`-bit word. -/
  fit_uChar : Fits w (g.uCharBase + G.totalULen)
  /-- `V`-offset addresses fit in a `w`-bit word. -/
  fit_vOff : Fits w (g.vOffBase + G.vLabels.length)
  /-- `V`-length addresses fit in a `w`-bit word. -/
  fit_vLen : Fits w (g.vLenBase + G.vLabels.length)
  /-- `V`-character addresses fit in a `w`-bit word. -/
  fit_vChar : Fits w (g.vCharBase + G.totalVLen)
  /-- Edge array addresses fit in a `w`-bit word. -/
  fit_edge : Fits w (g.edgeBase + 2 * G.edges.length)
  /-- `aCache` addresses fit in a `w`-bit word. -/
  fit_aCache : Fits w (g.aCacheBase + G.uLabels.length)
  /-- `bCache` addresses fit in a `w`-bit word. -/
  fit_bCache : Fits w (g.bCacheBase + G.vLabels.length)
  /-- Output buffer addresses fit in a `w`-bit word. -/
  fit_out : Fits w (g.outBase + 6 * G.edges.length)

/-- Word-RAM output buffer matches a list of 6-word records `(u, v, a, start, step, count)`. -/
@[expose] def BpmOutputHolds (outBase : ℕ) (recs : List (ℕ × ℕ × ℕ × CompactAP))
    (mem : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (hk : k < recs.length),
    let r := recs[k]'hk
    mem (outBase + 6 * k) = r.1 ∧
    mem (outBase + 6 * k + 1) = r.2.1 ∧
    mem (outBase + 6 * k + 2) = r.2.2.1 ∧
    mem (outBase + 6 * k + 3) = r.2.2.2.start ∧
    mem (outBase + 6 * k + 4) = r.2.2.2.step ∧
    mem (outBase + 6 * k + 5) = r.2.2.2.count

/-! ## Private helper: relocatable array copy (`copyArrayCode`) -/

namespace CopyReg
private abbrev srcBase : Fin 7 := 0
private abbrev dstBase : Fin 7 := 1
private abbrev len : Fin 7 := 2
private abbrev idx : Fin 7 := 3
private abbrev one : Fin 7 := 4
private abbrev t0 : Fin 7 := 5
private abbrev ch : Fin 7 := 6
end CopyReg

private def copyArrayBody : Code .standard 7 :=
  open CopyReg in
  ram[
    t0 ← srcBase + idx;
    ch ← *t0;
    t0 ← dstBase + idx;
    *t0 ← ch;
    idx ← idx + one
  ]

private def copyArrayCode : Code .standard 7 :=
  open CopyReg in
  .seq (ram[ idx ← #0; one ← #1 ]) (.loop (.lt idx len) copyArrayBody)

private theorem copyArrayCode_exec {w : ℕ} (s : List ℕ) (x : Data 7)
    (hlen : x.regs CopyReg.len = s.length)
    (hf_src : Fits w (x.regs CopyReg.srcBase + s.length))
    (hf_dst : Fits w (x.regs CopyReg.dstBase + s.length))
    (hf1 : Fits w 1)
    (hs : Block.HoldsList (x.regs CopyReg.srcBase) s x.mem)
    (hdisj : x.regs CopyReg.srcBase + s.length ≤ x.regs CopyReg.dstBase ∨
             x.regs CopyReg.dstBase + s.length ≤ x.regs CopyReg.srcBase) :
    ∃ y, ExecWithin w copyArrayCode x y (7 * s.length + 4) ∧
      Block.HoldsList (x.regs CopyReg.dstBase) s y.mem ∧
      (∀ a, a < x.regs CopyReg.dstBase ∨ x.regs CopyReg.dstBase + s.length ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 7, r.val < 3 → y.regs r = x.regs r := by
  set sb := x.regs CopyReg.srcBase
  set db := x.regs CopyReg.dstBase
  have hf0 : Fits w 0 := hf1.of_le (by omega)
  let I (z : Data 7) : Prop :=
    z.regs CopyReg.srcBase = sb ∧ z.regs CopyReg.dstBase = db ∧
    z.regs CopyReg.len = s.length ∧ z.regs CopyReg.one = 1 ∧
    z.regs CopyReg.idx ≤ s.length ∧
    (∀ (j : ℕ) (hj : j < s.length), j < z.regs CopyReg.idx → z.mem (db + j) = s[j]'hj) ∧
    (∀ a, a < db ∨ db + s.length ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 7) : ℕ := 7 * (s.length - z.regs CopyReg.idx)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[ CopyReg.idx ← #0; CopyReg.one ← #1 ])
      x x₀ 2 ∧ I x₀ ∧ x₀.regs CopyReg.idx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    exact ⟨⟨by wram_simp [sb], by wram_simp [db], by wram_simp [hlen], by wram_simp,
      by wram_simp; omega, fun _ _ hj ↦ by wram_simp at hj, fun _ _ ↦ rfl⟩, by wram_simp⟩
  obtain ⟨x₀, hinit_exec, hIx₀, hx₀_i⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt CopyReg.idx CopyReg.len).Holds z →
      ∃ z' T, ExecWithin w copyArrayBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hsb, hdb, hl, h1, hile, hdone, hframe⟩ hc
    have hilt : z.regs CopyReg.idx < s.length := by simpa only [Cond.holds_lt, hl] using hc
    have hread : z.mem (sb + z.regs CopyReg.idx) = s[z.regs CopyReg.idx]'hilt := by
      rw [hframe _ (by omega)]; exact hs.get _ hilt
    have hf_s : Fits w (sb + z.regs CopyReg.idx) := hf_src.of_le (by omega)
    have hf_d : Fits w (db + z.regs CopyReg.idx) := hf_dst.of_le (by omega)
    have hf_i1 : Fits w (z.regs CopyReg.idx + 1) := hf_src.of_le (by omega)
    have hb : ∃ z', ExecWithin w copyArrayBody z z' 5 ∧ I z' ∧
        z'.regs CopyReg.idx = z.regs CopyReg.idx + 1 := by
      refine WP.exists_execWithin ?_
      unfold copyArrayBody
      wram_exec [hsb, hdb, hl, h1, hread, hf_s, hf_d, hf_i1]
      refine ⟨⟨by wram_simp [hsb], by wram_simp [hdb], by wram_simp [hl], by wram_simp [h1],
        by wram_simp; omega, fun j hj hlt ↦ ?_, fun a ha ↦ ?_⟩, by wram_simp⟩
      · wram_simp at hlt
        by_cases hjeq : j = z.regs CopyReg.idx
        · subst hjeq; wram_simp [hread]
        · wram_simp [Function.update_of_ne (by omega : db + j ≠ db + z.regs CopyReg.idx)]
          exact hdone j hj (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠ db + z.regs CopyReg.idx)]
        exact hframe a ha
    obtain ⟨z', hbe, hIz', hz'i⟩ := hb
    exact ⟨z', 5, hbe, hIz', by dsimp only [Φ]; rw [hz'i]; omega⟩
  obtain ⟨y, hloop_exec, ⟨hsb, hdb, hl, _, hile, hdone, hframe⟩, hc⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hieq : y.regs CopyReg.idx = s.length := by
    simp only [Cond.holds_lt, hl, not_lt] at hc; omega
  have hΦ0 : Φ x₀ = 7 * s.length := by dsimp only [Φ]; rw [hx₀_i]; omega
  refine ⟨y, (hinit_exec.seq hloop_exec).mono (by omega), ?_, hframe, fun r hr ↦ ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k < s.length := hk
    change y.mem (db + k) = s[k]'hk'
    exact hdone k hk' (by omega)
  · fin_cases r <;>
      (dsimp only at hr ⊢; first | omega | exact hsb | exact hdb | exact hl.trans hlen.symm)

/-! ## `O(m)`-time pattern preprocessing (`bpmPreprocessCode`) -/

namespace BpmPrepReg

/-- Input: pattern `P` base address. -/
abbrev patBase : Fin 21 := 0
/-- Input: pattern length `m = |P|`. -/
abbrev patLen : Fin 21 := 1
/-- Input: output preprocessing base address `prepBase`. -/
abbrev prepBase : Fin 21 := 2
private abbrev w0 : Fin 21 := 3
private abbrev w1 : Fin 21 := 4
private abbrev w2 : Fin 21 := 5
private abbrev w3 : Fin 21 := 6
private abbrev w4 : Fin 21 := 7
private abbrev w5 : Fin 21 := 8
private abbrev w6 : Fin 21 := 9
private abbrev w7 : Fin 21 := 10
private abbrev w8 : Fin 21 := 11
private abbrev w9 : Fin 21 := 12
private abbrev w10 : Fin 21 := 13
private abbrev w11 : Fin 21 := 14
private abbrev w12 : Fin 21 := 15
private abbrev w13 : Fin 21 := 16
private abbrev w14 : Fin 21 := 17
private abbrev w15 : Fin 21 := 18
private abbrev w16 : Fin 21 := 19
private abbrev w17 : Fin 21 := 20

end BpmPrepReg

private def prepShiftMap {k : ℕ} (hk : k + 3 ≤ 21) (r : Fin k) : Fin 21 :=
  ⟨r.val + 3, by omega⟩

private theorem prepShiftMap_inj {k : ℕ} (hk : k + 3 ≤ 21) :
    (prepShiftMap hk).Injective := by
  intro a b h
  have : a.val + 3 = b.val + 3 := congrArg Fin.val h
  exact Fin.ext (by omega)

private theorem prepShiftMap_ne_low {k : ℕ} (hk : k + 3 ≤ 21) (r : Fin 21) (hr : r.val < 3)
    (j : Fin k) : prepShiftMap hk j ≠ r := by
  intro h
  have := congrArg Fin.val h
  dsimp only [prepShiftMap] at this
  omega

private def prepCopyMap : Fin 7 → Fin 21 := prepShiftMap (by omega)
private def prepRevMap : Fin 8 → Fin 21 := prepShiftMap (by omega)
private def prepKmpMap : Fin 12 → Fin 21 := prepShiftMap (by omega)
private def prepLinMap : Fin 18 → Fin 21 := prepShiftMap (by omega)

private def bpmPrepCopyRevCode : Code .standard 21 :=
  open BpmPrepReg in
  .seq (ram[ w0 ← patBase; w3 ← #2; w1 ← prepBase + w3; w2 ← patLen ])
    (.seq (copyArrayCode.rename prepCopyMap)
      (.seq (ram[ w0 ← w1; w1 ← w0 + patLen; w2 ← patLen ])
        (reverseCopyCode.rename prepRevMap)))

private def bpmPrepKmpFwdCode : Code .standard 21 :=
  open BpmPrepReg in
  .seq (ram[ w3 ← #2; w0 ← prepBase + w3; w1 ← patLen; w2 ← w0 + patLen; w2 ← w2 + patLen ])
    (kmpPrefixCode.rename prepKmpMap)

private def bpmPrepKmpRevCode : Code .standard 21 :=
  open BpmPrepReg in
  .seq (ram[ w0 ← w0 + patLen; w2 ← w2 + patLen ])
    (kmpPrefixCode.rename prepKmpMap)

private def bpmPrepKmpBothCode : Code .standard 21 :=
  .seq bpmPrepKmpFwdCode bpmPrepKmpRevCode

private def bpmPrepLinCode : Code .standard 21 :=
  open BpmPrepReg in
  .seq (ram[ w3 ← #2; w0 ← prepBase + w3; w1 ← patLen; w2 ← w2 + patLen ])
    (linearPrefSufBuildCode.rename prepLinMap)

/-- Pattern preprocessing for bipartite pattern matching (`main.tex:201-203`): builds
`BpmPatternRep prepBase P` in `[prepBase, prepBase + 7 * |P| + 4)` in `O(|P|)` time. -/
def bpmPreprocessCode : Code .standard 21 :=
  open BpmPrepReg in
  .seq (ram[ *prepBase ← patLen; w0 ← #0 ])
    (.branch (.lt w0 patLen)
      (.seq bpmPrepCopyRevCode (.seq bpmPrepKmpBothCode bpmPrepLinCode))
      (ram[ w0 ← #0 ]))

private theorem bpmPrepCopyRevCode_exec {w : ℕ} (P : List ℕ) (x₁ : Data 21)
    (hmpos : 0 < P.length)
    (hx₁_m : x₁.regs BpmPrepReg.patLen = P.length)
    (hf_pat : Fits w (x₁.regs BpmPrepReg.patBase + P.length))
    (hf_prep : Fits w (x₁.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hP : Block.HoldsList (x₁.regs BpmPrepReg.patBase) P x₁.mem)
    (hdisj : x₁.regs BpmPrepReg.patBase + P.length ≤ x₁.regs BpmPrepReg.prepBase ∨
             x₁.regs BpmPrepReg.prepBase + 7 * P.length + 4 ≤ x₁.regs BpmPrepReg.patBase) :
    let qb := x₁.regs BpmPrepReg.prepBase
    let m := P.length
    ∃ x₅, ExecWithin w bpmPrepCopyRevCode x₁ x₅ (16 * m + 20) ∧
      Block.HoldsList (qb + 2) P x₅.mem ∧
      Block.HoldsList (qb + 2 + m) P.reverse x₅.mem ∧
      (∀ a, a < qb + 2 ∨ qb + 2 + 2 * m ≤ a → x₅.mem a = x₁.mem a) ∧
      x₅.regs BpmPrepReg.patBase = x₁.regs BpmPrepReg.patBase ∧
      x₅.regs BpmPrepReg.patLen = m ∧
      x₅.regs BpmPrepReg.prepBase = qb := by
  set pb := x₁.regs BpmPrepReg.patBase
  set qb := x₁.regs BpmPrepReg.prepBase
  set m := P.length
  have hf1 : Fits w 1 := hf_prep.of_le (by omega)
  have hf2 : Fits w 2 := hf_prep.of_le (by omega)
  have hf_qb2 : Fits w (qb + 2) := hf_prep.of_le (by omega)
  have hf_qb2m : Fits w (qb + 2 + m) := hf_prep.of_le (by omega)
  have hf_qb22m : Fits w (qb + 2 + 2 * m) := hf_prep.of_le (by omega)
  have hs1 : ∃ x₂, ExecWithin (B := .standard) w (ram[
      BpmPrepReg.w0 ← BpmPrepReg.patBase; BpmPrepReg.w3 ← #2;
      BpmPrepReg.w1 ← BpmPrepReg.prepBase + BpmPrepReg.w3;
      BpmPrepReg.w2 ← BpmPrepReg.patLen ]) x₁ x₂ 4 ∧
      x₂.regs BpmPrepReg.patBase = pb ∧ x₂.regs BpmPrepReg.patLen = m ∧
      x₂.regs BpmPrepReg.prepBase = qb ∧ x₂.regs BpmPrepReg.w0 = pb ∧
      x₂.regs BpmPrepReg.w1 = qb + 2 ∧ x₂.regs BpmPrepReg.w2 = m ∧ x₂.mem = x₁.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₁_m, hf2, hf_qb2]
    exact ⟨by wram_simp [pb], by wram_simp [hx₁_m], by wram_simp [qb],
      by wram_simp [pb], by wram_simp [qb], by wram_simp [hx₁_m], rfl⟩
  obtain ⟨x₂, he1, hx₂_pb, hx₂_m, hx₂_qb, hx₂_w0, hx₂_w1, hx₂_w2, hx₂_mem⟩ := hs1
  obtain ⟨x₃, he2, ⟨hx₃_P, hx₃_mfr, hx₃_kfr⟩, hx₃_rfr⟩ :=
    ExecWithin.rename_post (prepShiftMap_inj (k := 7) (by omega))
      (copyArrayCode_exec P (x₂.comap prepCopyMap)
        (by change x₂.regs BpmPrepReg.w2 = m; exact hx₂_w2)
        (by change Fits w (x₂.regs BpmPrepReg.w0 + m); rwa [hx₂_w0])
        (by change Fits w (x₂.regs BpmPrepReg.w1 + m); rwa [hx₂_w1])
        hf1 (by change Block.HoldsList (x₂.regs BpmPrepReg.w0) P x₂.mem; rwa [hx₂_w0, hx₂_mem])
        (by
          change x₂.regs BpmPrepReg.w0 + m ≤ x₂.regs BpmPrepReg.w1 ∨
            x₂.regs BpmPrepReg.w1 + m ≤ x₂.regs BpmPrepReg.w0
          rw [hx₂_w0, hx₂_w1]; omega))
  change Block.HoldsList (x₂.regs BpmPrepReg.w1) P x₃.mem at hx₃_P
  change ∀ a, a < x₂.regs BpmPrepReg.w1 ∨ x₂.regs BpmPrepReg.w1 + m ≤ a →
    x₃.mem a = x₂.mem a at hx₃_mfr
  rw [hx₂_w1] at hx₃_P hx₃_mfr
  have hx₃_pb : x₃.regs BpmPrepReg.patBase = pb :=
    (hx₃_rfr BpmPrepReg.patBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₂_pb
  have hx₃_m : x₃.regs BpmPrepReg.patLen = m :=
    (hx₃_rfr BpmPrepReg.patLen (prepShiftMap_ne_low _ _ (by decide))).trans hx₂_m
  have hx₃_qb : x₃.regs BpmPrepReg.prepBase = qb :=
    (hx₃_rfr BpmPrepReg.prepBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₂_qb
  have hx₃_w1 : x₃.regs BpmPrepReg.w1 = qb + 2 :=
    (show x₃.regs BpmPrepReg.w1 = x₂.regs BpmPrepReg.w1 from
      hx₃_kfr CopyReg.dstBase (by decide)).trans hx₂_w1
  have hs3 : ∃ x₄, ExecWithin (B := .standard) w (ram[
      BpmPrepReg.w0 ← BpmPrepReg.w1;
      BpmPrepReg.w1 ← BpmPrepReg.w0 + BpmPrepReg.patLen;
      BpmPrepReg.w2 ← BpmPrepReg.patLen ]) x₃ x₄ 3 ∧
      x₄.regs BpmPrepReg.patBase = pb ∧ x₄.regs BpmPrepReg.patLen = m ∧
      x₄.regs BpmPrepReg.prepBase = qb ∧ x₄.regs BpmPrepReg.w0 = qb + 2 ∧
      x₄.regs BpmPrepReg.w1 = qb + 2 + m ∧ x₄.regs BpmPrepReg.w2 = m ∧ x₄.mem = x₃.mem := by
    clear he1 he2 hx₃_P hx₃_mfr hx₃_kfr hx₃_rfr hP
    refine WP.exists_execWithin ?_
    wram_exec [hx₃_w1, hx₃_m, hf_qb2m]
    exact ⟨by wram_simp [hx₃_pb], by wram_simp [hx₃_m], by wram_simp [hx₃_qb],
      by wram_simp, by wram_simp, by wram_simp, rfl⟩
  obtain ⟨x₄, he3, hx₄_pb, hx₄_m, hx₄_qb, hx₄_w0, hx₄_w1, hx₄_w2, hx₄_mem⟩ := hs3
  obtain ⟨x₅, he4, ⟨hx₅_PR, hx₅_mfr, _⟩, hx₅_rfr⟩ :=
    ExecWithin.rename_post (prepShiftMap_inj (k := 8) (by omega))
      (reverseCopyCode_exec P (x₄.comap prepRevMap)
        (by change x₄.regs BpmPrepReg.w2 = m; exact hx₄_w2)
        (by change Fits w (x₄.regs BpmPrepReg.w0 + m); rwa [hx₄_w0])
        (by change Fits w (x₄.regs BpmPrepReg.w1 + m); rw [hx₄_w1]; exact hf_qb22m.of_le (by omega))
        hf1 (by change Block.HoldsList (x₄.regs BpmPrepReg.w0) P x₄.mem; rwa [hx₄_w0, hx₄_mem])
        (by
          change x₄.regs BpmPrepReg.w0 + m ≤ x₄.regs BpmPrepReg.w1 ∨
            x₄.regs BpmPrepReg.w1 + m ≤ x₄.regs BpmPrepReg.w0
          rw [hx₄_w0, hx₄_w1]; omega))
  change Block.HoldsList (x₄.regs BpmPrepReg.w1) P.reverse x₅.mem at hx₅_PR
  change ∀ a, a < x₄.regs BpmPrepReg.w1 ∨ x₄.regs BpmPrepReg.w1 + m ≤ a →
    x₅.mem a = x₄.mem a at hx₅_mfr
  rw [hx₄_w1] at hx₅_PR hx₅_mfr
  refine ⟨x₅, (he1.seq (he2.seq (he3.seq he4))).mono (by omega),
    hx₃_P.frame fun a ha1 ha2 ↦ (hx₅_mfr a (by omega)).trans (hx₄_mem ▸ rfl),
    hx₅_PR,
    fun a ha ↦ (hx₅_mfr a (by omega)).trans
      (hx₄_mem ▸ (hx₃_mfr a (by omega)).trans (hx₂_mem ▸ rfl)),
    (hx₅_rfr BpmPrepReg.patBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₄_pb,
    (hx₅_rfr BpmPrepReg.patLen (prepShiftMap_ne_low _ _ (by decide))).trans hx₄_m,
    (hx₅_rfr BpmPrepReg.prepBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₄_qb⟩

private theorem bpmPrepKmpFwdCode_exec {w : ℕ} (P : List ℕ) (x₅ : Data 21)
    (hmpos : 0 < P.length)
    (hx₅_m : x₅.regs BpmPrepReg.patLen = P.length)
    (hf_prep : Fits w (x₅.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hP : Block.HoldsList (x₅.regs BpmPrepReg.prepBase + 2) P x₅.mem) :
    let qb := x₅.regs BpmPrepReg.prepBase
    let m := P.length
    ∃ x₇, ExecWithin w bpmPrepKmpFwdCode x₅ x₇ (36 * m + 15) ∧
      Block.HoldsList (qb + 2 + 2 * m) (computePrefix P.toArray).toList x₇.mem ∧
      (∀ a, a < qb + 2 + 2 * m ∨ qb + 2 + 3 * m ≤ a → x₇.mem a = x₅.mem a) ∧
      x₇.regs BpmPrepReg.patBase = x₅.regs BpmPrepReg.patBase ∧
      x₇.regs BpmPrepReg.patLen = m ∧
      x₇.regs BpmPrepReg.prepBase = qb ∧
      x₇.regs BpmPrepReg.w0 = qb + 2 ∧
      x₇.regs BpmPrepReg.w1 = m ∧
      x₇.regs BpmPrepReg.w2 = qb + 2 + 2 * m := by
  set pb := x₅.regs BpmPrepReg.patBase
  set qb := x₅.regs BpmPrepReg.prepBase
  set m := P.length
  have hf2 : Fits w 2 := hf_prep.of_le (by omega)
  have hf_qb2 : Fits w (qb + 2) := hf_prep.of_le (by omega)
  have hf_qb2m : Fits w (qb + 2 + m) := hf_prep.of_le (by omega)
  have hf_qb2mm : Fits w (qb + 2 + m + m) := hf_prep.of_le (by omega)
  have hf_qb23m : Fits w (qb + 2 + 2 * m + m) := hf_prep.of_le (by omega)
  have hs5 : ∃ x₆, ExecWithin (B := .standard) w (ram[
      BpmPrepReg.w3 ← #2;
      BpmPrepReg.w0 ← BpmPrepReg.prepBase + BpmPrepReg.w3;
      BpmPrepReg.w1 ← BpmPrepReg.patLen;
      BpmPrepReg.w2 ← BpmPrepReg.w0 + BpmPrepReg.patLen;
      BpmPrepReg.w2 ← BpmPrepReg.w2 + BpmPrepReg.patLen ]) x₅ x₆ 5 ∧
      x₆.regs BpmPrepReg.patBase = pb ∧ x₆.regs BpmPrepReg.patLen = m ∧
      x₆.regs BpmPrepReg.prepBase = qb ∧ x₆.regs BpmPrepReg.w0 = qb + 2 ∧
      x₆.regs BpmPrepReg.w1 = m ∧ x₆.regs BpmPrepReg.w2 = qb + 2 + 2 * m ∧
      x₆.mem = x₅.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₅_m, hf2, hf_qb2, hf_qb2m, hf_qb2mm]
    exact ⟨by wram_simp [pb], by wram_simp [hx₅_m], by wram_simp [qb],
      by wram_simp [qb], by wram_simp [hx₅_m], by wram_simp [qb]; omega, rfl⟩
  obtain ⟨x₆, he5, hx₆_pb, hx₆_m, hx₆_qb, hx₆_w0, hx₆_w1, hx₆_w2, hx₆_mem⟩ := hs5
  obtain ⟨x₇, he6, ⟨hx₇_piP, hx₇_mfr, hx₇_kfr⟩, hx₇_rfr⟩ :=
    ExecWithin.rename_post (prepShiftMap_inj (k := 12) (by omega))
      (kmpPrefixCode_exec P hmpos (x₆.comap prepKmpMap)
        (by change x₆.regs BpmPrepReg.w1 = m; exact hx₆_w1)
        (by change Fits w (x₆.regs BpmPrepReg.w0 + m); rwa [hx₆_w0])
        (by change Fits w (x₆.regs BpmPrepReg.w2 + m); rwa [hx₆_w2])
        (by change Block.HoldsList (x₆.regs BpmPrepReg.w0) P x₆.mem; rwa [hx₆_w0, hx₆_mem])
        (by
          change x₆.regs BpmPrepReg.w0 + m ≤ x₆.regs BpmPrepReg.w2 ∨
            x₆.regs BpmPrepReg.w2 + m ≤ x₆.regs BpmPrepReg.w0
          rw [hx₆_w0, hx₆_w2]; omega))
  change Block.HoldsList (x₆.regs BpmPrepReg.w2) _ x₇.mem at hx₇_piP
  change ∀ a, a < x₆.regs BpmPrepReg.w2 ∨ x₆.regs BpmPrepReg.w2 + m ≤ a →
    x₇.mem a = x₆.mem a at hx₇_mfr
  rw [hx₆_w2] at hx₇_piP hx₇_mfr
  refine ⟨x₇, (he5.seq he6).mono (by omega), hx₇_piP,
    fun a ha ↦ (hx₇_mfr a (by omega)).trans (hx₆_mem ▸ rfl),
    (hx₇_rfr BpmPrepReg.patBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₆_pb,
    (hx₇_rfr BpmPrepReg.patLen (prepShiftMap_ne_low _ _ (by decide))).trans hx₆_m,
    (hx₇_rfr BpmPrepReg.prepBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₆_qb,
    (show x₇.regs BpmPrepReg.w0 = x₆.regs BpmPrepReg.w0 from
      hx₇_kfr KmpReg.patBase (by decide)).trans hx₆_w0,
    (show x₇.regs BpmPrepReg.w1 = x₆.regs BpmPrepReg.w1 from
      hx₇_kfr KmpReg.patLen (by decide)).trans hx₆_w1,
    (show x₇.regs BpmPrepReg.w2 = x₆.regs BpmPrepReg.w2 from
      hx₇_kfr KmpReg.piBase (by decide)).trans hx₆_w2⟩

private theorem bpmPrepKmpRevCode_exec {w : ℕ} (P : List ℕ) (x₇ : Data 21)
    (hmpos : 0 < P.length)
    (hx₇_m : x₇.regs BpmPrepReg.patLen = P.length)
    (hx₇_w0 : x₇.regs BpmPrepReg.w0 = x₇.regs BpmPrepReg.prepBase + 2)
    (hx₇_w1 : x₇.regs BpmPrepReg.w1 = P.length)
    (hx₇_w2 : x₇.regs BpmPrepReg.w2 = x₇.regs BpmPrepReg.prepBase + 2 + 2 * P.length)
    (hf_prep : Fits w (x₇.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hPR : Block.HoldsList (x₇.regs BpmPrepReg.prepBase + 2 + P.length) P.reverse x₇.mem) :
    let qb := x₇.regs BpmPrepReg.prepBase
    let m := P.length
    ∃ x₉, ExecWithin w bpmPrepKmpRevCode x₇ x₉ (36 * m + 15) ∧
      Block.HoldsList (qb + 2 + 3 * m) (computePrefix P.reverse.toArray).toList x₉.mem ∧
      (∀ a, a < qb + 2 + 3 * m ∨ qb + 2 + 4 * m ≤ a → x₉.mem a = x₇.mem a) ∧
      x₉.regs BpmPrepReg.patBase = x₇.regs BpmPrepReg.patBase ∧
      x₉.regs BpmPrepReg.patLen = m ∧
      x₉.regs BpmPrepReg.prepBase = qb ∧
      x₉.regs BpmPrepReg.w2 = qb + 2 + 3 * m := by
  set pb := x₇.regs BpmPrepReg.patBase
  set qb := x₇.regs BpmPrepReg.prepBase
  set m := P.length
  have hf_qb2m : Fits w (qb + 2 + m) := hf_prep.of_le (by omega)
  have hf_qb22m : Fits w (qb + 2 + m + m) := hf_prep.of_le (by omega)
  have hf_qb23m : Fits w (qb + 2 + 2 * m + m) := hf_prep.of_le (by omega)
  have hf_qb24m : Fits w (qb + 2 + 3 * m + m) := hf_prep.of_le (by omega)
  have hs7 : ∃ x₈, ExecWithin (B := .standard) w (ram[
      BpmPrepReg.w0 ← BpmPrepReg.w0 + BpmPrepReg.patLen;
      BpmPrepReg.w2 ← BpmPrepReg.w2 + BpmPrepReg.patLen ]) x₇ x₈ 2 ∧
      x₈.regs BpmPrepReg.patBase = pb ∧ x₈.regs BpmPrepReg.patLen = m ∧
      x₈.regs BpmPrepReg.prepBase = qb ∧ x₈.regs BpmPrepReg.w0 = qb + 2 + m ∧
      x₈.regs BpmPrepReg.w1 = m ∧ x₈.regs BpmPrepReg.w2 = qb + 2 + 3 * m ∧
      x₈.mem = x₇.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₇_w0, hx₇_w2, hx₇_m, hf_qb2m, hf_qb23m]
    exact ⟨by wram_simp [pb], by wram_simp [hx₇_m], by wram_simp [qb],
      by wram_simp, by wram_simp [hx₇_w1], by wram_simp; omega, rfl⟩
  obtain ⟨x₈, he7, hx₈_pb, hx₈_m, hx₈_qb, hx₈_w0, hx₈_w1, hx₈_w2, hx₈_mem⟩ := hs7
  have hrev_len : P.reverse.length = m := List.length_reverse
  obtain ⟨x₉, he8, ⟨hx₉_piPR, hx₉_mfr, hx₉_kfr⟩, hx₉_rfr⟩ :=
    ExecWithin.rename_post (prepShiftMap_inj (k := 12) (by omega))
      (kmpPrefixCode_exec P.reverse (by omega) (x₈.comap prepKmpMap)
        (by change x₈.regs BpmPrepReg.w1 = P.reverse.length; rw [hrev_len]; exact hx₈_w1)
        (by
          change Fits w (x₈.regs BpmPrepReg.w0 + P.reverse.length)
          rw [hx₈_w0, hrev_len]; exact hf_qb22m)
        (by
          change Fits w (x₈.regs BpmPrepReg.w2 + P.reverse.length)
          rw [hx₈_w2, hrev_len]; exact hf_qb24m)
        (by change Block.HoldsList (x₈.regs BpmPrepReg.w0) P.reverse x₈.mem; rwa [hx₈_w0, hx₈_mem])
        (by
          change x₈.regs BpmPrepReg.w0 + P.reverse.length ≤ x₈.regs BpmPrepReg.w2 ∨
            x₈.regs BpmPrepReg.w2 + P.reverse.length ≤ x₈.regs BpmPrepReg.w0
          rw [hx₈_w0, hx₈_w2, hrev_len]; omega))
  change Block.HoldsList (x₈.regs BpmPrepReg.w2) _ x₉.mem at hx₉_piPR
  change ∀ a, a < x₈.regs BpmPrepReg.w2 ∨ x₈.regs BpmPrepReg.w2 + P.reverse.length ≤ a →
    x₉.mem a = x₈.mem a at hx₉_mfr
  rw [hx₈_w2] at hx₉_piPR hx₉_mfr
  rw [hrev_len] at hx₉_mfr
  refine ⟨x₉, (he7.seq he8).mono (by omega), hx₉_piPR,
    fun a ha ↦ (hx₉_mfr a (by omega)).trans (hx₈_mem ▸ rfl),
    (hx₉_rfr BpmPrepReg.patBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₈_pb,
    (hx₉_rfr BpmPrepReg.patLen (prepShiftMap_ne_low _ _ (by decide))).trans hx₈_m,
    (hx₉_rfr BpmPrepReg.prepBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₈_qb,
    (show x₉.regs BpmPrepReg.w2 = x₈.regs BpmPrepReg.w2 from
      hx₉_kfr KmpReg.piBase (by decide)).trans hx₈_w2⟩

private theorem bpmPrepKmpBothCode_exec {w : ℕ} (P : List ℕ) (x₅ : Data 21)
    (hmpos : 0 < P.length)
    (hx₅_m : x₅.regs BpmPrepReg.patLen = P.length)
    (hf_prep : Fits w (x₅.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hP : Block.HoldsList (x₅.regs BpmPrepReg.prepBase + 2) P x₅.mem)
    (hPR : Block.HoldsList (x₅.regs BpmPrepReg.prepBase + 2 + P.length) P.reverse x₅.mem) :
    let qb := x₅.regs BpmPrepReg.prepBase
    let m := P.length
    ∃ x₉, ExecWithin w bpmPrepKmpBothCode x₅ x₉ (72 * m + 30) ∧
      Block.HoldsList (qb + 2 + 2 * m) (computePrefix P.toArray).toList x₉.mem ∧
      Block.HoldsList (qb + 2 + 3 * m) (computePrefix P.reverse.toArray).toList x₉.mem ∧
      (∀ a, a < qb + 2 + 2 * m ∨ qb + 2 + 4 * m ≤ a → x₉.mem a = x₅.mem a) ∧
      x₉.regs BpmPrepReg.patBase = x₅.regs BpmPrepReg.patBase ∧
      x₉.regs BpmPrepReg.patLen = m ∧
      x₉.regs BpmPrepReg.prepBase = qb ∧
      x₉.regs BpmPrepReg.w2 = qb + 2 + 3 * m := by
  obtain ⟨x₇, heA, hx₇_piP, hx₇_mfr, hx₇_pb, hx₇_m, hx₇_qb, hx₇_w0, hx₇_w1, hx₇_w2⟩ :=
    bpmPrepKmpFwdCode_exec P x₅ hmpos hx₅_m hf_prep hP
  have hPR_x₇ : Block.HoldsList (x₇.regs BpmPrepReg.prepBase + 2 + P.length) P.reverse x₇.mem := by
    rw [hx₇_qb]
    exact hPR.frame fun a ha1 ha2 ↦ by
      rw [List.length_reverse] at ha2; exact hx₇_mfr a (by omega)
  obtain ⟨x₉, heB, hx₉_piPR, hx₉_mfr, hx₉_pb, hx₉_m, hx₉_qb, hx₉_w2⟩ :=
    bpmPrepKmpRevCode_exec P x₇ hmpos hx₇_m (hx₇_qb.symm ▸ hx₇_w0) hx₇_w1 (hx₇_qb.symm ▸ hx₇_w2)
      (hx₇_qb.symm ▸ hf_prep) hPR_x₇
  rw [hx₇_qb] at hx₉_piPR hx₉_mfr hx₉_qb hx₉_w2
  rw [hx₇_pb] at hx₉_pb
  refine ⟨x₉, (heA.seq heB).mono (by omega),
    hx₇_piP.frame fun a ha1 ha2 ↦ by
      simp only [Array.length_toList, computePrefix_size, List.size_toArray] at ha2
      exact hx₉_mfr a (by omega),
    hx₉_piPR,
    fun a ha ↦ (hx₉_mfr a (by omega)).trans (hx₇_mfr a (by omega)),
    hx₉_pb, hx₉_m, hx₉_qb, hx₉_w2⟩

private theorem bpmPrepLinCode_exec {w : ℕ} (P : List ℕ) (x₉ : Data 21)
    (hmpos : 0 < P.length)
    (hx₉_m : x₉.regs BpmPrepReg.patLen = P.length)
    (hx₉_w2 : x₉.regs BpmPrepReg.w2 = x₉.regs BpmPrepReg.prepBase + 2 + 3 * P.length)
    (hf_prep : Fits w (x₉.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hP : Block.HoldsList (x₉.regs BpmPrepReg.prepBase + 2) P x₉.mem) :
    let qb := x₉.regs BpmPrepReg.prepBase
    let m := P.length
    ∃ y, ExecWithin w bpmPrepLinCode x₉ y (150 * m + 65) ∧
      LinearPrefSufRep (qb + 2 + 4 * m) P y.mem ∧
      (∀ a, a < qb + 2 + 4 * m ∨ qb + 7 * m + 4 ≤ a → y.mem a = x₉.mem a) ∧
      y.regs BpmPrepReg.patBase = x₉.regs BpmPrepReg.patBase ∧
      y.regs BpmPrepReg.patLen = m ∧
      y.regs BpmPrepReg.prepBase = qb := by
  set pb := x₉.regs BpmPrepReg.patBase
  set qb := x₉.regs BpmPrepReg.prepBase
  set m := P.length
  have hf2 : Fits w 2 := hf_prep.of_le (by omega)
  have hf_qb2 : Fits w (qb + 2) := hf_prep.of_le (by omega)
  have hf_qb2m : Fits w (qb + 2 + m) := hf_prep.of_le (by omega)
  have hf_qb24m : Fits w (qb + 2 + 3 * m + m) := hf_prep.of_le (by omega)
  have hf_qb47m : Fits w (qb + 2 + 4 * m + 3 * m + 2) := hf_prep.of_le (by omega)
  have hs9 : ∃ x₁₀, ExecWithin (B := .standard) w (ram[
      BpmPrepReg.w3 ← #2;
      BpmPrepReg.w0 ← BpmPrepReg.prepBase + BpmPrepReg.w3;
      BpmPrepReg.w1 ← BpmPrepReg.patLen;
      BpmPrepReg.w2 ← BpmPrepReg.w2 + BpmPrepReg.patLen ]) x₉ x₁₀ 4 ∧
      x₁₀.regs BpmPrepReg.patBase = pb ∧ x₁₀.regs BpmPrepReg.patLen = m ∧
      x₁₀.regs BpmPrepReg.prepBase = qb ∧ x₁₀.regs BpmPrepReg.w0 = qb + 2 ∧
      x₁₀.regs BpmPrepReg.w1 = m ∧ x₁₀.regs BpmPrepReg.w2 = qb + 2 + 4 * m ∧
      x₁₀.mem = x₉.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hx₉_m, hx₉_w2, hf2, hf_qb2, hf_qb24m]
    exact ⟨by wram_simp [pb], by wram_simp [hx₉_m], by wram_simp [qb],
      by wram_simp [qb], by wram_simp [hx₉_m], by wram_simp [qb]; omega, rfl⟩
  obtain ⟨x₁₀, he9, hx₁₀_pb, hx₁₀_m, hx₁₀_qb, hx₁₀_w0, hx₁₀_w1, hx₁₀_w2, hx₁₀_mem⟩ := hs9
  obtain ⟨y, he10, ⟨hy_lin, hy_mfr, _, _, _⟩, hy_rfr⟩ :=
    ExecWithin.rename_post (prepShiftMap_inj (k := 18) (by omega))
      (linearPrefSufBuildCode_exec P hmpos (x₁₀.comap prepLinMap)
        (by change x₁₀.regs BpmPrepReg.w1 = m; exact hx₁₀_w1)
        (by change Fits w (x₁₀.regs BpmPrepReg.w0 + m); rwa [hx₁₀_w0])
        (by change Fits w (x₁₀.regs BpmPrepReg.w2 + 3 * m + 2); rwa [hx₁₀_w2])
        (by change Block.HoldsList (x₁₀.regs BpmPrepReg.w0) P x₁₀.mem; rwa [hx₁₀_w0, hx₁₀_mem])
        (by
          change x₁₀.regs BpmPrepReg.w0 + m ≤ x₁₀.regs BpmPrepReg.w2 ∨
            x₁₀.regs BpmPrepReg.w2 + 3 * m + 2 ≤ x₁₀.regs BpmPrepReg.w0
          rw [hx₁₀_w0, hx₁₀_w2]; omega))
  change LinearPrefSufRep (x₁₀.regs BpmPrepReg.w2) P y.mem at hy_lin
  change ∀ a, a < x₁₀.regs BpmPrepReg.w2 ∨ x₁₀.regs BpmPrepReg.w2 + 3 * m + 2 ≤ a →
    y.mem a = x₁₀.mem a at hy_mfr
  rw [hx₁₀_w2] at hy_lin hy_mfr
  refine ⟨y, (he9.seq he10).mono (by omega), hy_lin,
    fun a ha ↦ (hy_mfr a (by omega)).trans (hx₁₀_mem ▸ rfl),
    (hy_rfr BpmPrepReg.patBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₁₀_pb,
    (hy_rfr BpmPrepReg.patLen (prepShiftMap_ne_low _ _ (by decide))).trans hx₁₀_m,
    (hy_rfr BpmPrepReg.prepBase (prepShiftMap_ne_low _ _ (by decide))).trans hx₁₀_qb⟩

/-- `bpmPreprocessCode` constructs `BpmPatternRep prepBase P` within `250 * |P| + 120` Word-RAM
instructions using `7 * |P| + 4` words, preserving outside memory and input registers `0..2`. -/
theorem bpmPreprocessCode_exec {w : ℕ} (P : List ℕ) (x : Data 21)
    (hlen : x.regs BpmPrepReg.patLen = P.length)
    (hf_pat : Fits w (x.regs BpmPrepReg.patBase + P.length))
    (hf_prep : Fits w (x.regs BpmPrepReg.prepBase + 7 * P.length + 4))
    (hP : Block.HoldsList (x.regs BpmPrepReg.patBase) P x.mem)
    (hdisj : x.regs BpmPrepReg.patBase + P.length ≤ x.regs BpmPrepReg.prepBase ∨
             x.regs BpmPrepReg.prepBase + 7 * P.length + 4 ≤ x.regs BpmPrepReg.patBase) :
    ∃ y, ExecWithin w bpmPreprocessCode x y (250 * P.length + 120) ∧
      BpmPatternRep (x.regs BpmPrepReg.prepBase) P y.mem ∧
      (∀ a, a < x.regs BpmPrepReg.prepBase ∨
            x.regs BpmPrepReg.prepBase + 7 * P.length + 4 ≤ a → y.mem a = x.mem a) ∧
      y.regs BpmPrepReg.patBase = x.regs BpmPrepReg.patBase ∧
      y.regs BpmPrepReg.patLen = x.regs BpmPrepReg.patLen ∧
      y.regs BpmPrepReg.prepBase = x.regs BpmPrepReg.prepBase := by
  set pb := x.regs BpmPrepReg.patBase
  set qb := x.regs BpmPrepReg.prepBase
  set m := P.length
  have hf0 : Fits w 0 := hf_prep.of_le (by omega)
  have h0 : ∃ x₁, ExecWithin (B := .standard) w
      (ram[ *BpmPrepReg.prepBase ← BpmPrepReg.patLen; BpmPrepReg.w0 ← #0 ]) x x₁ 2 ∧
      x₁.regs BpmPrepReg.patBase = pb ∧ x₁.regs BpmPrepReg.patLen = m ∧
      x₁.regs BpmPrepReg.prepBase = qb ∧ x₁.regs BpmPrepReg.w0 = 0 ∧
      x₁.mem qb = m ∧ (∀ a, a ≠ qb → x₁.mem a = x.mem a) := by
    refine WP.exists_execWithin ?_
    wram_exec [hlen, hf0]
    exact ⟨by wram_simp [pb], by wram_simp [hlen], by wram_simp [qb], by wram_simp,
      by wram_simp [hlen], fun a ha ↦ by wram_simp [Function.update_of_ne ha]⟩
  obtain ⟨x₁, he0, hx₁_pb, hx₁_m, hx₁_qb, hx₁_w0, hx₁_mqb, hx₁_mfr⟩ := h0
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · have hnc : ¬ (Cond.lt BpmPrepReg.w0 BpmPrepReg.patLen).Holds x₁ := by
      simp only [Cond.holds_lt, hx₁_w0, hx₁_m, hm0]; omega
    have hnoop : ExecWithin (B := .standard) w (ram[ BpmPrepReg.w0 ← #0 ]) x₁
        (x₁.set BpmPrepReg.w0 0) 1 := (Exec.const hf0).within
    refine ⟨x₁.set BpmPrepReg.w0 0, (he0.seq (ExecWithin.branch_neg hnc hnoop)).mono (by omega),
      ⟨hx₁_mqb, fun h ↦ by omega⟩, fun a ha ↦ hx₁_mfr a (by omega),
      by simp +decide [hx₁_pb], by simp +decide [hx₁_m, hlen], by simp +decide [hx₁_qb]⟩
  · have hc : (Cond.lt BpmPrepReg.w0 BpmPrepReg.patLen).Holds x₁ := by
      simp only [Cond.holds_lt, hx₁_w0, hx₁_m]; exact hmpos
    have hP_x₁ : Block.HoldsList pb P x₁.mem :=
      hP.frame fun a ha1 ha2 ↦ hx₁_mfr a (by omega)
    obtain ⟨x₅, heA, hx₅_P, hx₅_PR, hx₅_mfr, hx₅_pb, hx₅_m, hx₅_qb⟩ :=
      bpmPrepCopyRevCode_exec P x₁ hmpos hx₁_m (hx₁_pb.symm ▸ hf_pat) (hx₁_qb.symm ▸ hf_prep)
        (hx₁_pb.symm ▸ hP_x₁) (hx₁_pb.symm ▸ hx₁_qb.symm ▸ hdisj)
    rw [hx₁_qb] at hx₅_P hx₅_PR hx₅_mfr hx₅_qb
    rw [hx₁_pb] at hx₅_pb
    obtain ⟨x₉, heB, hx₉_piP, hx₉_piPR, hx₉_mfr, hx₉_pb, hx₉_m, hx₉_qb, hx₉_w2⟩ :=
      bpmPrepKmpBothCode_exec P x₅ hmpos hx₅_m (hx₅_qb.symm ▸ hf_prep)
        (hx₅_qb.symm ▸ hx₅_P) (hx₅_qb.symm ▸ hx₅_PR)
    rw [hx₅_qb] at hx₉_piP hx₉_piPR hx₉_mfr hx₉_qb hx₉_w2
    rw [hx₅_pb] at hx₉_pb
    have hP_x₉ : Block.HoldsList (qb + 2) P x₉.mem :=
      hx₅_P.frame fun a ha1 ha2 ↦ hx₉_mfr a (by omega)
    obtain ⟨y, heC, hy_lin, hy_mfr, hy_pb, hy_m, hy_qb⟩ :=
      bpmPrepLinCode_exec P x₉ hmpos hx₉_m (hx₉_qb.symm ▸ hx₉_w2) (hx₉_qb.symm ▸ hf_prep)
        (hx₉_qb.symm ▸ hP_x₉)
    rw [hx₉_qb] at hy_lin hy_mfr hy_qb
    rw [hx₉_pb] at hy_pb
    refine ⟨y, (he0.seq (ExecWithin.branch_pos hc (heA.seq (heB.seq heC)))).mono (by omega),
      ⟨(hy_mfr qb (by omega)).trans ((hx₉_mfr qb (by omega)).trans
        ((hx₅_mfr qb (by omega)).trans hx₁_mqb)),
       fun _ ↦ ⟨hP_x₉.frame fun a ha1 ha2 ↦ hy_mfr a (by omega),
         hx₅_PR.frame fun a ha1 ha2 ↦ by
           rw [List.length_reverse] at ha2
           exact (hy_mfr a (by omega)).trans (hx₉_mfr a (by omega)),
         hx₉_piP.frame fun a ha1 ha2 ↦ by
           simp only [Array.length_toList, computePrefix_size, List.size_toArray] at ha2
           exact hy_mfr a (by omega),
         hx₉_piPR.frame fun a ha1 ha2 ↦ by
           simp only [Array.length_toList, computePrefix_size, List.size_toArray,
             List.length_reverse] at ha2
           exact hy_mfr a (by omega),
         hy_lin⟩⟩,
      fun a ha ↦ (hy_mfr a (by omega)).trans ((hx₉_mfr a (by omega)).trans
        ((hx₅_mfr a (by omega)).trans (hx₁_mfr a (by omega)))),
      hy_pb, hy_m.trans hlen.symm, hy_qb⟩

end Papers.arxiv_2411_03784
