module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorit S. Hochbaum, "Binary weights spanning
   trees and the $k$-red spanning tree problem in linear time", arXiv:2401.07341,
   https://arxiv.org/abs/2401.07341. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07341.LinearTimeAlg
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Construction of a $k$-Red Spanning Tree

This module formalizes the repaired 5-step linear-time (`O(n + m)`) Word-RAM algorithm
constructing a $k$-red spanning tree whenever one exists (and halting with `0` otherwise),
providing the full computational counterpart to Section 3 (`main.tex:105-135`) and the repaired
constructive theorem `repaired_kRed_construction`.

## Main definitions

* `ForestPartCtx`, `forestToPartProg`: `O(n)` Word-RAM subroutine converting an undirected edge
  list of length `L ≤ n` into a bucketed component partition `PartitionAt`.
* `kRedConstructProg`: 5-step `O(n + m)` Word-RAM `Memory.Prog` deciding existence and
  constructing a $k$-red spanning tree in the output edge arrays `(outBase, outBase + n)`.
* `k4WitnessCSR`: concrete valid binary-weight CSR graph witnessing joint non-vacuity of all four
  Word-RAM theorems.
* `subsetSumGraph`, `subsetSumWeight`: the `r`-triangle bouquet graph and edge weights realizing
  the Section 4 Subset-Sum reduction (`main.tex:137`).

## Main results

* `kRedConstruct_wordRAM_linear_time`: deterministic, `rand`-free, width-blind `Program .standard r`
  halting in `≤ C * (g.n + g.m + 1)` Word-RAM steps with `1` iff `ExistsKRedSpanningTree`, and
  when `1`, writing `g.n - 1` edges to `(outBase, outBase + g.n)` forming a $k$-red spanning tree.
* `k4WitnessCSR_joint_nonvacuity`: unconditional non-degenerate joint-hypothesis witness.
* `connected_subsetSumGraph`, `subsetSum_iff_exists_exactWeightSpanningTree`: formal proof of the
  Section 4 reduction from Subset Sum to Exact-Weight Spanning Tree (`main.tex:137`).
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientResult_pure clientState_bind clientState_pure)

/-! ### Reusable `O(n)` forest-to-partition subroutine -/

/-- Context `((n, L), ((inU, inV), (p0, ws)))` for `forestToPartProg`. -/
abbrev ForestPartCtx : Type := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))

/-- `O(n)` Word-RAM subroutine converting a loopless undirected edge list
`(inU[0..L-1], inV[0..L-1])` with `L ≤ n` into a bucketed component partition `PartitionAt` at
`ws + 10 * n + 11`, using the contiguous workspace `[ws, ws + 14 * n + 11)` and read-only discrete
partition `p0`. -/
def forestToPartProg (d : ForestPartCtx) : Memory.Prog Unit := do
  let n := d.1.1
  let L := d.1.2
  let inU := d.2.1.1
  let inV := d.2.1.2
  let p0 := d.2.2.1
  let ws := d.2.2.2
  if L ≤ n then
    buildCsrProg (((n, L), (inU, inV)), (ws, ws + 3 * n + 1))
    let _ ← shrunkBfsProg (((n, 2 * L), (ws, ws + n + 1)), (p0, ws + 5 * n + 1))
    copyRange ((ws + 5 * n + 1, ws + 10 * n + 11), n)
    buildPartitionProg ((n, ws + 10 * n + 11), ws + 3 * n + 1)
  else
    pure ()

private theorem forestToPartProg_realizes :
    Realizes .exact forestToPartProg (WordEncoding.encode (α := ForestPartCtx))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        Fits w (d.2.1.1 + d.1.1) ∧ Fits w (d.2.1.2 + d.1.1) ∧
        Fits w (d.2.2.1 + 4 * d.1.1) ∧ Fits w (d.2.2.2 + 14 * d.1.1 + 11))
      (fun _ _ ↦ 0) := by
  unfold forestToPartProg
  realize [buildCsrProg_realizes, shrunkBfsProg_realizes, copyRange_realizes,
    buildPartitionProg_realizes]
  all_goals
    rcases d with ⟨⟨n, L⟩, ⟨⟨inU, inV⟩, ⟨p0, ws⟩⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem memoryCost_forestToPartProg_le (d : ForestPartCtx) (s : Memory.State) :
    memoryCost (forestToPartProg d) s ≤ 116 * d.1.1 + 12 := by
  rcases d with ⟨⟨n, L⟩, ⟨⟨inU, inV⟩, ⟨p0, ws⟩⟩⟩
  unfold forestToPartProg; dsimp only
  split_ifs with hL
  · simp only [memoryCost_bind']
    have c1 := memoryCost_buildCsrProg_le n L inU inV ws (ws + 3 * n + 1) s
    set s1 := (Memory.spec 0).clientState s
      (buildCsrProg (((n, L), (inU, inV)), (ws, ws + 3 * n + 1)))
    have c2 := memoryCost_shrunkBfsProg_le n (2 * L) ws (ws + n + 1) p0 (ws + 5 * n + 1) s1
    set s2 := (Memory.spec 0).clientState s1
      (shrunkBfsProg (((n, 2 * L), (ws, ws + n + 1)), (p0, ws + 5 * n + 1)))
    have c3 := memoryCost_copyRange_le (ws + 5 * n + 1) (ws + 10 * n + 11) n s2
    set s3 := (Memory.spec 0).clientState s2 (copyRange ((ws + 5 * n + 1, ws + 10 * n + 11), n))
    have c4 := memoryCost_buildPartitionProg_le n (ws + 10 * n + 11) (ws + 3 * n + 1) s3
    omega
  · rw [memoryCost_pure]; omega

private theorem validHistory_forestToPartProg {w n L inU inV p0 ws : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfrU : inU + n ≤ s.frontier) (hfrV : inV + n ≤ s.frontier)
    (hfrP : p0 + 4 * n ≤ s.frontier) (hfrW : ws + 14 * n + 11 ≤ s.frontier)
    (hfitW : Fits w (ws + 14 * n + 11)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (forestToPartProg ((n, L), ((inU, inV), (p0, ws))))) := by
  unfold forestToPartProg; dsimp only
  refine validHistory_ite (fun hL ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  have hv1 := validHistory_buildCsrProg (w := w) (n := n) (L := L) (inU := inU) (inV := inV)
    (outBase := ws) (auxBase := ws + 3 * n + 1) (s := s) hL (by omega) (by omega) (by omega)
    (by omega) (hfitW.of_le (by omega)) (hfitW.of_le (by omega))
  refine validHistory_bind_step hv1 ?_
  have hwf1 := wellFormed_clientState hwf hv1
  have hfr1 := Memory.frontier_le_clientState (w := 0) s
    (buildCsrProg (((n, L), (inU, inV)), (ws, ws + 3 * n + 1)))
  set s1 := (Memory.spec 0).clientState s
    (buildCsrProg (((n, L), (inU, inV)), (ws, ws + 3 * n + 1)))
  have hv2 := validHistory_shrunkBfsProg (w := w) (n := n) (m := 2 * L) (offBase := ws)
    (edgeBase := ws + n + 1) (inPartBase := p0) (outBase := ws + 5 * n + 1) (s := s1)
    (by omega) (by omega) (by omega) (by omega)
    (hfitW.of_le (by omega)) (hfitW.of_le (by omega))
  refine validHistory_bind_step hv2 ?_
  have hwf2 := wellFormed_clientState hwf1 hv2
  have hfr2 := hfr1.trans (Memory.frontier_le_clientState (w := 0) s1
    (shrunkBfsProg (((n, 2 * L), (ws, ws + n + 1)), (p0, ws + 5 * n + 1))))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, 2 * L), (ws, ws + n + 1)), (p0, ws + 5 * n + 1)))
  have hv3 := validHistory_copyRange (w := w) (src := ws + 5 * n + 1) (dst := ws + 10 * n + 11)
    (len := n) (s := s2) hwf2 (by omega) (by omega)
  refine validHistory_bind_step hv3 ?_
  have hfr3 := hfr2.trans (Memory.frontier_le_clientState (w := 0) s2
    (copyRange ((ws + 5 * n + 1, ws + 10 * n + 11), n)))
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((ws + 5 * n + 1, ws + 10 * n + 11), n))
  exact validHistory_buildPartitionProg (w := w) (n := n) (partBase := ws + 10 * n + 11)
    (auxBase := ws + 3 * n + 1) (s := s3) (by omega) (by omega)
    (hfitW.of_le (by omega)) (hfitW.of_le (by omega))

private theorem forestToPartProg_spec {n L inU inV p0 ws : ℕ} (hL : L ≤ n)
    (hU : inU + L ≤ ws ∨ ws + 14 * n + 11 ≤ inU)
    (hV : inV + L ≤ ws ∨ ws + 14 * n + 11 ≤ inV)
    (hP : p0 + 4 * n ≤ ws ∨ ws + 14 * n + 11 ≤ p0)
    {s : Memory.State}
    (hedges : ∀ i < L,
      s.mem (inU + i) < n ∧ s.mem (inV + i) < n ∧ s.mem (inU + i) ≠ s.mem (inV + i))
    (hpart0 : PartitionAt n p0 id s.mem) :
    let t := (Memory.spec 0).clientState s (forestToPartProg ((n, L), ((inU, inV), (p0, ws))))
    t.frontier = s.frontier ∧
      (∃ rootOut : Fin n → Fin n,
        PartitionAt n (ws + 10 * n + 11) rootOut t.mem ∧
        ∀ u v : Fin n, rootOut u = rootOut v ↔ (edgeArrayGraph n L inU inV s.mem).Reachable u v) ∧
      (∀ a, a < ws ∨ ws + 14 * n + 11 ≤ a → t.mem a = s.mem a) := by
  set s1 := (Memory.spec 0).clientState s
    (buildCsrProg (((n, L), (inU, inV)), (ws, ws + 3 * n + 1)))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, 2 * L), (ws, ws + n + 1)), (p0, ws + 5 * n + 1)))
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((ws + 5 * n + 1, ws + 10 * n + 11), n))
  set s4 := (Memory.spec 0).clientState s3
    (buildPartitionProg ((n, ws + 10 * n + 11), ws + 3 * n + 1))
  have hst_eq : (Memory.spec 0).clientState s
      (forestToPartProg ((n, L), ((inU, inV), (p0, ws)))) = s4 := by
    unfold forestToPartProg; dsimp only
    simp only [hL, ↓reduceIte]
    repeat rw [clientState_bind]
  obtain ⟨hfr1, hcsr1, hpres1⟩ := buildCsrProg_spec (outBase := ws) (auxBase := ws + 3 * n + 1) hL
    (Or.inl (by omega))
    (by rcases hU with h | h <;> omega) (by rcases hV with h | h <;> omega)
    (by rcases hU with h | h <;> omega) (by rcases hV with h | h <;> omega) hedges
  have hpart0_1 : PartitionAt n p0 id s1.mem :=
    partitionAt_congr hpart0 (fun j hj ↦ hpres1 _ (by rcases hP with h | h <;> omega)
      (by rcases hP with h | h <;> omega))
  have hbfs := shrunkBfsProg_spec (outBase := ws + 5 * n + 1)
    (F_in := (⊥ : SimpleGraph (Fin n))) (rootIn := id) isAcyclic_bot bot_reachable_iff_id
    (Or.inl (by omega)) (Or.inl (by omega)) (by rcases hP with h | h <;> omega) hcsr1 hpart0_1
  obtain ⟨hfr2, _, _, _, _, _, _, _, ⟨rootOut, hidem, hrt_mem, hrt_reach⟩, hpres2⟩ := hbfs
  simp only [bot_sup_eq] at hrt_reach
  obtain ⟨hfr3, hcopy3, hpres3⟩ := copyRange_spec (ws + 5 * n + 1) (ws + 10 * n + 11) n
    (Or.inr (by omega)) s2
  have hrt_s3 : ∀ v : Fin n, s3.mem (ws + 10 * n + 11 + v.1) = (rootOut v).1 := fun v ↦
    (hcopy3 v.1 v.2).trans (hrt_mem v)
  obtain ⟨hfr4, hpart4, hpres4⟩ := buildPartitionProg_spec (auxBase := ws + 3 * n + 1) rootOut
    hidem (Or.inr (by omega)) hrt_s3
  rw [hst_eq]
  refine ⟨hfr4.trans (hfr3.trans (hfr2.trans hfr1)), ⟨rootOut, hpart4, hrt_reach⟩, fun a ha ↦ ?_⟩
  have h4 := hpres4 a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
  have h3 := hpres3 a (by rcases ha with h | h <;> omega)
  have h2 := hpres2 a (by rcases ha with h | h <;> omega)
  have h1 := hpres1 a (by rcases ha with h | h <;> omega) (by rcases ha with h | h <;> omega)
  exact h4.trans (h3.trans (h2.trans h1))

/-! ### Repaired 5-step `O(n + m)` constructive $k$-red spanning tree algorithm -/

/-- Context `(((n, mR), (mB, k)), (ob, (r0, r1)))` for the second phase `kRedFinishProg`. -/
abbrev KRedFinishCtx : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × (ℕ × ℕ))

/-- Steps 4–5 of the repaired `O(n + m)` $k$-red spanning tree algorithm: checks `r0 ≤ k ≤ r0 + r1`
(with `r0, r1, k ≤ n`), copies `R = R_0 ∪ R_1[0..k - r0)` into `(ob, ob + n)[0..k)`, computes the
partition `P_R` and blue completion `B` over `P_R`, copies `B` into `(ob, ob + n)[k..n - 1)`, and
returns `1` (or `0` if infeasible). -/
def kRedFinishProg (d : KRedFinishCtx) : Memory.Prog ℕ := do
  let n := d.1.1.1
  let mR := d.1.1.2
  let mB := d.1.2.1
  let k := d.1.2.2
  let ob := d.2.1
  let r0 := d.2.2.1
  let r1 := d.2.2.2
  let offB := 6 + n + mR
  let edgeB := 7 + 2 * n + mR
  if r0 ≤ n then
    if r1 ≤ n then
      if r0 ≤ k then
        if k ≤ r0 + r1 then
          if k ≤ n then
            copyRange ((ob + 17 * n + 10 + 3 * n, ob), r0)
            copyRange ((ob + 17 * n + 10 + 4 * n, ob + n), r0)
            copyRange ((ob + 36 * n + 31 + 3 * n, ob + r0), k - r0)
            copyRange ((ob + 36 * n + 31 + 4 * n, ob + n + r0), k - r0)
            forestToPartProg ((n, k), ((ob, ob + n), (ob + 2 * n, ob + 41 * n + 41)))
            let bCnt ← shrunkBfsProg (((n, mB), (offB, edgeB)),
              (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52))
            if bCnt ≤ n then
              if k + bCnt ≤ n then
                copyRange ((ob + 55 * n + 52 + 3 * n, ob + k), bCnt)
                copyRange ((ob + 55 * n + 52 + 4 * n, ob + n + k), bCnt)
                pure 1
              else pure 0
            else pure 0
          else pure 0
        else pure 0
      else pure 0
    else pure 0
  else pure 0

private theorem kRedFinishProg_realizes :
    Realizes .exact kRedFinishProg (WordEncoding.encode (α := KRedFinishCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦ Fits w (d.2.1 + 60 * d.1.1.1 + 62) ∧
        Fits w (7 + 2 * d.1.1.1 + d.1.1.2 + d.1.2.1) ∧
        Fits w (3 * d.1.1.1 + d.1.2.1))
      (fun _ _ ↦ 0) := by
  unfold kRedFinishProg
  realize [copyRange_realizes, forestToPartProg_realizes, shrunkBfsProg_realizes]
  all_goals
    rcases d with ⟨⟨⟨n, mR⟩, ⟨mB, k⟩⟩, ⟨ob, ⟨r0, r1⟩⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.of_le (by omega)

private theorem memoryCost_kRedFinishProg_le (d : KRedFinishCtx) (s : Memory.State) :
    memoryCost (kRedFinishProg d) s ≤ 176 * d.1.1.1 + 16 * d.1.2.1 + 23 := by
  rcases d with ⟨⟨⟨n, mR⟩, ⟨mB, k⟩⟩, ⟨ob, ⟨r0, r1⟩⟩⟩
  unfold kRedFinishProg; dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · simp only [memoryCost_bind']
    have k1 := memoryCost_copyRange_le (ob + 17 * n + 10 + 3 * n) ob r0 s
    set t1 := (Memory.spec 0).clientState s (copyRange ((ob + 17 * n + 10 + 3 * n, ob), r0))
    have k2 := memoryCost_copyRange_le (ob + 17 * n + 10 + 4 * n) (ob + n) r0 t1
    set t2 := (Memory.spec 0).clientState t1 (copyRange ((ob + 17 * n + 10 + 4 * n, ob + n), r0))
    have k3 := memoryCost_copyRange_le (ob + 36 * n + 31 + 3 * n) (ob + r0) (k - r0) t2
    set t3 := (Memory.spec 0).clientState t2
      (copyRange ((ob + 36 * n + 31 + 3 * n, ob + r0), k - r0))
    have k4 := memoryCost_copyRange_le (ob + 36 * n + 31 + 4 * n) (ob + n + r0) (k - r0) t3
    set t4 := (Memory.spec 0).clientState t3
      (copyRange ((ob + 36 * n + 31 + 4 * n, ob + n + r0), k - r0))
    have k5 := memoryCost_forestToPartProg_le
      ((n, k), ((ob, ob + n), (ob + 2 * n, ob + 41 * n + 41))) t4
    dsimp only at k5
    set t5 := (Memory.spec 0).clientState t4
      (forestToPartProg ((n, k), ((ob, ob + n), (ob + 2 * n, ob + 41 * n + 41))))
    have k6 := memoryCost_shrunkBfsProg_le n mB (6 + n + mR) (7 + 2 * n + mR)
      (ob + 41 * n + 41 + 10 * n + 11) (ob + 55 * n + 52) t5
    set bCnt := (Memory.spec 0).clientResult t5
      (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
        (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52)))
    set t6 := (Memory.spec 0).clientState t5
      (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
        (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52)))
    have k7 : memoryCost (if bCnt ≤ n then if k + bCnt ≤ n then
        copyRange ((ob + 55 * n + 52 + 3 * n, ob + k), bCnt) >>= fun _ ↦
        copyRange ((ob + 55 * n + 52 + 4 * n, ob + n + k), bCnt) >>= fun _ ↦ pure 1
        else pure 0 else pure 0) t6 ≤ 4 * n := by
      split_ifs with hb1 hb2
      · simp only [memoryCost_bind', memoryCost_pure, add_zero]
        have m1 := memoryCost_copyRange_le (ob + 55 * n + 52 + 3 * n) (ob + k) bCnt t6
        set t7 := (Memory.spec 0).clientState t6
          (copyRange ((ob + 55 * n + 52 + 3 * n, ob + k), bCnt))
        have m2 := memoryCost_copyRange_le (ob + 55 * n + 52 + 4 * n) (ob + n + k) bCnt t7
        omega
      · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    omega
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

private theorem validHistory_kRedFinishProg {w n mR mB k ob r0 r1 : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hB_le : 7 + 2 * n + mR + mB ≤ ob)
    (hfrBuf : ob + 60 * n + 62 ≤ s.frontier)
    (hfit : Fits w (ob + 60 * n + 62)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (kRedFinishProg (((n, mR), (mB, k)), (ob, (r0, r1))))) := by
  unfold kRedFinishProg; dsimp only
  refine validHistory_ite (fun hr0 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun hr1 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun hr0k ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun hkr ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun hkn ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  have hc1 := validHistory_copyRange (w := w) (src := ob + 17 * n + 10 + 3 * n) (dst := ob)
    (len := r0) (s := s) hwf (by omega) (by omega)
  refine validHistory_bind_step hc1 ?_
  have hwf1 := wellFormed_clientState hwf hc1
  have hfr1 := Memory.frontier_le_clientState (w := 0) s
    (copyRange ((ob + 17 * n + 10 + 3 * n, ob), r0))
  set s1 := (Memory.spec 0).clientState s (copyRange ((ob + 17 * n + 10 + 3 * n, ob), r0))
  have hc2 := validHistory_copyRange (w := w) (src := ob + 17 * n + 10 + 4 * n) (dst := ob + n)
    (len := r0) (s := s1) hwf1 (by omega) (by omega)
  refine validHistory_bind_step hc2 ?_
  have hwf2 := wellFormed_clientState hwf1 hc2
  have hfr2 := hfr1.trans (Memory.frontier_le_clientState (w := 0) s1
    (copyRange ((ob + 17 * n + 10 + 4 * n, ob + n), r0)))
  set s2 := (Memory.spec 0).clientState s1 (copyRange ((ob + 17 * n + 10 + 4 * n, ob + n), r0))
  have hc3 := validHistory_copyRange (w := w) (src := ob + 36 * n + 31 + 3 * n) (dst := ob + r0)
    (len := k - r0) (s := s2) hwf2 (by omega) (by omega)
  refine validHistory_bind_step hc3 ?_
  have hwf3 := wellFormed_clientState hwf2 hc3
  have hfr3 := hfr2.trans (Memory.frontier_le_clientState (w := 0) s2
    (copyRange ((ob + 36 * n + 31 + 3 * n, ob + r0), k - r0)))
  set s3 := (Memory.spec 0).clientState s2
    (copyRange ((ob + 36 * n + 31 + 3 * n, ob + r0), k - r0))
  have hc4 := validHistory_copyRange (w := w) (src := ob + 36 * n + 31 + 4 * n)
    (dst := ob + n + r0) (len := k - r0) (s := s3) hwf3 (by omega) (by omega)
  refine validHistory_bind_step hc4 ?_
  have hwf4 := wellFormed_clientState hwf3 hc4
  have hfr4 := hfr3.trans (Memory.frontier_le_clientState (w := 0) s3
    (copyRange ((ob + 36 * n + 31 + 4 * n, ob + n + r0), k - r0)))
  set s4 := (Memory.spec 0).clientState s3
    (copyRange ((ob + 36 * n + 31 + 4 * n, ob + n + r0), k - r0))
  have hv5 := validHistory_forestToPartProg (w := w) (n := n) (L := k) (inU := ob) (inV := ob + n)
    (p0 := ob + 2 * n) (ws := ob + 41 * n + 41) (s := s4) hwf4
    (by omega) (by omega) (by omega) (by omega) (hfit.of_le (by omega))
  refine validHistory_bind_step hv5 ?_
  have hwf5 := wellFormed_clientState hwf4 hv5
  have hfr5 := hfr4.trans (Memory.frontier_le_clientState (w := 0) s4
    (forestToPartProg ((n, k), ((ob, ob + n), (ob + 2 * n, ob + 41 * n + 41)))))
  set s5 := (Memory.spec 0).clientState s4
    (forestToPartProg ((n, k), ((ob, ob + n), (ob + 2 * n, ob + 41 * n + 41))))
  have hv6 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mB) (offBase := 6 + n + mR)
    (edgeBase := 7 + 2 * n + mR) (inPartBase := ob + 41 * n + 41 + 10 * n + 11)
    (outBase := ob + 55 * n + 52) (s := s5) (by omega) (by omega) (by omega) (by omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv6 ?_
  have hwf6 := wellFormed_clientState hwf5 hv6
  have hfr6 := hfr5.trans (Memory.frontier_le_clientState (w := 0) s5
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
      (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52))))
  set bCnt := (Memory.spec 0).clientResult s5
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
      (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52)))
  set s6 := (Memory.spec 0).clientState s5
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)),
      (ob + 41 * n + 41 + 10 * n + 11, ob + 55 * n + 52)))
  refine validHistory_ite (fun hb1 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  refine validHistory_ite (fun hb2 ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
  have hc5 := validHistory_copyRange (w := w) (src := ob + 55 * n + 52 + 3 * n) (dst := ob + k)
    (len := bCnt) (s := s6) hwf6 (by omega) (by omega)
  refine validHistory_bind_step hc5 ?_
  have hwf7 := wellFormed_clientState hwf6 hc5
  have hfr7 := hfr6.trans (Memory.frontier_le_clientState (w := 0) s6
    (copyRange ((ob + 55 * n + 52 + 3 * n, ob + k), bCnt)))
  set s7 := (Memory.spec 0).clientState s6 (copyRange ((ob + 55 * n + 52 + 3 * n, ob + k), bCnt))
  have hc6 := validHistory_copyRange (w := w) (src := ob + 55 * n + 52 + 4 * n)
    (dst := ob + n + k) (len := bCnt) (s := s7) hwf7 (by omega) (by omega)
  exact validHistory_bind_step hc6 (validHistory_pure w _ _)

/-- Repaired 5-step `O(n + m)` Word-RAM `Memory.Prog` for the $k$-red spanning tree problem:
1. Computes a maximal blue forest `F_b` and its component partition `P_b`.
2. Computes minimal red cross edges `R_0` (`r0 = p_b - 1` edges) connecting `P_b`.
3. Builds the partition `P_{R_0}` of `R_0` and extends `R_0` within `G_r` by `R_1` (`r1 = q - r0`
   edges).
4. Checks `r0 ≤ k ≤ r0 + r1` (`p_b - 1 ≤ k ≤ q`); if false returns `0`, otherwise copies
   `R = R_0 ∪ R_1[0..k - r0)` (`k` red edges) into `(outBase, outBase + n)[0..k)`.
5. Builds the partition `P_R` of `R`, computes `n - 1 - k` blue completion edges `B` over `P_R`,
   copies `B` into `(outBase, outBase + n)[k..n - 1)`, and returns `1`. -/
def kRedConstructProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let n := d.1.1
  let mR := d.1.2
  let mB := d.2.1
  let k := d.2.2
  let offR := 5
  let edgeR := 6 + n
  let offB := 6 + n + mR
  let edgeB := 7 + 2 * n + mR
  let ob ← Memory.allocDirty (60 * n + 62)
  initDiscretePart (n, ob + 2 * n)
  let _ ← shrunkBfsProg (((n, mB), (offB, edgeB)), (ob + 2 * n, ob + 6 * n))
  copyRange ((ob + 6 * n, ob + 11 * n + 10), n)
  buildPartitionProg ((n, ob + 11 * n + 10), ob + 15 * n + 10)
  let r0 ← shrunkBfsProg (((n, mR), (offR, edgeR)), (ob + 11 * n + 10, ob + 17 * n + 10))
  forestToPartProg
    ((n, r0), ((ob + 17 * n + 10 + 3 * n, ob + 17 * n + 10 + 4 * n),
      (ob + 2 * n, ob + 22 * n + 20)))
  let r1 ← shrunkBfsProg
    (((n, mR), (offR, edgeR)), (ob + 22 * n + 20 + 10 * n + 11, ob + 36 * n + 31))
  kRedFinishProg (((n, mR), (mB, k)), (ob, (r0, r1)))

private theorem kRedConstructProg_realizes :
    Realizes .exact kRedConstructProg (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦ Fits w (s.frontier + 60 * d.1.1 + 62) ∧
        Fits w (7 + 2 * d.1.1 + d.1.2 + d.2.1) ∧
        Fits w (3 * d.1.1 + d.1.2) ∧ Fits w (3 * d.1.1 + d.2.1))
      (fun _ _ ↦ 0) := by
  unfold kRedConstructProg
  realize [initDiscretePart_realizes, shrunkBfsProg_realizes, copyRange_realizes,
    buildPartitionProg_realizes, forestToPartProg_realizes, kRedFinishProg_realizes]
  all_goals
    rcases d with ⟨⟨n, mR⟩, ⟨mB, k⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem memoryCost_kRedConstructProg_le (d : (ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (kRedConstructProg d) s ≤ 466 * d.1.1 + 32 * d.1.2 + 32 * d.2.1 + 78 := by
  rcases d with ⟨⟨n, mR⟩, ⟨mB, k⟩⟩
  unfold kRedConstructProg; dsimp only
  rw [memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty]
  simp only [memoryCost_bind']
  set ob := s.frontier
  set s0 : Memory.State := ⟨s.mem, ob + (60 * n + 62)⟩
  have c1 := memoryCost_initDiscretePart_le n (ob + 2 * n) s0
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, ob + 2 * n))
  have c2 := memoryCost_shrunkBfsProg_le n mB (6 + n + mR) (7 + 2 * n + mR)
    (ob + 2 * n) (ob + 6 * n) s1
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)), (ob + 2 * n, ob + 6 * n)))
  have c3 := memoryCost_copyRange_le (ob + 6 * n) (ob + 11 * n + 10) n s2
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((ob + 6 * n, ob + 11 * n + 10), n))
  have c4 := memoryCost_buildPartitionProg_le n (ob + 11 * n + 10) (ob + 15 * n + 10) s3
  set s4 := (Memory.spec 0).clientState s3
    (buildPartitionProg ((n, ob + 11 * n + 10), ob + 15 * n + 10))
  have c5 := memoryCost_shrunkBfsProg_le n mR 5 (6 + n) (ob + 11 * n + 10) (ob + 17 * n + 10) s4
  set r0 := (Memory.spec 0).clientResult s4
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 11 * n + 10, ob + 17 * n + 10)))
  set s5 := (Memory.spec 0).clientState s4
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 11 * n + 10, ob + 17 * n + 10)))
  have c6 := memoryCost_forestToPartProg_le
    ((n, r0), ((ob + 17 * n + 10 + 3 * n, ob + 17 * n + 10 + 4 * n),
      (ob + 2 * n, ob + 22 * n + 20))) s5
  dsimp only at c6
  set s6 := (Memory.spec 0).clientState s5
    (forestToPartProg ((n, r0), ((ob + 17 * n + 10 + 3 * n, ob + 17 * n + 10 + 4 * n),
      (ob + 2 * n, ob + 22 * n + 20))))
  have c7 := memoryCost_shrunkBfsProg_le n mR 5 (6 + n)
    (ob + 22 * n + 20 + 10 * n + 11) (ob + 36 * n + 31) s6
  set r1 := (Memory.spec 0).clientResult s6
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 22 * n + 20 + 10 * n + 11, ob + 36 * n + 31)))
  set s7 := (Memory.spec 0).clientState s6
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 22 * n + 20 + 10 * n + 11, ob + 36 * n + 31)))
  have c8 := memoryCost_kRedFinishProg_le (((n, mR), (mB, k)), (ob, (r0, r1))) s7
  dsimp only at c8
  omega

private theorem validHistory_kRedConstructProg {w n mR mB k : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hfr : 7 + 2 * n + mR + mB ≤ s.frontier)
    (hfit : Fits w (s.frontier + 60 * n + 62)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (kRedConstructProg ((n, mR), (mB, k)))) := by
  unfold kRedConstructProg; dsimp only
  refine validHistory_allocDirty_bind (hfit.of_le (by omega)) ?_
  set ob := s.frontier
  set s0 : Memory.State := ⟨s.mem, ob + (60 * n + 62)⟩
  have hwf0 : Memory.WellFormed w s0 := ⟨hfit.of_le (by dsimp only [s0]; omega), hwf.2⟩
  have hv1 := validHistory_initDiscretePart (w := w) (n := n) (partBase := ob + 2 * n) (s := s0)
    (by dsimp only [s0]; omega) (hfit.of_le (by omega))
  refine validHistory_bind_step hv1 ?_
  have hwf1 := wellFormed_clientState hwf0 hv1
  have hfr1 := Memory.frontier_le_clientState (w := 0) s0 (initDiscretePart (n, ob + 2 * n))
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (n, ob + 2 * n))
  have hv2 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mB) (offBase := 6 + n + mR)
    (edgeBase := 7 + 2 * n + mR) (inPartBase := ob + 2 * n) (outBase := ob + 6 * n) (s := s1)
    (by dsimp only [s0] at hfr1; omega) (by dsimp only [s0] at hfr1; omega)
    (by dsimp only [s0] at hfr1; omega) (by dsimp only [s0] at hfr1; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv2 ?_
  have hwf2 := wellFormed_clientState hwf1 hv2
  have hfr2 := hfr1.trans (Memory.frontier_le_clientState (w := 0) s1
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)), (ob + 2 * n, ob + 6 * n))))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((n, mB), (6 + n + mR, 7 + 2 * n + mR)), (ob + 2 * n, ob + 6 * n)))
  have hv3 := validHistory_copyRange (w := w) (src := ob + 6 * n) (dst := ob + 11 * n + 10)
    (len := n) (s := s2) hwf2 (by dsimp only [s0] at hfr2; omega)
    (by dsimp only [s0] at hfr2; omega)
  refine validHistory_bind_step hv3 ?_
  have hwf3 := wellFormed_clientState hwf2 hv3
  have hfr3 := hfr2.trans (Memory.frontier_le_clientState (w := 0) s2
    (copyRange ((ob + 6 * n, ob + 11 * n + 10), n)))
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((ob + 6 * n, ob + 11 * n + 10), n))
  have hv4 := validHistory_buildPartitionProg (w := w) (n := n) (partBase := ob + 11 * n + 10)
    (auxBase := ob + 15 * n + 10) (s := s3)
    (by dsimp only [s0] at hfr3; omega) (by dsimp only [s0] at hfr3; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv4 ?_
  have hwf4 := wellFormed_clientState hwf3 hv4
  have hfr4 := hfr3.trans (Memory.frontier_le_clientState (w := 0) s3
    (buildPartitionProg ((n, ob + 11 * n + 10), ob + 15 * n + 10)))
  set s4 := (Memory.spec 0).clientState s3
    (buildPartitionProg ((n, ob + 11 * n + 10), ob + 15 * n + 10))
  have hv5 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mR) (offBase := 5)
    (edgeBase := 6 + n) (inPartBase := ob + 11 * n + 10) (outBase := ob + 17 * n + 10) (s := s4)
    (by dsimp only [s0] at hfr4; omega) (by dsimp only [s0] at hfr4; omega)
    (by dsimp only [s0] at hfr4; omega) (by dsimp only [s0] at hfr4; omega)
    (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv5 ?_
  have hwf5 := wellFormed_clientState hwf4 hv5
  have hfr5 := hfr4.trans (Memory.frontier_le_clientState (w := 0) s4
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 11 * n + 10, ob + 17 * n + 10))))
  set r0 := (Memory.spec 0).clientResult s4
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 11 * n + 10, ob + 17 * n + 10)))
  set s5 := (Memory.spec 0).clientState s4
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 11 * n + 10, ob + 17 * n + 10)))
  have hv6 := validHistory_forestToPartProg (w := w) (n := n) (L := r0)
    (inU := ob + 17 * n + 10 + 3 * n) (inV := ob + 17 * n + 10 + 4 * n)
    (p0 := ob + 2 * n) (ws := ob + 22 * n + 20) (s := s5) hwf5
    (by dsimp only [s0] at hfr5; omega) (by dsimp only [s0] at hfr5; omega)
    (by dsimp only [s0] at hfr5; omega) (by dsimp only [s0] at hfr5; omega)
    (hfit.of_le (by omega))
  refine validHistory_bind_step hv6 ?_
  have hwf6 := wellFormed_clientState hwf5 hv6
  have hfr6 := hfr5.trans (Memory.frontier_le_clientState (w := 0) s5
    (forestToPartProg ((n, r0), ((ob + 17 * n + 10 + 3 * n, ob + 17 * n + 10 + 4 * n),
      (ob + 2 * n, ob + 22 * n + 20)))))
  set s6 := (Memory.spec 0).clientState s5
    (forestToPartProg ((n, r0), ((ob + 17 * n + 10 + 3 * n, ob + 17 * n + 10 + 4 * n),
      (ob + 2 * n, ob + 22 * n + 20))))
  have hv7 := validHistory_shrunkBfsProg (w := w) (n := n) (m := mR) (offBase := 5)
    (edgeBase := 6 + n) (inPartBase := ob + 22 * n + 20 + 10 * n + 11)
    (outBase := ob + 36 * n + 31) (s := s6) (by dsimp only [s0] at hfr6; omega)
    (by dsimp only [s0] at hfr6; omega) (by dsimp only [s0] at hfr6; omega)
    (by dsimp only [s0] at hfr6; omega) (hfit.of_le (by omega)) (hfit.of_le (by omega))
  refine validHistory_bind_step hv7 ?_
  have hwf7 := wellFormed_clientState hwf6 hv7
  have hfr7 := hfr6.trans (Memory.frontier_le_clientState (w := 0) s6
    (shrunkBfsProg (((n, mR), (5, 6 + n)), (ob + 22 * n + 20 + 10 * n + 11, ob + 36 * n + 31))))
  exact validHistory_kRedFinishProg hwf7 (by omega)
    (by dsimp only [s0] at hfr7; omega) (hfit.of_le (by omega))

/-- Helper: functional specification of `kRedConstructProg` on a connected valid `BinaryGraphCSR`.
Returns `1` iff `ExistsKRedSpanningTree`, and when `1`, the `g.n - 1` edges written to
`(outBase, outBase + g.n)` (where `outBase = (g.encodeK k).length + 1`) form a $k$-red spanning
tree of `g`. -/
private theorem kRedConstructProg_spec (g : BinaryGraphCSR) (hv : g.IsValid)
    (hconn : (g.toSimpleGraph hv).Connected) (k : ℕ) :
    let s := Memory.State.init (g.encodeK k)
    let outVal := (Memory.spec 0).clientResult s (kRedConstructProg ((g.n, g.mR), (g.mB, k)))
    let t := (Memory.spec 0).clientState s (kRedConstructProg ((g.n, g.mR), (g.mB, k)))
    let outBase := (g.encodeK k).length + 1
    (outVal = 0 ∨ outVal = 1) ∧
      (outVal = 1 ↔ ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k) ∧
      (outVal = 1 → IsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k
        (edgeArrayGraph g.n (g.n - 1) outBase (outBase + g.n) t.mem)) := by
  have hlen := g.length_encodeK k
  set s := Memory.State.init (g.encodeK k)
  set ob := s.frontier
  have hob_eq : ob = 2 * g.n + g.m + 7 := by change (g.encodeK k).length + 1 = _; omega
  have hob_len : ob = (g.encodeK k).length + 1 := rfl
  have hR_below : 6 + g.n + g.mR ≤ ob := by rw [g.m_eq_add] at hob_eq; omega
  have hB_below : 7 + 2 * g.n + g.mR + g.mB ≤ ob := by rw [g.m_eq_add] at hob_eq; omega
  set p0 := ob + 2 * g.n
  set bfs1 := ob + 6 * g.n
  set pB := ob + 11 * g.n + 10
  set auxB := ob + 15 * g.n + 10
  set bfs2 := ob + 17 * g.n + 10
  set wsR0 := ob + 22 * g.n + 20
  set bfs4 := ob + 36 * g.n + 31
  set wsR := ob + 41 * g.n + 41
  set bfs6 := ob + 55 * g.n + 52
  set s0 : Memory.State := ⟨s.mem, ob + (60 * g.n + 62)⟩
  set s1 := (Memory.spec 0).clientState s0 (initDiscretePart (g.n, p0))
  set qb := (Memory.spec 0).clientResult s1
    (shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)), (p0, bfs1)))
  set s2 := (Memory.spec 0).clientState s1
    (shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)), (p0, bfs1)))
  set s3 := (Memory.spec 0).clientState s2 (copyRange ((bfs1, pB), g.n))
  set s4 := (Memory.spec 0).clientState s3 (buildPartitionProg ((g.n, pB), auxB))
  set r0 := (Memory.spec 0).clientResult s4
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (pB, bfs2)))
  set s5 := (Memory.spec 0).clientState s4
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (pB, bfs2)))
  set s6 := (Memory.spec 0).clientState s5
    (forestToPartProg ((g.n, r0), ((bfs2 + 3 * g.n, bfs2 + 4 * g.n), (p0, wsR0))))
  set r1 := (Memory.spec 0).clientResult s6
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (wsR0 + 10 * g.n + 11, bfs4)))
  set s7 := (Memory.spec 0).clientState s6
    (shrunkBfsProg (((g.n, g.mR), (5, 6 + g.n)), (wsR0 + 10 * g.n + 11, bfs4)))
  -- Step 1: discrete partition `p0`, blue forest `F_b`, and partition `P_b`.
  obtain ⟨_, hpart0, hpres1⟩ := initDiscretePart_spec g.n p0 s0
  have hcsrB_1 : SymCSRAt g.n g.mB (g.blueSimpleGraph hv) (6 + g.n + g.mR) (7 + 2 * g.n + g.mR)
      s1.mem :=
    symCSRAt_congr (g.symCSRAt_blue_encodeK hv k)
      (fun u hu ↦ hpres1 _ (Or.inl (by omega))) (fun e he ↦ hpres1 _ (Or.inl (by omega)))
  have hbfs1 := shrunkBfsProg_spec (outBase := bfs1) (F_in := (⊥ : SimpleGraph (Fin g.n)))
    (rootIn := id) isAcyclic_bot bot_reachable_iff_id
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hcsrB_1 hpart0
  obtain ⟨_, _, _, hFb_le, _, hFb_card, hFb_acyc, hFb_reach,
    ⟨rootB, hrootB_idem, hrootB_mem, hrootB_reach⟩, hpres2⟩ := hbfs1
  simp only [bot_sup_eq] at hFb_acyc hFb_reach hrootB_reach
  set Fb := edgeArrayGraph g.n qb (bfs1 + 3 * g.n) (bfs1 + 4 * g.n) s2.mem
  change Fb ≤ g.blueSimpleGraph hv at hFb_le
  change Fb.edgeSet.ncard = qb at hFb_card
  change Fb.IsAcyclic at hFb_acyc
  change Fb.Reachable = (g.blueSimpleGraph hv).Reachable at hFb_reach
  obtain ⟨_, hcopy3, hpres3⟩ := copyRange_spec bfs1 pB g.n (Or.inr (by omega)) s2
  have hrootB_s3 : ∀ v : Fin g.n, s3.mem (pB + v.1) = (rootB v).1 := fun v ↦
    (hcopy3 v.1 v.2).trans (hrootB_mem v)
  obtain ⟨_, hpartB, hpres4⟩ := buildPartitionProg_spec (auxBase := auxB) rootB hrootB_idem
    (Or.inl (by omega)) hrootB_s3
  have hpres_low4 : ∀ a < p0, s4.mem a = s.mem a := fun a ha ↦
    (hpres4 a (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((hpres3 a (Or.inl (by omega))).trans
        ((hpres2 a (Or.inl (by omega))).trans (hpres1 a (Or.inl (by omega)))))
  have hcsrR_4 : SymCSRAt g.n g.mR (g.redSimpleGraph hv) 5 (6 + g.n) s4.mem :=
    symCSRAt_congr (g.symCSRAt_red_encodeK hv k)
      (fun u hu ↦ hpres_low4 _ (by omega)) (fun e he ↦ hpres_low4 _ (by omega))
  -- Step 2: red cross edges `R_0` over `F_b` / `P_b`.
  have hFb_root : ∀ u v : Fin g.n, Fb.Reachable u v ↔ rootB u = rootB v := fun u v ↦ by
    rw [hrootB_reach u v, hFb_reach]
  have hbfs2 := shrunkBfsProg_spec (outBase := bfs2) (F_in := Fb) (rootIn := rootB) hFb_acyc
    hFb_root (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hcsrR_4 hpartB
  obtain ⟨_, hr0_le, hr0_val, hR0_le, hFbR0_disj, hR0_card, hFbR0_acyc, hFbR0_reach, _, hpres5⟩ :=
    hbfs2
  change r0 ≤ g.n at hr0_le
  set R0 := edgeArrayGraph g.n r0 (bfs2 + 3 * g.n) (bfs2 + 4 * g.n) s5.mem
  change ∀ e < r0, s5.mem (bfs2 + 3 * g.n + e) < g.n ∧ s5.mem (bfs2 + 4 * g.n + e) < g.n ∧
    s5.mem (bfs2 + 3 * g.n + e) ≠ s5.mem (bfs2 + 4 * g.n + e) at hr0_val
  change R0 ≤ g.redSimpleGraph hv at hR0_le
  change Disjoint Fb.edgeSet R0.edgeSet at hFbR0_disj
  change R0.edgeSet.ncard = r0 at hR0_card
  change (Fb ⊔ R0).IsAcyclic at hFbR0_acyc
  change (Fb ⊔ R0).Reachable = (Fb ⊔ g.redSimpleGraph hv).Reachable at hFbR0_reach
  -- Deduce `r0 = g.n - 1 - blueForestSize`.
  have hFbR0_reach_G : (Fb ⊔ R0).Reachable = (g.toSimpleGraph hv).Reachable := by
    rw [hFbR0_reach]
    ext u v
    constructor
    · exact fun hr ↦ hr.mono (sup_le (hFb_le.trans le_sup_right) le_sup_left)
    · intro hr
      obtain ⟨p⟩ := hr
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
        refine Reachable.trans ?_ ih
        rw [g.toSimpleGraph_adj hv] at hab
        rcases hab with hR | hB
        · exact (show (g.redSimpleGraph hv).Adj a b from hR).reachable.mono le_sup_right
        · exact (hFb_reach.symm ▸ (show (g.blueSimpleGraph hv).Adj a b from hB).reachable).mono
            le_sup_left
  have hFbR0_st : (g.toSimpleGraph hv).IsSpanningTree (Fb ⊔ R0) :=
    isSpanningTree_of_acyclic_reach_connected hconn
      (sup_le (hFb_le.trans le_sup_right) (hR0_le.trans le_sup_left)) hFbR0_acyc hFbR0_reach_G
  have hqb_eq : qb = blueForestSize (g.toSimpleGraph hv) (g.redEdgeSet hv) := by
    have hc := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFb_acyc hFb_reach
    rw [hFb_card, Nat.card_fin] at hc
    rw [blueForestSize_eq, Nat.card_fin, blueComponentCount_eq, g.blueGraph_toSimpleGraph hv]
    omega
  have hr0_eq : qb + r0 = g.n - 1 := by
    have h1 := hFbR0_st.2.ncard_edgeSet_add_one
    have h2 := Set.ncard_union_eq hFbR0_disj (Set.toFinite _) (Set.toFinite _)
    rw [← edgeSet_sup, hFb_card, hR0_card] at h2
    rw [Nat.card_fin] at h1
    omega
  -- Step 3: partition `P_{R_0}` of `R_0`, then red extension `R_1` over `P_{R_0}`.
  have hpart0_5 : PartitionAt g.n p0 id s5.mem :=
    partitionAt_congr hpart0 (fun j hj ↦
      (hpres5 _ (Or.inl (by omega))).trans
        ((hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
          ((hpres3 _ (Or.inl (by omega))).trans (hpres2 _ (Or.inl (by omega))))))
  obtain ⟨_, ⟨rootR0, hpartR0, hrootR0_reach⟩, hpres6⟩ :=
    forestToPartProg_spec (ws := wsR0) hr0_le (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) hr0_val hpart0_5
  have hcsrR_6 : SymCSRAt g.n g.mR (g.redSimpleGraph hv) 5 (6 + g.n) s6.mem :=
    symCSRAt_congr hcsrR_4
      (fun u hu ↦ (hpres6 _ (Or.inl (by omega))).trans (hpres5 _ (Or.inl (by omega))))
      (fun e he ↦ (hpres6 _ (Or.inl (by omega))).trans (hpres5 _ (Or.inl (by omega))))
  have hR0_acyc : R0.IsAcyclic := hFbR0_acyc.anti le_sup_right
  have hR0_root : ∀ u v : Fin g.n, R0.Reachable u v ↔ rootR0 u = rootR0 v := fun u v ↦
    (hrootR0_reach u v).symm
  have hbfs4 := shrunkBfsProg_spec (outBase := bfs4) (F_in := R0) (rootIn := rootR0) hR0_acyc
    hR0_root (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hcsrR_6 hpartR0
  obtain ⟨_, hr1_le, hr1_val, hR1_le, hR01_disj, hR1_card, hR01_acyc, hR01_reach, _, hpres7⟩ :=
    hbfs4
  change r1 ≤ g.n at hr1_le
  set R1 := edgeArrayGraph g.n r1 (bfs4 + 3 * g.n) (bfs4 + 4 * g.n) s7.mem
  change ∀ e < r1, s7.mem (bfs4 + 3 * g.n + e) < g.n ∧ s7.mem (bfs4 + 4 * g.n + e) < g.n ∧
    s7.mem (bfs4 + 3 * g.n + e) ≠ s7.mem (bfs4 + 4 * g.n + e) at hr1_val
  change R1 ≤ g.redSimpleGraph hv at hR1_le
  change Disjoint R0.edgeSet R1.edgeSet at hR01_disj
  change R1.edgeSet.ncard = r1 at hR1_card
  change (R0 ⊔ R1).IsAcyclic at hR01_acyc
  change (R0 ⊔ R1).Reachable = (R0 ⊔ g.redSimpleGraph hv).Reachable at hR01_reach
  rw [sup_eq_right.mpr hR0_le] at hR01_reach
  have hr01_eq : r0 + r1 = redForestSize (g.toSimpleGraph hv) (g.redEdgeSet hv) := by
    have hc := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hR01_acyc hR01_reach
    have hu := Set.ncard_union_eq hR01_disj (Set.toFinite _) (Set.toFinite _)
    rw [← edgeSet_sup, hR0_card, hR1_card] at hu
    rw [hu, Nat.card_fin] at hc
    rw [redForestSize_eq, Nat.card_fin, redComponentCount_eq, g.redGraph_toSimpleGraph hv]
    omega
  have hr01_le_n : r0 + r1 ≤ g.n := by
    rw [hr01_eq, redForestSize_eq, Nat.card_fin]; exact Nat.sub_le _ _
  -- Equivalence with `ExistsKRedSpanningTree`.
  have hex_iff : (r0 ≤ k ∧ k ≤ r0 + r1) ↔
      ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k := by
    rw [existsKRedSpanningTree_iff_repaired hconn, condition1_iff_le_redForestSize,
      repairedCondition2_iff, Nat.card_fin, ← hr01_eq, ← hqb_eq]
    omega
  -- Split on whether `r0 ≤ k ∧ k ≤ r0 + r1`.
  by_cases hcond : r0 ≤ k ∧ k ≤ r0 + r1
  · obtain ⟨hr0k, hkr01⟩ := hcond
    have hkn : k ≤ g.n := by omega
    -- Step 4: copy `R_0` and `R_1[0..k - r0)` into `(ob, ob + g.n)`.
    set s8 := (Memory.spec 0).clientState s7 (copyRange ((bfs2 + 3 * g.n, ob), r0))
    set s9 := (Memory.spec 0).clientState s8 (copyRange ((bfs2 + 4 * g.n, ob + g.n), r0))
    set s10 := (Memory.spec 0).clientState s9 (copyRange ((bfs4 + 3 * g.n, ob + r0), k - r0))
    set s11 := (Memory.spec 0).clientState s10
      (copyRange ((bfs4 + 4 * g.n, ob + g.n + r0), k - r0))
    obtain ⟨_, hcp8, hpr8⟩ := copyRange_spec (bfs2 + 3 * g.n) ob r0 (Or.inl (by omega)) s7
    obtain ⟨_, hcp9, hpr9⟩ := copyRange_spec (bfs2 + 4 * g.n) (ob + g.n) r0 (Or.inl (by omega)) s8
    obtain ⟨_, hcp10, hpr10⟩ := copyRange_spec (bfs4 + 3 * g.n) (ob + r0) (k - r0)
      (Or.inl (by omega)) s9
    obtain ⟨_, hcp11, hpr11⟩ := copyRange_spec (bfs4 + 4 * g.n) (ob + g.n + r0) (k - r0)
      (Or.inl (by omega)) s10
    have hR0_s7 : ∀ i < r0, s7.mem (bfs2 + 3 * g.n + i) = s5.mem (bfs2 + 3 * g.n + i) ∧
        s7.mem (bfs2 + 4 * g.n + i) = s5.mem (bfs2 + 4 * g.n + i) := fun i hi ↦
      ⟨(hpres7 _ (Or.inl (by omega))).trans (hpres6 _ (Or.inl (by omega))),
       (hpres7 _ (Or.inl (by omega))).trans (hpres6 _ (Or.inl (by omega)))⟩
    have hR_arr0 : ∀ i < r0, s11.mem (ob + i) = s5.mem (bfs2 + 3 * g.n + i) ∧
        s11.mem (ob + g.n + i) = s5.mem (bfs2 + 4 * g.n + i) := fun i hi ↦
      ⟨(hpr11 _ (Or.inl (by omega))).trans
          ((hpr10 _ (Or.inl (by omega))).trans
            ((hpr9 _ (Or.inl (by omega))).trans ((hcp8 i hi).trans (hR0_s7 i hi).1))),
       (hpr11 _ (Or.inl (by omega))).trans
          ((hpr10 _ (Or.inr (by omega))).trans
            ((hcp9 i hi).trans ((hpr8 _ (Or.inr (by omega))).trans (hR0_s7 i hi).2)))⟩
    have hR_arr1 : ∀ i < k - r0,
        s11.mem (ob + (r0 + i)) = s7.mem (bfs4 + 3 * g.n + i) ∧
        s11.mem (ob + g.n + (r0 + i)) = s7.mem (bfs4 + 4 * g.n + i) := by
      intro i hi
      refine ⟨(hpr11 _ (Or.inl (by omega))).trans ?_, ?_⟩
      · rw [← Nat.add_assoc]
        exact (hcp10 i hi).trans ((hpr9 _ (Or.inr (by omega))).trans (hpr8 _ (Or.inr (by omega))))
      · rw [← Nat.add_assoc]
        exact (hcp11 i hi).trans ((hpr10 _ (Or.inr (by omega))).trans
          ((hpr9 _ (Or.inr (by omega))).trans (hpr8 _ (Or.inr (by omega)))))
    have hR_val : ∀ i < k, s11.mem (ob + i) < g.n ∧ s11.mem (ob + g.n + i) < g.n ∧
        s11.mem (ob + i) ≠ s11.mem (ob + g.n + i) := fun i hi ↦ by
      by_cases hlt : i < r0
      · obtain ⟨h1, h2⟩ := hR_arr0 i hlt; rw [h1, h2]; exact hr0_val i hlt
      · have hj : i - r0 < k - r0 := by omega
        obtain ⟨h1, h2⟩ := hR_arr1 (i - r0) hj
        rw [show r0 + (i - r0) = i by omega] at h1 h2
        rw [h1, h2]; exact hr1_val (i - r0) (by omega)
    set R1' := edgeArrayGraph g.n (k - r0) (bfs4 + 3 * g.n) (bfs4 + 4 * g.n) s7.mem
    set R := edgeArrayGraph g.n k ob (ob + g.n) s11.mem
    have hR_eq : R = R0 ⊔ R1' := by
      have h := edgeArrayGraph_append (n := g.n) (e₁ := r0) (e₂ := k - r0)
        (outU := ob) (outV := ob + g.n)
        (u₁ := bfs2 + 3 * g.n) (v₁ := bfs2 + 4 * g.n)
        (u₂ := bfs4 + 3 * g.n) (v₂ := bfs4 + 4 * g.n)
        hR_arr0 hR_arr1
      rwa [Nat.add_sub_of_le hr0k] at h
    have hR1'_le : R1' ≤ R1 := fun a b hab ↦ by
      rw [edgeArrayGraph_adj_iff] at hab ⊢
      obtain ⟨hne, i, hi, hdir⟩ := hab
      exact ⟨hne, i, by omega, hdir⟩
    have hR1'_card : R1'.edgeSet.ncard = k - r0 :=
      ncard_edgeSet_edgeArrayGraph_prefix (by omega) hR1_card
    have hR_card : R.edgeSet.ncard = k := by
      rw [hR_eq, edgeSet_sup, Set.ncard_union_eq (hR01_disj.mono_right (edgeSet_mono hR1'_le))
        (Set.toFinite _) (Set.toFinite _), hR0_card, hR1'_card]
      omega
    have hR_le_Gr : R ≤ g.redSimpleGraph hv := by
      rw [hR_eq]; exact sup_le hR0_le (hR1'_le.trans hR1_le)
    have hR_acyc : R.IsAcyclic := by
      rw [hR_eq]; exact hR01_acyc.anti (sup_le_sup_left hR1'_le R0)
    -- Step 5: partition `P_R` of `R`, then blue completion `B` over `P_R`.
    have hpart0_11 : PartitionAt g.n p0 id s11.mem :=
      partitionAt_congr hpart0_5 (fun j hj ↦
        (hpr11 _ (Or.inr (by omega))).trans
          ((hpr10 _ (Or.inr (by omega))).trans
            ((hpr9 _ (Or.inr (by omega))).trans
              ((hpr8 _ (Or.inr (by omega))).trans
                ((hpres7 _ (Or.inl (by omega))).trans (hpres6 _ (Or.inl (by omega))))))))
    set s12 := (Memory.spec 0).clientState s11
      (forestToPartProg ((g.n, k), ((ob, ob + g.n), (p0, wsR))))
    obtain ⟨_, ⟨rootR, hpartR, hrootR_reach⟩, hpres12⟩ :=
      forestToPartProg_spec (ws := wsR) hkn (Or.inl (by omega)) (Or.inl (by omega))
        (Or.inl (by omega)) hR_val hpart0_11
    have hcsrB_12 : SymCSRAt g.n g.mB (g.blueSimpleGraph hv) (6 + g.n + g.mR) (7 + 2 * g.n + g.mR)
        s12.mem :=
      symCSRAt_congr hcsrB_1
        (fun u hu ↦ (hpres12 _ (Or.inl (by omega))).trans
          ((hpr11 _ (Or.inl (by omega))).trans
            ((hpr10 _ (Or.inl (by omega))).trans
              ((hpr9 _ (Or.inl (by omega))).trans
                ((hpr8 _ (Or.inl (by omega))).trans
                  ((hpres7 _ (Or.inl (by omega))).trans
                    ((hpres6 _ (Or.inl (by omega))).trans
                      ((hpres5 _ (Or.inl (by omega))).trans
                        ((hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
                          ((hpres3 _ (Or.inl (by omega))).trans
                            (hpres2 _ (Or.inl (by omega)))))))))))))
        (fun e he ↦ (hpres12 _ (Or.inl (by omega))).trans
          ((hpr11 _ (Or.inl (by omega))).trans
            ((hpr10 _ (Or.inl (by omega))).trans
              ((hpr9 _ (Or.inl (by omega))).trans
                ((hpr8 _ (Or.inl (by omega))).trans
                  ((hpres7 _ (Or.inl (by omega))).trans
                    ((hpres6 _ (Or.inl (by omega))).trans
                      ((hpres5 _ (Or.inl (by omega))).trans
                        ((hpres4 _ (Or.inl (by omega)) (Or.inl (by omega))).trans
                          ((hpres3 _ (Or.inl (by omega))).trans
                            (hpres2 _ (Or.inl (by omega)))))))))))))
    set bCnt := (Memory.spec 0).clientResult s12
      (shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)),
        (wsR + 10 * g.n + 11, bfs6)))
    set s13 := (Memory.spec 0).clientState s12
      (shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)),
        (wsR + 10 * g.n + 11, bfs6)))
    have hR_root : ∀ u v : Fin g.n, R.Reachable u v ↔ rootR u = rootR v := fun u v ↦
      (hrootR_reach u v).symm
    have hbfs6 := shrunkBfsProg_spec (outBase := bfs6) (F_in := R) (rootIn := rootR) hR_acyc
      hR_root (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) hcsrB_12 hpartR
    obtain ⟨_, hbCnt_le, _, hB_le, hRB_disj, hB_card, hT_acyc, hT_reach, _, hpres13⟩ := hbfs6
    change bCnt ≤ g.n at hbCnt_le
    set B := edgeArrayGraph g.n bCnt (bfs6 + 3 * g.n) (bfs6 + 4 * g.n) s13.mem
    change B ≤ g.blueSimpleGraph hv at hB_le
    change Disjoint R.edgeSet B.edgeSet at hRB_disj
    change B.edgeSet.ncard = bCnt at hB_card
    change (R ⊔ B).IsAcyclic at hT_acyc
    change (R ⊔ B).Reachable = (R ⊔ g.blueSimpleGraph hv).Reachable at hT_reach
    -- `R ⊔ B` is a `k`-red spanning tree of `g`!
    have hT_reach_G : (R ⊔ B).Reachable = (g.toSimpleGraph hv).Reachable := by
      rw [hT_reach]
      ext u v
      constructor
      · exact fun hr ↦ hr.mono (sup_le (hR_le_Gr.trans le_sup_left) le_sup_right)
      · intro hr
        have h1 : (Fb ⊔ R0).Reachable u v := hFbR0_reach_G.symm ▸ hr
        exact h1.mono (sup_le (hFb_le.trans le_sup_right)
          ((le_sup_left.trans hR_eq.symm.le).trans le_sup_left))
    have hT_st : (g.toSimpleGraph hv).IsSpanningTree (R ⊔ B) :=
      isSpanningTree_of_acyclic_reach_connected hconn
        (sup_le (hR_le_Gr.trans le_sup_left) (hB_le.trans le_sup_right)) hT_acyc hT_reach_G
    have hkb_sum : k + bCnt = g.n - 1 := by
      have h1 := hT_st.2.ncard_edgeSet_add_one
      have h2 := Set.ncard_union_eq hRB_disj (Set.toFinite _) (Set.toFinite _)
      rw [← edgeSet_sup, hR_card, hB_card] at h2
      rw [Nat.card_fin] at h1
      omega
    have hkb_le : k + bCnt ≤ g.n := by omega
    have hT_kred : IsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k (R ⊔ B) := by
      rw [isKRedSpanningTree_iff]
      refine ⟨hT_st, ?_⟩
      rw [redEdgeCount_eq_ncard_inter]
      have hinter : (R ⊔ B).edgeSet ∩ g.redEdgeSet hv = R.edgeSet := by
        ext e
        simp only [edgeSet_sup, Set.mem_inter_iff, Set.mem_union]
        constructor
        · rintro ⟨h1 | h2, hR⟩
          · exact h1
          · exact (Set.disjoint_left.mp (g.disjoint_red_blue_edgeSet hv) hR
              (edgeSet_mono hB_le h2)).elim
        · intro h1; exact ⟨Or.inl h1, edgeSet_mono hR_le_Gr h1⟩
      rw [hinter, hR_card]
    -- Final copy of `B` into `(ob + k, ob + g.n + k)`.
    set s14 := (Memory.spec 0).clientState s13 (copyRange ((bfs6 + 3 * g.n, ob + k), bCnt))
    set s15 := (Memory.spec 0).clientState s14 (copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bCnt))
    obtain ⟨_, hcp14, hpr14⟩ := copyRange_spec (bfs6 + 3 * g.n) (ob + k) bCnt
      (Or.inl (by omega)) s13
    obtain ⟨_, hcp15, hpr15⟩ := copyRange_spec (bfs6 + 4 * g.n) (ob + g.n + k) bCnt
      (Or.inl (by omega)) s14
    have hr0_le' : r0 ≤ g.n := hr0_le
    have hr1_le' : r1 ≤ g.n := hr1_le
    have hbCnt_le' : bCnt ≤ g.n := hbCnt_le
    have hres_1 :
        (Memory.spec 0).clientResult s (kRedConstructProg ((g.n, g.mR), (g.mB, k))) = 1 := by
      unfold kRedConstructProg kRedFinishProg; dsimp only
      simp only [clientResult_bind, clientResult_allocDirty]
      change (Memory.spec 0).clientResult s7 (if r0 ≤ g.n then if r1 ≤ g.n then if r0 ≤ k then
        if k ≤ r0 + r1 then if k ≤ g.n then
          copyRange ((bfs2 + 3 * g.n, ob), r0) >>= fun _ ↦
          copyRange ((bfs2 + 4 * g.n, ob + g.n), r0) >>= fun _ ↦
          copyRange ((bfs4 + 3 * g.n, ob + r0), k - r0) >>= fun _ ↦
          copyRange ((bfs4 + 4 * g.n, ob + g.n + r0), k - r0) >>= fun _ ↦
          forestToPartProg ((g.n, k), ((ob, ob + g.n), (p0, wsR))) >>= fun _ ↦
          shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)),
            (wsR + 10 * g.n + 11, bfs6)) >>= fun bC ↦
            if bC ≤ g.n then if k + bC ≤ g.n then
              copyRange ((bfs6 + 3 * g.n, ob + k), bC) >>= fun _ ↦
              copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bC) >>= fun _ ↦ pure 1
            else pure 0 else pure 0
        else pure 0 else pure 0 else pure 0 else pure 0 else pure 0) = 1
      simp only [hr0_le', hr1_le', hr0k, hkr01, hkn, ↓reduceIte, clientResult_bind]
      change (Memory.spec 0).clientResult s13 (if bCnt ≤ g.n then if k + bCnt ≤ g.n then
        copyRange ((bfs6 + 3 * g.n, ob + k), bCnt) >>= fun _ ↦
        copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bCnt) >>= fun _ ↦ pure 1
        else pure 0 else pure 0) = 1
      simp only [hbCnt_le', hkb_le, ↓reduceIte, clientResult_bind, clientResult_pure]
    have hst_15 : (Memory.spec 0).clientState s (kRedConstructProg ((g.n, g.mR), (g.mB, k))) =
        s15 := by
      unfold kRedConstructProg kRedFinishProg; dsimp only
      rw [clientState_bind, clientState_allocDirty, clientResult_allocDirty]
      repeat rw [clientState_bind]
      change (Memory.spec 0).clientState s7 (if r0 ≤ g.n then if r1 ≤ g.n then if r0 ≤ k then
        if k ≤ r0 + r1 then if k ≤ g.n then
          copyRange ((bfs2 + 3 * g.n, ob), r0) >>= fun _ ↦
          copyRange ((bfs2 + 4 * g.n, ob + g.n), r0) >>= fun _ ↦
          copyRange ((bfs4 + 3 * g.n, ob + r0), k - r0) >>= fun _ ↦
          copyRange ((bfs4 + 4 * g.n, ob + g.n + r0), k - r0) >>= fun _ ↦
          forestToPartProg ((g.n, k), ((ob, ob + g.n), (p0, wsR))) >>= fun _ ↦
          shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)),
            (wsR + 10 * g.n + 11, bfs6)) >>= fun bC ↦
            if bC ≤ g.n then if k + bC ≤ g.n then
              copyRange ((bfs6 + 3 * g.n, ob + k), bC) >>= fun _ ↦
              copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bC) >>= fun _ ↦ pure 1
            else pure 0 else pure 0
        else pure 0 else pure 0 else pure 0 else pure 0 else pure 0) = s15
      simp only [hr0_le', hr1_le', hr0k, hkr01, hkn, ↓reduceIte]
      repeat rw [clientState_bind]
      change (Memory.spec 0).clientState s13 (if bCnt ≤ g.n then if k + bCnt ≤ g.n then
        copyRange ((bfs6 + 3 * g.n, ob + k), bCnt) >>= fun _ ↦
        copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bCnt) >>= fun _ ↦ pure 1
        else pure 0 else pure 0) = s15
      simp only [hbCnt_le', hkb_le, ↓reduceIte]
      repeat rw [clientState_bind]
      rw [clientState_pure]
    have hgraph_eq : edgeArrayGraph g.n (g.n - 1) ob (ob + g.n) s15.mem = R ⊔ B := by
      rw [← hkb_sum]
      refine edgeArrayGraph_append (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · exact ⟨(hpr15 _ (Or.inl (by omega))).trans
            ((hpr14 _ (Or.inl (by omega))).trans
              ((hpres13 _ (Or.inl (by omega))).trans (hpres12 _ (Or.inl (by omega))))),
          (hpr15 _ (Or.inl (by omega))).trans
            ((hpr14 _ (Or.inr (by omega))).trans
              ((hpres13 _ (Or.inl (by omega))).trans (hpres12 _ (Or.inl (by omega)))))⟩
      · exact ⟨(hpr15 _ (Or.inl (by omega))).trans (by rw [← Nat.add_assoc]; exact hcp14 i hi),
          by rw [← Nat.add_assoc]; exact (hcp15 i hi).trans (hpr14 _ (Or.inr (by omega)))⟩
    dsimp only
    rw [hres_1, hst_15, ← hob_len, hgraph_eq]
    exact ⟨Or.inr rfl, ⟨fun _ ↦ hex_iff.mp ⟨hr0k, hkr01⟩, fun _ ↦ rfl⟩, fun _ ↦ hT_kred⟩
  · -- Condition fails: program returns `0`.
    have hr0_le' : r0 ≤ g.n := hr0_le
    have hr1_le' : r1 ≤ g.n := hr1_le
    have hres_0 :
        (Memory.spec 0).clientResult s (kRedConstructProg ((g.n, g.mR), (g.mB, k))) = 0 := by
      unfold kRedConstructProg kRedFinishProg; dsimp only
      simp only [clientResult_bind, clientResult_allocDirty]
      change (Memory.spec 0).clientResult s7 (if r0 ≤ g.n then if r1 ≤ g.n then if r0 ≤ k then
        if k ≤ r0 + r1 then if k ≤ g.n then
          copyRange ((bfs2 + 3 * g.n, ob), r0) >>= fun _ ↦
          copyRange ((bfs2 + 4 * g.n, ob + g.n), r0) >>= fun _ ↦
          copyRange ((bfs4 + 3 * g.n, ob + r0), k - r0) >>= fun _ ↦
          copyRange ((bfs4 + 4 * g.n, ob + g.n + r0), k - r0) >>= fun _ ↦
          forestToPartProg ((g.n, k), ((ob, ob + g.n), (p0, wsR))) >>= fun _ ↦
          shrunkBfsProg (((g.n, g.mB), (6 + g.n + g.mR, 7 + 2 * g.n + g.mR)),
            (wsR + 10 * g.n + 11, bfs6)) >>= fun bC ↦
            if bC ≤ g.n then if k + bC ≤ g.n then
              copyRange ((bfs6 + 3 * g.n, ob + k), bC) >>= fun _ ↦
              copyRange ((bfs6 + 4 * g.n, ob + g.n + k), bC) >>= fun _ ↦ pure 1
            else pure 0 else pure 0
        else pure 0 else pure 0 else pure 0 else pure 0 else pure 0) = 0
      simp only [hr0_le', hr1_le', ↓reduceIte]
      by_cases h1 : r0 ≤ k
      · have h2 : ¬k ≤ r0 + r1 := fun h2 ↦ hcond ⟨h1, h2⟩
        simp [h1, h2, clientResult_pure]
      · simp [h1, clientResult_pure]
    dsimp only
    rw [hres_0]
    exact ⟨Or.inl rfl,
      ⟨fun h ↦ absurd h (by decide), fun hex ↦ (hcond (hex_iff.mpr hex)).elim⟩,
      fun h ↦ absurd h (by decide)⟩

/-- **Linear-time $k$-red spanning tree construction on the Word RAM** (repaired Section 3
algorithm): there exists a deterministic, `rand`-free, width-blind standard-basis Word-RAM program
running in `≤ C * (g.n + g.m + 1)` steps on every connected valid binary-weight CSR graph `g` and
every `k : ℕ` whose encoding fits the word width (`Fits w (g.wordBoundK k)`), halting with `1` if
and only if `ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k` (and `0` otherwise),
and whenever it halts with `1`, the `g.n - 1` edges written to memory at
`(outBase, outBase + g.n)` (where `outBase = (g.encodeK k).length + 1`) form a spanning tree `T`
satisfying `IsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k T`. -/
theorem kRedConstruct_wordRAM_linear_time :
    ∃ r C pc : ℕ, ∃ prog : Program .standard r, prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (g : BinaryGraphCSR) (hv : g.IsValid),
        (g.toSimpleGraph hv).Connected →
        ∀ (k w : ℕ), Fits w (g.wordBoundK k) →
        ∃ y steps outVal,
          Runs w prog (State.init (g.encodeK k)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt outVal ∧
          (outVal = 0 ∨ outVal = 1) ∧
          (outVal = 1 ↔ ExistsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k) ∧
          (outVal = 1 → IsKRedSpanningTree (g.toSimpleGraph hv) (g.redEdgeSet hv) k
            (edgeArrayGraph g.n (g.n - 1) ((g.encodeK k).length + 1)
              ((g.encodeK k).length + 1 + g.n) y.mem)) ∧
          steps + 1 ≤ C * (g.n + g.m + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw, frontier, out, hex⟩ :=
    kRedConstructProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C₀ * 470 + 1, pc, stripRand prog₀, isRandFree_stripRand prog₀,
    not_readsWidth_stripRand hnw, ?_⟩
  intro g hv hconn k w hfit
  have hlen := g.length_encodeK k
  have hfr_init : (Memory.State.init (g.encodeK k)).frontier = 2 * g.n + g.m + 7 := by
    change (g.encodeK k).length + 1 = _; omega
  have hlayout : ∀ j : Fin 4, (g.encodeK k).getD j.val 0 =
      WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)) ((g.n, g.mR), (g.mB, k)) j := by
    intro j; fin_cases j <;> rfl
  have hwb := g.wordBoundK_eq_add k
  have hm_eq := g.m_eq_add
  have hin := g.inputFits_encodeK k hfit
  have hwf := Memory.wellFormed_init hin (hfit.of_le (by omega))
  have hsafe : Fits w ((Memory.State.init (g.encodeK k)).frontier + 60 * g.n + 62) ∧
      Fits w (7 + 2 * g.n + g.mR + g.mB) ∧ Fits w (3 * g.n + g.mR) ∧ Fits w (3 * g.n + g.mB) := by
    rw [hfr_init]
    exact ⟨hfit.of_le (by omega), hfit.of_le (by omega),
      hfit.of_le (by omega), hfit.of_le (by omega)⟩
  have hvh := validHistory_kRedConstructProg (w := w) (n := g.n) (mR := g.mR) (mB := g.mB)
    (k := k) (s := Memory.State.init (g.encodeK k)) hwf (by rw [hfr_init]; omega) hsafe.1
  obtain ⟨y, steps, hrun, hhalt, hmem, _, hsteps⟩ :=
    hex w ((g.n, g.mR), (g.mB, k)) (g.encodeK k) hlayout
      (by change 4 ≤ (g.encodeK k).length; omega)
      (hfit.of_le (by omega)) hin hsafe hvh
  obtain ⟨h01, hiff, htree⟩ := kRedConstructProg_spec g hv hconn k
  set outVal := (Memory.spec 0).clientResult (Memory.State.init (g.encodeK k))
    (kRedConstructProg ((g.n, g.mR), (g.mB, k)))
  have hres_w : (Memory.spec w).clientResult (Memory.State.init (g.encodeK k))
      (kRedConstructProg ((g.n, g.mR), (g.mB, k))) = outVal := by
    change ((Memory.spec w).runClient _ _).1 = _; rw [runClient_width]
  have hmem_eq : y.mem = ((Memory.spec 0).clientState (Memory.State.init (g.encodeK k))
      (kRedConstructProg ((g.n, g.mR), (g.mB, k)))).mem := by
    have hm := congrArg Memory.State.mem hmem
    change y.mem = ((Memory.spec w).runClient _ _).2.1.mem at hm
    rwa [runClient_width] at hm
  have hcost : memoryCost (kRedConstructProg ((g.n, g.mR), (g.mB, k)))
      (Memory.State.init (g.encodeK k)) ≤ 466 * g.n + 32 * g.m + 78 := by
    have hc := memoryCost_kRedConstructProg_le ((g.n, g.mR), (g.mB, k))
      (Memory.State.init (g.encodeK k))
    dsimp only at hc; omega
  refine ⟨y, steps, outVal, runs_stripRand hrun, ?_, h01, hiff, ?_, ?_⟩
  · have hh := step_stripRand_of_halt hhalt
    rw [hres_w] at hh
    exact hh
  · intro h1; rw [hmem_eq]; exact htree h1
  · have hbound : memoryCost (kRedConstructProg ((g.n, g.mR), (g.mB, k)))
        (Memory.State.init (g.encodeK k)) + 0 + 1 ≤ 470 * (g.n + g.m + 1) := by omega
    have hmul := Nat.mul_le_mul_left C₀ hbound
    have h1 : 1 ≤ g.n + g.m + 1 := by omega
    nlinarith

/-! ### Unconditional non-degenerate joint-hypothesis witness for the Word-RAM algorithms -/

/-- Concrete `BinaryGraphCSR` encoding `K_4` with red edges `{0-1, 1-2}` and the remaining 4 edges
blue (`mR = 4`, `mB = 8`, `m = 12`). -/
def k4WitnessCSR : BinaryGraphCSR where
  n := 4
  adjR
    | 0 => [1]
    | 1 => [0, 2]
    | 2 => [1]
    | 3 => []
  adjB
    | 0 => [2, 3]
    | 1 => [3]
    | 2 => [0, 3]
    | 3 => [0, 1, 2]

/-- Unconditional non-degenerate joint-hypothesis witness for `binaryMST_wordRAM_linear_time`,
`binaryMaxST_wordRAM_linear_time`, `kRedDecide_wordRAM_linear_time`, and
`kRedConstruct_wordRAM_linear_time`: `k4WitnessCSR` is valid, connected, fits 16-bit words for
`k = 1`, and admits a `1`-red spanning tree. -/
theorem k4WitnessCSR_joint_nonvacuity :
    ∃ hv : k4WitnessCSR.IsValid,
      (k4WitnessCSR.toSimpleGraph hv).Connected ∧
      Fits 16 k4WitnessCSR.wordBound ∧
      Fits 16 (k4WitnessCSR.wordBoundK 1) ∧
      ExistsKRedSpanningTree (k4WitnessCSR.toSimpleGraph hv) (k4WitnessCSR.redEdgeSet hv) 1 := by
  have hv : k4WitnessCSR.IsValid := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u; fin_cases u <;> decide
    · intro u v; fin_cases u <;> fin_cases v <;> decide
    · intro u; fin_cases u <;> decide
    · intro u v; fin_cases u <;> fin_cases v <;> decide
    · intro u v; fin_cases u <;> fin_cases v <;> decide
  have : Nonempty (Fin k4WitnessCSR.n) := ⟨⟨0, by decide⟩⟩
  have hG : k4WitnessCSR.toSimpleGraph hv = ⊤ := by
    ext u v
    rw [k4WitnessCSR.toSimpleGraph_adj hv, top_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hconn : (k4WitnessCSR.toSimpleGraph hv).Connected := hG ▸ SimpleGraph.connected_top
  have hm : k4WitnessCSR.m = 12 := by
    rw [k4WitnessCSR.m_eq_add, k4WitnessCSR.mR_eq_csrOffset, k4WitnessCSR.mB_eq_csrOffset]
    simp [Cslib.Algorithms.WordRAM.DFS.csrOffset, k4WitnessCSR]
  have hfit1 : Fits 16 k4WitnessCSR.wordBound := by
    change k4WitnessCSR.wordBound < 2 ^ 16
    rw [k4WitnessCSR.wordBound_eq_mul, hm]; norm_num [k4WitnessCSR]
  have hfit2 : Fits 16 (k4WitnessCSR.wordBoundK 1) := by
    change k4WitnessCSR.wordBoundK 1 < 2 ^ 16
    rw [k4WitnessCSR.wordBoundK_eq_add, hm]; norm_num [k4WitnessCSR]
  have h1 : Condition1 (k4WitnessCSR.toSimpleGraph hv) (k4WitnessCSR.redEdgeSet hv) 1 := by
    rw [condition1_iff_le_redForestSize]
    obtain ⟨Fr, _, hFr_acyc, hFr_reach⟩ :=
      (redGraph (k4WitnessCSR.toSimpleGraph hv)
        (k4WitnessCSR.redEdgeSet hv)).exists_isAcyclic_reachable_eq_le
    have hFr_card := ncard_edgeSet_add_card_connectedComponent_of_spanningForest hFr_acyc hFr_reach
    have h01 : (redGraph (k4WitnessCSR.toSimpleGraph hv)
        (k4WitnessCSR.redEdgeSet hv)).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
      rw [k4WitnessCSR.redGraph_toSimpleGraph hv, k4WitnessCSR.redSimpleGraph_adj hv]; decide
    obtain ⟨w⟩ := hFr_reach ▸ h01.reachable
    have hne : Fr.edgeSet.Nonempty := by
      cases w with
      | cons hadj _ => exact ⟨_, Fr.mem_edgeSet.mpr hadj⟩
    have hpos : 0 < Fr.edgeSet.ncard := hne.ncard_pos (Set.toFinite _)
    rw [redForestSize_eq, redComponentCount_eq]; omega
  have h2 : RepairedCondition2 (k4WitnessCSR.toSimpleGraph hv) (k4WitnessCSR.redEdgeSet hv) 1 := by
    rw [repairedCondition2_iff, blueForestSize_eq, blueComponentCount_eq, Nat.card_fin]
    let Gb := blueGraph (k4WitnessCSR.toSimpleGraph hv) (k4WitnessCSR.redEdgeSet hv)
    have h3 : ∀ x : Fin k4WitnessCSR.n, Gb.Reachable ⟨3, by decide⟩ x := fun x ↦ by
      fin_cases x
      · exact (show Gb.Adj ⟨3, by decide⟩ ⟨0, by decide⟩ by
          dsimp only [Gb]; rw [k4WitnessCSR.blueGraph_toSimpleGraph hv,
            k4WitnessCSR.blueSimpleGraph_adj hv]; decide).reachable
      · exact (show Gb.Adj ⟨3, by decide⟩ ⟨1, by decide⟩ by
          dsimp only [Gb]; rw [k4WitnessCSR.blueGraph_toSimpleGraph hv,
            k4WitnessCSR.blueSimpleGraph_adj hv]; decide).reachable
      · exact (show Gb.Adj ⟨3, by decide⟩ ⟨2, by decide⟩ by
          dsimp only [Gb]; rw [k4WitnessCSR.blueGraph_toSimpleGraph hv,
            k4WitnessCSR.blueSimpleGraph_adj hv]; decide).reachable
      · exact Reachable.refl _
    have hcard : Nat.card Gb.ConnectedComponent = 1 :=
      Nat.card_eq_one_iff_exists.mpr ⟨Gb.connectedComponentMk ⟨3, by decide⟩, fun C ↦ by
        obtain ⟨v, rfl⟩ := C.exists_rep
        exact ConnectedComponent.sound (h3 v).symm⟩
    change 4 - 1 - 1 ≤ 4 - Nat.card Gb.ConnectedComponent
    omega
  refine ⟨hv, hconn, hfit1, hfit2, ?_⟩
  exact (existsKRedSpanningTree_iff_repaired hconn (k4WitnessCSR.redEdgeSet hv) 1).mpr ⟨h1, h2⟩

/-! ### Section 4 remark: Subset-Sum reduction to Exact-Weight Spanning Tree (`main.tex:137`) -/

/-- The `r`-triangle bouquet graph on `Fin (2 * r + 1)` sharing hub `0`: vertex `0` is adjacent
to every nonzero vertex, and `{2i + 1, 2i + 2}` is an edge for each `i : Fin r`. -/
def subsetSumGraph (r : ℕ) : SimpleGraph (Fin (2 * r + 1)) where
  Adj x y := x ≠ y ∧ (x.1 = 0 ∨ y.1 = 0 ∨ (x.1 - 1) / 2 = (y.1 - 1) / 2)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rcases h with h | h | h <;> simp [h]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Edge-weight function on `subsetSumGraph r` assigning weight `a i` to edge `s(0, 2i + 1)` and
weight `0` to all other edges. -/
def subsetSumWeight {r : ℕ} (a : Fin r → ℕ) : Sym2 (Fin (2 * r + 1)) → ℕ :=
  Sym2.lift
    ⟨fun x y ↦
        if h : x.1 = 0 ∧ y.1 % 2 = 1 then a ⟨y.1 / 2, by omega⟩
        else if h' : y.1 = 0 ∧ x.1 % 2 = 1 then a ⟨x.1 / 2, by omega⟩
        else 0,
      fun x y ↦ by dsimp only; split_ifs <;> first | rfl | omega⟩

/-- The `r`-triangle bouquet graph `subsetSumGraph r` is connected. -/
theorem connected_subsetSumGraph (r : ℕ) : (subsetSumGraph r).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 : ∀ x : Fin (2 * r + 1), (subsetSumGraph r).Reachable ⟨0, by omega⟩ x := fun x ↦ by
    by_cases hx : x = ⟨0, by omega⟩
    · rw [hx]
    · exact Adj.reachable ⟨fun h ↦ hx h.symm, Or.inl rfl⟩
  exact (h0 u).symm.trans (h0 v)

/-- **Section 4 Subset-Sum reduction** (`main.tex:137`): for any sequence of `r` nonnegative weights
`a : Fin r → ℕ` and target sum `M : ℕ`, there exists a subset `S ⊆ Fin r` with `∑ i ∈ S, a i = M`
if and only if the connected weighted graph `(subsetSumGraph r, subsetSumWeight a)` on `2r + 1`
vertices admits a spanning tree of total edge weight `M`. -/
theorem subsetSum_iff_exists_exactWeightSpanningTree {r : ℕ} (a : Fin r → ℕ) (M : ℕ) :
    (∃ S : Finset (Fin r), ∑ i ∈ S, a i = M) ↔
      ∃ T : SimpleGraph (Fin (2 * r + 1)),
        (subsetSumGraph r).IsSpanningTree T ∧ edgeWeightSum T (subsetSumWeight a) = M := by
  classical
  have hweight_sum : ∀ T : SimpleGraph (Fin (2 * r + 1)),
      edgeWeightSum T (subsetSumWeight a) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ T.Adj ⟨0, by omega⟩ ⟨2 * i.1 + 1, by omega⟩),
          a i := by
    intro T
    let emb : Fin r ↪ Sym2 (Fin (2 * r + 1)) :=
      ⟨fun i ↦ s(⟨0, by omega⟩, ⟨2 * i.1 + 1, by omega⟩), fun i j hij ↦ by
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h⟩ | ⟨h, _⟩
        · exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        · have := congrArg Fin.val h; dsimp only at this; omega⟩
    let S := Finset.univ.filter (fun i : Fin r ↦ T.Adj ⟨0, by omega⟩ ⟨2 * i.1 + 1, by omega⟩)
    rw [edgeWeightSum_eq_sum_edgeFinset]
    have hsub : S.map emb ⊆ T.edgeFinset := by
      intro e he
      rw [Finset.mem_map] at he
      obtain ⟨i, hi, rfl⟩ := he
      rw [Finset.mem_filter] at hi
      exact T.mem_edgeFinset.mpr hi.2
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change subsetSumWeight a s(⟨0, by omega⟩, ⟨2 * i.1 + 1, by omega⟩) = a i
      simp only [subsetSumWeight, Sym2.lift_mk]
      split_ifs with h1
      · congr 1; exact Fin.ext (by dsimp only; omega)
      · exact (h1 ⟨trivial, by omega⟩).elim
      · exact (h1 ⟨trivial, by omega⟩).elim
    · intro e he hnot
      induction e using Sym2.ind with
      | _ x y =>
        simp only [subsetSumWeight, Sym2.lift_mk]
        split_ifs with h1 h2
        · exfalso; apply hnot
          rw [Finset.mem_map]
          have hx0 : x = ⟨0, by omega⟩ := Fin.ext h1.1
          have hy1 : y = ⟨2 * (y.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          refine ⟨⟨y.1 / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← hx0, ← hy1]; exact T.mem_edgeFinset.mp he
          · change s(⟨0, by omega⟩, ⟨2 * (y.1 / 2) + 1, by omega⟩) = s(x, y)
            rw [← hx0, ← hy1]
        · exfalso; apply hnot
          rw [Finset.mem_map]
          have hy0 : y = ⟨0, by omega⟩ := Fin.ext h2.1
          have hx1 : x = ⟨2 * (x.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          refine ⟨⟨x.1 / 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [← hy0, ← hx1]; exact (T.mem_edgeFinset.mp he).symm
          · change s(⟨0, by omega⟩, ⟨2 * (x.1 / 2) + 1, by omega⟩) = s(x, y)
            rw [← hy0, ← hx1, Sym2.eq_swap]
        · rfl
  constructor
  · rintro ⟨S, hS⟩
    let par : Fin (2 * r + 1) → Fin (2 * r + 1) := fun x ↦
      if hx : x.1 = 0 then ⟨0, by omega⟩
      else if hev : x.1 % 2 = 0 then ⟨0, by omega⟩
      else if ⟨x.1 / 2, by omega⟩ ∈ S then ⟨0, by omega⟩
      else ⟨x.1 + 1, by omega⟩
    let depth : Fin (2 * r + 1) → ℕ := fun x ↦
      if hx : x.1 = 0 then 0
      else if hev : x.1 % 2 = 0 then 1
      else if ⟨x.1 / 2, by omega⟩ ∈ S then 1
      else 2
    have hpar_lt : ∀ x : Fin (2 * r + 1), x.1 ≠ 0 → depth (par x) < depth x := by
      intro x hx
      have hx' : x ≠ 0 := fun h ↦ hx (congrArg Fin.val h)
      by_cases hev : x.1 % 2 = 0
      · simp [par, depth, hx', hev]
      · by_cases hmem : (⟨x.1 / 2, by omega⟩ : Fin r) ∈ S
        · simp [par, depth, hx', hev, hmem]
        · have h2 : (x.1 + 1) % 2 = 0 := by omega
          have h1 : (⟨x.1 + 1, by omega⟩ : Fin (2 * r + 1)) ≠ 0 := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_zero] at hv
            omega
          simp [par, depth, hx', hev, hmem, h1, h2]
    let T : SimpleGraph (Fin (2 * r + 1)) :=
      { Adj := fun x y ↦ (x.1 ≠ 0 ∧ y = par x) ∨ (y.1 ≠ 0 ∧ x = par y)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ by
          rcases h with ⟨hx, heq⟩ | ⟨hx, heq⟩
          · have := hpar_lt x hx; rw [← heq] at this; omega
          · have := hpar_lt x hx; rw [← heq] at this; omega⟩ }
    have hT_le : T ≤ subsetSumGraph r := by
      intro x y hxy
      rcases hxy with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · refine ⟨fun h ↦ by have := hpar_lt x hx; rw [← h] at this; omega, ?_⟩
        dsimp only [par]; split_ifs
        · exact absurd ‹x.1 = 0› hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · right; right; dsimp only; omega
      · refine ⟨fun h ↦ by have := hpar_lt y hy; rw [h] at this; omega, ?_⟩
        dsimp only [par]; split_ifs
        · exact absurd ‹y.1 = 0› hy
        · exact Or.inl rfl
        · exact Or.inl rfl
        · right; right; dsimp only; omega
    have hT_reach0 : ∀ x : Fin (2 * r + 1), T.Reachable x ⟨0, by omega⟩ := by
      intro x
      have hgo : ∀ d (y : Fin (2 * r + 1)), depth y ≤ d → T.Reachable y ⟨0, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro y hy
          have hy0 : y.1 = 0 := by
            by_contra hne
            dsimp only [depth] at hy
            split_ifs at hy <;> omega
          have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
          rw [hy_eq]
        | succ d ih =>
          intro y hy
          by_cases hy0 : y.1 = 0
          · have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
            rw [hy_eq]
          · have hlt := hpar_lt y hy0
            have hadj : T.Adj y (par y) := Or.inl ⟨hy0, rfl⟩
            exact hadj.reachable.trans (ih (par y) (by omega))
      exact hgo (depth x) x le_rfl
    have hT_conn : T.Connected := Connected.mk fun u v ↦ (hT_reach0 u).trans (hT_reach0 v).symm
    have hT_edges : T.edgeFinset =
        (Finset.univ.erase (⟨0, by omega⟩ : Fin (2 * r + 1))).image fun x ↦ s(x, par x) := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_erase,
          Finset.mem_univ, and_true, T]
        constructor
        · rintro (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
          · exact ⟨x, fun h ↦ hx (congrArg Fin.val h), rfl⟩
          · exact ⟨y, fun h ↦ hy (congrArg Fin.val h), Sym2.eq_swap⟩
        · rintro ⟨z, hz, hze⟩
          have hz0 : z.1 ≠ 0 := fun h ↦ hz (Fin.ext h)
          rw [Sym2.eq_iff] at hze
          rcases hze with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hz0, rfl⟩
          · exact Or.inr ⟨hz0, rfl⟩
    have hT_card : T.edgeSet.ncard = 2 * r := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset, hT_edges, Finset.card_image_of_injOn]
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · intro x hx y hy hxy
        have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hy0 : y.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hy).1 (Fin.ext h)
        rw [Sym2.eq_iff] at hxy
        rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact h1
        · exfalso
          have hlt1 := hpar_lt x hx0
          have hlt2 := hpar_lt y hy0
          rw [h2] at hlt1; rw [← h1] at hlt2; omega
    have hT_tree : T.IsTree := by
      rw [isTree_iff_connected_and_card, Nat.card_coe_set_eq, hT_card, Nat.card_fin]
      exact ⟨hT_conn, rfl⟩
    have hpar_odd : ∀ i : Fin r, par ⟨2 * i.1 + 1, by omega⟩ =
        if i ∈ S then ⟨0, by omega⟩ else ⟨2 * i.1 + 2, by omega⟩ := fun i ↦ by
      have hdiv : (⟨(2 * i.1 + 1) / 2, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
      by_cases hi : i ∈ S <;> simp [par, hdiv, hi]
    refine ⟨T, ⟨hT_le, hT_tree⟩, ?_⟩
    rw [hweight_sum T, ← hS]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, hpar⟩)
      · exact absurd rfl h0
      · rw [hpar_odd i] at hpar
        split_ifs at hpar with hmem
        · exact hmem
        · have := congrArg Fin.val hpar; dsimp only at this; omega
    · intro hi
      refine Or.inr ⟨by omega, ?_⟩
      rw [hpar_odd i]
      simp only [hi, ↓reduceIte]
  · rintro ⟨T, _, hM⟩
    exact ⟨Finset.univ.filter (fun i : Fin r ↦ T.Adj ⟨0, by omega⟩ ⟨2 * i.1 + 1, by omega⟩),
      (hweight_sum T).symm.trans hM⟩

end Papers.arxiv_2401_07341

end
