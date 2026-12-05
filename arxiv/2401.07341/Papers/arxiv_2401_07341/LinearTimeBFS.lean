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

public import Papers.arxiv_2401_07341.LinearTimeCSR
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Node-Shrinking BFS Program and Word-RAM Realization

This module implements `shrunkBfsProg`, a unified `O(n + m)` Word-RAM `Memory.Prog` executing
breadth-first search on a symmetric CSR graph `H` with vertices contracted according to a
bucketed partition `PartitionAt` (implementing the node-shrinking traversal of Section 3,
`main.tex:125-135`).

## Main definitions

* `BfsCtx`: six-word parameter tuple `(((n, m), (offBase, edgeBase)), (inPartBase, outBase))`.
* `shrunkBfsStep`: single flat transition step of the node-shrinking BFS state machine.
* `writeNewRootsStep`: post-pass writing merged roots `newRoot[v] = superRoot[rootIn[v]] - 1`.
* `shrunkBfsProg`: complete `O(n + m)` node-shrinking BFS `Memory.Prog` returning the count of
  emitted cross edges.

## Main results

* `shrunkBfsProg_realizes`: exact-basis realization (`work = 0`).
* `memoryCost_shrunkBfsProg_le`: `≤ 52 * n + 16 * m + 11` memory-operation bound.
* `validHistory_shrunkBfsProg`: unconditional `ValidHistory` on any well-sized frontier.
* `shrunkBfsStep_*_spec` and `writeNewRoots_spec`: exact semantic transition lemmas consumed by
  the graph-theoretic correctness proof in `LinearTimeBFSSpec`.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-- Context type `(((n, m), (offBase, edgeBase)), (inPartBase, outBase))` for `shrunkBfsProg`.
The output/scratch block at `outBase` occupies `5 * n + 10` words:
* `outBase + 0 .. outBase + n - 1`: `newRoot`
* `outBase + n .. outBase + 2 * n - 1`: `superRoot` (`0` = unvisited, `c + 1` = component `c`)
* `outBase + 2 * n .. outBase + 3 * n - 1`: `queue` of visited `inPart` component roots
* `outBase + 3 * n .. outBase + 4 * n - 1`: `edgeU` of emitted cross edges
* `outBase + 4 * n .. outBase + 5 * n - 1`: `edgeV` of emitted cross edges
* `outBase + 5 * n + 0 .. + 9`: scalar state cells
  `scanV, head, tail, vPtr, vEnd, ePtr, eEnd, curU, curRoot, edgeCnt`. -/
abbrev BfsCtx : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

/-- One transition step of the node-shrinking BFS state machine. Every execution path begins with
memory reads so fixed control work is absorbed into `Realizes .exact` with `work = 0`. -/
def shrunkBfsStep (d : BfsCtx × Unit) : Memory.Prog Unit := do
  let ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), _) := d
  let ePtr ← Memory.read (outBase + 5 * n + 5)
  let eEnd ← Memory.read (outBase + 5 * n + 6)
  if ePtr < eEnd then
    if ePtr < m then
      Memory.write (outBase + 5 * n + 5) (ePtr + 1)
      let v ← Memory.read (edgeBase + ePtr)
      if v < n then
        let rv ← Memory.read (inPartBase + v)
        if rv < n then
          let sr ← Memory.read (outBase + n + rv)
          if sr = 0 then
            let curRoot ← Memory.read (outBase + 5 * n + 8)
            let curU ← Memory.read (outBase + 5 * n + 7)
            let tail ← Memory.read (outBase + 5 * n + 2)
            let edgeCnt ← Memory.read (outBase + 5 * n + 9)
            if curRoot < n ∧ tail < n ∧ edgeCnt < n ∧ curU < n then
              Memory.write (outBase + n + rv) (curRoot + 1)
              Memory.write (outBase + 2 * n + tail) rv
              Memory.write (outBase + 5 * n + 2) (tail + 1)
              Memory.write (outBase + 3 * n + edgeCnt) curU
              Memory.write (outBase + 4 * n + edgeCnt) v
              Memory.write (outBase + 5 * n + 9) (edgeCnt + 1)
  else
    let vPtr ← Memory.read (outBase + 5 * n + 3)
    let vEnd ← Memory.read (outBase + 5 * n + 4)
    if vPtr < vEnd then
      if vPtr < n then
        Memory.write (outBase + 5 * n + 3) (vPtr + 1)
        let u ← Memory.read (inPartBase + n + vPtr)
        if u < n then
          let e0 ← Memory.read (offBase + u)
          let e1 ← Memory.read (offBase + u + 1)
          if e0 ≤ e1 ∧ e1 ≤ m then
            Memory.write (outBase + 5 * n + 7) u
            Memory.write (outBase + 5 * n + 5) e0
            Memory.write (outBase + 5 * n + 6) e1
    else
      let head ← Memory.read (outBase + 5 * n + 1)
      let tail ← Memory.read (outBase + 5 * n + 2)
      if head < tail then
        if head < n then
          Memory.write (outBase + 5 * n + 1) (head + 1)
          let r ← Memory.read (outBase + 2 * n + head)
          if r < n then
            let vs ← Memory.read (inPartBase + 2 * n + r)
            let ve ← Memory.read (inPartBase + 3 * n + r)
            if vs ≤ ve ∧ ve ≤ n then
              Memory.write (outBase + 5 * n + 3) vs
              Memory.write (outBase + 5 * n + 4) ve
      else
        let scanV ← Memory.read (outBase + 5 * n)
        if scanV < n then
          Memory.write (outBase + 5 * n) (scanV + 1)
          let r ← Memory.read (inPartBase + scanV)
          if r < n then
            let sr ← Memory.read (outBase + n + r)
            if sr = 0 ∧ tail < n then
              Memory.write (outBase + n + r) (r + 1)
              Memory.write (outBase + 5 * n + 8) r
              Memory.write (outBase + 2 * n + tail) r
              Memory.write (outBase + 5 * n + 2) (tail + 1)

/-- Post-pass step computing `newRoot[i] := superRoot[inRoot[i]] - 1` for vertex `i`. -/
def writeNewRootsStep (d : BfsCtx × ℕ) : Memory.Prog ℕ := do
  let ((((n, _), (_, _)), (inPartBase, outBase)), i) := d
  let r ← Memory.read (inPartBase + i)
  if r < n then
    let sr ← Memory.read (outBase + n + r)
    if 0 < sr ∧ sr ≤ n then
      Memory.write (outBase + i) (sr - 1)
  pure (i + 1)

/-- Complete `O(n + m)` node-shrinking BFS program. Initializes `superRoot` and scalar cells to `0`,
runs `3 * n + m` steps of `shrunkBfsStep`, materializes `newRoot[0..n-1]`, and returns the number
of emitted cross edges. -/
def shrunkBfsProg (d : BfsCtx) : Memory.Prog ℕ := do
  let (((n, m), (_, _)), (_, outBase)) := d
  fillRange ((outBase + n, 0), n)
  fillRange ((outBase + 5 * n, 0), 10)
  let _ ← iterate shrunkBfsStep d (3 * n + m) ()
  let _ ← iterate writeNewRootsStep d n 0
  let edgeCnt ← Memory.read (outBase + 5 * n + 9)
  pure edgeCnt

/-! ### Exact-basis Word-RAM realization (`work = 0`) -/

private theorem shrunkBfsStep_realizes :
    Realizes .exact shrunkBfsStep (WordEncoding.encode (α := BfsCtx × Unit))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        Fits w (d.1.1.2.1 + d.1.1.1.1 + 1) ∧
        Fits w (d.1.1.2.2 + d.1.1.1.2) ∧
        Fits w (d.1.2.1 + 4 * d.1.1.1.1) ∧
        Fits w (d.1.2.2 + 5 * d.1.1.1.1 + 10))
      (fun _ _ ↦ 0) := by
  unfold shrunkBfsStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩, ⟨⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.1.of_le (by omega)
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem writeNewRootsStep_realizes :
    Realizes .exact writeNewRootsStep (WordEncoding.encode (α := BfsCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        d.2 < d.1.1.1.1 ∧
        Fits w (d.1.2.1 + 4 * d.1.1.1.1) ∧
        Fits w (d.1.2.2 + 5 * d.1.1.1.1 + 10))
      (fun _ _ ↦ 0) := by
  unfold writeNewRootsStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩, i⟩
    dsimp only at *
    first
      | omega
      | exact h.2.1.of_le (by omega)
      | exact h.2.2.of_le (by omega)

/-- Exact-basis realization of `shrunkBfsProg` with zero local work. -/
theorem shrunkBfsProg_realizes :
    Realizes .exact shrunkBfsProg (WordEncoding.encode (α := BfsCtx))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        Fits w (d.1.2.1 + d.1.1.1 + 1) ∧
        Fits w (d.1.2.2 + d.1.1.2) ∧
        Fits w (d.2.1 + 4 * d.1.1.1) ∧
        Fits w (d.2.2 + 5 * d.1.1.1 + 10) ∧
        Fits w (3 * d.1.1.1 + d.1.1.2))
      (fun _ _ ↦ 0) := by
  unfold shrunkBfsProg
  realize [fillRange_realizes, shrunkBfsStep_realizes, writeNewRootsStep_realizes]
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · exact h.2.2.2.1
  · exact h.2.2.2.2
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun _ _ _ ↦
        Fits w (d.1.2.1 + d.1.1.1 + 1) ∧ Fits w (d.1.2.2 + d.1.1.2) ∧
        Fits w (d.2.1 + 4 * d.1.1.1) ∧ Fits w (d.2.2 + 5 * d.1.1.1 + 10))
      ?_ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    intro _ _ _ hinv
    exact ⟨hinv, hinv⟩
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ ↦ i + rem = d.1.1.1 ∧
        Fits w (d.2.1 + 4 * d.1.1.1) ∧ Fits w (d.2.2 + 5 * d.1.1.1 + 10))
      ?_ ⟨Nat.zero_add _, h.2.2.1, h.2.2.2.1⟩
    intro rem i s ⟨hsum, h1, h2⟩
    refine ⟨⟨by dsimp only; omega, h1, h2⟩, ?_, h1, h2⟩
    dsimp only [writeNewRootsStep]
    rw [clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_pure]; omega
      · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega
  · rcases d with ⟨⟨⟨n, m⟩, ⟨offB, edgeB⟩⟩, ⟨inPB, outB⟩⟩; dsimp only at *
    exact h.2.2.2.1.of_le (by omega)

/-! ### Linear memory-operation bound -/

private theorem memoryCost_shrunkBfsStep_le (d : BfsCtx) (t : Memory.State) :
    memoryCost (shrunkBfsStep (d, ())) t ≤ 16 := by
  rcases d with ⟨⟨⟨n, m⟩, ⟨offBase, edgeBase⟩⟩, ⟨inPartBase, outBase⟩⟩
  unfold shrunkBfsStep; dsimp only
  rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read,
            memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
              memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
              memoryCost_bind', memoryCost_write, memoryCost_write]
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega
  · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_write]
          omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_write, memoryCost_write]; omega
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_read]
          split_ifs
          · rw [memoryCost_bind', memoryCost_read]
            split_ifs
            · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
                memoryCost_bind', memoryCost_write, memoryCost_write]
              omega
            · rw [memoryCost_pure]; omega
          · rw [memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega

/-- `shrunkBfsProg` performs at most `52 * n + 16 * m + 11` memory operations. -/
theorem memoryCost_shrunkBfsProg_le (n m offBase edgeBase inPartBase outBase : ℕ)
    (s : Memory.State) :
    memoryCost (shrunkBfsProg (((n, m), (offBase, edgeBase)), (inPartBase, outBase))) s ≤
      52 * n + 16 * m + 11 := by
  let d : BfsCtx := (((n, m), (offBase, edgeBase)), (inPartBase, outBase))
  change memoryCost (shrunkBfsProg d) s ≤ 52 * n + 16 * m + 11
  unfold shrunkBfsProg; dsimp only [d]
  simp only [memoryCost_bind', memoryCost_read]
  have h1 := memoryCost_fillRange_le (outBase + n) 0 n s
  have h2 := memoryCost_fillRange_le (outBase + 5 * n) 0 10
    ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
  have h3 := memoryCost_iterate_le_of shrunkBfsStep 16 d
    (fun _ t ↦ memoryCost_shrunkBfsStep_le d t) (3 * n + m) ()
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
      (fillRange ((outBase + 5 * n, 0), 10)))
  have h4step : ∀ a t, memoryCost (writeNewRootsStep (d, a)) t ≤ 3 := fun a t ↦ by
    unfold writeNewRootsStep; dsimp only [d]
    rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  have h4 := memoryCost_iterate_le_of writeNewRootsStep 3 d h4step n 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
        (fillRange ((outBase + 5 * n, 0), 10)))
      (iterate shrunkBfsStep d (3 * n + m) ()))
  dsimp only [d] at h3 h4
  omega

/-! ### `ValidHistory` for `shrunkBfsProg` -/

private theorem validHistory_shrunkBfsStep {w n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (hfrOff : offBase + n + 1 ≤ st.frontier) (hfrEdge : edgeBase + m ≤ st.frontier)
    (hfrIn : inPartBase + 4 * n ≤ st.frontier) (hfrOut : outBase + 5 * n + 10 ≤ st.frontier)
    (hfitEdge : Fits w (edgeBase + m)) (hfitOut : Fits w (outBase + 5 * n + 10)) :
    (Memory.spec w).ValidHistory st
      ((Memory.spec w).clientHistory st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()))) := by
  unfold shrunkBfsStep; dsimp only
  refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
  refine validHistory_ite (fun _ ↦ ?_) (fun _ ↦ ?_)
  · refine validHistory_ite (fun he_lt ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
    refine validHistory_write_bind (by omega) (hfitEdge.of_le (by omega)) ?_
    refine validHistory_read_bind (by dsimp only at *; omega) ?_
    refine validHistory_ite (fun hv ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
    refine validHistory_read_bind (by dsimp only at *; omega) ?_
    refine validHistory_ite (fun hrv ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
    refine validHistory_read_bind (by dsimp only at *; omega) ?_
    refine validHistory_ite (fun hsr ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
    refine validHistory_read_bind (by dsimp only at *; omega)
      (validHistory_read_bind (by dsimp only at *; omega)
        (validHistory_read_bind (by dsimp only at *; omega)
          (validHistory_read_bind (by dsimp only at *; omega) ?_)))
    refine validHistory_ite (fun hcond ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
    exact validHistory_write_bind (by dsimp only at *; omega)
      (hfitOut.of_le (by dsimp only at *; omega))
      (validHistory_write_bind (by dsimp only at *; omega)
        (hfitOut.of_le (by dsimp only at *; omega))
        (validHistory_write_bind (by dsimp only at *; omega)
          (hfitOut.of_le (by dsimp only at *; omega))
          (validHistory_write_bind (by dsimp only at *; omega)
            (hfitOut.of_le (by dsimp only at *; omega))
            (validHistory_write_bind (by dsimp only at *; omega)
              (hfitOut.of_le (by dsimp only at *; omega))
              (validHistory_write_bind (by dsimp only at *; omega)
                (hfitOut.of_le (by dsimp only at *; omega))
                (validHistory_pure w _ _))))))
  · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
    refine validHistory_ite (fun _ ↦ ?_) (fun _ ↦ ?_)
    · refine validHistory_ite (fun hvPtr ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
      refine validHistory_write_bind (by omega) (hfitOut.of_le (by omega)) ?_
      refine validHistory_read_bind (by dsimp only at *; omega) ?_
      refine validHistory_ite (fun hu ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
      refine validHistory_read_bind (by dsimp only at *; omega)
        (validHistory_read_bind (by dsimp only at *; omega) ?_)
      refine validHistory_ite (fun he ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
      exact validHistory_write_bind (by dsimp only at *; omega)
        (hfitOut.of_le (by dsimp only at *; omega))
        (validHistory_write_bind (by dsimp only at *; omega)
          (hfitEdge.of_le (by dsimp only at *; omega))
          (validHistory_write_bind (by dsimp only at *; omega)
            (hfitEdge.of_le (by dsimp only at *; omega))
            (validHistory_pure w _ _)))
    · refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
      refine validHistory_ite (fun _ ↦ ?_) (fun _ ↦ ?_)
      · refine validHistory_ite (fun hhead ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        refine validHistory_write_bind (by omega) (hfitOut.of_le (by omega)) ?_
        refine validHistory_read_bind (by dsimp only at *; omega) ?_
        refine validHistory_ite (fun hr ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        refine validHistory_read_bind (by dsimp only at *; omega)
          (validHistory_read_bind (by dsimp only at *; omega) ?_)
        refine validHistory_ite (fun hvs ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        exact validHistory_write_bind (by dsimp only at *; omega)
          (hfitOut.of_le (by dsimp only at *; omega))
          (validHistory_write_bind (by dsimp only at *; omega)
            (hfitOut.of_le (by dsimp only at *; omega))
            (validHistory_pure w _ _))
      · refine validHistory_read_bind (by omega) ?_
        refine validHistory_ite (fun hscan ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        refine validHistory_write_bind (by omega) (hfitOut.of_le (by omega)) ?_
        refine validHistory_read_bind (by dsimp only at *; omega) ?_
        refine validHistory_ite (fun hr ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        refine validHistory_read_bind (by dsimp only at *; omega) ?_
        refine validHistory_ite (fun hcond ↦ ?_) (fun _ ↦ validHistory_pure w _ _)
        exact validHistory_write_bind (by dsimp only at *; omega)
          (hfitOut.of_le (by dsimp only at *; omega))
          (validHistory_write_bind (by dsimp only at *; omega)
            (hfitOut.of_le (by dsimp only at *; omega))
            (validHistory_write_bind (by dsimp only at *; omega)
              (hfitOut.of_le (by dsimp only at *; omega))
              (validHistory_write_bind (by dsimp only at *; omega)
                (hfitOut.of_le (by dsimp only at *; omega))
                (validHistory_pure w _ _))))

/-- `ValidHistory` for `shrunkBfsProg`. -/
theorem validHistory_shrunkBfsProg {w n m offBase edgeBase inPartBase outBase : ℕ}
    {s : Memory.State}
    (hfrOff : offBase + n + 1 ≤ s.frontier) (hfrEdge : edgeBase + m ≤ s.frontier)
    (hfrIn : inPartBase + 4 * n ≤ s.frontier) (hfrOut : outBase + 5 * n + 10 ≤ s.frontier)
    (hfitEdge : Fits w (edgeBase + m)) (hfitOut : Fits w (outBase + 5 * n + 10)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (shrunkBfsProg (((n, m), (offBase, edgeBase)), (inPartBase, outBase)))) := by
  unfold shrunkBfsProg; dsimp only
  have h0 := validHistory_fillRange (w := w) (base := outBase + n) (val := 0) (len := n)
    (s := s) (by omega) (hfitOut.of_le (by omega))
  refine validHistory_bind_step h0 ?_
  have hfr0 := Memory.frontier_le_clientState (w := 0) s (fillRange ((outBase + n, 0), n))
  have h1 := validHistory_fillRange (w := w) (base := outBase + 5 * n) (val := 0) (len := 10)
    (s := (Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
    (by omega) (hfitOut.of_le (by omega))
  refine validHistory_bind_step h1 ?_
  have hfr1 := hfr0.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
    (fillRange ((outBase + 5 * n, 0), 10)))
  have hloop_bfs : ∀ k (st : Memory.State),
      offBase + n + 1 ≤ st.frontier → edgeBase + m ≤ st.frontier →
      inPartBase + 4 * n ≤ st.frontier → outBase + 5 * n + 10 ≤ st.frontier →
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st
          (iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k ())) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro st h1 h2 h3 h4
      change (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st
          (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()) >>=
            iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k))
      have hv := validHistory_shrunkBfsStep (w := w) h1 h2 h3 h4 hfitEdge hfitOut
      refine validHistory_bind_step hv ?_
      have hfr := Memory.frontier_le_clientState (w := 0) st
        (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()))
      exact ih _ (h1.trans hfr) (h2.trans hfr) (h3.trans hfr) (h4.trans hfr)
  refine validHistory_bind_step (hloop_bfs (3 * n + m) _ (hfrOff.trans hfr1) (hfrEdge.trans hfr1)
    (hfrIn.trans hfr1) (hfrOut.trans hfr1)) ?_
  have hfr2 := hfr1.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
      (fillRange ((outBase + 5 * n, 0), 10)))
    (iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) (3 * n + m) ()))
  have hloop_nr : ∀ k i (st : Memory.State), i + k = n →
      inPartBase + 4 * n ≤ st.frontier → outBase + 5 * n + 10 ≤ st.frontier →
      (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st
          (iterate writeNewRootsStep
            (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k i)) := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; exact validHistory_pure w _ _
    | succ k ih =>
      intro i st hsum h3 h4
      change (Memory.spec w).ValidHistory st
        ((Memory.spec w).clientHistory st
          (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i) >>=
            iterate writeNewRootsStep
              (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k))
      have hv : (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i))) := by
        unfold writeNewRootsStep; dsimp only
        refine validHistory_read_bind (by omega) (validHistory_ite (fun hr ↦ ?_)
          (fun _ ↦ validHistory_pure w _ _))
        refine validHistory_read_bind (by omega) (validHistory_ite (fun hsr ↦ ?_)
          (fun _ ↦ validHistory_pure w _ _))
        exact validHistory_write_bind (by omega) (hfitOut.of_le (by omega))
          (validHistory_pure w _ _)
      refine validHistory_bind_step hv ?_
      have hres : (Memory.spec 0).clientResult st
          (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i)) =
          i + 1 := by
        unfold writeNewRootsStep; dsimp only
        rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientResult_pure]
          · rfl
        · rfl
      have hfr := Memory.frontier_le_clientState (w := 0) st
        (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i))
      rw [hres]
      exact ih (i + 1) _ (by omega) (h3.trans hfr) (h4.trans hfr)
  refine validHistory_bind_step
    (hloop_nr n 0 _ (Nat.zero_add _) (hfrIn.trans hfr2) (hfrOut.trans hfr2)) ?_
  have hfr3 := hfr2.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n)))
        (fillRange ((outBase + 5 * n, 0), 10)))
      (iterate shrunkBfsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) (3 * n + m) ()))
    (iterate writeNewRootsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) n 0))
  exact validHistory_read_bind (by omega) (validHistory_pure w _ _)

/-! ### Semantic transition lemmas for `shrunkBfsStep`, `writeNewRootsStep`, and `shrunkBfsProg` -/

private abbrev bfsStepState (n m offBase edgeBase inPartBase outBase : ℕ) (st : Memory.State) :
    Memory.State :=
  (Memory.spec 0).clientState st
    (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ()))

private theorem bfsStepState_branch_lt {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_lt : st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (he_m : st.mem (outBase + 5 * n + 5) < m) :
    bfsStepState n m offBase edgeBase inPartBase outBase st =
      (Memory.spec 0).clientState
        ⟨Function.update st.mem (outBase + 5 * n + 5) (st.mem (outBase + 5 * n + 5) + 1),
          st.frontier⟩
        (do
          let v ← Memory.read (edgeBase + st.mem (outBase + 5 * n + 5))
          if v < n then
            let rv ← Memory.read (inPartBase + v)
            if rv < n then
              let sr ← Memory.read (outBase + n + rv)
              if sr = 0 then
                let curRoot ← Memory.read (outBase + 5 * n + 8)
                let curU ← Memory.read (outBase + 5 * n + 7)
                let tail ← Memory.read (outBase + 5 * n + 2)
                let edgeCnt ← Memory.read (outBase + 5 * n + 9)
                if curRoot < n ∧ tail < n ∧ edgeCnt < n ∧ curU < n then
                  Memory.write (outBase + n + rv) (curRoot + 1)
                  Memory.write (outBase + 2 * n + tail) rv
                  Memory.write (outBase + 5 * n + 2) (tail + 1)
                  Memory.write (outBase + 3 * n + edgeCnt) curU
                  Memory.write (outBase + 4 * n + edgeCnt) v
                  Memory.write (outBase + 5 * n + 9) (edgeCnt + 1)
                else pure ()
              else pure ()
            else pure ()
          else pure ()) := by
  unfold bfsStepState shrunkBfsStep; dsimp only
  rw [clientState_bind_read, clientState_bind_read]
  simp only [he_lt, he_m, ↓reduceIte]
  rw [clientState_bind_write]

/-- Branch 1 (unvisited target component): emits cross edge `(curU, v)`, marks `superRoot[rv]`,
enqueues `rv`, and advances `ePtr`, `tail`, `edgeCnt`. -/
theorem shrunkBfsStep_branch1_unvisited {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_lt : st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (he_m : st.mem (outBase + 5 * n + 5) < m)
    (hne_edge : edgeBase + st.mem (outBase + 5 * n + 5) ≠ outBase + 5 * n + 5)
    (hv_lt : st.mem (edgeBase + st.mem (outBase + 5 * n + 5)) < n)
    (hne_in : inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5)) ≠
      outBase + 5 * n + 5)
    (hrv_lt : st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5))) < n)
    (hsr_zero : st.mem (outBase + n +
      st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5)))) = 0)
    (hcurRoot : st.mem (outBase + 5 * n + 8) < n)
    (htail : st.mem (outBase + 5 * n + 2) < n)
    (hedgeCnt : st.mem (outBase + 5 * n + 9) < n)
    (hcurU : st.mem (outBase + 5 * n + 7) < n) :
    let ePtr := st.mem (outBase + 5 * n + 5)
    let v := st.mem (edgeBase + ePtr)
    let rv := st.mem (inPartBase + v)
    let curRoot := st.mem (outBase + 5 * n + 8)
    let curU := st.mem (outBase + 5 * n + 7)
    let tail := st.mem (outBase + 5 * n + 2)
    let edgeCnt := st.mem (outBase + 5 * n + 9)
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update
                (Function.update
                  (Function.update st.mem (outBase + 5 * n + 5) (ePtr + 1))
                  (outBase + n + rv) (curRoot + 1))
                (outBase + 2 * n + tail) rv)
              (outBase + 5 * n + 2) (tail + 1))
            (outBase + 3 * n + edgeCnt) curU)
          (outBase + 4 * n + edgeCnt) v)
        (outBase + 5 * n + 9) (edgeCnt + 1)
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_lt he_lt he_m, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_edge, hv_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_in, hrv_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + n +
    st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5))) ≠
    outBase + 5 * n + 5 by omega), hsr_zero, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + 5 * n + 8 ≠ outBase + 5 * n + 5 by omega)]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + 5 * n + 7 ≠ outBase + 5 * n + 5 by omega)]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + 5 * n + 2 ≠ outBase + 5 * n + 5 by omega)]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + 5 * n + 9 ≠ outBase + 5 * n + 5 by omega),
    hcurRoot, htail, hedgeCnt, hcurU, and_self, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_write, clientState_bind_write,
    clientState_bind_write, clientState_bind_write, clientState_write]

/-- Branch 1 (already-visited target component): advances `ePtr` only. -/
theorem shrunkBfsStep_branch1_visited {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_lt : st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (he_m : st.mem (outBase + 5 * n + 5) < m)
    (hne_edge : edgeBase + st.mem (outBase + 5 * n + 5) ≠ outBase + 5 * n + 5)
    (hv_lt : st.mem (edgeBase + st.mem (outBase + 5 * n + 5)) < n)
    (hne_in : inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5)) ≠
      outBase + 5 * n + 5)
    (hrv_lt : st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5))) < n)
    (hsr_ne : st.mem (outBase + n +
      st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5)))) ≠ 0) :
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨Function.update st.mem (outBase + 5 * n + 5) (st.mem (outBase + 5 * n + 5) + 1),
        st.frontier⟩ := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_lt he_lt he_m, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_edge, hv_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_in, hrv_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + n +
    st.mem (inPartBase + st.mem (edgeBase + st.mem (outBase + 5 * n + 5))) ≠
    outBase + 5 * n + 5 by omega), hsr_ne, ↓reduceIte]
  rfl

/-- Branch 2 (pop vertex from active component slice): advances `vPtr`, loads `curU`, `ePtr`,
`eEnd`. -/
theorem shrunkBfsStep_branch2 {n m offBase edgeBase inPartBase outBase : ℕ} {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_lt : st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hv_n : st.mem (outBase + 5 * n + 3) < n)
    (hne_verts : inPartBase + n + st.mem (outBase + 5 * n + 3) ≠ outBase + 5 * n + 3)
    (hu_lt : st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) < n)
    (hne_off0 : offBase + st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) ≠
      outBase + 5 * n + 3)
    (hne_off1 : offBase + st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) + 1 ≠
      outBase + 5 * n + 3)
    (he01 : st.mem (offBase + st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3))) ≤
      st.mem (offBase + st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) + 1))
    (he1m : st.mem (offBase + st.mem (inPartBase + n + st.mem (outBase + 5 * n + 3)) + 1) ≤ m) :
    let vPtr := st.mem (outBase + 5 * n + 3)
    let u := st.mem (inPartBase + n + vPtr)
    let e0 := st.mem (offBase + u)
    let e1 := st.mem (offBase + u + 1)
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update st.mem (outBase + 5 * n + 3) (vPtr + 1))
            (outBase + 5 * n + 7) u)
          (outBase + 5 * n + 5) e0)
        (outBase + 5 * n + 6) e1
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := by
  unfold shrunkBfsStep; dsimp only
  rw [clientState_bind_read, clientState_bind_read]
  simp only [he_ge, ↓reduceIte]
  rw [clientState_bind_read, clientState_bind_read]
  simp only [hv_lt, hv_n, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_verts, hu_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_off0]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_off1, he01, he1m, and_self, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_write, clientState_write]

private theorem bfsStepState_branch_ge_ge {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4)) :
    bfsStepState n m offBase edgeBase inPartBase outBase st =
      (Memory.spec 0).clientState st (do
        let head ← Memory.read (outBase + 5 * n + 1)
        let tail ← Memory.read (outBase + 5 * n + 2)
        if head < tail then
          if head < n then
            Memory.write (outBase + 5 * n + 1) (head + 1)
            let r ← Memory.read (outBase + 2 * n + head)
            if r < n then
              let vs ← Memory.read (inPartBase + 2 * n + r)
              let ve ← Memory.read (inPartBase + 3 * n + r)
              if vs ≤ ve ∧ ve ≤ n then
                Memory.write (outBase + 5 * n + 3) vs
                Memory.write (outBase + 5 * n + 4) ve
              else pure ()
            else pure ()
          else pure ()
        else
          let scanV ← Memory.read (outBase + 5 * n)
          if scanV < n then
            Memory.write (outBase + 5 * n) (scanV + 1)
            let r ← Memory.read (inPartBase + scanV)
            if r < n then
              let sr ← Memory.read (outBase + n + r)
              if sr = 0 ∧ tail < n then
                Memory.write (outBase + n + r) (r + 1)
                Memory.write (outBase + 5 * n + 8) r
                Memory.write (outBase + 2 * n + tail) r
                Memory.write (outBase + 5 * n + 2) (tail + 1)
              else pure ()
            else pure ()
          else pure ()) := by
  unfold bfsStepState shrunkBfsStep; dsimp only
  rw [clientState_bind_read, clientState_bind_read]
  simp only [he_ge, ↓reduceIte]
  rw [clientState_bind_read, clientState_bind_read]
  simp only [hv_ge, ↓reduceIte]

/-- Branch 3 (dequeue component root from BFS queue): advances `head`, loads `vPtr`, `vEnd`. -/
theorem shrunkBfsStep_branch3 {n m offBase edgeBase inPartBase outBase : ℕ} {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_lt : st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2))
    (hh_n : st.mem (outBase + 5 * n + 1) < n)
    (hr_lt : st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1)) < n)
    (hne_vs : inPartBase + 2 * n + st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1)) ≠
      outBase + 5 * n + 1)
    (hne_ve : inPartBase + 3 * n + st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1)) ≠
      outBase + 5 * n + 1)
    (hvs_le : st.mem (inPartBase + 2 * n +
      st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1))) ≤
      st.mem (inPartBase + 3 * n + st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1))))
    (hve_n : st.mem (inPartBase + 3 * n +
      st.mem (outBase + 2 * n + st.mem (outBase + 5 * n + 1))) ≤ n) :
    let head := st.mem (outBase + 5 * n + 1)
    let r := st.mem (outBase + 2 * n + head)
    let vs := st.mem (inPartBase + 2 * n + r)
    let ve := st.mem (inPartBase + 3 * n + r)
    let mem' :=
      Function.update
        (Function.update
          (Function.update st.mem (outBase + 5 * n + 1) (head + 1))
          (outBase + 5 * n + 3) vs)
        (outBase + 5 * n + 4) ve
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_ge_ge he_ge hv_ge, clientState_bind_read, clientState_bind_read]
  simp only [hh_lt, hh_n, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + 2 * n + st.mem (outBase + 5 * n + 1) ≠
    outBase + 5 * n + 1 by omega), hr_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_vs]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_ve, hvs_le, hve_n, and_self, ↓reduceIte]
  rw [clientState_bind_write, clientState_write]

/-- Branch 4 (outer scan finds unvisited component): advances `scanV`, marks `superRoot[r]`, sets
`curRoot`, enqueues `r`, and advances `tail`. -/
theorem shrunkBfsStep_branch4_unvisited {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_ge : ¬st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2))
    (hscan_lt : st.mem (outBase + 5 * n) < n)
    (hne_in : inPartBase + st.mem (outBase + 5 * n) ≠ outBase + 5 * n)
    (hr_lt : st.mem (inPartBase + st.mem (outBase + 5 * n)) < n)
    (hsr_zero : st.mem (outBase + n + st.mem (inPartBase + st.mem (outBase + 5 * n))) = 0)
    (htail : st.mem (outBase + 5 * n + 2) < n) :
    let scanV := st.mem (outBase + 5 * n)
    let r := st.mem (inPartBase + scanV)
    let tail := st.mem (outBase + 5 * n + 2)
    let mem' :=
      Function.update
        (Function.update
          (Function.update
            (Function.update
              (Function.update st.mem (outBase + 5 * n) (scanV + 1))
              (outBase + n + r) (r + 1))
            (outBase + 5 * n + 8) r)
          (outBase + 2 * n + tail) r)
        (outBase + 5 * n + 2) (tail + 1)
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨mem', st.frontier⟩ := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_ge_ge he_ge hv_ge, clientState_bind_read, clientState_bind_read]
  simp only [hh_ge, ↓reduceIte]
  rw [clientState_bind_read]
  simp only [hscan_lt, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_in, hr_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + n +
    st.mem (inPartBase + st.mem (outBase + 5 * n)) ≠ outBase + 5 * n by omega),
    hsr_zero, htail, and_self, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_write, clientState_bind_write, clientState_write]

/-- Branch 4 (outer scan sees already-visited component): advances `scanV` only. -/
theorem shrunkBfsStep_branch4_visited {n m offBase edgeBase inPartBase outBase : ℕ}
    {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_ge : ¬st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2))
    (hscan_lt : st.mem (outBase + 5 * n) < n)
    (hne_in : inPartBase + st.mem (outBase + 5 * n) ≠ outBase + 5 * n)
    (hr_lt : st.mem (inPartBase + st.mem (outBase + 5 * n)) < n)
    (hsr_ne : st.mem (outBase + n + st.mem (inPartBase + st.mem (outBase + 5 * n))) ≠ 0) :
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) =
      ⟨Function.update st.mem (outBase + 5 * n) (st.mem (outBase + 5 * n) + 1),
        st.frontier⟩ := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_ge_ge he_ge hv_ge, clientState_bind_read, clientState_bind_read]
  simp only [hh_ge, ↓reduceIte]
  rw [clientState_bind_read]
  simp only [hscan_lt, ↓reduceIte]
  rw [clientState_bind_write, clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne hne_in, hr_lt, ↓reduceIte]
  rw [clientState_bind_read]; dsimp only
  simp only [Function.update_of_ne (show outBase + n +
    st.mem (inPartBase + st.mem (outBase + 5 * n)) ≠ outBase + 5 * n by omega),
    hsr_ne, false_and, ↓reduceIte]
  rfl

/-- Branch 5 (terminated BFS): `shrunkBfsStep` leaves memory and frontier unchanged. -/
theorem shrunkBfsStep_done {n m offBase edgeBase inPartBase outBase : ℕ} {st : Memory.State}
    (he_ge : ¬st.mem (outBase + 5 * n + 5) < st.mem (outBase + 5 * n + 6))
    (hv_ge : ¬st.mem (outBase + 5 * n + 3) < st.mem (outBase + 5 * n + 4))
    (hh_ge : ¬st.mem (outBase + 5 * n + 1) < st.mem (outBase + 5 * n + 2))
    (hscan_ge : ¬st.mem (outBase + 5 * n) < n) :
    (Memory.spec 0).clientState st
      (shrunkBfsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), ())) = st := by
  change bfsStepState n m offBase edgeBase inPartBase outBase st = _
  rw [bfsStepState_branch_ge_ge he_ge hv_ge, clientState_bind_read, clientState_bind_read]
  simp only [hh_ge, ↓reduceIte]
  rw [clientState_bind_read]
  simp only [hscan_ge, ↓reduceIte]
  rfl

/-- Functional specification of `iterate writeNewRootsStep`: writes
`newRoot[v] = superRoot[rootIn v] - 1` for all `v : Fin n` and preserves all other addresses. -/
theorem writeNewRoots_spec {n m offBase edgeBase inPartBase outBase : ℕ}
    (rootIn : Fin n → Fin n)
    (hdisj_in : inPartBase + 4 * n ≤ outBase ∨ outBase + 5 * n + 10 ≤ inPartBase)
    {s : Memory.State}
    (hroot : ∀ v : Fin n, s.mem (inPartBase + v.1) = (rootIn v).1)
    (hsr_pos : ∀ v : Fin n,
      0 < s.mem (outBase + n + (rootIn v).1) ∧ s.mem (outBase + n + (rootIn v).1) ≤ n) :
    let t := (Memory.spec 0).clientState s
      (iterate writeNewRootsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) n 0)
    t.frontier = s.frontier ∧
      (∀ v : Fin n, t.mem (outBase + v.1) = s.mem (outBase + n + (rootIn v).1) - 1) ∧
      (∀ a, a < outBase ∨ outBase + n ≤ a → t.mem a = s.mem a) := by
  have hne_in : ∀ i < n, ∀ j < n, inPartBase + i ≠ outBase + j := by
    intro i hi j hj; rcases hdisj_in with h | h <;> omega
  clear hdisj_in
  have hloop : ∀ k i (st : Memory.State), i + k = n →
      (∀ v : Fin n, st.mem (inPartBase + v.1) = (rootIn v).1) →
      (∀ r : Fin n, st.mem (outBase + n + r.1) = s.mem (outBase + n + r.1)) →
      let t := (Memory.spec 0).clientState st
        (iterate writeNewRootsStep (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k i)
      t.frontier = st.frontier ∧
        (∀ v : Fin n, i ≤ v.1 → t.mem (outBase + v.1) = s.mem (outBase + n + (rootIn v).1) - 1) ∧
        (∀ a, a < outBase + i ∨ outBase + n ≤ a → t.mem a = st.mem a) := by
    intro k
    induction k with
    | zero =>
      intro i st hsum _ _
      exact ⟨rfl, fun v hv ↦ by omega, fun _ _ ↦ rfl⟩
    | succ k ih =>
      intro i st hsum hrt hsr
      dsimp only
      rw [show iterate writeNewRootsStep
        (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) (k + 1) i =
        (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i) >>=
          iterate writeNewRootsStep
            (((n, m), (offBase, edgeBase)), (inPartBase, outBase)) k) from rfl,
        clientState_bind]
      have hi : i < n := by omega
      let r₀ : Fin n := rootIn ⟨i, hi⟩
      have hri : st.mem (inPartBase + i) = r₀.1 := hrt ⟨i, hi⟩
      have hsr_i : st.mem (outBase + n + r₀.1) = s.mem (outBase + n + r₀.1) := hsr r₀
      have hcond : 0 < s.mem (outBase + n + r₀.1) ∧ s.mem (outBase + n + r₀.1) ≤ n :=
        hsr_pos ⟨i, hi⟩
      have hres : (Memory.spec 0).clientResult st
          (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i)) =
          i + 1 := by
        unfold writeNewRootsStep; dsimp only
        rw [clientResult_bind_read, hri]
        simp only [r₀.2, ↓reduceIte]
        rw [clientResult_bind_read, hsr_i]
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, clientResult_bind_write,
          clientResult_pure]
      have hst : (Memory.spec 0).clientState st
          (writeNewRootsStep ((((n, m), (offBase, edgeBase)), (inPartBase, outBase)), i)) =
          ⟨Function.update st.mem (outBase + i) (s.mem (outBase + n + r₀.1) - 1), st.frontier⟩ := by
        unfold writeNewRootsStep; dsimp only
        rw [clientState_bind_read, hri]
        simp only [r₀.2, ↓reduceIte]
        rw [clientState_bind_read, hsr_i]
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [clientState_bind_write, clientState_pure]
      rw [hres, hst]
      clear hres hst
      have hrt' : ∀ v : Fin n,
          Function.update st.mem (outBase + i) (s.mem (outBase + n + r₀.1) - 1)
            (inPartBase + v.1) = (rootIn v).1 := fun v ↦ by
        rw [Function.update_of_ne (hne_in v.1 v.2 i hi), hrt v]
      have hsr' : ∀ r : Fin n,
          Function.update st.mem (outBase + i) (s.mem (outBase + n + r₀.1) - 1)
            (outBase + n + r.1) = s.mem (outBase + n + r.1) := fun r ↦ by
        rw [Function.update_of_ne (by omega), hsr r]
      obtain ⟨hfr', hset', hpres'⟩ := ih (i + 1)
        ⟨Function.update st.mem (outBase + i) (s.mem (outBase + n + r₀.1) - 1), st.frontier⟩
        (by omega) hrt' hsr'
      refine ⟨hfr', fun v hv ↦ ?_, fun a ha ↦ ?_⟩
      · rcases eq_or_lt_of_le hv with heq | hlt
        · have hv_eq : v = ⟨i, hi⟩ := Fin.ext heq.symm
          subst hv_eq
          rw [hpres' (outBase + i) (Or.inl (by omega))]; dsimp only
          rw [Function.update_self]
        · exact hset' v (by omega)
      · rw [hpres' a (by rcases ha with h | h <;> omega)]; dsimp only
        rw [Function.update_of_ne (by rcases ha with h | h <;> omega)]
  obtain ⟨hfr, hset, hpres⟩ := hloop n 0 s (Nat.zero_add _) hroot (fun _ ↦ rfl)
  exact ⟨hfr, fun v ↦ hset v (Nat.zero_le _),
    fun a ha ↦ hpres a (by rcases ha with h | h <;> omega)⟩

/-- Stage-decomposition equation for `shrunkBfsProg`: relates its result and final state directly
to the four constituent stages. -/
theorem shrunkBfsProg_stages (d : BfsCtx) (s : Memory.State) :
    let (((n, m), (_, _)), (_, outBase)) := d
    let s₁ := (Memory.spec 0).clientState s (fillRange ((outBase + n, 0), n))
    let s₂ := (Memory.spec 0).clientState s₁ (fillRange ((outBase + 5 * n, 0), 10))
    let s₃ := (Memory.spec 0).clientState s₂ (iterate shrunkBfsStep d (3 * n + m) ())
    let s₄ := (Memory.spec 0).clientState s₃ (iterate writeNewRootsStep d n 0)
    (Memory.spec 0).clientResult s (shrunkBfsProg d) = s₄.mem (outBase + 5 * n + 9) ∧
      (Memory.spec 0).clientState s (shrunkBfsProg d) = s₄ := by
  rcases d with ⟨⟨⟨n, m⟩, ⟨offBase, edgeBase⟩⟩, ⟨inPartBase, outBase⟩⟩
  unfold shrunkBfsProg; dsimp only
  constructor
  · rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
      clientResult_read]
  · rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
      clientState_read]

end Papers.arxiv_2401_07341

end
