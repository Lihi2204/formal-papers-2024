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

public import CslibFrontier.Algorithms.WordRAM.DFS.CSR
public import Papers.arxiv_2401_07341.LinearTimePrim
import CslibFrontier.Tactic.Realize
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Linear-Time CSR Conversion and Upstream `CSRAt` Bridge

This module connects `CslibFrontier.Algorithms.WordRAM.DFS.CSRAt` to `SymCSRAt` and implements
`buildCsrProg`, an `O(n + L)` Word-RAM `Memory.Prog` that converts an undirected edge list
`(inU[0..L-1], inV[0..L-1])` with `L ≤ n` into a symmetric `SymCSRAt` adjacency structure.

## Main definitions

* `CsrBuildCtx`: six-word parameter tuple for `buildCsrProg`.
* `buildCsrProg`: three-pass counting/prefix-sum/backfill `Memory.Prog` constructing a symmetric
  CSR representation of an undirected edge list of length `L ≤ n`.

## Main results

* `symCSRAt_of_csrAt`: converts `Cslib.Algorithms.WordRAM.DFS.CSRAt` for a symmetric adjacency
  list into `SymCSRAt`.
* `buildCsrProg_realizes`, `memoryCost_buildCsrProg_le`, `validHistory_buildCsrProg`,
  `buildCsrProg_spec`: exact-basis realization (`work = 0`), `≤ 4 * n + 14 * L + 1` memory-op
  bound, `ValidHistory`, and functional correctness for `buildCsrProg`.
-/

public section

namespace Papers.arxiv_2401_07341

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization SimpleGraph
open Cslib.Algorithms.WordRAM.DFS (CSRAt csrOffset csrOffset_zero csrOffset_succ)
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ### Bridge from upstream `CSRAt` to `SymCSRAt` -/

/-- An upstream `CSRAt` adjacency-list layout whose neighbor lists represent a simple graph `H`
satisfies `SymCSRAt`. -/
theorem symCSRAt_of_csrAt {n : ℕ} {adj : Fin n → List (Fin n)} {H : SimpleGraph (Fin n)}
    (hadj : ∀ u v : Fin n, H.Adj u v ↔ v ∈ adj u) {offBase edgeBase : ℕ} {mem : ℕ → ℕ}
    (hcsr : CSRAt adj offBase edgeBase mem) :
    SymCSRAt n (csrOffset adj n) H offBase edgeBase mem where
  off_zero := by
    have h0 := hcsr.1 0 (Nat.zero_le n)
    simpa only [Nat.add_zero, csrOffset_zero] using h0
  off_end := hcsr.1 n le_rfl
  off_mono := fun u hu ↦ by
    have h1 := hcsr.1 u (by omega)
    have h2 := hcsr.1 (u + 1) (by omega)
    rw [Nat.add_assoc, h2, h1, csrOffset_succ adj hu]
    exact Nat.le_add_right _ _
  mem_adj := fun u j h1 h2 ↦ by
    have hu1 := hcsr.1 u.1 (by omega)
    have hu2 := hcsr.1 (u.1 + 1) (by omega)
    rw [hu1] at h1
    rw [Nat.add_assoc, hu2, csrOffset_succ adj u.2] at h2
    simp only [Fin.eta] at h2
    have hk : j - csrOffset adj u.1 < (adj u).length := by omega
    have hmem := hcsr.2 u (j - csrOffset adj u.1) hk
    have hj_eq : edgeBase + csrOffset adj u.1 + (j - csrOffset adj u.1) = edgeBase + j := by
      omega
    rw [hj_eq] at hmem
    refine ⟨by rw [hmem]; exact ((adj u)[j - csrOffset adj u.1]).2, ?_⟩
    have hfin : (⟨mem (edgeBase + j), by rw [hmem]; exact ((adj u)[j - csrOffset adj u.1]).2⟩ :
        Fin n) = (adj u)[j - csrOffset adj u.1] := Fin.ext hmem
    rw [hfin]
    exact (hadj u _).mpr (List.getElem_mem hk)
  adj_mem := fun u v huv ↦ by
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp ((hadj u v).mp huv)
    have hu1 := hcsr.1 u.1 (by omega)
    have hu2 := hcsr.1 (u.1 + 1) (by omega)
    refine ⟨csrOffset adj u.1 + k, ?_, ?_, ?_⟩
    · rw [hu1]; exact Nat.le_add_right _ _
    · rw [Nat.add_assoc, hu2, csrOffset_succ adj u.2]
      simp only [Fin.eta]
      exact Nat.add_lt_add_left hk _
    · have hmem := hcsr.2 u k hk
      rw [hkv] at hmem
      simpa only [Nat.add_assoc] using hmem

/-! ### `buildCsrProg`: edge list `(inU, inV)` to `SymCSRAt` in `O(n + L)` -/

/-- Context type `(((n, L), (inU, inV)), (outBase, auxBase))` for `buildCsrProg`. -/
abbrev CsrBuildCtx : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)

private def countDegStep (d : CsrBuildCtx × ℕ) : Memory.Prog ℕ := do
  let ((((n, _), (inU, inV)), (_, auxBase)), i) := d
  let u ← Memory.read (inU + i)
  let v ← Memory.read (inV + i)
  if u < n then
    if v < n then
      let cu ← Memory.read (auxBase + u)
      if cu < 2 * n then
        Memory.write (auxBase + u) (cu + 1)
      let cv ← Memory.read (auxBase + v)
      if cv < 2 * n then
        Memory.write (auxBase + v) (cv + 1)
  pure (i + 1)

private def prefixCsrStep (d : CsrBuildCtx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((((n, _), (_, _)), (outBase, auxBase)), (r, acc)) := d
  let c ← Memory.read (auxBase + r)
  if c ≤ 2 * n - acc then
    Memory.write (outBase + r) acc
    Memory.write (auxBase + n + r) acc
    pure (r + 1, acc + c)
  else
    pure (r + 1, acc)

private def backfillCsrStep (d : CsrBuildCtx × ℕ) : Memory.Prog ℕ := do
  let ((((n, _), (inU, inV)), (outBase, auxBase)), i) := d
  let u ← Memory.read (inU + i)
  let v ← Memory.read (inV + i)
  if u < n then
    if v < n then
      let pu ← Memory.read (auxBase + n + u)
      if pu < 2 * n then
        Memory.write (outBase + n + 1 + pu) v
        Memory.write (auxBase + n + u) (pu + 1)
      let pv ← Memory.read (auxBase + n + v)
      if pv < 2 * n then
        Memory.write (outBase + n + 1 + pv) u
        Memory.write (auxBase + n + v) (pv + 1)
  pure (i + 1)

/-- Convert an undirected edge list `(inU[0..L-1], inV[0..L-1])` with `L ≤ n` into a symmetric
`SymCSRAt` with offsets at `outBase .. outBase + n` and edge targets at
`outBase + n + 1 .. outBase + n + 2 * L`, using `2 * n` scratch words at `auxBase`. -/
def buildCsrProg (d : CsrBuildCtx) : Memory.Prog Unit := do
  let (((n, L), (_, _)), (outBase, auxBase)) := d
  fillRange ((auxBase, 0), n)
  let _ ← iterate countDegStep d L 0
  let p ← iterate prefixCsrStep d n (0, 0)
  Memory.write (outBase + n) p.2
  let _ ← iterate backfillCsrStep d L 0
  pure ()

private theorem countDegStep_realizes :
    Realizes .exact countDegStep (WordEncoding.encode (α := CsrBuildCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        d.1.1.1.2 ≤ d.1.1.1.1 ∧ d.2 < d.1.1.1.2 ∧
        Fits w (d.1.1.2.1 + d.1.1.1.2) ∧ Fits w (d.1.1.2.2 + d.1.1.1.2) ∧
        Fits w (d.1.2.1 + 3 * d.1.1.1.1 + 1) ∧ Fits w (d.1.2.2 + 2 * d.1.1.1.1))
      (fun _ _ ↦ 0) := by
  unfold countDegStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩, i⟩
    dsimp only at *
    first
      | omega
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.of_le (by omega)

private theorem prefixCsrStep_realizes :
    Realizes .exact prefixCsrStep (WordEncoding.encode (α := CsrBuildCtx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ ↦
        d.2.1 < d.1.1.1.1 ∧ d.2.2 ≤ 2 * d.1.1.1.1 ∧
        Fits w (d.1.2.1 + 3 * d.1.1.1.1 + 1) ∧ Fits w (d.1.2.2 + 2 * d.1.1.1.1))
      (fun _ _ ↦ 0) := by
  unfold prefixCsrStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩, ⟨r, acc⟩⟩
    dsimp only at *
    first
      | omega
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.of_le (by omega)

private theorem backfillCsrStep_realizes :
    Realizes .exact backfillCsrStep (WordEncoding.encode (α := CsrBuildCtx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        d.1.1.1.2 ≤ d.1.1.1.1 ∧ d.2 < d.1.1.1.2 ∧
        Fits w (d.1.1.2.1 + d.1.1.1.2) ∧ Fits w (d.1.1.2.2 + d.1.1.1.2) ∧
        Fits w (d.1.2.1 + 3 * d.1.1.1.1 + 1) ∧ Fits w (d.1.2.2 + 2 * d.1.1.1.1))
      (fun _ _ ↦ 0) := by
  unfold backfillCsrStep
  realize
  all_goals
    rcases d with ⟨⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩, i⟩
    dsimp only at *
    first
      | omega
      | exact h.2.2.1.of_le (by omega)
      | exact h.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.1.of_le (by omega)
      | exact h.2.2.2.2.2.of_le (by omega)

/-- Exact-basis realization of `buildCsrProg` with zero local work. -/
theorem buildCsrProg_realizes :
    Realizes .exact buildCsrProg (WordEncoding.encode (α := CsrBuildCtx))
      (WordEncoding.encode (α := Unit))
      (fun w d _ ↦
        d.1.1.2 ≤ d.1.1.1 ∧
        Fits w (d.1.2.1 + d.1.1.2) ∧ Fits w (d.1.2.2 + d.1.1.2) ∧
        Fits w (d.2.1 + 3 * d.1.1.1 + 1) ∧ Fits w (d.2.2 + 2 * d.1.1.1))
      (fun _ _ ↦ 0) := by
  unfold buildCsrProg
  realize [fillRange_realizes, countDegStep_realizes, prefixCsrStep_realizes,
    backfillCsrStep_realizes]
  · rcases d with ⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩
    dsimp only at *; exact h.2.2.2.2.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ ↦ i + rem = d.1.1.2 ∧ d.1.1.2 ≤ d.1.1.1 ∧
        Fits w (d.1.2.1 + d.1.1.2) ∧ Fits w (d.1.2.2 + d.1.1.2) ∧
        Fits w (d.2.1 + 3 * d.1.1.1 + 1) ∧ Fits w (d.2.2 + 2 * d.1.1.1))
      ?_ ⟨Nat.zero_add _, h⟩
    intro rem i s ⟨hsum, hL, h1, h2, h3, h4⟩
    refine ⟨⟨hL, by dsimp only; omega, h1, h2, h3, h4⟩, ?_, hL, h1, h2, h3, h4⟩
    dsimp only [countDegStep]
    rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]; omega
        · rw [clientResult_pure]; omega
      · rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_pure]; omega
        · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (p : ℕ × ℕ) _ ↦ p.1 + rem = d.1.1.1 ∧ p.2 ≤ 2 * d.1.1.1 ∧
        Fits w (d.2.1 + 3 * d.1.1.1 + 1) ∧ Fits w (d.2.2 + 2 * d.1.1.1))
      ?_ ⟨Nat.zero_add _, Nat.zero_le _, h.2.2.2.1, h.2.2.2.2⟩
    intro rem ⟨r, acc⟩ s ⟨hsum, hacc, h3, h4⟩
    rcases d with ⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩
    dsimp only at hsum hacc h3 h4 ⊢
    refine ⟨⟨by omega, hacc, h3, h4⟩, ?_⟩
    dsimp only [prefixCsrStep]
    rw [clientResult_bind_read]
    split_ifs with hle
    · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
      exact ⟨by omega, by omega, h3, h4⟩
    · rw [clientResult_pure]
      exact ⟨by omega, hacc, h3, h4⟩
  · rcases d with ⟨⟨⟨n, L⟩, ⟨inU, inV⟩⟩, ⟨outB, auxB⟩⟩
    dsimp only at *; exact h.2.2.2.1.of_le (by omega)
  · refine iterationSafe_of_stepInv _ _ w _
      (fun rem (i : ℕ) _ ↦ i + rem = d.1.1.2 ∧ d.1.1.2 ≤ d.1.1.1 ∧
        Fits w (d.1.2.1 + d.1.1.2) ∧ Fits w (d.1.2.2 + d.1.1.2) ∧
        Fits w (d.2.1 + 3 * d.1.1.1 + 1) ∧ Fits w (d.2.2 + 2 * d.1.1.1))
      ?_ ⟨Nat.zero_add _, h⟩
    intro rem i s ⟨hsum, hL, h1, h2, h3, h4⟩
    refine ⟨⟨hL, by dsimp only; omega, h1, h2, h3, h4⟩, ?_, hL, h1, h2, h3, h4⟩
    dsimp only [backfillCsrStep]
    rw [clientResult_bind_read, clientResult_bind_read]
    split_ifs
    · rw [clientResult_bind_read]
      split_ifs
      · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; omega
        · rw [clientResult_pure]; omega
      · rw [clientResult_bind_read]
        split_ifs
        · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]; omega
        · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega
    · rw [clientResult_pure]; omega

/-- `buildCsrProg` performs at most `4 * n + 14 * L + 1` memory operations. -/
theorem memoryCost_buildCsrProg_le (n L inU inV outBase auxBase : ℕ) (s : Memory.State) :
    memoryCost (buildCsrProg (((n, L), (inU, inV)), (outBase, auxBase))) s ≤
      4 * n + 14 * L + 1 := by
  let d : CsrBuildCtx := (((n, L), (inU, inV)), (outBase, auxBase))
  change memoryCost (buildCsrProg d) s ≤ 4 * n + 14 * L + 1
  unfold buildCsrProg
  dsimp only [d]
  simp only [memoryCost_bind', memoryCost_write, memoryCost_pure, add_zero]
  have h1 := memoryCost_fillRange_le auxBase 0 n s
  have h2 : ∀ a t, memoryCost (countDegStep (d, a)) t ≤ 6 := fun a t ↦ by
    unfold countDegStep; dsimp only [d]
    rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  have h3 : ∀ a t, memoryCost (prefixCsrStep (d, a)) t ≤ 3 := fun a t ↦ by
    unfold prefixCsrStep; dsimp only [d]
    rw [memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write, memoryCost_pure]
    · rw [memoryCost_pure]; omega
  have h4 : ∀ a t, memoryCost (backfillCsrStep (d, a)) t ≤ 8 := fun a t ↦ by
    unfold backfillCsrStep; dsimp only [d]
    rw [memoryCost_bind', memoryCost_read, memoryCost_bind', memoryCost_read]
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]
      split_ifs
      · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
          memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_pure]
        · rw [memoryCost_pure]; omega
      · rw [memoryCost_bind', memoryCost_read]
        split_ifs
        · rw [memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
            memoryCost_pure]; omega
        · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
    · rw [memoryCost_pure]; omega
  have c2 := memoryCost_iterate_le_of countDegStep 6 d h2 L 0
    ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
  have c3 := memoryCost_iterate_le_of prefixCsrStep 3 d h3 n (0, 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
      (iterate countDegStep d L 0))
  have c4 := memoryCost_iterate_le_of backfillCsrStep 8 d h4 L 0
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
          (iterate countDegStep d L 0))
        (iterate prefixCsrStep d n (0, 0)))
      (Memory.write (outBase + n)
        ((Memory.spec 0).clientResult
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
            (iterate countDegStep d L 0))
          (iterate prefixCsrStep d n (0, 0))).2))
  dsimp only [d] at c2 c3 c4
  omega

/-- `ValidHistory` for `buildCsrProg`. -/
theorem validHistory_buildCsrProg {w n L inU inV outBase auxBase : ℕ} {s : Memory.State}
    (hL : L ≤ n)
    (hfrU : inU + L ≤ s.frontier) (hfrV : inV + L ≤ s.frontier)
    (hfrOut : outBase + 3 * n + 1 ≤ s.frontier) (hfrAux : auxBase + 2 * n ≤ s.frontier)
    (hfitOut : Fits w (outBase + 3 * n + 1)) (hfitAux : Fits w (auxBase + 2 * n)) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (buildCsrProg (((n, L), (inU, inV)), (outBase, auxBase)))) := by
  unfold buildCsrProg
  dsimp only
  have h0 := validHistory_fillRange (w := w) (base := auxBase) (val := 0) (len := n)
    (s := s) (by omega) (hfitAux.of_le (by omega))
  refine validHistory_bind_step h0 ?_
  have h1 : ∀ t : Memory.State, inU + L ≤ t.frontier → inV + L ≤ t.frontier →
      auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0)) := by
    intro t htU htV htA
    have hloop : ∀ k i (st : Memory.State), i + k = L →
        inU + L ≤ st.frontier → inV + L ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) k i)) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _; exact validHistory_pure w _ _
      | succ k ih =>
        intro i st hsum hsU hsV hsA
        change (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i) >>=
              iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) k))
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st
              (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i))) := by
          unfold countDegStep; dsimp only
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
          refine validHistory_ite (fun hu ↦ validHistory_ite (fun hv ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _)) (fun _ ↦ validHistory_pure w _ _)
          refine validHistory_read_bind (by omega) ?_
          have htail : ∀ st' : Memory.State, auxBase + 2 * n ≤ st'.frontier →
              (Memory.spec w).ValidHistory st'
                ((Memory.spec w).clientHistory st' (do
                  let cv ← Memory.read (auxBase + st.mem (inV + i))
                  if cv < 2 * n then Memory.write (auxBase + st.mem (inV + i)) (cv + 1)
                  pure (i + 1))) := fun st' hst' ↦
            validHistory_read_bind (by omega) (validHistory_ite (fun hcv ↦
              validHistory_write_bind (by omega) (hfitAux.of_le (by omega))
                (validHistory_pure w _ _)) (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_ite (fun hcu ↦
            validHistory_write_bind (by omega) (hfitAux.of_le (by omega))
              (htail _ (by dsimp only; exact hsA)))
            (fun _ ↦ htail _ hsA)
        refine validHistory_bind_step hv ?_
        have hres : (Memory.spec 0).clientResult st
            (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) = i + 1 := by
          unfold countDegStep; dsimp only
          rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientResult_bind_read]
              split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
            · rw [clientResult_bind_read]
              split_ifs <;> simp only [clientResult_bind_write, clientResult_pure]
          · rfl
          · rfl
        have hfr := Memory.frontier_le_clientState (w := 0) st
          (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i))
        rw [hres]
        exact ih (i + 1) _ (by omega) (hsU.trans hfr) (hsV.trans hfr) (hsA.trans hfr)
    exact hloop L 0 t (Nat.zero_add _) htU htV htA
  have h2 : ∀ t : Memory.State, outBase + 3 * n + 1 ≤ t.frontier → auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))) ∧
      ((Memory.spec 0).clientResult t
        (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))).2 ≤ 2 * n := by
    intro t htO htA
    have hloop : ∀ k r acc (st : Memory.State), r + k = n → acc ≤ 2 * n →
        outBase + 3 * n + 1 ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k (r, acc))) ∧
        ((Memory.spec 0).clientResult st
          (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k (r, acc))).2 ≤
          2 * n := by
      intro k
      induction k with
      | zero =>
        intro r acc st _ hacc _ _
        exact ⟨validHistory_pure w _ _, hacc⟩
      | succ k ih =>
        intro r acc st hsum hacc hsO hsA
        have heq_it : iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase))
            (k + 1) (r, acc) =
            (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)) >>=
              iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k) := rfl
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st
              (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)))) := by
          unfold prefixCsrStep; dsimp only
          refine validHistory_read_bind (by omega) (validHistory_ite (fun hle ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_write_bind (by omega) (hfitOut.of_le (by omega))
            (validHistory_write_bind (by dsimp only; omega) (hfitOut.of_le (by omega))
              (validHistory_pure w _ _))
        have hfr := Memory.frontier_le_clientState (w := 0) st
          (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)))
        have hstep_le : ((Memory.spec 0).clientResult st
            (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)))).1 = r + 1 ∧
            ((Memory.spec 0).clientResult st
              (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)))).2 ≤
              2 * n := by
          unfold prefixCsrStep; dsimp only
          rw [clientResult_bind_read]
          split_ifs with hle
          · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
            exact ⟨rfl, by omega⟩
          · rw [clientResult_pure]
            exact ⟨rfl, hacc⟩
        set p1 := (Memory.spec 0).clientResult st
          (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc)))
        obtain ⟨hv_rest, hle_rest⟩ := ih p1.1 p1.2
          ((Memory.spec 0).clientState st
            (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), (r, acc))))
          (by omega) hstep_le.2 (hsO.trans hfr) (hsA.trans hfr)
        rw [heq_it]
        refine ⟨validHistory_bind_step hv (by simpa only [Prod.mk.eta] using hv_rest), ?_⟩
        rw [clientResult_bind]
        exact hle_rest
    exact hloop n 0 0 t (Nat.zero_add _) (Nat.zero_le _) htO htA
  have h3 : ∀ t : Memory.State, inU + L ≤ t.frontier → inV + L ≤ t.frontier →
      outBase + 3 * n + 1 ≤ t.frontier → auxBase + 2 * n ≤ t.frontier →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0)) := by
    intro t htU htV htO htA
    have hloop : ∀ k i (st : Memory.State), i + k = L →
        inU + L ≤ st.frontier → inV + L ≤ st.frontier →
        outBase + 3 * n + 1 ≤ st.frontier → auxBase + 2 * n ≤ st.frontier →
        (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k i)) := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _ _ _; exact validHistory_pure w _ _
      | succ k ih =>
        intro i st hsum hsU hsV hsO hsA
        change (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st
            (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i) >>=
              iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k))
        have hv : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st
              (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i))) := by
          unfold backfillCsrStep; dsimp only
          refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
          refine validHistory_ite (fun hu ↦ validHistory_ite (fun hv ↦ ?_)
            (fun _ ↦ validHistory_pure w _ _)) (fun _ ↦ validHistory_pure w _ _)
          refine validHistory_read_bind (by omega) ?_
          have htail : ∀ st' : Memory.State, outBase + 3 * n + 1 ≤ st'.frontier →
              auxBase + 2 * n ≤ st'.frontier →
              (Memory.spec w).ValidHistory st'
                ((Memory.spec w).clientHistory st' (do
                  let pv ← Memory.read (auxBase + n + st.mem (inV + i))
                  if pv < 2 * n then
                    Memory.write (outBase + n + 1 + pv) (st.mem (inU + i))
                    Memory.write (auxBase + n + st.mem (inV + i)) (pv + 1)
                  pure (i + 1))) := fun st' hstO hstA ↦
            validHistory_read_bind (by omega) (validHistory_ite (fun hpv ↦
              validHistory_write_bind (by omega) (hfitOut.of_le (by omega))
                (validHistory_write_bind (by dsimp only; omega) (hfitAux.of_le (by omega))
                  (validHistory_pure w _ _))) (fun _ ↦ validHistory_pure w _ _))
          exact validHistory_ite (fun hpu ↦
            validHistory_write_bind (by omega) (hfitOut.of_le (by omega))
              (validHistory_write_bind (by dsimp only; omega) (hfitAux.of_le (by omega))
                (htail _ (by dsimp only; exact hsO) (by dsimp only; exact hsA))))
            (fun _ ↦ htail _ hsO hsA)
        refine validHistory_bind_step hv ?_
        have hres : (Memory.spec 0).clientResult st
            (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) = i + 1 := by
          unfold backfillCsrStep; dsimp only
          rw [clientResult_bind_read, clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_read]
              split_ifs
              · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
              · rfl
            · rw [clientResult_bind_read]
              split_ifs
              · rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure]
              · rfl
          · rfl
          · rfl
        have hfr := Memory.frontier_le_clientState (w := 0) st
          (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i))
        rw [hres]
        exact ih (i + 1) _ (by omega) (hsU.trans hfr) (hsV.trans hfr) (hsO.trans hfr)
          (hsA.trans hfr)
    exact hloop L 0 t (Nat.zero_add _) htU htV htO htA
  have hfr0 := Memory.frontier_le_clientState (w := 0) s (fillRange ((auxBase, 0), n))
  refine validHistory_bind_step (h1 _ (hfrU.trans hfr0) (hfrV.trans hfr0) (hfrAux.trans hfr0)) ?_
  have hfr1 := hfr0.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
    (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0))
  obtain ⟨hv2, hle2⟩ := h2 _ (hfrOut.trans hfr1) (hfrAux.trans hfr1)
  refine validHistory_bind_step hv2 ?_
  have hfr2 := hfr1.trans (Memory.frontier_le_clientState (w := 0)
    ((Memory.spec 0).clientState
      ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
      (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0))
    (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0)))
  refine validHistory_write_bind (by omega) (hfitOut.of_le (by omega)) ?_
  have hfr3 : s.frontier ≤
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState
            ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
            (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0))
          (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0)))
        (Memory.write (outBase + n)
          ((Memory.spec 0).clientResult
            ((Memory.spec 0).clientState
              ((Memory.spec 0).clientState s (fillRange ((auxBase, 0), n)))
              (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0))
            (iterate prefixCsrStep
              (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))).2)).frontier :=
    hfr2
  exact validHistory_bind_step
    (h3 _ (hfrU.trans hfr3) (hfrV.trans hfr3) (hfrOut.trans hfr3) (hfrAux.trans hfr3))
    (validHistory_pure w _ _)

/-- Number of incident edge-endpoint occurrences of vertex `r` among edges `0 .. k - 1`. -/
private def degPrefix (inU inV : ℕ) (mem : ℕ → ℕ) (r : ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i ↦ mem (inU + i) = r)).card +
    ((Finset.range k).filter (fun i ↦ mem (inV + i) = r)).card

private theorem degPrefix_zero (inU inV : ℕ) (mem : ℕ → ℕ) (r : ℕ) :
    degPrefix inU inV mem r 0 = 0 := by
  simp [degPrefix]

private theorem degPrefix_succ (inU inV : ℕ) (mem : ℕ → ℕ) (r k : ℕ) :
    degPrefix inU inV mem r (k + 1) =
      degPrefix inU inV mem r k +
        (if mem (inU + k) = r then 1 else 0) + (if mem (inV + k) = r then 1 else 0) := by
  unfold degPrefix
  have haux : ∀ (f : ℕ → ℕ),
      ((Finset.range (k + 1)).filter (fun i ↦ f i = r)).card =
        ((Finset.range k).filter (fun i ↦ f i = r)).card + (if f k = r then 1 else 0) := by
    intro f
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [Nat.add_zero]
  rw [haux (fun i ↦ mem (inU + i)), haux (fun i ↦ mem (inV + i))]
  omega

private theorem degPrefix_le_two_mul (inU inV : ℕ) (mem : ℕ → ℕ) (r k : ℕ) :
    degPrefix inU inV mem r k ≤ 2 * k := by
  unfold degPrefix
  have h1 : ((Finset.range k).filter (fun i ↦ mem (inU + i) = r)).card ≤ k :=
    (Finset.card_filter_le (Finset.range k) (fun i ↦ mem (inU + i) = r)).trans_eq
      (Finset.card_range k)
  have h2 : ((Finset.range k).filter (fun i ↦ mem (inV + i) = r)).card ≤ k :=
    (Finset.card_filter_le (Finset.range k) (fun i ↦ mem (inV + i) = r)).trans_eq
      (Finset.card_range k)
  omega

private theorem degPrefix_mono (inU inV : ℕ) (mem : ℕ → ℕ) (r : ℕ) {a b : ℕ} (hab : a ≤ b) :
    degPrefix inU inV mem r a ≤ degPrefix inU inV mem r b := by
  unfold degPrefix
  have h1 : ((Finset.range a).filter (fun i ↦ mem (inU + i) = r)).card ≤
      ((Finset.range b).filter (fun i ↦ mem (inU + i) = r)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have h2 : ((Finset.range a).filter (fun i ↦ mem (inV + i) = r)).card ≤
      ((Finset.range b).filter (fun i ↦ mem (inV + i) = r)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  omega

private theorem sum_degPrefix_full (n L inU inV : ℕ) (mem : ℕ → ℕ) (k : ℕ) :
    ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.1 < k), degPrefix inU inV mem r.1 L =
      ((Finset.range L).filter (fun i ↦ mem (inU + i) < min k n)).card +
        ((Finset.range L).filter (fun i ↦ mem (inV + i) < min k n)).card := by
  unfold degPrefix
  rw [Finset.sum_add_distrib]
  have hside : ∀ (f : ℕ → ℕ),
      ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.1 < k),
        ((Finset.range L).filter (fun i ↦ f i = r.1)).card =
        ((Finset.range L).filter (fun i ↦ f i < min k n)).card := by
    intro f
    rw [← Finset.card_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨r, hrk, hiL, hfi⟩
        exact ⟨hiL, hfi ▸ hrk, hfi ▸ r.2⟩
      · rintro ⟨hiL, hfk, hfn⟩
        exact ⟨⟨f i, hfn⟩, hfk, hiL, rfl⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter] at hi₁ hi₂
      exact hne (Fin.ext (hi₁.2.symm.trans hi₂.2))
  rw [hside (fun i ↦ mem (inU + i)), hside (fun i ↦ mem (inV + i))]

private def csrPref (n L inU inV : ℕ) (mem : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ r ∈ (Finset.univ : Finset (Fin n)).filter (fun r ↦ r.1 < k), degPrefix inU inV mem r.1 L

private theorem csrPref_zero (n L inU inV : ℕ) (mem : ℕ → ℕ) :
    csrPref n L inU inV mem 0 = 0 := by
  simp [csrPref]

private theorem csrPref_mono (n L inU inV : ℕ) (mem : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    csrPref n L inU inV mem a ≤ csrPref n L inU inV mem b := by
  unfold csrPref
  exact Finset.sum_le_sum_of_subset (fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; omega)

private theorem csrPref_succ (n L inU inV : ℕ) (mem : ℕ → ℕ) (r : Fin n) :
    csrPref n L inU inV mem (r.1 + 1) =
      csrPref n L inU inV mem r.1 + degPrefix inU inV mem r.1 L := by
  unfold csrPref
  have hset : (Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1 + 1)) =
      insert r (Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnm : r ∉ Finset.univ.filter (fun x : Fin n ↦ x.1 < r.1) := by simp
  rw [hset, Finset.sum_insert hnm, add_comm]

private theorem csrPref_n {n L inU inV : ℕ} {mem : ℕ → ℕ}
    (hedges : ∀ i < L, mem (inU + i) < n ∧ mem (inV + i) < n ∧ mem (inU + i) ≠ mem (inV + i)) :
    csrPref n L inU inV mem n = 2 * L := by
  unfold csrPref
  rw [sum_degPrefix_full, min_self]
  have h1 : (Finset.range L).filter (fun i ↦ mem (inU + i) < n) = Finset.range L := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hi; exact (hedges i hi).1
  have h2 : (Finset.range L).filter (fun i ↦ mem (inV + i) < n) = Finset.range L := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hi; exact (hedges i hi).2.1
  rw [h1, h2, Finset.card_range]; omega

private theorem countDeg_spec {n L inU inV outBase auxBase : ℕ} {baseMem : ℕ → ℕ} (hL : L ≤ n)
    (hdisj_U_aux : inU + L ≤ auxBase ∨ auxBase + 2 * n ≤ inU)
    (hdisj_V_aux : inV + L ≤ auxBase ∨ auxBase + 2 * n ≤ inV)
    (hedges : ∀ i < L, baseMem (inU + i) < n ∧ baseMem (inV + i) < n ∧
      baseMem (inU + i) ≠ baseMem (inV + i)) :
    ∀ k i (st : Memory.State), i + k = L →
      (∀ j < L, st.mem (inU + j) = baseMem (inU + j) ∧ st.mem (inV + j) = baseMem (inV + j)) →
      (∀ r : Fin n, st.mem (auxBase + r.1) = degPrefix inU inV baseMem r.1 i) →
      let t := (Memory.spec 0).clientState st
        (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) k i)
      t.frontier = st.frontier ∧
        (∀ r : Fin n, t.mem (auxBase + r.1) = degPrefix inU inV baseMem r.1 L) ∧
        (∀ a, a < auxBase ∨ auxBase + n ≤ a → t.mem a = st.mem a) := by
  intro k
  induction k with
  | zero =>
    intro i st hsum _ hdeg
    have hi : i = L := by omega
    subst hi
    exact ⟨rfl, hdeg, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro i st hsum hUV hdeg
    dsimp only
    rw [show iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) (k + 1) i =
      (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i) >>=
        iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) k) from rfl,
      clientState_bind]
    have hi : i < L := by omega
    obtain ⟨hu_lt, hv_lt, huv_ne⟩ := hedges i hi
    obtain ⟨hu_eq, hv_eq⟩ := hUV i hi
    let u₀ : Fin n := ⟨baseMem (inU + i), hu_lt⟩
    let v₀ : Fin n := ⟨baseMem (inV + i), hv_lt⟩
    have hcu_lt : st.mem (auxBase + u₀.1) < 2 * n := by
      rw [hdeg u₀]
      exact lt_of_le_of_lt (degPrefix_le_two_mul inU inV baseMem u₀.1 i) (by omega)
    let mem1 := Function.update st.mem (auxBase + u₀.1) (st.mem (auxBase + u₀.1) + 1)
    have hcv_eq : mem1 (auxBase + v₀.1) = st.mem (auxBase + v₀.1) :=
      Function.update_of_ne (by dsimp only [u₀, v₀]; omega) _ _
    have hcv_lt : mem1 (auxBase + v₀.1) < 2 * n := by
      rw [hcv_eq, hdeg v₀]
      exact lt_of_le_of_lt (degPrefix_le_two_mul inU inV baseMem v₀.1 i) (by omega)
    let mem2 := Function.update mem1 (auxBase + v₀.1) (mem1 (auxBase + v₀.1) + 1)
    have hstep_res : (Memory.spec 0).clientResult st
        (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) = i + 1 := by
      unfold countDegStep; dsimp only
      rw [clientResult_bind_read, hu_eq, clientResult_bind_read, hv_eq]
      simp only [hu_lt, hv_lt, ↓reduceIte]
      rw [clientResult_bind_read]
      have hcu_lt' : st.mem (auxBase + baseMem (inU + i)) < 2 * n := hcu_lt
      simp only [hcu_lt', ↓reduceIte]
      rw [clientResult_bind_write, clientResult_bind_read]
      have hcv_lt' : mem1 (auxBase + baseMem (inV + i)) < 2 * n := hcv_lt
      simp only [show Function.update st.mem (auxBase + baseMem (inU + i))
        (st.mem (auxBase + baseMem (inU + i)) + 1) (auxBase + baseMem (inV + i)) =
        mem1 (auxBase + baseMem (inV + i)) from rfl, hcv_lt', ↓reduceIte,
        clientResult_bind_write, clientResult_pure]
    have hstep_st : (Memory.spec 0).clientState st
        (countDegStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) =
        ⟨mem2, st.frontier⟩ := by
      unfold countDegStep; dsimp only
      rw [clientState_bind_read, hu_eq, clientState_bind_read, hv_eq]
      simp only [hu_lt, hv_lt, ↓reduceIte]
      rw [clientState_bind_read]
      have hcu_lt' : st.mem (auxBase + baseMem (inU + i)) < 2 * n := hcu_lt
      simp only [hcu_lt', ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_read]
      have hcv_lt' : mem1 (auxBase + baseMem (inV + i)) < 2 * n := hcv_lt
      simp only [show Function.update st.mem (auxBase + baseMem (inU + i))
        (st.mem (auxBase + baseMem (inU + i)) + 1) (auxBase + baseMem (inV + i)) =
        mem1 (auxBase + baseMem (inV + i)) from rfl, hcv_lt', ↓reduceIte]
      rw [clientState_bind_write, clientState_pure]
    rw [hstep_res, hstep_st]
    have hUV' : ∀ j < L, mem2 (inU + j) = baseMem (inU + j) ∧
        mem2 (inV + j) = baseMem (inV + j) := fun j hj ↦ by
      dsimp only [mem2, mem1]
      exact ⟨by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          (hUV j hj).1],
        by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          (hUV j hj).2]⟩
    have hdeg' : ∀ r : Fin n, mem2 (auxBase + r.1) = degPrefix inU inV baseMem r.1 (i + 1) := by
      intro r
      rw [degPrefix_succ]
      dsimp only [mem2]
      by_cases hrv : baseMem (inV + i) = r.1
      · have hru : baseMem (inU + i) ≠ r.1 := fun h ↦ huv_ne (h.trans hrv.symm)
        have heq_addr : auxBase + r.1 = auxBase + v₀.1 := by dsimp only [v₀]; omega
        rw [heq_addr, Function.update_self, hcv_eq, ← heq_addr, hdeg r]
        simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
      · have hne_v : auxBase + r.1 ≠ auxBase + v₀.1 := by dsimp only [v₀]; omega
        rw [Function.update_of_ne hne_v]
        dsimp only [mem1]
        by_cases hru : baseMem (inU + i) = r.1
        · have heq_addr : auxBase + r.1 = auxBase + u₀.1 := by dsimp only [u₀]; omega
          rw [heq_addr, Function.update_self, ← heq_addr, hdeg r]
          simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
        · have hne_u : auxBase + r.1 ≠ auxBase + u₀.1 := by dsimp only [u₀]; omega
          rw [Function.update_of_ne hne_u, hdeg r]
          simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
    obtain ⟨hfr', hdeg_end, hpres'⟩ := ih (i + 1) ⟨mem2, st.frontier⟩ (by omega) hUV' hdeg'
    refine ⟨hfr', hdeg_end, fun a ha ↦ ?_⟩
    rw [hpres' a ha]; dsimp only [mem2, mem1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private theorem prefixCsr_spec {n L inU inV outBase auxBase : ℕ} {baseMem : ℕ → ℕ} (hL : L ≤ n)
    (hdisj_out_aux : outBase + 3 * n + 1 ≤ auxBase ∨ auxBase + 2 * n ≤ outBase)
    (hedges : ∀ i < L, baseMem (inU + i) < n ∧ baseMem (inV + i) < n ∧
      baseMem (inU + i) ≠ baseMem (inV + i)) :
    ∀ k idx (st : Memory.State), idx + k = n →
      (∀ r : Fin n, st.mem (auxBase + r.1) = degPrefix inU inV baseMem r.1 L) →
      let res := (Memory.spec 0).clientResult st
        (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k
          (idx, csrPref n L inU inV baseMem idx))
      let t := (Memory.spec 0).clientState st
        (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k
          (idx, csrPref n L inU inV baseMem idx))
      res = (n, csrPref n L inU inV baseMem n) ∧ t.frontier = st.frontier ∧
        (∀ r : Fin n, idx ≤ r.1 →
          t.mem (outBase + r.1) = csrPref n L inU inV baseMem r.1 ∧
          t.mem (auxBase + n + r.1) = csrPref n L inU inV baseMem r.1) ∧
        (∀ a, (∀ j, idx ≤ j → j < n → a ≠ outBase + j ∧ a ≠ auxBase + n + j) →
          t.mem a = st.mem a) := by
  intro k
  induction k with
  | zero =>
    intro idx st hsum _
    have hidx : idx = n := by omega
    subst hidx
    exact ⟨rfl, rfl, fun r hr ↦ by omega, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro idx st hsum hdeg
    dsimp only
    have heq_it : iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase))
        (k + 1) (idx, csrPref n L inU inV baseMem idx) =
        (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)),
            (idx, csrPref n L inU inV baseMem idx)) >>=
          iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k) := rfl
    rw [heq_it, clientResult_bind, clientState_bind]
    have hidx : idx < n := by omega
    have hc : st.mem (auxBase + idx) = degPrefix inU inV baseMem idx L := hdeg ⟨idx, hidx⟩
    have hsum_le : st.mem (auxBase + idx) ≤ 2 * n - csrPref n L inU inV baseMem idx := by
      have h1 : csrPref n L inU inV baseMem (idx + 1) ≤ 2 * L :=
        (csrPref_mono n L inU inV baseMem (by omega : idx + 1 ≤ n)).trans_eq (csrPref_n hedges)
      have h2 := csrPref_succ n L inU inV baseMem ⟨idx, hidx⟩
      dsimp only at h2
      omega
    have hacc_eq : csrPref n L inU inV baseMem idx + st.mem (auxBase + idx) =
        csrPref n L inU inV baseMem (idx + 1) := by
      rw [hc]; exact (csrPref_succ n L inU inV baseMem ⟨idx, hidx⟩).symm
    let mem1 := Function.update
      (Function.update st.mem (outBase + idx) (csrPref n L inU inV baseMem idx))
      (auxBase + n + idx) (csrPref n L inU inV baseMem idx)
    have hstep_res : (Memory.spec 0).clientResult st
        (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)),
          (idx, csrPref n L inU inV baseMem idx))) =
        (idx + 1, csrPref n L inU inV baseMem (idx + 1)) := by
      unfold prefixCsrStep; dsimp only
      rw [clientResult_bind_read]
      simp only [hsum_le, ↓reduceIte]
      rw [clientResult_bind_write, clientResult_bind_write, clientResult_pure, hacc_eq]
    have hstep_st : (Memory.spec 0).clientState st
        (prefixCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)),
          (idx, csrPref n L inU inV baseMem idx))) = ⟨mem1, st.frontier⟩ := by
      unfold prefixCsrStep; dsimp only
      rw [clientState_bind_read]
      simp only [hsum_le, ↓reduceIte]
      rw [clientState_bind_write, clientState_bind_write, clientState_pure]
    rw [hstep_res, hstep_st]
    have hdeg' : ∀ r : Fin n, mem1 (auxBase + r.1) = degPrefix inU inV baseMem r.1 L := fun r ↦ by
      dsimp only [mem1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hdeg r]
    obtain ⟨hres', hfr', hset', hpres'⟩ := ih (idx + 1) ⟨mem1, st.frontier⟩ (by omega) hdeg'
    refine ⟨hres', hfr', fun r hr ↦ ?_, fun a ha ↦ ?_⟩
    · rcases eq_or_lt_of_le hr with heq | hlt
      · rw [← heq]
        refine ⟨?_, ?_⟩
        · rw [hpres' _ (fun j h1 h2 ↦ ⟨by omega, by omega⟩)]; dsimp only [mem1]
          rw [Function.update_of_ne (by omega), Function.update_self]
        · rw [hpres' _ (fun j h1 h2 ↦ ⟨by omega, by omega⟩)]; dsimp only [mem1]
          rw [Function.update_self]
      · exact hset' r (by omega)
    · rw [hpres' a (fun j h1 h2 ↦ ha j (by omega) h2)]; dsimp only [mem1]
      have ha0 := ha idx le_rfl hidx
      rw [Function.update_of_ne ha0.2, Function.update_of_ne ha0.1]

private theorem backfillCsrStep_exec {n L inU inV outBase auxBase i u v : ℕ}
    {st : Memory.State}
    (hu_eq : st.mem (inU + i) = u) (hv_eq : st.mem (inV + i) = v)
    (hu_lt : u < n) (hv_lt : v < n)
    (hpu_lt : st.mem (auxBase + n + u) < 2 * n)
    (hdisj_out_aux : outBase + 3 * n + 1 ≤ auxBase ∨ auxBase + 2 * n ≤ outBase)
    (huv_ne : u ≠ v)
    (hpv_lt : st.mem (auxBase + n + v) < 2 * n) :
    let pu := st.mem (auxBase + n + u)
    let pv := st.mem (auxBase + n + v)
    let mem1 := Function.update
      (Function.update st.mem (outBase + n + 1 + pu) v) (auxBase + n + u) (pu + 1)
    let mem2 := Function.update
      (Function.update mem1 (outBase + n + 1 + pv) u) (auxBase + n + v) (pv + 1)
    (Memory.spec 0).clientResult st
      (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) = i + 1 ∧
    (Memory.spec 0).clientState st
      (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i)) =
      ⟨mem2, st.frontier⟩ := by
  set pu := st.mem (auxBase + n + u)
  set pv := st.mem (auxBase + n + v)
  have hpv_eq1 : Function.update
      (Function.update st.mem (outBase + n + 1 + pu) v) (auxBase + n + u) (pu + 1)
      (auxBase + n + v) = pv := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  constructor
  · unfold backfillCsrStep; dsimp only
    rw [clientResult_bind_read, hu_eq, clientResult_bind_read, hv_eq]
    simp only [hu_lt, hv_lt, ↓reduceIte]
    rw [clientResult_bind_read]
    have hpu_lt' : st.mem (auxBase + n + u) < 2 * n := hpu_lt
    simp only [hpu_lt', ↓reduceIte]
    rw [clientResult_bind_write, clientResult_bind_write, clientResult_bind_read]
    simp only [show Function.update (Function.update st.mem
      (outBase + n + 1 + st.mem (auxBase + n + u)) v) (auxBase + n + u)
      (st.mem (auxBase + n + u) + 1) (auxBase + n + v) = pv from hpv_eq1,
      hpv_lt, ↓reduceIte, clientResult_bind_write, clientResult_pure]
  · unfold backfillCsrStep; dsimp only
    rw [clientState_bind_read, hu_eq, clientState_bind_read, hv_eq]
    simp only [hu_lt, hv_lt, ↓reduceIte]
    rw [clientState_bind_read]
    have hpu_lt' : st.mem (auxBase + n + u) < 2 * n := hpu_lt
    simp only [hpu_lt', ↓reduceIte]
    rw [clientState_bind_write, clientState_bind_write, clientState_bind_read]
    simp only [show Function.update (Function.update st.mem
      (outBase + n + 1 + st.mem (auxBase + n + u)) v) (auxBase + n + u)
      (st.mem (auxBase + n + u) + 1) (auxBase + n + v) = pv from hpv_eq1,
      hpv_lt, ↓reduceIte]
    rw [clientState_bind_write, clientState_bind_write, clientState_pure]

private theorem backfillCsr_spec {n L inU inV outBase auxBase : ℕ} {baseMem : ℕ → ℕ} (hL : L ≤ n)
    (hdisj_out_aux : outBase + 3 * n + 1 ≤ auxBase ∨ auxBase + 2 * n ≤ outBase)
    (hdisj_U_out : inU + L ≤ outBase ∨ outBase + 3 * n + 1 ≤ inU)
    (hdisj_V_out : inV + L ≤ outBase ∨ outBase + 3 * n + 1 ≤ inV)
    (hdisj_U_aux : inU + L ≤ auxBase ∨ auxBase + 2 * n ≤ inU)
    (hdisj_V_aux : inV + L ≤ auxBase ∨ auxBase + 2 * n ≤ inV)
    (hedges : ∀ i < L, baseMem (inU + i) < n ∧ baseMem (inV + i) < n ∧
      baseMem (inU + i) ≠ baseMem (inV + i)) :
    ∀ k i (st : Memory.State), i + k = L →
      (∀ j < L, st.mem (inU + j) = baseMem (inU + j) ∧ st.mem (inV + j) = baseMem (inV + j)) →
      (∀ r : Fin n, st.mem (auxBase + n + r.1) =
        csrPref n L inU inV baseMem r.1 + degPrefix inU inV baseMem r.1 i) →
      (∀ r : Fin n, ∀ j, csrPref n L inU inV baseMem r.1 ≤ j →
        j < csrPref n L inU inV baseMem r.1 + degPrefix inU inV baseMem r.1 i →
        ∃ hv : st.mem (outBase + n + 1 + j) < n,
          (edgeArrayGraph n L inU inV baseMem).Adj r ⟨st.mem (outBase + n + 1 + j), hv⟩) →
      (∀ idx < i,
        (∃ ju, csrPref n L inU inV baseMem (baseMem (inU + idx)) ≤ ju ∧
          ju < csrPref n L inU inV baseMem (baseMem (inU + idx)) +
            degPrefix inU inV baseMem (baseMem (inU + idx)) i ∧
          st.mem (outBase + n + 1 + ju) = baseMem (inV + idx)) ∧
        (∃ jv, csrPref n L inU inV baseMem (baseMem (inV + idx)) ≤ jv ∧
          jv < csrPref n L inU inV baseMem (baseMem (inV + idx)) +
            degPrefix inU inV baseMem (baseMem (inV + idx)) i ∧
          st.mem (outBase + n + 1 + jv) = baseMem (inU + idx))) →
      let t := (Memory.spec 0).clientState st
        (iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k i)
      t.frontier = st.frontier ∧
        (∀ r : Fin n, ∀ j, csrPref n L inU inV baseMem r.1 ≤ j →
          j < csrPref n L inU inV baseMem (r.1 + 1) →
          ∃ hv : t.mem (outBase + n + 1 + j) < n,
            (edgeArrayGraph n L inU inV baseMem).Adj r ⟨t.mem (outBase + n + 1 + j), hv⟩) ∧
        (∀ idx < L,
          (∃ ju, csrPref n L inU inV baseMem (baseMem (inU + idx)) ≤ ju ∧
            ju < csrPref n L inU inV baseMem (baseMem (inU + idx) + 1) ∧
            t.mem (outBase + n + 1 + ju) = baseMem (inV + idx)) ∧
          (∃ jv, csrPref n L inU inV baseMem (baseMem (inV + idx)) ≤ jv ∧
            jv < csrPref n L inU inV baseMem (baseMem (inV + idx) + 1) ∧
            t.mem (outBase + n + 1 + jv) = baseMem (inU + idx))) ∧
        (∀ a, (a < outBase + n + 1 ∨ outBase + 3 * n + 1 ≤ a) →
          (a < auxBase + n ∨ auxBase + 2 * n ≤ a) → t.mem a = st.mem a) := by
  have hpref_le : ∀ m ≤ n, csrPref n L inU inV baseMem m ≤ 2 * L := fun m hm ↦
    (csrPref_mono n L inU inV baseMem hm).trans_eq (csrPref_n hedges)
  have hne_oa : ∀ a < 2 * n, ∀ b < n, auxBase + n + b ≠ outBase + n + 1 + a := by
    intro a ha b hb; rcases hdisj_out_aux with h | h <;> omega
  have hne_ao : ∀ a < 2 * n, ∀ b < n, outBase + n + 1 + a ≠ auxBase + n + b :=
    fun a ha b hb ↦ (hne_oa a ha b hb).symm
  have hne_uo : ∀ j < L, ∀ a < 2 * n, inU + j ≠ outBase + n + 1 + a := by
    intro j hj a ha; rcases hdisj_U_out with h | h <;> omega
  have hne_vo : ∀ j < L, ∀ a < 2 * n, inV + j ≠ outBase + n + 1 + a := by
    intro j hj a ha; rcases hdisj_V_out with h | h <;> omega
  have hne_ua : ∀ j < L, ∀ b < n, inU + j ≠ auxBase + n + b := by
    intro j hj b hb; rcases hdisj_U_aux with h | h <;> omega
  have hne_va : ∀ j < L, ∀ b < n, inV + j ≠ auxBase + n + b := by
    intro j hj b hb; rcases hdisj_V_aux with h | h <;> omega
  clear hdisj_U_out hdisj_V_out hdisj_U_aux hdisj_V_aux
  intro k
  induction k with
  | zero =>
    intro i st hsum _ _ hdom hsurj
    have hi : i = L := by omega
    rw [hi] at hdom hsurj
    refine ⟨rfl, fun r j h1 h2 ↦ ?_, fun idx hidx ↦ ?_, fun _ _ _ ↦ rfl⟩
    · rw [csrPref_succ] at h2
      exact hdom r j h1 h2
    · obtain ⟨hu_lt, hv_lt, _⟩ := hedges idx hidx
      obtain ⟨⟨ju, h1, h2, h3⟩, ⟨jv, h4, h5, h6⟩⟩ := hsurj idx hidx
      have hsu := csrPref_succ n L inU inV baseMem ⟨baseMem (inU + idx), hu_lt⟩
      have hsv := csrPref_succ n L inU inV baseMem ⟨baseMem (inV + idx), hv_lt⟩
      dsimp only at hsu hsv
      exact ⟨⟨ju, h1, hsu.symm ▸ h2, h3⟩, ⟨jv, h4, hsv.symm ▸ h5, h6⟩⟩
  | succ k ih =>
    intro i st hsum hUV hcur hdom hsurj
    dsimp only
    rw [show iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) (k + 1) i =
      (backfillCsrStep ((((n, L), (inU, inV)), (outBase, auxBase)), i) >>=
        iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) k) from rfl,
      clientState_bind]
    have hi : i < L := by omega
    obtain ⟨hu_lt, hv_lt, huv_ne⟩ := hedges i hi
    obtain ⟨hu_eq, hv_eq⟩ := hUV i hi
    let u₀ : Fin n := ⟨baseMem (inU + i), hu_lt⟩
    let v₀ : Fin n := ⟨baseMem (inV + i), hv_lt⟩
    have hpu_eq : st.mem (auxBase + n + u₀.1) =
        csrPref n L inU inV baseMem u₀.1 + degPrefix inU inV baseMem u₀.1 i := hcur u₀
    have hpv_eq : st.mem (auxBase + n + v₀.1) =
        csrPref n L inU inV baseMem v₀.1 + degPrefix inU inV baseMem v₀.1 i := hcur v₀
    have hdu_lt : degPrefix inU inV baseMem u₀.1 i < degPrefix inU inV baseMem u₀.1 L := by
      have hstep := degPrefix_succ inU inV baseMem u₀.1 i
      simp only [show baseMem (inU + i) = u₀.1 from rfl, ↓reduceIte] at hstep
      have hmono := degPrefix_mono inU inV baseMem u₀.1 (show i + 1 ≤ L by omega)
      omega
    have hdv_lt : degPrefix inU inV baseMem v₀.1 i < degPrefix inU inV baseMem v₀.1 L := by
      have hstep := degPrefix_succ inU inV baseMem v₀.1 i
      simp only [show baseMem (inV + i) = v₀.1 from rfl, ↓reduceIte] at hstep
      have hmono := degPrefix_mono inU inV baseMem v₀.1 (show i + 1 ≤ L by omega)
      omega
    set pu := st.mem (auxBase + n + u₀.1)
    set pv := st.mem (auxBase + n + v₀.1)
    have hpu_lt_end : pu < csrPref n L inU inV baseMem (u₀.1 + 1) := by
      rw [hpu_eq, csrPref_succ]; omega
    have hpv_lt_end : pv < csrPref n L inU inV baseMem (v₀.1 + 1) := by
      rw [hpv_eq, csrPref_succ]; omega
    have hpu_lt : pu < 2 * n :=
      lt_of_lt_of_le hpu_lt_end ((hpref_le (u₀.1 + 1) (by omega)).trans (by omega))
    have hpv_lt : pv < 2 * n :=
      lt_of_lt_of_le hpv_lt_end ((hpref_le (v₀.1 + 1) (by omega)).trans (by omega))
    have hpu_ne_pv : pu ≠ pv := by
      intro heq
      rcases lt_or_gt_of_ne huv_ne with hlt | hgt
      · have := csrPref_mono n L inU inV baseMem
          (show u₀.1 + 1 ≤ v₀.1 by dsimp only [u₀, v₀]; omega)
        omega
      · have := csrPref_mono n L inU inV baseMem
          (show v₀.1 + 1 ≤ u₀.1 by dsimp only [u₀, v₀]; omega)
        omega
    let mem1 := Function.update
      (Function.update st.mem (outBase + n + 1 + pu) v₀.1) (auxBase + n + u₀.1) (pu + 1)
    let mem2 := Function.update
      (Function.update mem1 (outBase + n + 1 + pv) u₀.1) (auxBase + n + v₀.1) (pv + 1)
    obtain ⟨hstep_res, hstep_st⟩ :=
      backfillCsrStep_exec (L := L) hu_eq hv_eq hu_lt hv_lt hpu_lt hdisj_out_aux huv_ne hpv_lt
    rw [hstep_res, hstep_st]
    clear hstep_res hstep_st hdisj_out_aux
    have hUV' : ∀ j < L, mem2 (inU + j) = baseMem (inU + j) ∧
        mem2 (inV + j) = baseMem (inV + j) := fun j hj ↦ by
      dsimp only [mem2, mem1]
      exact ⟨by rw [Function.update_of_ne (hne_ua j hj v₀.1 v₀.2),
          Function.update_of_ne (hne_uo j hj pv hpv_lt),
          Function.update_of_ne (hne_ua j hj u₀.1 u₀.2),
          Function.update_of_ne (hne_uo j hj pu hpu_lt), (hUV j hj).1],
        by rw [Function.update_of_ne (hne_va j hj v₀.1 v₀.2),
          Function.update_of_ne (hne_vo j hj pv hpv_lt),
          Function.update_of_ne (hne_va j hj u₀.1 u₀.2),
          Function.update_of_ne (hne_vo j hj pu hpu_lt), (hUV j hj).2]⟩
    have hcur' : ∀ r : Fin n, mem2 (auxBase + n + r.1) =
        csrPref n L inU inV baseMem r.1 + degPrefix inU inV baseMem r.1 (i + 1) := by
      intro r
      rw [degPrefix_succ]
      dsimp only [mem2]
      by_cases hrv : baseMem (inV + i) = r.1
      · have hru : baseMem (inU + i) ≠ r.1 := fun h ↦ huv_ne (h.trans hrv.symm)
        have haddr : auxBase + n + r.1 = auxBase + n + v₀.1 := by dsimp only [v₀]; omega
        rw [haddr, Function.update_self, hpv_eq]
        simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
        have hveq : v₀.1 = r.1 := hrv
        rw [hveq]; omega
      · have hne_v : auxBase + n + r.1 ≠ auxBase + n + v₀.1 := by dsimp only [v₀]; omega
        rw [Function.update_of_ne hne_v, Function.update_of_ne (hne_oa pv hpv_lt r.1 r.2)]
        dsimp only [mem1]
        by_cases hru : baseMem (inU + i) = r.1
        · have haddr : auxBase + n + r.1 = auxBase + n + u₀.1 := by dsimp only [u₀]; omega
          rw [haddr, Function.update_self, hpu_eq]
          simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
          have hueq : u₀.1 = r.1 := hru
          rw [hueq]; omega
        · have hne_u : auxBase + n + r.1 ≠ auxBase + n + u₀.1 := by dsimp only [u₀]; omega
          rw [Function.update_of_ne hne_u, Function.update_of_ne (hne_oa pu hpu_lt r.1 r.2), hcur r]
          simp only [hru, hrv, ↓reduceIte, Nat.add_zero]
    have hdom' : ∀ r : Fin n, ∀ j, csrPref n L inU inV baseMem r.1 ≤ j →
        j < csrPref n L inU inV baseMem r.1 + degPrefix inU inV baseMem r.1 (i + 1) →
        ∃ hv : mem2 (outBase + n + 1 + j) < n,
          (edgeArrayGraph n L inU inV baseMem).Adj r ⟨mem2 (outBase + n + 1 + j), hv⟩ := by
      intro r j h1 h2
      rw [degPrefix_succ] at h2
      have hj_lt_end : j < csrPref n L inU inV baseMem (r.1 + 1) := by
        rw [csrPref_succ]
        have hmono := degPrefix_mono inU inV baseMem r.1 (show i + 1 ≤ L by omega)
        rw [degPrefix_succ] at hmono
        omega
      have hj_lt_2n : j < 2 * n :=
        lt_of_lt_of_le hj_lt_end ((hpref_le (r.1 + 1) (by omega)).trans (by omega))
      by_cases hju : j = pu
      · subst hju
        have hreq : r = u₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have := csrPref_mono n L inU inV baseMem (show r.1 + 1 ≤ u₀.1 by omega); omega
          · have := csrPref_mono n L inU inV baseMem (show u₀.1 + 1 ≤ r.1 by omega); omega
        subst hreq
        have hval : mem2 (outBase + n + 1 + pu) = v₀.1 := by
          dsimp only [mem2, mem1]
          rw [Function.update_of_ne (hne_ao pu hpu_lt v₀.1 v₀.2),
            Function.update_of_ne (by omega),
            Function.update_of_ne (hne_ao pu hpu_lt u₀.1 u₀.2), Function.update_self]
        refine ⟨by rw [hval]; exact hv_lt, ?_⟩
        rw [edgeArrayGraph_adj_iff]
        refine ⟨fun heq ↦ huv_ne (by
          have h' := congrArg Fin.val heq
          dsimp only [u₀] at h'
          rw [hval] at h'; exact h'), i, hi, Or.inl ⟨rfl, hval.symm⟩⟩
      · by_cases hjv : j = pv
        · subst hjv
          have hreq : r = v₀ := by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · have := csrPref_mono n L inU inV baseMem (show r.1 + 1 ≤ v₀.1 by omega); omega
            · have := csrPref_mono n L inU inV baseMem (show v₀.1 + 1 ≤ r.1 by omega); omega
          subst hreq
          have hval : mem2 (outBase + n + 1 + pv) = u₀.1 := by
            dsimp only [mem2]
            rw [Function.update_of_ne (hne_ao pv hpv_lt v₀.1 v₀.2), Function.update_self]
          refine ⟨by rw [hval]; exact hu_lt, ?_⟩
          rw [edgeArrayGraph_adj_iff]
          refine ⟨fun heq ↦ huv_ne (by
            have h' := congrArg Fin.val heq
            dsimp only [v₀] at h'
            rw [hval] at h'; exact h'.symm), i, hi, Or.inr ⟨hval.symm, rfl⟩⟩
        · have hj_old : j < csrPref n L inU inV baseMem r.1 + degPrefix inU inV baseMem r.1 i := by
            by_cases hru : baseMem (inU + i) = r.1
            · have hrv : baseMem (inV + i) ≠ r.1 := fun h ↦ huv_ne (hru.trans h.symm)
              simp only [hru, hrv, ↓reduceIte, Nat.add_zero] at h2
              have hueq : u₀.1 = r.1 := hru
              rw [hueq] at hpu_eq
              omega
            · by_cases hrv : baseMem (inV + i) = r.1
              · simp only [hru, hrv, ↓reduceIte, Nat.add_zero] at h2
                have hveq : v₀.1 = r.1 := hrv
                rw [hveq] at hpv_eq
                omega
              · simp only [hru, hrv, ↓reduceIte, Nat.add_zero] at h2
                exact h2
          have hval : mem2 (outBase + n + 1 + j) = st.mem (outBase + n + 1 + j) := by
            dsimp only [mem2, mem1]
            rw [Function.update_of_ne (hne_ao j hj_lt_2n v₀.1 v₀.2),
              Function.update_of_ne (by omega),
              Function.update_of_ne (hne_ao j hj_lt_2n u₀.1 u₀.2),
              Function.update_of_ne (by omega)]
          obtain ⟨hv, hadj⟩ := hdom r j h1 hj_old
          refine ⟨by rw [hval]; exact hv, ?_⟩
          have hfin : (⟨mem2 (outBase + n + 1 + j), by rw [hval]; exact hv⟩ : Fin n) =
              ⟨st.mem (outBase + n + 1 + j), hv⟩ := Fin.ext hval
          rw [hfin]
          exact hadj
    have hsurj' : ∀ idx < i + 1,
        (∃ ju, csrPref n L inU inV baseMem (baseMem (inU + idx)) ≤ ju ∧
          ju < csrPref n L inU inV baseMem (baseMem (inU + idx)) +
            degPrefix inU inV baseMem (baseMem (inU + idx)) (i + 1) ∧
          mem2 (outBase + n + 1 + ju) = baseMem (inV + idx)) ∧
        (∃ jv, csrPref n L inU inV baseMem (baseMem (inV + idx)) ≤ jv ∧
          jv < csrPref n L inU inV baseMem (baseMem (inV + idx)) +
            degPrefix inU inV baseMem (baseMem (inV + idx)) (i + 1) ∧
          mem2 (outBase + n + 1 + jv) = baseMem (inU + idx)) := by
      intro idx hidx
      rcases Nat.lt_succ_iff_lt_or_eq.mp hidx with hlt | heq
      · obtain ⟨⟨ju, hu1, hu2, hu3⟩, ⟨jv, hv1, hv2, hv3⟩⟩ := hsurj idx hlt
        obtain ⟨hu_idx, hv_idx, _⟩ := hedges idx (by omega)
        have hpreserve_idx : ∀ (x : Fin n) (j : ℕ), csrPref n L inU inV baseMem x.1 ≤ j →
            j < csrPref n L inU inV baseMem x.1 + degPrefix inU inV baseMem x.1 i →
            mem2 (outBase + n + 1 + j) = st.mem (outBase + n + 1 + j) := by
          intro x j hx1 hx2
          have hj_lt_end : j < csrPref n L inU inV baseMem (x.1 + 1) := by
            rw [csrPref_succ]
            have := degPrefix_mono inU inV baseMem x.1 (show i ≤ L by omega)
            omega
          have hj_lt_2n : j < 2 * n :=
            lt_of_lt_of_le hj_lt_end ((hpref_le (x.1 + 1) (by omega)).trans (by omega))
          have hj_ne_pu : j ≠ pu := by
            intro hjeq; subst hjeq
            have hxeq : x = u₀ := by
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
              · have := csrPref_mono n L inU inV baseMem (show x.1 + 1 ≤ u₀.1 by omega); omega
              · have := csrPref_mono n L inU inV baseMem (show u₀.1 + 1 ≤ x.1 by omega); omega
            subst hxeq; omega
          have hj_ne_pv : j ≠ pv := by
            intro hjeq; subst hjeq
            have hxeq : x = v₀ := by
              by_contra hne
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
              · have := csrPref_mono n L inU inV baseMem (show x.1 + 1 ≤ v₀.1 by omega); omega
              · have := csrPref_mono n L inU inV baseMem (show v₀.1 + 1 ≤ x.1 by omega); omega
            subst hxeq; omega
          dsimp only [mem2, mem1]
          rw [Function.update_of_ne (hne_ao j hj_lt_2n v₀.1 v₀.2),
            Function.update_of_ne (by omega),
            Function.update_of_ne (hne_ao j hj_lt_2n u₀.1 u₀.2),
            Function.update_of_ne (by omega)]
        have hmu := degPrefix_mono inU inV baseMem (baseMem (inU + idx)) (show i ≤ i + 1 by omega)
        have hmv := degPrefix_mono inU inV baseMem (baseMem (inV + idx)) (show i ≤ i + 1 by omega)
        exact ⟨⟨ju, hu1, by omega,
            (hpreserve_idx ⟨baseMem (inU + idx), hu_idx⟩ ju hu1 hu2).trans hu3⟩,
          ⟨jv, hv1, by omega,
            (hpreserve_idx ⟨baseMem (inV + idx), hv_idx⟩ jv hv1 hv2).trans hv3⟩⟩
      · subst heq
        refine ⟨⟨pu, by dsimp only [u₀] at hpu_eq; omega, ?_, ?_⟩,
          ⟨pv, by dsimp only [v₀] at hpv_eq; omega, ?_, ?_⟩⟩
        · rw [degPrefix_succ]
          simp only [↓reduceIte]
          dsimp only [u₀] at hpu_eq; omega
        · dsimp only [mem2, mem1]
          rw [Function.update_of_ne (hne_ao pu hpu_lt v₀.1 v₀.2),
            Function.update_of_ne (by omega),
            Function.update_of_ne (hne_ao pu hpu_lt u₀.1 u₀.2), Function.update_self]
        · rw [degPrefix_succ]
          simp only [↓reduceIte]
          dsimp only [v₀] at hpv_eq; omega
        · dsimp only [mem2]
          rw [Function.update_of_ne (hne_ao pv hpv_lt v₀.1 v₀.2), Function.update_self]
    obtain ⟨hfr', hdom_end, hsurj_end, hpres'⟩ := ih (i + 1) ⟨mem2, st.frontier⟩ (by omega)
      hUV' hcur' hdom' hsurj'
    refine ⟨hfr', hdom_end, hsurj_end, fun a ha1 ha2 ↦ ?_⟩
    rw [hpres' a ha1 ha2]; dsimp only [mem2, mem1]
    have hna1 : a ≠ auxBase + n + v₀.1 := by rcases ha2 with h | h <;> omega
    have hna2 : a ≠ outBase + n + 1 + pv := by rcases ha1 with h | h <;> omega
    have hna3 : a ≠ auxBase + n + u₀.1 := by rcases ha2 with h | h <;> omega
    have hna4 : a ≠ outBase + n + 1 + pu := by rcases ha1 with h | h <;> omega
    rw [Function.update_of_ne hna1, Function.update_of_ne hna2,
      Function.update_of_ne hna3, Function.update_of_ne hna4]

/-- Functional specification of `buildCsrProg`: given a loopless undirected edge list
`(inU[0..L-1], inV[0..L-1])` with `L ≤ n` disjoint from `outBase` (`3 * n + 1` words) and
`auxBase` (`2 * n` words), constructs `SymCSRAt n (2 * L) (edgeArrayGraph n L inU inV s.mem)`
at `(outBase, outBase + n + 1)` while preserving all other memory and the frontier. -/
theorem buildCsrProg_spec {n L inU inV outBase auxBase : ℕ} (hL : L ≤ n)
    (hdisj_out_aux : outBase + 3 * n + 1 ≤ auxBase ∨ auxBase + 2 * n ≤ outBase)
    (hdisj_U_out : inU + L ≤ outBase ∨ outBase + 3 * n + 1 ≤ inU)
    (hdisj_V_out : inV + L ≤ outBase ∨ outBase + 3 * n + 1 ≤ inV)
    (hdisj_U_aux : inU + L ≤ auxBase ∨ auxBase + 2 * n ≤ inU)
    (hdisj_V_aux : inV + L ≤ auxBase ∨ auxBase + 2 * n ≤ inV)
    {s : Memory.State}
    (hedges : ∀ i < L, s.mem (inU + i) < n ∧ s.mem (inV + i) < n ∧
      s.mem (inU + i) ≠ s.mem (inV + i)) :
    let t := (Memory.spec 0).clientState s
      (buildCsrProg (((n, L), (inU, inV)), (outBase, auxBase)))
    t.frontier = s.frontier ∧
      SymCSRAt n (2 * L) (edgeArrayGraph n L inU inV s.mem) outBase (outBase + n + 1) t.mem ∧
      (∀ a, (a < outBase ∨ outBase + 3 * n + 1 ≤ a) →
        (a < auxBase ∨ auxBase + 2 * n ≤ a) → t.mem a = s.mem a) := by
  dsimp only [buildCsrProg]
  rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind, clientState_bind,
    clientState_pure]
  set s₀ := (Memory.spec 0).clientState s (fillRange ((auxBase, 0), n))
  obtain ⟨hfr₀, hzero₀, hpres₀⟩ := fillRange_spec auxBase 0 n s
  have hUV₀ : ∀ i < L, s₀.mem (inU + i) = s.mem (inU + i) ∧ s₀.mem (inV + i) = s.mem (inV + i) :=
    fun i hi ↦ ⟨hpres₀ (inU + i) (by omega), hpres₀ (inV + i) (by omega)⟩
  have hdeg₀ : ∀ r : Fin n, s₀.mem (auxBase + r.1) = degPrefix inU inV s.mem r.1 0 := fun r ↦ by
    rw [hzero₀ r.1 r.2, degPrefix_zero]
  set s₁ := (Memory.spec 0).clientState s₀
    (iterate countDegStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0)
  obtain ⟨hfr₁, hdeg₁, hpres₁⟩ :=
    countDeg_spec hL hdisj_U_aux hdisj_V_aux hedges L 0 s₀ (Nat.zero_add _) hUV₀ hdeg₀
  set s₂ := (Memory.spec 0).clientState s₁
    (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))
  set res₂ := (Memory.spec 0).clientResult s₁
    (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))
  have hphase2 := prefixCsr_spec hL hdisj_out_aux hedges n 0 s₁ (Nat.zero_add _) hdeg₁
  rw [csrPref_zero] at hphase2
  obtain ⟨hres₂, hfr₂, hset₂, hpres₂⟩ := hphase2
  have hres₂_snd : res₂.2 = 2 * L := by
    change ((Memory.spec 0).clientResult s₁
      (iterate prefixCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) n (0, 0))).2 = 2 * L
    rw [hres₂, csrPref_n hedges]
  set s₂' := (Memory.spec 0).clientState s₂ (Memory.write (outBase + n) res₂.2)
  have hs₂'_eq : s₂' = ⟨Function.update s₂.mem (outBase + n) (2 * L), s₂.frontier⟩ := by
    dsimp only [s₂']; rw [clientState_write, hres₂_snd]
  have hUV₂ : ∀ j < L, s₂'.mem (inU + j) = s.mem (inU + j) ∧ s₂'.mem (inV + j) = s.mem (inV + j) :=
    fun j hj ↦ by
      rw [hs₂'_eq]; dsimp only
      exact ⟨by rw [Function.update_of_ne (by omega),
          hpres₂ (inU + j) (fun _ _ _ ↦ ⟨by omega, by omega⟩),
          hpres₁ (inU + j) (by omega), (hUV₀ j hj).1],
        by rw [Function.update_of_ne (by omega),
          hpres₂ (inV + j) (fun _ _ _ ↦ ⟨by omega, by omega⟩),
          hpres₁ (inV + j) (by omega), (hUV₀ j hj).2]⟩
  have hcur₂ : ∀ r : Fin n, s₂'.mem (auxBase + n + r.1) =
      csrPref n L inU inV s.mem r.1 + degPrefix inU inV s.mem r.1 0 := fun r ↦ by
    rw [hs₂'_eq]; dsimp only
    rw [Function.update_of_ne (by omega), (hset₂ r (Nat.zero_le _)).2, degPrefix_zero, Nat.add_zero]
  obtain ⟨hfr₃, hdom₃, hsurj₃, hpres₃⟩ :=
    backfillCsr_spec hL hdisj_out_aux hdisj_U_out hdisj_V_out hdisj_U_aux hdisj_V_aux hedges
      L 0 s₂' (Nat.zero_add _) hUV₂ hcur₂
      (fun r j h1 h2 ↦ by rw [degPrefix_zero] at h2; omega)
      (fun idx hidx ↦ by omega)
  set t := (Memory.spec 0).clientState s₂'
    (iterate backfillCsrStep (((n, L), (inU, inV)), (outBase, auxBase)) L 0)
  have hfr_s₂' : s₂'.frontier = s₂.frontier := by rw [hs₂'_eq]
  have hpres_all : ∀ a, (a < outBase ∨ outBase + 3 * n + 1 ≤ a) →
      (a < auxBase ∨ auxBase + 2 * n ≤ a) → t.mem a = s.mem a := by
    intro a ha1 ha2
    rw [hpres₃ a (by omega) (by omega), hs₂'_eq]; dsimp only
    rw [Function.update_of_ne (by omega),
      hpres₂ a (fun j _ _ ↦ ⟨by omega, by omega⟩),
      hpres₁ a (by omega), hpres₀ a (by omega)]
  have hoff_lt : ∀ u < n, t.mem (outBase + u) = csrPref n L inU inV s.mem u := fun u hu ↦ by
    rw [hpres₃ (outBase + u) (by omega) (by omega), hs₂'_eq]; dsimp only
    rw [Function.update_of_ne (by omega), (hset₂ ⟨u, hu⟩ (Nat.zero_le _)).1]
  have hoff_n : t.mem (outBase + n) = 2 * L := by
    rw [hpres₃ (outBase + n) (by omega) (by omega), hs₂'_eq]; dsimp only
    rw [Function.update_self]
  have hoff_le : ∀ u ≤ n, t.mem (outBase + u) = csrPref n L inU inV s.mem u := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hlt
    · exact hoff_n.trans (csrPref_n hedges).symm
    · exact hoff_lt u hlt
  refine ⟨hfr₃.trans (hfr_s₂'.trans (hfr₂.trans (hfr₁.trans hfr₀))), ?_, hpres_all⟩
  exact
    { off_zero := by
        have h0 := hoff_le 0 (Nat.zero_le n)
        simpa only [Nat.add_zero, csrPref_zero] using h0
      off_end := hoff_n
      off_mono := fun u hu ↦ by
        rw [Nat.add_assoc, hoff_le (u + 1) (by omega), hoff_lt u hu]
        exact csrPref_mono n L inU inV s.mem (Nat.le_succ _)
      mem_adj := fun u j h1 h2 ↦ by
        rw [hoff_lt u.1 u.2] at h1
        rw [Nat.add_assoc, hoff_le (u.1 + 1) (by omega)] at h2
        exact hdom₃ u j h1 h2
      adj_mem := fun u v huv ↦ by
        rw [edgeArrayGraph_adj_iff] at huv
        obtain ⟨_, idx, hidx, hdir | hdir⟩ := huv
        · obtain ⟨⟨ju, h1, h2, h3⟩, _⟩ := hsurj₃ idx hidx
          rw [hdir.1] at h1 h2
          rw [hdir.2] at h3
          refine ⟨ju, ?_, ?_, h3⟩
          · rw [hoff_lt u.1 u.2]; exact h1
          · rw [Nat.add_assoc, hoff_le (u.1 + 1) (by omega)]; exact h2
        · obtain ⟨_, ⟨jv, h1, h2, h3⟩⟩ := hsurj₃ idx hidx
          rw [hdir.2] at h1 h2
          rw [hdir.1] at h3
          refine ⟨jv, ?_, ?_, h3⟩
          · rw [hoff_lt u.1 u.2]; exact h1
          · rw [Nat.add_assoc, hoff_le (u.1 + 1) (by omega)]; exact h2 }

end Papers.arxiv_2401_07341

end
