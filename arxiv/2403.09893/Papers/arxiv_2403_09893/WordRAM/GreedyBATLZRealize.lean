module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.GreedyBATLZCore
public import Papers.arxiv_2403_09893.WordRAM.GeomFastBuild
public import Papers.arxiv_2403_09893.WordRAM.SuffixArray

import CslibFrontier.Tactic.Realize
import CslibFrontier.Computability.WordRAM.Glue

/-!
# Polymorphic Word-RAM Realization of Greedy BAT-LZ (`arXiv:2403.09893`, §4–§5)

This module establishes uniform `Cslib.WordRAM.Realization.Realizes .exact` certificates for the
polymorphic Greedy BAT-LZ state machine `greedyLoopProg` and the full end-to-end driver
`greedyBATLZProg`, parameterized by any word-encoded dynamic 5-sided geometric oracle
`(G, buildG, queryP, updateP)`. Both the `O(n)`-space (`Geom1Work`) and `O(n log n)`-space
(`Geom2Work`) instantiations of Theorem 1 in `WordRAM.GreedyBATLZ` obtain their native Word-RAM
realizations by a single instantiation of `greedyBATLZProg_realizes`.

## Main definitions

* `greedyBATLZProg`, `GreedyBATLZSafe`, `greedyBATLZWork`: polymorphic end-to-end Greedy BAT-LZ
  memory-client program taking `(c, n)` with `T` at address `3` and returning the address `bOut`
  of the length-prefixed encoded parse.

## Main results

* `greedyLoopProg_realizes`: polymorphic Word-RAM realization certificate for `greedyLoopProg`.
* `greedyBATLZProg_realizes`: polymorphic Word-RAM realization certificate for `greedyBATLZProg`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Non-Polymorphic Helper Realizations -/

private theorem realizes_pure_of_reindex {δ α : Type} {k l : ℕ}
    (input : δ ↪ (Fin k → ℕ)) (output : α ↪ (Fin l → ℕ))
    (f : δ → α) (ix : Fin l → Fin k) (hix : ∀ d i, output (f d) i = input d (ix i)) :
    Realizes .exact (fun d => (pure (f d) : Memory.Prog α)) input output
      (fun _ _ _ => True) (fun _ _ => 0) := by
  have h := Realizes.pure₀ (B := .exact) input output f (fun i v => v (ix i))
    (P := fun _ => True) (bound := fun v => Finset.univ.sup v) (need := fun _ _ => True)
    hix (fun i => GlueComputable.proj (ix i) fun v _ => Finset.le_sup (f := v) (Finset.mem_univ _))
    (fun w v hv _ _ => by
      by_cases hne : (Finset.univ : Finset (Fin k)).Nonempty
      · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne v
        rw [hj]; exact hv j
      · have h0 : Finset.univ.sup v = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hne]; rfl
        rw [h0]; exact Nat.two_pow_pos w)
  exact h.consequence (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => le_rfl)

private def mode0PrepCheck (x : GreedyEnv × GreedyState) : Memory.Prog (ℕ × ℕ) :=
  pure (if x.2.i + x.2.ell + 1 < x.1.n then 1 else 0, 1)

private theorem mode0PrepCheck_realizes :
    Realizes .exact mode0PrepCheck (appendWords encGreedyEnv encGreedyState)
      (appendWords wordWords wordWords)
      (fun w x _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (x.2.i + x.2.ell + 1)) (fun _ _ => 0) := by
  unfold mode0PrepCheck
  realize
  all_goals
    rcases h with ⟨_h0, h1, hie⟩
    first | exact h1 | exact hie

private def mode0BuildQ (x : GreedyState × (ℕ × Interval)) : Memory.Prog GeomQuery :=
  pure ⟨x.2.2.lo, x.2.2.hi, 0, x.1.i, x.1.ell + 1⟩

private theorem mode0BuildQ_realizes :
    Realizes .exact mode0BuildQ
      (appendWords encGreedyState (appendWords wordWords encInterval)) encGeomQuery
      (fun w x _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (x.1.ell + 1)) (fun _ _ => 0) := by
  unfold mode0BuildQ
  realize
  exact h.2.2

private def mode0ExtState (x : (GreedyState × Interval) × ℕ) : Memory.Prog GreedyState :=
  pure ⟨0, x.1.1.i, x.1.1.ell + 1, x.2, x.1.2.lo, x.1.2.hi, 0, x.1.1.kPrime, x.1.1.tCur,
    x.1.1.outCnt⟩

private theorem mode0ExtState_realizes :
    Realizes .exact mode0ExtState
      (appendWords (appendWords encGreedyState encInterval) wordWords) encGreedyState
      (fun w x _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (x.1.1.ell + 1)) (fun _ _ => 0) := by
  unfold mode0ExtState
  realize
  exact h.2.2

private def mode0ReadEmit (x : GreedyEnv × GreedyState) : Memory.Prog GreedyState := do
  let ch ← Memory.read (x.1.bT + (x.2.i + x.2.ell))
  greedyEmitStep (x, ch)

private theorem mode0ReadEmit_realizes :
    Realizes .exact mode0ReadEmit (appendWords encGreedyEnv encGreedyState) encGreedyState
      (fun w x s =>
        Fits w (x.1.bT + (x.2.i + x.2.ell)) ∧
        GreedyEmitSafe w (x, s.mem (x.1.bT + (x.2.i + x.2.ell))) s)
      (fun _ _ => 0) := by
  unfold mode0ReadEmit
  realize [greedyEmitStep_realizes]
  all_goals
    rcases h with ⟨hT, hE⟩
    first | exact hT | exact hE

private def mode2ReadArg (x : GreedyEnv × GreedyState) : Memory.Prog (ℕ × ℕ) := do
  let j ← Memory.read (x.1.bISA + x.2.kPrime)
  pure (j, x.2.tCur - x.2.kPrime)

private theorem mode2ReadArg_realizes :
    Realizes .exact mode2ReadArg (appendWords encGreedyEnv encGreedyState)
      (appendWords wordWords wordWords)
      (fun w x _ => x.2.kPrime ≤ x.2.tCur ∧ Fits w (x.1.bISA + x.2.kPrime)) (fun _ _ => 0) := by
  unfold mode2ReadArg
  realize
  all_goals
    rcases h with ⟨hle, hISA⟩
    first | exact hle | exact hISA

private def mode2NextState (st : GreedyState) : Memory.Prog GreedyState :=
  let nextMode := if st.kPrime < st.tCur then 2 else 1
  pure ⟨nextMode, st.i, st.ell, st.src, st.lo, st.hi, st.lIdx, st.kPrime + 1, st.tCur, st.outCnt⟩

private theorem mode2NextState_realizes :
    Realizes .exact mode2NextState encGreedyState encGreedyState
      (fun w st _ => Fits w 1 ∧ Fits w 2 ∧ Fits w (st.kPrime + 1)) (fun _ _ => 0) := by
  unfold mode2NextState
  realize
  all_goals
    rcases h with ⟨h1, h2, hk1⟩
    first | exact h1 | exact h2 | exact hk1

private def const013 (_ : GreedyEnv) : Memory.Prog (ℕ × (ℕ × ℕ)) := pure (0, (1, 3))

private theorem const013_realizes :
    Realizes .exact const013 encGreedyEnv
      (appendWords wordWords (appendWords wordWords wordWords))
      (fun w _ _ => Fits w 0 ∧ Fits w 1 ∧ Fits w 3) (fun _ _ => 0) := by
  unfold const013
  realize
  all_goals
    rcases h with ⟨_h0, h1, h3⟩
    first | exact h1 | exact h3

private def greedyInitState (env : GreedyEnv) : Memory.Prog GreedyState :=
  pure ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩

private theorem greedyInitState_realizes :
    Realizes .exact greedyInitState encGreedyEnv encGreedyState
      (fun w _ _ => Fits w 0) (fun _ _ => 0) := by
  unfold greedyInitState
  realize

private def greedyEmptyProg (_ : ℕ × ℕ) : Memory.Prog ℕ := do
  let bOut ← Memory.allocDirty 1
  Memory.write bOut 0
  pure bOut

private theorem greedyEmptyProg_realizes :
    Realizes .exact greedyEmptyProg (appendWords wordWords wordWords) wordWords
      (fun w _ _ => Fits w 0 ∧ Fits w 1) (fun _ _ => 0) := by
  unfold greedyEmptyProg
  realize
  exact h.2

private def chkZeroPair (_ : ℕ × ℕ) : Memory.Prog ℕ := pure 0

private theorem chkZeroPair_realizes :
    Realizes .exact chkZeroPair (appendWords wordWords wordWords) wordWords
      (fun w _ _ => Fits w 0) (fun _ _ => 0) := by
  unfold chkZeroPair
  realize

private def mkSAArgs (x : (ℕ × ℕ) × WMParams) : Memory.Prog SAArgs :=
  pure ⟨3, x.1.2, x.2.L⟩

private theorem mkSAArgs_realizes :
    Realizes .exact mkSAArgs (appendWords (appendWords wordWords wordWords) encWMParams) encSAArgs
      (fun w _ _ => Fits w 3) (fun _ _ => 0) := by
  unfold mkSAArgs
  realize
  exact h

private def mkGeomArgs (x : (ℕ × ℕ) × (WMParams × SAWork)) : Memory.Prog (WMArgs × ℕ) :=
  pure (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩, x.2.1.powL)

private theorem mkGeomArgs_realizes :
    Realizes .exact mkGeomArgs
      (appendWords (appendWords wordWords wordWords) (appendWords encWMParams encSAWork))
      (appendWords encWMArgs wordWords) (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold mkGeomArgs
  realize

private def allocGreedyEnv (x : (ℕ × ℕ) × (WMParams × SAWork)) : Memory.Prog GreedyEnv := do
  let bC ← Memory.allocDirty x.1.2
  let bOut ← Memory.allocDirty (3 * x.1.2 + 1)
  pure ⟨x.1.1, x.1.2, x.2.1.L, 3, x.2.2.bSA, x.2.2.bISA, bC, bOut⟩

private theorem allocGreedyEnv_realizes :
    Realizes .exact allocGreedyEnv
      (appendWords (appendWords wordWords wordWords) (appendWords encWMParams encSAWork))
      encGreedyEnv
      (fun w x _ => Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * x.1.2 + 1)) (fun _ _ => 0) := by
  unfold allocGreedyEnv
  realize
  all_goals
    rcases h with ⟨_h1, h3, h3n1⟩
    first | exact h3 | exact h3n1

private def finishGreedyOut (x : GreedyEnv × GreedyState) : Memory.Prog ℕ := do
  Memory.write x.1.bOut (3 * x.2.outCnt)
  pure x.1.bOut

private theorem finishGreedyOut_realizes :
    Realizes .exact finishGreedyOut (appendWords encGreedyEnv encGreedyState) wordWords
      (fun w x _ => Fits w 3 ∧ Fits w (3 * x.2.outCnt)) (fun _ _ => 0) := by
  unfold finishGreedyOut
  realize
  all_goals
    rcases h with ⟨h3, h3c⟩
    first | exact h3 | exact h3c

/-! ## Polymorphic Realization of `greedyLoopProg` -/

private theorem greedyMode0Step_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (qWork : G → ℕ)
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1)) :
    Realizes .exact (greedyMode0Step queryP)
      (appendWords (appendWords encGreedyEnv encG) encGreedyState) encGreedyState
      (GreedyMode0Safe queryP QSafe) (fun x _ => qWork x.1.2 + 8) := by
  let encEG := appendWords encGreedyEnv encG
  let encX := appendWords encEG encGreedyState
  let encFl := appendWords wordWords wordWords
  let encX1 := appendWords encX encFl
  let encPr := appendWords wordWords encInterval
  let encX2 := appendWords encX1 encPr
  let encX3 := appendWords encX2 encGeomQuery
  let encX4 := appendWords encX3 encFl
  let kX := (8 + kg) + 10
  have hChk : Realizes .exact
      (fun x : (GreedyEnv × G) × GreedyState => mode0PrepCheck (x.1.1, x.2))
      encX encFl
      (fun w x _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (x.2.i + x.2.ell + 1)) (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin kX :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd kg i)) (fun j => Fin.natAdd (8 + kg) j)
    refine mode0PrepCheck_realizes.reindex (fun x => (x.1.1, x.2)) encX ix fun x i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, encX, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hPrep : Realizes .exact
      (fun e : ((GreedyEnv × G) × GreedyState) × (ℕ × ℕ) => greedyMode0Prep (e.1.1.1, e.1.2))
      encX1 encPr (fun w e s => GreedyMode0PrepSafe w (e.1.1.1, e.1.2) s) (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin (kX + (1 + 1)) :=
      Fin.addCases (fun i => Fin.castAdd (1 + 1) (Fin.castAdd 10 (Fin.castAdd kg i)))
        (fun j => Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) j))
    refine greedyMode0Prep_realizes.reindex (fun e => (e.1.1.1, e.1.2)) encX1 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX1, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd]
    · dsimp only [ix, encX1, encX, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_castAdd, appendWords_natAdd]
  have hBQ : Realizes .exact
      (fun e : (((GreedyEnv × G) × GreedyState) × (ℕ × ℕ)) × (ℕ × Interval) =>
        mode0BuildQ (e.1.1.2, e.2))
      encX2 encGeomQuery
      (fun w e _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (e.1.1.2.ell + 1)) (fun _ _ => 0) := by
    let ix : Fin (10 + (1 + 2)) → Fin ((kX + (1 + 1)) + (1 + 2)) :=
      Fin.addCases (fun i => Fin.castAdd (1 + 2) (Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) i)))
        (fun j => Fin.natAdd (kX + (1 + 1)) j)
    refine mode0BuildQ_realizes.reindex (fun e => (e.1.1.2, e.2)) encX2 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX2, encX1, encX, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_natAdd]
    · dsimp only [ix, encX2, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hQ : Realizes .exact
      (fun e : ((((GreedyEnv × G) × GreedyState) × (ℕ × ℕ)) × (ℕ × Interval)) × GeomQuery =>
        queryP (e.1.1.1.1.2, e.2))
      encX3 encFl (fun w e s => QSafe w (e.1.1.1.1.2, e.2) s) (fun e _ => qWork e.1.1.1.1.2) := by
    let ix : Fin (kg + 5) → Fin (((kX + (1 + 1)) + (1 + 2)) + 5) :=
      Fin.addCases
        (fun i => Fin.castAdd 5 (Fin.castAdd (1 + 2) (Fin.castAdd (1 + 1)
          (Fin.castAdd 10 (Fin.natAdd 8 i)))))
        (fun j => Fin.natAdd ((kX + (1 + 1)) + (1 + 2)) j)
    refine hqR.reindex (fun e => (e.1.1.1.1.2, e.2)) encX3 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX3, encX2, encX1, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd, appendWords_castAdd, appendWords_natAdd]
    · dsimp only [ix, encX3, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hExt : Realizes .exact
      (fun e : (((((GreedyEnv × G) × GreedyState) × (ℕ × ℕ)) × (ℕ × Interval)) × GeomQuery) ×
          (ℕ × ℕ) =>
        mode0ExtState ((e.1.1.1.1.2, e.1.1.2.2), e.2.2))
      encX4 encGreedyState
      (fun w e _ => Fits w 0 ∧ Fits w 1 ∧ Fits w (e.1.1.1.1.2.ell + 1)) (fun _ _ => 0) := by
    let ix : Fin ((10 + 2) + 1) → Fin ((((kX + (1 + 1)) + (1 + 2)) + 5) + (1 + 1)) :=
      Fin.addCases
        (Fin.addCases
          (fun i => Fin.castAdd (1 + 1) (Fin.castAdd 5 (Fin.castAdd (1 + 2)
            (Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) i)))))
          (fun j => Fin.castAdd (1 + 1) (Fin.castAdd 5
            (Fin.natAdd (kX + (1 + 1)) (Fin.natAdd 1 j)))))
        (fun k => Fin.natAdd (((kX + (1 + 1)) + (1 + 2)) + 5) (Fin.natAdd 1 k))
    refine mode0ExtState_realizes.reindex
      (fun e => ((e.1.1.1.1.2, e.1.1.2.2), e.2.2)) encX4 ix fun e i => ?_
    refine Fin.addCases ?_ ?_ i
    · intro ab
      refine Fin.addCases ?_ ?_ ab
      · intro a
        dsimp only [ix, encX4, encX3, encX2, encX1, encX, kX]
        rw [Fin.addCases_left, Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
          appendWords_castAdd, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
          appendWords_natAdd]
      · intro b
        dsimp only [ix, encX4, encX3, encX2, encPr, kX]
        rw [Fin.addCases_left, Fin.addCases_right, appendWords_castAdd, appendWords_natAdd,
          appendWords_castAdd, appendWords_castAdd, appendWords_natAdd, appendWords_natAdd]
    · intro c
      dsimp only [ix, encX4, encFl, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd, appendWords_natAdd]
  have hEm : Realizes .exact
      (fun e : (((((GreedyEnv × G) × GreedyState) × (ℕ × ℕ)) × (ℕ × Interval)) × GeomQuery) ×
          (ℕ × ℕ) =>
        greedyEmitStep ((e.1.1.1.1.1.1, e.1.1.1.1.2), e.1.1.2.1))
      encX4 encGreedyState
      (fun w e s => GreedyEmitSafe w ((e.1.1.1.1.1.1, e.1.1.1.1.2), e.1.1.2.1) s)
      (fun _ _ => 0) := by
    let ix : Fin ((8 + 10) + 1) → Fin ((((kX + (1 + 1)) + (1 + 2)) + 5) + (1 + 1)) :=
      Fin.addCases
        (Fin.addCases
          (fun i => Fin.castAdd (1 + 1) (Fin.castAdd 5 (Fin.castAdd (1 + 2)
            (Fin.castAdd (1 + 1) (Fin.castAdd 10 (Fin.castAdd kg i))))))
          (fun j => Fin.castAdd (1 + 1) (Fin.castAdd 5 (Fin.castAdd (1 + 2)
            (Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) j))))))
        (fun k => Fin.castAdd (1 + 1) (Fin.castAdd 5
          (Fin.natAdd (kX + (1 + 1)) (Fin.castAdd 2 k))))
    refine greedyEmitStep_realizes.reindex
      (fun e => ((e.1.1.1.1.1.1, e.1.1.1.1.2), e.1.1.2.1)) encX4 ix fun e i => ?_
    refine Fin.addCases ?_ ?_ i
    · intro ab
      refine Fin.addCases ?_ ?_ ab
      · intro a
        dsimp only [ix, encX4, encX3, encX2, encX1, encX, encEG, kX]
        rw [Fin.addCases_left, Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
          appendWords_castAdd, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
          appendWords_castAdd, appendWords_castAdd]
      · intro b
        dsimp only [ix, encX4, encX3, encX2, encX1, encX, kX]
        rw [Fin.addCases_left, Fin.addCases_right, appendWords_castAdd, appendWords_natAdd,
          appendWords_castAdd, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
          appendWords_natAdd]
    · intro c
      dsimp only [ix, encX4, encX3, encX2, encPr, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_natAdd, appendWords_castAdd]
  let cHit : Cond ((((kX + (1 + 1)) + (1 + 2)) + 5) + (1 + 1)) :=
    .eq (Fin.natAdd (((kX + (1 + 1)) + (1 + 2)) + 5) (Fin.castAdd 1 (0 : Fin 1)))
        (Fin.castAdd (1 + 1) (Fin.castAdd 5 (Fin.castAdd (1 + 2)
          (Fin.natAdd kX (Fin.natAdd 1 (0 : Fin 1))))))
  have hcHit : ∀ e, test cHit (encX4 e) ↔ e.2.1 = e.1.1.1.2.2 := fun e => by
    simp only [test, Cond.Holds, cHit, encX4, encX3, encX2, encX1, encFl, kX,
      appendWords_natAdd, appendWords_castAdd]
    rfl
  have hHitBr := Realizes.branch cHit hExt hEm
  have hThen := hPrep.bind (hBQ.bind (hQ.bind hHitBr))
  have hElse : Realizes .exact
      (fun e : ((GreedyEnv × G) × GreedyState) × (ℕ × ℕ) => mode0ReadEmit (e.1.1.1, e.1.2))
      encX1 encGreedyState
      (fun w e s =>
        Fits w (e.1.1.1.bT + (e.1.2.i + e.1.2.ell)) ∧
        GreedyEmitSafe w ((e.1.1.1, e.1.2), s.mem (e.1.1.1.bT + (e.1.2.i + e.1.2.ell))) s)
      (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin (kX + (1 + 1)) :=
      Fin.addCases (fun i => Fin.castAdd (1 + 1) (Fin.castAdd 10 (Fin.castAdd kg i)))
        (fun j => Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) j))
    refine mode0ReadEmit_realizes.reindex (fun e => (e.1.1.1, e.1.2)) encX1 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX1, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd]
    · dsimp only [ix, encX1, encX, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_castAdd, appendWords_natAdd]
  let cLt : Cond (kX + (1 + 1)) :=
    .eq (Fin.natAdd kX (Fin.castAdd 1 0)) (Fin.natAdd kX (Fin.natAdd 1 0))
  have hcLt : ∀ e, test cLt ((appendWords encX encFl) e) ↔ e.2.1 = e.2.2 := fun e => by
    simp only [test, Cond.Holds, cLt, encFl, kX, appendWords_natAdd, appendWords_castAdd]
    rfl
  have hAll := hChk.bind (Realizes.branch cLt hThen hElse)
  have hprog : (fun d : (GreedyEnv × G) × GreedyState =>
      PFunctor.FreeM.bind (mode0PrepCheck (d.1.1, d.2)) fun a =>
        if test cLt (encX1 (d, a)) then
          PFunctor.FreeM.bind (greedyMode0Prep ((d, a).1.1.1, (d, a).1.2)) fun a_1 =>
            PFunctor.FreeM.bind (mode0BuildQ (((d, a), a_1).1.1.2, ((d, a), a_1).2)) fun a_2 =>
              PFunctor.FreeM.bind
                (queryP ((((d, a), a_1), a_2).1.1.1.1.2, (((d, a), a_1), a_2).2)) fun a_3 =>
                if test cHit (encX4 ((((d, a), a_1), a_2), a_3)) then
                  mode0ExtState
                    ((((((d, a), a_1), a_2), a_3).1.1.1.1.2,
                      (((((d, a), a_1), a_2), a_3).1.1.2.2)),
                      (((((d, a), a_1), a_2), a_3).2.2))
                else
                  greedyEmitStep
                    ((((((d, a), a_1), a_2), a_3).1.1.1.1.1.1,
                      (((((d, a), a_1), a_2), a_3).1.1.1.1.2)),
                      (((((d, a), a_1), a_2), a_3).1.1.2.1))
        else mode0ReadEmit ((d, a).1.1.1, (d, a).1.2)) = greedyMode0Step queryP := by
    funext x
    unfold mode0PrepCheck mode0BuildQ mode0ExtState mode0ReadEmit
    rw [greedyMode0Step_eq_ite]
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, encX1, hcLt, hcHit]
    by_cases hlt : x.2.i + x.2.ell + 1 < x.1.1.n
    · rw [ite_eq_left hlt, ite_eq_left (by simp : (1 : ℕ) = 1), ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right (by decide : ¬((0 : ℕ) = 1)), ite_eq_right hlt]
  rw [hprog] at hAll
  refine hAll.consequence_work (fun w d s _ _ _ h => ?_) (fun _ d _ _ _ _ _ => ?_)
  · rcases h with ⟨h0, h1, hie, hbr⟩
    refine ⟨⟨h0, h1, hie⟩, ?_⟩
    have hstChk : (Memory.spec 0).clientState s (mode0PrepCheck (d.1.1, d.2)) = s := by
      unfold mode0PrepCheck; rw [clientState_pure]
    have hresChk : (Memory.spec 0).clientResult s (mode0PrepCheck (d.1.1, d.2)) =
        (if d.2.i + d.2.ell + 1 < d.1.1.n then 1 else 0, 1) := by
      unfold mode0PrepCheck; rw [clientResult_pure]
    simp only [hcLt, hstChk, hresChk]
    by_cases hlt : d.2.i + d.2.ell + 1 < d.1.1.n
    · rw [ite_eq_left hlt] at hbr ⊢
      rw [ite_eq_left rfl]
      rcases hbr with ⟨hP, hQ', hE'⟩
      refine ⟨hP, ⟨h0, h1, hie.of_le (by omega)⟩, hQ', ?_⟩
      have hstBQ : ∀ t pr, (Memory.spec 0).clientState t (mode0BuildQ (d.2, pr)) = t :=
        fun t pr => by unfold mode0BuildQ; rw [clientState_pure]
      have hresBQ : ∀ t pr, (Memory.spec 0).clientResult t (mode0BuildQ (d.2, pr)) =
          ⟨pr.2.lo, pr.2.hi, 0, d.2.i, d.2.ell + 1⟩ := fun t pr => by
        unfold mode0BuildQ; rw [clientResult_pure]
      simp only [hcHit, hstBQ, hresBQ]
      by_cases hres1 : ((Memory.spec 0).clientResult
          ((Memory.spec 0).clientState s (greedyMode0Prep (d.1.1, d.2)))
          (queryP (d.1.2, ⟨((Memory.spec 0).clientResult s (greedyMode0Prep (d.1.1, d.2))).2.lo,
            ((Memory.spec 0).clientResult s (greedyMode0Prep (d.1.1, d.2))).2.hi, 0,
            d.2.i, d.2.ell + 1⟩))).1 = 1
      · rw [ite_eq_left hres1]; exact ⟨h0, h1, hie.of_le (by omega)⟩
      · rw [ite_eq_right hres1]; exact hE' hres1
    · rw [ite_eq_right hlt] at hbr ⊢
      rw [ite_eq_right (by decide : ¬((0 : ℕ) = 1))]
      exact hbr
  · dsimp only
    split_ifs <;> omega

private theorem greedyMode2Step_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (uWork : G → ℕ)
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact (greedyMode2Step updateP)
      (appendWords (appendWords encGreedyEnv encG) encGreedyState) encGreedyState
      (GreedyMode2Safe USafe) (fun x _ => uWork x.1.2 + 2) := by
  let encEG := appendWords encGreedyEnv encG
  let encX := appendWords encEG encGreedyState
  let encP2 := appendWords wordWords wordWords
  let encX1 := appendWords encX encP2
  let encX2 := appendWords encX1 wordWords
  let kX := (8 + kg) + 10
  have hRd : Realizes .exact
      (fun x : (GreedyEnv × G) × GreedyState => mode2ReadArg (x.1.1, x.2))
      encX encP2 (fun w x _ => x.2.kPrime ≤ x.2.tCur ∧ Fits w (x.1.1.bISA + x.2.kPrime))
      (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin kX :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd kg i)) (fun j => Fin.natAdd (8 + kg) j)
    refine mode2ReadArg_realizes.reindex (fun x => (x.1.1, x.2)) encX ix fun x i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, encX, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hUp : Realizes .exact
      (fun e : ((GreedyEnv × G) × GreedyState) × (ℕ × ℕ) => updateP (e.1.1.2, e.2))
      encX1 wordWords (fun w e s => USafe w (e.1.1.2, e.2) s) (fun e _ => uWork e.1.1.2) := by
    let ix : Fin (kg + (1 + 1)) → Fin (kX + (1 + 1)) :=
      Fin.addCases (fun i => Fin.castAdd (1 + 1) (Fin.castAdd 10 (Fin.natAdd 8 i)))
        (fun j => Fin.natAdd kX j)
    refine huR.reindex (fun e => (e.1.1.2, e.2)) encX1 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encX1, encX, encEG, kX]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_natAdd]
    · dsimp only [ix, encX1, kX]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hNx : Realizes .exact
      (fun e : (((GreedyEnv × G) × GreedyState) × (ℕ × ℕ)) × ℕ => mode2NextState e.1.1.2)
      encX2 encGreedyState
      (fun w e _ => Fits w 1 ∧ Fits w 2 ∧ Fits w (e.1.1.2.kPrime + 1)) (fun _ _ => 0) :=
    mode2NextState_realizes.reindex (fun e => e.1.1.2) encX2
      (fun i => Fin.castAdd 1 (Fin.castAdd (1 + 1) (Fin.natAdd (8 + kg) i))) fun e i => by
        dsimp only [encX2, encX1, encX, kX]
        rw [appendWords_castAdd, appendWords_castAdd, appendWords_natAdd]
  have hAll := hRd.bind (hUp.bind hNx)
  have hprog : (fun d : (GreedyEnv × G) × GreedyState =>
      PFunctor.FreeM.bind (mode2ReadArg (d.1.1, d.2)) fun a =>
        PFunctor.FreeM.bind (updateP ((d, a).1.1.2, (d, a).2)) fun a_1 =>
          mode2NextState ((d, a), a_1).1.1.2) = greedyMode2Step updateP := by
    funext x
    unfold mode2ReadArg mode2NextState
    rw [greedyMode2Step_eq_bind]
    simp only [PFunctor.FreeM.bind_eq_bind, bind_assoc, pure_bind]
  rw [hprog] at hAll
  refine hAll.consequence_work (fun w d s _ _ _ h => ?_) (fun _ d _ _ _ _ _ => by dsimp only; omega)
  rcases h with ⟨hle, h1, h2, hISA, hk1, hU⟩
  have hst : (Memory.spec 0).clientState s (mode2ReadArg (d.1.1, d.2)) = s := by
    unfold mode2ReadArg; rw [clientState_bind, clientState_read, clientState_pure]
  have hres : (Memory.spec 0).clientResult s (mode2ReadArg (d.1.1, d.2)) =
      (s.mem (d.1.1.bISA + d.2.kPrime), d.2.tCur - d.2.kPrime) := by
    unfold mode2ReadArg; rw [clientResult_bind, clientState_read, clientResult_read,
      clientResult_pure]
  refine ⟨⟨hle, hISA⟩, ?_⟩
  rw [hst, hres]
  exact ⟨hU, h1, h2, hk1⟩

private def greedyStepC {G : Type}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState) : Memory.Prog GreedyState :=
  if e.2.mode = e.1.2.1 then greedyMode0Step queryP (e.1.1, e.2)
  else if e.2.mode = e.1.2.2.1 then greedyMode1Step (e.1.1.1, e.2)
  else greedyMode2Step updateP (e.1.1, e.2)

private theorem greedyStepC_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (qWork uWork : G → ℕ)
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1))
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact (greedyStepC queryP updateP)
      (appendWords
        (appendWords (appendWords encGreedyEnv encG)
          (appendWords wordWords (appendWords wordWords wordWords)))
        encGreedyState)
      encGreedyState
      (fun w e s =>
        if e.2.mode = e.1.2.1 then GreedyMode0Safe queryP QSafe w (e.1.1, e.2) s
        else if e.2.mode = e.1.2.2.1 then GreedyMode1Safe w (e.1.1.1, e.2) s
        else GreedyMode2Safe USafe w (e.1.1, e.2) s)
      (fun e _ => max (qWork e.1.1.2) (uWork e.1.1.2) + 12) := by
  let encEG := appendWords encGreedyEnv encG
  let encC := appendWords wordWords (appendWords wordWords wordWords)
  let encD := appendWords encEG encC
  let encDS := appendWords encD encGreedyState
  let kEG := 8 + kg
  let kD := kEG + (1 + (1 + 1))
  have hM0 : Realizes .exact
      (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
        greedyMode0Step queryP (e.1.1, e.2))
      encDS encGreedyState (fun w e s => GreedyMode0Safe queryP QSafe w (e.1.1, e.2) s)
      (fun e _ => qWork e.1.1.2 + 8) := by
    let ix : Fin (kEG + 10) → Fin (kD + 10) :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd (1 + (1 + 1)) i))
        (fun j => Fin.natAdd kD j)
    refine (greedyMode0Step_realizes encG queryP QSafe qWork hqR).reindex
      (fun e => (e.1.1, e.2)) encDS ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encDS, encD, kD, kEG]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, encDS, kD]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hM1 : Realizes .exact
      (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState => greedyMode1Step (e.1.1.1, e.2))
      encDS encGreedyState (fun w e s => GreedyMode1Safe w (e.1.1.1, e.2) s) (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin (kD + 10) :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd (1 + (1 + 1)) (Fin.castAdd kg i)))
        (fun j => Fin.natAdd kD j)
    refine greedyMode1Step_realizes.reindex (fun e => (e.1.1.1, e.2)) encDS ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encDS, encD, encEG, kD, kEG]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_castAdd]
    · dsimp only [ix, encDS, kD]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hM2 : Realizes .exact
      (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
        greedyMode2Step updateP (e.1.1, e.2))
      encDS encGreedyState (fun w e s => GreedyMode2Safe USafe w (e.1.1, e.2) s)
      (fun e _ => uWork e.1.1.2 + 2) := by
    let ix : Fin (kEG + 10) → Fin (kD + 10) :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd (1 + (1 + 1)) i))
        (fun j => Fin.natAdd kD j)
    refine (greedyMode2Step_realizes encG updateP USafe uWork huR).reindex
      (fun e => (e.1.1, e.2)) encDS ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, encDS, encD, kD, kEG]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, encDS, kD]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  let idxMode : Fin (kD + 10) := Fin.natAdd kD ⟨0, by decide⟩
  let idxC0 : Fin (kD + 10) := Fin.castAdd 10 (Fin.natAdd kEG (Fin.castAdd (1 + 1) (0 : Fin 1)))
  let idxC1 : Fin (kD + 10) :=
    Fin.castAdd 10 (Fin.natAdd kEG (Fin.natAdd 1 (Fin.castAdd 1 (0 : Fin 1))))
  have hmode_at : ∀ e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState,
      encDS e idxMode = e.2.mode := fun e => by
    dsimp only [encDS, idxMode, kD]; rw [appendWords_natAdd]; rfl
  have hc0_at : ∀ e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState,
      encDS e idxC0 = e.1.2.1 := fun e => by
    dsimp only [encDS, encD, encC, idxC0, kD, kEG]
    rw [appendWords_castAdd, appendWords_natAdd, appendWords_castAdd]; rfl
  have hc1_at : ∀ e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState,
      encDS e idxC1 = e.1.2.2.1 := fun e => by
    dsimp only [encDS, encD, encC, idxC1, kD, kEG]
    rw [appendWords_castAdd, appendWords_natAdd, appendWords_natAdd, appendWords_castAdd]; rfl
  have hStepRaw := Realizes.branch (.eq idxMode idxC0) hM0
    (Realizes.branch (.eq idxMode idxC1) hM1 hM2)
  have hprog : (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
      if test (.eq idxMode idxC0) (encDS e) then greedyMode0Step queryP (e.1.1, e.2)
      else if test (.eq idxMode idxC1) (encDS e) then greedyMode1Step (e.1.1.1, e.2)
      else greedyMode2Step updateP (e.1.1, e.2)) = greedyStepC queryP updateP := by
    funext e; unfold greedyStepC
    simp only [test, Cond.Holds, hmode_at, hc0_at, hc1_at]
  rw [hprog] at hStepRaw
  refine hStepRaw.consequence_work (fun w e s _ _ _ h => ?_) (fun _ e _ _ _ _ _ => ?_)
  · simpa only [test, Cond.Holds, hmode_at, hc0_at, hc1_at] using h
  · split_ifs <;> omega

private theorem greedyLoopC_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (qWork uWork : G → ℕ)
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1))
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact
      (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
        boundedWhile (fun d a => a.mode < d.2.2.2) (greedyStepC queryP updateP)
          e.1 (4 * e.1.1.1.n) e.2)
      (appendWords
        (appendWords (appendWords encGreedyEnv encG)
          (appendWords wordWords (appendWords wordWords wordWords)))
        encGreedyState)
      encGreedyState
      (fun w e s =>
        whileSafe (fun d a => a.mode < d.2.2.2) (greedyStepC queryP updateP)
          (fun w e s =>
            if e.2.mode = e.1.2.1 then GreedyMode0Safe queryP QSafe w (e.1.1, e.2) s
            else if e.2.mode = e.1.2.2.1 then GreedyMode1Safe w (e.1.1.1, e.2) s
            else GreedyMode2Safe USafe w (e.1.1, e.2) s)
          w e.1 (4 * e.1.1.1.n) e.2 s)
      (fun e _ => 4 * e.1.1.1.n * (max (qWork e.1.1.2) (uWork e.1.1.2) + 13)) := by
  let encEG := appendWords encGreedyEnv encG
  let encC := appendWords wordWords (appendWords wordWords wordWords)
  let encD := appendWords encEG encC
  let encDS := appendWords encD encGreedyState
  let kEG := 8 + kg
  let kD := kEG + (1 + (1 + 1))
  let idxMode : Fin (kD + 10) := Fin.natAdd kD ⟨0, by decide⟩
  let idxC3 : Fin (kD + 10) :=
    Fin.castAdd 10 (Fin.natAdd kEG (Fin.natAdd 1 (Fin.natAdd 1 (0 : Fin 1))))
  have hmode_at : ∀ e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState,
      encDS e idxMode = e.2.mode := fun e => by
    dsimp only [encDS, idxMode, kD]; rw [appendWords_natAdd]; rfl
  have hc3_at : ∀ e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState,
      encDS e idxC3 = e.1.2.2.2 := fun e => by
    dsimp only [encDS, encD, encC, idxC3, kD, kEG]
    rw [appendWords_castAdd, appendWords_natAdd, appendWords_natAdd, appendWords_natAdd]; rfl
  have hguard : ∀ (d : (GreedyEnv × G) × (ℕ × (ℕ × ℕ))) (st : GreedyState),
      test (.lt idxMode idxC3) (encDS (d, st)) ↔ st.mode < d.2.2.2 := fun d st => by
    simp only [test, Cond.Holds, hmode_at, hc3_at]
  have hStepW := greedyStepC_realizes encG queryP updateP QSafe USafe qWork uWork hqR huR
  have hLoopW := Realizes.whileBounded encD encGreedyState (.lt idxMode idxC3)
    (fun e => 4 * e.1.1.1.n) hStepW
  have hprog : (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
      boundedWhile (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
        (greedyStepC queryP updateP) e.1 (4 * e.1.1.1.n) e.2) =
      (fun e : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState =>
        boundedWhile (fun d a => a.mode < d.2.2.2) (greedyStepC queryP updateP)
          e.1 (4 * e.1.1.1.n) e.2) := by
    funext e
    exact boundedWhile_congr _ _ (hguard e.1) (fun _ => rfl) (4 * e.1.1.1.n) e.2
  rw [hprog] at hLoopW
  refine hLoopW.consequence_work (fun w e s _ _ _ h => ?_) (fun _ e s _ _ _ _ => ?_)
  · exact whileSafe_imp (fun d a => a.mode < d.2.2.2)
      (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
      (fun st => (hguard e.1 st).symm) (fun _ => rfl) (fun _ _ _ hs => hs) h
  · rcases e with ⟨d, a⟩
    have hwl := whileWork_le (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
      (greedyStepC queryP updateP)
      (work := fun (_ : ((GreedyEnv × G) × (ℕ × (ℕ × ℕ))) × GreedyState) _ =>
        max (qWork d.1.2) (uWork d.1.2) + 12)
      (K := max (qWork d.1.2) (uWork d.1.2) + 12)
      (fun _ _ => le_rfl) d (4 * d.1.1.n) a s
    have hwc : whileWork (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
        (greedyStepC queryP updateP)
        (fun x _ => max (qWork x.1.1.2) (uWork x.1.1.2) + 12) d (4 * d.1.1.n) a s =
        whileWork (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
        (greedyStepC queryP updateP)
        (fun _ _ => max (qWork d.1.2) (uWork d.1.2) + 12) d (4 * d.1.1.n) a s :=
      whileWork_congr (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
        (fun d a => test (.lt idxMode idxC3) (encDS (d, a)))
        (work := fun x _ => max (qWork x.1.1.2) (uWork x.1.1.2) + 12)
        (work' := fun _ _ => max (qWork d.1.2) (uWork d.1.2) + 12)
        (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ => rfl) _ _ _
    dsimp only; rw [hwc]; exact hwl

private theorem realizes_congr_prog {B : Basis} {δ α : Type} {k l : ℕ}
    {p₁ p₂ : δ → Memory.Prog α} {input : δ ↪ (Fin k → ℕ)} {output : α ↪ (Fin l → ℕ)}
    {safe : ℕ → δ → Memory.State → Prop} {work : δ → Memory.State → ℕ}
    (hp : p₁ = p₂) (h : Realizes B p₁ input output safe work) :
    Realizes B p₂ input output safe work :=
  hp ▸ h

private theorem greedyStepC_eq_greedyStepProg {G : Type}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (x : GreedyEnv × G) (st : GreedyState) :
    greedyStepC queryP updateP ((x, (0, (1, 3))), st) =
      greedyStepProg queryP updateP (x, st) := by
  unfold greedyStepC; rw [greedyStepProg_eq_ite]

/-- Polymorphic Word-RAM realization certificate for `greedyLoopProg` over any word-encoded
dynamic 5-sided geometric oracle `(G, queryP, updateP)`. -/
theorem greedyLoopProg_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (qWork uWork : G → ℕ)
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1))
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact (fun x : GreedyEnv × G => greedyLoopProg queryP updateP x.1 x.2)
      (appendWords encGreedyEnv encG) encGreedyState
      (fun w x s =>
        Fits w 0 ∧ Fits w 1 ∧ Fits w 3 ∧
        whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
          (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
          w x (4 * x.1.n) ⟨0, 0, 0, 0, 0, x.1.n, 0, 0, 0, 0⟩ s)
      (fun x _ => 4 * x.1.n * (max (qWork x.2) (uWork x.2) + 13) + 2) := by
  let encEG := appendWords encGreedyEnv encG
  let encC := appendWords wordWords (appendWords wordWords wordWords)
  let encD := appendWords encEG encC
  have hC013 : Realizes .exact (fun x : GreedyEnv × G => const013 x.1) encEG encC
      (fun w _ _ => Fits w 0 ∧ Fits w 1 ∧ Fits w 3) (fun _ _ => 0) :=
    const013_realizes.reindex Prod.fst encEG (Fin.castAdd kg) fun x i =>
      (appendWords_castAdd encGreedyEnv encG x i).symm
  have hInitSt : Realizes .exact
      (fun d : (GreedyEnv × G) × (ℕ × (ℕ × ℕ)) => greedyInitState d.1.1) encD encGreedyState
      (fun w _ _ => Fits w 0) (fun _ _ => 0) :=
    greedyInitState_realizes.reindex
      (fun d : (GreedyEnv × G) × (ℕ × (ℕ × ℕ)) => d.1.1) encD
      (fun i => Fin.castAdd (1 + (1 + 1)) (Fin.castAdd kg i)) fun d i =>
        ((appendWords_castAdd encEG encC d (Fin.castAdd kg i)).trans
          (appendWords_castAdd encGreedyEnv encG d.1 i)).symm
  have hLoopC := greedyLoopC_realizes encG queryP updateP QSafe USafe qWork uWork hqR huR
  have hAll0 := hC013.bind (hInitSt.bind hLoopC)
  have hprog : (fun x : GreedyEnv × G =>
      PFunctor.FreeM.bind (const013 x.1) fun a =>
        PFunctor.FreeM.bind (greedyInitState (x, a).1.1) fun a_1 =>
          boundedWhile (fun d a => a.mode < d.2.2.2) (greedyStepC queryP updateP)
            (x, a) (4 * (x, a).1.1.n) a_1) =
      (fun x : GreedyEnv × G => greedyLoopProg queryP updateP x.1 x.2) := by
    funext x
    unfold const013 greedyInitState
    rw [greedyLoopProg_eq_while]
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
    exact boundedWhile_congr
      (guard := fun (d : (GreedyEnv × G) × (ℕ × (ℕ × ℕ))) (a : GreedyState) =>
        a.mode < d.2.2.2)
      (guard' := fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
      (body := greedyStepC queryP updateP)
      (body' := greedyStepProg queryP updateP)
      (fun _ => Iff.rfl)
      (greedyStepC_eq_greedyStepProg queryP updateP x)
      (4 * x.1.n) _
  have hAll := realizes_congr_prog hprog hAll0
  have hstC : ∀ (x : GreedyEnv × G) (s : Memory.State),
      (Memory.spec 0).clientState s (const013 x.1) = s := fun x s => by
    unfold const013; rw [clientState_pure]
  have hresC : ∀ (x : GreedyEnv × G) (s : Memory.State),
      (Memory.spec 0).clientResult s (const013 x.1) = (0, (1, 3)) := fun x s => by
    unfold const013; rw [clientResult_pure]
  have hstI : ∀ (x : GreedyEnv × G) (s : Memory.State),
      (Memory.spec 0).clientState s (greedyInitState x.1) = s := fun x s => by
    unfold greedyInitState; rw [clientState_pure]
  have hresI : ∀ (x : GreedyEnv × G) (s : Memory.State),
      (Memory.spec 0).clientResult s (greedyInitState x.1) =
        ⟨0, 0, 0, 0, 0, x.1.n, 0, 0, 0, 0⟩ := fun x s => by
    unfold greedyInitState; rw [clientResult_pure]
  apply Realizes.consequence hAll
  · intro w x s _ _ h
    rcases h with ⟨h0, h1, h3, hWS⟩
    simp only [hstC, hresC, hstI, hresI]
    exact ⟨⟨h0, h1, h3⟩, h0,
      whileSafe_imp
        (guard := fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
        (guard' := fun (d : (GreedyEnv × G) × (ℕ × (ℕ × ℕ))) (a : GreedyState) =>
          a.mode < d.2.2.2)
        (body := greedyStepProg queryP updateP)
        (body' := greedyStepC queryP updateP)
        (safe := GreedyStepSafe queryP QSafe USafe)
        (safe' := fun w e s =>
          if e.2.mode = e.1.2.1 then GreedyMode0Safe queryP QSafe w (e.1.1, e.2) s
          else if e.2.mode = e.1.2.2.1 then GreedyMode1Safe w (e.1.1.1, e.2) s
          else GreedyMode2Safe USafe w (e.1.1, e.2) s)
        (fun _ => Iff.rfl)
        (fun st => (greedyStepC_eq_greedyStepProg queryP updateP x st).symm)
        (fun _ _ _ hs => hs.2.2) hWS⟩
  · intro _ _
    dsimp only; omega

/-! ## Staged Driver Realization Helpers -/

private def greedyPrepSA (cn : ℕ × ℕ) : Memory.Prog (WMParams × SAWork) := do
  let wp ← computeWMParamsProg cn.2
  let ws ← buildSAProg ⟨3, cn.2, wp.L⟩
  pure (wp, ws)

private theorem greedyPrepSA_realizes :
    Realizes .exact greedyPrepSA (appendWords wordWords wordWords)
      (appendWords encWMParams encSAWork)
      (fun w cn s₀ =>
        let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
        let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
        Fits w 3 ∧ ComputeWMParamsSafe w cn.2 s₀ ∧ BuildSASafe w ⟨3, cn.2, wp.L⟩ s1)
      (fun cn s₀ =>
        let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
        cn.2 + buildSAWork ⟨3, cn.2, wp.L⟩ + 3) := by
  let encCN := appendWords wordWords wordWords
  let enc1 := appendWords encCN encWMParams
  let enc2 := appendWords enc1 encSAArgs
  let enc3 := appendWords enc2 encSAWork
  have hWP : Realizes .exact (fun cn : ℕ × ℕ => computeWMParamsProg cn.2) encCN encWMParams
      (fun w cn s => ComputeWMParamsSafe w cn.2 s) (fun cn _ => cn.2) :=
    computeWMParamsProg_realizes.reindex Prod.snd encCN (Fin.natAdd 1) fun cn i =>
      (appendWords_natAdd wordWords wordWords cn i).symm
  have hSA : Realizes .exact (fun e : ((ℕ × ℕ) × WMParams) × SAArgs => buildSAProg e.2)
      enc2 encSAWork (fun w e s => BuildSASafe w e.2 s) (fun e _ => buildSAWork e.2) :=
    buildSAProg_realizes.reindex Prod.snd enc2 (Fin.natAdd ((1 + 1) + 5)) fun e i =>
      (appendWords_natAdd enc1 encSAArgs e i).symm
  have hPair : Realizes .exact
      (fun e : (((ℕ × ℕ) × WMParams) × SAArgs) × SAWork =>
        (pure (e.1.1.2, e.2) : Memory.Prog (WMParams × SAWork)))
      enc3 (appendWords encWMParams encSAWork) (fun _ _ _ => True) (fun _ _ => 0) := by
    let ix : Fin (5 + 8) → Fin ((((1 + 1) + 5) + 3) + 8) :=
      Fin.addCases
        (fun i => Fin.castAdd 8 (Fin.castAdd 3 (Fin.natAdd (1 + 1) i)))
        (fun j => Fin.natAdd (((1 + 1) + 5) + 3) j)
    refine realizes_pure_of_reindex enc3 (appendWords encWMParams encSAWork)
      (fun e => (e.1.1.2, e.2)) ix fun e i => ?_
    refine Fin.addCases ?_ ?_ i
    · intro a
      dsimp only [ix, enc3, enc2, enc1]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd,
        appendWords_natAdd]
    · intro b
      dsimp only [ix, enc3]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hAll := hWP.bind (mkSAArgs_realizes.bind (hSA.bind hPair))
  have hprog : (fun cn : ℕ × ℕ =>
      PFunctor.FreeM.bind (computeWMParamsProg cn.2) fun a =>
        PFunctor.FreeM.bind (mkSAArgs (cn, a)) fun a_1 =>
          PFunctor.FreeM.bind (buildSAProg ((cn, a), a_1).2) fun a_2 =>
            pure ((((cn, a), a_1), a_2).1.1.2, (((cn, a), a_1), a_2).2)) = greedyPrepSA := by
    funext cn; unfold mkSAArgs greedyPrepSA
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind]
  rw [hprog] at hAll
  refine hAll.consequence_work (fun w cn s₀ _ _ _ h => ?_) (fun _ cn s₀ _ _ _ _ => ?_)
  · rcases h with ⟨h3, hWP', hSA'⟩
    have hstSA : ∀ s wp, (Memory.spec 0).clientState s (mkSAArgs (cn, wp)) = s := fun s wp => by
      unfold mkSAArgs; rw [clientState_pure]
    have hresSA : ∀ s wp, (Memory.spec 0).clientResult s (mkSAArgs (cn, wp)) = ⟨3, cn.2, wp.L⟩ :=
      fun s wp => by unfold mkSAArgs; rw [clientResult_pure]
    refine ⟨hWP', h3, ?_, trivial⟩
    simpa only [hstSA, hresSA] using hSA'
  · have hresSA : ∀ s wp, (Memory.spec 0).clientResult s (mkSAArgs (cn, wp)) = ⟨3, cn.2, wp.L⟩ :=
      fun s wp => by unfold mkSAArgs; rw [clientResult_pure]
    change cn.2 + (0 + (buildSAWork _ + 0 + 1) + 1) + 1 ≤ _
    rw [hresSA]; dsimp only; omega

private def greedyBuildEnv {G : Type} (buildG : WMArgs × ℕ → Memory.Prog G)
    (x : (ℕ × ℕ) × (WMParams × SAWork)) : Memory.Prog (GreedyEnv × G) := do
  let g ← buildG (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩, x.2.1.powL)
  let bC ← Memory.allocDirty x.1.2
  let bOut ← Memory.allocDirty (3 * x.1.2 + 1)
  pure (⟨x.1.1, x.1.2, x.2.1.L, 3, x.2.2.bSA, x.2.2.bISA, bC, bOut⟩, g)

private theorem greedyBuildEnv_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (BSafe : ℕ → WMArgs × ℕ → Memory.State → Prop) (bWork : WMArgs × ℕ → ℕ)
    (hbR : Realizes .exact buildG (appendWords encWMArgs wordWords) encG BSafe
      (fun x _ => bWork x)) :
    Realizes .exact (greedyBuildEnv buildG)
      (appendWords (appendWords wordWords wordWords) (appendWords encWMParams encSAWork))
      (appendWords encGreedyEnv encG)
      (fun w x s =>
        Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * x.1.2 + 1) ∧
        BSafe w (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩,
          x.2.1.powL) s)
      (fun x _ =>
        bWork (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩,
          x.2.1.powL) + 3) := by
  let enc0 := appendWords (appendWords wordWords wordWords) (appendWords encWMParams encSAWork)
  let enc1 := appendWords enc0 (appendWords encWMArgs wordWords)
  let enc2 := appendWords enc1 encG
  let enc3 := appendWords enc2 encGreedyEnv
  let k0 := (1 + 1) + (5 + 8)
  have hBG : Realizes .exact
      (fun e : ((ℕ × ℕ) × (WMParams × SAWork)) × (WMArgs × ℕ) => buildG e.2)
      enc1 encG (fun w e s => BSafe w e.2 s) (fun e _ => bWork e.2) :=
    hbR.reindex Prod.snd enc1 (Fin.natAdd k0) fun e i =>
      (appendWords_natAdd enc0 (appendWords encWMArgs wordWords) e i).symm
  have hEnv : Realizes .exact
      (fun e : (((ℕ × ℕ) × (WMParams × SAWork)) × (WMArgs × ℕ)) × G => allocGreedyEnv e.1.1)
      enc2 encGreedyEnv (fun w e _ => Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * e.1.1.1.2 + 1))
      (fun _ _ => 0) :=
    allocGreedyEnv_realizes.reindex (fun e => e.1.1) enc2
      (fun i => Fin.castAdd kg (Fin.castAdd (6 + 1) i)) fun e i => by
        dsimp only [enc2, enc1]; rw [appendWords_castAdd, appendWords_castAdd]
  have hPair : Realizes .exact
      (fun e : ((((ℕ × ℕ) × (WMParams × SAWork)) × (WMArgs × ℕ)) × G) × GreedyEnv =>
        (pure (e.2, e.1.2) : Memory.Prog (GreedyEnv × G)))
      enc3 (appendWords encGreedyEnv encG) (fun _ _ _ => True) (fun _ _ => 0) := by
    let ix : Fin (8 + kg) → Fin (((k0 + (6 + 1)) + kg) + 8) :=
      Fin.addCases
        (fun i => Fin.natAdd ((k0 + (6 + 1)) + kg) i)
        (fun j => Fin.castAdd 8 (Fin.natAdd (k0 + (6 + 1)) j))
    refine realizes_pure_of_reindex enc3 (appendWords encGreedyEnv encG)
      (fun e => (e.2, e.1.2)) ix fun e i => ?_
    refine Fin.addCases ?_ ?_ i
    · intro a
      dsimp only [ix, enc3, k0]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_natAdd]
    · intro b
      dsimp only [ix, enc3, enc2, k0]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_castAdd, appendWords_natAdd]
  have hAll := mkGeomArgs_realizes.bind (hBG.bind (hEnv.bind hPair))
  have hprog : (fun d : (ℕ × ℕ) × (WMParams × SAWork) =>
      PFunctor.FreeM.bind (mkGeomArgs d) fun a =>
        PFunctor.FreeM.bind (buildG (d, a).2) fun a_1 =>
          PFunctor.FreeM.bind (allocGreedyEnv ((d, a), a_1).1.1) fun a_2 =>
            pure (a_2, a_1)) = greedyBuildEnv buildG := by
    funext x; unfold mkGeomArgs allocGreedyEnv greedyBuildEnv
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, bind_assoc]
  rw [hprog] at hAll
  refine hAll.consequence_work (fun w x s _ _ _ h => ?_) (fun _ x s _ _ _ _ => ?_)
  · rcases h with ⟨h1, h3, h3n1, hB⟩
    have hstG : (Memory.spec 0).clientState s (mkGeomArgs x) = s := by
      unfold mkGeomArgs; rw [clientState_pure]
    have hresG : (Memory.spec 0).clientResult s (mkGeomArgs x) =
        (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩, x.2.1.powL) := by
      unfold mkGeomArgs; rw [clientResult_pure]
    refine ⟨trivial, ?_, ⟨h1, h3, h3n1⟩, trivial⟩
    simpa only [hstG, hresG] using hB
  · have hresG : (Memory.spec 0).clientResult s (mkGeomArgs x) =
        (⟨x.2.2.bSA, x.1.2, x.2.1.L, x.2.1.h, x.2.1.powH, x.2.1.wordsB⟩, x.2.1.powL) := by
      unfold mkGeomArgs; rw [clientResult_pure]
    change 0 + (bWork _ + (0 + 0 + 1) + 1) + 1 ≤ _
    rw [hresG]; dsimp only; omega

private def greedyRunAndFinish {G : Type}
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (x : GreedyEnv × G) : Memory.Prog ℕ := do
  let st' ← greedyLoopProg queryP updateP x.1 x.2
  Memory.write x.1.bOut (3 * st'.outCnt)
  pure x.1.bOut

private theorem greedyRunAndFinish_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (qWork uWork : G → ℕ)
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1))
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact (greedyRunAndFinish queryP updateP)
      (appendWords encGreedyEnv encG) wordWords
      (fun w x s =>
        let st' := (Memory.spec 0).clientResult s (greedyLoopProg queryP updateP x.1 x.2)
        Fits w 0 ∧ Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * st'.outCnt) ∧
        whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
          (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
          w x (4 * x.1.n) ⟨0, 0, 0, 0, 0, x.1.n, 0, 0, 0, 0⟩ s)
      (fun x _ => 4 * x.1.n * (max (qWork x.2) (uWork x.2) + 13) + 3) := by
  let encEG := appendWords encGreedyEnv encG
  let enc1 := appendWords encEG encGreedyState
  have hFin : Realizes .exact
      (fun e : (GreedyEnv × G) × GreedyState => finishGreedyOut (e.1.1, e.2))
      enc1 wordWords (fun w e _ => Fits w 3 ∧ Fits w (3 * e.2.outCnt)) (fun _ _ => 0) := by
    let ix : Fin (8 + 10) → Fin ((8 + kg) + 10) :=
      Fin.addCases (fun i => Fin.castAdd 10 (Fin.castAdd kg i)) (fun j => Fin.natAdd (8 + kg) j)
    refine finishGreedyOut_realizes.reindex (fun e => (e.1.1, e.2)) enc1 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, enc1, encEG]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, enc1]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hAll :=
    (greedyLoopProg_realizes encG queryP updateP QSafe USafe qWork uWork hqR huR).bind hFin
  have hprog : (fun d : GreedyEnv × G =>
      PFunctor.FreeM.bind (greedyLoopProg queryP updateP d.1 d.2) fun a =>
        finishGreedyOut ((d, a).1.1, (d, a).2)) = greedyRunAndFinish queryP updateP := by
    funext x; unfold finishGreedyOut greedyRunAndFinish
    simp only [PFunctor.FreeM.bind_eq_bind]
  rw [hprog] at hAll
  refine hAll.consequence_work (fun w x s _ _ _ h => ?_) (fun _ _ _ _ _ _ _ => by omega)
  rcases h with ⟨h0, h1, h3, h3c, hWS⟩
  exact ⟨⟨h0, h1, h3, hWS⟩, h3, h3c⟩

/-! ## Polymorphic End-to-End Driver (`greedyBATLZProg`) -/

/-- Polymorphic end-to-end Greedy BAT-LZ memory-client program taking `(c, n)` with `T[0..n)` at
address `3` and returning `bOut` holding `encodePhrases ps` as a length-prefixed array. -/
@[expose] def greedyBATLZProg {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (cn : ℕ × ℕ) : Memory.Prog ℕ :=
  if cn.2 = 0 then do
    let bOut ← Memory.allocDirty 1
    Memory.write bOut 0
    pure bOut
  else do
    let wp ← computeWMParamsProg cn.2
    let ws ← buildSAProg ⟨3, cn.2, wp.L⟩
    let g ← buildG (⟨ws.bSA, cn.2, wp.L, wp.h, wp.powH, wp.wordsB⟩, wp.powL)
    let bC ← Memory.allocDirty cn.2
    let bOut ← Memory.allocDirty (3 * cn.2 + 1)
    let env : GreedyEnv := ⟨cn.1, cn.2, wp.L, 3, ws.bSA, ws.bISA, bC, bOut⟩
    let st' ← greedyLoopProg queryP updateP env g
    Memory.write bOut (3 * st'.outCnt)
    pure bOut

/-- Polymorphic domain predicate for `greedyBATLZProg`. -/
@[expose] def GreedyBATLZSafe {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (BSafe : ℕ → WMArgs × ℕ → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (w : ℕ) (cn : ℕ × ℕ) (s₀ : Memory.State) : Prop :=
  Fits w 0 ∧ Fits w 1 ∧
  if cn.2 = 0 then True
  else
    let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
    let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
    let saArgs : SAArgs := ⟨3, cn.2, wp.L⟩
    let ws := (Memory.spec 0).clientResult s1 (buildSAProg saArgs)
    let s2 := (Memory.spec 0).clientState s1 (buildSAProg saArgs)
    let gArgs : WMArgs × ℕ := (⟨ws.bSA, cn.2, wp.L, wp.h, wp.powH, wp.wordsB⟩, wp.powL)
    let g := (Memory.spec 0).clientResult s2 (buildG gArgs)
    let s3 := (Memory.spec 0).clientState s2 (buildG gArgs)
    let bC := s3.frontier
    let bOut := bC + cn.2
    let s4 : Memory.State := ⟨s3.mem, bOut + (3 * cn.2 + 1)⟩
    let env : GreedyEnv := ⟨cn.1, cn.2, wp.L, 3, ws.bSA, ws.bISA, bC, bOut⟩
    let st' := (Memory.spec 0).clientResult s4 (greedyLoopProg queryP updateP env g)
    Fits w 3 ∧ Fits w (3 * cn.2 + 1) ∧
    ComputeWMParamsSafe w cn.2 s₀ ∧
    BuildSASafe w saArgs s1 ∧
    BSafe w gArgs s2 ∧
    whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
      (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
      w (env, g) (4 * env.n) ⟨0, 0, 0, 0, 0, env.n, 0, 0, 0, 0⟩ s4 ∧
    Fits w (3 * st'.outCnt)

/-- Local work function for `greedyBATLZProg`. -/
@[expose] def greedyBATLZWork {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (bWork : WMArgs × ℕ → ℕ) (qWork uWork : G → ℕ)
    (cn : ℕ × ℕ) (s₀ : Memory.State) : ℕ :=
  if cn.2 = 0 then 3
  else
    let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
    let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
    let saArgs : SAArgs := ⟨3, cn.2, wp.L⟩
    let ws := (Memory.spec 0).clientResult s1 (buildSAProg saArgs)
    let s2 := (Memory.spec 0).clientState s1 (buildSAProg saArgs)
    let gArgs : WMArgs × ℕ := (⟨ws.bSA, cn.2, wp.L, wp.h, wp.powH, wp.wordsB⟩, wp.powL)
    let g := (Memory.spec 0).clientResult s2 (buildG gArgs)
    cn.2 + buildSAWork saArgs + bWork gArgs +
      4 * cn.2 * (max (qWork g) (uWork g) + 13) + 14

/-- Polymorphic Word-RAM realization certificate for `greedyBATLZProg`. -/
theorem greedyBATLZProg_realizes {G : Type} {kg : ℕ} (encG : G ↪ (Fin kg → ℕ))
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (BSafe : ℕ → WMArgs × ℕ → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (bWork : WMArgs × ℕ → ℕ) (qWork uWork : G → ℕ)
    (hbR : Realizes .exact buildG (appendWords encWMArgs wordWords) encG BSafe (fun x _ => bWork x))
    (hqR : Realizes .exact queryP (appendWords encG encGeomQuery)
      (appendWords wordWords wordWords) QSafe (fun x _ => qWork x.1))
    (huR : Realizes .exact updateP (appendWords encG (appendWords wordWords wordWords)) wordWords
      USafe (fun x _ => uWork x.1)) :
    Realizes .exact (greedyBATLZProg buildG queryP updateP)
      (appendWords wordWords wordWords) wordWords
      (GreedyBATLZSafe buildG queryP updateP BSafe QSafe USafe)
      (greedyBATLZWork buildG bWork qWork uWork) := by
  let encCN := appendWords wordWords wordWords
  let enc0 := appendWords encCN wordWords
  let enc1 := appendWords enc0 (appendWords encWMParams encSAWork)
  let enc2 := appendWords enc1 (appendWords encGreedyEnv encG)
  have hEmpty : Realizes .exact (fun e : (ℕ × ℕ) × ℕ => greedyEmptyProg e.1) enc0 wordWords
      (fun w _ _ => Fits w 0 ∧ Fits w 1) (fun _ _ => 0) :=
    greedyEmptyProg_realizes.reindex Prod.fst enc0 (Fin.castAdd 1) fun e i =>
      (appendWords_castAdd encCN wordWords e i).symm
  have hPrep : Realizes .exact (fun e : (ℕ × ℕ) × ℕ => greedyPrepSA e.1)
      enc0 (appendWords encWMParams encSAWork)
      (fun w e s =>
        let wp := (Memory.spec 0).clientResult s (computeWMParamsProg e.1.2)
        let s1 := (Memory.spec 0).clientState s (computeWMParamsProg e.1.2)
        Fits w 3 ∧ ComputeWMParamsSafe w e.1.2 s ∧ BuildSASafe w ⟨3, e.1.2, wp.L⟩ s1)
      (fun e s =>
        let wp := (Memory.spec 0).clientResult s (computeWMParamsProg e.1.2)
        e.1.2 + buildSAWork ⟨3, e.1.2, wp.L⟩ + 3) :=
    greedyPrepSA_realizes.reindex Prod.fst enc0 (Fin.castAdd 1) fun e i =>
      (appendWords_castAdd encCN wordWords e i).symm
  have hBuild : Realizes .exact
      (fun e : ((ℕ × ℕ) × ℕ) × (WMParams × SAWork) => greedyBuildEnv buildG (e.1.1, e.2))
      enc1 (appendWords encGreedyEnv encG)
      (fun w e s =>
        Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * e.1.1.2 + 1) ∧
        BSafe w (⟨e.2.2.bSA, e.1.1.2, e.2.1.L, e.2.1.h, e.2.1.powH, e.2.1.wordsB⟩, e.2.1.powL) s)
      (fun e _ =>
        bWork (⟨e.2.2.bSA, e.1.1.2, e.2.1.L, e.2.1.h, e.2.1.powH, e.2.1.wordsB⟩,
          e.2.1.powL) + 3) := by
    let ix : Fin ((1 + 1) + (5 + 8)) → Fin (((1 + 1) + 1) + (5 + 8)) :=
      Fin.addCases (fun i => Fin.castAdd (5 + 8) (Fin.castAdd 1 i))
        (fun j => Fin.natAdd ((1 + 1) + 1) j)
    refine (greedyBuildEnv_realizes encG buildG BSafe bWork hbR).reindex
      (fun e => (e.1.1, e.2)) enc1 ix fun e i => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · dsimp only [ix, enc1, enc0]
      rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd, appendWords_castAdd]
    · dsimp only [ix, enc1]
      rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hRun : Realizes .exact
      (fun e : (((ℕ × ℕ) × ℕ) × (WMParams × SAWork)) × (GreedyEnv × G) =>
        greedyRunAndFinish queryP updateP e.2)
      enc2 wordWords
      (fun w e s =>
        let st' := (Memory.spec 0).clientResult s (greedyLoopProg queryP updateP e.2.1 e.2.2)
        Fits w 0 ∧ Fits w 1 ∧ Fits w 3 ∧ Fits w (3 * st'.outCnt) ∧
        whileSafe (fun (_ : GreedyEnv × G) (st : GreedyState) => st.mode < 3)
          (greedyStepProg queryP updateP) (GreedyStepSafe queryP QSafe USafe)
          w e.2 (4 * e.2.1.n) ⟨0, 0, 0, 0, 0, e.2.1.n, 0, 0, 0, 0⟩ s)
      (fun e _ => 4 * e.2.1.n * (max (qWork e.2.2) (uWork e.2.2) + 13) + 3) :=
    (greedyRunAndFinish_realizes encG queryP updateP QSafe USafe qWork uWork hqR huR).reindex
      Prod.snd enc2 (Fin.natAdd (((1 + 1) + 1) + (5 + 8))) fun e i =>
        (appendWords_natAdd enc1 (appendWords encGreedyEnv encG) e i).symm
  have hBody := hPrep.bind (hBuild.bind hRun)
  let cZero : Cond ((1 + 1) + 1) :=
    .eq (Fin.castAdd 1 (Fin.natAdd 1 (0 : Fin 1))) (Fin.natAdd (1 + 1) (0 : Fin 1))
  have hcZero : ∀ e : (ℕ × ℕ) × ℕ,
      test cZero ((appendWords (appendWords wordWords wordWords) wordWords) e) ↔ e.1.2 = e.2 :=
    fun e => by
      simp only [test, Cond.Holds, cZero, appendWords_castAdd, appendWords_natAdd]; rfl
  have hAll := chkZeroPair_realizes.bind (Realizes.branch cZero hEmpty hBody)
  have hprog : (fun d : ℕ × ℕ =>
      PFunctor.FreeM.bind (chkZeroPair d) fun a =>
        if test cZero (enc0 (d, a)) then greedyEmptyProg (d, a).1
        else
          PFunctor.FreeM.bind (greedyPrepSA (d, a).1) fun a_1 =>
            PFunctor.FreeM.bind (greedyBuildEnv buildG (((d, a), a_1).1.1, ((d, a), a_1).2))
              fun a_2 => greedyRunAndFinish queryP updateP (((d, a), a_1), a_2).2) =
      greedyBATLZProg buildG queryP updateP := by
    funext cn
    unfold chkZeroPair greedyEmptyProg greedyPrepSA greedyBuildEnv greedyRunAndFinish
      greedyBATLZProg
    simp only [PFunctor.FreeM.bind_eq_bind, pure_bind, enc0, encCN, hcZero, bind_assoc]
  rw [hprog] at hAll
  have hstChk : ∀ (cn : ℕ × ℕ) (s₀ : Memory.State),
      (Memory.spec 0).clientState s₀ (chkZeroPair cn) = s₀ := fun cn s₀ => by
    unfold chkZeroPair; rw [clientState_pure]
  have hresChk : ∀ (cn : ℕ × ℕ) (s₀ : Memory.State),
      (Memory.spec 0).clientResult s₀ (chkZeroPair cn) = 0 := fun cn s₀ => by
    unfold chkZeroPair; rw [clientResult_pure]
  have hstPrep : ∀ (cn : ℕ × ℕ) (s₀ : Memory.State),
      (Memory.spec 0).clientState s₀ (greedyPrepSA cn) =
        let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
        let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
        (Memory.spec 0).clientState s1 (buildSAProg ⟨3, cn.2, wp.L⟩) := fun cn s₀ => by
    unfold greedyPrepSA; rw [clientState_bind, clientState_bind, clientState_pure]
  have hresPrep : ∀ (cn : ℕ × ℕ) (s₀ : Memory.State),
      (Memory.spec 0).clientResult s₀ (greedyPrepSA cn) =
        let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
        let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
        (wp, (Memory.spec 0).clientResult s1 (buildSAProg ⟨3, cn.2, wp.L⟩)) := fun cn s₀ => by
    unfold greedyPrepSA; rw [clientResult_bind, clientResult_bind, clientResult_pure]
  have hstBuild : ∀ (cn : ℕ × ℕ) (pw : WMParams × SAWork) (s2 : Memory.State),
      (Memory.spec 0).clientState s2 (greedyBuildEnv buildG (cn, pw)) =
        let s3 := (Memory.spec 0).clientState s2
          (buildG (⟨pw.2.bSA, cn.2, pw.1.L, pw.1.h, pw.1.powH, pw.1.wordsB⟩, pw.1.powL))
        ⟨s3.mem, s3.frontier + cn.2 + (3 * cn.2 + 1)⟩ := fun cn pw s2 => by
    unfold greedyBuildEnv
    rw [clientState_bind, clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty, clientState_pure]
  have hresBuild : ∀ (cn : ℕ × ℕ) (pw : WMParams × SAWork) (s2 : Memory.State),
      (Memory.spec 0).clientResult s2 (greedyBuildEnv buildG (cn, pw)) =
        let gArgs : WMArgs × ℕ :=
          (⟨pw.2.bSA, cn.2, pw.1.L, pw.1.h, pw.1.powH, pw.1.wordsB⟩, pw.1.powL)
        let g := (Memory.spec 0).clientResult s2 (buildG gArgs)
        let s3 := (Memory.spec 0).clientState s2 (buildG gArgs)
        (⟨cn.1, cn.2, pw.1.L, 3, pw.2.bSA, pw.2.bISA, s3.frontier, s3.frontier + cn.2⟩, g) :=
    fun cn pw s2 => by
      unfold greedyBuildEnv
      rw [clientResult_bind, clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
        clientResult_bind, clientState_allocDirty, clientResult_allocDirty, clientResult_pure]
  refine hAll.consequence_work (fun w cn s₀ _ _ _ h => ?_) (fun _ cn s₀ _ _ _ _ => ?_)
  · rcases h with ⟨h0, h1, hbr⟩
    refine ⟨h0, ?_⟩
    simp only [hcZero, hstChk, hresChk]
    by_cases hn0 : cn.2 = 0
    · rw [ite_eq_left hn0]; exact ⟨h0, h1⟩
    · rw [ite_eq_right hn0] at hbr ⊢
      rcases hbr with ⟨h3, h3n1, hWP', hSA', hB', hLp', hOut'⟩
      refine ⟨⟨h3, hWP', hSA'⟩, ?_, ?_⟩
      · simp only [hstPrep, hresPrep]
        exact ⟨h1, h3, h3n1, hB'⟩
      · simp only [hstPrep, hresPrep, hstBuild, hresBuild]
        exact ⟨h0, h1, h3, hOut', hLp'⟩
  · dsimp only [greedyBATLZWork]
    simp only [hcZero, hstChk, hresChk]
    by_cases hn0 : cn.2 = 0
    · simp only [hn0, ↓reduceIte]; omega
    · rw [ite_eq_right hn0, ite_eq_right hn0]
      simp only [hstPrep, hresPrep, hresBuild]
      omega

/-! ## Semantic Branch Lemmas for `greedyBATLZProg` and `greedyBATLZWork` -/

/-- `greedyBATLZProg` on empty input (`cn.2 = 0`). -/
theorem greedyBATLZProg_of_zero {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) {cn : ℕ × ℕ} (h : cn.2 = 0) :
    greedyBATLZProg buildG queryP updateP cn =
      (Memory.allocDirty 1 >>= fun bOut =>
        Memory.write bOut 0 >>= fun _ => pure bOut) := by
  unfold greedyBATLZProg; simp only [h, ↓reduceIte]

/-- `greedyBATLZProg` on nonempty input (`cn.2 ≠ 0`). -/
theorem greedyBATLZProg_of_ne_zero {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ) {cn : ℕ × ℕ} (h : cn.2 ≠ 0) :
    greedyBATLZProg buildG queryP updateP cn =
      (computeWMParamsProg cn.2 >>= fun wp =>
        buildSAProg ⟨3, cn.2, wp.L⟩ >>= fun ws =>
        buildG (⟨ws.bSA, cn.2, wp.L, wp.h, wp.powH, wp.wordsB⟩, wp.powL) >>= fun g =>
        Memory.allocDirty cn.2 >>= fun bC =>
        Memory.allocDirty (3 * cn.2 + 1) >>= fun bOut =>
        let env : GreedyEnv := ⟨cn.1, cn.2, wp.L, 3, ws.bSA, ws.bISA, bC, bOut⟩
        greedyLoopProg queryP updateP env g >>= fun st' =>
        Memory.write bOut (3 * st'.outCnt) >>= fun _ => pure bOut) := by
  unfold greedyBATLZProg; simp only [h, ↓reduceIte]

/-- `greedyBATLZWork` on empty input (`cn.2 = 0`) equals `3`. -/
theorem greedyBATLZWork_of_zero {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (bWork : WMArgs × ℕ → ℕ) (qWork uWork : G → ℕ)
    {cn : ℕ × ℕ} (h : cn.2 = 0) (s₀ : Memory.State) :
    greedyBATLZWork buildG bWork qWork uWork cn s₀ = 3 := by
  unfold greedyBATLZWork; simp only [h, ↓reduceIte]

/-- `greedyBATLZWork` on nonempty input (`cn.2 ≠ 0`). -/
theorem greedyBATLZWork_of_ne_zero {G : Type}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (bWork : WMArgs × ℕ → ℕ) (qWork uWork : G → ℕ)
    {cn : ℕ × ℕ} (h : cn.2 ≠ 0) (s₀ : Memory.State) :
    greedyBATLZWork buildG bWork qWork uWork cn s₀ =
      let wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg cn.2)
      let s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg cn.2)
      let saArgs : SAArgs := ⟨3, cn.2, wp.L⟩
      let ws := (Memory.spec 0).clientResult s1 (buildSAProg saArgs)
      let s2 := (Memory.spec 0).clientState s1 (buildSAProg saArgs)
      let gArgs : WMArgs × ℕ := (⟨ws.bSA, cn.2, wp.L, wp.h, wp.powH, wp.wordsB⟩, wp.powL)
      let g := (Memory.spec 0).clientResult s2 (buildG gArgs)
      cn.2 + buildSAWork saArgs + bWork gArgs +
        4 * cn.2 * (max (qWork g) (uWork g) + 13) + 14 := by
  unfold greedyBATLZWork; simp only [h, ↓reduceIte]

end Papers.arxiv_2403_09893
