module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2410_00209.StaticYFast
public import Papers.arxiv_2410_00209.EpochBucket
public import Papers.arxiv_2410_00209.PersistentPredAux

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2410_00209.BucketSweepProof

/-!
# Linear-Space Partially Persistent Predecessor Structure

This module constructs `PersistentPred P`, a linear-space (`O(E) + ∑ pSpace` words) offline
partially persistent predecessor structure over a `w`-bit key universe `[0, 2 ^ w)` and
monotone `wT`-bit timestamps `[0, 2 ^ wT)`, answering persistent predecessor queries in
`O((log w) * (log log E) + log wT)` worst-case time. Exact correctness (`pred_build_spec`) is
proved in `Papers.arxiv_2410_00209.PersistentPredSpec`.

## Main definitions

* `Papers.arxiv_2410_00209.PersistentPredCore`: small-regime vs. zero-merge sweep key core.
* `Papers.arxiv_2410_00209.PersistentPred`: full persistent predecessor structure with payloads.
* `Papers.arxiv_2410_00209.PersistentPred.build`: offline construction from valid monotone events.
* `Papers.arxiv_2410_00209.PersistentPred.wordSpace`: explicit RAM word-space charge.
* `Papers.arxiv_2410_00209.PersistentPred.pred`: timed persistent predecessor query `(t, b)`.

## Main results

* `Papers.arxiv_2410_00209.PersistentPred.wordSpace_build_le`: strict linear `O(E) + ∑ pSpace`
  word space bound.
* `Papers.arxiv_2410_00209.PersistentPred.pred_time_le`: `O((log w) * (log log E) + log wT)`
  worst-case query time bound.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean
open BucketSweep
open PersistentPredAux

/-- Key-only persistent predecessor core: either a single bitmask `EpochBucket` (when
`events.length ≤ 4 * max w 4`) or the full zero-merge persistent X-fast + bucket index. -/
inductive PersistentPredCore where
  | small (wEff : ℕ) (bucket : EpochBucket)
  | large
      (wEff : ℕ)
      (wE : ℕ)
      (epochBuckets : Array EpochBucket)
      (epochHist : Array (StaticYFast ℕ))
      (prevHist : Array (StaticYFast (Option ℕ)))
      (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))

/-- Linear-space offline partially persistent predecessor structure carrying payloads `P`. -/
structure PersistentPred (P : Type) where
  /-- Static Y-fast trie mapping query timestamps to sweep step indices. -/
  timeToStep : StaticYFast ℕ
  /-- Key-only persistent predecessor core (small single-epoch or large bucket sweep). -/
  core : PersistentPredCore
  /-- Static dictionary mapping each key to its persistent payload history trie. -/
  payloadDict : StaticDict (StaticYFast (Option P))

namespace PersistentPred

/-- Query one level of the persistent X-fast trie at `(ℓ, pref, step)`. -/
@[expose] def queryXFast (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))
    (ℓ pref step : ℕ) : TimeM ℕ (Option XFastVal) := do
  if hℓ : ℓ < xFastLevels.size then
    match ← (xFastLevels[ℓ]'hℓ).lookup pref with
    | none => ⟨none, 1⟩
    | some trie =>
      match ← trie.pred step with
      | none => ⟨none, 1⟩
      | some (_, optVal) => ⟨optVal, 1⟩
  else
    ⟨none, 1⟩

/-- Query a persistent slot-indexed `StaticYFast` array at `(sid, step)`. -/
@[expose] def querySlotHist {V : Type} (arr : Array (StaticYFast V)) (sid step : ℕ) :
    TimeM ℕ (Option V) := do
  if hsid : sid < arr.size then
    match ← (arr[sid]'hsid).pred step with
    | none => ⟨none, 1⟩
    | some (_, v) => ⟨some v, 1⟩
  else
    ⟨none, 1⟩

/-- Find the `sid` of the rightmost live bucket with `sep ≤ b` at `step` via binary search
over the `wEff + 1` levels of the persistent X-fast trie. -/
@[expose] def xFastPredSlot (wEff : ℕ)
    (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))
    (prevHist : Array (StaticYFast (Option ℕ))) (step b : ℕ) : TimeM ℕ (Option ℕ) := do
  if b < 2 ^ wEff then
    let r ← lowerBoundTime
      (fun ℓ => do
        match ← queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step with
        | some _ => ⟨true, 1⟩
        | none => ⟨false, 1⟩)
      0 (wEff + 1)
    if r = 0 then
      ⟨none, 1⟩
    else
      let ℓ := r - 1
      let p := b / 2 ^ (wEff - ℓ)
      match ← queryXFast xFastLevels ℓ p step with
      | none => ⟨none, 1⟩
      | some (_, minSid, _, maxSid) =>
        if ℓ = wEff then
          ⟨some maxSid, 1⟩
        else
          let bit := (b / 2 ^ (wEff - (ℓ + 1))) % 2
          if bit = 1 then
            ⟨some maxSid, 1⟩
          else
            match ← querySlotHist prevHist minSid step with
            | some (some predSid) => ⟨some predSid, 1⟩
            | _ => ⟨none, 1⟩
  else
    match ← queryXFast xFastLevels 0 0 step with
    | some (_, _, _, maxSid) => ⟨some maxSid, 1⟩
    | none => ⟨none, 1⟩

/-- Key-only predecessor query at sweep step `step` for threshold `b`. -/
@[expose] def predKey (core : PersistentPredCore) (step b : ℕ) : TimeM ℕ (Option ℕ) :=
  match core with
  | .small _ bucket => bucket.pred step b
  | .large wEff _ ebs eh ph xf => do
    match ← xFastPredSlot wEff xf ph step b with
    | none => ⟨none, 1⟩
    | some sid =>
      match ← querySlotHist eh sid step with
      | none => ⟨none, 1⟩
      | some ebid =>
        if heb : ebid < ebs.size then
          match ← (ebs[ebid]'heb).pred step b with
          | some y => ⟨some y, 1⟩
          | none =>
            match ← querySlotHist ph sid step with
            | some (some prevSid) =>
              match ← querySlotHist eh prevSid step with
              | none => ⟨none, 1⟩
              | some ebidP =>
                if hebP : ebidP < ebs.size then (ebs[ebidP]'hebP).maxKey step else ⟨none, 1⟩
            | _ => ⟨none, 1⟩
        else
          ⟨none, 1⟩

/-- Timed persistent predecessor query at timestamp `t` for key threshold `b`, returning
`some (y, p)` where `y ≤ b` is the maximum active key at `t` with payload `p`. -/
@[expose] def pred {P : Type} (pp : PersistentPred P) (t b : ℕ) : TimeM ℕ (Option (ℕ × P)) := do
  let stepOpt ← pp.timeToStep.pred t
  let step := (stepOpt.map Prod.snd).getD 0
  if step = 0 then
    ⟨none, 1⟩
  else
    match ← predKey pp.core step b with
    | none => ⟨none, 1⟩
    | some y =>
      match ← pp.payloadDict.lookup y with
      | none => ⟨none, 1⟩
      | some trie =>
        match ← trie.pred step with
        | some (_, some p) => ⟨some (y, p), 1⟩
        | _ => ⟨none, 1⟩

/-- Offline construction of `PersistentPred P` from monotone valid sweep events. -/
@[expose] noncomputable def build {P : Type} (w wT : ℕ) (events : List (SweepEvent P)) :
    PersistentPred P :=
  let wEff := max w 4
  let wE := Nat.log 2 (events.length + 1) + 1
  let timeToStep := StaticYFast.build wT (buildTimeSteps events)
  let payloadEntries :=
    (buildPayloadLogs events).map fun e => (e.1, StaticYFast.build wE e.2.reverse)
  let payloadDict := StaticDict.build (2 ^ wEff) payloadEntries
  let core : PersistentPredCore :=
    if events.length ≤ 4 * wEff then
      .small wEff (EpochBucket.build (buildSmallEpochLog events))
    else
      let st := runSweep wEff events
      let ebs := (st.epochs.map EpochBucket.build).toArray
      let eh := ((List.range st.nextSid).map fun sid =>
        StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
      let ph := ((List.range st.nextSid).map fun sid =>
        StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
      let xf := (st.xFastLogs.map fun lvl =>
        StaticDict.build (2 ^ wEff)
          (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
      .large wEff wE ebs eh ph xf
  { timeToStep, core, payloadDict }

/-- Word-space charge of `PersistentPredCore`. -/
@[expose] def coreWordSpace : PersistentPredCore → ℕ
  | .small _ bucket => 1 + bucket.wordSpace
  | .large _ _ ebs eh ph xf =>
    2 + ebs.foldl (fun acc eb => acc + eb.wordSpace) 0 +
      eh.foldl (fun acc t => acc + t.wordSpace (fun _ => 1)) 0 +
      ph.foldl (fun acc t => acc + t.wordSpace (fun _ => 2)) 0 +
      xf.foldl (fun acc d => acc + d.wordSpace (StaticYFast.wordSpace fun _ => 5)) 0

/-- Total RAM word-space charge of `PersistentPred P`, given payload word-space `pSpace`. -/
@[expose] def wordSpace {P : Type} (pSpace : P → ℕ) (pp : PersistentPred P) : ℕ :=
  pp.timeToStep.wordSpace (fun _ => 1) +
    pp.payloadDict.wordSpace (StaticYFast.wordSpace fun o => o.elim 1 (fun p => 1 + pSpace p)) +
    coreWordSpace pp.core

/-! ## Public Semantic API Lemmas -/

theorem querySlotHist_ret {V : Type} (arr : Array (StaticYFast V)) (sid step : ℕ)
    (hsid : sid < arr.size) :
    (querySlotHist arr sid step).ret = ((arr[sid]'hsid).pred step).ret.map Prod.snd := by
  unfold querySlotHist
  simp only [hsid, ↓reduceDIte, TimeM.ret_bind]
  cases ((arr[sid]'hsid).pred step).ret <;> rfl

theorem queryXFast_ret_of_lt
    (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))
    {ℓ : ℕ} (hℓ : ℓ < xFastLevels.size) (pref step : ℕ) :
    (queryXFast xFastLevels ℓ pref step).ret =
      match ((xFastLevels[ℓ]'hℓ).lookup pref).ret with
      | none => none
      | some trie =>
        match (trie.pred step).ret with
        | none => none
        | some (_, optVal) => optVal := by
  unfold queryXFast
  simp only [hℓ, ↓reduceDIte, TimeM.ret_bind]
  cases ((xFastLevels[ℓ]'hℓ).lookup pref).ret with
  | none => rfl
  | some trie =>
    simp only [TimeM.ret_bind]
    cases (trie.pred step).ret <;> rfl

theorem xFastPredSlot_ret_of_lt {wEff : ℕ}
    (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))
    (prevHist : Array (StaticYFast (Option ℕ))) (step b : ℕ) (hb : b < 2 ^ wEff) :
    (xFastPredSlot wEff xFastLevels prevHist step b).ret =
      let r := lowerBound
        (fun ℓ => (queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step).ret.isSome) 0 (wEff + 1)
      if r = 0 then none
      else
        let ℓ := r - 1
        let p := b / 2 ^ (wEff - ℓ)
        match (queryXFast xFastLevels ℓ p step).ret with
        | none => none
        | some (_, minSid, _, maxSid) =>
          if ℓ = wEff then some maxSid
          else if (b / 2 ^ (wEff - (ℓ + 1))) % 2 = 1 then some maxSid
          else
            match (querySlotHist prevHist minSid step).ret with
            | some (some predSid) => some predSid
            | _ => none := by
  unfold xFastPredSlot
  simp only [hb, ↓reduceIte, TimeM.ret_bind, lowerBoundTime_ret]
  have hf : (fun m => (match (queryXFast xFastLevels m (b / 2 ^ (wEff - m)) step).ret with
      | some _ => ({ ret := true, time := 1 } : TimeM ℕ Bool)
      | none => ⟨false, 1⟩).ret) =
      (fun ℓ => (queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step).ret.isSome) := by
    funext ℓ
    cases (queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step).ret <;> rfl
  rw [hf]
  set r := lowerBound
    (fun ℓ => (queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step).ret.isSome) 0 (wEff + 1)
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp only [hr0, ↓reduceIte, TimeM.ret_bind]
    cases (queryXFast xFastLevels (r - 1) (b / 2 ^ (wEff - (r - 1))) step).ret with
    | none => rfl
    | some v =>
      rcases v with ⟨_, minSid, _, maxSid⟩
      by_cases hℓw : r - 1 = wEff
      · simp [hℓw]
      · simp only [hℓw, ↓reduceIte]
        by_cases hbit : (b / 2 ^ (wEff - (r - 1 + 1))) % 2 = 1
        · simp [hbit]
        · simp only [hbit, ↓reduceIte, TimeM.ret_bind]
          cases (querySlotHist prevHist minSid step).ret with
          | none => rfl
          | some o => cases o <;> rfl

theorem xFastPredSlot_ret_of_ge {wEff : ℕ}
    (xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal))))
    (prevHist : Array (StaticYFast (Option ℕ))) (step b : ℕ) (hb : 2 ^ wEff ≤ b) :
    (xFastPredSlot wEff xFastLevels prevHist step b).ret =
      match (queryXFast xFastLevels 0 0 step).ret with
      | some (_, _, _, maxSid) => some maxSid
      | none => none := by
  unfold xFastPredSlot
  simp only [Nat.not_lt.mpr hb, ↓reduceIte, TimeM.ret_bind]
  cases (queryXFast xFastLevels 0 0 step).ret <;> rfl

@[simp] theorem predKey_small (wEff : ℕ) (bucket : EpochBucket) (step b : ℕ) :
    predKey (.small wEff bucket) step b = bucket.pred step b := rfl

theorem predKey_large_ret_of_slot {wEff wE : ℕ} {ebs : Array EpochBucket}
    {eh : Array (StaticYFast ℕ)} {ph : Array (StaticYFast (Option ℕ))}
    {xf : Array (StaticDict (StaticYFast (Option XFastVal)))}
    {step b sid ebid : ℕ}
    (hslot : (xFastPredSlot wEff xf ph step b).ret = some sid)
    (heh : (querySlotHist eh sid step).ret = some ebid) (heb : ebid < ebs.size) :
    (predKey (.large wEff wE ebs eh ph xf) step b).ret =
      match ((ebs[ebid]'heb).pred step b).ret with
      | some y => some y
      | none =>
        match (querySlotHist ph sid step).ret with
        | some (some prevSid) =>
          match (querySlotHist eh prevSid step).ret with
          | none => none
          | some ebidP =>
            if hebP : ebidP < ebs.size then ((ebs[ebidP]'hebP).maxKey step).ret else none
        | _ => none := by
  unfold predKey
  simp only [TimeM.ret_bind, hslot, heh, heb, ↓reduceDIte]
  cases ((ebs[ebid]'heb).pred step b).ret with
  | some y => rfl
  | none =>
    simp only [TimeM.ret_bind]
    cases (querySlotHist ph sid step).ret with
    | none => rfl
    | some o =>
      cases o with
      | none => rfl
      | some prevSid =>
        simp only [TimeM.ret_bind]
        cases (querySlotHist eh prevSid step).ret with
        | none => rfl
        | some ebidP =>
          dsimp only
          split_ifs <;> rfl

@[simp] theorem build_timeToStep {P : Type} (w wT : ℕ) (events : List (SweepEvent P)) :
    (build w wT events).timeToStep = StaticYFast.build wT (buildTimeSteps events) := rfl

@[simp] theorem build_payloadDict {P : Type} (w wT : ℕ) (events : List (SweepEvent P)) :
    (build w wT events).payloadDict =
      StaticDict.build (2 ^ max w 4)
        ((buildPayloadLogs events).map fun e =>
          (e.1, StaticYFast.build (Nat.log 2 (events.length + 1) + 1) e.2.reverse)) := rfl

theorem build_core_of_le {P : Type} {w wT : ℕ} {events : List (SweepEvent P)}
    (hsmall : events.length ≤ 4 * max w 4) :
    (build w wT events).core =
      .small (max w 4) (EpochBucket.build (buildSmallEpochLog events)) := by
  unfold build
  simp [hsmall]

theorem build_core_of_gt {P : Type} {w wT : ℕ} {events : List (SweepEvent P)}
    (hlarge : 4 * max w 4 < events.length) :
    (build w wT events).core =
      let wEff := max w 4
      let wE := Nat.log 2 (events.length + 1) + 1
      let st := runSweep wEff events
      .large wEff wE (st.epochs.map EpochBucket.build).toArray
        ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
        ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
        (st.xFastLogs.map fun lvl =>
          StaticDict.build (2 ^ wEff)
            (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray := by
  unfold build
  simp [Nat.not_le.mpr hlarge]

theorem pred_ret_eq {P : Type} (pp : PersistentPred P) (t b : ℕ) :
    (pp.pred t b).ret =
      let step := ((pp.timeToStep.pred t).ret.map Prod.snd).getD 0
      if step = 0 then none
      else
        match (predKey pp.core step b).ret with
        | none => none
        | some y =>
          match (pp.payloadDict.lookup y).ret with
          | none => none
          | some trie =>
            match (trie.pred step).ret with
            | some (_, some p) => some (y, p)
            | _ => none := by
  unfold pred
  simp only [TimeM.ret_bind]
  set step := ((pp.timeToStep.pred t).ret.map Prod.snd).getD 0
  by_cases h0 : step = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, TimeM.ret_bind]
    cases (predKey pp.core step b).ret with
    | none => rfl
    | some y =>
      simp only [TimeM.ret_bind]
      cases (pp.payloadDict.lookup y).ret with
      | none => rfl
      | some trie =>
        simp only [TimeM.ret_bind]
        cases (trie.pred step).ret with
        | none => rfl
        | some kv => rcases kv with ⟨_, o⟩; cases o <;> rfl

/-! ## Structural & Space Helpers -/

theorem validEvents_wEff {P : Type} {w : ℕ} {events : List (SweepEvent P)}
    (hvalid : ValidEvents w events) : ValidEvents (max w 4) events :=
  ⟨fun e he => lt_of_lt_of_le (hvalid.1 e he) (Nat.pow_le_pow_right (by omega) (le_max_left w 4)),
   hvalid.2⟩

private theorem xFastLogs_nonempty_prefix {P : Type} (w : ℕ) (events : List (SweepEvent P)) :
    ∀ m, ∀ lvl ∈ (runSweepPrefix w events m).xFastLogs, ∀ p ∈ lvl, p.2 ≠ [] := by
  intro m
  induction m with
  | zero =>
    intro lvl hlvl p hp
    simp only [runSweepPrefix, initState, List.mem_map, List.mem_range] at hlvl
    obtain ⟨_, _, rfl⟩ := hlvl
    simp only [List.mem_singleton] at hp; subst hp; simp
  | succ m ih =>
    have hpush_ne : ∀ (s u : ℕ) (live : List LiveSlot)
        (logs : List (List (ℕ × List (ℕ × Option XFastVal)))),
        (∀ lvl ∈ logs, ∀ p ∈ lvl, p.2 ≠ []) →
        ∀ lvl ∈ pushXFast w s u live logs, ∀ p ∈ lvl, p.2 ≠ [] := by
      intro s u live logs hlogs lvl hlvl p hp
      simp only [pushXFast, List.mem_map, List.mem_range] at hlvl
      obtain ⟨ℓ, _, rfl⟩ := hlvl
      rcases mem_assocPush_cases hp with ⟨_, h2⟩ | hmem
      · rw [h2]; simp
      · have hgetD_ne : ∀ q ∈ logs.getD ℓ [], q.2 ≠ [] := by
          intro q hq
          rw [List.getD_eq_getElem?_getD] at hq
          cases hopt : logs[ℓ]? with
          | none => rw [hopt] at hq; simp at hq
          | some l0 =>
            rw [hopt] at hq
            exact hlogs l0 (List.mem_of_getElem? hopt) q hq
        exact hgetD_ne p hmem
    simp only [runSweepPrefix]
    cases events[m]? with
    | none => exact ih
    | some ev =>
      unfold stepSweep
      dsimp only
      set live_m := (runSweepPrefix w events m).live
      cases live_m[findSlotIdx live_m ev.key]? with
      | none => exact ih
      | some sl =>
        dsimp only
        split_ifs
        · exact hpush_ne _ _ _ _ ih
        · exact hpush_ne _ _ _ _ ih
        · exact ih
        · exact ih

private theorem length_le_assocTotalLen {α : Type} {l : List (ℕ × List (ℕ × α))}
    (hne : ∀ p ∈ l, p.2 ≠ []) : l.length ≤ assocTotalLen l := by
  induction l with
  | nil => simp [assocTotalLen]
  | cons hd rest ih =>
    have h1 : 1 ≤ hd.2.length := List.length_pos_of_ne_nil (hne hd List.mem_cons_self)
    have h2 := ih (fun p hp => hne p (List.mem_cons_of_mem _ hp))
    simp only [List.length_cons, assocTotalLen, List.map_cons, List.sum_cons] at h2 ⊢
    omega

private theorem sum_assocGet_range_le {α : Type} {l : List (ℕ × List (ℕ × α))}
    (hnd : (l.map Prod.fst).Nodup) (N : ℕ) :
    ((List.range N).map fun sid => (assocGet sid l).length).sum ≤ assocTotalLen l := by
  induction l with
  | nil => simp [assocGet, assocTotalLen]
  | cons hd rest ih =>
    rcases hd with ⟨a, h⟩
    rw [List.map_cons, List.nodup_cons] at hnd
    have hsplit : ∀ k, ((List.range k).map fun sid => (assocGet sid ((a, h) :: rest)).length).sum ≤
        h.length + ((List.range k).map fun sid => (assocGet sid rest).length).sum := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        by_cases hka : a = k
        · subst hka
          have hlt_eq : ((List.range a).map fun sid =>
              (assocGet sid ((a, h) :: rest)).length) =
              (List.range a).map fun sid => (assocGet sid rest).length := by
            refine List.map_congr_left fun sid hsid => ?_
            rw [List.mem_range] at hsid
            simp [assocGet, show a ≠ sid by omega]
          rw [hlt_eq]
          have hget_a : assocGet a ((a, h) :: rest) = h := by simp [assocGet]
          rw [hget_a]; omega
        · have hget_k : assocGet k ((a, h) :: rest) = assocGet k rest := by simp [assocGet, hka]
          rw [hget_k]; omega
    have h1 := hsplit N
    have h2 := ih hnd.2
    unfold assocTotalLen at h2 ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem map_sum_le_map_sum {α : Type} {l : List α} {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_sum_add_const {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => f x + c).sum = (l.map f).sum + c * l.length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

private theorem list_sum_const_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_add {α : Type} (l : List α) (f g : α → ℕ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]; omega

/-! ## Strict Linear Word-Space Bound (`O(E) + ∑ pSpace`) -/

/-- Strict linear RAM word-space bound for `PersistentPred.build`:
for `1 ≤ w`, `1 ≤ wT`, and valid sweep events `events`,
`wordSpace pSpace (build w wT events) ≤ 210 * events.length + 65 + ∑ eventPayloadSpace pSpace`. -/
theorem wordSpace_build_le {P : Type} (pSpace : P → ℕ) {w wT : ℕ}
    (_hw : 1 ≤ w) (hwT : 1 ≤ wT) {events : List (SweepEvent P)} (hvalid : ValidEvents w events) :
    (build w wT events).wordSpace pSpace ≤
      210 * events.length + 65 + (events.map (eventPayloadSpace pSpace)).sum := by
  set E := events.length
  set wEff := max w 4
  have hwEff : 4 ≤ wEff := le_max_right w 4
  set wE := Nat.log 2 (E + 1) + 1
  have hwE : 1 ≤ wE := by omega
  have hvalidEff : ValidEvents wEff events := validEvents_wEff hvalid
  unfold build wordSpace
  dsimp only
  -- 1. `timeToStep` space: `≤ 27 * E + 1`
  have hts_le : (StaticYFast.build wT (buildTimeSteps events)).wordSpace (fun _ => 1) ≤
      27 * E + 1 := by
    have h1 := StaticYFast.wordSpace_build_le (fun _ : ℕ => 1) hwT (buildTimeSteps events)
    have hlen := buildTimeSteps_len_le events
    have hsum1 : ((buildTimeSteps events).map fun _ => (1 : ℕ)).sum =
        (buildTimeSteps events).length := by simp
    omega
  -- 2. `payloadDict` space: `≤ 36 * E + 3 + ∑ pSpace`
  have hpd_le :
      (StaticDict.build (2 ^ wEff)
          ((buildPayloadLogs events).map fun e =>
            (e.1, StaticYFast.build wE e.2.reverse))).wordSpace
        (StaticYFast.wordSpace fun o => o.elim 1 (fun p => 1 + pSpace p)) ≤
      36 * E + 3 + (events.map (eventPayloadSpace pSpace)).sum := by
    obtain ⟨hnd, htot, hlen, hps, _, _⟩ := buildPayloadLogs_spec hvalidEff.1 pSpace
    set entries := (buildPayloadLogs events).map fun e => (e.1, StaticYFast.build wE e.2.reverse)
    have hnd_ent : (entries.map Prod.fst).Nodup := by
      simpa [entries, Function.comp_def] using hnd
    have hsd := StaticDict.wordSpace_build_le
      (StaticYFast.wordSpace fun o : Option P => o.elim 1 (fun p => 1 + pSpace p))
      (U := 2 ^ wEff) hnd_ent
    have hent_len : entries.length = (buildPayloadLogs events).length := by simp [entries]
    have hsum_v :
        (entries.map fun e =>
          StaticYFast.wordSpace (fun o => o.elim 1 (fun p => 1 + pSpace p)) e.2).sum ≤
        28 * E + (events.map (eventPayloadSpace pSpace)).sum := by
      have hmap : (entries.map fun e =>
            StaticYFast.wordSpace (fun o => o.elim 1 (fun p => 1 + pSpace p)) e.2) =
          (buildPayloadLogs events).map fun e =>
            StaticYFast.wordSpace (fun o => o.elim 1 (fun p => 1 + pSpace p))
              (StaticYFast.build wE e.2.reverse) := by
        simp [entries, Function.comp_def]
      rw [hmap]
      have hterm : ∀ e ∈ buildPayloadLogs events,
          StaticYFast.wordSpace (fun o => o.elim 1 (fun p => 1 + pSpace p))
              (StaticYFast.build wE e.2.reverse) ≤
            (27 * e.2.length + (e.2.map fun q => q.2.elim 0 pSpace).sum) + 1 := by
        intro e _
        have hyf := StaticYFast.wordSpace_build_le
          (fun o : Option P => o.elim 1 (fun p => 1 + pSpace p)) hwE e.2.reverse
        have hrev_sum :
            (e.2.reverse.map fun p => p.2.elim 1 (fun x => 1 + pSpace x)).sum =
              e.2.length + (e.2.map fun p => p.2.elim 0 pSpace).sum := by
          rw [List.map_reverse, List.sum_reverse]
          have h1 : ∀ l : List (ℕ × Option P),
              (l.map fun p => p.2.elim 1 (fun x => 1 + pSpace x)).sum =
                l.length + (l.map fun p => p.2.elim 0 pSpace).sum := by
            intro l; induction l with
            | nil => simp
            | cons a rest ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
              cases a.2 <;> simp <;> omega
          exact h1 e.2
        simp only [List.length_reverse] at hyf
        omega
      calc _ ≤ ((buildPayloadLogs events).map fun e =>
              (27 * e.2.length + (e.2.map fun q => q.2.elim 0 pSpace).sum) + 1).sum :=
            map_sum_le_map_sum hterm
        _ = 27 * assocTotalLen (buildPayloadLogs events) +
            ((buildPayloadLogs events).map fun e =>
              (e.2.map fun q => q.2.elim 0 pSpace).sum).sum +
            1 * (buildPayloadLogs events).length := by
            rw [list_sum_add_const, list_sum_add, list_sum_const_mul]; rfl
        _ ≤ 28 * E + (events.map (eventPayloadSpace pSpace)).sum := by omega
    omega
  -- 3. `coreWordSpace` bound: `≤ 147 * E + 61`
  have hcore_le : coreWordSpace
      (if E ≤ 4 * wEff then
        .small wEff (EpochBucket.build (buildSmallEpochLog events))
      else
        let st := runSweep wEff events
        let ebs := (st.epochs.map EpochBucket.build).toArray
        let eh := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
        let ph := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
        let xf := (st.xFastLogs.map fun lvl =>
          StaticDict.build (2 ^ wEff)
            (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
        .large wEff wE ebs eh ph xf) ≤ 147 * E + 61 := by
    split_ifs with hsmall
    · simp only [coreWordSpace, EpochBucket.wordSpace_build_eq]
      obtain ⟨_, hklen, hslen, _, _, _⟩ := buildSmallEpochLog_spec events
      omega
    · have h4w_lt : 4 * wEff < E := by omega
      set st := runSweep wEff events
      have inv : SweepInv wEff events E st := runSweep_inv hwEff hvalidEff
      have h2wS : 2 * wEff * st.numStruct ≤ E := by have := inv.pot_struct; omega
      have hwR : wEff * st.numRefresh ≤ E := by have := inv.pot_refresh; omega
      have hS_le : st.numStruct ≤ E := by nlinarith
      have hR_le : st.numRefresh ≤ E := by nlinarith
      simp only [coreWordSpace]
      have hebs_le : (st.epochs.map EpochBucket.build).toArray.foldl
          (fun acc eb => acc + eb.wordSpace) 0 ≤ 25 * E := by
        rw [array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, List.map_map]
        have hterm : ∀ el ∈ st.epochs, (EpochBucket.build el).wordSpace ≤ 11 * wEff := fun el hel =>
          EpochBucket.wordSpace_build_le (inv.all_epochs_valid el hel).2.1
            (inv.all_epochs_valid el hel).2.2.1
        have hsum := map_sum_le_map_sum (f := fun el => (EpochBucket.build el).wordSpace)
          (g := fun _ => 11 * wEff) hterm
        simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul] at hsum ⊢
        have hep := inv.epochs_le
        have hmul : st.epochs.length * (11 * wEff) ≤
            (1 + 2 * st.numStruct + st.numRefresh) * (11 * wEff) :=
          Nat.mul_le_mul_right (11 * wEff) hep
        nlinarith
      have heh_le : ((List.range st.nextSid).map fun sid =>
            StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray.foldl
          (fun acc t => acc + t.wordSpace (fun _ => 1)) 0 ≤ 28 * E + 28 := by
        rw [array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, List.map_map]
        have hterm : ∀ sid ∈ List.range st.nextSid,
            (StaticYFast.build wE (assocGet sid st.epochHist).reverse).wordSpace (fun _ => 1) ≤
              27 * (assocGet sid st.epochHist).length + 1 := by
          intro sid _
          have hyf := StaticYFast.wordSpace_build_le (fun _ : ℕ => 1) hwE
            (assocGet sid st.epochHist).reverse
          simp only [List.length_reverse, List.map_const', List.sum_replicate, smul_eq_mul,
            mul_one] at hyf
          omega
        calc _ ≤ ((List.range st.nextSid).map fun sid =>
                27 * (assocGet sid st.epochHist).length + 1).sum := map_sum_le_map_sum hterm
          _ = 27 * ((List.range st.nextSid).map fun sid => (assocGet sid st.epochHist).length).sum +
              1 * st.nextSid := by
              rw [list_sum_add_const, list_sum_const_mul, List.length_range]
          _ ≤ 27 * assocTotalLen st.epochHist + st.nextSid := by
              have := sum_assocGet_range_le inv.hist_nodup_e st.nextSid; omega
          _ ≤ 28 * E + 28 := by
              have h1 := inv.epochHist_tot; have h2 := inv.nextSid_le; nlinarith
      have hph_le : ((List.range st.nextSid).map fun sid =>
            StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray.foldl
          (fun acc t => acc + t.wordSpace (fun _ => 2)) 0 ≤ 29 * E + 29 := by
        rw [array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, List.map_map]
        have hterm : ∀ sid ∈ List.range st.nextSid,
            (StaticYFast.build wE (assocGet sid st.prevHist).reverse).wordSpace (fun _ => 2) ≤
              28 * (assocGet sid st.prevHist).length + 1 := by
          intro sid _
          have hyf := StaticYFast.wordSpace_build_le (fun _ : Option ℕ => 2) hwE
            (assocGet sid st.prevHist).reverse
          simp only [List.length_reverse, List.map_const', List.sum_replicate, smul_eq_mul] at hyf
          omega
        calc _ ≤ ((List.range st.nextSid).map fun sid =>
                28 * (assocGet sid st.prevHist).length + 1).sum := map_sum_le_map_sum hterm
          _ = 28 * ((List.range st.nextSid).map fun sid => (assocGet sid st.prevHist).length).sum +
              1 * st.nextSid := by
              rw [list_sum_add_const, list_sum_const_mul, List.length_range]
          _ ≤ 28 * assocTotalLen st.prevHist + st.nextSid := by
              have := sum_assocGet_range_le inv.hist_nodup_p st.nextSid; omega
          _ ≤ 29 * E + 29 := by
              have h1 := inv.prevHist_tot; have h2 := inv.nextSid_le; nlinarith
      have hxf_le : (st.xFastLogs.map fun lvl =>
            StaticDict.build (2 ^ wEff)
              (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray.foldl
          (fun acc d => acc + d.wordSpace (StaticYFast.wordSpace fun _ => 5)) 0 ≤ 62 * E := by
        rw [array_foldl_add_eq_sum, Nat.zero_add, List.toList_toArray, List.map_map]
        have hne_all := xFastLogs_nonempty_prefix wEff events E
        have hterm : ∀ lvl ∈ st.xFastLogs,
            (StaticDict.build (2 ^ wEff)
              (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).wordSpace
                (StaticYFast.wordSpace fun _ => 5) ≤ 43 + 40 * st.numStruct := by
          intro lvl hlvl
          obtain ⟨ℓ, hℓ_lt, hget_ℓ⟩ := List.getElem_of_mem hlvl
          have hℓ : ℓ ≤ wEff := by have := inv.xFast_len; omega
          have hnd_lvl : (lvl.map Prod.fst).Nodup := by
            rw [← hget_ℓ]; exact (inv.xFast_valid ℓ hℓ).1
          have htot_lvl : assocTotalLen lvl ≤ 1 + st.numStruct := by
            rw [← hget_ℓ]; exact inv.xFast_tot ℓ hℓ
          have hlen_lvl : lvl.length ≤ assocTotalLen lvl :=
            length_le_assocTotalLen (hne_all lvl hlvl)
          set entries := lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse)
          have hnd_ent : (entries.map Prod.fst).Nodup := by
            simpa [entries, Function.comp_def] using hnd_lvl
          have hsd := StaticDict.wordSpace_build_le
            (StaticYFast.wordSpace fun _ : Option XFastVal => 5) (U := 2 ^ wEff) hnd_ent
          have hsum_e :
              (entries.map fun e => StaticYFast.wordSpace (fun _ => 5) e.2).sum ≤
                31 * assocTotalLen lvl + lvl.length := by
            have hmap : (entries.map fun e => StaticYFast.wordSpace (fun _ => 5) e.2) =
                lvl.map fun p => StaticYFast.wordSpace (fun _ => 5)
                  (StaticYFast.build wE p.2.reverse) := by simp [entries, Function.comp_def]
            rw [hmap]
            have ht : ∀ p ∈ lvl, StaticYFast.wordSpace (fun _ => 5)
                (StaticYFast.build wE p.2.reverse) ≤ 31 * p.2.length + 1 := by
              intro p _
              have hyf := StaticYFast.wordSpace_build_le (fun _ : Option XFastVal => 5) hwE
                p.2.reverse
              simp only [List.length_reverse, List.map_const', List.sum_replicate,
                smul_eq_mul] at hyf
              omega
            calc _ ≤ (lvl.map fun p => 31 * p.2.length + 1).sum := map_sum_le_map_sum ht
              _ = 31 * assocTotalLen lvl + 1 * lvl.length := by
                  rw [list_sum_add_const, list_sum_const_mul]; rfl
              _ = 31 * assocTotalLen lvl + lvl.length := by omega
          have hent_len : entries.length = lvl.length := by simp [entries]
          omega
        have hsum := map_sum_le_map_sum hterm
        simp only [Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul,
          inv.xFast_len] at hsum ⊢
        nlinarith
      omega
  have htot_le := Nat.add_le_add (Nat.add_le_add hts_le hpd_le) hcore_le
  exact le_trans htot_le (by omega)

/-! ## Worst-Case Query Time Bound (`O((log w) * (log log E) + log wT)`) -/

private theorem log_wEff_le {w : ℕ} (hw : 1 ≤ w) :
    Nat.log 2 (max w 4) ≤ Nat.log 2 (w + 1) + 2 := by
  calc Nat.log 2 (max w 4) ≤ Nat.log 2 (4 * (w + 1)) := Nat.log_mono_right (by omega)
    _ = Nat.log 2 ((w + 1) * 2 * 2) := by ring_nf
    _ = Nat.log 2 (w + 1) + 2 := by
      rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega)]

private theorem log_wEff_succ_le {w : ℕ} (hw : 1 ≤ w) :
    Nat.log 2 (max w 4 + 1) ≤ Nat.log 2 (w + 1) + 3 := by
  calc Nat.log 2 (max w 4 + 1) ≤ Nat.log 2 (8 * (w + 1)) := Nat.log_mono_right (by omega)
    _ = Nat.log 2 ((w + 1) * 2 * 2 * 2) := by ring_nf
    _ = Nat.log 2 (w + 1) + 3 := by
      rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega),
        Nat.log_mul_base (by omega) (by omega)]

private theorem queryXFast_time_le {wE : ℕ}
    {xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal)))}
    (htries : ∀ d ∈ xFastLevels.toList, ∀ pref t, (d.lookup pref).ret = some t →
      ∀ step, (t.pred step).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (ℓ pref step : ℕ) :
    (queryXFast xFastLevels ℓ pref step).time ≤ 5 * Nat.log 2 (wE + 1) + 18 := by
  unfold queryXFast
  split_ifs with hℓ
  · simp only [TimeM.time_bind]
    have hlu := StaticDict.lookup_time_le (xFastLevels[ℓ]'hℓ) pref
    cases hres : ((xFastLevels[ℓ]'hℓ).lookup pref).ret with
    | none => change _ + 1 ≤ _; omega
    | some trie =>
      dsimp only
      simp only [TimeM.time_bind]
      have hp := htries (xFastLevels[ℓ]'hℓ) (Array.getElem_mem_toList hℓ) pref trie hres step
      cases (trie.pred step).ret with
      | none => change _ + (_ + 1) ≤ _; omega
      | some p => change _ + (_ + 1) ≤ _; omega
  · exact Nat.le_add_left 1 _

private theorem querySlotHist_time_le {V : Type} {wE : ℕ}
    {arr : Array (StaticYFast V)}
    (htries : ∀ t ∈ arr.toList, ∀ step, (t.pred step).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (sid step : ℕ) :
    (querySlotHist arr sid step).time ≤ 5 * Nat.log 2 (wE + 1) + 14 := by
  unfold querySlotHist
  split_ifs with hsid
  · simp only [TimeM.time_bind]
    have hp := htries (arr[sid]'hsid) (Array.getElem_mem_toList hsid) step
    cases (arr[sid]'hsid |>.pred step).ret with
    | none => change _ + 1 ≤ _; omega
    | some p => change _ + 1 ≤ _; omega
  · exact Nat.le_add_left 1 _

private theorem xFastPredSlot_time_le {wEff wE : ℕ}
    {xFastLevels : Array (StaticDict (StaticYFast (Option XFastVal)))}
    {prevHist : Array (StaticYFast (Option ℕ))}
    (hxf : ∀ d ∈ xFastLevels.toList, ∀ pref t, (d.lookup pref).ret = some t →
      ∀ step, (t.pred step).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (hph : ∀ t ∈ prevHist.toList, ∀ step, (t.pred step).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (step b : ℕ) :
    (xFastPredSlot wEff xFastLevels prevHist step b).time ≤
      (Nat.log 2 (wEff + 1) + 3) * (5 * Nat.log 2 (wE + 1) + 19) + 1 := by
  unfold xFastPredSlot
  set c := 5 * Nat.log 2 (wE + 1) + 19
  have hc_ge : 19 ≤ c := by omega
  have hqx : ∀ ℓ pref, (queryXFast xFastLevels ℓ pref step).time + 1 ≤ c := fun ℓ pref => by
    have := queryXFast_time_le hxf ℓ pref step; omega
  have hqp : ∀ sid, (querySlotHist prevHist sid step).time ≤ c := fun sid => by
    have := querySlotHist_time_le hph sid step; omega
  by_cases hlt : b < 2 ^ wEff
  · simp only [hlt, ↓reduceIte, TimeM.time_bind]
    set lb := lowerBoundTime
      (fun ℓ => do
        match ← queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step with
        | some _ => ⟨true, 1⟩
        | none => ⟨false, 1⟩)
      0 (wEff + 1)
    have hlb : lb.time ≤ c * (Nat.log 2 (wEff + 1) + 1) := by
      have h1 := lowerBoundTime_time_le
        (fun ℓ => do
          match ← queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step with
          | some _ => ⟨true, 1⟩
          | none => ⟨false, 1⟩)
        (lo := 0) (hi := wEff + 1) (c := c) (fun ℓ _ _ => by
          simp only [TimeM.time_bind]
          have := hqx ℓ (b / 2 ^ (wEff - ℓ))
          cases (queryXFast xFastLevels ℓ (b / 2 ^ (wEff - ℓ)) step).ret <;>
            (change _ + 1 ≤ _; omega))
      simpa only [Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero] using h1
    by_cases hr0 : lb.ret = 0
    · simp only [hr0, ↓reduceIte]
      change lb.time + 1 ≤ _; nlinarith
    · simp only [hr0, ↓reduceIte, TimeM.time_bind]
      set ℓ := lb.ret - 1
      set p := b / 2 ^ (wEff - ℓ)
      have hq1 := hqx ℓ p
      cases (queryXFast xFastLevels ℓ p step).ret with
      | none => change lb.time + (_ + 1) ≤ _; nlinarith
      | some v =>
        dsimp only
        by_cases hℓeq : ℓ = wEff
        · have hq1' := hqx wEff p
          simp only [hℓeq, ↓reduceIte]; change lb.time + (_ + 1) ≤ _; nlinarith
        · simp only [hℓeq, ↓reduceIte]
          by_cases hbit : (b / 2 ^ (wEff - (ℓ + 1))) % 2 = 1
          · simp only [hbit, ↓reduceIte]; change lb.time + (_ + 1) ≤ _; nlinarith
          · simp only [hbit, ↓reduceIte, TimeM.time_bind]
            have hp := hqp v.2.1
            cases (querySlotHist prevHist v.2.1 step).ret with
            | none => change lb.time + (_ + (_ + 1)) ≤ _; nlinarith
            | some o =>
              cases o <;> (change lb.time + (_ + (_ + 1)) ≤ _; nlinarith)
  · simp only [hlt, ↓reduceIte, TimeM.time_bind]
    have hq0 := hqx 0 0
    cases (queryXFast xFastLevels 0 0 step).ret <;> (change _ + 1 ≤ _; nlinarith)

private theorem dict_lookup_mem_time_le {V : Type} {U wE : ℕ} (hwE : 1 ≤ wE)
    {raw : List (ℕ × List (ℕ × V))} (hnd : (raw.map Prod.fst).Nodup)
    (hbd : ∀ e ∈ raw, e.1 < U) (x : ℕ) (t : StaticYFast V)
    (hl : ((StaticDict.build U (raw.map fun e => (e.1, StaticYFast.build wE e.2.reverse))).lookup
      x).ret = some t) (step : ℕ) :
    (t.pred step).time ≤ 5 * Nat.log 2 (wE + 1) + 13 := by
  set entries := raw.map fun e => (e.1, StaticYFast.build wE e.2.reverse)
  have hnd' : (entries.map Prod.fst).Nodup := by simpa [entries, Function.comp_def] using hnd
  have hbd' : ∀ e ∈ entries, e.1 < U := by
    intro e he; simp only [entries, List.mem_map] at he
    obtain ⟨q, hq, rfl⟩ := he; exact hbd q hq
  rw [StaticDict.lookup_build_eq hnd' hbd' x] at hl
  cases hf : entries.find? (fun e => decide (e.1 = x)) with
  | none => rw [hf] at hl; simp at hl
  | some p =>
    rw [hf] at hl
    obtain rfl := Option.some.inj hl
    have hp_mem : p ∈ entries := List.mem_of_find?_eq_some hf
    simp only [entries, List.mem_map] at hp_mem
    obtain ⟨q, _, rfl⟩ := hp_mem
    exact StaticYFast.pred_time_le hwE q.2.reverse step

private theorem predKey_large_time_le {wEff wE Lw LE : ℕ}
    (hLw1 : 1 ≤ Lw) (hLE1 : 1 ≤ LE)
    (hlogEff : Nat.log 2 wEff ≤ Lw + 1) (hlogEff1 : Nat.log 2 (wEff + 1) ≤ Lw + 2)
    (hLE_eq : Nat.log 2 (wE + 1) + 1 = LE)
    {ebs : Array EpochBucket} {eh : Array (StaticYFast ℕ)}
    {ph : Array (StaticYFast (Option ℕ))}
    {xf : Array (StaticDict (StaticYFast (Option XFastVal)))}
    (heh_t : ∀ tr ∈ eh.toList, ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (hph_t : ∀ tr ∈ ph.toList, ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (hxf_t : ∀ d ∈ xf.toList, ∀ pref tr, (d.lookup pref).ret = some tr →
      ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13)
    (hebs_pred : ∀ (i : ℕ) (hi : i < ebs.size), ∀ s x,
      ((ebs[i]'hi).pred s x).time ≤ 6 * Nat.log 2 wEff + 26)
    (hebs_max : ∀ (i : ℕ) (hi : i < ebs.size), ∀ s,
      ((ebs[i]'hi).maxKey s).time ≤ 4 * Nat.log 2 wEff + 16)
    (step b : ℕ) :
    (predKey (.large wEff wE ebs eh ph xf) step b).time ≤ 225 * Lw * LE := by
  have hslot := xFastPredSlot_time_le (wEff := wEff) hxf_t hph_t step b
  have hslot_le : (xFastPredSlot wEff xf ph step b).time ≤ (Lw + 5) * (5 * LE + 14) + 1 := by
    have h1 : Nat.log 2 (wEff + 1) + 3 ≤ Lw + 5 := by omega
    have h2 : 5 * Nat.log 2 (wE + 1) + 19 ≤ 5 * LE + 14 := by omega
    exact le_trans hslot (Nat.add_le_add_right (Nat.mul_le_mul h1 h2) 1)
  simp only [predKey, TimeM.time_bind]
  cases (xFastPredSlot wEff xf ph step b).ret with
  | none => change _ + 1 ≤ _; nlinarith
  | some sid =>
    dsimp only
    simp only [TimeM.time_bind]
    have hq1 := querySlotHist_time_le heh_t sid step
    cases (querySlotHist eh sid step).ret with
    | none => change _ + (_ + 1) ≤ _; nlinarith
    | some ebid =>
      dsimp only
      split_ifs with heb
      · simp only [TimeM.time_bind]
        have hp1 := hebs_pred ebid heb step b
        cases ((ebs[ebid]'heb).pred step b).ret with
        | some y => change _ + (_ + (_ + 1)) ≤ _; nlinarith
        | none =>
          dsimp only
          simp only [TimeM.time_bind]
          have hq2 := querySlotHist_time_le hph_t sid step
          cases (querySlotHist ph sid step).ret with
          | none => change _ + (_ + (_ + (_ + 1))) ≤ _; nlinarith
          | some o =>
            cases o with
            | none => change _ + (_ + (_ + (_ + 1))) ≤ _; nlinarith
            | some prevSid =>
              dsimp only
              simp only [TimeM.time_bind]
              have hq3 := querySlotHist_time_le heh_t prevSid step
              cases (querySlotHist eh prevSid step).ret with
              | none => change _ + (_ + (_ + (_ + (_ + 1)))) ≤ _; nlinarith
              | some ebidP =>
                dsimp only
                split_ifs with hebP
                · have hm1 := hebs_max ebidP hebP step
                  change _ + (_ + (_ + (_ + (_ + _)))) ≤ _
                  nlinarith
                · change _ + (_ + (_ + (_ + (_ + 1)))) ≤ _; nlinarith
      · change _ + (_ + 1) ≤ _; nlinarith

/-- Worst-case query time bound for `PersistentPred.pred`:
`O((log w) * (log log E) + log wT)`. -/
theorem pred_time_le {P : Type} {w wT : ℕ} (hw : 1 ≤ w) (hwT : 1 ≤ wT)
    {events : List (SweepEvent P)} (hvalid : ValidEvents w events) (t b : ℕ) :
    ((build w wT events).pred t b).time ≤
      250 * (Nat.log 2 (w + 1) + 1) * (Nat.log 2 (Nat.log 2 (events.length + 1) + 2) + 1) +
        5 * Nat.log 2 (wT + 1) + 18 := by
  set E := events.length
  set wEff := max w 4
  have hwEff : 4 ≤ wEff := le_max_right w 4
  set wE := Nat.log 2 (E + 1) + 1
  have hwE : 1 ≤ wE := by omega
  have hvalidEff : ValidEvents wEff events := validEvents_wEff hvalid
  set Lw := Nat.log 2 (w + 1) + 1
  set LE := Nat.log 2 (wE + 1) + 1
  have hLw1 : 1 ≤ Lw := by omega
  have hLE1 : 1 ≤ LE := by omega
  have hlogEff : Nat.log 2 wEff ≤ Lw + 1 := by have := log_wEff_le hw; omega
  have hlogEff1 : Nat.log 2 (wEff + 1) ≤ Lw + 2 := by have := log_wEff_succ_le hw; omega
  change ((build w wT events).pred t b).time ≤ 250 * Lw * LE + 5 * Nat.log 2 (wT + 1) + 18
  unfold pred build
  dsimp only
  simp only [TimeM.time_bind]
  have hts_t := StaticYFast.pred_time_le hwT (buildTimeSteps events) t
  set step := (((StaticYFast.build wT (buildTimeSteps events)).pred t).ret.map Prod.snd).getD 0
  by_cases hstep0 : step = 0
  · simp only [hstep0, ↓reduceIte]; change _ + 1 ≤ _; nlinarith
  · simp only [hstep0, ↓reduceIte, TimeM.time_bind]
    obtain ⟨hpl_nd, _, _, _, hpl_val, _⟩ := buildPayloadLogs_spec hvalidEff.1 (fun _ : P => 0)
    set pDict := StaticDict.build (2 ^ wEff)
      ((buildPayloadLogs events).map fun e => (e.1, StaticYFast.build wE e.2.reverse))
    have hpay_t : ∀ y step,
        (do
          match ← pDict.lookup y with
          | none => ⟨none, 1⟩
          | some trie =>
            match ← trie.pred step with
            | some (_, some p) => ⟨some (y, p), 1⟩
            | _ => ⟨none, 1⟩ : TimeM ℕ (Option (ℕ × P))).time ≤ 5 * LE + 14 := by
      intro y step
      simp only [TimeM.time_bind]
      have hlu := StaticDict.lookup_time_le pDict y
      cases hres : (pDict.lookup y).ret with
      | none => change _ + 1 ≤ _; omega
      | some trie =>
        dsimp only
        simp only [TimeM.time_bind]
        have htp := dict_lookup_mem_time_le hwE hpl_nd (fun e he => (hpl_val e he).1) y trie hres
          step
        cases (trie.pred step).ret with
        | none => change _ + (_ + 1) ≤ _; omega
        | some q =>
          rcases q with ⟨_, o⟩
          cases o <;> (change _ + (_ + 1) ≤ _; omega)
    have hcore_t : ∀ step,
        (predKey (if E ≤ 4 * wEff then
            .small wEff (EpochBucket.build (buildSmallEpochLog events))
          else
            let st := runSweep wEff events
            let ebs := (st.epochs.map EpochBucket.build).toArray
            let eh := ((List.range st.nextSid).map fun sid =>
              StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
            let ph := ((List.range st.nextSid).map fun sid =>
              StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
            let xf := (st.xFastLogs.map fun lvl =>
              StaticDict.build (2 ^ wEff)
                (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
            .large wEff wE ebs eh ph xf) step b).time ≤ 225 * Lw * LE := by
      intro step
      split_ifs with hsmall
      · simp only [predKey_small]
        obtain ⟨_, hklen, hslen, _, _, _⟩ := buildSmallEpochLog_spec events
        have hpt := EpochBucket.pred_time_le (w := 4 * wEff + 1) (by omega)
          (eb := EpochBucket.build (buildSmallEpochLog events))
          (by simp; omega)
          (by simp; omega) step b
        have hlog4 : Nat.log 2 (4 * wEff + 1) ≤ Lw + 4 := by
          calc Nat.log 2 (4 * wEff + 1) ≤ Nat.log 2 (32 * (w + 1)) := Nat.log_mono_right (by omega)
            _ = Nat.log 2 ((w + 1) * 2 * 2 * 2 * 2 * 2) := by ring_nf
            _ = Nat.log 2 (w + 1) + 5 := by
              rw [Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega),
                Nat.log_mul_base (by omega) (by omega), Nat.log_mul_base (by omega) (by omega),
                Nat.log_mul_base (by omega) (by omega)]
            _ = Lw + 4 := by omega
        nlinarith
      · set st := runSweep wEff events
        have inv : SweepInv wEff events E st := runSweep_inv hwEff hvalidEff
        set ebs := (st.epochs.map EpochBucket.build).toArray
        set eh := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.epochHist).reverse).toArray
        set ph := ((List.range st.nextSid).map fun sid =>
          StaticYFast.build wE (assocGet sid st.prevHist).reverse).toArray
        set xf := (st.xFastLogs.map fun lvl =>
          StaticDict.build (2 ^ wEff)
            (lvl.map fun p => (p.1, StaticYFast.build wE p.2.reverse))).toArray
        have heh_t : ∀ tr ∈ eh.toList, ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13 := by
          intro tr htr s
          simp only [eh, List.mem_map] at htr
          obtain ⟨sid, _, rfl⟩ := htr
          exact StaticYFast.pred_time_le hwE _ s
        have hph_t : ∀ tr ∈ ph.toList, ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13 := by
          intro tr htr s
          simp only [ph, List.mem_map] at htr
          obtain ⟨sid, _, rfl⟩ := htr
          exact StaticYFast.pred_time_le hwE _ s
        have hxf_t : ∀ d ∈ xf.toList, ∀ pref tr, (d.lookup pref).ret = some tr →
            ∀ s, (tr.pred s).time ≤ 5 * Nat.log 2 (wE + 1) + 13 := by
          intro d hd pref tr hlu s
          simp only [xf, List.mem_map] at hd
          obtain ⟨lvl, hlvl, rfl⟩ := hd
          obtain ⟨ℓ, hℓ_lt, hget_ℓ⟩ := List.getElem_of_mem hlvl
          have hℓ : ℓ ≤ wEff := by have := inv.xFast_len; omega
          have hval := inv.xFast_valid ℓ hℓ
          rw [hget_ℓ] at hval
          exact dict_lookup_mem_time_le hwE hval.1 (fun p hp => (hval.2 p hp).1) pref tr hlu s
        have hebs_pred : ∀ (i : ℕ) (hi : i < ebs.size), ∀ s x,
            ((ebs[i]'hi).pred s x).time ≤ 6 * Nat.log 2 wEff + 26 := by
          intro i hi s x
          have hi' : i < st.epochs.length := by simpa [ebs] using hi
          have hget : ebs[i]'hi = EpochBucket.build (st.epochs[i]'hi') := by simp [ebs]
          rw [hget]
          have hv := inv.all_epochs_valid _ (List.getElem_mem hi')
          exact EpochBucket.pred_time_le (by omega)
            (by simpa using hv.2.1)
            (by simpa using hv.2.2.1) s x
        have hebs_max : ∀ (i : ℕ) (hi : i < ebs.size), ∀ s,
            ((ebs[i]'hi).maxKey s).time ≤ 4 * Nat.log 2 wEff + 16 := by
          intro i hi s
          have hi' : i < st.epochs.length := by simpa [ebs] using hi
          have hget : ebs[i]'hi = EpochBucket.build (st.epochs[i]'hi') := by simp [ebs]
          rw [hget]
          have hv := inv.all_epochs_valid _ (List.getElem_mem hi')
          exact EpochBucket.maxKey_time_le (by omega)
            (by simpa using hv.2.1)
            (by simpa using hv.2.2.1) s
        exact predKey_large_time_le hLw1 hLE1 hlogEff hlogEff1 rfl
          heh_t hph_t hxf_t hebs_pred hebs_max step b
    have hc := hcore_t step
    cases (predKey _ step b).ret with
    | none =>
      exact le_trans (Nat.add_le_add hts_t (Nat.add_le_add hc le_rfl)) (by nlinarith)
    | some y =>
      dsimp only
      have hp := hpay_t y step
      exact le_trans (Nat.add_le_add hts_t (Nat.add_le_add hc hp)) (by nlinarith)

end PersistentPred

end Papers.arxiv_2410_00209
