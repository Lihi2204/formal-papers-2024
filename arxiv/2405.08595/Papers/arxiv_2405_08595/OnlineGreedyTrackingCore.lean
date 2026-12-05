module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanne Albers, G. Wessel van der Heijden,
   "Online busy time scheduling with flexible jobs", arXiv:2405.08595,
   https://arxiv.org/abs/2405.08595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08595.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Section 3.2 Core State Machine — `OnlineGreedyTracking`

Core definitions and elementary API lemmas for Algorithm 4 (`alg:online_greedy_tracking`,
`main.tex:505-519`) of "Online Busy Time Scheduling with Flexible Jobs" by Susanne Albers and
G. Wessel van der Heijden (`arXiv:2405.08595`).

## Main definitions

- `PairState`, `PairState.jobs`, `PairState.map`: State of a pair of tracks `Q = (T₁, T₂)`.
- `overlapCands`, `pickOverlap`, `releaseAtCands`: Candidate selection primitives.
- `updatePair`, `updatePairs`, `openNewPairs`, `ogtStep`, `ogtRunList`, `ogtPairs`:
  Event-driven state transition machine of `OnlineGreedyTracking`.
- `pairIndexOf`, `reservedSet`, `coverCount`: Pair-index lookup, reservation set, and pointwise
  interval coverage multiplicity.
-/

public section

namespace Papers.arxiv_2405_08595

open MeasureTheory Set

/-! ### Option-Bound Helpers and Priority Selection -/

/-- Lower-bound test for an optional previous track end time (`none` represents `-∞`). -/
public def optLe (o : Option ℝ) (x : ℝ) : Prop :=
  match o with
  | none => True
  | some a => a ≤ x

/-- Strict upper-bound test for an optional previous track end time (`none` represents `-∞`). -/
public def optLt (o : Option ℝ) (x : ℝ) : Prop :=
  match o with
  | none => True
  | some a => a < x

/-- Unfolding lemma for `optLe` on `none`. -/
public lemma optLe_none (x : ℝ) : optLe none x := by trivial

/-- Unfolding lemma for `optLe` on `some`. -/
public lemma optLe_some {a x : ℝ} : optLe (some a) x ↔ a ≤ x := by rfl

/-- Unfolding lemma for `optLt` on `none`. -/
public lemma optLt_none (x : ℝ) : optLt none x := by trivial

/-- Unfolding lemma for `optLt` on `some`. -/
public lemma optLt_some {a x : ℝ} : optLt (some a) x ↔ a < x := by rfl

/-- Strict option bound implies non-strict option bound. -/
public lemma optLe_of_optLt {o : Option ℝ} {x : ℝ} (h : optLt o x) : optLe o x := by
  cases o with
  | none => exact optLe_none x
  | some a => exact optLe_some.mpr (le_of_lt (optLt_some.mp h))

/-- Monotonicity of `optLe` in its right argument. -/
public lemma optLe_trans {o : Option ℝ} {x y : ℝ} (h1 : optLe o x) (h2 : x ≤ y) :
    optLe o y := by
  cases o with
  | none => exact optLe_none y
  | some a => exact optLe_some.mpr (le_trans (optLe_some.mp h1) h2)

/-- Priority order on jobs: larger deadline wins; ties break in favor of smaller index. -/
public def jobBetter {n : ℕ} (J : JobInstance n) (u v : Fin n) : Prop :=
  (J v).deadline < (J u).deadline ∨ ((J v).deadline = (J u).deadline ∧ u.val ≤ v.val)

/-- Antisymmetry of `jobBetter`. -/
public lemma jobBetter_antisymm {n : ℕ} (J : JobInstance n) {u v : Fin n}
    (h1 : jobBetter J u v) (h2 : jobBetter J v u) : u = v := by
  unfold jobBetter at h1 h2
  rcases h1 with h1 | ⟨hd1, hi1⟩ <;> rcases h2 with h2 | ⟨hd2, hi2⟩
  · linarith
  · linarith
  · linarith
  · exact Fin.ext (le_antisymm hi1 hi2)

/-- `jobBetter J u v` implies `(J v).deadline ≤ (J u).deadline`. -/
public lemma jobBetter_deadline_ge {n : ℕ} {J : JobInstance n} {u v : Fin n}
    (h : jobBetter J u v) : (J v).deadline ≤ (J u).deadline := by
  unfold jobBetter at h
  rcases h with h | ⟨h, _⟩ <;> linarith

private lemma pickMaxD_tied_nonempty {n : ℕ} (J : JobInstance n) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    let _ := Classical.decEq ℝ
    (S.filter fun j ↦
      (J j).deadline = (S.image fun k ↦ (J k).deadline).max' (hS.image _)).Nonempty := by
  classical
  have hmem := Finset.max'_mem (S.image fun k ↦ (J k).deadline) (hS.image _)
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjd⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjd⟩⟩

/-- Pick the job in `S` maximizing deadline, breaking ties by smallest index. -/
public noncomputable def pickMaxD {n : ℕ} (J : JobInstance n) (S : Finset (Fin n))
    (hS : S.Nonempty) : Fin n :=
  let _ := Classical.decEq ℝ
  (S.filter fun j ↦
    (J j).deadline = (S.image fun k ↦ (J k).deadline).max' (hS.image _)).min'
    (pickMaxD_tied_nonempty J S hS)

/-- `pickMaxD` returns an element of `S`. -/
public lemma pickMaxD_mem {n : ℕ} (J : JobInstance n) (S : Finset (Fin n))
    (hS : S.Nonempty) : pickMaxD J S hS ∈ S := by
  let _ := Classical.decEq ℝ
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (pickMaxD_tied_nonempty J S hS))).1

/-- `pickMaxD` beats every element of `S` under `jobBetter`. -/
public lemma pickMaxD_better {n : ℕ} (J : JobInstance n) (S : Finset (Fin n))
    (hS : S.Nonempty) {j : Fin n} (hj : j ∈ S) :
    jobBetter J (pickMaxD J S hS) j := by
  let _ := Classical.decEq ℝ
  have hmem := Finset.min'_mem _ (pickMaxD_tied_nonempty J S hS)
  have hmax : (J (pickMaxD J S hS)).deadline =
      (S.image fun k ↦ (J k).deadline).max' (hS.image _) := (Finset.mem_filter.mp hmem).2
  have hle : (J j).deadline ≤ (J (pickMaxD J S hS)).deadline := by
    rw [hmax]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun k ↦ (J k).deadline) hj)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, heq.trans hmax⟩)⟩

/-- `pickMaxD` commutes with `Fin.castLE` on agreeing sets of jobs. -/
public lemma pickMaxD_eq_of_bij {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (J₁ : JobInstance n₁) (J₂ : JobInstance n₂)
    (S₁ : Finset (Fin n₁)) (hS₁ : S₁.Nonempty)
    (hagree : ∀ i ∈ S₁, J₂ (Fin.castLE h i) = J₁ i) :
    let e : Fin n₁ ↪ Fin n₂ := ⟨Fin.castLE h, Fin.castLE_injective h⟩
    pickMaxD J₂ (S₁.map e) hS₁.map = Fin.castLE h (pickMaxD J₁ S₁ hS₁) := by
  intro e
  set u₁ := pickMaxD J₁ S₁ hS₁
  set u₂ := pickMaxD J₂ (S₁.map e) hS₁.map
  have hu₁_S₁ : u₁ ∈ S₁ := pickMaxD_mem J₁ S₁ hS₁
  have hu₂_mem := pickMaxD_mem J₂ (S₁.map e) hS₁.map
  rcases Finset.mem_map.mp hu₂_mem with ⟨u₂', hu₂'_S₁, hu₂'_eq⟩
  change Fin.castLE h u₂' = u₂ at hu₂'_eq
  have hb1 : jobBetter J₁ u₁ u₂' := pickMaxD_better J₁ S₁ hS₁ hu₂'_S₁
  have hb2 : jobBetter J₂ u₂ (Fin.castLE h u₁) :=
    pickMaxD_better J₂ (S₁.map e) hS₁.map (Finset.mem_map.mpr ⟨u₁, hu₁_S₁, rfl⟩)
  have hb2' : jobBetter J₁ u₂' u₁ := by
    unfold jobBetter at hb2 ⊢
    rcases hb2 with hlt | ⟨heq, hval⟩
    · rw [← hu₂'_eq, hagree u₂' hu₂'_S₁, hagree u₁ hu₁_S₁] at hlt
      exact Or.inl hlt
    · rw [← hu₂'_eq, hagree u₂' hu₂'_S₁, hagree u₁ hu₁_S₁] at heq
      have hv : u₂'.val ≤ u₁.val := by
        rw [← hu₂'_eq] at hval; simpa using hval
      exact Or.inr ⟨heq, hv⟩
  have heq : u₁ = u₂' := jobBetter_antisymm J₁ hb1 hb2'
  rw [← hu₂'_eq, heq]

/-! ### Pair-of-Tracks State and Algorithm Transitions -/

/-- State of one pair of tracks `Q = (T₁, T₂)` during `OnlineGreedyTracking`.
`track1` ends by `prevEnd` (`none` when empty) and `track2` ends at `lastEnd = (J lastJob).deadline`
with `prevEnd < lastEnd`. -/
@[ext]
public structure PairState (n : ℕ) where
  /-- First track of the pair (ends by `prevEnd`). -/
  track1 : Finset (Fin n)
  /-- Second track of the pair (ends at `lastEnd`). -/
  track2 : Finset (Fin n)
  /-- Optional upper bound on deadlines in `track1`. -/
  prevEnd : Option ℝ
  /-- Latest deadline among jobs assigned to this pair. -/
  lastEnd : ℝ
  /-- Most recently assigned job (attaining `lastEnd` in `track2`). -/
  lastJob : Fin n
  /-- Currently reserved future overlapping job (if any). -/
  reserved : Option (Fin n)

/-- All jobs assigned to a pair of tracks `p`. -/
public def PairState.jobs {n : ℕ} (p : PairState n) : Finset (Fin n) :=
  p.track1 ∪ p.track2

/-- Unfolding lemma for `PairState.jobs`. -/
public lemma PairState.jobs_eq {n : ℕ} (p : PairState n) :
    p.jobs = p.track1 ∪ p.track2 := by rfl

/-- Map a `PairState` along an index embedding `e : Fin n₁ ↪ Fin n₂`. -/
public def PairState.map {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) : PairState n₂ where
  track1 := p.track1.map e
  track2 := p.track2.map e
  prevEnd := p.prevEnd
  lastEnd := p.lastEnd
  lastJob := e p.lastJob
  reserved := p.reserved.map e

/-- Unfolding lemma for `(PairState.map e p).track1`. -/
public lemma PairState.map_track1 {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).track1 = p.track1.map e := by rfl

/-- Unfolding lemma for `(PairState.map e p).track2`. -/
public lemma PairState.map_track2 {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).track2 = p.track2.map e := by rfl

/-- Unfolding lemma for `(PairState.map e p).prevEnd`. -/
public lemma PairState.map_prevEnd {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).prevEnd = p.prevEnd := by rfl

/-- Unfolding lemma for `(PairState.map e p).lastEnd`. -/
public lemma PairState.map_lastEnd {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).lastEnd = p.lastEnd := by rfl

/-- Unfolding lemma for `(PairState.map e p).lastJob`. -/
public lemma PairState.map_lastJob {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).lastJob = e p.lastJob := by rfl

/-- Unfolding lemma for `(PairState.map e p).reserved`. -/
public lemma PairState.map_reserved {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁) :
    (PairState.map e p).reserved = p.reserved.map e := by rfl

/-- Membership characterization for `(PairState.map e p).jobs`. -/
public lemma PairState.mem_jobs_map {n₁ n₂ : ℕ} (e : Fin n₁ ↪ Fin n₂) (p : PairState n₁)
    (j : Fin n₁) : e j ∈ (PairState.map e p).jobs ↔ j ∈ p.jobs := by
  simp [PairState.jobs, PairState.map]

/-- Visible unassigned unreserved candidates overlapping `(prevEnd, lastEnd]` at time `t`. -/
public noncomputable def overlapCands {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (prevEnd : Option ℝ) (lastEnd : ℝ) (assigned resNow : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦
    u ∉ assigned ∧ u ∉ resNow ∧ (J u).release ≤ t + p_max ∧
    optLe prevEnd (J u).release ∧ (J u).release ≤ lastEnd ∧ lastEnd < (J u).deadline

/-- Membership characterization for `overlapCands`. -/
public lemma mem_overlapCands {n : ℕ} {J : JobInstance n} {p_max t : ℝ}
    {prevEnd : Option ℝ} {lastEnd : ℝ} {assigned resNow : Finset (Fin n)} {u : Fin n} :
    u ∈ overlapCands J p_max t prevEnd lastEnd assigned resNow ↔
      u ∉ assigned ∧ u ∉ resNow ∧ (J u).release ≤ t + p_max ∧
      optLe prevEnd (J u).release ∧ (J u).release ≤ lastEnd ∧ lastEnd < (J u).deadline := by
  classical
  simp [overlapCands]

/-- Pick the best overlapping visible candidate (maximizing deadline, then smallest index). -/
public noncomputable def pickOverlap {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (prevEnd : Option ℝ) (lastEnd : ℝ) (assigned resNow : Finset (Fin n)) : Option (Fin n) :=
  let S := overlapCands J p_max t prevEnd lastEnd assigned resNow
  if hS : S.Nonempty then some (pickMaxD J S hS) else none

/-- Unfolding lemma for `pickOverlap`. -/
public lemma pickOverlap_eq {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (prevEnd : Option ℝ) (lastEnd : ℝ) (assigned resNow : Finset (Fin n)) :
    pickOverlap J p_max t prevEnd lastEnd assigned resNow =
      if hS : (overlapCands J p_max t prevEnd lastEnd assigned resNow).Nonempty then
        some (pickMaxD J (overlapCands J p_max t prevEnd lastEnd assigned resNow) hS)
      else none := by rfl

/-- Specification when `pickOverlap` returns `some u`. -/
public lemma pickOverlap_some_spec {n : ℕ} {J : JobInstance n} {p_max t : ℝ}
    {prevEnd : Option ℝ} {lastEnd : ℝ} {assigned resNow : Finset (Fin n)} {u : Fin n}
    (h : pickOverlap J p_max t prevEnd lastEnd assigned resNow = some u) :
    u ∈ overlapCands J p_max t prevEnd lastEnd assigned resNow ∧
    ∀ w ∈ overlapCands J p_max t prevEnd lastEnd assigned resNow, jobBetter J u w := by
  rw [pickOverlap_eq] at h
  split_ifs at h with hS
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨pickMaxD_mem J _ hS, fun w hw ↦ pickMaxD_better J _ hS hw⟩

/-- Specification when `pickOverlap` returns `none`. -/
public lemma pickOverlap_none_spec {n : ℕ} {J : JobInstance n} {p_max t : ℝ}
    {prevEnd : Option ℝ} {lastEnd : ℝ} {assigned resNow : Finset (Fin n)}
    (h : pickOverlap J p_max t prevEnd lastEnd assigned resNow = none) :
    ∀ w, w ∉ overlapCands J p_max t prevEnd lastEnd assigned resNow := by
  rw [pickOverlap_eq] at h
  split_ifs at h with hS
  intro w hw; exact hS ⟨w, hw⟩

/-- Unassigned unreserved jobs releasing exactly at event time `t`. -/
public noncomputable def releaseAtCands {n : ℕ} (J : JobInstance n) (t : ℝ)
    (assigned resNow : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun u ↦
    u ∉ assigned ∧ u ∉ resNow ∧ (J u).release = t

/-- Membership characterization for `releaseAtCands`. -/
public lemma mem_releaseAtCands {n : ℕ} {J : JobInstance n} {t : ℝ}
    {assigned resNow : Finset (Fin n)} {u : Fin n} :
    u ∈ releaseAtCands J t assigned resNow ↔
      u ∉ assigned ∧ u ∉ resNow ∧ (J u).release = t := by
  classical
  simp [releaseAtCands]

/-- Update a single existing pair `p` at event time `t` during Pass 1. -/
public noncomputable def updatePair {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (assigned resNow : Finset (Fin n)) (p : PairState n) :
    PairState n × Finset (Fin n) × Finset (Fin n) :=
  if p.lastEnd ≤ t then
    let S := releaseAtCands J t assigned resNow
    if hS : S.Nonempty then
      let j := pickMaxD J S hS
      let assigned' := insert j assigned
      let res := pickOverlap J p_max t (some p.lastEnd) (J j).deadline assigned' resNow
      let resNow' := match res with | none => resNow | some u => insert u resNow
      ({ track1 := p.track2
         track2 := insert j p.track1
         prevEnd := some p.lastEnd
         lastEnd := (J j).deadline
         lastJob := j
         reserved := res }, assigned', resNow')
    else
      ({ p with reserved := none }, assigned, resNow)
  else
    match pickOverlap J p_max t p.prevEnd p.lastEnd assigned resNow with
    | none => ({ p with reserved := none }, assigned, resNow)
    | some u =>
      if (J u).release = t then
        let assigned' := insert u assigned
        let res := pickOverlap J p_max t (some p.lastEnd) (J u).deadline assigned' resNow
        let resNow' := match res with | none => resNow | some v => insert v resNow
        ({ track1 := p.track2
           track2 := insert u p.track1
           prevEnd := some p.lastEnd
           lastEnd := (J u).deadline
           lastJob := u
           reserved := res }, assigned', resNow')
      else
        ({ p with reserved := some u }, assigned, insert u resNow)

/-- Unfolding equation for `updatePair`. -/
public lemma updatePair_eq {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (assigned resNow : Finset (Fin n)) (p : PairState n) :
    updatePair J p_max t assigned resNow p =
      if p.lastEnd ≤ t then
        let S := releaseAtCands J t assigned resNow
        if hS : S.Nonempty then
          let j := pickMaxD J S hS
          let assigned' := insert j assigned
          let res := pickOverlap J p_max t (some p.lastEnd) (J j).deadline assigned' resNow
          let resNow' := match res with | none => resNow | some u => insert u resNow
          ({ track1 := p.track2
             track2 := insert j p.track1
             prevEnd := some p.lastEnd
             lastEnd := (J j).deadline
             lastJob := j
             reserved := res }, assigned', resNow')
        else
          ({ p with reserved := none }, assigned, resNow)
      else
        match pickOverlap J p_max t p.prevEnd p.lastEnd assigned resNow with
        | none => ({ p with reserved := none }, assigned, resNow)
        | some u =>
          if (J u).release = t then
            let assigned' := insert u assigned
            let res := pickOverlap J p_max t (some p.lastEnd) (J u).deadline assigned' resNow
            let resNow' := match res with | none => resNow | some v => insert v resNow
            ({ track1 := p.track2
               track2 := insert u p.track1
               prevEnd := some p.lastEnd
               lastEnd := (J u).deadline
               lastJob := u
               reserved := res }, assigned', resNow')
          else
            ({ p with reserved := some u }, assigned, insert u resNow) := by rfl

/-- Pass 1 at event time `t`: update all existing pairs in index order. -/
public noncomputable def updatePairs {n : ℕ} (J : JobInstance n) (p_max t : ℝ) :
    List (PairState n) → Finset (Fin n) → Finset (Fin n) →
      List (PairState n) × Finset (Fin n) × Finset (Fin n)
  | [], assigned, resNow => ([], assigned, resNow)
  | p :: rest, assigned, resNow =>
      let (p', assigned', resNow') := updatePair J p_max t assigned resNow p
      let (rest', assigned'', resNow'') := updatePairs J p_max t rest assigned' resNow'
      (p' :: rest', assigned'', resNow'')

/-- Unfolding lemma for `updatePairs` on `[]`. -/
public lemma updatePairs_nil {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (assigned resNow : Finset (Fin n)) :
    updatePairs J p_max t [] assigned resNow = ([], assigned, resNow) := by rfl

/-- Unfolding lemma for `updatePairs` on `p :: rest`. -/
public lemma updatePairs_cons {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (p : PairState n) (rest : List (PairState n)) (assigned resNow : Finset (Fin n)) :
    updatePairs J p_max t (p :: rest) assigned resNow =
      let (p', assigned', resNow') := updatePair J p_max t assigned resNow p
      let (rest', assigned'', resNow'') := updatePairs J p_max t rest assigned' resNow'
      (p' :: rest', assigned'', resNow'') := by rfl

/-- Pass 2 at event time `t`: open new pairs for all remaining unassigned jobs with `r_j = t`,
in decreasing deadline order (breaking ties by smaller index). -/
public noncomputable def openNewPairs {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (assigned resNow : Finset (Fin n)) :
    List (PairState n) × Finset (Fin n) × Finset (Fin n) :=
  let S := releaseAtCands J t assigned ∅
  if hS : S.Nonempty then
    let j := pickMaxD J S hS
    let assigned' := insert j assigned
    let res := pickOverlap J p_max t none (J j).deadline assigned' resNow
    let resNow' := match res with | none => resNow | some u => insert u resNow
    let p : PairState n :=
      { track1 := ∅
        track2 := {j}
        prevEnd := none
        lastEnd := (J j).deadline
        lastJob := j
        reserved := res }
    let (rest, assigned'', resNow'') := openNewPairs J p_max t assigned' resNow'
    (p :: rest, assigned'', resNow'')
  else ([], assigned, resNow)
termination_by (Finset.univ \ assigned).card
decreasing_by
  have hj_S : pickMaxD J (releaseAtCands J t assigned ∅) hS ∈ releaseAtCands J t assigned ∅ :=
    pickMaxD_mem J _ hS
  have hj_na : pickMaxD J (releaseAtCands J t assigned ∅) hS ∉ assigned :=
    (mem_releaseAtCands.mp hj_S).1
  have hss : Finset.univ \ insert (pickMaxD J (releaseAtCands J t assigned ∅) hS) assigned ⊂
      Finset.univ \ assigned := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨pickMaxD J _ hS, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj_na⟩,
        fun hm ↦ (Finset.mem_sdiff.mp hm).2 (Finset.mem_insert_self _ _)⟩
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hu, hni⟩
      exact Finset.mem_sdiff.mpr ⟨hu, fun ha ↦ hni (Finset.mem_insert_of_mem ha)⟩
  exact Finset.card_lt_card hss

/-- Unfolding equation for `openNewPairs`. -/
public lemma openNewPairs_eq {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (assigned resNow : Finset (Fin n)) :
    openNewPairs J p_max t assigned resNow =
      let S := releaseAtCands J t assigned ∅
      if hS : S.Nonempty then
        let j := pickMaxD J S hS
        let assigned' := insert j assigned
        let res := pickOverlap J p_max t none (J j).deadline assigned' resNow
        let resNow' := match res with | none => resNow | some u => insert u resNow
        let p : PairState n :=
          { track1 := ∅
            track2 := {j}
            prevEnd := none
            lastEnd := (J j).deadline
            lastJob := j
            reserved := res }
        let (rest, assigned'', resNow'') := openNewPairs J p_max t assigned' resNow'
        (p :: rest, assigned'', resNow'')
      else ([], assigned, resNow) := by
  conv_lhs => rw [openNewPairs]
  rfl

/-- Process one event time `t`: run Pass 1 on existing pairs, then Pass 2 for new pairs. -/
public noncomputable def ogtStep {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (st : List (PairState n) × Finset (Fin n)) :
    List (PairState n) × Finset (Fin n) :=
  let (ps1, ass1, res1) := updatePairs J p_max t st.1 st.2 ∅
  let (ps2, ass2, _) := openNewPairs J p_max t ass1 res1
  (ps1 ++ ps2, ass2)

/-- Unfolding equation for `ogtStep`. -/
public lemma ogtStep_eq {n : ℕ} (J : JobInstance n) (p_max t : ℝ)
    (st : List (PairState n) × Finset (Fin n)) :
    ogtStep J p_max t st =
      let (ps1, ass1, res1) := updatePairs J p_max t st.1 st.2 ∅
      let (ps2, ass2, _) := openNewPairs J p_max t ass1 res1
      (ps1 ++ ps2, ass2) := by rfl

/-- Run `ogtStep` sequentially over a list of event times. -/
public noncomputable def ogtRunList {n : ℕ} (J : JobInstance n) (p_max : ℝ) :
    List ℝ → List (PairState n) × Finset (Fin n) → List (PairState n) × Finset (Fin n)
  | [], st => st
  | t :: ts, st => ogtRunList J p_max ts (ogtStep J p_max t st)

/-- Unfolding lemma for `ogtRunList` on `[]`. -/
public lemma ogtRunList_nil {n : ℕ} (J : JobInstance n) (p_max : ℝ)
    (st : List (PairState n) × Finset (Fin n)) :
    ogtRunList J p_max [] st = st := by rfl

/-- Unfolding lemma for `ogtRunList` on `t :: ts`. -/
public lemma ogtRunList_cons {n : ℕ} (J : JobInstance n) (p_max t : ℝ) (ts : List ℝ)
    (st : List (PairState n) × Finset (Fin n)) :
    ogtRunList J p_max (t :: ts) st = ogtRunList J p_max ts (ogtStep J p_max t st) := by rfl

/-- Distributivity of `ogtRunList` over list append. -/
public lemma ogtRunList_append {n : ℕ} (J : JobInstance n) (p_max : ℝ)
    (ts₁ ts₂ : List ℝ) (st : List (PairState n) × Finset (Fin n)) :
    ogtRunList J p_max (ts₁ ++ ts₂) st = ogtRunList J p_max ts₂ (ogtRunList J p_max ts₁ st) := by
  induction ts₁ generalizing st with
  | nil => rfl
  | cons t rest ih => exact ih (ogtStep J p_max t st)

/-- Sorted list of distinct release times of `J`. -/
public noncomputable def releaseTimes {n : ℕ} (J : JobInstance n) : List ℝ := by
  classical
  exact (Finset.univ.image fun j : Fin n ↦ (J j).release).sort (· ≤ ·)

/-- `releaseTimes J` is strictly increasing. -/
public lemma releaseTimes_pairwise_lt {n : ℕ} (J : JobInstance n) :
    (releaseTimes J).Pairwise (· < ·) := by
  classical
  exact (Finset.sortedLT_sort _).pairwise

/-- Membership characterization for `releaseTimes J`. -/
public lemma mem_releaseTimes {n : ℕ} {J : JobInstance n} {t : ℝ} :
    t ∈ releaseTimes J ↔ ∃ j : Fin n, (J j).release = t := by
  classical
  simp [releaseTimes]

/-- Final list of pairs of tracks produced by `OnlineGreedyTracking` on `J`. -/
public noncomputable def ogtPairs {n : ℕ} (J : JobInstance n) (p_max : ℝ) : List (PairState n) :=
  (ogtRunList J p_max (releaseTimes J) ([], ∅)).1

/-- Unfolding equation for `ogtPairs`. -/
public lemma ogtPairs_eq {n : ℕ} (J : JobInstance n) (p_max : ℝ) :
    ogtPairs J p_max = (ogtRunList J p_max (releaseTimes J) ([], ∅)).1 := by rfl

/-- Find the index of the first pair containing job `j` (0 if none). -/
public def pairIndexOf {n : ℕ} (j : Fin n) : List (PairState n) → ℕ
  | [] => 0
  | p :: rest => if j ∈ p.jobs then 0 else pairIndexOf j rest + 1

/-- Existence of a containing pair implies `pairIndexOf j ps` is in-bounds and contains `j`. -/
public lemma pairIndexOf_spec {n : ℕ} {j : Fin n} :
    ∀ {ps : List (PairState n)}, (∃ p ∈ ps, j ∈ p.jobs) →
      ∃ hlt : pairIndexOf j ps < ps.length, j ∈ ps[pairIndexOf j ps].jobs
  | [], ⟨_, h, _⟩ => by simp at h
  | p :: rest, h => by
      dsimp only [pairIndexOf]
      by_cases hjp : j ∈ p.jobs
      · simp only [hjp, ↓reduceIte]
        exact ⟨Nat.zero_lt_succ _, hjp⟩
      · simp only [hjp, ↓reduceIte]
        have hrest : ∃ q ∈ rest, j ∈ q.jobs := by
          rcases h with ⟨q, hq, hjq⟩
          rcases List.mem_cons.mp hq with rfl | hqr
          · exact absurd hjq hjp
          · exact ⟨q, hqr, hjq⟩
        rcases pairIndexOf_spec hrest with ⟨hlt, hjr⟩
        exact ⟨Nat.succ_lt_succ hlt, hjr⟩

/-- On pairwise-disjoint pairs, `pairIndexOf j ps` recovers the unique index `s` with `j ∈ ps[s]`.
-/
public lemma pairIndexOf_eq_of_disjoint {n : ℕ} {ps : List (PairState n)}
    (hdisj : ps.Pairwise fun p₁ p₂ ↦ Disjoint p₁.jobs p₂.jobs)
    {s : ℕ} (hs : s < ps.length) {j : Fin n} (hj : j ∈ ps[s].jobs) :
    pairIndexOf j ps = s := by
  induction ps generalizing s with
  | nil => simp at hs
  | cons p rest ih =>
      dsimp only [pairIndexOf]
      cases s with
      | zero =>
        simp only [List.getElem_cons_zero] at hj
        simp only [hj, ↓reduceIte]
      | succ s' =>
        simp only [List.getElem_cons_succ] at hj
        have hs' : s' < rest.length := Nat.lt_of_succ_lt_succ hs
        have hjp : j ∉ p.jobs := by
          have hd := (List.pairwise_cons.mp hdisj).1 (rest[s']'hs') (List.getElem_mem hs')
          exact fun hmem ↦ Finset.disjoint_left.mp hd hmem hj
        simp only [hjp, ↓reduceIte]
        rw [ih (List.pairwise_cons.mp hdisj).2 (Nat.lt_of_succ_lt_succ hs) hj]

/-- Exact set of reserved jobs stored across a list of pair states. -/
public def reservedSet {n : ℕ} : List (PairState n) → Finset (Fin n)
  | [] => ∅
  | p :: rest =>
      match p.reserved with
      | none => reservedSet rest
      | some u => insert u (reservedSet rest)

/-- Unfolding lemma for `reservedSet []`. -/
public lemma reservedSet_nil {n : ℕ} : reservedSet ([] : List (PairState n)) = ∅ := by rfl

/-- Unfolding lemma for `reservedSet (p :: rest)`. -/
public lemma reservedSet_cons {n : ℕ} (p : PairState n) (rest : List (PairState n)) :
    reservedSet (p :: rest) =
      match p.reserved with
      | none => reservedSet rest
      | some u => insert u (reservedSet rest) := by rfl

/-- Membership characterization for `reservedSet`. -/
public lemma mem_reservedSet {n : ℕ} {ps : List (PairState n)} {u : Fin n} :
    u ∈ reservedSet ps ↔ ∃ h : ℕ, ∃ hh : h < ps.length, ps[h].reserved = some u := by
  induction ps with
  | nil => simp [reservedSet]
  | cons p rest ih =>
      simp only [reservedSet]
      cases hpr : p.reserved with
      | none =>
        rw [ih]
        constructor
        · rintro ⟨h, hh, heq⟩; exact ⟨h + 1, Nat.succ_lt_succ hh, heq⟩
        · rintro ⟨h, hh, heq⟩
          cases h with
          | zero => simp [hpr] at heq
          | succ h' => exact ⟨h', Nat.lt_of_succ_lt_succ hh, heq⟩
      | some v =>
        rw [Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨h, hh, heq⟩)
          · exact ⟨0, Nat.zero_lt_succ _, hpr⟩
          · exact ⟨h + 1, Nat.succ_lt_succ hh, heq⟩
        · rintro ⟨h, hh, heq⟩
          cases h with
          | zero =>
            simp only [List.getElem_cons_zero, hpr, Option.some.injEq] at heq
            exact Or.inl heq.symm
          | succ h' => exact Or.inr ⟨h', Nat.lt_of_succ_lt_succ hh, heq⟩

/-- Distributivity of `reservedSet` over list append. -/
public lemma reservedSet_append {n : ℕ} (ps₁ ps₂ : List (PairState n)) :
    reservedSet (ps₁ ++ ps₂) = reservedSet ps₁ ∪ reservedSet ps₂ := by
  induction ps₁ with
  | nil => simp [reservedSet]
  | cons p rest ih =>
      simp only [List.cons_append, reservedSet]
      cases p.reserved with
      | none => exact ih
      | some v => rw [ih, Finset.insert_union]

/-- Count of jobs in `J` whose rigid interval `[r_i, d_i)` covers `x`. -/
public noncomputable def coverCount {n : ℕ} (J : JobInstance n) (x : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin n ↦ (J i).release ≤ x ∧ x < (J i).deadline).card

/-- Unfolding equation for `coverCount`. -/
public lemma coverCount_eq {n : ℕ} (J : JobInstance n) (x : ℝ)
    [DecidablePred fun i : Fin n ↦ (J i).release ≤ x ∧ x < (J i).deadline] :
    coverCount J x =
      (Finset.univ.filter fun i : Fin n ↦ (J i).release ≤ x ∧ x < (J i).deadline).card := by
  classical
  unfold coverCount
  congr 1
  ext i
  simp

end Papers.arxiv_2405_08595
