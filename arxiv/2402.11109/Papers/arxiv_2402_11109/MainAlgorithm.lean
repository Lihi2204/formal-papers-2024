module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11109.Defs
public import Papers.arxiv_2402_11109.LowerBoundOpt
public import Papers.arxiv_2402_11109.Reduction
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith

/-!
# Main 8-Competitive Online Algorithm (Section 3.3, Theorem `thm: main`)

This module formalizes Section 3.3 (`sec: algs`) of *Online Flexible Busy Time Scheduling on
Heterogeneous Machines* (`arXiv:2402.11109`):

## Main definitions

- `WaitingJob`, `BatchRecord`, `MainState`: internal state records of Algorithm `alg: main` and
  Algorithm `alg: type`, carrying the batch `X`, critical job `j*`, earliest arrival time `τ'_X`,
  charging interval `Ĩ(X)`, and charged job set `S̃(X)`.
- `decideNextBatch`: Algorithm `alg: type` (choosing machine type `k`, interval `I*`, charged set
  `S*`, and EDF batch `J*`).
- `mainPow2OnlineAlg`: Algorithm `alg: main` as a causal deterministic `OnlineAlgorithm ℕ` for
  normalized machine specifications `Pow2MachineSpec`.
- `mainOnlineAlg`: lifted online algorithm `OnlineAlgorithm (Fin M.numTypes)` for arbitrary
  `MachineSpec` via `OnlineAlgorithm.liftFromPow2`.

## Main results

- `lem_cond_1_2`: Lemma `lem: cond-1-2` (Conditions 1 and 2 of `IsValidIntervalAssignment`).
- `prop_cond_3`: Proposition `prop: cond-3` (Condition 3 of `IsValidIntervalAssignment`).
- `lem_cond_4`: Lemma `lem: cond-4` (Condition 4 of `IsValidIntervalAssignment`).
- `mainPow2Alg_four_competitive`: Algorithm `alg: main` is 4-competitive on every
  `Pow2MachineSpec`.
- `mainPow2Alg_maxType_le`: every batch dispatched by `mainPow2OnlineAlg` on `n` jobs has type
  `k ≤ Nat.clog 2 n` (establishing the `O(log n)` loop bound for runtime analysis).
- `main_eight_competitive`: `mainOnlineAlg M` is an 8-competitive deterministic online algorithm
  for every `MachineSpec` on arbitrary job instances.
-/

public section

namespace Papers.arxiv_2402_11109

/-! ### Waiting Job Records, EDF Order, and Batch Records -/

/-- A waiting job tracked by Algorithm `alg: main`, recording its identifier, arrival time
(observed causally upon arrival), and deadline. -/
@[ext]
structure WaitingJob where
  /-- Job identifier `j`. -/
  id : ℕ
  /-- Release (arrival) time `r_j`. -/
  release : ℕ
  /-- Deadline `d_j`. -/
  deadline : ℕ
  deriving DecidableEq

/-- Deterministic EDF linear order on `WaitingJob`: earliest deadline first, breaking ties by
job identifier and then release time. -/
scoped instance instLinearOrderWaitingJob : LinearOrder WaitingJob :=
  LinearOrder.lift'
    (fun w : WaitingJob ↦ toLex (w.deadline, toLex (w.id, w.release)))
    fun _ _ h ↦ by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      exact WaitingJob.ext h.2.1 h.2.2 h.1

/-- The EDF order compares deadlines first. -/
theorem waitingJob_deadline_le_of_le {a b : WaitingJob} (h : a ≤ b) : a.deadline ≤ b.deadline := by
  change toLex (a.deadline, toLex (a.id, a.release)) ≤
    toLex (b.deadline, toLex (b.id, b.release)) at h
  rcases Prod.Lex.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Record of a batch `X` produced by Algorithm `alg: main`, equipped with its critical job `j*`,
earliest arrival time `τ'_X = min_{j ∈ J(X)} r_j`, left endpoint of `Ĩ(X) = [tildeLo, τ(X)]`, and
charged job set `S̃(X)`. -/
@[ext]
structure BatchRecord where
  /-- Executed batch `X = (J(X), t(X), τ(X))`. -/
  batch : Batch ℕ ℕ
  /-- Critical job `j* ∈ J(X)` with `d_{j*} = τ(X)`. -/
  critJob : ℕ
  /-- Earliest arrival time `τ'_X` among jobs in `J(X)`. -/
  minRelease : ℕ
  /-- Left endpoint of the charging interval `Ĩ(X) = [tildeLo, batch.time]`. -/
  tildeLo : ℕ
  /-- Invariant `tildeLo ≤ batch.time`. -/
  tildeLo_le_time : tildeLo ≤ batch.time
  /-- Charged job set `S̃(X)`. -/
  tildeS : Finset ℕ

/-- Project a `BatchRecord` to its `IntervalEntry` `(Ĩ(X), t(X), S̃(X))`. -/
def BatchRecord.toIntervalEntry (r : BatchRecord) : IntervalEntry ℕ where
  lo := r.tildeLo
  hi := r.batch.time
  lo_le_hi := r.tildeLo_le_time
  machineType := r.batch.machineType
  jobs := r.tildeS

/-- Internal causal state of Algorithm `alg: main`: waiting jobs `W` and chronological history
`history` of dispatched batch records. -/
@[ext]
structure MainState where
  /-- Currently waiting jobs `W`. -/
  waiting : Finset WaitingJob
  /-- Chronological list of dispatched batch records (earliest first, latest last). -/
  history : List BatchRecord

/-! ### Algorithm `alg: type` (`decideNextBatch`) and Algorithm `alg: main` (`mainPow2OnlineAlg`) -/

/-- Find the latest batch record of machine type `k` in chronological history `hist`. -/
def findLatestOfType (hist : List BatchRecord) (k : ℕ) : Option BatchRecord :=
  hist.reverse.find? fun r ↦ r.batch.machineType == k

/-- `findLatestOfType` on the empty history is `none`. -/
@[simp] theorem findLatestOfType_nil (k : ℕ) : findLatestOfType [] k = none := by rfl

/-- Appending one record `r` updates `findLatestOfType` at `r.batch.machineType`. -/
theorem findLatestOfType_append_singleton (hist : List BatchRecord) (r : BatchRecord) (k : ℕ) :
    findLatestOfType (hist ++ [r]) k =
      if r.batch.machineType = k then some r else findLatestOfType hist k := by
  unfold findLatestOfType
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
  by_cases h : r.batch.machineType = k
  · simp [h]
  · simp [h, beq_false_of_ne h]

/-- Bounded-fuel execution of the `while` loop in Algorithm `alg: type`: starting from `(k, lo)`
(representing interval `I_k = [lo, τ]`), while the latest batch `X_k` of type `k` in `hist` has
`lo ≤ τ(X_k)`, extend `lo ← min lo τ'_k` and increment `k ← k + 1`. -/
def decideTypeLoop (hist : List BatchRecord) :
    ℕ → ℕ → ℕ → Option BatchRecord → ℕ × ℕ × Option BatchRecord
  | 0, k, lo, prev => (k, lo, prev)
  | fuel + 1, k, lo, prev =>
    match findLatestOfType hist k with
    | some r =>
      if lo ≤ r.batch.time then
        decideTypeLoop hist fuel (k + 1) (min lo r.minRelease) (some r)
      else
        (k, lo, prev)
    | none => (k, lo, prev)

/-- Unfolding `decideTypeLoop` at `0` fuel. -/
theorem decideTypeLoop_zero (hist : List BatchRecord) (k lo : ℕ) (prev : Option BatchRecord) :
    decideTypeLoop hist 0 k lo prev = (k, lo, prev) := by rfl

/-- Unfolding `decideTypeLoop` at `fuel + 1`. -/
theorem decideTypeLoop_succ (hist : List BatchRecord) (fuel k lo : ℕ) (prev : Option BatchRecord) :
    decideTypeLoop hist (fuel + 1) k lo prev =
      match findLatestOfType hist k with
      | some r =>
        if lo ≤ r.batch.time then
          decideTypeLoop hist fuel (k + 1) (min lo r.minRelease) (some r)
        else (k, lo, prev)
      | none => (k, lo, prev) := by rfl

/-- Compute the earliest arrival time among a list of waiting jobs (with fallback `dflt`). -/
def minReleaseList (l : List WaitingJob) (dflt : ℕ) : ℕ :=
  l.foldl (fun acc w ↦ min acc w.release) dflt

/-- `minReleaseList` on the empty list returns the fallback. -/
@[simp] theorem minReleaseList_nil (dflt : ℕ) : minReleaseList [] dflt = dflt := by rfl

/-- `minReleaseList` on `w :: tl` folds `min dflt w.release`. -/
@[simp] theorem minReleaseList_cons (w : WaitingJob) (tl : List WaitingJob) (dflt : ℕ) :
    minReleaseList (w :: tl) dflt = minReleaseList tl (min dflt w.release) := by rfl

private theorem minReleaseList_le_dflt (l : List WaitingJob) (dflt : ℕ) :
    minReleaseList l dflt ≤ dflt := by
  unfold minReleaseList
  induction l generalizing dflt with
  | nil => exact le_rfl
  | cons w tl ih =>
    exact le_trans (ih (min dflt w.release)) (min_le_left _ _)

private theorem minReleaseList_le_mem (l : List WaitingJob) (dflt : ℕ) :
    ∀ w ∈ l, minReleaseList l dflt ≤ w.release := by
  unfold minReleaseList
  induction l generalizing dflt with
  | nil => intro _ hw; simp at hw
  | cons a tl ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | htl
    · exact le_trans (minReleaseList_le_dflt tl (min dflt w.release)) (min_le_right _ _)
    · exact ih (min dflt a.release) w htl

private theorem minReleaseList_exists (l : List WaitingJob) (dflt : ℕ) :
    minReleaseList l dflt = dflt ∨ ∃ w ∈ l, minReleaseList l dflt = w.release := by
  unfold minReleaseList
  induction l generalizing dflt with
  | nil => exact Or.inl rfl
  | cons a tl ih =>
    rcases ih (min dflt a.release) with heq | ⟨w, hw, heq⟩
    · rcases min_cases dflt a.release with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact Or.inl (heq.trans hmin)
      · exact Or.inr ⟨a, List.mem_cons_self, heq.trans hmin⟩
    · exact Or.inr ⟨w, List.mem_cons_of_mem a hw, heq⟩

/-- Algorithm `alg: type`: given time `τ`, waiting set `W`, critical job `jstar` (with
`jstar.release ≤ τ`), and chronological history `hist`, returns the remaining waiting set `W'` and
the newly constructed `BatchRecord`. -/
def decideNextBatch (M : Pow2MachineSpec) (τ : ℕ) (W : Finset WaitingJob)
    (jstar : WaitingJob) (hjstar_le : jstar.release ≤ τ) (hist : List BatchRecord) :
    Finset WaitingJob × BatchRecord :=
  let res := decideTypeLoop hist (hist.length + 1) 0 jstar.release none
  let k := res.1
  let lo := res.2.1
  let prev := res.2.2
  have hlo_le : lo ≤ jstar.release := by
    have hmono : ∀ fuel k₀ lo₀ prev₀, (decideTypeLoop hist fuel k₀ lo₀ prev₀).2.1 ≤ lo₀ := by
      intro fuel
      induction fuel with
      | zero => intro _ _ _; exact le_rfl
      | succ f ih =>
        intro k₀ lo₀ prev₀
        unfold decideTypeLoop
        cases findLatestOfType hist k₀ with
        | none => exact le_rfl
        | some r =>
          dsimp only
          split_ifs
          · exact le_trans (ih _ _ _) (min_le_left _ _)
          · exact le_rfl
    exact hmono (hist.length + 1) 0 jstar.release none
  let sortedW := W.sort (· ≤ ·)
  let taken := sortedW.take (M.capacity k)
  let Jstar := (taken.map WaitingJob.id).toFinset
  let W' := W \ taken.toFinset
  let minRel := minReleaseList taken jstar.release
  let tildeS := match prev with
    | none => {jstar.id}
    | some r_prev => insert jstar.id (r_prev.batch.jobs.erase r_prev.critJob)
  let newRec : BatchRecord :=
    { batch := ⟨Jstar, k, τ⟩
      critJob := jstar.id
      minRelease := minRel
      tildeLo := lo
      tildeLo_le_time := le_trans hlo_le hjstar_le
      tildeS := tildeS }
  (W', newRec)

/-- Semantic specification of `decideNextBatch` (remaining waiting set, batch, and `minRelease`). -/
theorem decideNextBatch_spec (M : Pow2MachineSpec) (τ : ℕ) (W : Finset WaitingJob)
    (jstar : WaitingJob) (h : jstar.release ≤ τ) (hist : List BatchRecord) :
    let k := (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).1
    let taken := (W.sort (· ≤ ·)).take (M.capacity k)
    (decideNextBatch M τ W jstar h hist).1 = W \ taken.toFinset ∧
    (decideNextBatch M τ W jstar h hist).2.batch =
      ⟨(taken.map WaitingJob.id).toFinset, k, τ⟩ ∧
    (decideNextBatch M τ W jstar h hist).2.minRelease = minReleaseList taken jstar.release := by
  exact ⟨rfl, rfl, rfl⟩

private theorem decideNextBatch_ssubset (M : Pow2MachineSpec) (τ : ℕ) {W : Finset WaitingJob}
    {jstar : WaitingJob} {rest : List WaitingJob} (hsort : W.sort (· ≤ ·) = jstar :: rest)
    (hrel : jstar.release ≤ τ) (hist : List BatchRecord) :
    (decideNextBatch M τ W jstar hrel hist).1 ⊂ W := by
  have hmW : jstar ∈ W := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact List.mem_cons_self)
  have hcp := M.capacity_pos (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).1
  have hmt : jstar ∈ (W.sort (· ≤ ·)).take
      (M.capacity (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).1) := by
    rw [hsort]
    cases hc : M.capacity (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).1
    · omega
    · exact List.mem_cons_self
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.sdiff_subset, fun heq ↦
      (Finset.mem_sdiff.mp (heq ▸ hmW)).2 (List.mem_toFinset.mpr hmt)⟩

/-- Inner `while` loop of Algorithm `alg: main` at time slot `τ`: while the earliest-deadline job
`jstar` in `W` has `jstar.deadline = τ` (and `jstar.release ≤ τ`), dispatch a batch via Algorithm
`alg: type`, append it to `hist`, and remove its jobs from `W`. -/
def mainDispatchAt (M : Pow2MachineSpec) (τ : ℕ) (W : Finset WaitingJob)
    (hist : List BatchRecord) : Finset WaitingJob × List BatchRecord :=
  match _hsort : W.sort (· ≤ ·) with
  | [] => (W, hist)
  | jstar :: _rest =>
    if hdue : jstar.deadline = τ ∧ jstar.release ≤ τ then
      let res := decideNextBatch M τ W jstar hdue.2 hist
      mainDispatchAt M τ res.1 (hist ++ [res.2])
    else
      (W, hist)
termination_by W.card
decreasing_by
  exact Finset.card_lt_card (decideNextBatch_ssubset M τ _hsort hdue.2 hist)

/-- Unfolding `mainDispatchAt` when `W = ∅`. -/
@[simp] theorem mainDispatchAt_empty (M : Pow2MachineSpec) (τ : ℕ) (hist : List BatchRecord) :
    mainDispatchAt M τ ∅ hist = (∅, hist) := by
  unfold mainDispatchAt
  split
  · rfl
  · rename_i _ _ hs; simp at hs

/-- Unfolding `mainDispatchAt` when the EDF-minimum job `jstar` is due at `τ`. -/
theorem mainDispatchAt_cons_due {M : Pow2MachineSpec} {τ : ℕ} {W : Finset WaitingJob}
    {hist : List BatchRecord} {jstar : WaitingJob} {rest : List WaitingJob}
    (hsort : W.sort (· ≤ ·) = jstar :: rest)
    (hdue : jstar.deadline = τ ∧ jstar.release ≤ τ) :
    mainDispatchAt M τ W hist =
      let res := decideNextBatch M τ W jstar hdue.2 hist
      mainDispatchAt M τ res.1 (hist ++ [res.2]) := by
  conv_lhs => unfold mainDispatchAt
  split
  · rename_i hs; rw [hsort] at hs; cases hs
  · rename_i j' _ hs
    rw [hsort] at hs
    cases hs
    simp [hdue]

/-- Unfolding `mainDispatchAt` when no job in `W` has deadline `τ`. -/
theorem mainDispatchAt_of_no_due {M : Pow2MachineSpec} {τ : ℕ} {W : Finset WaitingJob}
    {hist : List BatchRecord} (hno : ∀ w ∈ W, w.deadline ≠ τ) :
    mainDispatchAt M τ W hist = (W, hist) := by
  conv_lhs => unfold mainDispatchAt
  split
  · rfl
  · rename_i jstar _ hsort
    have hjW : jstar ∈ W := (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact List.mem_cons_self)
    have hne := hno jstar hjW
    simp [hne]

/-- `mainDispatchAt` only appends records to `hist`. -/
theorem mainDispatchAt_prefix (M : Pow2MachineSpec) (τ : ℕ) (W : Finset WaitingJob)
    (hist : List BatchRecord) : hist <+: (mainDispatchAt M τ W hist).2 := by
  induction W using Finset.strongInduction generalizing hist with
  | H W ih =>
    conv_rhs => unfold mainDispatchAt
    split
    · exact List.prefix_refl _
    · rename_i jstar _ hsort
      split_ifs with hdue
      · exact (List.prefix_append _ _).trans
          (ih _ (decideNextBatch_ssubset M τ hsort hdue.2 hist) _)
      · exact List.prefix_refl _

private theorem mainDispatchAt_new_time_eq (M : Pow2MachineSpec) (τ : ℕ) :
    ∀ (W : Finset WaitingJob) (hist : List BatchRecord),
      ∀ r ∈ (mainDispatchAt M τ W hist).2.drop hist.length, r.batch.time = τ := by
  intro W hist
  unfold mainDispatchAt
  split
  · intro r hr; simp at hr
  · rename_i jstar rest hsort
    split_ifs with hdue
    · have hcard_lt := Finset.card_lt_card (decideNextBatch_ssubset M τ hsort hdue.2 hist)
      have hih := mainDispatchAt_new_time_eq M τ
        (decideNextBatch M τ W jstar hdue.2 hist).1
        (hist ++ [(decideNextBatch M τ W jstar hdue.2 hist).2])
      obtain ⟨tail, htail⟩ := mainDispatchAt_prefix M τ
        (decideNextBatch M τ W jstar hdue.2 hist).1
        (hist ++ [(decideNextBatch M τ W jstar hdue.2 hist).2])
      intro r hr
      rw [← htail] at hr hih
      simp only [List.append_assoc, List.drop_left, List.cons_append, List.nil_append,
        List.mem_cons] at hr
      rcases hr with rfl | hrtail
      · rfl
      · apply hih r
        have hl : (hist ++ [(decideNextBatch M τ W jstar hdue.2 hist).2]).length =
            hist.length + 1 := by simp
        simpa [hl] using hrtail
    · intro r hr; simp at hr
termination_by W => W.card

/-- Algorithm `alg: main` as a causal deterministic `OnlineAlgorithm ℕ` for normalized machine
specifications `Pow2MachineSpec`. -/
@[expose]
def mainPow2OnlineAlg (M : Pow2MachineSpec) : OnlineAlgorithm ℕ where
  State := MainState
  init := ⟨∅, []⟩
  step st τ arrivals :=
    let newJobs : Finset WaitingJob := arrivals.image fun p ↦ ⟨p.1, τ, p.2⟩
    let W' := st.waiting ∪ newJobs
    let res := mainDispatchAt M τ W' st.history
    let newRecs := res.2.drop st.history.length
    (⟨res.1, res.2⟩, newRecs.map BatchRecord.batch)
  time_eq st τ arrivals X hX := by
    dsimp only at hX
    rcases List.mem_map.mp hX with ⟨r, hr, rfl⟩
    exact mainDispatchAt_new_time_eq M τ _ st.history r hr

/-- Initial state of `mainPow2OnlineAlg M` has empty waiting set and empty history. -/
theorem mainPow2OnlineAlg_init (M : Pow2MachineSpec) :
    (mainPow2OnlineAlg M).init = (⟨∅, []⟩ : MainState) := by rfl

/-- Single-step transition of `mainPow2OnlineAlg M` at time `τ`. -/
theorem mainPow2OnlineAlg_step (M : Pow2MachineSpec) (st : MainState) (τ : ℕ)
    (arrivals : Finset (ℕ × ℕ)) :
    (mainPow2OnlineAlg M).step st τ arrivals =
      let newJobs : Finset WaitingJob := arrivals.image fun p ↦ ⟨p.1, τ, p.2⟩
      let res := mainDispatchAt M τ (st.waiting ∪ newJobs) st.history
      (⟨res.1, res.2⟩, (res.2.drop st.history.length).map BatchRecord.batch) := by rfl

/-- Retrieve the full chronological `BatchRecord` list produced by running `mainPow2OnlineAlg M`
through time `T`. -/
def mainPow2RecordsUntil (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (T : ℕ) :
    List BatchRecord :=
  ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J) T).1.history

/-- Retrieve the full chronological `BatchRecord` list produced by running `mainPow2OnlineAlg M`
on `(job, J)` through `maxDeadline job J`. -/
def mainPow2Records (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) : List BatchRecord :=
  mainPow2RecordsUntil M job J (maxDeadline job J)

/-- `mainPow2Records` equals the final `history` of `mainPow2OnlineAlg M` at `maxDeadline job J`. -/
theorem mainPow2Records_eq (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    mainPow2Records M job J =
      ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J) (maxDeadline job J)).1.history := by
  rfl

/-- Interval assignment `{(Ĩ(X), t(X), S̃(X))}_{X ∈ 𝒳}` produced by Algorithm `alg: main`. -/
def mainPow2Assignment (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    List (IntervalEntry ℕ) :=
  (mainPow2Records M job J).map BatchRecord.toIntervalEntry

/-! ### Analysis of `findLatestOfType` and `decideTypeLoop` -/

/-- Index-level characterization of `findLatestOfType`: returns the largest index `idx`
in `hist` whose machine type equals `k`. -/
private theorem findLatestOfType_spec {hist : List BatchRecord} {k : ℕ} {r : BatchRecord}
    (h : findLatestOfType hist k = some r) :
    ∃ idx : Fin hist.length, hist[idx] = r ∧ r.batch.machineType = k ∧
      ∀ idx' : Fin hist.length, hist[idx'].batch.machineType = k → idx'.val ≤ idx.val := by
  unfold findLatestOfType at h
  obtain ⟨hpred, l₁, l₂, hrev_eq, hnone⟩ := List.find?_eq_some_iff_append.mp h
  have htype : r.batch.machineType = k := beq_iff_eq.mp hpred
  have hlen_sum : l₁.length + 1 + l₂.length = hist.length := by
    have := congrArg List.length hrev_eq
    simp only [List.length_reverse, List.length_append, List.length_cons] at this
    omega
  have hidx_lt : l₂.length < hist.length := by omega
  refine ⟨⟨l₂.length, hidx_lt⟩, ?_, htype, ?_⟩
  · have hrev_get : hist.reverse[l₁.length]'(by rw [hrev_eq]; simp) = r := by
      simp [hrev_eq]
    rw [List.getElem_reverse] at hrev_get
    have hrev_idx : hist.length - 1 - l₁.length = l₂.length := by omega
    simpa [hrev_idx] using hrev_get
  · intro idx' htype'
    by_contra hgt
    have hnotle : l₂.length < idx'.val := Nat.lt_of_not_ge hgt
    have hpos : hist.length - 1 - idx'.val < l₁.length := by omega
    have hmem_l₁ : hist[idx'] ∈ l₁ := by
      have hrev_idx : hist.reverse[hist.length - 1 - idx'.val]'(by
          rw [List.length_reverse]; omega) = hist[idx'] := by
        rw [List.getElem_reverse]
        congr 1; omega
      have hget_l₁ : (l₁ ++ r :: l₂)[hist.length - 1 - idx'.val]'(by
          rw [← hrev_eq, List.length_reverse]; omega) = l₁[hist.length - 1 - idx'.val]'hpos :=
        List.getElem_append_left hpos
      have heq : hist[idx'] = l₁[hist.length - 1 - idx'.val]'hpos := by
        rw [← hrev_idx]
        simpa [hrev_eq] using hget_l₁
      rw [heq]
      exact List.getElem_mem _
    exact absurd (beq_iff_eq.mpr htype') (by simpa using hnone _ hmem_l₁)

private theorem findLatestOfType_none {hist : List BatchRecord} {k : ℕ}
    (h : findLatestOfType hist k = none) :
    ∀ r ∈ hist, r.batch.machineType ≠ k := by
  unfold findLatestOfType at h
  intro r hr htype
  have hmem : r ∈ hist.reverse := List.mem_reverse.mpr hr
  have hf := List.find?_eq_none.mp h r hmem
  exact hf (beq_iff_eq.mpr htype)

/-- Maximality of `findLatestOfType` with respect to execution time under chronological order. -/
private theorem findLatestOfType_max_time {hist : List BatchRecord}
    (hmono : hist.Pairwise (fun r₁ r₂ ↦ r₁.batch.time ≤ r₂.batch.time))
    {k : ℕ} {r : BatchRecord} (h : findLatestOfType hist k = some r) :
    ∀ r' ∈ hist, r'.batch.machineType = k → r'.batch.time ≤ r.batch.time := by
  obtain ⟨idx, hidx, _, hmax⟩ := findLatestOfType_spec h
  intro r' hr' htype'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
  have hle := hmax ⟨j, hj⟩ htype'
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · have : hist[j] = r := by subst heq; exact hidx
    rw [this]
  · rw [← hidx]
    exact (List.pairwise_iff_getElem.mp hmono) j idx.val hj idx.isLt hlt

/-- Specification predicate for `decideTypeLoop` (avoiding dependent-motive rewrites). -/
private def DecideTypeSpec (hist : List BatchRecord) (k₀ lo₀ : ℕ) (prev₀ : Option BatchRecord)
    (res : ℕ × ℕ × Option BatchRecord) : Prop :=
  k₀ ≤ res.1 ∧
  res.2.1 ≤ lo₀ ∧
  (∀ r ∈ hist, r.batch.machineType = res.1 → r.batch.time < res.2.1) ∧
  (res.1 = k₀ → res.2.1 = lo₀ ∧ res.2.2 = prev₀) ∧
  ∃ (loOf : ℕ → ℕ) (idxOf : ∀ ℓ, k₀ ≤ ℓ → ℓ < res.1 → Fin hist.length),
    loOf k₀ = lo₀ ∧
    loOf res.1 = res.2.1 ∧
    (∀ ℓ (h1 : k₀ ≤ ℓ) (h2 : ℓ < res.1),
      hist[idxOf ℓ h1 h2].batch.machineType = ℓ ∧
      loOf ℓ ≤ hist[idxOf ℓ h1 h2].batch.time ∧
      loOf (ℓ + 1) = min (loOf ℓ) hist[idxOf ℓ h1 h2].minRelease) ∧
    (∀ hgt : k₀ < res.1,
      res.2.2 = some hist[idxOf (res.1 - 1) (by omega) (by omega)])

/-- Structural specification of `decideTypeLoop`: when given fuel `≥ hist.length + 1 - k₀`, the
loop never runs out of fuel, exits cleanly with no type-`k` batch at time `≥ lo`, and produces
a chain of witness indices `idxOf ℓ` (`k₀ ≤ ℓ < k`) with nested left endpoints `loOf ℓ`. -/
private theorem decideTypeLoop_spec (hist : List BatchRecord)
    (hmono : hist.Pairwise (fun r₁ r₂ ↦ r₁.batch.time ≤ r₂.batch.time)) :
    ∀ (fuel k₀ lo₀ : ℕ) (prev₀ : Option BatchRecord),
      hist.length + 1 ≤ fuel + k₀ →
      (∀ ℓ < k₀, ∃ r ∈ hist, r.batch.machineType = ℓ) →
      DecideTypeSpec hist k₀ lo₀ prev₀ (decideTypeLoop hist fuel k₀ lo₀ prev₀) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k₀ lo₀ prev₀ hfuel hprev_types
    exfalso
    have hsub : Finset.range k₀ ⊆ (hist.map fun r ↦ r.batch.machineType).toFinset := by
      intro ℓ hℓ
      obtain ⟨r, hr, rfl⟩ := hprev_types ℓ (Finset.mem_range.mp hℓ)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
    have hcard := Finset.card_le_card hsub
    have hle := List.toFinset_card_le (hist.map fun r ↦ r.batch.machineType)
    simp only [Finset.card_range, List.length_map] at hcard hle
    omega
  | succ f ih =>
    intro k₀ lo₀ prev₀ hfuel hprev_types
    cases hfind : findLatestOfType hist k₀ with
    | none =>
      have hres : decideTypeLoop hist (f + 1) k₀ lo₀ prev₀ = (k₀, lo₀, prev₀) := by
        simp [decideTypeLoop, hfind]
      rw [hres]
      refine ⟨le_rfl, le_rfl, ?_, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ lo₀,
        fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), rfl, rfl,
        fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _),
        fun hgt ↦ absurd hgt (lt_irrefl _)⟩
      intro r hr htype
      exact absurd htype (findLatestOfType_none hfind r hr)
    | some r₀ =>
      by_cases hle : lo₀ ≤ r₀.batch.time
      · have hres : decideTypeLoop hist (f + 1) k₀ lo₀ prev₀ =
            decideTypeLoop hist f (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀) := by
          simp [decideTypeLoop, hfind, hle]
        rw [hres]
        obtain ⟨idx₀, hidx₀, htype₀, _⟩ := findLatestOfType_spec hfind
        have hprev' : ∀ ℓ < k₀ + 1, ∃ r ∈ hist, r.batch.machineType = ℓ := by
          intro ℓ hℓ
          rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
          · exact hprev_types ℓ hlt
          · exact ⟨r₀, hidx₀ ▸ List.getElem_mem _, htype₀⟩
        obtain ⟨hk_ge, hlo_le, hexit, heq_base, loOf', idxOf', hlo_k1, hlo_end, hstep',
            hprev_eq'⟩ :=
          ih (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀) (by omega) hprev'
        refine ⟨by omega, le_trans hlo_le (min_le_left _ _), hexit, fun h ↦ absurd h (by omega), ?_⟩
        refine ⟨fun ℓ ↦ if ℓ = k₀ then lo₀ else loOf' ℓ,
          fun ℓ h1 h2 ↦ if hℓ : ℓ = k₀ then idx₀ else idxOf' ℓ (by omega) h2, ?_, ?_, ?_, ?_⟩
        · simp
        · simp [show (decideTypeLoop hist f (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀)).1 ≠ k₀ by
            omega, hlo_end]
        · intro ℓ h1 h2
          by_cases hℓ : ℓ = k₀
          · subst hℓ
            simp only [↓reduceDIte, ↓reduceIte, hidx₀, htype₀,
              show ¬ (ℓ + 1 = ℓ) by omega, hlo_k1]
            exact ⟨trivial, hle, trivial⟩
          · simp only [hℓ, ↓reduceDIte, ↓reduceIte, show ¬ (ℓ + 1 = k₀) by omega]
            exact hstep' ℓ (by omega) h2
        · intro hgt
          by_cases h1 :
              (decideTypeLoop hist f (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀)).1 = k₀ + 1
          · have hsub :
                (decideTypeLoop hist f (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀)).1 - 1 = k₀ := by
              omega
            simp only [hsub, ↓reduceDIte, hidx₀]
            exact (heq_base h1).2
          · have hsub :
                (decideTypeLoop hist f (k₀ + 1) (min lo₀ r₀.minRelease) (some r₀)).1 - 1 ≠ k₀ := by
              omega
            simp only [hsub, ↓reduceDIte]
            exact hprev_eq' (by omega)
      · have hres : decideTypeLoop hist (f + 1) k₀ lo₀ prev₀ = (k₀, lo₀, prev₀) := by
          simp [decideTypeLoop, hfind, hle]
        rw [hres]
        refine ⟨le_rfl, le_rfl, ?_, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ lo₀,
          fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _), rfl, rfl,
          fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _),
          fun hgt ↦ absurd hgt (lt_irrefl _)⟩
        intro r hr htype
        have hmax := findLatestOfType_max_time hmono hfind r hr htype
        dsimp only
        omega

/-! ### Main Trace Invariant & Step Preservation -/

/-- Comprehensive invariant maintained by Algorithm `alg: main` before and after every batch
dispatch at time slot `τ`. -/
structure MainInnerInv (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ)
    (W : Finset WaitingJob) (hist : List BatchRecord) : Prop where
  /-- Waiting records come from `J`, carry true release/deadline, and are active at `τ`. -/
  waiting_mem : ∀ w ∈ W, w.id ∈ J ∧ w.release = (job w.id).release ∧
    w.deadline = (job w.id).deadline ∧ (job w.id).release ≤ τ ∧ τ ≤ (job w.id).deadline
  /-- Every job in `J` arriving at or before `τ` is either waiting in `W` or already scheduled. -/
  waiting_or_done : ∀ j ∈ J, (job j).release ≤ τ →
    (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ W ∨ ∃ r ∈ hist, j ∈ r.batch.jobs
  /-- No waiting job has already been scheduled. -/
  waiting_disjoint_done : ∀ w ∈ W, ∀ r ∈ hist, w.id ∉ r.batch.jobs
  /-- Scheduled batches form a valid schedule for the completed jobs arriving at or before `τ`. -/
  valid_done : IsValidSchedule M.capacity job
    (J.filter fun j ↦ (job j).release ≤ τ ∧
      (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ W)
    (hist.map BatchRecord.batch)
  /-- Every dispatched batch executed at time `≤ τ`. -/
  time_le : ∀ r ∈ hist, r.batch.time ≤ τ
  /-- Batch execution times are chronologically non-decreasing. -/
  time_mono : hist.Pairwise (fun r₁ r₂ ↦ r₁.batch.time ≤ r₂.batch.time)
  /-- Each batch contains its critical job, whose deadline equals the batch execution time. -/
  crit_mem : ∀ r ∈ hist, r.critJob ∈ r.batch.jobs ∧ (job r.critJob).deadline = r.batch.time
  /-- `minRelease` lower-bounds the release time of every job in the batch. -/
  minRelease_le : ∀ r ∈ hist, ∀ j ∈ r.batch.jobs, r.minRelease ≤ (job j).release
  /-- `minRelease` is attained by some job in the batch. -/
  exists_minRelease : ∀ r ∈ hist, ∃ j ∈ r.batch.jobs, (job j).release = r.minRelease
  /-- EDF property: if job `j ∈ J` was available when `hist[i]` ran and is still waiting or
  scheduled in a later batch `hist[m]` (`i < m`), then `hist[i]` is full and every job in
  `hist[i]` has deadline `≤ d_j`. -/
  edf_property : ∀ (i : Fin hist.length) (j : ℕ), j ∈ J →
    (job j).release ≤ hist[i].batch.time →
    ((⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ W ∨
      ∃ m : Fin hist.length, i.val < m.val ∧ j ∈ hist[m].batch.jobs) →
    hist[i].batch.jobs.card = M.capacity hist[i].batch.machineType ∧
      ∀ j' ∈ hist[i].batch.jobs, (job j').deadline ≤ (job j).deadline
  /-- Charged sets are subsets of `J`. -/
  tildeS_subset : ∀ r ∈ hist, r.tildeS ⊆ J
  /-- Condition (1) of `IsValidIntervalAssignment`. -/
  cond1 : ∀ r ∈ hist, r.tildeS.card = intervalTargetCard M r.batch.machineType
  /-- Condition (2) of `IsValidIntervalAssignment`. -/
  cond2 : ∀ r ∈ hist, ∀ j ∈ r.tildeS, r.tildeLo ≤ (job j).release ∧ (job j).deadline ≤ r.batch.time
  /-- Condition (3) of `IsValidIntervalAssignment` (strict chronological separation). -/
  cond3 : hist.Pairwise (fun r₁ r₂ ↦ r₁.batch.machineType = r₂.batch.machineType →
    r₁.batch.time < r₂.tildeLo)
  /-- Charging provenance for Condition (4): every `j ∈ r.tildeS` is either `r.critJob` or a
  non-critical job of some batch of type `t(r) - 1`. -/
  tildeS_owner : ∀ r ∈ hist, ∀ j ∈ r.tildeS,
    j = r.critJob ∨ (0 < r.batch.machineType ∧
      ∃ r' ∈ hist, r'.batch.machineType = r.batch.machineType - 1 ∧
        j ∈ r'.batch.jobs ∧ j ≠ r'.critJob)
  /-- Every batch of type `k > 0` has `B_{k - 1} + 1 ≤ J.card` (for the `O(log n)` type bound). -/
  type_card_bound : ∀ r ∈ hist, 0 < r.batch.machineType →
    M.capacity (r.batch.machineType - 1) < J.card

/-- Exact dichotomy for the nested interval `I_m = [loOf m, τ]`: any `t ∈ [loOf m, τ]` either lies
in `I_0 = [rStar, τ]` or lies in `[τ'_μ, τ_μ]` for some `μ < m`. -/
private theorem interval_chain_mem {hist : List BatchRecord} {k rStar τ : ℕ}
    {loOf : ℕ → ℕ} {idxOf : ∀ ℓ, 0 ≤ ℓ → ℓ < k → Fin hist.length}
    (hlo0 : loOf 0 = rStar)
    (hstep : ∀ ℓ (h1 : 0 ≤ ℓ) (h2 : ℓ < k),
      hist[idxOf ℓ h1 h2].batch.machineType = ℓ ∧
      loOf ℓ ≤ hist[idxOf ℓ h1 h2].batch.time ∧
      loOf (ℓ + 1) = min (loOf ℓ) hist[idxOf ℓ h1 h2].minRelease) :
    ∀ (m : ℕ) (hm : m ≤ k), ∀ t : ℕ, loOf m ≤ t → t ≤ τ →
      (rStar ≤ t ∧ t ≤ τ) ∨
      ∃ (μ : ℕ) (hμ : μ < m),
        hist[idxOf μ (Nat.zero_le _) (lt_of_lt_of_le hμ hm)].minRelease ≤ t ∧
        t ≤ hist[idxOf μ (Nat.zero_le _) (lt_of_lt_of_le hμ hm)].batch.time := by
  intro m
  induction m with
  | zero =>
    intro _ t hlo hhi
    exact Or.inl ⟨hlo0 ▸ hlo, hhi⟩
  | succ m ih =>
    intro hm t hlo hhi
    obtain ⟨_, hτm_ge, hlo_next⟩ := hstep m (Nat.zero_le _) (by omega)
    rw [hlo_next] at hlo
    by_cases hge : loOf m ≤ t
    · rcases ih (by omega) t hge hhi with h0 | ⟨μ, hμ, h1, h2⟩
      · exact Or.inl h0
      · exact Or.inr ⟨μ, Nat.lt_succ_of_lt hμ, h1, h2⟩
    · -- Since `t < loOf m ≤ τ(X_m)` and `min (loOf m) τ'_m ≤ t`, we must have `τ'_m ≤ t ≤ τ(X_m)`.
      have hmin : hist[idxOf m (Nat.zero_le _) (by omega)].minRelease ≤ t := by omega
      exact Or.inr ⟨m, Nat.lt_succ_self m, hmin, by omega⟩

/-- Helper for `mainInnerInv_step`: establishes Conditions (1), (2), (3), provenance, and the
type-index cardinality bound for the newly created batch record `rec`. -/
private theorem mainInnerInv_step_cond12 (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ)
    (τ : ℕ) {W : Finset WaitingJob} {hist : List BatchRecord} (hinv : MainInnerInv M job J τ W hist)
    {jstar : WaitingJob} {rest : List WaitingJob}
    (hsort : W.sort (· ≤ ·) = jstar :: rest)
    (hdue : jstar.deadline = τ ∧ jstar.release ≤ τ) :
    let r_new := (decideNextBatch M τ W jstar hdue.2 hist).2
    (∀ r ∈ hist, r.batch.machineType = r_new.batch.machineType → r.batch.time < r_new.tildeLo) ∧
    r_new.tildeS ⊆ J ∧
    r_new.tildeS.card = intervalTargetCard M r_new.batch.machineType ∧
    (∀ j ∈ r_new.tildeS,
      r_new.tildeLo ≤ (job j).release ∧ (job j).deadline ≤ r_new.batch.time) ∧
    (∀ j ∈ r_new.tildeS, j = r_new.critJob ∨ (0 < r_new.batch.machineType ∧
      ∃ r' ∈ hist, r'.batch.machineType = r_new.batch.machineType - 1 ∧
        j ∈ r'.batch.jobs ∧ j ≠ r'.critJob)) ∧
    (0 < r_new.batch.machineType → M.capacity (r_new.batch.machineType - 1) < J.card) := by
  set dt := decideTypeLoop hist (hist.length + 1) 0 jstar.release none
  set k := dt.1
  set lo := dt.2.1
  set prev := dt.2.2
  obtain ⟨_, hlo_le_r, hexit, heq0, loOf, idxOf, hlo0, hlo_end, hstep, hprev_eq⟩ :=
    decideTypeLoop_spec hist hinv.time_mono (hist.length + 1) 0 jstar.release none
      (by omega) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  set sortedW := W.sort (· ≤ ·)
  set taken := sortedW.take (M.capacity k)
  set Jstar := (taken.map WaitingJob.id).toFinset
  set tildeS := match prev with
    | none => {jstar.id}
    | some r_prev => insert jstar.id (r_prev.batch.jobs.erase r_prev.critJob)
  set rec : BatchRecord := (decideNextBatch M τ W jstar hdue.2 hist).2
  have hrec_batch : rec.batch = ⟨Jstar, k, τ⟩ := rfl
  have hrec_lo : rec.tildeLo = lo := rfl
  have hrec_tildeS : rec.tildeS = tildeS := rfl
  have hjstar_W : jstar ∈ W :=
    (Finset.mem_sort (· ≤ ·)).mp (by change jstar ∈ sortedW; rw [hsort]; exact List.mem_cons_self)
  have hjstar_info := hinv.waiting_mem jstar hjstar_W
  -- Core inductive claim of Lemma `lem: cond-1-2` with same-time-slot minimal-index fix:
  -- For every `ℓ < k`, batch `X_ℓ = hist[idxOf ℓ]` is full and every job in `J(X_ℓ)` has `d_j ≤ τ`.
  have hchain_full : ∀ (ℓ : ℕ) (hℓ : ℓ < k),
      hist[idxOf ℓ (Nat.zero_le _) hℓ].batch.jobs.card = M.capacity ℓ ∧
      ∀ j ∈ hist[idxOf ℓ (Nat.zero_le _) hℓ].batch.jobs, (job j).deadline ≤ τ := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | ind ℓ ih =>
      intro hℓ
      set iℓ : Fin hist.length := idxOf ℓ (Nat.zero_le _) hℓ
      have htype_ℓ : hist[iℓ].batch.machineType = ℓ := (hstep ℓ (Nat.zero_le _) hℓ).1
      let P : ℕ → Prop := fun m ↦
        ∃ hm : m < k, m ≤ ℓ ∧
          hist[idxOf m (Nat.zero_le _) hm].batch.time = hist[iℓ].batch.time ∧
          (idxOf m (Nat.zero_le _) hm).val ≤ iℓ.val
      have hP_ex : ∃ m, P m := ⟨ℓ, hℓ, le_rfl, rfl, le_rfl⟩
      classical
      let m₀ : ℕ := Nat.find hP_ex
      obtain ⟨hm₀_k, hm₀_le, hm₀_time, hm₀_idx⟩ := Nat.find_spec hP_ex
      have hm₀_min : ∀ m < m₀, ¬ P m := fun m hm ↦ Nat.find_min hP_ex hm
      have hτm₀_lo : loOf m₀ ≤ hist[idxOf m₀ (Nat.zero_le _) hm₀_k].batch.time :=
        (hstep m₀ (Nat.zero_le _) hm₀_k).2.1
      have hτm₀_hi : hist[idxOf m₀ (Nat.zero_le _) hm₀_k].batch.time ≤ τ :=
        hinv.time_le _ (List.getElem_mem _)
      rcases interval_chain_mem hlo0 hstep m₀ (le_of_lt hm₀_k)
          hist[idxOf m₀ (Nat.zero_le _) hm₀_k].batch.time hτm₀_lo hτm₀_hi with
        ⟨hrstar_le, _⟩ | ⟨μ, hμ_lt, hmin_le, htime_le⟩
      · have hrel_le : (job jstar.id).release ≤ hist[iℓ].batch.time := by
          rw [← hjstar_info.2.1, ← hm₀_time]; exact hrstar_le
        have hw_mem :
            (⟨jstar.id, (job jstar.id).release, (job jstar.id).deadline⟩ : WaitingJob) ∈ W := by
          convert hjstar_W using 1
          exact WaitingJob.ext rfl hjstar_info.2.1.symm hjstar_info.2.2.1.symm
        obtain ⟨hfull, hdl⟩ := hinv.edf_property iℓ jstar.id hjstar_info.1 hrel_le (Or.inl hw_mem)
        refine ⟨by rwa [htype_ℓ] at hfull, fun j hj ↦ ?_⟩
        have h1 := hdl j hj
        have h2 : (job jstar.id).deadline = τ := hjstar_info.2.2.1.symm.trans hdue.1
        omega
      · set iμ : Fin hist.length := idxOf μ (Nat.zero_le _) (lt_trans hμ_lt hm₀_k)
        have hm₀_time' : hist[idxOf m₀ (Nat.zero_le _) hm₀_k].batch.time = hist[iℓ].batch.time :=
          hm₀_time
        have htime_le' : hist[iℓ].batch.time ≤ hist[iμ].batch.time := hm₀_time' ▸ htime_le
        have hmin_le' : hist[iμ].minRelease ≤ hist[iℓ].batch.time := hm₀_time' ▸ hmin_le
        have hiℓ_lt_iμ : iℓ.val < iμ.val := by
          by_contra hnotlt
          have hiμ_le_iℓ : iμ.val ≤ iℓ.val := Nat.le_of_not_lt hnotlt
          have htime_μ_le : hist[iμ].batch.time ≤ hist[iℓ].batch.time := by
            rcases Nat.eq_or_lt_of_le hiμ_le_iℓ with heq | hlt
            · have : hist[iμ] = hist[iℓ] := by congr 1; exact Fin.ext heq
              rw [this]
            · exact (List.pairwise_iff_getElem.mp hinv.time_mono) iμ.val iℓ.val iμ.isLt iℓ.isLt hlt
          have htime_eq : hist[iμ].batch.time = hist[iℓ].batch.time :=
            le_antisymm htime_μ_le htime_le'
          exact hm₀_min μ hμ_lt ⟨lt_trans hμ_lt hm₀_k, by omega, htime_eq, hiμ_le_iℓ⟩
        obtain ⟨jμ, hjμ_mem, hjμ_rel⟩ := hinv.exists_minRelease hist[iμ] (List.getElem_mem _)
        have hjμ_J : jμ ∈ J := by
          have hsub := hinv.valid_done.subset hist[iμ].batch
            (List.mem_map.mpr ⟨hist[iμ], List.getElem_mem _, rfl⟩) hjμ_mem
          exact (Finset.mem_filter.mp hsub).1
        have hjμ_rel_le : (job jμ).release ≤ hist[iℓ].batch.time := hjμ_rel ▸ hmin_le'
        obtain ⟨hfull, hdl⟩ := hinv.edf_property iℓ jμ hjμ_J hjμ_rel_le
          (Or.inr ⟨iμ, hiℓ_lt_iμ, hjμ_mem⟩)
        have hih_μ := (ih μ (by omega) (lt_trans hμ_lt hm₀_k)).2 jμ hjμ_mem
        refine ⟨by rwa [htype_ℓ] at hfull, fun j hj ↦ le_trans (hdl j hj) hih_μ⟩
  refine ⟨fun r hr htype ↦ hexit r hr htype, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have hprev_none : prev = none := (heq0 hk0).2
    have hlo_eq : lo = jstar.release := (heq0 hk0).1
    have hts_eq : rec.tildeS = {jstar.id} := by simp [hrec_tildeS, tildeS, hprev_none]
    refine ⟨?_, ?_, ?_, ?_, fun h ↦ by simp [hrec_batch, hk0] at h⟩
    · rw [hts_eq]; exact Finset.singleton_subset_iff.mpr hjstar_info.1
    · simp [hts_eq, hrec_batch, hk0]
    · intro j hj
      rw [hts_eq, Finset.mem_singleton] at hj; subst hj
      rw [hrec_lo, hlo_eq, hrec_batch]
      exact ⟨le_of_eq hjstar_info.2.1, le_of_eq (hjstar_info.2.2.1.symm.trans hdue.1)⟩
    · intro j hj
      rw [hts_eq, Finset.mem_singleton] at hj
      exact Or.inl hj
  · have hk_sub_lt : k - 1 < dt.1 := by change k - 1 < k; omega
    set iprev : Fin hist.length := idxOf (k - 1) (Nat.zero_le _) hk_sub_lt
    have hprev_some : prev = some hist[iprev] := hprev_eq hkpos
    have hts_eq :
        rec.tildeS = insert jstar.id (hist[iprev].batch.jobs.erase hist[iprev].critJob) := by
      simp [hrec_tildeS, tildeS, hprev_some]
    have hprev_type : hist[iprev].batch.machineType = k - 1 :=
      (hstep (k - 1) (Nat.zero_le _) hk_sub_lt).1
    obtain ⟨hprev_full, hprev_dl⟩ := hchain_full (k - 1) (by omega)
    have hprev_crit := hinv.crit_mem hist[iprev] (List.getElem_mem _)
    have hjstar_not_prev : jstar.id ∉ hist[iprev].batch.jobs :=
      hinv.waiting_disjoint_done jstar hjstar_W hist[iprev] (List.getElem_mem _)
    have hprev_sub_J : hist[iprev].batch.jobs ⊆ J := fun j hj ↦
      (Finset.mem_filter.mp (hinv.valid_done.subset hist[iprev].batch
        (List.mem_map.mpr ⟨hist[iprev], List.getElem_mem _, rfl⟩) hj)).1
    have hlo_le_prev_minRel : lo ≤ hist[iprev].minRelease := by
      have hstep_k := (hstep (k - 1) (Nat.zero_le _) hk_sub_lt).2.2
      have hk_eq : k - 1 + 1 = k := by omega
      rw [hk_eq, hlo_end] at hstep_k
      change (decideTypeLoop hist (hist.length + 1) 0 jstar.release none).2.1 ≤ _
      rw [hstep_k]
      exact min_le_right _ _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hts_eq]
      exact Finset.insert_subset hjstar_info.1
        ((Finset.erase_subset _ _).trans hprev_sub_J)
    · rw [hts_eq, hrec_batch, intervalTargetCard_of_ne_zero M (by omega : k ≠ 0)]
      have hnotmem : jstar.id ∉ hist[iprev].batch.jobs.erase hist[iprev].critJob :=
        fun h ↦ hjstar_not_prev (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_erase_of_mem hprev_crit.1, hprev_full]
      have hpos := M.capacity_pos (k - 1)
      omega
    · intro j hj
      rw [hts_eq, Finset.mem_insert] at hj
      rcases hj with rfl | hj'
      · rw [hrec_lo, hrec_batch]
        exact ⟨le_trans hlo_le_r (le_of_eq hjstar_info.2.1),
          le_of_eq (hjstar_info.2.2.1.symm.trans hdue.1)⟩
      · have hj_prev : j ∈ hist[iprev].batch.jobs := Finset.mem_of_mem_erase hj'
        rw [hrec_lo, hrec_batch]
        exact ⟨le_trans hlo_le_prev_minRel
            (hinv.minRelease_le hist[iprev] (List.getElem_mem _) j hj_prev),
          hprev_dl j hj_prev⟩
    · intro j hj
      rw [hts_eq, Finset.mem_insert] at hj
      rcases hj with rfl | hj'
      · exact Or.inl rfl
      · rw [Finset.mem_erase] at hj'
        exact Or.inr ⟨hkpos, hist[iprev], List.getElem_mem _, hprev_type, hj'.2, hj'.1⟩
    · intro _
      have hsub_ins : insert jstar.id hist[iprev].batch.jobs ⊆ J :=
        Finset.insert_subset hjstar_info.1 hprev_sub_J
      have hcard := Finset.card_le_card hsub_ins
      rw [Finset.card_insert_of_notMem hjstar_not_prev, hprev_full] at hcard
      simpa [hrec_batch] using Nat.lt_of_succ_le hcard

/-- One step of the inner dispatch loop preserves `MainInnerInv` (incorporating the core proofs of
Lemma `lem: cond-1-2` and Proposition `prop: cond-3`). -/
private theorem mainInnerInv_step (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ)
    {W : Finset WaitingJob} {hist : List BatchRecord} (hinv : MainInnerInv M job J τ W hist)
    {jstar : WaitingJob} {rest : List WaitingJob}
    (hsort : W.sort (· ≤ ·) = jstar :: rest)
    (hdue : jstar.deadline = τ ∧ jstar.release ≤ τ) :
    let res := decideNextBatch M τ W jstar hdue.2 hist
    MainInnerInv M job J τ res.1 (hist ++ [res.2]) := by
  set dt := decideTypeLoop hist (hist.length + 1) 0 jstar.release none
  set k := dt.1
  set sortedW := W.sort (· ≤ ·)
  set taken := sortedW.take (M.capacity k)
  set Jstar := (taken.map WaitingJob.id).toFinset
  set W' := W \ taken.toFinset
  set minRel := minReleaseList taken jstar.release
  set rec : BatchRecord := (decideNextBatch M τ W jstar hdue.2 hist).2
  have hrec_batch : rec.batch = ⟨Jstar, k, τ⟩ := rfl
  have hrec_crit : rec.critJob = jstar.id := rfl
  have hrec_minRel : rec.minRelease = minRel := rfl
  have hW'_eq : (decideNextBatch M τ W jstar hdue.2 hist).1 = W' := rfl
  have hjstar_W : jstar ∈ W :=
    (Finset.mem_sort (· ≤ ·)).mp (by change jstar ∈ sortedW; rw [hsort]; exact List.mem_cons_self)
  have hjstar_info := hinv.waiting_mem jstar hjstar_W
  have hcap_pos : 1 ≤ M.capacity k := M.capacity_pos k
  have hjstar_taken : jstar ∈ taken := by
    simp only [taken, sortedW, hsort]
    cases hc : M.capacity k with
    | zero => omega
    | succ m => exact List.mem_cons_self
  have hjstar_Jstar : jstar.id ∈ Jstar :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨jstar, hjstar_taken, rfl⟩)
  have htaken_sub_W : ∀ w ∈ taken, w ∈ W := fun w hw ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hw)
  have hW_nodup_id : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁.id = w₂.id → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hid
    have h1 := hinv.waiting_mem w₁ hw₁
    have h2 := hinv.waiting_mem w₂ hw₂
    exact WaitingJob.ext hid (by rw [h1.2.1, h2.2.1, hid]) (by rw [h1.2.2.1, h2.2.2.1, hid])
  have htaken_nodup : taken.Nodup :=
    (Finset.sort_nodup W (· ≤ ·)).sublist (List.take_sublist _ _)
  have htaken_ids_nodup : (taken.map WaitingJob.id).Nodup := by
    rw [List.nodup_map_iff_inj_on htaken_nodup]
    intro w₁ hw₁ w₂ hw₂ hid
    exact hW_nodup_id w₁ (htaken_sub_W w₁ hw₁) w₂ (htaken_sub_W w₂ hw₂) hid
  have hJstar_card : Jstar.card = taken.length := by
    rw [List.toFinset_card_of_nodup htaken_ids_nodup, List.length_map]
  have hJstar_win : ∀ j ∈ Jstar, (job j).release ≤ τ ∧ τ ≤ (job j).deadline := by
    intro j hj
    rcases List.mem_map.mp (List.mem_toFinset.mp hj) with ⟨w, hw, rfl⟩
    exact ⟨(hinv.waiting_mem w (htaken_sub_W w hw)).2.2.2.1,
      (hinv.waiting_mem w (htaken_sub_W w hw)).2.2.2.2⟩
  have hcond := mainInnerInv_step_cond12 M job J τ hinv hsort hdue
  change (∀ r ∈ hist, r.batch.machineType = rec.batch.machineType → r.batch.time < rec.tildeLo) ∧
      rec.tildeS ⊆ J ∧
      rec.tildeS.card = intervalTargetCard M rec.batch.machineType ∧
      (∀ j ∈ rec.tildeS, rec.tildeLo ≤ (job j).release ∧ (job j).deadline ≤ rec.batch.time) ∧
      (∀ j ∈ rec.tildeS, j = rec.critJob ∨ (0 < rec.batch.machineType ∧
        ∃ r' ∈ hist, r'.batch.machineType = rec.batch.machineType - 1 ∧
          j ∈ r'.batch.jobs ∧ j ≠ r'.critJob)) ∧
      (0 < rec.batch.machineType → M.capacity (rec.batch.machineType - 1) < J.card) at hcond
  obtain ⟨hexit, hrec_cond12⟩ := hcond
  -- Now verify every field of `MainInnerInv M job J τ W' (hist ++ [rec])`!
  change MainInnerInv M job J τ W' (hist ++ [rec])
  revert hrec_batch hrec_crit hrec_minRel hexit hrec_cond12
  generalize rec = r_new
  clear rec hW'_eq
  intro hrec_batch hrec_crit hrec_minRel hexit hrec_cond12
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- waiting_mem
    intro w hw
    exact hinv.waiting_mem w (Finset.mem_sdiff.mp hw).1
  · -- waiting_or_done
    intro j hjJ hjr
    rcases hinv.waiting_or_done j hjJ hjr with hW | ⟨r, hr, hjr_mem⟩
    · by_cases htk : (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ taken.toFinset
      · right
        refine ⟨r_new, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
        rw [hrec_batch]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_toFinset.mp htk, rfl⟩)
      · left
        exact Finset.mem_sdiff.mpr ⟨hW, htk⟩
    · exact Or.inr ⟨r, List.mem_append_left _ hr, hjr_mem⟩
  · -- waiting_disjoint_done
    intro w hw r hr hmem
    rw [Finset.mem_sdiff] at hw
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.waiting_disjoint_done w hw.1 r hrold hmem
    · rw [List.mem_singleton] at hrnew; subst hrnew
      rw [hrec_batch] at hmem
      rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨w', hw', hid⟩
      have heq := hW_nodup_id w' (htaken_sub_W w' hw') w hw.1 hid
      subst heq
      exact hw.2 (List.mem_toFinset.mpr hw')
  · -- valid_done
    rw [List.map_append, List.map_singleton]
    have hdisj : Disjoint
        (J.filter fun j ↦ (job j).release ≤ τ ∧
          (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ W) Jstar := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_filter] at hj1
      rcases List.mem_map.mp (List.mem_toFinset.mp hj2) with ⟨w, hw, rfl⟩
      have hwW := htaken_sub_W w hw
      have hwi := hinv.waiting_mem w hwW
      have hw_eq : (⟨w.id, (job w.id).release, (job w.id).deadline⟩ : WaitingJob) = w :=
        WaitingJob.ext rfl hwi.2.1.symm hwi.2.2.1.symm
      exact hj1.2.2 (hw_eq ▸ hwW)
    have hunion : (J.filter fun j ↦ (job j).release ≤ τ ∧
        (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ W) ∪ Jstar =
        (J.filter fun j ↦ (job j).release ≤ τ ∧
          (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ W') := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, not_and, not_not, W']
      constructor
      · rintro (⟨hjJ, hjr, hnotW⟩ | hjS)
        · exact ⟨hjJ, hjr, fun hW ↦ absurd hW hnotW⟩
        · rcases List.mem_map.mp (List.mem_toFinset.mp hjS) with ⟨w, hw, rfl⟩
          have hwW := htaken_sub_W w hw
          have hwi := hinv.waiting_mem w hwW
          have hw_eq : (⟨w.id, (job w.id).release, (job w.id).deadline⟩ : WaitingJob) = w :=
            WaitingJob.ext rfl hwi.2.1.symm hwi.2.2.1.symm
          exact ⟨hwi.1, hwi.2.2.2.1, fun _ ↦ by rw [hw_eq]; exact List.mem_toFinset.mpr hw⟩
      · rintro ⟨hjJ, hjr, himp⟩
        by_cases hW : (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ W
        · right
          have htk := himp hW
          exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_toFinset.mp htk, rfl⟩)
        · exact Or.inl ⟨hjJ, hjr, hW⟩
    have hnew_val : IsValidSchedule M.capacity job Jstar [r_new.batch] := by
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX; rcases List.mem_singleton.mp hX with rfl
        rw [hrec_batch]
      · intro X hX; rcases List.mem_singleton.mp hX with rfl
        rw [hrec_batch, hJstar_card]; exact List.length_take_le _ _
      · intro X hX j hj; rcases List.mem_singleton.mp hX with rfl
        rw [hrec_batch] at hj ⊢; exact hJstar_win j hj
      · intro j hj; exact ⟨r_new.batch, List.mem_singleton_self _, by simpa [hrec_batch] using hj⟩
    rw [← hunion]
    exact hinv.valid_done.append hnew_val hdisj
  · -- time_le
    intro r hr
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.time_le r hrold
    · rw [List.mem_singleton] at hrnew; subst hrnew; rw [hrec_batch]
  · -- time_mono
    rw [List.pairwise_append]
    refine ⟨hinv.time_mono, List.pairwise_singleton _ _, ?_⟩
    intro r₁ hr₁ r₂ hr₂
    rw [List.mem_singleton] at hr₂; subst hr₂
    rw [hrec_batch]
    exact hinv.time_le r₁ hr₁
  · -- crit_mem
    intro r hr
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.crit_mem r hrold
    · rw [List.mem_singleton] at hrnew; subst hrnew
      rw [hrec_crit, hrec_batch]
      exact ⟨hjstar_Jstar, hjstar_info.2.2.1.symm.trans hdue.1⟩
  · -- minRelease_le
    intro r hr j hj
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.minRelease_le r hrold j hj
    · rw [List.mem_singleton] at hrnew; subst hrnew
      rw [hrec_batch] at hj
      rw [hrec_minRel]
      rcases List.mem_map.mp (List.mem_toFinset.mp hj) with ⟨w, hw, rfl⟩
      rw [← (hinv.waiting_mem w (htaken_sub_W w hw)).2.1]
      exact minReleaseList_le_mem taken jstar.release w hw
  · -- exists_minRelease
    intro r hr
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.exists_minRelease r hrold
    · rw [List.mem_singleton] at hrnew; subst hrnew
      rw [hrec_minRel, hrec_batch]
      rcases minReleaseList_exists taken jstar.release with heq | ⟨w, hw, heq⟩
      · exact ⟨jstar.id, hjstar_Jstar, hjstar_info.2.1.symm.trans heq.symm⟩
      · exact ⟨w.id, List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩),
          (hinv.waiting_mem w (htaken_sub_W w hw)).2.1.symm.trans heq.symm⟩
  · -- edf_property
    intro i j hjJ hj_rel hfuture
    by_cases hi_old : i.val < hist.length
    · have hi_eq : (hist ++ [r_new])[i] = hist[i.val]'hi_old := List.getElem_append_left hi_old
      rw [hi_eq] at hj_rel ⊢
      have hfut_old : (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ W ∨
          ∃ m : Fin hist.length, i.val < m.val ∧ j ∈ hist[m].batch.jobs := by
        rcases hfuture with hW' | ⟨m, hm_gt, hm_mem⟩
        · exact Or.inl (Finset.mem_sdiff.mp hW').1
        · by_cases hm_old : m.val < hist.length
          · have hget_m : (hist ++ [r_new])[m] = hist[m.val]'hm_old :=
              List.getElem_append_left hm_old
            rw [hget_m] at hm_mem
            exact Or.inr ⟨⟨m.val, hm_old⟩, hm_gt, hm_mem⟩
          · have hm_last : m.val = hist.length := by
              have := m.isLt; simp only [List.length_append, List.length_singleton] at this; omega
            have hget_last : (hist ++ [r_new])[m] = r_new := by
              rw [Fin.getElem_fin, List.getElem_append_right (by omega)]
              simp only [hm_last, Nat.sub_self, List.getElem_cons_zero]
            rw [hget_last, hrec_batch] at hm_mem
            rcases List.mem_map.mp (List.mem_toFinset.mp hm_mem) with ⟨w, hw, rfl⟩
            have hwW := htaken_sub_W w hw
            have hwi := hinv.waiting_mem w hwW
            have hw_eq : (⟨w.id, (job w.id).release, (job w.id).deadline⟩ : WaitingJob) = w :=
              WaitingJob.ext rfl hwi.2.1.symm hwi.2.2.1.symm
            exact Or.inl (hw_eq ▸ hwW)
      exact hinv.edf_property ⟨i.val, hi_old⟩ j hjJ hj_rel hfut_old
    · -- `i` is the newly appended batch `r_new` at index `hist.length`.
      have hi_last : i.val = hist.length := by
        have := i.isLt; simp only [List.length_append, List.length_singleton] at this; omega
      have hget_last : (hist ++ [r_new])[i] = r_new := by
        rw [Fin.getElem_fin, List.getElem_append_right (by omega)]
        simp only [hi_last, Nat.sub_self, List.getElem_cons_zero]
      rw [hget_last]
      have hj_W' : (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ W' := by
        rcases hfuture with hW' | ⟨m, hm_gt, _⟩
        · exact hW'
        · have := m.isLt; simp only [List.length_append, List.length_singleton] at this; omega
      rw [Finset.mem_sdiff] at hj_W'
      set wj : WaitingJob := ⟨j, (job j).release, (job j).deadline⟩
      have hwj_sort : wj ∈ sortedW := (Finset.mem_sort (· ≤ ·)).mpr hj_W'.1
      have hwj_not_taken : wj ∉ taken := fun h ↦ hj_W'.2 (List.mem_toFinset.mpr h)
      have hwj_drop : wj ∈ sortedW.drop (M.capacity k) := by
        have hmem_app : wj ∈ taken ++ sortedW.drop (M.capacity k) := by
          simpa [taken, List.take_append_drop] using hwj_sort
        exact (List.mem_append.mp hmem_app).resolve_left hwj_not_taken
      have hcap_le_len : M.capacity k ≤ sortedW.length := by
        by_contra hlt
        have hdrop_nil : sortedW.drop (M.capacity k) = [] :=
          List.drop_eq_nil_of_le (le_of_not_ge hlt)
        rw [hdrop_nil] at hwj_drop
        simp at hwj_drop
      refine ⟨?_, ?_⟩
      · rw [hrec_batch, hJstar_card, List.length_take, Nat.min_eq_left hcap_le_len]
      · intro j' hj'
        rw [hrec_batch] at hj'
        rcases List.mem_map.mp (List.mem_toFinset.mp hj') with ⟨w', hw', rfl⟩
        have hsorted : sortedW.Pairwise (· ≤ ·) := Finset.pairwise_sort W (· ≤ ·)
        have hpair_app : (taken ++ sortedW.drop (M.capacity k)).Pairwise (· ≤ ·) := by
          simpa [taken, List.take_append_drop] using hsorted
        have hle_w : w' ≤ wj := (List.pairwise_append.mp hpair_app).2.2 w' hw' wj hwj_drop
        have hdl_le := waitingJob_deadline_le_of_le hle_w
        have hwi' := hinv.waiting_mem w' (htaken_sub_W w' hw')
        simpa [wj, hwi'.2.2.1] using hdl_le
  · -- tildeS_subset
    intro r hr
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.tildeS_subset r hrold
    · rw [List.mem_singleton] at hrnew; subst hrnew; exact hrec_cond12.1
  · -- cond1
    intro r hr
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.cond1 r hrold
    · rw [List.mem_singleton] at hrnew; subst hrnew; exact hrec_cond12.2.1
  · -- cond2
    intro r hr j hj
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.cond2 r hrold j hj
    · rw [List.mem_singleton] at hrnew; subst hrnew; exact hrec_cond12.2.2.1 j hj
  · -- cond3
    rw [List.pairwise_append]
    refine ⟨hinv.cond3, List.pairwise_singleton _ _, ?_⟩
    intro r₁ hr₁ r₂ hr₂ htype_eq
    rw [List.mem_singleton] at hr₂; subst hr₂
    exact hexit r₁ hr₁ htype_eq
  · -- tildeS_owner
    intro r hr j hj
    rcases List.mem_append.mp hr with hrold | hrnew
    · rcases hinv.tildeS_owner r hrold j hj with hcrit | ⟨hpos, r', hr', ht', hmem', hne'⟩
      · exact Or.inl hcrit
      · exact Or.inr ⟨hpos, r', List.mem_append_left _ hr', ht', hmem', hne'⟩
    · rw [List.mem_singleton] at hrnew; subst hrnew
      rcases hrec_cond12.2.2.2.1 j hj with hcrit | ⟨hpos, r', hr', ht', hmem', hne'⟩
      · exact Or.inl hcrit
      · exact Or.inr ⟨hpos, r', List.mem_append_left _ hr', ht', hmem', hne'⟩
  · -- type_card_bound
    intro r hr hpos
    rcases List.mem_append.mp hr with hrold | hrnew
    · exact hinv.type_card_bound r hrold hpos
    · rw [List.mem_singleton] at hrnew; subst hrnew; exact hrec_cond12.2.2.2.2 hpos

/-- `mainDispatchAt` preserves `MainInnerInv`, extends `hist` as a prefix, and clears all jobs with
deadline `= τ`. -/
private theorem mainDispatchAt_inv (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ) :
    ∀ (W : Finset WaitingJob) (hist : List BatchRecord),
      MainInnerInv M job J τ W hist →
      let res := mainDispatchAt M τ W hist
      hist <+: res.2 ∧
      MainInnerInv M job J τ res.1 res.2 ∧
      ∀ w ∈ res.1, τ < w.deadline := by
  intro W hist hinv
  unfold mainDispatchAt
  split
  · rename_i hsort
    refine ⟨List.prefix_refl _, hinv, ?_⟩
    intro w hw
    have : w ∈ W.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hw
    rw [hsort] at this
    simp at this
  · rename_i jstar rest hsort
    split_ifs with hdue
    · have hstep := mainInnerInv_step M job J τ hinv hsort hdue
      have hcard_lt := Finset.card_lt_card (decideNextBatch_ssubset M τ hsort hdue.2 hist)
      obtain ⟨hpref, hinv', hstrict⟩ := mainDispatchAt_inv M job J τ
        (decideNextBatch M τ W jstar hdue.2 hist).1
        (hist ++ [(decideNextBatch M τ W jstar hdue.2 hist).2]) hstep
      exact ⟨(List.prefix_append _ _).trans hpref, hinv', hstrict⟩
    · refine ⟨List.prefix_refl _, hinv, ?_⟩
      intro w hw
      have hwi := hinv.waiting_mem w hw
      have hjstar_W : jstar ∈ W :=
        (Finset.mem_sort (· ≤ ·)).mp (by rw [hsort]; exact List.mem_cons_self)
      have hjstar_info := hinv.waiting_mem jstar hjstar_W
      have hjstar_rel_le : jstar.release ≤ τ := by
        rw [hjstar_info.2.1]; exact hjstar_info.2.2.2.1
      have hjstar_ne : jstar.deadline ≠ τ := fun h ↦ hdue ⟨h, hjstar_rel_le⟩
      have hjstar_gt : τ < jstar.deadline := by
        have := hjstar_info.2.2.1; have := hjstar_info.2.2.2.2; omega
      have hw_sort : w ∈ jstar :: rest := by rw [← hsort]; exact (Finset.mem_sort (· ≤ ·)).mpr hw
      rcases List.mem_cons.mp hw_sort with rfl | hrest
      · exact hjstar_gt
      · have hpair := Finset.pairwise_sort W (· ≤ ·)
        rw [hsort, List.pairwise_cons] at hpair
        have hle := waitingJob_deadline_le_of_le (hpair.1 w hrest)
        omega
termination_by W => W.card

/-- Full trace invariant for `mainPow2OnlineAlg` after time step `T`:
1. `MainInnerInv` holds with strictly future waiting deadlines (`T < w.deadline`), and
2. the emitted batch list equals `st.history.map BatchRecord.batch`. -/
private theorem mainPow2_trace_inv (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ∀ T : ℕ,
      let r := (mainPow2OnlineAlg M).runUntilState (arrivalsAt job J) T
      MainInnerInv M job J T r.1.waiting r.1.history ∧
      (∀ w ∈ r.1.waiting, T < w.deadline) ∧
      r.2 = r.1.history.map BatchRecord.batch := by
  intro T
  induction T with
  | zero =>
    simp only [OnlineAlgorithm.runUntilState_zero, mainPow2OnlineAlg]
    set newJobs : Finset WaitingJob :=
      (arrivalsAt job J 0).image fun p ↦ (⟨p.1, 0, p.2⟩ : WaitingJob)
    have hinit : MainInnerInv M job J 0 (∅ ∪ newJobs) [] := by
      simp only [Finset.empty_union]
      refine ⟨?_, ?_, by simp, ?_, by simp, List.Pairwise.nil, by simp, by simp, by simp,
        fun i ↦ absurd i.isLt (Nat.not_lt_zero _), by simp, by simp, by simp, List.Pairwise.nil,
        by simp, by simp⟩
      · intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        obtain ⟨h1, h2, h3⟩ := mem_arrivalsAt_iff.mp hp
        have hle := (job p.1).release_le_deadline
        dsimp only
        exact ⟨h1, h2.symm, h3, by omega, by omega⟩
      · intro j hjJ hjr
        left
        have hjr0 : (job j).release = 0 := Nat.eq_zero_of_le_zero hjr
        refine Finset.mem_image.mpr ⟨(j, (job j).deadline),
          mem_arrivalsAt_iff.mpr ⟨hjJ, hjr0, rfl⟩, ?_⟩
        exact WaitingJob.ext rfl hjr0.symm rfl
      · have hemp : (J.filter fun j ↦ (job j).release ≤ 0 ∧
            (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ newJobs) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_filter] at hj
          have hjr0 : (job j).release = 0 := Nat.eq_zero_of_le_zero hj.2.1
          apply hj.2.2
          refine Finset.mem_image.mpr ⟨(j, (job j).deadline),
            mem_arrivalsAt_iff.mpr ⟨hj.1, hjr0, rfl⟩, ?_⟩
          exact WaitingJob.ext rfl hjr0.symm rfl
        rw [hemp]
        exact isValidSchedule_empty M.capacity job
    obtain ⟨_, hinv', hstrict⟩ := mainDispatchAt_inv M job J 0 (∅ ∪ newJobs) [] hinit
    exact ⟨hinv', hstrict, by simp⟩
  | succ T ih =>
    obtain ⟨hinv_T, hstrict_T, hbatches_T⟩ := ih
    simp only [OnlineAlgorithm.runUntilState_succ]
    set st : MainState := ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J) T).1
    set newJobs : Finset WaitingJob :=
      (arrivalsAt job J (T + 1)).image fun p ↦ (⟨p.1, T + 1, p.2⟩ : WaitingJob)
    set W_in := st.waiting ∪ newJobs
    have hstep_in : MainInnerInv M job J (T + 1) W_in st.history := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hinv_T.time_mono, hinv_T.crit_mem, hinv_T.minRelease_le,
        hinv_T.exists_minRelease, ?_, hinv_T.tildeS_subset, hinv_T.cond1, hinv_T.cond2,
        hinv_T.cond3, hinv_T.tildeS_owner, hinv_T.type_card_bound⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with hwW | hwA
        · obtain ⟨h1, h2, h3, h4, _⟩ := hinv_T.waiting_mem w hwW
          have hgt := hstrict_T w hwW
          exact ⟨h1, h2, h3, Nat.le_succ_of_le h4, by omega⟩
        · rcases Finset.mem_image.mp hwA with ⟨p, hp, rfl⟩
          obtain ⟨h1, h2, h3⟩ := mem_arrivalsAt_iff.mp hp
          have hle := (job p.1).release_le_deadline
          dsimp only
          exact ⟨h1, h2.symm, h3, by omega, by omega⟩
      · intro j hjJ hjr
        rcases Nat.eq_or_lt_of_le hjr with heq | hlt
        · left
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨(j, (job j).deadline),
            mem_arrivalsAt_iff.mpr ⟨hjJ, heq, rfl⟩, ?_⟩
          exact WaitingJob.ext rfl heq.symm rfl
        · rcases hinv_T.waiting_or_done j hjJ (Nat.lt_succ_iff.mp hlt) with hW | hD
          · exact Or.inl (Finset.mem_union_left _ hW)
          · exact Or.inr hD
      · intro w hw r hr hmem
        rcases Finset.mem_union.mp hw with hwW | hwA
        · exact hinv_T.waiting_disjoint_done w hwW r hr hmem
        · rcases Finset.mem_image.mp hwA with ⟨p, hp, rfl⟩
          have hr_eq := (mem_arrivalsAt_iff.mp hp).2.1
          have hwin := hinv_T.valid_done.in_window r.batch
            (List.mem_map.mpr ⟨r, hr, rfl⟩) p.1 hmem
          have htle := hinv_T.time_le r hr
          omega
      · have hfilt_eq : (J.filter fun j ↦ (job j).release ≤ T + 1 ∧
            (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ W_in) =
            (J.filter fun j ↦ (job j).release ≤ T ∧
              (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉ st.waiting) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_union, not_or, W_in]
          constructor
          · rintro ⟨hjJ, hjr, hnotW, hnotA⟩
            refine ⟨hjJ, ?_, hnotW⟩
            by_contra hgt
            have heq : (job j).release = T + 1 := by omega
            apply hnotA
            refine Finset.mem_image.mpr ⟨(j, (job j).deadline),
              mem_arrivalsAt_iff.mpr ⟨hjJ, heq, rfl⟩, ?_⟩
            exact WaitingJob.ext rfl heq.symm rfl
          · rintro ⟨hjJ, hjr, hnotW⟩
            refine ⟨hjJ, Nat.le_succ_of_le hjr, hnotW, ?_⟩
            intro hA
            rcases Finset.mem_image.mp hA with ⟨p, hp, heq⟩
            have h1 : p.1 = j := congrArg WaitingJob.id heq
            have h2 : T + 1 = (job j).release := congrArg WaitingJob.release heq
            omega
        rw [hfilt_eq]
        exact hinv_T.valid_done
      · intro r hr; exact Nat.le_succ_of_le (hinv_T.time_le r hr)
      · intro i j hjJ hj_rel hfut
        have hfut_T : (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∈ st.waiting ∨
            ∃ m : Fin st.history.length, i.val < m.val ∧ j ∈ st.history[m].batch.jobs := by
          rcases hfut with hWin | hD
          · rcases Finset.mem_union.mp hWin with hW | hA
            · exact Or.inl hW
            · rcases Finset.mem_image.mp hA with ⟨p, hp, heq⟩
              have hrel : (job j).release = T + 1 := (congrArg WaitingJob.release heq).symm
              have htle := hinv_T.time_le st.history[i] (List.getElem_mem _)
              omega
          · exact Or.inr hD
        exact hinv_T.edf_property i j hjJ hj_rel hfut_T
    obtain ⟨hpref, hinv', hstrict'⟩ := mainDispatchAt_inv M job J (T + 1) W_in st.history hstep_in
    refine ⟨hinv', hstrict', ?_⟩
    change ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J) T).2 ++
        ((mainDispatchAt M (T + 1) W_in st.history).2.drop st.history.length).map
          BatchRecord.batch =
      (mainDispatchAt M (T + 1) W_in st.history).2.map BatchRecord.batch
    rw [hbatches_T, ← List.map_append]
    obtain ⟨tail, htail⟩ := hpref
    have happ : st.history ++ (st.history ++ tail).drop st.history.length = st.history ++ tail := by
      simp
    rw [← htail, happ]

/-! ### Public Theorems: Lemmas `lem: cond-1-2`, `prop: cond-3`, `lem: cond-4` -/

/-- The schedule of `mainPow2OnlineAlg M` equals the batch projection of `mainPow2Records`. -/
theorem mainPow2OnlineAlg_run_eq_map_records (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    (mainPow2OnlineAlg M).run job J = (mainPow2Records M job J).map BatchRecord.batch := by
  rw [OnlineAlgorithm.run_eq_runUntilState_snd]
  exact (mainPow2_trace_inv M job J (maxDeadline job J)).2.2

/-- `mainPow2OnlineAlg M` always outputs a valid schedule on every finite job set `J`. -/
theorem mainPow2OnlineAlg_valid (M : Pow2MachineSpec) :
    (mainPow2OnlineAlg M).IsValid M.capacity := by
  rw [OnlineAlgorithm.isValid_iff]
  intro job J
  obtain ⟨hinv, hstrict, hbatches⟩ := mainPow2_trace_inv M job J (maxDeadline job J)
  have hW_empty : ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J)
      (maxDeadline job J)).1.waiting = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hwi := hinv.waiting_mem w hw
    have hgt := hstrict w hw
    have hle := deadline_le_maxDeadline (job := job) hwi.1
    omega
  have hfilt : (J.filter fun j ↦ (job j).release ≤ maxDeadline job J ∧
      (⟨j, (job j).release, (job j).deadline⟩ : WaitingJob) ∉
        ((mainPow2OnlineAlg M).runUntilState (arrivalsAt job J)
          (maxDeadline job J)).1.waiting) = J := by
    rw [hW_empty]
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, not_false_eq_true, and_true,
      and_iff_left_iff_imp]
    intro hj
    exact le_trans (job j).release_le_deadline (deadline_le_maxDeadline hj)
  rw [OnlineAlgorithm.run_eq_runUntilState_snd, hbatches]
  simpa [hfilt] using hinv.valid_done

/-- Lemma `lem: cond-1-2`: Algorithm `alg: main` produces `{(Ĩ(X), t(X), S̃(X))}_{X ∈ 𝒳}`
satisfying Conditions (1) and (2) of Definition `def: characterization`. -/
theorem lem_cond_1_2 (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    (∀ e ∈ mainPow2Assignment M job J, e.jobs ⊆ J) ∧
    (∀ e ∈ mainPow2Assignment M job J, e.jobs.card = intervalTargetCard M e.machineType) ∧
    (∀ e ∈ mainPow2Assignment M job J, ∀ j ∈ e.jobs,
      e.lo ≤ (job j).release ∧ (job j).deadline ≤ e.hi) := by
  have hinv := (mainPow2_trace_inv M job J (maxDeadline job J)).1
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
    exact hinv.tildeS_subset r hr
  · intro e he
    rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
    exact hinv.cond1 r hr
  · intro e he j hj
    rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
    exact hinv.cond2 r hr j hj

/-- Proposition `prop: cond-3`: Algorithm `alg: main` produces `{(Ĩ(X), t(X), S̃(X))}_{X ∈ 𝒳}`
satisfying Condition (3) of Definition `def: characterization` (same-type intervals disjoint). -/
theorem prop_cond_3 (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    (mainPow2Assignment M job J).Pairwise
      (fun e₁ e₂ ↦ e₁.machineType = e₂.machineType → e₁.hi < e₂.lo ∨ e₂.hi < e₁.lo) := by
  have hinv := (mainPow2_trace_inv M job J (maxDeadline job J)).1
  unfold mainPow2Assignment mainPow2Records mainPow2RecordsUntil
  rw [List.pairwise_map]
  exact hinv.cond3.imp fun h heq ↦ Or.inl (h heq)

/-- Lemma `lem: cond-4`: Algorithm `alg: main` produces `{(Ĩ(X), t(X), S̃(X))}_{X ∈ 𝒳}`
satisfying Condition (4) of Definition `def: characterization` (every job belongs to at most one
charged set `S̃(X)`). -/
theorem lem_cond_4 (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    (mainPow2Assignment M job J).Pairwise (fun e₁ e₂ ↦ Disjoint e₁.jobs e₂.jobs) := by
  have hinv := (mainPow2_trace_inv M job J (maxDeadline job J)).1
  set hist := mainPow2Records M job J
  unfold mainPow2Assignment
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  intro i₁ i₂ hi₁ hi₂ hlt
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have hdisj_batches : hist.Pairwise (fun r₁ r₂ ↦ Disjoint r₁.batch.jobs r₂.batch.jobs) := by
    simpa [hist, mainPow2Records, mainPow2RecordsUntil, List.pairwise_map] using
      hinv.valid_done.pairwise_disjoint
  -- Helper: any two records in `hist` whose `batch.jobs` both contain `j` must be the same index.
  have huniq : ∀ (a b : ℕ) (ha : a < hist.length) (hb : b < hist.length),
      j ∈ hist[a].batch.jobs → j ∈ hist[b].batch.jobs → a = b := by
    intro a b ha hb hja hjb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hdisj_batches) a b ha hb h1) hja hjb
    · exact Finset.disjoint_left.mp
        ((List.pairwise_iff_getElem.mp hdisj_batches) b a hb ha h2) hjb hja
  -- Use provenance `tildeS_owner` on `hist[i₁]` and `hist[i₂]`.
  have ho₁ := hinv.tildeS_owner hist[i₁] (List.getElem_mem _) j hj₁
  have ho₂ := hinv.tildeS_owner hist[i₂] (List.getElem_mem _) j hj₂
  rcases ho₁ with hcrit₁ | ⟨hpos₁, r₁', hr₁', ht₁', hmem₁', hne₁'⟩
  · have hj_i₁ : j ∈ hist[i₁].batch.jobs :=
      hcrit₁ ▸ (hinv.crit_mem hist[i₁] (List.getElem_mem _)).1
    rcases ho₂ with hcrit₂ | ⟨_, r₂', hr₂', _, hmem₂', hne₂'⟩
    · have hj_i₂ : j ∈ hist[i₂].batch.jobs :=
        hcrit₂ ▸ (hinv.crit_mem hist[i₂] (List.getElem_mem _)).1
      exact absurd (huniq i₁ i₂ hi₁ hi₂ hj_i₁ hj_i₂) (by omega)
    · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hr₂'
      have heq := huniq i₁ b hi₁ hb hj_i₁ hmem₂'
      subst heq
      exact hne₂' hcrit₁
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hr₁'
    rcases ho₂ with hcrit₂ | ⟨hpos₂, r₂', hr₂', ht₂', hmem₂', _⟩
    · have hj_i₂ : j ∈ hist[i₂].batch.jobs :=
        hcrit₂ ▸ (hinv.crit_mem hist[i₂] (List.getElem_mem _)).1
      have heq := huniq a i₂ ha hi₂ hmem₁' hj_i₂
      subst heq
      exact hne₁' hcrit₂
    · obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hr₂'
      have heq := huniq a b ha hb hmem₁' hmem₂'
      subst heq
      -- Both `hist[i₁]` and `hist[i₂]` have type `hist[a].batch.machineType + 1`!
      have htype_eq : hist[i₁].batch.machineType = hist[i₂].batch.machineType := by omega
      have hsep : hist[i₁].batch.time < hist[i₂].tildeLo :=
        (List.pairwise_iff_getElem.mp hinv.cond3) i₁ i₂ hi₁ hi₂ hlt htype_eq
      have h1 := (hinv.cond2 hist[i₁] (List.getElem_mem _) j hj₁).2
      have h2 := (hinv.cond2 hist[i₂] (List.getElem_mem _) j hj₂).1
      have h3 := (job j).release_le_deadline
      omega

/-- Combining `lem_cond_1_2`, `prop_cond_3`, and `lem_cond_4`: `mainPow2Assignment M job J` is a
valid interval assignment in the sense of Definition `def: characterization`. -/
theorem mainPow2Assignment_valid (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    IsValidIntervalAssignment M job J (mainPow2Assignment M job J) := by
  obtain ⟨hsub, hc1, hc2⟩ := lem_cond_1_2 M job J
  exact ⟨hsub, hc1, hc2, prop_cond_3 M job J, lem_cond_4 M job J⟩

/-- The schedule cost of `mainPow2OnlineAlg` equals `sigma (mainPow2Assignment M job J)`. -/
theorem mainPow2OnlineAlg_cost_eq_sigma (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    scheduleCost Pow2MachineSpec.cost ((mainPow2OnlineAlg M).run job J) =
      sigma (mainPow2Assignment M job J) := by
  rw [mainPow2OnlineAlg_run_eq_map_records, scheduleCost_eq_sum, sigma_eq_sum]
  unfold mainPow2Assignment
  simp [List.map_map, Function.comp_def, BatchRecord.toIntervalEntry]

/-- 4-competitiveness of Algorithm `alg: main` on any normalized `Pow2MachineSpec`. -/
theorem mainPow2Alg_four_competitive (M : Pow2MachineSpec) :
    (mainPow2OnlineAlg M).IsCompetitiveOn M.capacity Pow2MachineSpec.cost (fun _ _ ↦ True) 4 := by
  rw [OnlineAlgorithm.isCompetitiveOn_iff]
  intro job J _
  refine ⟨(OnlineAlgorithm.isValid_iff _ _).mp (mainPow2OnlineAlg_valid M) job J, ?_⟩
  rw [mainPow2OnlineAlg_cost_eq_sigma]
  have hlb := valid_interval_assignment_opt_lb M job J (mainPow2Assignment M job J)
    (mainPow2Assignment_valid M job J)
  linarith

/-- Type-index bound for Algorithm `alg: main` (connecting Proposition `prop:UB-K` to the `O(log n)`
loop bound in Section 3.3): every dispatched batch on `n = J.card` jobs has machine type
`k ≤ Nat.clog 2 n`. -/
theorem mainPow2Alg_maxType_le (M : Pow2MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ∀ r ∈ mainPow2Records M job J, r.batch.machineType ≤ Nat.clog 2 J.card := by
  have hinv := (mainPow2_trace_inv M job J (maxDeadline job J)).1
  intro r hr
  rcases Nat.eq_zero_or_pos r.batch.machineType with hk0 | hkpos
  · simp [hk0]
  · have hlt : M.capacity (r.batch.machineType - 1) < J.card := hinv.type_card_bound r hr hkpos
    exact (prop_UB_K_relevant_le_clog_add_one.{0} M J.card).1 r.batch.machineType (Or.inr hlt)

/-- Lifted deterministic online algorithm for any heterogeneous `MachineSpec` (combining
Algorithm `alg: main` with the online power-of-2 reduction `OnlineAlgorithm.liftFromPow2`). -/
@[expose]
noncomputable def mainOnlineAlg (M : MachineSpec) : OnlineAlgorithm (Fin M.numTypes) :=
  (mainPow2OnlineAlg M.toPow2Spec).liftFromPow2 M

/-- Theorem `thm: main` (8-competitiveness): for every heterogeneous `MachineSpec`,
`mainOnlineAlg M` is an 8-competitive deterministic online algorithm on arbitrary job instances. -/
theorem main_eight_competitive (M : MachineSpec) :
    (mainOnlineAlg M).IsCompetitiveOn M.capacity M.cost (fun _ _ ↦ True) 8 := by
  have h := (mainPow2OnlineAlg M.toPow2Spec).liftFromPow2_competitive M (P := fun _ _ ↦ True)
    (α := 4) (by norm_num) (mainPow2Alg_four_competitive M.toPow2Spec)
  simpa [mainOnlineAlg, show (2 : ℝ) * 4 = 8 by norm_num] using h

end Papers.arxiv_2402_11109
