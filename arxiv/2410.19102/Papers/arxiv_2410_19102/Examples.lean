module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassos Hadzilacos, Myles Thiessen, Sam
   Toueg, "Generalized Compare and Swap", arXiv:2410.19102, https://arxiv.org/abs/2410.19102.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19102.WaitFreedom
public import Papers.arxiv_2410_19102.Linearizability
import Mathlib.Data.Fintype.Card

/-!
# Concrete Instantiation and Joint Non-Vacuity Witnesses

Instantiates Algorithm 1 (`Papers.arxiv_2410_19102.universalSystem`) over the infinite process
type `ℕ` (`Infinite ℕ`) and an unbounded, genuinely relational (nondeterministic) shared counter
object `counterType : ObjectType ℕ CounterOp ℕ`, exhibiting:

* concrete non-equality `GCAS` transitions distinct from standard equality `CAS`;
* a concrete concurrent multi-process execution in which process `0` invokes `add 5`, process `1`
  concurrently invokes `read` and helps linearize process `0`'s operation, and both operations
  complete with history `[inv 0 () (add 5), inv 1 () read, resp 0 () 5, resp 1 () 5]`;
* joint satisfaction of `ProgressSystem.IsWaitFree` (`theorem:wait_free`) and
  `Cslib.Distributed.ConcurrentObjects.IsLinearizable` (`theorem:linearizable`).

## Main definitions

* `Papers.arxiv_2410_19102.CounterOp`, `Papers.arxiv_2410_19102.counterType`,
  `Papers.arxiv_2410_19102.counterApply`: unbounded nondeterministic counter `ObjectType` and
  deterministic `ApplySpec`.

## Main results

* `Papers.arxiv_2410_19102.gcasObj_gt_witness`: `gcasObj` with comparator `(· > ·)` updates
  on strict inequality and leaves smaller values unchanged.
* `Papers.arxiv_2410_19102.universalSystem_nonvacuous`: joint non-vacuity witness on infinite
  process type `ℕ` with concurrent helping, completed multi-process history, wait-freedom, and
  linearizability.
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

/-- Operations of an unbounded nondeterministic counter type: read the current value, add a
fixed increment `k`, or nondeterministically add any `d ≤ k` (`chooseUpTo k`). -/
inductive CounterOp where
  /-- Read the current counter value without modifying it. -/
  | read
  /-- Add `k` to the counter and return the updated value. -/
  | add (k : ℕ)
  /-- Nondeterministically add any `d ≤ k` and return the updated value. -/
  | chooseUpTo (k : ℕ)
  deriving @[expose] DecidableEq

/-- Unbounded relational sequential object type over state space `ℕ` (exercising both
deterministic and genuinely nondeterministic transitions in `ObjectType.delta`). -/
@[expose]
def counterType : ObjectType ℕ CounterOp ℕ where
  init := 0
  delta s op s' r :=
    match op with
    | .read => s' = s ∧ r = s
    | .add k => s' = s + k ∧ r = s + k
    | .chooseUpTo k => ∃ d ≤ k, s' = s + d ∧ r = s + d

/-- Deterministic `apply_T` implementation for `counterType` (choosing `d = k` on
`chooseUpTo k`). -/
@[expose]
def counterApply : ApplySpec counterType where
  apply op s :=
    match op with
    | .read => (s, s)
    | .add k => (s + k, s + k)
    | .chooseUpTo k => (s + k, s + k)
  apply_mem op s := by
    cases op with
    | read => exact ⟨rfl, rfl⟩
    | add k => exact ⟨rfl, rfl⟩
    | chooseUpTo k => exact ⟨k, le_rfl, rfl, rfl⟩

/-- Concrete non-equality `GCAS` witness: `GCAS(>, 10, 3, 7)` succeeds (`10 > 3`), replacing `10`
with `7`, whereas `GCAS(>, 2, 3, 7)` fails (`¬ 2 > 3`), leaving `2` unchanged. -/
theorem gcasObj_gt_witness :
    (gcasObj (0 : ℕ)).step (.gcas (fun cur exp ↦ decide (cur > exp)) 3 7) 10 =
        (7, .gcasRet true) ∧
      (gcasObj (0 : ℕ)).step (.gcas (fun cur exp ↦ decide (cur > exp)) 3 7) 2 =
        (2, .gcasRet false) :=
  ⟨rfl, rfl⟩

/-- Flat representation of a configuration of `universalSystem ℕ counterType counterApply` in
which only processes `0` and `1` have moved from their initial state. -/
private structure FlatCfg where
  clk : ℕ
  ann : AnnounceEntry CounterOp ℕ
  st : StateEntry ℕ ℕ ℕ
  r0 : RespEntry ℕ
  r1 : RespEntry ℕ
  t0 : ProcPhase ℕ CounterOp ℕ ℕ
  t1 : ProcPhase ℕ CounterOp ℕ ℕ
  c0 : ℕ
  c1 : ℕ
  hist : History ℕ (fun _ : Unit ↦ CounterOp) (fun _ : Unit ↦ ℕ)

private def twoFn {α : Type} (v0 v1 d : α) : ℕ → α
  | 0 => v0
  | 1 => v1
  | _ => d

private theorem update_twoFn_zero {α : Type} (v0 v1 d v0' : α) :
    Function.update (twoFn v0 v1 d) 0 v0' = twoFn v0' v1 d := by
  funext n; cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

private theorem update_twoFn_one {α : Type} (v0 v1 d v1' : α) :
    Function.update (twoFn v0 v1 d) 1 v1' = twoFn v0 v1' d := by
  funext n; cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

private def FlatCfg.toCfg (f : FlatCfg) : Config ℕ ℕ CounterOp ℕ where
  clock := f.clk
  announceObj := f.ann
  stateObj := f.st
  respObj := twoFn f.r0 f.r1 ⟨0, .null⟩
  threads := twoFn f.t0 f.t1 .idle
  completedCount := twoFn f.c0 f.c1 0
  history := f.hist

private def initFlat : FlatCfg where
  clk := 1
  ann := ⟨0, none, .noop⟩
  st := ⟨0, 0, .bot, .noop⟩
  r0 := ⟨0, .null⟩
  r1 := ⟨0, .null⟩
  t0 := .idle
  t1 := .idle
  c0 := 0
  c1 := 0
  hist := []

private theorem initFlat_toCfg : initFlat.toCfg = initConfig ℕ counterType := by
  apply Config.ext <;> try rfl
  · funext n; cases n with | zero => rfl | succ m => cases m <;> rfl
  · funext n; cases n with | zero => rfl | succ m => cases m <;> rfl
  · funext n; cases n with | zero => rfl | succ m => cases m <;> rfl

private def FlatCfg.getR (f : FlatCfg) : Bool → RespEntry ℕ
  | false => f.r0
  | true => f.r1

private def FlatCfg.setR (f : FlatCfg) : Bool → RespEntry ℕ → FlatCfg
  | false, v => { f with r0 := v }
  | true, v => { f with r1 := v }

private def FlatCfg.getT (f : FlatCfg) : Bool → ProcPhase ℕ CounterOp ℕ ℕ
  | false => f.t0
  | true => f.t1

private def FlatCfg.setT (f : FlatCfg) : Bool → ProcPhase ℕ CounterOp ℕ ℕ → FlatCfg
  | false, v => { f with t0 := v }
  | true, v => { f with t1 := v }

private def FlatCfg.incC (f : FlatCfg) : Bool → FlatCfg
  | false => { f with c0 := f.c0 + 1 }
  | true => { f with c1 := f.c1 + 1 }

private def boolToProc : Bool → ℕ
  | false => 0
  | true => 1

private def FlatCfg.stepProc (f : FlatCfg) (b : Bool) : FlatCfg :=
  let p := boolToProc b
  match f.getT b with
  | .idle => f
  | .getTime op =>
    let f1 := { f with clk := f.clk + 1 }
    f1.setT b (.resetHelp op f.clk)
  | .resetHelp op t =>
    (f.setR b ⟨t, .null⟩).setT b (.loopCheck op t)
  | .loopCheck op t =>
    match (f.getR b).resp with
    | .val r => f.setT b (.returnResp op t r)
    | _ => f.setT b (.readState op t)
  | .readState op t => f.setT b (.copyResp op t f.st)
  | .copyResp op t st =>
    match st.roptr with
    | .noop => f.setT b (.announceGCAS op t st)
    | .proc 0 =>
      let r' := if f.r0 = ⟨st.time, .null⟩ then ⟨st.time, st.resp⟩ else f.r0
      ({ f with r0 := r' }).setT b (.announceGCAS op t st)
    | .proc 1 =>
      let r' := if f.r1 = ⟨st.time, .null⟩ then ⟨st.time, st.resp⟩ else f.r1
      ({ f with r1 := r' }).setT b (.announceGCAS op t st)
    | .proc _ => f.setT b (.announceGCAS op t st)
  | .announceGCAS op t st =>
    let ann' := if f.ann.time > t then ⟨t, some op, .proc p⟩ else f.ann
    ({ f with ann := ann' }).setT b (.readAnnounce op t st)
  | .readAnnounce op t st => f.setT b (.readHelp op t st f.ann)
  | .readHelp op t st ann =>
    let hr := match ann.roptr with
      | .noop => ⟨0, .bot⟩
      | .proc 0 => f.r0
      | .proc 1 => f.r1
      | .proc _ => ⟨0, .null⟩
    f.setT b (.checkHelp op t st ann hr)
  | .checkHelp op t st ann hr =>
    if hr = ⟨ann.time, .null⟩ then f.setT b (.applyOp op t st ann)
    else f.setT b (.announceCAS op t ann)
  | .applyOp op t st ann =>
    match ann.op with
    | some op' =>
      let res := counterApply.apply op' st.state
      f.setT b (.stateCAS op t st ann res.1 (.val res.2))
    | none => f.setT b (.loopCheck op t)
  | .stateCAS op t st ann ns nr =>
    let st' := if f.st = st then ⟨ann.time, ns, nr, ann.roptr⟩ else f.st
    ({ f with st := st' }).setT b (.loopCheck op t)
  | .announceCAS op t ann =>
    let ann' := if f.ann = ann then ⟨t, some op, .proc p⟩ else f.ann
    ({ f with ann := ann' }).setT b (.loopCheck op t)
  | .returnResp _ _ r =>
    let f1 := (f.setT b .idle).incC b
    { f1 with hist := f1.hist ++ [.resp p () r] }

private theorem stepProc_toCfg (f : FlatCfg) (b : Bool)
    (hptr : ∀ op t st, f.getT b = .copyResp op t st →
      st.roptr = .noop ∨ st.roptr = .proc 0 ∨ st.roptr = .proc 1) :
    (f.stepProc b).toCfg = (stepFn counterApply f.toCfg (boolToProc b)).1 := by
  have hth_eq : f.toCfg.threads (boolToProc b) = f.getT b := by cases b <;> rfl
  have hr_eq : f.toCfg.respObj (boolToProc b) = f.getR b := by cases b <;> rfl
  unfold FlatCfg.stepProc
  cases hph : f.getT b with
  | idle => rw [stepFn_idle counterApply (hth_eq.trans hph)]
  | getTime op =>
    rw [stepFn_getTime counterApply (hth_eq.trans hph)]
    cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
      update_twoFn_zero, update_twoFn_one]
  | resetHelp op t =>
    rw [stepFn_resetHelp counterApply (hth_eq.trans hph)]
    cases b <;> simp only [FlatCfg.setR, FlatCfg.setT, FlatCfg.toCfg, boolToProc,
      update_twoFn_zero, update_twoFn_one]
  | loopCheck op t =>
    dsimp only
    rw [stepFn_loopCheck counterApply (hth_eq.trans hph), hr_eq]
    cases (f.getR b).resp <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        update_twoFn_zero, update_twoFn_one]
  | readState op t =>
    rw [stepFn_readState counterApply (hth_eq.trans hph)]
    cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
      update_twoFn_zero, update_twoFn_one]
  | copyResp op t st =>
    dsimp only
    rw [stepFn_copyResp counterApply (hth_eq.trans hph)]
    rcases hptr op t st hph with hro | hro | hro <;> rw [hro]
    · cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        update_twoFn_zero, update_twoFn_one]
    · by_cases heq : f.r0 = ⟨st.time, .null⟩ <;>
        cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc, twoFn,
          heq, ↓reduceIte, update_twoFn_zero, update_twoFn_one]
    · by_cases heq : f.r1 = ⟨st.time, .null⟩ <;>
        cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc, twoFn,
          heq, ↓reduceIte, update_twoFn_zero, update_twoFn_one]
  | announceGCAS op t st =>
    dsimp only
    rw [stepFn_announceGCAS counterApply (hth_eq.trans hph)]
    by_cases hgt : f.ann.time > t <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        hgt, ↓reduceIte, update_twoFn_zero, update_twoFn_one]
  | readAnnounce op t st =>
    rw [stepFn_readAnnounce counterApply (hth_eq.trans hph)]
    cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
      update_twoFn_zero, update_twoFn_one]
  | readHelp op t st ann =>
    dsimp only
    rw [stepFn_readHelp counterApply (hth_eq.trans hph)]
    cases hro : ann.roptr with
    | noop =>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        update_twoFn_zero, update_twoFn_one] <;> rfl
    | proc q =>
      cases q with
      | zero =>
        cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
          update_twoFn_zero, update_twoFn_one] <;> rfl
      | succ m =>
        cases m with
        | zero =>
          cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
            update_twoFn_zero, update_twoFn_one] <;> rfl
        | succ _ =>
          cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
            update_twoFn_zero, update_twoFn_one] <;> rfl
  | checkHelp op t st ann hr =>
    dsimp only
    rw [stepFn_checkHelp counterApply (hth_eq.trans hph)]
    by_cases heq : hr = ⟨ann.time, .null⟩ <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc, heq, ↓reduceIte,
        update_twoFn_zero, update_twoFn_one]
  | applyOp op t st ann =>
    dsimp only
    rw [stepFn_applyOp counterApply (hth_eq.trans hph)]
    cases ann.op <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        update_twoFn_zero, update_twoFn_one]
  | stateCAS op t st ann ns nr =>
    dsimp only
    rw [stepFn_stateCAS counterApply (hth_eq.trans hph)]
    by_cases heq : f.st = st <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        heq, ↓reduceIte, update_twoFn_zero, update_twoFn_one]
  | announceCAS op t ann =>
    dsimp only
    rw [stepFn_announceCAS counterApply (hth_eq.trans hph)]
    by_cases heq : f.ann = ann <;>
      cases b <;> simp only [FlatCfg.setT, FlatCfg.toCfg, boolToProc,
        heq, ↓reduceIte, update_twoFn_zero, update_twoFn_one]
  | returnResp op t r =>
    rw [stepFn_returnResp counterApply (hth_eq.trans hph)]
    cases b <;> simp only [FlatCfg.setT, FlatCfg.incC, FlatCfg.toCfg, boolToProc, twoFn,
      update_twoFn_zero, update_twoFn_one]

/-- Concrete scheduling action for processes `0` (`false`) and `1` (`true`). -/
private inductive FlatAct where
  | inv (b : Bool) (op : CounterOp)
  | exec (b : Bool)

private def FlatCfg.applyFlat (f : FlatCfg) : FlatAct → FlatCfg
  | .inv b op =>
    let f1 := f.setT b (.getTime op)
    { f1 with hist := f1.hist ++ [.inv (boolToProc b) () op] }
  | .exec b => f.stepProc b

private def FlatCfg.actOk (f : FlatCfg) : FlatAct → Bool
  | .inv b _ => decide (f.getT b = .idle)
  | .exec b =>
    match f.getT b with
    | .idle => false
    | .copyResp _ _ st =>
      decide (st.roptr = .noop ∨ st.roptr = .proc 0 ∨ st.roptr = .proc 1)
    | _ => true

private def runFlat (f : FlatCfg) : List FlatAct → FlatCfg
  | [] => f
  | a :: rest => runFlat (f.applyFlat a) rest

private def flatSchedOk (f : FlatCfg) : List FlatAct → Bool
  | [] => true
  | a :: rest => f.actOk a && flatSchedOk (f.applyFlat a) rest

private theorem reachable_of_runFlat {f : FlatCfg} (acts : List FlatAct)
    (hf : (universalSystem ℕ counterType counterApply).Reachable f.toCfg)
    (hok : flatSchedOk f acts = true) :
    (universalSystem ℕ counterType counterApply).Reachable (runFlat f acts).toCfg := by
  induction acts generalizing f with
  | nil => exact hf
  | cons a rest ih =>
    simp only [flatSchedOk, Bool.and_eq_true] at hok
    obtain ⟨ha, hrest⟩ := hok
    have hnext :
        (universalSystem ℕ counterType counterApply).Reachable (f.applyFlat a).toCfg := by
      cases a with
      | inv b op =>
        have hidle : f.toCfg.threads (boolToProc b) = .idle := by
          have := of_decide_eq_true ha
          cases b <;> exact this
        have hcfg : (f.applyFlat (.inv b op)).toCfg =
            { f.toCfg with
              threads := Function.update f.toCfg.threads (boolToProc b) (.getTime op)
              history := f.toCfg.history ++ [.inv (boolToProc b) () op] } := by
          cases b <;> simp only [FlatCfg.applyFlat, FlatCfg.setT, FlatCfg.toCfg, boolToProc,
            update_twoFn_zero, update_twoFn_one]
        rw [hcfg]
        exact hf.step (lbl := .invoke (boolToProc b)) ⟨hidle, op, rfl⟩
      | exec b =>
        have hact : f.toCfg.threads (boolToProc b) ≠ .idle := by
          have hne : f.getT b ≠ .idle := by
            intro hi; simp only [FlatCfg.actOk, hi] at ha; exact Bool.noConfusion ha
          cases b <;> exact hne
        have hptr : ∀ op t st, f.getT b = .copyResp op t st →
            st.roptr = .noop ∨ st.roptr = .proc 0 ∨ st.roptr = .proc 1 := by
          intro op t st hcp
          simp only [FlatCfg.actOk, hcp] at ha
          exact of_decide_eq_true ha
        have hcfg := stepProc_toCfg f b hptr
        change (universalSystem ℕ counterType counterApply).Reachable (f.stepProc b).toCfg
        rw [hcfg]
        exact hf.step (lbl := .exec (boolToProc b)
          (stepFn counterApply f.toCfg (boolToProc b)).2) ⟨hact, rfl⟩
    exact ih hnext hrest

/-- Concrete concurrent interleaved schedule on `ℕ`:
* Process `0` (`false`) invokes `add 5`, acquires timestamp `1`, resets `R_0`, and announces
  itself in `A`.
* Concurrently, process `1` (`true`) invokes `read`, acquires timestamp `2`, resets `R_1`, helps
  linearize process `0`'s `add 5` into `S`, copies response `5` into `R_0`, and replaces `A` with
  its own `read`.
* Process `0` observes `R_0 = (1, 5)` and returns `5`; process `1` then linearizes and completes
  its `read`, returning `5`. -/
private def concurrentHelpSchedule : List FlatAct :=
  [ .inv false (.add 5), .exec false, .exec false,
    .inv true .read, .exec true, .exec true,
    .exec false, .exec false, .exec false, .exec false,
    .exec false, .exec false, .exec false, .exec false,
    .exec true, .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true,
    .exec false, .exec false,
    .exec true, .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true, .exec true,
    .exec true, .exec true, .exec true, .exec true, .exec true ]

/-- **Joint non-vacuity witness**: Over the infinite process type `ℕ` (`Infinite ℕ`) and the
unbounded nondeterministic counter `counterType`, `universalSystem ℕ counterType counterApply`
is wait-free (`theorem:wait_free`), reaches a concrete multi-process concurrent configuration `s`
with `s.stateObj.state = 5`, `s.completedCount 0 = 1`, `s.completedCount 1 = 1`, and
`s.history = [.inv 0 () (.add 5), .inv 1 () .read, .resp 0 () 5, .resp 1 () 5]`, and every
reachable configuration (including `s`) has a linearizable history (`theorem:linearizable`). -/
theorem universalSystem_nonvacuous :
    Infinite ℕ ∧
    (universalSystem ℕ counterType counterApply).IsWaitFree ∧
    ∃ s : Config ℕ ℕ CounterOp ℕ,
      (universalSystem ℕ counterType counterApply).Reachable s ∧
      s.stateObj.state = 5 ∧
      s.completedCount 0 = 1 ∧
      s.completedCount 1 = 1 ∧
      s.history = [.inv 0 () (.add 5), .inv 1 () .read, .resp 0 () 5, .resp 1 () 5] ∧
      IsLinearizable (fun _ : Unit ↦ counterType.toSeqSpec (P := ℕ)) s.history := by
  let fEnd := runFlat initFlat concurrentHelpSchedule
  have hinit : (universalSystem ℕ counterType counterApply).Reachable initFlat.toCfg := by
    rw [initFlat_toCfg]; exact ProgressSystem.Reachable.init _
  have hreach : (universalSystem ℕ counterType counterApply).Reachable fEnd.toCfg :=
    reachable_of_runFlat concurrentHelpSchedule hinit rfl
  exact ⟨inferInstance, universalSystem_isWaitFree ℕ counterType counterApply,
    fEnd.toCfg, hreach, rfl, rfl, rfl, rfl,
    universalSystem_isLinearizable ℕ counterType counterApply hreach⟩

end Papers.arxiv_2410_19102
