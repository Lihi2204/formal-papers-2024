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

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress
public import CslibFrontier.Computability.Distributed.SharedMemory.Basic
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import Mathlib.Order.WithBot

/-!
# Generalized Compare and Swap and Wait-Free Universal Construction: Definitions

Formal definitions for *Generalized Compare and Swap* (`arXiv:2410.19102`, Sections 1–4):
1. The base `GCAS` (`gcasObj`) and fetch-and-increment (`fetchIncObj`) shared objects over
   `Cslib.Distributed.SharedMemory.ObjSpec`, together with the specialization showing equality
   `GCAS` recovers standard `CAS` (`Cslib.Distributed.SharedMemory.casObj`).
2. Nondeterministic sequential object types `ObjectType Q Op Resp` (`(OP, RES, Q, δ)`, Section 2)
   and their `Cslib.Distributed.ConcurrentObjects.SeqSpec` semantics, together with the
   `apply_T` transition procedure (`ApplySpec`, Section 3).
3. Algorithm 1 (`alg:wait-free-simple`), a wait-free universal construction for an arbitrary
   (possibly infinite) arrival process type `P` using shared clock `C`, announce object `A`,
   state object `S`, and per-process response objects `R_p`, modeled as a
   `Cslib.Distributed.ConcurrentObjects.ProgressSystem P`.
4. Execution traces (`Trace`) unifying finite reachability runs and infinite schedules, together
   with the Section 4 definitions (`OpExec`, `opTime`, `opRespPtr`, `CompleteAt`, `DoneAt`).

## Main definitions

* `Papers.arxiv_2410_19102.GCASOp`, `Papers.arxiv_2410_19102.GCASResp`,
  `Papers.arxiv_2410_19102.gcasObj`, `Papers.arxiv_2410_19102.fetchIncObj`
* `Papers.arxiv_2410_19102.ObjectType`, `Papers.arxiv_2410_19102.ObjectType.toSeqSpec`,
  `Papers.arxiv_2410_19102.ApplySpec`
* `Papers.arxiv_2410_19102.RespVal`, `Papers.arxiv_2410_19102.RespPtr`,
  `Papers.arxiv_2410_19102.RespEntry`, `Papers.arxiv_2410_19102.AnnounceEntry`,
  `Papers.arxiv_2410_19102.StateEntry`, `Papers.arxiv_2410_19102.ProcPhase`,
  `Papers.arxiv_2410_19102.Config`, `Papers.arxiv_2410_19102.universalSystem`
* `Papers.arxiv_2410_19102.Trace`, `Papers.arxiv_2410_19102.OpExec`,
  `Papers.arxiv_2410_19102.opTime`, `Papers.arxiv_2410_19102.CompleteAt`,
  `Papers.arxiv_2410_19102.DoneAt`
-/

public section

namespace Papers.arxiv_2410_19102

open Cslib Cslib.Distributed.ConcurrentObjects Cslib.Distributed.SharedMemory

universe u

/-! ### Base shared objects: GCAS and Fetch-and-Increment (Section 1) -/

/-- Operations supported by a Generalized Compare-and-Swap (`GCAS`) object over value type `V`
(Section 1): `read` returns the current value, and `gcas comp val₁ val₂` compares the current
value `cur` against `val₁` using comparator `comp` and replaces it with `val₂` iff
`comp cur val₁ = true`. -/
inductive GCASOp (V : Type u) where
  /-- Read the current value stored in the object. -/
  | read
  /-- Generalized compare-and-swap with comparator `comp`, comparison value `val₁`, and new value
  `val₂`. -/
  | gcas (comp : V → V → Bool) (val₁ val₂ : V)

/-- Responses returned by a `GCAS` object over value type `V`. -/
inductive GCASResp (V : Type u) where
  /-- Current value returned by `read`. -/
  | readRet (val : V)
  /-- Boolean outcome of a `gcas` operation (`true` if the comparison succeeded). -/
  | gcasRet (ok : Bool)
  deriving @[expose] DecidableEq

/-- Sequential shared-object specification of a `GCAS` object initialized to `init` (Section 1),
instantiating `Cslib.Distributed.SharedMemory.ObjSpec`. -/
@[expose]
def gcasObj {V : Type u} (init : V) : ObjSpec (GCASOp V) (GCASResp V) V where
  init := init
  step
    | .read, cur => (cur, .readRet cur)
    | .gcas comp val₁ val₂, cur =>
      if comp cur val₁ then (val₂, .gcasRet true) else (cur, .gcasRet false)

/-- Evaluating `gcasObj.step` on `GCASOp.read` leaves the state unchanged and returns it. -/
@[simp]
theorem gcasObj_step_read {V : Type u} (init cur : V) :
    (gcasObj init).step .read cur = (cur, .readRet cur) :=
  rfl

/-- Evaluating `gcasObj.step` on `GCASOp.gcas` updates the state iff `comp cur val₁ = true`. -/
@[simp]
theorem gcasObj_step_gcas {V : Type u} (init cur val₁ val₂ : V) (comp : V → V → Bool) :
    (gcasObj init).step (.gcas comp val₁ val₂) cur =
      if comp cur val₁ then (val₂, .gcasRet true) else (cur, .gcasRet false) :=
  rfl

/-- Equality `GCAS` matches `Cslib.Distributed.SharedMemory.casObj` on state transitions
(Section 1): replacing `comp` by equality reproduces standard compare-and-swap. -/
theorem gcasObj_eq_recovers_casObj {V : Type u} [DecidableEq V] (init cur expected desired : V) :
    ((gcasObj init).step
        (.gcas (fun a b ↦ decide (a = b)) expected desired) cur).1 =
      ((casObj init).step ⟨expected, desired⟩ cur).1 := by
  simp only [gcasObj, casObj]
  by_cases h : cur = expected <;> simp [h]

/-- `GCAS` with the constantly-true comparator unconditionally overwrites the object with `val₂`. -/
theorem gcasObj_step_const_true {V : Type u} (init cur val₁ val₂ : V) :
    (gcasObj init).step (.gcas (fun _ _ ↦ true) val₁ val₂) cur = (val₂, .gcasRet true) :=
  rfl

/-- Sequential shared-object specification of a Fetch-and-Increment (`F&I`) object initialized to
`init` (default `1`, Sections 1 & 3): atomically returns the current natural number and increments
it by `1`. -/
@[expose]
def fetchIncObj (init : ℕ := 1) : ObjSpec Unit ℕ ℕ where
  init := init
  step _ cur := (cur + 1, cur)

/-- Evaluating `fetchIncObj.step` increments the counter and returns the prior value. -/
@[simp]
theorem fetchIncObj_step (init cur : ℕ) :
    (fetchIncObj init).step () cur = (cur + 1, cur) :=
  rfl

/-! ### Sequential object types and `apply_T` (Sections 2 & 3) -/

/-- A sequential object type `T = (OP, RES, Q, δ)` with initial state `init` and nondeterministic
state transition relation `delta ⊆ Q × Op × Q × Resp` (Section 2). -/
structure ObjectType (Q Op Resp : Type u) where
  /-- Initial sequential state `s₀ ∈ Q`. -/
  init : Q
  /-- Transition relation `δ(s, o, s', r)`: invoking `o` in state `s` may transition to state `s'`
  and return response `r`. -/
  delta : Q → Op → Q → Resp → Prop

/-- A deterministic transition procedure `apply_T(o, s)` realizing a sequential type `T`'s relation
`delta` (Section 3): for every operation `o` and state `s`, `(s, o, s', r) ∈ delta`. -/
structure ApplySpec {Q Op Resp : Type u} (T : ObjectType Q Op Resp) where
  /-- Given operation `o` and current state `s`, returns `(s', r)`. -/
  apply : Op → Q → Q × Resp
  /-- Every transition returned by `apply` belongs to `T.delta`. -/
  apply_mem : ∀ o s, T.delta s o (apply o s).1 (apply o s).2

namespace ObjectType

variable {P Q Op Resp : Type u}

/-- Relational evaluation of a single-object sequential history against `(T.delta, s)`, permitting
an optional trailing pending invocation so the resulting set of legal histories is prefix-closed
(Section 2). -/
@[expose]
def evalRel (T : ObjectType Q Op Resp) :
    Q → History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) → Prop
  | _, [] => True
  | _, [.inv _ () _] => True
  | s, .inv p₁ () op :: .resp p₂ () res :: rest =>
    p₁ = p₂ ∧ ∃ s', T.delta s op s' res ∧ T.evalRel s' rest
  | _, _ => False

private theorem evalRel_isSequential {T : ObjectType Q Op Resp} {s : Q}
    {H : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)}
    (h : T.evalRel s H) : History.IsSequential H := by
  match H with
  | [] | [.inv _ () _] => trivial
  | [.resp _ () _] | .inv _ () _ :: .inv _ () _ :: _ | .resp _ () _ :: _ :: _ =>
    exact False.elim h
  | .inv _ () _ :: .resp _ () _ :: _ =>
    obtain ⟨hp, _, _, hrest⟩ := h
    exact ⟨hp, rfl, evalRel_isSequential hrest⟩

private theorem evalRel_prefix_closed {T : ObjectType Q Op Resp} {s : Q}
    {H₁ H₂ : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)}
    (hpre : H₁ <+: H₂) (h : T.evalRel s H₂) : T.evalRel s H₁ := by
  match H₁ with
  | [] => trivial
  | [e₁] =>
    obtain ⟨t, rfl⟩ := hpre
    cases e₁ with
    | resp _ _ _ => cases t <;> exact False.elim h
    | inv _ u _ =>
      cases u
      cases t with
      | nil => trivial
      | cons e₂ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ => trivial
  | e₁ :: e₂ :: rest₁ =>
    obtain ⟨t, ht⟩ := hpre
    simp only [List.cons_append] at ht
    rcases H₂ with _ | ⟨a, _ | ⟨b, rest₂⟩⟩
    · nomatch ht
    · injection ht with _ htail; nomatch htail
    · injection ht with ha htail
      injection htail with hb hrest
      subst ha hb
      cases e₁ with
      | resp _ _ _ => exact False.elim h
      | inv p₁ u₁ op =>
        cases u₁
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp p₂ u₂ res =>
          cases u₂
          obtain ⟨hp, s', hdel, hrest₂⟩ := h
          exact ⟨hp, s', hdel, evalRel_prefix_closed ⟨t, hrest⟩ hrest₂⟩

/-- Canonical `Cslib.Distributed.ConcurrentObjects.SeqSpec` induced by a relational `ObjectType`
`T` (Section 2). -/
def toSeqSpec (T : ObjectType Q Op Resp) :
    SeqSpec P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp) () where
  allowed := { H | T.evalRel T.init H }
  nil_mem := trivial
  obj_eq _ _ _ := Subsingleton.elim _ _
  isSequential := evalRel_isSequential
  prefix_closed := evalRel_prefix_closed

/-- Membership in `(T.toSeqSpec).allowed` coincides with `T.evalRel T.init`. -/
theorem mem_toSeqSpec_allowed (T : ObjectType Q Op Resp)
    (H : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)) :
    H ∈ (T.toSeqSpec (P := P)).allowed ↔ T.evalRel T.init H :=
  Iff.rfl

/-- Evaluating `T.evalRel` on a sequence of completed `OpCall`s holds iff there is a chain of
states starting at `s` whose transitions lie in `T.delta`. -/
theorem evalRel_flatMap_toEvents (T : ObjectType Q Op Resp)
    (calls : List (OpCall P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp))) (s : Q) :
    T.evalRel s (calls.flatMap OpCall.toEvents) ↔
      ∃ states : ℕ → Q, states 0 = s ∧
        ∀ (i : ℕ) (hi : i < calls.length),
          T.delta (states i) calls[i].op (states (i + 1)) calls[i].res := by
  induction calls generalizing s with
  | nil =>
    constructor
    · intro _; exact ⟨fun _ ↦ s, rfl, fun i hi ↦ by simp at hi⟩
    · intro _; trivial
  | cons c rest ih =>
    cases c with
    | mk p u op res =>
      cases u
      simp only [List.flatMap_cons, OpCall.toEvents, List.cons_append, List.nil_append, evalRel,
        true_and]
      constructor
      · rintro ⟨s', hdel, hrest⟩
        obtain ⟨st, hst0, hst⟩ := (ih s').mp hrest
        refine ⟨fun i ↦ match i with | 0 => s | i + 1 => st i, rfl, fun i hi ↦ ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          simpa only [hst0] using hdel
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hst i' (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨st, hst0, hst⟩
        refine ⟨st 1, ?_, (ih (st 1)).mpr ⟨fun i ↦ st (i + 1), rfl, fun i hi ↦ ?_⟩⟩
        · have h0 := hst 0 (Nat.zero_lt_succ _)
          simpa only [hst0, List.getElem_cons_zero] using h0
        · have hi' := hst (i + 1) (Nat.succ_lt_succ hi)
          simpa only [List.getElem_cons_succ] using hi'

end ObjectType

/-! ### Algorithm 1 state and transition system (Section 3, Assumption 1) -/

/-- Extended response values satisfying Assumption 1 (`assumption:1`): `null` (`NULL`) is distinct
from all responses `val r` of type `T` and from `bot` (`⊥`, the immutable response of `NOOP`). -/
inductive RespVal (Resp : Type u) where
  /-- Sentinel `NULL`, distinct from every response of type `T` and from `bot`. -/
  | null
  /-- Sentinel `⊥`, the immutable non-`NULL` response associated with `NOOP`. -/
  | bot
  /-- A genuine response `r : Resp` produced by type `T`. -/
  | val (r : Resp)
  deriving @[expose] DecidableEq

/-- Pointer to a response `GCAS` object (`h(o)` / `roptr`, Section 3 & Definition `def:op_state`):
either the immutable `NOOP` response location or a process `p`'s response object `R_p`. -/
inductive RespPtr (P : Type u) where
  /-- Immutable response location `h(NOOP)` storing `(0, ⊥)`. -/
  | noop
  /-- Response object `R_p` owned by process `p`. -/
  | proc (p : P)
  deriving @[expose] DecidableEq

/-- Two-field value stored in a response `GCAS` object `R_p` or `h(NOOP)` (Section 3). -/
@[ext]
structure RespEntry (Resp : Type u) where
  /-- Timestamp of the operation currently associated with this response object. -/
  time : ℕ
  /-- Response field (`null`, `bot`, or `val r`). -/
  resp : RespVal Resp
  deriving @[expose] DecidableEq

/-- Three-field value stored in the shared announce `GCAS` object `A` (Section 3):
`(time, op, roptr)`, where `op = none` encodes `NOOP` (Assumption 1). -/
@[ext]
structure AnnounceEntry (Op P : Type u) where
  /-- Timestamp of the announced operation (`0` for `NOOP`). -/
  time : ℕ
  /-- Announced operation (`none` for `NOOP`, `some o` for an operation `o : Op`). -/
  op : Option Op
  /-- Pointer to the response object of the announced operation's owner. -/
  roptr : RespPtr P
  deriving @[expose] DecidableEq

/-- Four-field value stored in the shared state `GCAS` object `S` (Section 3):
`(time, state, resp, roptr)`. -/
@[ext]
structure StateEntry (Q Resp P : Type u) where
  /-- Timestamp of the last operation linearized into `S` (`0` initially for `NOOP`). -/
  time : ℕ
  /-- Current sequential state of the implemented object `O`. -/
  state : Q
  /-- Response of applying the last linearized operation (`bot` initially for `NOOP`). -/
  resp : RespVal Resp
  /-- Pointer to the response object of the owner of the last linearized operation. -/
  roptr : RespPtr P
  deriving @[expose] DecidableEq

/-- Fine-grained local control phase of a process executing `DoOp(o)` in Algorithm 1
(`alg:wait-free-simple`, Section 3). Each non-`idle` constructor corresponds 1-to-1 to a line of
Algorithm 1 (`line:time_assignment` through `line:op_done`). -/
inductive ProcPhase (Q Op Resp P : Type u) where
  /-- Idle: no pending operation. -/
  | idle
  /-- `line:time_assignment`: ready to execute `t ← F&I(C)`. -/
  | getTime (op : Op)
  /-- `line:reset_help_struct`: ready to set `R_p ← (t, NULL)`. -/
  | resetHelp (op : Op) (t : ℕ)
  /-- `line:loop_start`: ready to check whether `R_p.resp = NULL`. -/
  | loopCheck (op : Op) (t : ℕ)
  /-- `line:g_r_query`: ready to read `(t*, s*, r*, roptr*) ← Read(S)`. -/
  | readState (op : Op) (t : ℕ)
  /-- `line:help_pointer_cas`: ready to execute
  `GCAS(=, st.roptr, (st.time, NULL), (st.time, st.resp))`. -/
  | copyResp (op : Op) (t : ℕ) (st : StateEntry Q Resp P)
  /-- `line:g_a_gcas`: ready to execute `GCAS(>, A, (t, -, -), (t, op, &R_p))`. -/
  | announceGCAS (op : Op) (t : ℕ) (st : StateEntry Q Resp P)
  /-- `line:g_a_query`: ready to read `(t', o', roptr') ← Read(A)`. -/
  | readAnnounce (op : Op) (t : ℕ) (st : StateEntry Q Resp P)
  /-- `line:help_pointer_query`: ready to read `(t̂, r̂) ← Read(ann.roptr)`. -/
  | readHelp (op : Op) (t : ℕ) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
  /-- `line:help`: ready to test `if (t̂, r̂) = (ann.time, NULL)`. -/
  | checkHelp (op : Op) (t : ℕ) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
      (hr : RespEntry Resp)
  /-- `line:apply`: ready to compute `(s', r') ← apply_T(ann.op, st.state)`. -/
  | applyOp (op : Op) (t : ℕ) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
  /-- `line:g_r_cas`: ready to execute
  `GCAS(=, S, st, (ann.time, newState, newResp, ann.roptr))`. -/
  | stateCAS (op : Op) (t : ℕ) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
      (newState : Q) (newResp : RespVal Resp)
  /-- `line:g_a_cas`: ready to execute `GCAS(=, A, ann, (t, some op, &R_p))`. -/
  | announceCAS (op : Op) (t : ℕ) (ann : AnnounceEntry Op P)
  /-- `line:op_done`: ready to return response `res` and become `idle`. -/
  | returnResp (op : Op) (t : ℕ) (res : Resp)
  deriving @[expose] DecidableEq

/-- Global configuration of Algorithm 1 (`alg:wait-free-simple`, Section 3) over process type `P`
and sequential type `(Q, Op, Resp)`. -/
@[ext]
structure Config (P Q Op Resp : Type u) where
  /-- Shared fetch-and-increment clock object `C` (initially `1`). -/
  clock : ℕ
  /-- Shared announce `GCAS` object `A` (initially `(0, NOOP, h(NOOP))`). -/
  announceObj : AnnounceEntry Op P
  /-- Shared state `GCAS` object `S` (initially `(0, s₀, ⊥, h(NOOP))`). -/
  stateObj : StateEntry Q Resp P
  /-- Per-process response `GCAS` object `R_p` (initially `(0, NULL)`). -/
  respObj : P → RespEntry Resp
  /-- Per-process local control phase. -/
  threads : P → ProcPhase Q Op Resp P
  /-- Observational count of completed operations per process (never read by the algorithm). -/
  completedCount : P → ℕ
  /-- Observational external invocation/response history (never read by the algorithm). -/
  history : History P (fun _ : Unit ↦ Op) (fun _ : Unit ↦ Resp)

namespace Config

variable {P Q Op Resp : Type u}

/-- Dereference a `RespPtr` in configuration `s`: `RespPtr.noop` always yields the immutable
`(0, ⊥)`, while `RespPtr.proc p` reads `s.respObj p` (Definition `def:op_state`). -/
@[expose]
def readRespPtr (s : Config P Q Op Resp) : RespPtr P → RespEntry Resp
  | .noop => ⟨0, .bot⟩
  | .proc p => s.respObj p

@[simp]
theorem readRespPtr_noop (s : Config P Q Op Resp) :
    s.readRespPtr .noop = ⟨0, .bot⟩ :=
  rfl

@[simp]
theorem readRespPtr_proc (s : Config P Q Op Resp) (p : P) :
    s.readRespPtr (.proc p) = s.respObj p :=
  rfl

end Config

/-- Initial global configuration of Algorithm 1 for sequential type `T` (Sections 3 & 4):
`C = 1`, `A = (0, NOOP, h(NOOP))`, `S = (0, T.init, ⊥, h(NOOP))`, `R_p = (0, NULL)`,
all processes idle, and empty external history. -/
@[expose]
def initConfig (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) :
    Config P Q Op Resp where
  clock := 1
  announceObj := ⟨0, none, .noop⟩
  stateObj := ⟨0, T.init, .bot, .noop⟩
  respObj := fun _ ↦ ⟨0, .null⟩
  threads := fun _ ↦ .idle
  completedCount := fun _ ↦ 0
  history := []

/-- Initial clock value of `initConfig`. -/
@[simp]
theorem initConfig_clock (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) :
    (initConfig P T).clock = 1 := rfl

/-- Initial announce entry of `initConfig`. -/
@[simp]
theorem initConfig_announceObj (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) :
    (initConfig P T).announceObj = ⟨0, none, .noop⟩ := rfl

/-- Initial state entry of `initConfig`. -/
@[simp]
theorem initConfig_stateObj (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) :
    (initConfig P T).stateObj = ⟨0, T.init, .bot, .noop⟩ := rfl

/-- Initial per-process response object of `initConfig`. -/
@[simp]
theorem initConfig_respObj (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) (p : P) :
    (initConfig P T).respObj p = ⟨0, .null⟩ := rfl

/-- Initial per-process control phase of `initConfig`. -/
@[simp]
theorem initConfig_threads (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) (p : P) :
    (initConfig P T).threads p = .idle := rfl

/-- Initial per-process completion count of `initConfig`. -/
@[simp]
theorem initConfig_completedCount (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp)
    (p : P) : (initConfig P T).completedCount p = 0 := rfl

/-- Initial external history of `initConfig`. -/
@[simp]
theorem initConfig_history (P : Type u) {Q Op Resp : Type u} (T : ObjectType Q Op Resp) :
    (initConfig P T).history = [] := rfl

/-- Invocation transition (`line:op_start`): idle process `p` invokes an arbitrary operation
`op : Op`, moving to `ProcPhase.getTime op` and recording `.inv p () op` in `history`. -/
@[expose]
def invokeRel {P Q Op Resp : Type u} [DecidableEq P]
    (s : Config P Q Op Resp) (p : P) (s' : Config P Q Op Resp) : Prop :=
  s.threads p = .idle ∧
    ∃ op : Op,
      s' = { s with
        threads := Function.update s.threads p (.getTime op)
        history := s.history ++ [.inv p () op] }

/-- Single atomic low-level step of process `p` in Algorithm 1 (`alg:wait-free-simple`),
returning `(nextConfig, completed)`. All shared-memory updates are performed via `fetchIncObj`
and `gcasObj`. -/
@[expose]
def stepFn {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
    [DecidableEq Resp] {T : ObjectType Q Op Resp} (hApply : ApplySpec T)
    (s : Config P Q Op Resp) (p : P) : Config P Q Op Resp × Bool :=
  match s.threads p with
  | .idle => (s, false)
  | .getTime op =>
    let res := (fetchIncObj 1).step () s.clock
    ({ s with
        clock := res.1
        threads := Function.update s.threads p (.resetHelp op res.2) }, false)
  | .resetHelp op t =>
    let r' := ((gcasObj (s.respObj p)).step
      (.gcas (fun _ _ ↦ true) ⟨t, .null⟩ ⟨t, .null⟩) (s.respObj p)).1
    ({ s with
        respObj := Function.update s.respObj p r'
        threads := Function.update s.threads p (.loopCheck op t) }, false)
  | .loopCheck op t =>
    match (s.respObj p).resp with
    | .val r =>
      ({ s with threads := Function.update s.threads p (.returnResp op t r) }, false)
    | _ =>
      ({ s with threads := Function.update s.threads p (.readState op t) }, false)
  | .readState op t =>
    ({ s with threads := Function.update s.threads p (.copyResp op t s.stateObj) }, false)
  | .copyResp op t st =>
    match st.roptr with
    | .noop =>
      ({ s with threads := Function.update s.threads p (.announceGCAS op t st) }, false)
    | .proc q =>
      let cur := s.respObj q
      let r' := ((gcasObj cur).step
        (.gcas (fun a b ↦ decide (a = b)) ⟨st.time, .null⟩ ⟨st.time, st.resp⟩) cur).1
      ({ s with
          respObj := Function.update s.respObj q r'
          threads := Function.update s.threads p (.announceGCAS op t st) }, false)
  | .announceGCAS op t st =>
    let ann' := ((gcasObj s.announceObj).step
      (.gcas (fun cur exp ↦ decide (cur.time > exp.time))
        ⟨t, some op, .proc p⟩ ⟨t, some op, .proc p⟩) s.announceObj).1
    ({ s with
        announceObj := ann'
        threads := Function.update s.threads p (.readAnnounce op t st) }, false)
  | .readAnnounce op t st =>
    ({ s with
        threads := Function.update s.threads p (.readHelp op t st s.announceObj) }, false)
  | .readHelp op t st ann =>
    let hr := s.readRespPtr ann.roptr
    ({ s with threads := Function.update s.threads p (.checkHelp op t st ann hr) }, false)
  | .checkHelp op t st ann hr =>
    if hr = ⟨ann.time, .null⟩ then
      ({ s with threads := Function.update s.threads p (.applyOp op t st ann) }, false)
    else
      ({ s with threads := Function.update s.threads p (.announceCAS op t ann) }, false)
  | .applyOp op t st ann =>
    match ann.op with
    | some op' =>
      let res := hApply.apply op' st.state
      ({ s with
          threads := Function.update s.threads p
            (.stateCAS op t st ann res.1 (.val res.2)) }, false)
    | none =>
      ({ s with threads := Function.update s.threads p (.loopCheck op t) }, false)
  | .stateCAS op t st ann newState newResp =>
    let st' := ((gcasObj s.stateObj).step
      (.gcas (fun a b ↦ decide (a = b)) st ⟨ann.time, newState, newResp, ann.roptr⟩)
      s.stateObj).1
    ({ s with
        stateObj := st'
        threads := Function.update s.threads p (.loopCheck op t) }, false)
  | .announceCAS op t ann =>
    let ann' := ((gcasObj s.announceObj).step
      (.gcas (fun a b ↦ decide (a = b)) ann ⟨t, some op, .proc p⟩) s.announceObj).1
    ({ s with
        announceObj := ann'
        threads := Function.update s.threads p (.loopCheck op t) }, false)
  | .returnResp _ _ r =>
    ({ s with
        threads := Function.update s.threads p .idle
        completedCount := Function.update s.completedCount p (s.completedCount p + 1)
        history := s.history ++ [.resp p () r] }, true)

section StepFnAPI

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp}

/-- `stepFn` when process `p` is `idle`. -/
theorem stepFn_idle (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P}
    (hth : s.threads p = .idle) : stepFn hApply s p = (s, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:time_assignment` (`getTime`). -/
theorem stepFn_getTime (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op}
    (hth : s.threads p = .getTime op) :
    stepFn hApply s p =
      ({ s with
          clock := s.clock + 1
          threads := Function.update s.threads p (.resetHelp op s.clock) }, false) := by
  simp only [stepFn, hth, fetchIncObj_step]

/-- `stepFn` at `line:reset_help_struct` (`resetHelp`). -/
theorem stepFn_resetHelp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    (hth : s.threads p = .resetHelp op t) :
    stepFn hApply s p =
      ({ s with
          respObj := Function.update s.respObj p ⟨t, .null⟩
          threads := Function.update s.threads p (.loopCheck op t) }, false) := by
  simp only [stepFn, hth, gcasObj_step_gcas, ↓reduceIte]

/-- `stepFn` at `line:loop_start` (`loopCheck`). -/
theorem stepFn_loopCheck (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    (hth : s.threads p = .loopCheck op t) :
    stepFn hApply s p =
      match (s.respObj p).resp with
      | .val r => ({ s with threads := Function.update s.threads p (.returnResp op t r) }, false)
      | _ => ({ s with threads := Function.update s.threads p (.readState op t) }, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:g_r_query` (`readState`). -/
theorem stepFn_readState (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    (hth : s.threads p = .readState op t) :
    stepFn hApply s p =
      ({ s with threads := Function.update s.threads p (.copyResp op t s.stateObj) }, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:help_pointer_cas` (`copyResp`). -/
theorem stepFn_copyResp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    {st : StateEntry Q Resp P} (hth : s.threads p = .copyResp op t st) :
    stepFn hApply s p =
      match st.roptr with
      | .noop =>
        ({ s with threads := Function.update s.threads p (.announceGCAS op t st) }, false)
      | .proc q =>
        let r' := if s.respObj q = ⟨st.time, .null⟩ then ⟨st.time, st.resp⟩ else s.respObj q
        ({ s with
            respObj := Function.update s.respObj q r'
            threads := Function.update s.threads p (.announceGCAS op t st) }, false) := by
  simp only [stepFn, hth, gcasObj_step_gcas, decide_eq_true_eq]
  cases st.roptr with
  | noop => rfl
  | proc q => dsimp only; split_ifs <;> rfl

/-- `stepFn` at `line:g_a_gcas` (`announceGCAS`). -/
theorem stepFn_announceGCAS (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op}
    {t : ℕ} {st : StateEntry Q Resp P} (hth : s.threads p = .announceGCAS op t st) :
    stepFn hApply s p =
      (let ann' := if s.announceObj.time > t then ⟨t, some op, .proc p⟩ else s.announceObj
       { s with
          announceObj := ann'
          threads := Function.update s.threads p (.readAnnounce op t st) }, false) := by
  simp only [stepFn, hth, gcasObj_step_gcas, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `stepFn` at `line:g_a_query` (`readAnnounce`). -/
theorem stepFn_readAnnounce (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op}
    {t : ℕ} {st : StateEntry Q Resp P} (hth : s.threads p = .readAnnounce op t st) :
    stepFn hApply s p =
      ({ s with threads := Function.update s.threads p (.readHelp op t st s.announceObj) },
        false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:help_pointer_query` (`readHelp`). -/
theorem stepFn_readHelp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P}
    (hth : s.threads p = .readHelp op t st ann) :
    stepFn hApply s p =
      ({ s with
          threads := Function.update s.threads p
            (.checkHelp op t st ann (s.readRespPtr ann.roptr)) }, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:help` (`checkHelp`). -/
theorem stepFn_checkHelp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P} {hr : RespEntry Resp}
    (hth : s.threads p = .checkHelp op t st ann hr) :
    stepFn hApply s p =
      if hr = ⟨ann.time, .null⟩ then
        ({ s with threads := Function.update s.threads p (.applyOp op t st ann) }, false)
      else
        ({ s with threads := Function.update s.threads p (.announceCAS op t ann) }, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:apply` (`applyOp`). -/
theorem stepFn_applyOp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P}
    (hth : s.threads p = .applyOp op t st ann) :
    stepFn hApply s p =
      match ann.op with
      | some op' =>
        let res := hApply.apply op' st.state
        ({ s with
            threads := Function.update s.threads p
              (.stateCAS op t st ann res.1 (.val res.2)) }, false)
      | none =>
        ({ s with threads := Function.update s.threads p (.loopCheck op t) }, false) := by
  simp only [stepFn, hth]

/-- `stepFn` at `line:g_r_cas` (`stateCAS`). -/
theorem stepFn_stateCAS (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op} {t : ℕ}
    {st : StateEntry Q Resp P} {ann : AnnounceEntry Op P} {ns : Q} {nr : RespVal Resp}
    (hth : s.threads p = .stateCAS op t st ann ns nr) :
    stepFn hApply s p =
      (let st' := if s.stateObj = st then ⟨ann.time, ns, nr, ann.roptr⟩ else s.stateObj
       { s with
          stateObj := st'
          threads := Function.update s.threads p (.loopCheck op t) }, false) := by
  simp only [stepFn, hth, gcasObj_step_gcas, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `stepFn` at `line:g_a_cas` (`announceCAS`). -/
theorem stepFn_announceCAS (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op}
    {t : ℕ} {ann : AnnounceEntry Op P} (hth : s.threads p = .announceCAS op t ann) :
    stepFn hApply s p =
      (let ann' := if s.announceObj = ann then ⟨t, some op, .proc p⟩ else s.announceObj
       { s with
          announceObj := ann'
          threads := Function.update s.threads p (.loopCheck op t) }, false) := by
  simp only [stepFn, hth, gcasObj_step_gcas, decide_eq_true_eq]
  split_ifs <;> rfl

/-- `stepFn` at `line:op_done` (`returnResp`). -/
theorem stepFn_returnResp (hApply : ApplySpec T) {s : Config P Q Op Resp} {p : P} {op : Op}
    {t : ℕ} {r : Resp} (hth : s.threads p = .returnResp op t r) :
    stepFn hApply s p =
      ({ s with
          threads := Function.update s.threads p .idle
          completedCount := Function.update s.completedCount p (s.completedCount p + 1)
          history := s.history ++ [.resp p () r] }, true) := by
  simp only [stepFn, hth]

/-- Stepping process `p` preserves `threads q` for every other process `q ≠ p`. -/
theorem stepFn_threads_of_ne (hApply : ApplySpec T) (s : Config P Q Op Resp) {p q : P}
    (hqp : q ≠ p) : (stepFn hApply s p).1.threads q = s.threads q := by
  unfold stepFn
  cases s.threads p <;>
    simp only [gcasObj_step_gcas, fetchIncObj_step, Function.update_of_ne hqp]
  · cases (s.respObj p).resp <;> simp only [Function.update_of_ne hqp]
  · rename_i st
    cases st.roptr <;> simp only [Function.update_of_ne hqp]
  · split_ifs <;> simp only [Function.update_of_ne hqp]
  · rename_i ann
    cases ann.op <;> simp only [Function.update_of_ne hqp]

/-- Stepping process `p` preserves `completedCount q` for every other process `q ≠ p`. -/
theorem stepFn_completedCount_of_ne (hApply : ApplySpec T) (s : Config P Q Op Resp) {p q : P}
    (hqp : q ≠ p) : (stepFn hApply s p).1.completedCount q = s.completedCount q := by
  unfold stepFn
  cases s.threads p <;>
    simp only [gcasObj_step_gcas, Function.update_of_ne hqp]
  · cases (s.respObj p).resp <;> rfl
  · rename_i st; cases st.roptr <;> rfl
  · split_ifs <;> rfl
  · rename_i ann; cases ann.op <;> rfl

/-- Any step other than `getTime` leaves `clock` unchanged. -/
theorem stepFn_clock_of_ne_getTime (hApply : ApplySpec T) (s : Config P Q Op Resp) (p : P)
    (hne : ∀ op, s.threads p ≠ .getTime op) : (stepFn hApply s p).1.clock = s.clock := by
  cases hth : s.threads p with
  | getTime op => exact absurd hth (hne op)
  | loopCheck _ _ => rw [stepFn_loopCheck hApply hth]; cases (s.respObj p).resp <;> rfl
  | copyResp _ _ st => rw [stepFn_copyResp hApply hth]; cases st.roptr <;> rfl
  | checkHelp _ _ _ _ _ => rw [stepFn_checkHelp hApply hth]; split_ifs <;> rfl
  | applyOp _ _ _ ann => rw [stepFn_applyOp hApply hth]; cases ann.op <;> rfl
  | _ => simp only [stepFn, hth]

/-- Any step other than `returnResp` leaves `completedCount`, `history`, and `done = false`
unchanged. -/
theorem stepFn_of_ne_returnResp (hApply : ApplySpec T) (s : Config P Q Op Resp) (p : P)
    (hne : ∀ op t r, s.threads p ≠ .returnResp op t r) :
    (stepFn hApply s p).1.completedCount = s.completedCount ∧
      (stepFn hApply s p).1.history = s.history ∧
      (stepFn hApply s p).2 = false := by
  cases hth : s.threads p with
  | returnResp op t r => exact absurd hth (hne op t r)
  | loopCheck _ _ =>
    rw [stepFn_loopCheck hApply hth]; cases (s.respObj p).resp <;> exact ⟨rfl, rfl, rfl⟩
  | copyResp _ _ st =>
    rw [stepFn_copyResp hApply hth]; cases st.roptr <;> exact ⟨rfl, rfl, rfl⟩
  | checkHelp _ _ _ _ _ =>
    rw [stepFn_checkHelp hApply hth]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  | applyOp _ _ _ ann =>
    rw [stepFn_applyOp hApply hth]; cases ann.op <;> exact ⟨rfl, rfl, rfl⟩
  | _ => simp only [stepFn, hth, and_self]

/-- Any step other than `stateCAS` leaves `stateObj` unchanged. -/
theorem stepFn_stateObj_of_ne_stateCAS (hApply : ApplySpec T) (s : Config P Q Op Resp) (p : P)
    (hne : ∀ op t st ann ns nr, s.threads p ≠ .stateCAS op t st ann ns nr) :
    (stepFn hApply s p).1.stateObj = s.stateObj := by
  cases hth : s.threads p with
  | stateCAS op t st ann ns nr => exact absurd hth (hne op t st ann ns nr)
  | loopCheck _ _ => rw [stepFn_loopCheck hApply hth]; cases (s.respObj p).resp <;> rfl
  | copyResp _ _ st => rw [stepFn_copyResp hApply hth]; cases st.roptr <;> rfl
  | checkHelp _ _ _ _ _ => rw [stepFn_checkHelp hApply hth]; split_ifs <;> rfl
  | applyOp _ _ _ ann => rw [stepFn_applyOp hApply hth]; cases ann.op <;> rfl
  | _ => simp only [stepFn, hth]

/-- Any step other than `announceGCAS` or `announceCAS` leaves `announceObj` unchanged. -/
theorem stepFn_announceObj_of_ne_announce (hApply : ApplySpec T) (s : Config P Q Op Resp) (p : P)
    (hne1 : ∀ op t st, s.threads p ≠ .announceGCAS op t st)
    (hne2 : ∀ op t ann, s.threads p ≠ .announceCAS op t ann) :
    (stepFn hApply s p).1.announceObj = s.announceObj := by
  cases hth : s.threads p with
  | announceGCAS op t st => exact absurd hth (hne1 op t st)
  | announceCAS op t ann => exact absurd hth (hne2 op t ann)
  | loopCheck _ _ => rw [stepFn_loopCheck hApply hth]; cases (s.respObj p).resp <;> rfl
  | copyResp _ _ st => rw [stepFn_copyResp hApply hth]; cases st.roptr <;> rfl
  | checkHelp _ _ _ _ _ => rw [stepFn_checkHelp hApply hth]; split_ifs <;> rfl
  | applyOp _ _ _ ann => rw [stepFn_applyOp hApply hth]; cases ann.op <;> rfl
  | _ => simp only [stepFn, hth]

/-- Any step other than `resetHelp` or `copyResp` leaves `respObj` unchanged. -/
theorem stepFn_respObj_of_ne_reset_copy (hApply : ApplySpec T) (s : Config P Q Op Resp) (p : P)
    (hne1 : ∀ op t, s.threads p ≠ .resetHelp op t)
    (hne2 : ∀ op t st, s.threads p ≠ .copyResp op t st) :
    (stepFn hApply s p).1.respObj = s.respObj := by
  cases hth : s.threads p with
  | resetHelp op t => exact absurd hth (hne1 op t)
  | copyResp op t st => exact absurd hth (hne2 op t st)
  | loopCheck _ _ => rw [stepFn_loopCheck hApply hth]; cases (s.respObj p).resp <;> rfl
  | checkHelp _ _ _ _ _ => rw [stepFn_checkHelp hApply hth]; split_ifs <;> rfl
  | applyOp _ _ _ ann => rw [stepFn_applyOp hApply hth]; cases ann.op <;> rfl
  | _ => simp only [stepFn, hth]

/-- Stepping any process `q` other than `p`'s own `resetHelp` preserves `(s.respObj p).time`. -/
theorem stepFn_respObj_time_of_ne_resetHelp (hApply : ApplySpec T) (s : Config P Q Op Resp)
    (p q : P) (hne : p = q → ∀ op t, s.threads q ≠ .resetHelp op t) :
    ((stepFn hApply s q).1.respObj p).time = (s.respObj p).time := by
  cases hth : s.threads q with
  | resetHelp op t =>
    have hpq : p ≠ q := fun h ↦ hne h op t hth
    rw [stepFn_resetHelp hApply hth]
    simp only [Function.update_of_ne hpq]
  | copyResp op t st =>
    rw [stepFn_copyResp hApply hth]
    cases st.roptr with
    | noop => rfl
    | proc target =>
      by_cases hpt : p = target
      · subst hpt; dsimp only; simp only [Function.update_self]
        split_ifs with h
        · rw [h]
        · rfl
      · dsimp only; simp only [Function.update_of_ne hpt]
  | _ =>
    rw [stepFn_respObj_of_ne_reset_copy hApply s q
      (fun _ _ h ↦ by rw [hth] at h; nomatch h)
      (fun _ _ _ h ↦ by rw [hth] at h; nomatch h)]

end StepFnAPI

/-- `Cslib.Distributed.ConcurrentObjects.ProgressSystem` instance for Algorithm 1
(`alg:wait-free-simple`) over an arbitrary (possibly infinite) process type `P`. -/
@[expose]
def universalSystem (P : Type u) {Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q]
    [DecidableEq Op] [DecidableEq Resp] (T : ObjectType Q Op Resp) (hApply : ApplySpec T) :
    ProgressSystem P where
  State := Config P Q Op Resp
  init := initConfig P T
  Active s p := s.threads p ≠ .idle
  Invoke := invokeRel
  step := stepFn hApply
  invoke_only_idle := by
    rintro s p _ ⟨hp, _⟩ hact
    exact hact hp
  active_after_invoke := by
    rintro s p _ ⟨_, op, rfl⟩
    simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  invoke_frame_active := by
    rintro s p q _ ⟨_, op, rfl⟩ hqp
    simp only [ne_eq, Function.update_of_ne hqp]
  active_after_step_false := by
    intro s p hact hfalse
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returnResp _ _ _ => simp only [stepFn, htp, Bool.true_eq_false] at hfalse
    | loopCheck _ _ =>
      simp only [stepFn, htp]
      cases (s.respObj p).resp <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | copyResp _ _ st =>
      simp only [stepFn, htp]
      cases st.roptr <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | checkHelp _ _ _ _ _ =>
      simp only [stepFn, htp]
      split_ifs <;> simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | applyOp _ _ _ ann =>
      simp only [stepFn, htp]
      cases ann.op <;>
        simp only [ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
    | _ =>
      simp only [stepFn, htp, ne_eq, Function.update_self, reduceCtorEq, not_false_eq_true]
  idle_after_step_true := by
    intro s p hact htrue
    cases htp : s.threads p with
    | idle => exact absurd htp hact
    | returnResp _ _ _ =>
      simp only [stepFn, htp, Function.update_self, ne_eq, not_true_eq_false,
        not_false_eq_true]
    | loopCheck _ _ =>
      simp only [stepFn, htp] at htrue
      cases h : (s.respObj p).resp <;> simp only [h, Bool.false_eq_true] at htrue
    | copyResp _ _ st =>
      simp only [stepFn, htp] at htrue
      cases h : st.roptr <;> simp only [h, Bool.false_eq_true] at htrue
    | checkHelp _ _ _ _ _ =>
      simp only [stepFn, htp] at htrue
      split_ifs at htrue
    | applyOp _ _ _ ann =>
      simp only [stepFn, htp] at htrue
      cases h : ann.op <;> simp only [h, Bool.false_eq_true] at htrue
    | _ => simp only [stepFn, htp, Bool.false_eq_true] at htrue
  step_frame_active := by
    intro s p q _ hqp
    simp only [ne_eq, stepFn_threads_of_ne hApply s hqp]

/-! ### Unified execution traces (finite and infinite implementation histories) -/

/-- An implementation history (trace) of Algorithm 1 starting from `initConfig P T`.
At each discrete step index `k : ℕ`, `steps k = some lbl` executes a valid transition
`Tr (states k) lbl (states (k + 1))` of `universalSystem`, while `steps k = none` represents a
stuttering step (used to embed finite executions seamlessly into `ℕ`-indexed traces). -/
structure Trace {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
    [DecidableEq Resp] (T : ObjectType Q Op Resp) (hApply : ApplySpec T) where
  /-- Global configuration at time `n` (after steps `0, ..., n - 1`). -/
  states : ℕ → Config P Q Op Resp
  /-- Transition executed between `states k` and `states (k + 1)`, or `none` if stuttering. -/
  steps : ℕ → Option (StepLabel P)
  /-- The trace begins at `initConfig P T`. -/
  states_zero : states 0 = initConfig P T
  /-- Every step respects the labelled transition system of `universalSystem`. -/
  valid : ∀ k,
    match steps k with
    | none => states (k + 1) = states k
    | some lbl => (universalSystem P T hApply).lts.Tr (states k) lbl (states (k + 1))

namespace Trace

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

private theorem mTr_exists_seq {State Label : Type u} {lts : LTS State Label}
    {s₀ s₁ : State} {μs : List Label} (h : lts.MTr s₀ μs s₁) :
    ∃ (st : ℕ → State),
      st 0 = s₀ ∧ st μs.length = s₁ ∧
      ∀ (k : ℕ) (hk : k < μs.length), lts.Tr (st k) μs[k] (st (k + 1)) := by
  induction h with
  | refl =>
    exact ⟨fun _ ↦ _, rfl, rfl, fun k hk ↦ by simp at hk⟩
  | @stepL s₀ μ s' μs s₁ htr _ ih =>
    obtain ⟨st, hst0, hstlen, hstvalid⟩ := ih
    refine ⟨fun k ↦ match k with | 0 => s₀ | k + 1 => st k, rfl, by simpa using hstlen, ?_⟩
    intro k hk
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero]
      rwa [hst0]
    | succ k' =>
      simp only [List.getElem_cons_succ]
      exact hstvalid k' (Nat.lt_of_succ_lt_succ hk)

/-- Embed any reachable configuration `s` of `universalSystem` into a `Trace` that reaches `s`
at some time `N` and stutters thereafter. -/
theorem exists_of_reachable {s : Config P Q Op Resp}
    (hr : (universalSystem P T hApply).Reachable s) :
    ∃ (tr : Trace (P := P) T hApply) (N : ℕ),
      tr.states N = s ∧ ∀ k ≥ N, tr.steps k = none := by
  obtain ⟨μs, hmtr⟩ := hr
  obtain ⟨st, hst0, hstN, hstvalid⟩ := mTr_exists_seq hmtr
  refine ⟨{
    states := fun k ↦ if k ≤ μs.length then st k else s
    steps := fun k ↦ μs[k]?
    states_zero := by simp [hst0, universalSystem]
    valid := fun k ↦ by
      by_cases hk : k < μs.length
      · have hk1 : k + 1 ≤ μs.length := hk
        have hk0 : k ≤ μs.length := Nat.le_of_lt hk
        simp only [List.getElem?_eq_getElem hk, hk0, hk1, ↓reduceIte]
        exact hstvalid k hk
      · have hge : μs.length ≤ k := Nat.le_of_not_lt hk
        rw [List.getElem?_eq_none hge]
        dsimp only
        by_cases heq : k = μs.length
        · subst heq
          have h1 : ¬ (μs.length + 1 ≤ μs.length) := by omega
          simp [h1, hstN]
        · have h0 : ¬ (k ≤ μs.length) := by omega
          have h1 : ¬ (k + 1 ≤ μs.length) := by omega
          simp [h0, h1]
  }, μs.length, by simp [hstN], fun k hk ↦ List.getElem?_eq_none hk⟩

/-- Prepend a finite reachability prefix to any `ProgressSystem.InfiniteExec` to obtain a full
`Trace` starting at `initConfig P T` with offset `K`. -/
theorem exists_of_infiniteExec (exec : (universalSystem P T hApply).InfiniteExec) :
    ∃ (tr : Trace (P := P) T hApply) (K : ℕ),
      (∀ n, tr.states (K + n) = exec.states n) ∧
      (∀ n, tr.steps (K + n) = some (exec.labels n)) := by
  obtain ⟨μs, hmtr⟩ := exec.reachable_zero
  obtain ⟨st, hst0, hstN, hstvalid⟩ := mTr_exists_seq hmtr
  let K := μs.length
  refine ⟨{
    states := fun k ↦ if k < K then st k else exec.states (k - K)
    steps := fun k ↦ if h : k < K then some μs[k] else some (exec.labels (k - K))
    states_zero := by
      by_cases hK : 0 < K
      · simp [hK, hst0, universalSystem]
      · have hK0 : K = 0 := by omega
        have hst' : st 0 = exec.states 0 := by simpa [K, hK0] using hstN
        simp [hK, ← hst', hst0, universalSystem]
    valid := fun k ↦ by
      by_cases hk : k < K
      · simp only [hk, ↓reduceDIte, ↓reduceIte]
        by_cases hk1 : k + 1 < K
        · simp only [hk1, ↓reduceIte]
          exact hstvalid k hk
        · have heq : k + 1 = K := by omega
          simp only [heq, lt_irrefl, ↓reduceIte, Nat.sub_self]
          rw [← hstN]
          simpa [K, heq] using hstvalid k hk
      · have hge : K ≤ k := Nat.le_of_not_lt hk
        have hk1 : ¬ (k + 1 < K) := by omega
        have hsub : k + 1 - K = (k - K) + 1 := by omega
        simp only [hk, hk1, ↓reduceDIte, ↓reduceIte, hsub]
        exact exec.valid (k - K)
  }, K, fun n ↦ by
      have h : ¬ (K + n < K) := by omega
      simp only [h, ↓reduceIte, Nat.add_sub_cancel_left]
      rfl,
    fun n ↦ by
      have h : ¬ (K + n < K) := by omega
      simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left]⟩

end Trace

/-! ### Section 4 core definitions: operation executions, timestamps, Complete, and Done -/

/-- An operation execution in Algorithm 1 (Section 4, Definition `def:op_state`): either the
distinguished initial `NOOP` operation or a real operation execution `real id` (`id : OpId P`,
i.e. process `id.proc`'s `id.idx`-th invocation). -/
inductive OpExec (P : Type u) where
  /-- The sentinel `NOOP` operation stored initially in `A` and `S`. -/
  | noop
  /-- Real operation execution `id = ⟨proc, idx⟩` invoked by process `id.proc`. -/
  | real (id : OpId P)
  deriving @[expose] DecidableEq

/-- Response-object pointer `h(o)` associated with operation execution `o`
(Definition `def:op_state`). -/
@[expose]
def opRespPtr {P : Type u} : OpExec P → RespPtr P
  | .noop => .noop
  | .real id => .proc id.proc

@[simp]
theorem opRespPtr_noop {P : Type u} : opRespPtr (.noop : OpExec P) = .noop := rfl

@[simp]
theorem opRespPtr_real {P : Type u} (id : OpId P) : opRespPtr (.real id) = .proc id.proc := rfl

section StepPredicates

variable {P Q Op Resp : Type u} [DecidableEq P] [DecidableEq Q] [DecidableEq Op]
  [DecidableEq Resp] {T : ObjectType Q Op Resp} {hApply : ApplySpec T}

/-- Step `k` in `tr` is an invocation step (`line:op_start`) for `id = ⟨p, idx⟩` invoking `op`. -/
@[expose]
def IsInvokeStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) (op : Op) : Prop :=
  tr.steps k = some (.invoke id.proc) ∧
    (tr.states k).completedCount id.proc = id.idx ∧
    (tr.states (k + 1)).threads id.proc = .getTime op

/-- Process `p` takes a low-level implementation step at `k` during `DoOp(id)`. -/
@[expose]
def IsExecStepOf (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) : Prop :=
  (∃ done, tr.steps k = some (.exec id.proc done)) ∧
    (tr.states k).completedCount id.proc = id.idx

/-- Step `k` in `tr` executes `line:time_assignment` (`t ← F&I(C)`) for `id`. -/
@[expose]
def IsTimeAssignStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) : Prop :=
  IsExecStepOf tr k id ∧ ∃ op, (tr.states k).threads id.proc = .getTime op

/-- Step `k` in `tr` executes `line:reset_help_struct` (`R_p ← (t, NULL)`) for `id`. -/
@[expose]
def IsResetHelpStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) : Prop :=
  IsExecStepOf tr k id ∧ ∃ op t, (tr.states k).threads id.proc = .resetHelp op t

/-- Step `k` in `tr` executes `line:loop_start` (`while R_p.resp = NULL`) for `id`. -/
@[expose]
def IsLoopCheckStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) : Prop :=
  IsExecStepOf tr k id ∧ ∃ op t, (tr.states k).threads id.proc = .loopCheck op t

/-- Step `k` in `tr` executes `line:g_r_query` (`Read(S)`) by process `p`. -/
@[expose]
def IsReadStateStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t, (tr.states k).threads p = .readState op t

/-- Step `k` in `tr` executes `line:help_pointer_cas` by process `p` using state snapshot `st`. -/
@[expose]
def IsCopyRespStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (st : StateEntry Q Resp P) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t, (tr.states k).threads p = .copyResp op t st

/-- Step `k` in `tr` executes `line:g_a_gcas` by process `p` during `DoOp(id)`. -/
@[expose]
def IsAnnounceGCASStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) : Prop :=
  IsExecStepOf tr k id ∧ ∃ op t st, (tr.states k).threads id.proc = .announceGCAS op t st

/-- Step `k` in `tr` executes `line:g_a_query` (`Read(A)`) by process `p`. -/
@[expose]
def IsReadAnnounceStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t st, (tr.states k).threads p = .readAnnounce op t st

/-- Step `k` in `tr` executes `line:help_pointer_query` (`Read(roptr')`) by process `p` for
announced entry `ann`. -/
@[expose]
def IsReadHelpStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (ann : AnnounceEntry Op P) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t st, (tr.states k).threads p = .readHelp op t st ann

/-- Step `k` in `tr` executes `line:help` (`if (t̂, r̂) = (t', NULL)`) by process `p` for
announced entry `ann` and read response entry `hr`. -/
@[expose]
def IsCheckHelpStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (ann : AnnounceEntry Op P) (hr : RespEntry Resp) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t st, (tr.states k).threads p = .checkHelp op t st ann hr

/-- Step `k` in `tr` executes `line:g_r_cas` by process `p` with expected state snapshot `st`,
announced entry `ann`, new state `newState`, and new response `newResp`. -/
@[expose]
def IsStateCASStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
    (newState : Q) (newResp : RespVal Resp) : Prop :=
  (∃ done, tr.steps k = some (.exec p done)) ∧
    ∃ op t, (tr.states k).threads p = .stateCAS op t st ann newState newResp

/-- Step `k` in `tr` executes `line:g_r_cas` by `p` and returns `true` (`S = st`). -/
@[expose]
def IsStateCASSuccStep (tr : Trace (P := P) T hApply) (k : ℕ) (p : P)
    (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
    (newState : Q) (newResp : RespVal Resp) : Prop :=
  IsStateCASStep tr k p st ann newState newResp ∧ (tr.states k).stateObj = st

/-- Step `k` in `tr` executes `line:g_a_cas` during `DoOp(id)` with expected `ann`. -/
@[expose]
def IsAnnounceCASStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P)
    (ann : AnnounceEntry Op P) : Prop :=
  IsExecStepOf tr k id ∧ ∃ op t, (tr.states k).threads id.proc = .announceCAS op t ann

/-- Step `k` in `tr` executes `line:op_done` (response step) for `id`, returning `r`. -/
@[expose]
def IsOpDoneStep (tr : Trace (P := P) T hApply) (k : ℕ) (id : OpId P) (r : Resp) : Prop :=
  tr.steps k = some (.exec id.proc true) ∧
    (tr.states k).completedCount id.proc = id.idx ∧
    ∃ op t, (tr.states k).threads id.proc = .returnResp op t r

/-- Timestamp `t(o) ∈ ℕ ∪ {∞}` of operation execution `o` in trace `tr` (Definition
`def:op_state`): `t(NOOP) = 0`; for `o = real id`, `t(o)` is the value returned by `F&I(C)` on
`line:time_assignment` in `DoOp(id)`, or `⊤` (`∞`) if `line:time_assignment` is never executed
for `id`. -/
noncomputable def opTime (tr : Trace (P := P) T hApply) : OpExec P → WithTop ℕ
  | .noop => (0 : ℕ)
  | .real id =>
    @dite _ (∃ k, IsTimeAssignStep tr k id) (Classical.propDecidable _)
      (fun h ↦ ((tr.states (Classical.choose h)).clock : ℕ))
      (fun _ ↦ ⊤)

/-- `t(NOOP) = 0` (Definition `def:op_state`). -/
@[simp]
theorem opTime_noop (tr : Trace (P := P) T hApply) :
    opTime tr .noop = (0 : ℕ) := by
  rfl

/-- An operation execution `o` is *complete at time `t`* (Definition `def:complete`) if `o` is a
real operation whose owner executed `line:op_done` before time `t` (i.e., at some step `k < t`,
so its response step has already taken effect by configuration `states t`). -/
def CompleteAt (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) : Prop :=
  match o with
  | .noop => False
  | .real id => ∃ k < t, ∃ r, IsOpDoneStep tr k id r

/-- An operation execution `o` is *done at time `t`* (Definition `def:done`) if there exists a time
`t' ≤ t` at which `h(o) = (t(o), r)` for some `r ≠ NULL`. -/
def DoneAt (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) : Prop :=
  ∃ t' ≤ t, ∃ (ts : ℕ) (r : RespVal Resp),
    opTime tr o = (ts : WithTop ℕ) ∧
    (tr.states t').readRespPtr (opRespPtr o) = ⟨ts, r⟩ ∧
    r ≠ .null

/-- Operation execution `o` is *stored in `A` at time `t`* (Observation
`observation:g_a_is_well_formed`). -/
def StoredInAnnounce (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) : Prop :=
  opTime tr o = ((tr.states t).announceObj.time : WithTop ℕ) ∧
    (tr.states t).announceObj.roptr = opRespPtr o

/-- Operation execution `o` is *stored in `S` at time `t`* (Observation
`observation:g_r_is_well_formed`). -/
def StoredInState (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) : Prop :=
  opTime tr o = ((tr.states t).stateObj.time : WithTop ℕ) ∧
    (tr.states t).stateObj.roptr = opRespPtr o ∧
    (tr.states t).stateObj.resp ≠ .null

/-- Step `k` executes `line:help_pointer_cas` for operation execution `o`
(Observation `observation:help_pointer_cas_is_well_formed`). -/
def CopyRespFor (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P) : Prop :=
  ∃ (p : P) (st : StateEntry Q Resp P),
    IsCopyRespStep tr k p st ∧
    opTime tr o = (st.time : WithTop ℕ) ∧
    st.roptr = opRespPtr o ∧
    st.resp ≠ .null

/-- Step `k` executes `line:g_r_cas` for operation execution `o`
(Observation `observation:g_r_is_well_formed`). -/
def StateCASFor (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P) : Prop :=
  ∃ (p : P) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
    (newState : Q) (newResp : RespVal Resp),
    IsStateCASStep tr k p st ann newState newResp ∧
    opTime tr o = (ann.time : WithTop ℕ) ∧
    ann.roptr = opRespPtr o ∧
    newResp ≠ .null

/-- Step `k` executes `line:g_r_cas` for operation execution `o` and returns `true`, writing
response `newResp ≠ NULL`. -/
def StateCASSuccFor (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P)
    (newResp : RespVal Resp) : Prop :=
  ∃ (p : P) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P) (newState : Q),
    IsStateCASSuccStep tr k p st ann newState newResp ∧
    opTime tr o = (ann.time : WithTop ℕ) ∧
    ann.roptr = opRespPtr o ∧
    newResp ≠ .null

/-- Characterization of `CompleteAt` for a real operation execution. -/
theorem completeAt_real_iff (tr : Trace (P := P) T hApply) (id : OpId P) (t : ℕ) :
    CompleteAt tr (.real id) t ↔ ∃ k < t, ∃ r, IsOpDoneStep tr k id r :=
  Iff.rfl

/-- `NOOP` is never marked `CompleteAt`. -/
@[simp]
theorem not_completeAt_noop (tr : Trace (P := P) T hApply) (t : ℕ) :
    ¬ CompleteAt tr .noop t :=
  id

/-- Characterization of `DoneAt`. -/
theorem doneAt_iff (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) :
    DoneAt tr o t ↔
      ∃ t' ≤ t, ∃ (ts : ℕ) (r : RespVal Resp),
        opTime tr o = (ts : WithTop ℕ) ∧
        (tr.states t').readRespPtr (opRespPtr o) = ⟨ts, r⟩ ∧
        r ≠ .null :=
  Iff.rfl

/-- `NOOP` is always done at every time `t` (`h(NOOP) = (0, ⊥)` with `⊥ ≠ NULL`). -/
theorem doneAt_noop (tr : Trace (P := P) T hApply) (t : ℕ) :
    DoneAt tr .noop t :=
  ⟨t, le_rfl, 0, .bot, opTime_noop tr, rfl, fun h ↦ nomatch h⟩

/-- Characterization of `StoredInAnnounce`. -/
theorem storedInAnnounce_iff (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) :
    StoredInAnnounce tr o t ↔
      opTime tr o = ((tr.states t).announceObj.time : WithTop ℕ) ∧
        (tr.states t).announceObj.roptr = opRespPtr o :=
  Iff.rfl

/-- Characterization of `StoredInState`. -/
theorem storedInState_iff (tr : Trace (P := P) T hApply) (o : OpExec P) (t : ℕ) :
    StoredInState tr o t ↔
      opTime tr o = ((tr.states t).stateObj.time : WithTop ℕ) ∧
        (tr.states t).stateObj.roptr = opRespPtr o ∧
        (tr.states t).stateObj.resp ≠ .null :=
  Iff.rfl

/-- Characterization of `CopyRespFor`. -/
theorem copyRespFor_iff (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P) :
    CopyRespFor tr k o ↔
      ∃ (p : P) (st : StateEntry Q Resp P),
        IsCopyRespStep tr k p st ∧
        opTime tr o = (st.time : WithTop ℕ) ∧
        st.roptr = opRespPtr o ∧
        st.resp ≠ .null :=
  Iff.rfl

/-- Characterization of `StateCASFor`. -/
theorem stateCASFor_iff (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P) :
    StateCASFor tr k o ↔
      ∃ (p : P) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P)
        (newState : Q) (newResp : RespVal Resp),
        IsStateCASStep tr k p st ann newState newResp ∧
        opTime tr o = (ann.time : WithTop ℕ) ∧
        ann.roptr = opRespPtr o ∧
        newResp ≠ .null :=
  Iff.rfl

/-- Characterization of `StateCASSuccFor`. -/
theorem stateCASSuccFor_iff (tr : Trace (P := P) T hApply) (k : ℕ) (o : OpExec P)
    (newResp : RespVal Resp) :
    StateCASSuccFor tr k o newResp ↔
      ∃ (p : P) (st : StateEntry Q Resp P) (ann : AnnounceEntry Op P) (newState : Q),
        IsStateCASSuccStep tr k p st ann newState newResp ∧
        opTime tr o = (ann.time : WithTop ℕ) ∧
        ann.roptr = opRespPtr o ∧
        newResp ≠ .null :=
  Iff.rfl

/-- Every successful `line:g_r_cas` for `o` is in particular an execution of `line:g_r_cas` for
`o`. -/
theorem stateCASFor_of_succ {tr : Trace (P := P) T hApply} {k : ℕ} {o : OpExec P}
    {r : RespVal Resp} (h : StateCASSuccFor tr k o r) : StateCASFor tr k o := by
  obtain ⟨p, st, ann, newState, hsucc, ht, hptr, hne⟩ := h
  exact ⟨p, st, ann, newState, r, hsucc.1, ht, hptr, hne⟩

/-- When `IsTimeAssignStep tr k id` holds and no other step assigns a timestamp to `id`,
`opTime tr (.real id)` equals `(tr.states k).clock`. -/
theorem opTime_eq_clock_of_unique {tr : Trace (P := P) T hApply} {k : ℕ} {id : OpId P}
    (hk : IsTimeAssignStep tr k id)
    (huniq : ∀ k', IsTimeAssignStep tr k' id → k' = k) :
    opTime tr (.real id) = ((tr.states k).clock : WithTop ℕ) := by
  have hex : ∃ j, IsTimeAssignStep tr j id := ⟨k, hk⟩
  simp only [opTime, hex, ↓reduceDIte]
  have hchoose := huniq (Classical.choose hex) (Classical.choose_spec hex)
  rw [hchoose]

/-- If `id` never executes `line:time_assignment` in `tr`, then `opTime tr (.real id) = ⊤`. -/
theorem opTime_eq_top_of_not_exists {tr : Trace (P := P) T hApply} {id : OpId P}
    (hno : ¬ ∃ k, IsTimeAssignStep tr k id) :
    opTime tr (.real id) = ⊤ := by
  simp only [opTime, hno, ↓reduceDIte]

/-- If `opTime tr (.real id) ≠ ⊤`, then `id` executed `line:time_assignment` at some step `k`. -/
theorem exists_timeAssign_of_opTime_ne_top {tr : Trace (P := P) T hApply} {id : OpId P}
    (hne : opTime tr (.real id) ≠ ⊤) :
    ∃ k, IsTimeAssignStep tr k id := by
  by_contra hno
  exact hne (opTime_eq_top_of_not_exists hno)

end StepPredicates

end Papers.arxiv_2410_19102
