module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kåre von Geijer, Philippas Tsigas, "How to
   Relax Instantly: Elastic Relaxation of Concurrent Data Structures", arXiv:2403.13644,
   https://arxiv.org/abs/2403.13644. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Linearizability.Basic

/-!
# Quantitative and Elastic Out-of-Order Relaxation Specifications

This module formalizes the static `k`-out-of-order relaxation specifications of Henzinger et al.
(cited in `main.tex`, lines 169, 265, 289) and their elastic
generalization (`main.tex`, line 265) directly on top of the canonical concurrent-object
linearizability framework `Cslib.Distributed.ConcurrentObjects` from `CslibFrontier`.

## Main definitions

- `StackOp`, `StackResp`, `QueueOp`, `QueueResp`: operations and responses for concurrent stacks
  and FIFO queues (relaxing non-empty removals with exact empty returns, `main.tex:289`).
- `evalRel` and `seqSpecOfRel`: relational sequential specifications extending
  `Cslib.Distributed.ConcurrentObjects.SeqSpec.ofMachine` to non-deterministic relaxed specs.
- `kOutOfOrderStackSpec`: `k`-out-of-order stack sequential specification (`Cslib.SeqSpec`),
  allowing any non-empty `pop` to remove an element at LIFO rank `i ≤ k`.
- `kOutOfOrderQueueSpec`: `k`-out-of-order queue sequential specification (`Cslib.SeqSpec`),
  allowing any non-empty `dequeue` to remove an element at FIFO rank `i ≤ k`.
- `ElasticItem`, `ElasticOp`, `elasticOutOfOrderStackSpec`, `elasticOutOfOrderQueueSpec`:
  elastic out-of-order specifications where each live item records the relaxation configuration
  history over its lifetime and its removal rank error is bounded by a function of that history
  (`main.tex:265`).

## Main results

- `kOutOfOrderStackSpec_mono`, `kOutOfOrderQueueSpec_mono`: monotonicity in the bound `k`.
- `elasticOutOfOrderStack_to_static`, `elasticOutOfOrderQueue_to_static`: constant-bound elastic
  executions specialize to static `k`-out-of-order legal histories (`main.tex:265, 289`).
- `isLinearizable_of_singleObj_legal`: any single-object legal sequential history is linearizable
  under `Cslib.Distributed.ConcurrentObjects.IsLinearizable`.
-/

public section

namespace Papers.arxiv_2403_13644

open Cslib.Distributed.ConcurrentObjects

universe u v

/-! ### Stack and Queue Operation/Response Signatures -/

/-- Operations of a concurrent stack storing values of type `α`. -/
inductive StackOp (α : Type u) where
  /-- Push an item `val` onto the stack. -/
  | push (val : α)
  /-- Pop an item from the stack. -/
  | pop
  deriving DecidableEq

/-- Responses of a concurrent stack storing values of type `α`. -/
inductive StackResp (α : Type u) where
  /-- Acknowledgement response for a `push` operation. -/
  | ok
  /-- Successful `pop` returning `val`. -/
  | val (val : α)
  /-- Empty `pop` returning when the stack has no items (`main.tex:289`). -/
  | empty
  deriving DecidableEq

/-- Operations of a concurrent FIFO queue storing values of type `α`. -/
inductive QueueOp (α : Type u) where
  /-- Enqueue an item `val` into the queue. -/
  | enqueue (val : α)
  /-- Dequeue an item from the queue. -/
  | dequeue
  deriving DecidableEq

/-- Responses of a concurrent FIFO queue storing values of type `α`. -/
inductive QueueResp (α : Type u) where
  /-- Acknowledgement response for an `enqueue` operation. -/
  | ok
  /-- Successful `dequeue` returning `val`. -/
  | val (val : α)
  /-- Empty `dequeue` returning when the queue has no items (`main.tex:289`). -/
  | empty
  deriving DecidableEq

/-! ### Relational Sequential Specifications (`SeqSpec`) -/

section RelationalSpec

variable {P Obj State : Type*} {Op Resp : Obj → Type*}

/-- Evaluate a single-object sequential history on `x` against a (possibly non-deterministic)
relational transition system `step s op res s'`, permitting an optional trailing pending invocation
so the accepted language is event-wise prefix-closed. -/
def evalRel (x : Obj) (step : State → Op x → Resp x → State → Prop) :
    State → History P Op Resp → Prop
  | _, [] => True
  | _, [.inv _ y _] => y = x
  | s, .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    ∃ (hx₁ : y₁ = x) (hx₂ : y₂ = x) (s' : State),
      p₁ = p₂ ∧ step s (hx₁ ▸ op) (hx₂ ▸ res) s' ∧ evalRel x step s' rest
  | _, _ => False

@[simp]
theorem evalRel_nil (x : Obj) (step : State → Op x → Resp x → State → Prop) (s : State) :
    evalRel (P := P) x step s [] :=
  trivial

theorem evalRel_cons_cons {x : Obj} {step : State → Op x → Resp x → State → Prop}
    {s s' : State} {p : P} {op : Op x} {res : Resp x} {rest : History P Op Resp}
    (hstep : step s op res s') (hrest : evalRel x step s' rest) :
    evalRel x step s (.inv p x op :: .resp p x res :: rest) :=
  ⟨rfl, rfl, s', rfl, hstep, hrest⟩

private theorem evalRel_obj_eq {x : Obj} {step : State → Op x → Resp x → State → Prop}
    {s : State} {H : History P Op Resp} (h : evalRel x step s H) :
    ∀ e ∈ H, e.obj = x := by
  match H with
  | [] => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | [.inv _ _ _] =>
    intro e hm
    rw [List.mem_singleton.mp hm]
    exact h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: rest =>
    obtain ⟨rfl, rfl, _, _, _, hrest⟩ := h
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · rfl
      · exact evalRel_obj_eq hrest e hm''

private theorem evalRel_isSequential {x : Obj} {step : State → Op x → Resp x → State → Prop}
    {s : State} {H : History P Op Resp} (h : evalRel x step s H) :
    History.IsSequential H := by
  match H with
  | [] | [.inv _ _ _] => trivial
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: _ =>
    obtain ⟨rfl, rfl, _, hp, _, hrest⟩ := h
    exact ⟨hp, rfl, evalRel_isSequential hrest⟩

private theorem evalRel_prefix_closed {x : Obj} {step : State → Op x → Resp x → State → Prop}
    {s : State} {H₁ H₂ : History P Op Resp} (hpre : H₁ <+: H₂) (h : evalRel x step s H₂) :
    evalRel x step s H₁ := by
  match H₁ with
  | [] => trivial
  | [e₁] =>
    obtain ⟨t, rfl⟩ := hpre
    cases e₁ with
    | resp _ _ _ => cases t <;> exact False.elim h
    | inv _ _ _ =>
      cases t with
      | nil => exact h
      | cons e₂ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ => exact h.1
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
      | inv _ _ _ =>
        cases e₂ with
        | inv _ _ _ => exact False.elim h
        | resp _ _ _ =>
          obtain ⟨rfl, rfl, s', hp, hstep, hrest₂⟩ := h
          exact ⟨rfl, rfl, s', hp, hstep, evalRel_prefix_closed ⟨t, hrest⟩ hrest₂⟩

theorem evalRel_mono {x : Obj} {step₁ step₂ : State → Op x → Resp x → State → Prop}
    (hsub : ∀ s op res s', step₁ s op res s' → step₂ s op res s')
    {s : State} {H : History P Op Resp} (h : evalRel x step₁ s H) :
    evalRel x step₂ s H := by
  match H with
  | [] => trivial
  | [.inv _ _ _] => exact h
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim h
  | .inv _ _ _ :: .resp _ _ _ :: rest =>
    obtain ⟨rfl, rfl, s', hp, hstep, hrest⟩ := h
    exact ⟨rfl, rfl, s', hp, hsub _ _ _ _ hstep, evalRel_mono hsub hrest⟩

/-- Construct a canonical `Cslib.Distributed.ConcurrentObjects.SeqSpec` for object `x` from a
non-deterministic sequential transition relation `(init, step)`. -/
def seqSpecOfRel (x : Obj) (init : State) (step : State → Op x → Resp x → State → Prop) :
    SeqSpec P Op Resp x where
  allowed := { H | evalRel x step init H }
  nil_mem := trivial
  obj_eq := evalRel_obj_eq
  isSequential := evalRel_isSequential
  prefix_closed := evalRel_prefix_closed

@[simp]
theorem mem_seqSpecOfRel_allowed (x : Obj) (init : State)
    (step : State → Op x → Resp x → State → Prop) (H : History P Op Resp) :
    H ∈ (seqSpecOfRel (P := P) x init step).allowed ↔ evalRel x step init H :=
  Iff.rfl

/-- Appending a single valid operation pair `(inv, resp)` preserves `evalRel`. -/
theorem evalRel_append_pair {x : Obj} {step : State → Op x → Resp x → State → Prop}
    {s₀ s₁ s₂ : State} {H : History P Op Resp} {p : P} {op : Op x} {res : Resp x}
    (hreach : ∀ rest, evalRel x step s₁ rest → evalRel x step s₀ (H ++ rest))
    (hstep : step s₁ op res s₂) :
    ∀ rest, evalRel x step s₂ rest →
      evalRel x step s₀ ((H ++ [.inv p x op, .resp p x res]) ++ rest) := by
  intro rest hrest
  rw [List.append_assoc]
  exact hreach _ (evalRel_cons_cons hstep hrest)

end RelationalSpec

/-! ### Static `k`-Out-of-Order Stack and Queue Specifications -/

/-- Single-step transition relation of a static `k`-out-of-order stack (Henzinger et al.,
`main.tex:169, 289`). The list state stores live items ordered from most recently pushed (index `0`)
to oldest; a non-empty `pop` may remove any item at index `i ≤ k` (rank error `i`), while an empty
return is allowed only when the stack is empty. -/
inductive KOutOfOrderStackStep {α : Type u} (k : ℕ) :
    List α → StackOp α → StackResp α → List α → Prop where
  /-- Pushing `a` places `a` at the LIFO top (index `0`). -/
  | push (L : List α) (a : α) :
      KOutOfOrderStackStep k L (.push a) .ok (a :: L)
  /-- Popping from an empty stack returns `.empty`. -/
  | popEmpty :
      KOutOfOrderStackStep k [] .pop .empty []
  /-- Popping an item at rank `i ≤ k` removes index `i` from the LIFO list. -/
  | popVal (L : List α) (i : ℕ) (hi : i < L.length) (hbound : i ≤ k) :
      KOutOfOrderStackStep k L .pop (.val L[i]) (L.eraseIdx i)

/-- Monotonicity of `KOutOfOrderStackStep` in the relaxation bound `k`. -/
theorem kOutOfOrderStackStep_mono {α : Type u} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {L L' : List α} {op : StackOp α} {res : StackResp α}
    (h : KOutOfOrderStackStep k₁ L op res L') :
    KOutOfOrderStackStep k₂ L op res L' := by
  cases h with
  | push L a => exact .push L a
  | popEmpty => exact .popEmpty
  | popVal L i hi hbound => exact .popVal L i hi (Nat.le_trans hbound hk)

/-- The `k`-out-of-order sequential specification of a stack object (`main.tex:169, 289, 352`)
as a canonical `Cslib.Distributed.ConcurrentObjects.SeqSpec`. -/
def kOutOfOrderStackSpec (P : Type*) {Obj : Type*} {α : Type u} (x : Obj) (k : ℕ) :
    SeqSpec P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α) x :=
  seqSpecOfRel x ([] : List α) (KOutOfOrderStackStep k)

@[simp]
theorem mem_kOutOfOrderStackSpec_allowed {P Obj : Type*} {α : Type u} (x : Obj) (k : ℕ)
    (H : History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α)) :
    H ∈ (kOutOfOrderStackSpec P x k).allowed ↔
      evalRel x (KOutOfOrderStackStep k) ([] : List α) H := by
  rfl

/-- Monotonicity of `kOutOfOrderStackSpec` in the relaxation bound `k`. -/
theorem kOutOfOrderStackSpec_mono {P Obj : Type*} {α : Type u} (x : Obj) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {H : History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α)}
    (h : H ∈ (kOutOfOrderStackSpec P x k₁).allowed) :
    H ∈ (kOutOfOrderStackSpec P x k₂).allowed :=
  evalRel_mono (fun _ _ _ _ hs ↦ kOutOfOrderStackStep_mono hk hs) h

/-- Single-step transition relation of a static `k`-out-of-order FIFO queue (Henzinger et al.,
`main.tex:169, 289`). The list state stores live items ordered from oldest enqueued (index `0`,
head) to newest (tail); a non-empty `dequeue` may remove any item at index `i ≤ k` (rank error
`i`), while an empty return is allowed only when the queue is empty. -/
inductive KOutOfOrderQueueStep {α : Type u} (k : ℕ) :
    List α → QueueOp α → QueueResp α → List α → Prop where
  /-- Enqueueing `a` appends `a` to the FIFO tail. -/
  | enqueue (L : List α) (a : α) :
      KOutOfOrderQueueStep k L (.enqueue a) .ok (L ++ [a])
  /-- Dequeueing from an empty queue returns `.empty`. -/
  | dequeueEmpty :
      KOutOfOrderQueueStep k [] .dequeue .empty []
  /-- Dequeueing an item at rank `i ≤ k` from the FIFO head removes index `i`. -/
  | dequeueVal (L : List α) (i : ℕ) (hi : i < L.length) (hbound : i ≤ k) :
      KOutOfOrderQueueStep k L .dequeue (.val L[i]) (L.eraseIdx i)

/-- Monotonicity of `KOutOfOrderQueueStep` in the relaxation bound `k`. -/
theorem kOutOfOrderQueueStep_mono {α : Type u} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {L L' : List α} {op : QueueOp α} {res : QueueResp α}
    (h : KOutOfOrderQueueStep k₁ L op res L') :
    KOutOfOrderQueueStep k₂ L op res L' := by
  cases h with
  | enqueue L a => exact .enqueue L a
  | dequeueEmpty => exact .dequeueEmpty
  | dequeueVal L i hi hbound => exact .dequeueVal L i hi (Nat.le_trans hbound hk)

/-- The `k`-out-of-order sequential specification of a FIFO queue object (`main.tex:169, 289`)
as a canonical `Cslib.Distributed.ConcurrentObjects.SeqSpec`. -/
def kOutOfOrderQueueSpec (P : Type*) {Obj : Type*} {α : Type u} (x : Obj) (k : ℕ) :
    SeqSpec P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α) x :=
  seqSpecOfRel x ([] : List α) (KOutOfOrderQueueStep k)

@[simp]
theorem mem_kOutOfOrderQueueSpec_allowed {P Obj : Type*} {α : Type u} (x : Obj) (k : ℕ)
    (H : History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α)) :
    H ∈ (kOutOfOrderQueueSpec P x k).allowed ↔
      evalRel x (KOutOfOrderQueueStep k) ([] : List α) H := by
  rfl

/-- Monotonicity of `kOutOfOrderQueueSpec` in the relaxation bound `k`. -/
theorem kOutOfOrderQueueSpec_mono {P Obj : Type*} {α : Type u} (x : Obj) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {H : History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α)}
    (h : H ∈ (kOutOfOrderQueueSpec P x k₁).allowed) :
    H ∈ (kOutOfOrderQueueSpec P x k₂).allowed :=
  evalRel_mono (fun _ _ _ _ hs ↦ kOutOfOrderQueueStep_mono hk hs) h

/-! ### Elastic Out-of-Order Relaxation (`main.tex:265`) -/

/-- A live item in an elastically relaxed concurrent data structure, recording its payload together
with the sequence of relaxation configurations observed during the item's lifetime (`main.tex:265`).
-/
@[ext]
structure ElasticItem (α : Type u) (Cfg : Type v) where
  /-- Payload stored in the data structure. -/
  val : α
  /-- History of relaxation configurations active from insertion through the current state. -/
  cfgHistory : List Cfg
  deriving DecidableEq

/-- State of an elastically relaxed container: the current relaxation configuration and the
ordered list of live items annotated with their lifetime configuration histories. -/
@[ext]
structure ElasticState (α : Type u) (Cfg : Type v) where
  /-- Current active relaxation configuration. -/
  currentCfg : Cfg
  /-- Ordered list of live items (`head` = LIFO top for stacks, FIFO head for queues). -/
  items : List (ElasticItem α Cfg)
  deriving DecidableEq

/-- Operations of an elastically relaxed stack, adding runtime reconfiguration (`main.tex:265`). -/
inductive ElasticStackOp (α : Type u) (Cfg : Type v) where
  /-- Push an item `val`. -/
  | push (val : α)
  /-- Pop an item. -/
  | pop
  /-- Reconfigure the active relaxation profile to `cfg`. -/
  | reconfigure (cfg : Cfg)
  deriving DecidableEq

/-- Operations of an elastically relaxed queue, adding runtime reconfiguration (`main.tex:265`). -/
inductive ElasticQueueOp (α : Type u) (Cfg : Type v) where
  /-- Enqueue an item `val`. -/
  | enqueue (val : α)
  /-- Dequeue an item. -/
  | dequeue
  /-- Reconfigure the active relaxation profile to `cfg`. -/
  | reconfigure (cfg : Cfg)
  deriving DecidableEq

/-- Single-step transition relation of an elastic out-of-order stack (`main.tex:265`), where the
allowed rank error of a `pop` is bounded by `bound` applied to the popped item's lifetime
configuration history. -/
inductive ElasticOutOfOrderStackStep {α : Type u} {Cfg : Type v}
    (bound : List Cfg → ℕ) :
    ElasticState α Cfg → ElasticStackOp α Cfg → StackResp α → ElasticState α Cfg → Prop where
  /-- Pushing `a` initializes its lifetime configuration history with `[s.currentCfg]`. -/
  | push (s : ElasticState α Cfg) (a : α) :
      ElasticOutOfOrderStackStep bound s (.push a) .ok
        { s with items := ⟨a, [s.currentCfg]⟩ :: s.items }
  /-- Popping from an empty elastic stack returns `.empty`. -/
  | popEmpty (c : Cfg) :
      ElasticOutOfOrderStackStep bound ⟨c, []⟩ .pop .empty ⟨c, []⟩
  /-- Popping item `i` is legal when its rank error `i` is bounded by `bound` on its lifetime
  configuration history. -/
  | popVal (s : ElasticState α Cfg) (i : ℕ) (hi : i < s.items.length)
      (hbound : i ≤ bound s.items[i].cfgHistory) :
      ElasticOutOfOrderStackStep bound s .pop (.val s.items[i].val)
        { s with items := s.items.eraseIdx i }
  /-- Reconfiguring updates `currentCfg` and appends `c'` to every live item's history. -/
  | reconfigure (s : ElasticState α Cfg) (c' : Cfg) :
      ElasticOutOfOrderStackStep bound s (.reconfigure c') .ok
        ⟨c', s.items.map fun it ↦ ⟨it.val, it.cfgHistory ++ [c']⟩⟩

/-- Single-step transition relation of an elastic out-of-order FIFO queue (`main.tex:265`), where
the allowed rank error of a `dequeue` is bounded by `bound` applied to the dequeued item's
lifetime configuration history. -/
inductive ElasticOutOfOrderQueueStep {α : Type u} {Cfg : Type v}
    (bound : List Cfg → ℕ) :
    ElasticState α Cfg → ElasticQueueOp α Cfg → QueueResp α → ElasticState α Cfg → Prop where
  /-- Enqueueing `a` initializes its lifetime configuration history with `[s.currentCfg]`. -/
  | enqueue (s : ElasticState α Cfg) (a : α) :
      ElasticOutOfOrderQueueStep bound s (.enqueue a) .ok
        { s with items := s.items ++ [⟨a, [s.currentCfg]⟩] }
  /-- Dequeueing from an empty elastic queue returns `.empty`. -/
  | dequeueEmpty (c : Cfg) :
      ElasticOutOfOrderQueueStep bound ⟨c, []⟩ .dequeue .empty ⟨c, []⟩
  /-- Dequeueing item `i` is legal when its rank error `i` is bounded by `bound` on its lifetime
  configuration history. -/
  | dequeueVal (s : ElasticState α Cfg) (i : ℕ) (hi : i < s.items.length)
      (hbound : i ≤ bound s.items[i].cfgHistory) :
      ElasticOutOfOrderQueueStep bound s .dequeue (.val s.items[i].val)
        { s with items := s.items.eraseIdx i }
  /-- Reconfiguring updates `currentCfg` and appends `c'` to every live item's history. -/
  | reconfigure (s : ElasticState α Cfg) (c' : Cfg) :
      ElasticOutOfOrderQueueStep bound s (.reconfigure c') .ok
        ⟨c', s.items.map fun it ↦ ⟨it.val, it.cfgHistory ++ [c']⟩⟩

/-- Elastic out-of-order stack sequential specification (`main.tex:265`) as a canonical `SeqSpec`.
-/
def elasticOutOfOrderStackSpec (P : Type*) {Obj : Type*} {α : Type u} {Cfg : Type v}
    (x : Obj) (initCfg : Cfg) (bound : List Cfg → ℕ) :
    SeqSpec P (fun _ : Obj ↦ ElasticStackOp α Cfg) (fun _ : Obj ↦ StackResp α) x :=
  seqSpecOfRel x (⟨initCfg, []⟩ : ElasticState α Cfg) (ElasticOutOfOrderStackStep bound)

/-- Elastic out-of-order queue sequential specification (`main.tex:265`) as a canonical `SeqSpec`.
-/
def elasticOutOfOrderQueueSpec (P : Type*) {Obj : Type*} {α : Type u} {Cfg : Type v}
    (x : Obj) (initCfg : Cfg) (bound : List Cfg → ℕ) :
    SeqSpec P (fun _ : Obj ↦ ElasticQueueOp α Cfg) (fun _ : Obj ↦ QueueResp α) x :=
  seqSpecOfRel x (⟨initCfg, []⟩ : ElasticState α Cfg) (ElasticOutOfOrderQueueStep bound)

/-- Embed a static stack operation into an elastic stack operation. -/
def liftStackOp {α : Type u} {Cfg : Type v} : StackOp α → ElasticStackOp α Cfg
  | .push a => .push a
  | .pop => .pop

/-- Embed a static queue operation into an elastic queue operation. -/
def liftQueueOp {α : Type u} {Cfg : Type v} : QueueOp α → ElasticQueueOp α Cfg
  | .enqueue a => .enqueue a
  | .dequeue => .dequeue

/-- Lift a static stack history into an elastic stack history (with no reconfigurations). -/
def liftStackHistory {P Obj : Type*} {α : Type u} {Cfg : Type v} :
    History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α) →
    History P (fun _ : Obj ↦ ElasticStackOp α Cfg) (fun _ : Obj ↦ StackResp α)
  | [] => []
  | .inv p x op :: rest => .inv p x (liftStackOp op) :: liftStackHistory rest
  | .resp p x res :: rest => .resp p x res :: liftStackHistory rest

/-- Lift a static queue history into an elastic queue history (with no reconfigurations). -/
def liftQueueHistory {P Obj : Type*} {α : Type u} {Cfg : Type v} :
    History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α) →
    History P (fun _ : Obj ↦ ElasticQueueOp α Cfg) (fun _ : Obj ↦ QueueResp α)
  | [] => []
  | .inv p x op :: rest => .inv p x (liftQueueOp op) :: liftQueueHistory rest
  | .resp p x res :: rest => .resp p x res :: liftQueueHistory rest

private theorem map_eraseIdx_eq {α β : Type*} (f : α → β) :
    ∀ (l : List α) (i : ℕ), (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by simp [List.eraseIdx_cons_succ, map_eraseIdx_eq f l i]

private theorem evalRel_elasticStack_of_static {P Obj : Type*} {α : Type u} {Cfg : Type v}
    {x : Obj} {bound : List Cfg → ℕ} {k : ℕ} {c : Cfg}
    (hbk : k ≤ bound [c]) :
    ∀ (s : ElasticState α Cfg)
      (H : History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α)),
      s.currentCfg = c →
      (∀ it ∈ s.items, it.cfgHistory = [c]) →
      evalRel x (KOutOfOrderStackStep k) (s.items.map ElasticItem.val) H →
      evalRel x (ElasticOutOfOrderStackStep bound) s (liftStackHistory H) := by
  intro s H hc hcfg hev
  match H with
  | [] => trivial
  | [.inv _ y _] => exact hev
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim hev
  | .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    obtain ⟨rfl, rfl, L', hp, hstep, hrest⟩ := hev
    generalize hL : s.items.map ElasticItem.val = L at hstep
    cases hstep with
    | push _ a =>
      refine ⟨rfl, rfl, { s with items := ⟨a, [s.currentCfg]⟩ :: s.items }, hp,
        .push s a, evalRel_elasticStack_of_static hbk _ rest hc ?_ ?_⟩
      · intro it hit
        rcases List.mem_cons.mp hit with rfl | hit'
        · simp [hc]
        · exact hcfg it hit'
      · simpa [hL] using hrest
    | popEmpty =>
      have hitems : s.items = [] := List.map_eq_nil_iff.mp hL
      have hs : s = ⟨c, []⟩ := by
        cases s; simp only at hc hitems; subst hc hitems; rfl
      rw [hs]
      exact ⟨rfl, rfl, ⟨c, []⟩, hp, .popEmpty c,
        evalRel_elasticStack_of_static hbk ⟨c, []⟩ rest rfl (by simp) hrest⟩
    | popVal _ i hi hbound =>
      have hi' : i < s.items.length := by simpa [← hL] using hi
      have hcfg_i : s.items[i].cfgHistory = [c] := hcfg _ (List.getElem_mem hi')
      have hres : L[i] = s.items[i].val := by subst hL; exact List.getElem_map ..
      rw [hres]
      refine ⟨rfl, rfl, { s with items := s.items.eraseIdx i }, hp,
        .popVal s i hi' (by rw [hcfg_i]; exact Nat.le_trans hbound hbk),
        evalRel_elasticStack_of_static hbk _ rest hc ?_ ?_⟩
      · intro it hit
        exact hcfg it (List.mem_of_mem_eraseIdx hit)
      · subst hL; rw [map_eraseIdx_eq]; exact hrest

/-- Every static `k`-out-of-order stack history embeds into the elastic out-of-order stack
specification when `k ≤ bound [initCfg]` (`main.tex:265, 289`). -/
theorem static_mem_elasticOutOfOrderStackSpec {P Obj : Type*} {α : Type u} {Cfg : Type v}
    (x : Obj) (initCfg : Cfg) (bound : List Cfg → ℕ) (k : ℕ) (hbk : k ≤ bound [initCfg])
    {H : History P (fun _ : Obj ↦ StackOp α) (fun _ : Obj ↦ StackResp α)}
    (hH : H ∈ (kOutOfOrderStackSpec P x k).allowed) :
    liftStackHistory (Cfg := Cfg) H ∈ (elasticOutOfOrderStackSpec P x initCfg bound).allowed :=
  evalRel_elasticStack_of_static hbk ⟨initCfg, []⟩ H rfl (by simp) hH

private theorem evalRel_elasticQueue_of_static {P Obj : Type*} {α : Type u} {Cfg : Type v}
    {x : Obj} {bound : List Cfg → ℕ} {k : ℕ} {c : Cfg}
    (hbk : k ≤ bound [c]) :
    ∀ (s : ElasticState α Cfg)
      (H : History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α)),
      s.currentCfg = c →
      (∀ it ∈ s.items, it.cfgHistory = [c]) →
      evalRel x (KOutOfOrderQueueStep k) (s.items.map ElasticItem.val) H →
      evalRel x (ElasticOutOfOrderQueueStep bound) s (liftQueueHistory H) := by
  intro s H hc hcfg hev
  match H with
  | [] => trivial
  | [.inv _ y _] => exact hev
  | [.resp _ _ _] | .inv _ _ _ :: .inv _ _ _ :: _ | .resp _ _ _ :: _ :: _ =>
    exact False.elim hev
  | .inv p₁ y₁ op :: .resp p₂ y₂ res :: rest =>
    obtain ⟨rfl, rfl, L', hp, hstep, hrest⟩ := hev
    generalize hL : s.items.map ElasticItem.val = L at hstep
    cases hstep with
    | enqueue _ a =>
      refine ⟨rfl, rfl, { s with items := s.items ++ [⟨a, [s.currentCfg]⟩] }, hp,
        .enqueue s a, evalRel_elasticQueue_of_static hbk _ rest hc ?_ ?_⟩
      · intro it hit
        rcases List.mem_append.mp hit with hit' | hit'
        · exact hcfg it hit'
        · rw [List.mem_singleton.mp hit']; simp [hc]
      · subst hL; simpa using hrest
    | dequeueEmpty =>
      have hitems : s.items = [] := List.map_eq_nil_iff.mp hL
      have hs : s = ⟨c, []⟩ := by
        cases s; simp only at hc hitems; subst hc hitems; rfl
      rw [hs]
      exact ⟨rfl, rfl, ⟨c, []⟩, hp, .dequeueEmpty c,
        evalRel_elasticQueue_of_static hbk ⟨c, []⟩ rest rfl (by simp) hrest⟩
    | dequeueVal _ i hi hbound =>
      have hi' : i < s.items.length := by simpa [← hL] using hi
      have hcfg_i : s.items[i].cfgHistory = [c] := hcfg _ (List.getElem_mem hi')
      have hres : L[i] = s.items[i].val := by subst hL; exact List.getElem_map ..
      rw [hres]
      refine ⟨rfl, rfl, { s with items := s.items.eraseIdx i }, hp,
        .dequeueVal s i hi' (by rw [hcfg_i]; exact Nat.le_trans hbound hbk),
        evalRel_elasticQueue_of_static hbk _ rest hc ?_ ?_⟩
      · intro it hit
        exact hcfg it (List.mem_of_mem_eraseIdx hit)
      · subst hL; rw [map_eraseIdx_eq]; exact hrest

/-- Every static `k`-out-of-order queue history embeds into the elastic out-of-order queue
specification when `k ≤ bound [initCfg]` (`main.tex:265, 289`). -/
theorem static_mem_elasticOutOfOrderQueueSpec {P Obj : Type*} {α : Type u} {Cfg : Type v}
    (x : Obj) (initCfg : Cfg) (bound : List Cfg → ℕ) (k : ℕ) (hbk : k ≤ bound [initCfg])
    {H : History P (fun _ : Obj ↦ QueueOp α) (fun _ : Obj ↦ QueueResp α)}
    (hH : H ∈ (kOutOfOrderQueueSpec P x k).allowed) :
    liftQueueHistory (Cfg := Cfg) H ∈ (elasticOutOfOrderQueueSpec P x initCfg bound).allowed :=
  evalRel_elasticQueue_of_static hbk ⟨initCfg, []⟩ H rfl (by simp) hH

/-! ### Bridge to `Cslib.Distributed.ConcurrentObjects.IsLinearizable` -/

/-- Any complete sequential history that is legal with respect to a `SeqSpec` family `spec` is
directly linearizable under `Cslib.Distributed.ConcurrentObjects.IsLinearizable`. -/
theorem isLinearizable_of_complete_sequential_legal {P Obj : Type*} {Op Resp : Obj → Type*}
    [DecidableEq P] [DecidableEq Obj]
    {spec : ∀ x, SeqSpec P Op Resp x} {S : History P Op Resp}
    (hseq : History.IsSequential S) (heven : S.length % 2 = 0)
    (hleg : History.IsLegal spec S) :
    IsLinearizable spec S := by
  obtain ⟨cs, hcs⟩ := History.exists_calls_of_isSequential_even hseq heven
  have hwf : History.WellFormed S := hcs ▸ History.wellFormed_flatMap_toEvents cs
  have hcomp : History.complete S = S :=
    History.complete_eq_self_of_isSequential_even hseq heven
  refine ⟨S, History.IsExtension.refl hwf, S, hseq, hleg, ?_, ?_⟩
  · rw [hcomp]
    exact History.Equivalent.refl S
  · intro _ _ _ _ hprec
    exact hprec

end Papers.arxiv_2403_13644

end
