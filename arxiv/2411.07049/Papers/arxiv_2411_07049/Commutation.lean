module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.Invariants

/-!
# Step Commutation and Conflict Relation for Eiger-PORT+

Defines the syntactic conflict relation `EPPConflict`, the view-oblivious event equivalence
`sameAction`, and the step Lamport timestamp `stepLamportTime` used in the Lipton-style reduction
proof of Lemma 1 (`lem:epp-reduction`, Section 4.4) of Ghasemirad et al., "Pushing the Limit:
Verified Performance-Optimal Causally-Consistent Database Transactions" (`arXiv:2411.07049`).

## Main definitions

* `eventClient?`, `eventKey?`, `isClientEvent`, `isServerEvent`: Classification of `EPPEvent`
  constructors by participating client and server key.
* `sameAction`: Equivalence of `EPPEvent` values modulo the abstract view parameter `u` (which is
  determined by the surrounding configuration).
* `EPPConflict`: Symmetric conflict relation between non-`skip` events. Two events conflict iff
  they are server events on the same key, client events of the same client, or a client and server
  event of the same client other than a concurrent `clRead` and `registerRead` of the same read
  transaction on distinct keys.
* `stepLamportTime`: Lamport clock value associated with an `EPP` transition step.

## Main results

* `epp_commute_of_not_conflict`: Adjacent non-conflicting `EPP` steps from a state satisfying
  `EPPInv` commute modulo `sameAction`, preserving the final global configuration.
-/

public section

namespace Papers.arxiv_2411_07049

universe uK uV uC

section EventClassification

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Client identifier associated with an `EPPEvent`, or `none` for `skip`. -/
def eventClient? : EPPEvent Key Val ClientID → Option ClientID
  | .skip => none
  | .clReadInvoke cl _ _ => some cl
  | .registerRead cl _ _ _ => some cl
  | .clRead cl _ _ _ _ _ _ => some cl
  | .clReadDone cl _ _ _ => some cl
  | .clWriteInvoke cl _ => some cl
  | .prepareWrite cl _ _ _ => some cl
  | .clWriteCommit cl _ _ _ _ _ => some cl
  | .commitWrite cl _ _ => some cl
  | .clWriteDone cl _ => some cl

/-- Server key associated with a server-side `EPPEvent`, or `none` for client/skip events. -/
def eventKey? : EPPEvent Key Val ClientID → Option Key
  | .registerRead _ _ k _ => some k
  | .prepareWrite _ _ k _ => some k
  | .commitWrite _ _ k => some k
  | _ => none

/-- Predicate identifying client-side `EPPEvent` constructors. -/
def isClientEvent : EPPEvent Key Val ClientID → Prop
  | .clReadInvoke _ _ _ => True
  | .clRead _ _ _ _ _ _ _ => True
  | .clReadDone _ _ _ _ => True
  | .clWriteInvoke _ _ => True
  | .clWriteCommit _ _ _ _ _ _ => True
  | .clWriteDone _ _ => True
  | _ => False

/-- Predicate identifying server-side `EPPEvent` constructors. -/
def isServerEvent : EPPEvent Key Val ClientID → Prop
  | .registerRead _ _ _ _ => True
  | .prepareWrite _ _ _ _ => True
  | .commitWrite _ _ _ => True
  | _ => False

/-- Predicate identifying `clWriteCommit` events. -/
def isWriteCommitEvent : EPPEvent Key Val ClientID → Prop
  | .clWriteCommit _ _ _ _ _ _ => True
  | _ => False

/-- Unique commit timestamp `(cts, some cl)` of a `clWriteCommit` event, or `none` otherwise. -/
def commitUT? : EPPEvent Key Val ClientID → Option (UniqueTS ClientID)
  | .clWriteCommit cl _ cts sn _ _ => some (txUniqueTS (.tn sn cl) cts)
  | _ => none

/-- Equivalence of `EPPEvent` values modulo the abstract view parameter `u` on `clReadInvoke`,
`clReadDone`, and `clWriteCommit`. -/
def sameAction : EPPEvent Key Val ClientID → EPPEvent Key Val ClientID → Prop
  | .skip, .skip => True
  | .clReadInvoke cl₁ ks₁ _, .clReadInvoke cl₂ ks₂ _ => cl₁ = cl₂ ∧ ks₁ = ks₂
  | .registerRead cl₁ sn₁ k₁ tw₁, .registerRead cl₂ sn₂ k₂ tw₂ =>
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ = k₂ ∧ tw₁ = tw₂
  | .clRead cl₁ sn₁ k₁ tw₁ v₁ ls₁ cs₁, .clRead cl₂ sn₂ k₂ tw₂ v₂ ls₂ cs₂ =>
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ = k₂ ∧ tw₁ = tw₂ ∧ v₁ = v₂ ∧ ls₁ = ls₂ ∧ cs₁ = cs₂
  | .clReadDone cl₁ sn₁ _ kv₁, .clReadDone cl₂ sn₂ _ kv₂ =>
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ kv₁ = kv₂
  | .clWriteInvoke cl₁ kv₁, .clWriteInvoke cl₂ kv₂ => cl₁ = cl₂ ∧ kv₁ = kv₂
  | .prepareWrite cl₁ sn₁ k₁ v₁, .prepareWrite cl₂ sn₂ k₂ v₂ =>
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ = k₂ ∧ v₁ = v₂
  | .clWriteCommit cl₁ kv₁ cts₁ sn₁ _ clk₁, .clWriteCommit cl₂ kv₂ cts₂ sn₂ _ clk₂ =>
      cl₁ = cl₂ ∧ kv₁ = kv₂ ∧ cts₁ = cts₂ ∧ sn₁ = sn₂ ∧ clk₁ = clk₂
  | .commitWrite cl₁ sn₁ k₁, .commitWrite cl₂ sn₂ k₂ =>
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ = k₂
  | .clWriteDone cl₁ sn₁, .clWriteDone cl₂ sn₂ => cl₁ = cl₂ ∧ sn₁ = sn₂
  | _, _ => False

/-- `sameAction` is reflexive. -/
theorem sameAction_refl (e : EPPEvent Key Val ClientID) : sameAction e e := by
  cases e <;> simp [sameAction]

/-- `sameAction` is symmetric. -/
theorem sameAction_symm {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    sameAction e₂ e₁ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction]

/-- `sameAction` is transitive. -/
theorem sameAction_trans {e₁ e₂ e₃ : EPPEvent Key Val ClientID}
    (h₁₂ : sameAction e₁ e₂) (h₂₃ : sameAction e₂ e₃) : sameAction e₁ e₃ := by
  cases e₁ <;> cases e₂ <;> cases e₃ <;> simp_all [sameAction]

/-- `sameAction` preserves `eventClient?`. -/
theorem sameAction_eventClient {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    eventClient? e₁ = eventClient? e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, eventClient?]

/-- `sameAction` preserves `eventKey?`. -/
theorem sameAction_eventKey {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    eventKey? e₁ = eventKey? e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, eventKey?]

/-- `sameAction` preserves `isClientEvent`. -/
theorem sameAction_isClientEvent {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    isClientEvent e₁ ↔ isClientEvent e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, isClientEvent]

/-- `sameAction` preserves `isServerEvent`. -/
theorem sameAction_isServerEvent {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    isServerEvent e₁ ↔ isServerEvent e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, isServerEvent]

/-- `sameAction` preserves `isWriteCommitEvent`. -/
theorem sameAction_isWriteCommitEvent {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    isWriteCommitEvent e₁ ↔ isWriteCommitEvent e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, isWriteCommitEvent]

/-- `sameAction` preserves `commitUT?`. -/
theorem sameAction_commitUT {e₁ e₂ : EPPEvent Key Val ClientID} (h : sameAction e₁ e₂) :
    commitUT? e₁ = commitUT? e₂ := by
  cases e₁ <;> cases e₂ <;> simp_all [sameAction, commitUT?]

/-- Non-conflicting same-transaction pair consisting of `clRead` and `registerRead` on distinct
keys of the same read transaction `(sn, cl)`. -/
def isReadParallel : EPPEvent Key Val ClientID → EPPEvent Key Val ClientID → Prop
  | .clRead cl₁ sn₁ k₁ _ _ _ _, .registerRead cl₂ sn₂ k₂ _ => cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ ≠ k₂
  | .registerRead cl₁ sn₁ k₁ _, .clRead cl₂ sn₂ k₂ _ _ _ _ => cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ ≠ k₂
  | _, _ => False

/-- `isReadParallel` is symmetric. -/
theorem isReadParallel_symm {e₁ e₂ : EPPEvent Key Val ClientID} (h : isReadParallel e₁ e₂) :
    isReadParallel e₂ e₁ := by
  cases e₁ <;> cases e₂ <;> simp_all [isReadParallel, ne_comm]

/-- `isReadParallel` respects `sameAction`. -/
theorem isReadParallel_congr {e₁ e₁' e₂ e₂' : EPPEvent Key Val ClientID}
    (h₁ : sameAction e₁ e₁') (h₂ : sameAction e₂ e₂') :
    isReadParallel e₁ e₂ ↔ isReadParallel e₁' e₂' := by
  have himp : ∀ {a a' b b' : EPPEvent Key Val ClientID},
      sameAction a a' → sameAction b b' → isReadParallel a b → isReadParallel a' b' := by
    intro a a' b b' ha hb hab
    cases a with
    | clRead _ _ _ _ _ _ _ =>
      cases b with
      | registerRead _ _ _ _ =>
        cases a' <;> cases b' <;> simp_all [sameAction, isReadParallel]
      | _ => exact hab.elim
    | registerRead _ _ _ _ =>
      cases b with
      | clRead _ _ _ _ _ _ _ =>
        cases a' <;> cases b' <;> simp_all [sameAction, isReadParallel]
      | _ => exact hab.elim
    | _ => exact hab.elim
  exact ⟨himp h₁ h₂, himp (sameAction_symm h₁) (sameAction_symm h₂)⟩

/-- Syntactic conflict relation between `EPP` events. Two events conflict iff:
1. both are server events on the same key, or
2. both are client events of the same client, or
3. one is a client event and one is a server event of the same client, excluding concurrent
   `clRead` and `registerRead` events of the same read transaction on distinct keys. -/
def EPPConflict (e₁ e₂ : EPPEvent Key Val ClientID) : Prop :=
  (∃ k, eventKey? e₁ = some k ∧ eventKey? e₂ = some k) ∨
  (isClientEvent e₁ ∧ isClientEvent e₂ ∧ eventClient? e₁ = eventClient? e₂) ∨
  (((isClientEvent e₁ ∧ isServerEvent e₂) ∨ (isServerEvent e₁ ∧ isClientEvent e₂)) ∧
    eventClient? e₁ = eventClient? e₂ ∧ ¬ isReadParallel e₁ e₂)

/-- `EPPConflict` is symmetric. -/
theorem eppConflict_symm {e₁ e₂ : EPPEvent Key Val ClientID} (h : EPPConflict e₁ e₂) :
    EPPConflict e₂ e₁ := by
  rcases h with ⟨k, hk₁, hk₂⟩ | ⟨hc₁, hc₂, hcl⟩ | ⟨hcs, hcl, hnp⟩
  · exact Or.inl ⟨k, hk₂, hk₁⟩
  · exact Or.inr (Or.inl ⟨hc₂, hc₁, hcl.symm⟩)
  · exact Or.inr (Or.inr ⟨hcs.symm.imp And.symm And.symm, hcl.symm, fun hp =>
      hnp (isReadParallel_symm hp)⟩)

/-- `EPPConflict` is invariant under `sameAction`. -/
theorem eppConflict_congr {e₁ e₁' e₂ e₂' : EPPEvent Key Val ClientID}
    (h₁ : sameAction e₁ e₁') (h₂ : sameAction e₂ e₂') :
    EPPConflict e₁ e₂ ↔ EPPConflict e₁' e₂' := by
  simp only [EPPConflict, sameAction_eventKey h₁, sameAction_eventKey h₂,
    sameAction_isClientEvent h₁, sameAction_isClientEvent h₂,
    sameAction_isServerEvent h₁, sameAction_isServerEvent h₂,
    sameAction_eventClient h₁, sameAction_eventClient h₂,
    isReadParallel_congr h₁ h₂]

/-- Lamport clock timestamp associated with a single `EPP` transition `s -[e]-> s'`. -/
def stepLamportTime (s : GlobalConf Key Val ClientID) (e : EPPEvent Key Val ClientID)
    (s' : GlobalConf Key Val ClientID) : ℕ :=
  match e with
  | .skip => 0
  | .clReadInvoke cl _ _ => (s.cls cl).clClock
  | .registerRead _ _ k _ => (s'.svrs k).svrClock
  | .clRead cl _ _ _ _ _ _ => (s'.cls cl).clClock
  | .clReadDone cl _ _ _ => (s'.cls cl).clClock
  | .clWriteInvoke cl _ => (s'.cls cl).clClock
  | .prepareWrite _ _ k _ => (s'.svrs k).svrClock
  | .clWriteCommit _ _ cts _ _ _ => cts
  | .commitWrite _ _ k => (s'.svrs k).svrClock
  | .clWriteDone cl _ => (s'.cls cl).clClock

/-- `stepLamportTime` on `clWriteCommit` equals its commit timestamp `cts`. -/
@[simp]
theorem stepLamportTime_clWriteCommit (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (kvMap : Key → Option Val) (cts sn : ℕ) (u : View Key) (clk : ℕ) :
    stepLamportTime s (.clWriteCommit cl kvMap cts sn u clk) s' = cts := by
  rfl

/-- `stepLamportTime` on `registerRead` equals the updated server clock. -/
@[simp]
theorem stepLamportTime_registerRead (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) :
    stepLamportTime s (.registerRead cl sn k tw) s' = (s'.svrs k).svrClock := by
  rfl

/-- `stepLamportTime` on `prepareWrite` equals the updated server clock. -/
@[simp]
theorem stepLamportTime_prepareWrite (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) (k : Key) (v : Val) :
    stepLamportTime s (.prepareWrite cl sn k v) s' = (s'.svrs k).svrClock := by
  rfl

/-- `stepLamportTime` on `commitWrite` equals the updated server clock. -/
@[simp]
theorem stepLamportTime_commitWrite (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) (k : Key) :
    stepLamportTime s (.commitWrite cl sn k) s' = (s'.svrs k).svrClock := by
  rfl

/-- `stepLamportTime` on `clReadInvoke`. -/
@[simp]
theorem stepLamportTime_clReadInvoke (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (keys : Finset Key) (u : View Key) :
    stepLamportTime s (.clReadInvoke cl keys u) s' = (s.cls cl).clClock := by
  rfl

/-- `stepLamportTime` on `clRead`. -/
@[simp]
theorem stepLamportTime_clRead (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) (v : Val) (ls cs : ℕ) :
    stepLamportTime s (.clRead cl sn k tw v ls cs) s' = (s'.cls cl).clClock := by
  rfl

/-- `stepLamportTime` on `clReadDone`. -/
@[simp]
theorem stepLamportTime_clReadDone (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) (u : View Key) (kvMap : Key → Option Val) :
    stepLamportTime s (.clReadDone cl sn u kvMap) s' = (s'.cls cl).clClock := by
  rfl

/-- `stepLamportTime` on `clWriteInvoke`. -/
@[simp]
theorem stepLamportTime_clWriteInvoke (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (kvMap : Key → Option Val) :
    stepLamportTime s (.clWriteInvoke cl kvMap) s' = (s'.cls cl).clClock := by
  rfl

/-- `stepLamportTime` on `clWriteDone`. -/
@[simp]
theorem stepLamportTime_clWriteDone (s s' : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn : ℕ) :
    stepLamportTime s (.clWriteDone cl sn) s' = (s'.cls cl).clClock := by
  rfl

/-- Characterization of `EPPConflict`. -/
theorem eppConflict_iff {e₁ e₂ : EPPEvent Key Val ClientID} :
    EPPConflict e₁ e₂ ↔
      (∃ k, eventKey? e₁ = some k ∧ eventKey? e₂ = some k) ∨
      (isClientEvent e₁ ∧ isClientEvent e₂ ∧ eventClient? e₁ = eventClient? e₂) ∨
      (((isClientEvent e₁ ∧ isServerEvent e₂) ∨ (isServerEvent e₁ ∧ isClientEvent e₂)) ∧
        eventClient? e₁ = eventClient? e₂ ∧ ¬ isReadParallel e₁ e₂) :=
  Iff.rfl

/-- `isReadParallel` on `(clRead, registerRead)`. -/
theorem isReadParallel_clRead_registerRead_iff {cl₁ cl₂ : ClientID} {sn₁ sn₂ : ℕ}
    {k₁ k₂ : Key} {tw₁ tw₂ : TxID ClientID} {v : Val} {ls cs : ℕ} :
    isReadParallel (.clRead cl₁ sn₁ k₁ tw₁ v ls cs) (.registerRead cl₂ sn₂ k₂ tw₂) ↔
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ ≠ k₂ :=
  Iff.rfl

/-- `isReadParallel` on `(registerRead, clRead)`. -/
theorem isReadParallel_registerRead_clRead_iff {cl₁ cl₂ : ClientID} {sn₁ sn₂ : ℕ}
    {k₁ k₂ : Key} {tw₁ tw₂ : TxID ClientID} {v : Val} {ls cs : ℕ} :
    isReadParallel (.registerRead cl₁ sn₁ k₁ tw₁) (.clRead cl₂ sn₂ k₂ tw₂ v ls cs) ↔
      cl₁ = cl₂ ∧ sn₁ = sn₂ ∧ k₁ ≠ k₂ :=
  Iff.rfl

/-- Client event implies `eventClient?` is `some`. -/
theorem exists_eventClient_of_isClientEvent {e : EPPEvent Key Val ClientID} (h : isClientEvent e) :
    ∃ cl, eventClient? e = some cl := by
  cases e <;> simp only [isClientEvent] at h
  all_goals exact ⟨_, rfl⟩

/-- `eventKey? e = some k` implies `isServerEvent e`. -/
theorem isServerEvent_of_eventKey_eq_some {e : EPPEvent Key Val ClientID} {k : Key}
    (h : eventKey? e = some k) : isServerEvent e := by
  cases e <;> simp [eventKey?, isServerEvent] at h ⊢

/-- A server event is never a `clWriteCommit` event. -/
theorem not_isWriteCommitEvent_of_isServerEvent {e : EPPEvent Key Val ClientID}
    (h : isServerEvent e) : ¬ isWriteCommitEvent e := by
  cases e <;> simp [isServerEvent, isWriteCommitEvent] at h ⊢

/-- `isWriteCommitEvent` holds iff the event is `clWriteCommit`. -/
theorem isWriteCommitEvent_iff {e : EPPEvent Key Val ClientID} :
    isWriteCommitEvent e ↔ ∃ cl kv cts sn u clk, e = .clWriteCommit cl kv cts sn u clk := by
  cases e <;> simp [isWriteCommitEvent]

/-- `isClientEvent` is false on `skip`. -/
@[simp]
theorem not_isClientEvent_skip : ¬ isClientEvent (EPPEvent.skip (Key := Key) (Val := Val)
    (ClientID := ClientID)) := by
  intro h; exact h

/-- `isClientEvent` is false on server events. -/
theorem not_isClientEvent_of_isServerEvent {e : EPPEvent Key Val ClientID} (h : isServerEvent e) :
    ¬ isClientEvent e := by
  cases e <;> simp [isServerEvent, isClientEvent] at h ⊢

/-- `eventClient?` of `clReadInvoke`, `clRead`, `clReadDone`, `clWriteInvoke`, `clWriteCommit`,
`clWriteDone`, `registerRead`, `prepareWrite`, `commitWrite`. -/
theorem eventClient_eq_some_iff {e : EPPEvent Key Val ClientID} {cl : ClientID} :
    eventClient? e = some cl ↔
      (∃ ks u, e = .clReadInvoke cl ks u) ∨ (∃ sn k tw, e = .registerRead cl sn k tw) ∨
      (∃ sn k tw v ls cs, e = .clRead cl sn k tw v ls cs) ∨
      (∃ sn u kv, e = .clReadDone cl sn u kv) ∨
      (∃ kv, e = .clWriteInvoke cl kv) ∨ (∃ sn k v, e = .prepareWrite cl sn k v) ∨
      (∃ kv cts sn u clk, e = .clWriteCommit cl kv cts sn u clk) ∨
      (∃ sn k, e = .commitWrite cl sn k) ∨ (∃ sn, e = .clWriteDone cl sn) := by
  cases e <;> simp [eventClient?]

/-- `eventKey?` equals `some k` iff `e` is a server event on key `k`. -/
theorem eventKey_eq_some_iff {e : EPPEvent Key Val ClientID} {k : Key} :
    eventKey? e = some k ↔
      (∃ cl sn tw, e = .registerRead cl sn k tw) ∨
      (∃ cl sn v, e = .prepareWrite cl sn k v) ∨
      (∃ cl sn, e = .commitWrite cl sn k) := by
  cases e <;> simp [eventKey?]

/-- `isServerEvent` characterization. -/
theorem isServerEvent_iff {e : EPPEvent Key Val ClientID} :
    isServerEvent e ↔
      (∃ cl sn k tw, e = .registerRead cl sn k tw) ∨
      (∃ cl sn k v, e = .prepareWrite cl sn k v) ∨
      (∃ cl sn k, e = .commitWrite cl sn k) := by
  cases e <;> simp [isServerEvent]

/-- `isClientEvent` characterization. -/
theorem isClientEvent_iff {e : EPPEvent Key Val ClientID} :
    isClientEvent e ↔
      (∃ cl ks u, e = .clReadInvoke cl ks u) ∨
      (∃ cl sn k tw v ls cs, e = .clRead cl sn k tw v ls cs) ∨
      (∃ cl sn u kv, e = .clReadDone cl sn u kv) ∨
      (∃ cl kv, e = .clWriteInvoke cl kv) ∨
      (∃ cl kv cts sn u clk, e = .clWriteCommit cl kv cts sn u clk) ∨
      (∃ cl sn, e = .clWriteDone cl sn) := by
  cases e <;> simp [isClientEvent]

/-- `sameAction` with a `clWriteCommit` preserves all non-view fields. -/
theorem exists_clWriteCommit_of_sameAction_left {cl : ClientID} {kv : Key → Option Val}
    {cts sn : ℕ} {u : View Key} {clk : ℕ} {e : EPPEvent Key Val ClientID}
    (h : sameAction (.clWriteCommit cl kv cts sn u clk) e) :
    ∃ u', e = .clWriteCommit cl kv cts sn u' clk := by
  cases e <;> simp only [sameAction] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, rfl⟩

/-- `sameAction` into a `clWriteCommit` preserves all non-view fields. -/
theorem exists_clWriteCommit_of_sameAction_right {cl : ClientID} {kv : Key → Option Val}
    {cts sn : ℕ} {u : View Key} {clk : ℕ} {e : EPPEvent Key Val ClientID}
    (h : sameAction e (.clWriteCommit cl kv cts sn u clk)) :
    ∃ u', e = .clWriteCommit cl kv cts sn u' clk :=
  exists_clWriteCommit_of_sameAction_left (sameAction_symm h)

end EventClassification

section CommutationHelpers

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

private theorem extendCtsOrder_comm [LinearOrder ClientID]
    {s₀ s₁ s₁' : GlobalConf Key Val ClientID}
    {sn₁ sn₂ : ℕ} {cl₁ cl₂ : ClientID} {cts₁ cts₂ : ℕ} {kv₁ kv₂ : Key → Option Val}
    (hcl_ne : cl₁ ≠ cl₂)
    (hfresh₁ : ∀ k, TxID.tn sn₁ cl₁ ∉ s₀.ctsOrder k)
    (hfresh₂ : ∀ k, TxID.tn sn₂ cl₂ ∉ s₀.ctsOrder k)
    (hw₁ : s₁.wtxnCts = Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁))
    (ho₁ : s₁.ctsOrder = extendCtsOrder s₀ (.tn sn₁ cl₁) cts₁ kv₁)
    (hw₂ : s₁'.wtxnCts = Function.update s₀.wtxnCts (.tn sn₂ cl₂) (some cts₂))
    (ho₂ : s₁'.ctsOrder = extendCtsOrder s₀ (.tn sn₂ cl₂) cts₂ kv₂) :
    extendCtsOrder s₁ (.tn sn₂ cl₂) cts₂ kv₂ = extendCtsOrder s₁' (.tn sn₁ cl₁) cts₁ kv₁ := by
  funext k
  have hne : TxID.tn sn₁ cl₁ ≠ TxID.tn sn₂ cl₂ := fun h => hcl_ne (TxID.tn.inj h).2
  have hut_ne : txUniqueTS (.tn sn₁ cl₁) cts₁ ≠ txUniqueTS (.tn sn₂ cl₂) cts₂ := by
    intro h
    have h' : cts₁ = cts₂ ∧ cl₁ = cl₂ := by simpa [txUniqueTS_tn] using h
    exact hcl_ne h'.2
  let w₁₂ := Function.update (Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁))
    (.tn sn₂ cl₂) (some cts₂)
  have hw₁₂_eq : Function.update s₁.wtxnCts (.tn sn₂ cl₂) (some cts₂) = w₁₂ := by rw [hw₁]
  have hw₂₁_eq : Function.update s₁'.wtxnCts (.tn sn₁ cl₁) (some cts₁) = w₁₂ := by
    rw [hw₂, Function.update_comm hne.symm]
  have hut₁_w₁ : uniqueTSOf (Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁))
      (.tn sn₁ cl₁) = txUniqueTS (.tn sn₁ cl₁) cts₁ :=
    uniqueTSOf_tn_of_some (Function.update_self _ _ _)
  have hut₂_w₂ : uniqueTSOf (Function.update s₀.wtxnCts (.tn sn₂ cl₂) (some cts₂))
      (.tn sn₂ cl₂) = txUniqueTS (.tn sn₂ cl₂) cts₂ :=
    uniqueTSOf_tn_of_some (Function.update_self _ _ _)
  have hut₁_w₁₂ : uniqueTSOf w₁₂ (.tn sn₁ cl₁) = txUniqueTS (.tn sn₁ cl₁) cts₁ := by
    apply uniqueTSOf_tn_of_some
    dsimp only [w₁₂]
    rw [Function.update_of_ne hne, Function.update_self]
  have hut₂_w₁₂ : uniqueTSOf w₁₂ (.tn sn₂ cl₂) = txUniqueTS (.tn sn₂ cl₂) cts₂ :=
    uniqueTSOf_tn_of_some (Function.update_self _ _ _)
  have hcongr₁ : ∀ x ∈ s₀.ctsOrder k,
      uniqueTSOf (Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁)) x = uniqueTSOf w₁₂ x := by
    intro x hx
    have hx₂ : x ≠ .tn sn₂ cl₂ := fun h => hfresh₂ k (h ▸ hx)
    cases x with
    | t0 => simp [uniqueTSOf_t0]
    | tn sn cl =>
      have hw_eq : w₁₂ (.tn sn cl) =
          Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁) (.tn sn cl) :=
        Function.update_of_ne hx₂ _ _
      cases hc : Function.update s₀.wtxnCts (.tn sn₁ cl₁) (some cts₁) (.tn sn cl) with
      | none => rw [uniqueTSOf_tn_of_none hc, uniqueTSOf_tn_of_none (hw_eq.trans hc)]
      | some c => rw [uniqueTSOf_tn_of_some hc, uniqueTSOf_tn_of_some (hw_eq.trans hc)]
  have hcongr₂ : ∀ x ∈ s₀.ctsOrder k,
      uniqueTSOf (Function.update s₀.wtxnCts (.tn sn₂ cl₂) (some cts₂)) x = uniqueTSOf w₁₂ x := by
    intro x hx
    have hx₁ : x ≠ .tn sn₁ cl₁ := fun h => hfresh₁ k (h ▸ hx)
    cases x with
    | t0 => simp [uniqueTSOf_t0]
    | tn sn cl =>
      have hw_eq : w₁₂ (.tn sn cl) =
          Function.update s₀.wtxnCts (.tn sn₂ cl₂) (some cts₂) (.tn sn cl) := by
        dsimp only [w₁₂]
        rw [Function.update_comm hne, Function.update_of_ne hx₁]
      cases hc : Function.update s₀.wtxnCts (.tn sn₂ cl₂) (some cts₂) (.tn sn cl) with
      | none => rw [uniqueTSOf_tn_of_none hc, uniqueTSOf_tn_of_none (hw_eq.trans hc)]
      | some c => rw [uniqueTSOf_tn_of_some hc, uniqueTSOf_tn_of_some (hw_eq.trans hc)]
  simp only [extendCtsOrder_apply, ho₁, ho₂, hw₁₂_eq, hw₂₁_eq]
  split_ifs with h₂ h₁ h₁
  · rw [insertByUT_congr (hut₁_w₁.trans hut₁_w₁₂.symm) hcongr₁,
      insertByUT_congr (hut₂_w₂.trans hut₂_w₁₂.symm) hcongr₂]
    exact insertByUT_comm (by rw [hut₂_w₁₂, hut₁_w₁₂]; exact hut_ne.symm) _
  · exact (insertByUT_congr (hut₂_w₂.trans hut₂_w₁₂.symm) hcongr₂).symm
  · exact insertByUT_congr (hut₁_w₁.trans hut₁_w₁₂.symm) hcongr₁
  · rfl

/-- Two server maps agree on every observation visible to client `cl`. -/
private structure ServerAgreesForClient (cl : ClientID)
    (svrs₁ svrs₂ : Key → ServerConf Val ClientID) : Prop where
  reg_iff : ∀ k sn, (svrs₁ k).svrState (.tn sn cl) = .reg ↔ (svrs₂ k).svrState (.tn sn cl) = .reg
  read_iff : ∀ k sn tw c l cc v ls cs,
    (∃ rm, (svrs₁ k).svrState tw = .commit c l cc v rm ∧ rm (.tn sn cl) = some (ls, cs)) ↔
    (∃ rm, (svrs₂ k).svrState tw = .commit c l cc v rm ∧ rm (.tn sn cl) = some (ls, cs))
  prep_iff : ∀ k sn p q v,
    (svrs₁ k).svrState (.tn sn cl) = .prep p q v ↔ (svrs₂ k).svrState (.tn sn cl) = .prep p q v
  commit_iff : ∀ k sn c l cc v,
    (∃ rm, (svrs₁ k).svrState (.tn sn cl) = .commit c l cc v rm) ↔
    (∃ rm, (svrs₂ k).svrState (.tn sn cl) = .commit c l cc v rm)

private theorem serverAgrees_refl (cl : ClientID) (svrs : Key → ServerConf Val ClientID) :
    ServerAgreesForClient cl svrs svrs :=
  ⟨fun _ _ => Iff.rfl, fun _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ => Iff.rfl⟩

private theorem serverAgrees_symm {cl : ClientID}
    {svrs₁ svrs₂ : Key → ServerConf Val ClientID}
    (h : ServerAgreesForClient cl svrs₁ svrs₂) : ServerAgreesForClient cl svrs₂ svrs₁ :=
  ⟨fun k sn => (h.reg_iff k sn).symm,
    fun k sn tw c l cc v ls cs => (h.read_iff k sn tw c l cc v ls cs).symm,
    fun k sn p q v => (h.prep_iff k sn p q v).symm,
    fun k sn c l cc v => (h.commit_iff k sn c l cc v).symm⟩

private theorem server_step_agrees_other_client [Fintype Key] [Nonempty Key]
    [LinearOrder ClientID] {s s' : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID}
    (hserv : isServerEvent e) (hcl₂ : eventClient? e = some cl₂) (hne : cl₁ ≠ cl₂)
    (htr : eppTr s e s') : ServerAgreesForClient cl₁ s.svrs s'.svrs := by
  cases e with
  | registerRead cl sn k tw =>
    simp only [eventClient?, Option.some.injEq] at hcl₂
    subst hcl₂
    obtain ⟨clk, keys, kvMap, cts, lc, cc, v, rm, _, _, _, htr_nover, htw_comm, _, _,
      _, hsvrs, _, _, _⟩ := (eppTr_registerRead_iff).mp htr
    have htr_ne : ∀ sn', TxID.tn sn' cl₁ ≠ TxID.tn sn cl := fun sn' heq =>
      hne (TxID.tn.inj heq).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k' sn'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]
        dsimp only
        rw [Function.update_of_ne (htr_ne sn')]
        by_cases htw : TxID.tn sn' cl₁ = tw
        · rw [htw, Function.update_self, htw_comm]; simp
        · rw [Function.update_of_ne htw]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' tw' c l cc' v' ls cs
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]
        dsimp only
        by_cases htr' : tw' = TxID.tn sn cl
        · subst htr'
          rw [Function.update_self, htr_nover]
          simp
        · rw [Function.update_of_ne htr']
          by_cases htw' : tw' = tw
          · subst htw'
            rw [Function.update_self, htw_comm]
            constructor
            · rintro ⟨rm₁, hEq, hrm₁⟩
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hEq
              refine ⟨_, rfl, ?_⟩
              rw [Function.update_of_ne (htr_ne sn')]
              exact hrm₁
            · rintro ⟨rm₁, hEq, hrm₁⟩
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hEq
              rw [Function.update_of_ne (htr_ne sn')] at hrm₁
              exact ⟨rm, rfl, hrm₁⟩
          · rw [Function.update_of_ne htw']
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' p q v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]
        dsimp only
        rw [Function.update_of_ne (htr_ne sn')]
        by_cases htw : TxID.tn sn' cl₁ = tw
        · rw [htw, Function.update_self, htw_comm]; simp
        · rw [Function.update_of_ne htw]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' c l cc' v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]
        dsimp only
        rw [Function.update_of_ne (htr_ne sn')]
        by_cases htw : TxID.tn sn' cl₁ = tw
        · rw [htw, Function.update_self, htw_comm]
          constructor
          · rintro ⟨rm₁, hEq⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hEq
            exact ⟨_, rfl⟩
          · rintro ⟨rm₁, hEq⟩
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := VerState.commit.inj hEq
            exact ⟨rm, rfl⟩
        · rw [Function.update_of_ne htw]
      · rw [hsvrs.of_ne k' hk']
  | prepareWrite cl sn k v =>
    simp only [eventClient?, Option.some.injEq] at hcl₂
    subst hcl₂
    obtain ⟨kvMap, _, _, _, hno, _, hsvrs, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
    have htw_ne : ∀ sn', TxID.tn sn' cl₁ ≠ TxID.tn sn cl := fun sn' heq =>
      hne (TxID.tn.inj heq).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k' sn'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' tw' c l cc' v' ls cs
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only
        by_cases htw' : tw' = TxID.tn sn cl
        · subst htw'; rw [Function.update_self, hno]; simp
        · rw [Function.update_of_ne htw']
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' p q v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' c l cc' v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
  | commitWrite cl sn k =>
    simp only [eventClient?, Option.some.injEq] at hcl₂
    subst hcl₂
    obtain ⟨cts, kvMap, pendTs, prepTs, v, lst', _, _, _, hprep, _, _, hsvrs, _, _, _⟩ :=
      (eppTr_commitWrite_iff).mp htr
    have htw_ne : ∀ sn', TxID.tn sn' cl₁ ≠ TxID.tn sn cl := fun sn' heq =>
      hne (TxID.tn.inj heq).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k' sn'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' tw' c l cc' v' ls cs
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only
        by_cases htw' : tw' = TxID.tn sn cl
        · subst htw'
          rw [Function.update_self, hprep]
          simp only [reduceCtorEq, false_and, exists_false, false_iff, not_exists, not_and]
          intro rm hEq
          obtain ⟨_, _, _, _, rfl⟩ := VerState.commit.inj hEq
          simp
        · rw [Function.update_of_ne htw']
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' p q v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
    · intro k' sn' c l cc' v'
      rcases Classical.em (k' = k) with rfl | hk'
      · rw [hsvrs.at_key]; dsimp only; rw [Function.update_of_ne (htw_ne sn')]
      · rw [hsvrs.of_ne k' hk']
  | _ => exact hserv.elim

/-- Replay any client event `e` of client `cl` from an alternate state `t₀` that agrees with `s₀`
on `cls cl` and satisfies `ServerAgreesForClient cl s₀.svrs t₀.svrs`. -/
private theorem client_step_replay [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ t₀ : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID} {cl : ClientID}
    (hcl_ev : isClientEvent e) (hcl : eventClient? e = some cl)
    (htr : eppTr s₀ e s₁)
    (hcls_eq : t₀.cls cl = s₀.cls cl)
    (hsvrs_ag : ServerAgreesForClient cl s₀.svrs t₀.svrs) :
    ∃ e' t₁, sameAction e e' ∧ eppTr t₀ e' t₁ ∧
      t₁.cls = Function.update t₀.cls cl (s₁.cls cl) ∧
      t₁.svrs = t₀.svrs ∧
      (match e with
       | .clReadDone cl' sn' _ _ =>
           t₁.rtxnRts = Function.update t₀.rtxnRts (.tn sn' cl') (some (s₀.cls cl').gst) ∧
           t₁.wtxnCts = t₀.wtxnCts ∧ t₁.ctsOrder = t₀.ctsOrder
       | .clWriteCommit cl' kv' cts' sn' _ _ =>
           t₁.rtxnRts = t₀.rtxnRts ∧
           t₁.wtxnCts = Function.update t₀.wtxnCts (.tn sn' cl') (some cts') ∧
           t₁.ctsOrder = extendCtsOrder t₀ (.tn sn' cl') cts' kv'
       | _ =>
           t₁.rtxnRts = t₀.rtxnRts ∧ t₁.wtxnCts = t₀.wtxnCts ∧ t₁.ctsOrder = t₀.ctsOrder) := by
  cases e with
  | clReadInvoke cl' keys u =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨hidle, hne, hcls₁, _, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with
        cls := Function.update t₀.cls cl' (s₁.cls cl') }
    refine ⟨.clReadInvoke cl' keys (viewsOf t₁ cl'), t₁, ⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clReadInvoke_iff]
    refine ⟨hcls_eq ▸ hidle, hne, ?_, rfl, rfl, rfl, rfl, rfl⟩
    dsimp only [t₁]
    rw [hcls₁, Function.update_self, hcls_eq]
  | clRead cl' sn k tw v ls cs =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨clk, keys, kvMap, kvMap', lstMap', cts, lc, cc, rm, hcl_st, hk_in, hkv_none, hsn,
      hreg, htw_comm, hrm, hkv_upd, hlst_upd, hcls₁, _, _, _, _⟩ := (eppTr_clRead_iff).mp htr
    obtain ⟨rm', htw_comm', hrm'⟩ :=
      (hsvrs_ag.read_iff k sn tw cts lc cc v ls cs).mp ⟨rm, htw_comm, hrm⟩
    have hreg' : (t₀.svrs k).svrState (.tn sn cl') = .reg := (hsvrs_ag.reg_iff k sn).mp hreg
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with cls := Function.update t₀.cls cl' (s₁.cls cl') }
    refine ⟨.clRead cl' sn k tw v ls cs, t₁, sameAction_refl _, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clRead_iff]
    refine ⟨clk, keys, kvMap, kvMap', lstMap', cts, lc, cc, rm', hcls_eq ▸ hcl_st, hk_in,
      hkv_none, hcls_eq ▸ hsn, hreg', htw_comm', hrm', hkv_upd, hcls_eq ▸ hlst_upd, ?_,
      rfl, rfl, rfl, rfl⟩
    dsimp only [t₁]
    rw [hcls₁, Function.update_self, hcls_eq]
  | clReadDone cl' sn u kvMap =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨clk, keys, hcl_st, hdom, hsn, _, hcls₁, _, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with
        cls := Function.update t₀.cls cl' (s₁.cls cl')
        rtxnRts := Function.update t₀.rtxnRts (.tn sn cl') (some (s₀.cls cl').gst) }
    refine ⟨.clReadDone cl' sn (viewsOf t₀ cl') kvMap, t₁, ⟨rfl, rfl, rfl⟩, ?_,
      rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clReadDone_iff]
    refine ⟨clk, keys, hcls_eq ▸ hcl_st, hdom, hcls_eq ▸ hsn, rfl, ?_, rfl, ?_, rfl, rfl⟩
    · dsimp only [t₁]; rw [hcls₁, Function.update_self, hcls_eq]
    · dsimp only [t₁]; rw [hcls_eq]
  | clWriteInvoke cl' kvMap =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨hidle, hne, hcls₁, _, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with cls := Function.update t₀.cls cl' (s₁.cls cl') }
    refine ⟨.clWriteInvoke cl' kvMap, t₁, ⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clWriteInvoke_iff]
    refine ⟨hcls_eq ▸ hidle, hne, ?_, rfl, rfl, rfl, rfl⟩
    dsimp only [t₁]
    rw [hcls₁, Function.update_self, hcls_eq]
  | clWriteCommit cl' kvMap cts sn u clk =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨hcl_st, hdom_ne, hall_prep, hex_cts, hle_cts, hsn, _, hclk, hcls₁, _, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with
        cls := Function.update t₀.cls cl' (s₁.cls cl')
        wtxnCts := Function.update t₀.wtxnCts (.tn sn cl') (some cts)
        ctsOrder := extendCtsOrder t₀ (.tn sn cl') cts kvMap }
    refine ⟨.clWriteCommit cl' kvMap cts sn (viewsOf t₀ cl') clk, t₁,
      ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clWriteCommit_iff, isClWriteCommit_iff]
    refine ⟨hcls_eq ▸ hcl_st, hdom_ne, ?_, ?_, ?_, hcls_eq ▸ hsn, rfl, hclk, ?_,
      rfl, rfl, rfl, rfl⟩
    · intro k hk
      obtain ⟨p, q, v, hp⟩ := verState_isPrepared_iff.mp (hall_prep k hk)
      exact verState_isPrepared_iff.mpr ⟨p, q, v, (hsvrs_ag.prep_iff k sn p q v).mp hp⟩
    · obtain ⟨k, hk, hpt⟩ := hex_cts
      obtain ⟨p, v, hp⟩ := verState_prepTs_eq_some_iff.mp hpt
      exact ⟨k, hk, verState_prepTs_eq_some_iff.mpr ⟨p, v, (hsvrs_ag.prep_iff k sn p cts v).mp hp⟩⟩
    · intro k q hk hpt
      obtain ⟨p, v, hp⟩ := verState_prepTs_eq_some_iff.mp hpt
      exact hle_cts k q hk
        (verState_prepTs_eq_some_iff.mpr ⟨p, v, (hsvrs_ag.prep_iff k sn p q v).mpr hp⟩)
    · dsimp only [t₁]; rw [hcls₁, Function.update_self, hcls_eq]
  | clWriteDone cl' sn =>
    simp only [eventClient?, Option.some.injEq] at hcl
    subst hcl
    obtain ⟨cts, kvMap, hcl_st, hsn, hall_comm, hcls₁, _, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
    have hcomm_match : ∀ k, (kvMap k).isSome →
        ∃ c l cc v rm₁ rm₂,
          (s₀.svrs k).svrState (.tn sn cl') = .commit c l cc v rm₁ ∧
          (t₀.svrs k).svrState (.tn sn cl') = .commit c l cc v rm₂ := by
      intro k hk
      obtain ⟨c, l, cc, v, rm₁, hst₁⟩ := verState_isCommitted_iff.mp (hall_comm k hk)
      obtain ⟨rm₂, hst₂⟩ := (hsvrs_ag.commit_iff k sn c l cc v).mp ⟨rm₁, hst₁⟩
      exact ⟨c, l, cc, v, rm₁, rm₂, hst₁, hst₂⟩
    let t₁ : GlobalConf Key Val ClientID :=
      { t₀ with cls := Function.update t₀.cls cl' (s₁.cls cl') }
    refine ⟨.clWriteDone cl' sn, t₁, ⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
    rw [eppTr_clWriteDone_iff]
    refine ⟨cts, kvMap, hcls_eq ▸ hcl_st, hcls_eq ▸ hsn, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro k hk
      obtain ⟨c, l, cc, v, _, rm₂, _, hst₂⟩ := hcomm_match k hk
      rw [hst₂]; exact verState_isCommitted_commit _ _ _ _ _
    · dsimp only [t₁]
      rw [hcls₁, Function.update_self]
      congr 1
      dsimp only
      simp only [ClientConf.mk.injEq, true_and]
      refine ⟨?_, congrArg ClientConf.gst hcls_eq.symm, ?_⟩
      · congr 1
        congr 1
        · exact congrArg ClientConf.clClock hcls_eq.symm
        · congr 1
          funext k
          cases hkv : kvMap k with
          | none => rfl
          | some v =>
            obtain ⟨c, l, cc, v', rm₁, rm₂, hst₁, hst₂⟩ := hcomm_match k (by simp [hkv])
            simp [hst₁, hst₂]
      · funext k
        cases hkv : kvMap k with
        | none => simp [hcls_eq]
        | some v =>
          obtain ⟨c, l, cc, v', rm₁, rm₂, hst₁, hst₂⟩ := hcomm_match k (by simp [hkv])
          simp [hst₁, hst₂]
  | _ => exact hcl_ev.elim

/-- Replay any server event `e` on `(cl, k)` from an alternate state `t₀` that agrees with `s₀`
on `svrs k` and on `cls cl`. -/
private theorem server_step_replay [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ t₀ : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID}
    {cl : ClientID} {k : Key}
    (hserv : isServerEvent e) (hcl : eventClient? e = some cl) (hk : eventKey? e = some k)
    (htr : eppTr s₀ e s₁)
    (hcls_eq : t₀.cls cl = s₀.cls cl)
    (hsvrs_eq : t₀.svrs k = s₀.svrs k) :
    ∃ t₁, eppTr t₀ e t₁ ∧
      t₁.cls = t₀.cls ∧
      IsFnUpdate t₀.svrs t₁.svrs k (s₁.svrs k) ∧
      t₁.rtxnRts = t₀.rtxnRts ∧
      t₁.wtxnCts = t₀.wtxnCts ∧
      t₁.ctsOrder = t₀.ctsOrder := by
  classical
  let svrs₁ : Key → ServerConf Val ClientID := Function.update t₀.svrs k (s₁.svrs k)
  let t₁ : GlobalConf Key Val ClientID := { t₀ with svrs := svrs₁ }
  have hupd : IsFnUpdate t₀.svrs t₁.svrs k (s₁.svrs k) :=
    ⟨Function.update_self _ _ _, fun k' hk' => Function.update_of_ne hk' _ _⟩
  refine ⟨t₁, ?_, rfl, hupd, rfl, rfl, rfl⟩
  cases e with
  | registerRead cl' sn k' tw =>
    simp only [eventClient?, Option.some.injEq] at hcl
    simp only [eventKey?, Option.some.injEq] at hk
    subst hcl; subst hk
    obtain ⟨clk, keys, kvMap, cts, lc, cc, v, rm, hcl_st, hk_in, hsn, hno, hcomm, hvis, hmax,
      _, hsvrs₁, _, _, _⟩ := (eppTr_registerRead_iff).mp htr
    rw [eppTr_registerRead_iff]
    refine ⟨clk, keys, kvMap, cts, lc, cc, v, rm, hcls_eq ▸ hcl_st, hk_in, hcls_eq ▸ hsn,
      hsvrs_eq ▸ hno, hsvrs_eq ▸ hcomm, hcls_eq ▸ hvis, fun tw' c' l' cc' v' rm' hst' hv' =>
      hmax tw' c' l' cc' v' rm' (hsvrs_eq ▸ hst') (hcls_eq ▸ hv'), rfl, ?_, rfl, rfl, rfl⟩
    rw [hsvrs_eq, ← hsvrs₁.at_key]
    exact hupd
  | prepareWrite cl' sn k' v =>
    simp only [eventClient?, Option.some.injEq] at hcl
    simp only [eventKey?, Option.some.injEq] at hk
    subst hcl; subst hk
    obtain ⟨kvMap, hcl_st, hkv, hsn, hno, _, hsvrs₁, _, _, _⟩ := (eppTr_prepareWrite_iff).mp htr
    rw [eppTr_prepareWrite_iff]
    refine ⟨kvMap, hcls_eq ▸ hcl_st, hkv, hcls_eq ▸ hsn, hsvrs_eq ▸ hno, rfl, ?_, rfl, rfl, rfl⟩
    rw [hsvrs_eq, hcls_eq, ← hsvrs₁.at_key]
    exact hupd
  | commitWrite cl' sn k' =>
    simp only [eventClient?, Option.some.injEq] at hcl
    simp only [eventKey?, Option.some.injEq] at hk
    subst hcl; subst hk
    obtain ⟨cts, kvMap, pendTs, prepTs, v, lst', hcl_st, hkv, hsn, hprep, hlst,
      _, hsvrs₁, _, _, _⟩ := (eppTr_commitWrite_iff).mp htr
    rw [eppTr_commitWrite_iff]
    refine ⟨cts, kvMap, pendTs, prepTs, v, lst', hcls_eq ▸ hcl_st, hkv, hcls_eq ▸ hsn,
      hsvrs_eq ▸ hprep, by rw [hsvrs_eq, hcls_eq]; exact hlst, rfl, ?_, rfl, rfl, rfl⟩
    rw [hsvrs_eq, hcls_eq, ← hsvrs₁.at_key]
    exact hupd
  | _ => exact hserv.elim

/-- Replay `registerRead` when `cls cl` has the same `clSn`, `gst`, and `rtxnInProg clk keys _`,
allowing `kvMap`, `clClock`, and `lstMap` to differ (used for `isReadParallel`). -/
private theorem registerRead_replay_rtxn [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ t₀ : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k : Key} {tw : TxID ClientID}
    {clk : ℕ} {keys : Finset Key} {kvMap₁ kvMap₂ : Key → Option Val}
    (htr : eppTr s₀ (.registerRead cl sn k tw) s₁)
    (hs_st : (s₀.cls cl).clState = .rtxnInProg clk keys kvMap₁)
    (ht_st : (t₀.cls cl).clState = .rtxnInProg clk keys kvMap₂)
    (hsn_eq : (t₀.cls cl).clSn = (s₀.cls cl).clSn)
    (hgst_eq : (t₀.cls cl).gst = (s₀.cls cl).gst)
    (hsvrs_eq : t₀.svrs k = s₀.svrs k) :
    ∃ t₁, eppTr t₀ (.registerRead cl sn k tw) t₁ ∧
      t₁.cls = t₀.cls ∧
      IsFnUpdate t₀.svrs t₁.svrs k (s₁.svrs k) ∧
      t₁.rtxnRts = t₀.rtxnRts ∧
      t₁.wtxnCts = t₀.wtxnCts ∧
      t₁.ctsOrder = t₀.ctsOrder := by
  classical
  obtain ⟨clk', keys', kvMap', cts, lc, cc, v, rm, hcl_st, hk_in, hsn, hno, hcomm, hvis, hmax,
    _, hsvrs₁, _, _, _⟩ := (eppTr_registerRead_iff).mp htr
  rw [hs_st] at hcl_st
  obtain ⟨rfl, rfl, rfl⟩ := TxnState.rtxnInProg.inj hcl_st
  let svrs₁ : Key → ServerConf Val ClientID := Function.update t₀.svrs k (s₁.svrs k)
  let t₁ : GlobalConf Key Val ClientID := { t₀ with svrs := svrs₁ }
  have hupd : IsFnUpdate t₀.svrs t₁.svrs k (s₁.svrs k) :=
    ⟨Function.update_self _ _ _, fun k' hk' => Function.update_of_ne hk' _ _⟩
  refine ⟨t₁, ?_, rfl, hupd, rfl, rfl, rfl⟩
  rw [eppTr_registerRead_iff]
  refine ⟨clk, keys, kvMap₂, cts, lc, cc, v, rm, ht_st, hk_in, hsn_eq ▸ hsn,
    hsvrs_eq ▸ hno, hsvrs_eq ▸ hcomm, hgst_eq ▸ hvis, fun tw' c' l' cc' v' rm' hst' hv' =>
    hmax tw' c' l' cc' v' rm' (hsvrs_eq ▸ hst') (hgst_eq ▸ hv'), rfl, ?_, rfl, rfl, rfl⟩
  rw [hsvrs_eq, ← hsvrs₁.at_key]
  exact hupd

private theorem client_step_unchanged_other_client [Fintype Key] [Nonempty Key]
    [LinearOrder ClientID] {s₀ s₁ : GlobalConf Key Val ClientID}
    {e : EPPEvent Key Val ClientID} {cl cl' : ClientID}
    (hcl_ev : isClientEvent e) (hcl : eventClient? e = some cl) (hne : cl' ≠ cl)
    (htr : eppTr s₀ e s₁) : s₁.cls cl' = s₀.cls cl' ∧ s₁.svrs = s₀.svrs := by
  cases e with
  | clReadInvoke c _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, hcls, hsvrs, _, _, _, _⟩ := (eppTr_clReadInvoke_iff).mp htr
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | clRead c _ _ _ _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
      (eppTr_clRead_iff).mp htr
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | clReadDone c _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | clWriteInvoke c _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteInvoke_iff).mp htr
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | clWriteCommit c _ _ _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, _, _, hcls, hsvrs, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | clWriteDone c _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, hcls, hsvrs, _, _, _⟩ := (eppTr_clWriteDone_iff).mp htr
    exact ⟨by rw [hcls, Function.update_of_ne hne], hsvrs⟩
  | _ => exact hcl_ev.elim

private theorem server_step_unchanged [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID} {k : Key}
    (hserv : isServerEvent e) (hk : eventKey? e = some k) (htr : eppTr s₀ e s₁) :
    s₁.cls = s₀.cls ∧ (∀ k', k' ≠ k → s₁.svrs k' = s₀.svrs k') ∧
      s₁.rtxnRts = s₀.rtxnRts ∧ s₁.wtxnCts = s₀.wtxnCts ∧ s₁.ctsOrder = s₀.ctsOrder := by
  cases e with
  | registerRead _ _ k' _ =>
    simp only [eventKey?, Option.some.injEq] at hk; subst hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
      (eppTr_registerRead_iff).mp htr
    exact ⟨hcls, hsvrs.of_ne, hrts, hwcts, hord⟩
  | prepareWrite _ _ k' _ =>
    simp only [eventKey?, Option.some.injEq] at hk; subst hk
    obtain ⟨_, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_prepareWrite_iff).mp htr
    exact ⟨hcls, hsvrs.of_ne, hrts, hwcts, hord⟩
  | commitWrite _ _ k' =>
    simp only [eventKey?, Option.some.injEq] at hk; subst hk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
      (eppTr_commitWrite_iff).mp htr
    exact ⟨hcls, hsvrs.of_ne, hrts, hwcts, hord⟩
  | _ => exact hserv.elim

private theorem client_step_fields [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID} {cl : ClientID}
    (hcl_ev : isClientEvent e) (hcl : eventClient? e = some cl) (htr : eppTr s₀ e s₁) :
    s₁.cls = Function.update s₀.cls cl (s₁.cls cl) ∧
    s₁.svrs = s₀.svrs ∧
    (match e with
     | .clReadDone cl' sn' _ _ =>
         s₁.rtxnRts = Function.update s₀.rtxnRts (.tn sn' cl') (some (s₀.cls cl').gst) ∧
         s₁.wtxnCts = s₀.wtxnCts ∧ s₁.ctsOrder = s₀.ctsOrder
     | .clWriteCommit cl' kv' cts' sn' _ _ =>
         s₁.rtxnRts = s₀.rtxnRts ∧
         s₁.wtxnCts = Function.update s₀.wtxnCts (.tn sn' cl') (some cts') ∧
         s₁.ctsOrder = extendCtsOrder s₀ (.tn sn' cl') cts' kv'
     | _ =>
         s₁.rtxnRts = s₀.rtxnRts ∧ s₁.wtxnCts = s₀.wtxnCts ∧ s₁.ctsOrder = s₀.ctsOrder) := by
  have hupd_self : ∀ (f : ClientID → ClientConf Key Val) c,
      Function.update f cl c = Function.update f cl ((Function.update f cl c) cl) := by
    intro f c; rw [Function.update_self]
  cases e with
  | clReadInvoke c _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, hcls, hsvrs, hrts, hwcts, hord, _⟩ := (eppTr_clReadInvoke_iff).mp htr
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | clRead c _ _ _ _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
      (eppTr_clRead_iff).mp htr
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | clReadDone c _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clReadDone_iff).mp htr
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | clWriteInvoke c _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clWriteInvoke_iff).mp htr
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | clWriteCommit c _ _ _ _ _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr)
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | clWriteDone c _ =>
    simp only [eventClient?, Option.some.injEq] at hcl; subst hcl
    obtain ⟨_, _, _, _, _, hcls, hsvrs, hrts, hwcts, hord⟩ := (eppTr_clWriteDone_iff).mp htr
    exact ⟨by rw [hcls]; exact hupd_self _ _, hsvrs, hrts, hwcts, hord⟩
  | _ => exact hcl_ev.elim

private theorem event_trichotomy (e : EPPEvent Key Val ClientID) :
    e = .skip ∨
    (isClientEvent e ∧ ∃ cl, eventClient? e = some cl) ∨
    (isServerEvent e ∧ ∃ cl k, eventClient? e = some cl ∧ eventKey? e = some k) := by
  cases e with
  | skip => exact Or.inl rfl
  | clReadInvoke cl _ _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)
  | registerRead cl _ k _ => exact Or.inr (Or.inr ⟨trivial, cl, k, rfl, rfl⟩)
  | clRead cl _ _ _ _ _ _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)
  | clReadDone cl _ _ _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)
  | clWriteInvoke cl _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)
  | prepareWrite cl _ k _ => exact Or.inr (Or.inr ⟨trivial, cl, k, rfl, rfl⟩)
  | clWriteCommit cl _ _ _ _ _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)
  | commitWrite cl _ k => exact Or.inr (Or.inr ⟨trivial, cl, k, rfl, rfl⟩)
  | clWriteDone cl _ => exact Or.inr (Or.inl ⟨trivial, cl, rfl⟩)

private theorem commute_client_client [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {initVal : Key → Val} {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {e₁ e₂ : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID}
    (hinv : EPPInv initVal s₀)
    (hc₁ : isClientEvent e₁) (hcl₁ : eventClient? e₁ = some cl₁)
    (hc₂ : isClientEvent e₂) (hcl₂ : eventClient? e₂ = some cl₂)
    (hne : cl₁ ≠ cl₂)
    (htr₁ : eppTr s₀ e₁ s₁) (htr₂ : eppTr s₁ e₂ s₂) :
    ∃ e₂' e₁' s₁', sameAction e₂ e₂' ∧ sameAction e₁ e₁' ∧
      eppTr s₀ e₂' s₁' ∧ eppTr s₁' e₁' s₂ := by
  obtain ⟨hcls₁_cl₂, hsvrs₁⟩ := client_step_unchanged_other_client hc₁ hcl₁ hne.symm htr₁
  obtain ⟨hcls₁_upd, _, hfields₁⟩ := client_step_fields hc₁ hcl₁ htr₁
  obtain ⟨hcls₂_upd, hsvrs₂, hfields₂⟩ := client_step_fields hc₂ hcl₂ htr₂
  obtain ⟨e₂', s₁', hsa₂, htr₂', hcls₁'_upd, hsvrs₁', hfields₂'⟩ :=
    client_step_replay hc₂ hcl₂ htr₂ hcls₁_cl₂.symm
      (hsvrs₁ ▸ serverAgrees_refl cl₂ s₀.svrs)
  have hcls₁'_cl₁ : s₁'.cls cl₁ = s₀.cls cl₁ := by
    rw [hcls₁'_upd, Function.update_of_ne hne]
  obtain ⟨e₁', s₂', hsa₁, htr₁', hcls₂'_upd, hsvrs₂', hfields₁'⟩ :=
    client_step_replay hc₁ hcl₁ htr₁ hcls₁'_cl₁
      (hsvrs₁' ▸ serverAgrees_refl cl₁ s₀.svrs)
  have hs₂_eq : s₂' = s₂ := by
    have hcls_eq : s₂'.cls = s₂.cls := by
      rw [hcls₂'_upd, hcls₁'_upd, hcls₂_upd, hcls₁_upd, Function.update_comm hne.symm]
      simp only [Function.update_self]
    have hsvrs_eq : s₂'.svrs = s₂.svrs := by rw [hsvrs₂', hsvrs₁', hsvrs₂, hsvrs₁]
    have hrts_eq : s₂'.rtxnRts = s₂.rtxnRts := by
      cases e₁ with
      | clReadDone c₁ sn₁ _ _ =>
        simp only [eventClient?, Option.some.injEq] at hcl₁; subst hcl₁
        cases e₂ with
        | clReadDone c₂ sn₂ _ _ =>
          simp only [eventClient?, Option.some.injEq] at hcl₂; subst hcl₂
          rw [hfields₁'.1, hfields₂'.1, hfields₂.1, hfields₁.1, hcls₁_cl₂]
          exact Function.update_comm (fun heq => hne.symm (TxID.tn.inj heq).2) _ _ _
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clWriteInvoke _ _
        | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
          rw [hfields₁'.1, hfields₂'.1, hfields₂.1, hfields₁.1]
        | _ => exact hc₂.elim
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clWriteInvoke _ _
      | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
        cases e₂ with
        | clReadDone c₂ sn₂ _ _ =>
          simp only [eventClient?, Option.some.injEq] at hcl₂; subst hcl₂
          rw [hfields₁'.1, hfields₂'.1, hfields₂.1, hfields₁.1, hcls₁_cl₂]
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clWriteInvoke _ _
        | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
          rw [hfields₁'.1, hfields₂'.1, hfields₂.1, hfields₁.1]
        | _ => exact hc₂.elim
      | _ => exact hc₁.elim
    have hwcts_eq : s₂'.wtxnCts = s₂.wtxnCts := by
      cases e₁ with
      | clWriteCommit c₁ _ _ sn₁ _ _ =>
        simp only [eventClient?, Option.some.injEq] at hcl₁; subst hcl₁
        cases e₂ with
        | clWriteCommit c₂ _ _ sn₂ _ _ =>
          simp only [eventClient?, Option.some.injEq] at hcl₂; subst hcl₂
          rw [hfields₁'.2.1, hfields₂'.2.1, hfields₂.2.1, hfields₁.2.1]
          exact Function.update_comm (fun heq => hne.symm (TxID.tn.inj heq).2) _ _ _
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
        | clWriteInvoke _ _ | clWriteDone _ _ =>
          rw [hfields₁'.2.1, hfields₂'.2.1, hfields₂.2.1, hfields₁.2.1]
        | _ => exact hc₂.elim
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteDone _ _ =>
        cases e₂ with
        | clWriteCommit _ _ _ _ _ _ =>
          rw [hfields₁'.2.1, hfields₂'.2.1, hfields₂.2.1, hfields₁.2.1]
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
        | clWriteInvoke _ _ | clWriteDone _ _ =>
          rw [hfields₁'.2.1, hfields₂'.2.1, hfields₂.2.1, hfields₁.2.1]
        | _ => exact hc₂.elim
      | _ => exact hc₁.elim
    have hord_eq : s₂'.ctsOrder = s₂.ctsOrder := by
      cases e₁ with
      | clWriteCommit c₁ kv₁ cts₁ sn₁ u₁ clk₁ =>
        simp only [eventClient?, Option.some.injEq] at hcl₁; subst hcl₁
        cases e₂ with
        | clWriteCommit c₂ kv₂ cts₂ sn₂ u₂ clk₂ =>
          simp only [eventClient?, Option.some.injEq] at hcl₂; subst hcl₂
          rw [hfields₁'.2.2, hfields₂.2.2]
          have hfresh₁ : ∀ k, TxID.tn sn₁ c₁ ∉ s₀.ctsOrder k := by
            obtain ⟨hcl_st₁, _, _, _, _, hsn₁, _, _, _, _, _, _, _⟩ :=
              (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr₁)
            intro k hmem
            have hsome := (hinv.ctsOrder_mem k _ hmem).1
            have hnone := (hinv.cl_wprep_inv c₁ kv₁ hcl_st₁).2.1
            rw [hsn₁, hnone] at hsome; simp at hsome
          have hfresh₂ : ∀ k, TxID.tn sn₂ c₂ ∉ s₀.ctsOrder k := by
            obtain ⟨hcl_st₂, _, _, _, _, hsn₂, _, _, _, _, _, _, _⟩ :=
              (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr₂)
            intro k hmem
            have hsome := (hinv.ctsOrder_mem k _ hmem).1
            have hnone := (hinv.cl_wprep_inv c₂ kv₂ (hcls₁_cl₂ ▸ hcl_st₂)).2.1
            rw [hcls₁_cl₂] at hsn₂
            rw [hsn₂, hnone] at hsome; simp at hsome
          exact (extendCtsOrder_comm hne hfresh₁ hfresh₂
            hfields₁.2.1 hfields₁.2.2 hfields₂'.2.1 hfields₂'.2.2).symm
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
        | clWriteInvoke _ _ | clWriteDone _ _ =>
          rw [hfields₁'.2.2, hfields₂.2.2, hfields₁.2.2]
          funext k; simp only [extendCtsOrder_apply, hfields₂'.2.1, hfields₂'.2.2]
        | _ => exact hc₂.elim
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteDone _ _ =>
        cases e₂ with
        | clWriteCommit _ _ _ _ _ _ =>
          rw [hfields₁'.2.2, hfields₂'.2.2, hfields₂.2.2]
          funext k; simp only [extendCtsOrder_apply, hfields₁.2.1, hfields₁.2.2]
        | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
        | clWriteInvoke _ _ | clWriteDone _ _ =>
          rw [hfields₁'.2.2, hfields₂'.2.2, hfields₂.2.2, hfields₁.2.2]
        | _ => exact hc₂.elim
      | _ => exact hc₁.elim
    exact GlobalConf.ext hcls_eq hsvrs_eq hrts_eq hwcts_eq hord_eq
  exact ⟨e₂', e₁', s₁', hsa₂, hsa₁, htr₂', hs₂_eq ▸ htr₁'⟩

private theorem commute_server_server [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {e₁ e₂ : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID} {k₁ k₂ : Key}
    (hs₁ : isServerEvent e₁) (hcl₁ : eventClient? e₁ = some cl₁) (hk₁ : eventKey? e₁ = some k₁)
    (hs₂ : isServerEvent e₂) (hcl₂ : eventClient? e₂ = some cl₂) (hk₂ : eventKey? e₂ = some k₂)
    (hne : k₁ ≠ k₂)
    (htr₁ : eppTr s₀ e₁ s₁) (htr₂ : eppTr s₁ e₂ s₂) :
    ∃ e₂' e₁' s₁', sameAction e₂ e₂' ∧ sameAction e₁ e₁' ∧
      eppTr s₀ e₂' s₁' ∧ eppTr s₁' e₁' s₂ := by
  obtain ⟨hcls₁, hsvrs₁_ne, hrts₁, hwcts₁, hord₁⟩ := server_step_unchanged hs₁ hk₁ htr₁
  obtain ⟨hcls₂, hsvrs₂_ne, hrts₂, hwcts₂, hord₂⟩ := server_step_unchanged hs₂ hk₂ htr₂
  obtain ⟨s₁', htr₂', hcls₁', hupd₁', hrts₁', hwcts₁', hord₁'⟩ :=
    server_step_replay hs₂ hcl₂ hk₂ htr₂ (by rw [hcls₁]) (hsvrs₁_ne k₂ hne.symm).symm
  obtain ⟨s₂', htr₁', hcls₂', hupd₂', hrts₂', hwcts₂', hord₂'⟩ :=
    server_step_replay hs₁ hcl₁ hk₁ htr₁ (by rw [hcls₁']) (hupd₁'.of_ne k₁ hne)
  have hs₂_eq : s₂' = s₂ := by
    refine GlobalConf.ext (by rw [hcls₂', hcls₁', hcls₂, hcls₁]) ?_
      (by rw [hrts₂', hrts₁', hrts₂, hrts₁])
      (by rw [hwcts₂', hwcts₁', hwcts₂, hwcts₁])
      (by rw [hord₂', hord₁', hord₂, hord₁])
    funext k
    rcases Classical.em (k = k₁) with rfl | hk_ne₁
    · rw [hupd₂'.at_key, hsvrs₂_ne k hne]
    · rcases Classical.em (k = k₂) with rfl | hk_ne₂
      · rw [hupd₂'.of_ne k hk_ne₁, hupd₁'.at_key]
      · rw [hupd₂'.of_ne k hk_ne₁, hupd₁'.of_ne k hk_ne₂, hsvrs₂_ne k hk_ne₂, hsvrs₁_ne k hk_ne₁]
  exact ⟨e₂, e₁, s₁', sameAction_refl _, sameAction_refl _, htr₂', hs₂_eq ▸ htr₁'⟩

private theorem commute_client_server_other [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {e₁ e₂ : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID} {k₂ : Key}
    (hc₁ : isClientEvent e₁) (hcl₁ : eventClient? e₁ = some cl₁)
    (hs₂ : isServerEvent e₂) (hcl₂ : eventClient? e₂ = some cl₂) (hk₂ : eventKey? e₂ = some k₂)
    (hne : cl₁ ≠ cl₂)
    (htr₁ : eppTr s₀ e₁ s₁) (htr₂ : eppTr s₁ e₂ s₂) :
    ∃ e₂' e₁' s₁', sameAction e₂ e₂' ∧ sameAction e₁ e₁' ∧
      eppTr s₀ e₂' s₁' ∧ eppTr s₁' e₁' s₂ := by
  obtain ⟨hcls₁_cl₂, hsvrs₁⟩ := client_step_unchanged_other_client hc₁ hcl₁ hne.symm htr₁
  obtain ⟨hcls₁_upd, _, hfields₁⟩ := client_step_fields hc₁ hcl₁ htr₁
  obtain ⟨hcls₂, hsvrs₂_ne, hrts₂, hwcts₂, hord₂⟩ := server_step_unchanged hs₂ hk₂ htr₂
  obtain ⟨s₁', htr₂', hcls₁', hupd₁', hrts₁', hwcts₁', hord₁'⟩ :=
    server_step_replay hs₂ hcl₂ hk₂ htr₂ hcls₁_cl₂.symm (by rw [hsvrs₁])
  have hag : ServerAgreesForClient cl₁ s₀.svrs s₁'.svrs :=
    server_step_agrees_other_client hs₂ hcl₂ hne htr₂'
  obtain ⟨e₁', s₂', hsa₁, htr₁', hcls₂', hsvrs₂', hfields₁'⟩ :=
    client_step_replay hc₁ hcl₁ htr₁ (by rw [hcls₁']) hag
  have hs₂_eq : s₂' = s₂ := by
    have hcls_eq : s₂'.cls = s₂.cls := by
      rw [hcls₂', hcls₁', hcls₂, hcls₁_upd, Function.update_self]
    have hsvrs_eq : s₂'.svrs = s₂.svrs := by
      rw [hsvrs₂']
      funext k
      rcases Classical.em (k = k₂) with rfl | hk_ne
      · exact hupd₁'.at_key
      · rw [hupd₁'.of_ne k hk_ne, hsvrs₂_ne k hk_ne, hsvrs₁]
    have hrts_eq : s₂'.rtxnRts = s₂.rtxnRts := by
      cases e₁ with
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
        rw [hfields₁'.1, hrts₁', hrts₂, hfields₁.1]
      | _ => exact hc₁.elim
    have hwcts_eq : s₂'.wtxnCts = s₂.wtxnCts := by
      cases e₁ with
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
        rw [hfields₁'.2.1, hwcts₁', hwcts₂, hfields₁.2.1]
      | _ => exact hc₁.elim
    have hord_eq : s₂'.ctsOrder = s₂.ctsOrder := by
      cases e₁ with
      | clWriteCommit _ _ _ _ _ _ =>
        rw [hfields₁'.2.2, hord₂, hfields₁.2.2]
        funext k; simp only [extendCtsOrder_apply, hwcts₁', hord₁']
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteDone _ _ =>
        rw [hfields₁'.2.2, hord₁', hord₂, hfields₁.2.2]
      | _ => exact hc₁.elim
    exact GlobalConf.ext hcls_eq hsvrs_eq hrts_eq hwcts_eq hord_eq
  exact ⟨e₂, e₁', s₁', sameAction_refl _, hsa₁, htr₂', hs₂_eq ▸ htr₁'⟩

private theorem commute_server_client_other [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {e₁ e₂ : EPPEvent Key Val ClientID} {cl₁ cl₂ : ClientID} {k₁ : Key}
    (hs₁ : isServerEvent e₁) (hcl₁ : eventClient? e₁ = some cl₁) (hk₁ : eventKey? e₁ = some k₁)
    (hc₂ : isClientEvent e₂) (hcl₂ : eventClient? e₂ = some cl₂)
    (hne : cl₁ ≠ cl₂)
    (htr₁ : eppTr s₀ e₁ s₁) (htr₂ : eppTr s₁ e₂ s₂) :
    ∃ e₂' e₁' s₁', sameAction e₂ e₂' ∧ sameAction e₁ e₁' ∧
      eppTr s₀ e₂' s₁' ∧ eppTr s₁' e₁' s₂ := by
  obtain ⟨hcls₁, hsvrs₁_ne, hrts₁, hwcts₁, hord₁⟩ := server_step_unchanged hs₁ hk₁ htr₁
  obtain ⟨hcls₂_upd, hsvrs₂, hfields₂⟩ := client_step_fields hc₂ hcl₂ htr₂
  have hag : ServerAgreesForClient cl₂ s₁.svrs s₀.svrs :=
    serverAgrees_symm (server_step_agrees_other_client hs₁ hcl₁ hne.symm htr₁)
  obtain ⟨e₂', s₁', hsa₂, htr₂', hcls₁', hsvrs₁', hfields₂'⟩ :=
    client_step_replay hc₂ hcl₂ htr₂ (by rw [hcls₁]) hag
  have hcls₁'_cl₁ : s₁'.cls cl₁ = s₀.cls cl₁ := by
    rw [hcls₁', Function.update_of_ne hne]
  obtain ⟨s₂', htr₁', hcls₂', hupd₂', hrts₂', hwcts₂', hord₂'⟩ :=
    server_step_replay hs₁ hcl₁ hk₁ htr₁ hcls₁'_cl₁ (by rw [hsvrs₁'])
  have hs₂_eq : s₂' = s₂ := by
    have hcls_eq : s₂'.cls = s₂.cls := by
      rw [hcls₂', hcls₁', hcls₂_upd, hcls₁, Function.update_self]
    have hsvrs_eq : s₂'.svrs = s₂.svrs := by
      rw [hsvrs₂]
      funext k
      rcases Classical.em (k = k₁) with rfl | hk_ne
      · exact hupd₂'.at_key
      · rw [hupd₂'.of_ne k hk_ne, hsvrs₁', hsvrs₁_ne k hk_ne]
    have hrts_eq : s₂'.rtxnRts = s₂.rtxnRts := by
      cases e₂ with
      | clReadDone _ _ _ _ =>
        rw [hrts₂', hfields₂'.1, hfields₂.1, hrts₁]
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _
      | clWriteInvoke _ _ | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
        rw [hrts₂', hfields₂'.1, hfields₂.1, hrts₁]
      | _ => exact hc₂.elim
    have hwcts_eq : s₂'.wtxnCts = s₂.wtxnCts := by
      cases e₂ with
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteCommit _ _ _ _ _ _ | clWriteDone _ _ =>
        rw [hwcts₂', hfields₂'.2.1, hfields₂.2.1, hwcts₁]
      | _ => exact hc₂.elim
    have hord_eq : s₂'.ctsOrder = s₂.ctsOrder := by
      cases e₂ with
      | clWriteCommit _ _ _ _ _ _ =>
        rw [hord₂', hfields₂'.2.2, hfields₂.2.2]
        funext k; simp only [extendCtsOrder_apply, hwcts₁, hord₁]
      | clReadInvoke _ _ _ | clRead _ _ _ _ _ _ _ | clReadDone _ _ _ _
      | clWriteInvoke _ _ | clWriteDone _ _ =>
        rw [hord₂', hfields₂'.2.2, hfields₂.2.2, hord₁]
      | _ => exact hc₂.elim
    exact GlobalConf.ext hcls_eq hsvrs_eq hrts_eq hwcts_eq hord_eq
  exact ⟨e₂', e₁, s₁', hsa₂, sameAction_refl _, htr₂', hs₂_eq ▸ htr₁'⟩

private theorem commute_clRead_registerRead [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k₁ k₂ : Key} {tw₁ tw₂ : TxID ClientID} {v : Val} {ls cs : ℕ}
    (hne : k₁ ≠ k₂)
    (htr₁ : eppTr s₀ (.clRead cl sn k₁ tw₁ v ls cs) s₁)
    (htr₂ : eppTr s₁ (.registerRead cl sn k₂ tw₂) s₂) :
    ∃ s₁', eppTr s₀ (.registerRead cl sn k₂ tw₂) s₁' ∧
      eppTr s₁' (.clRead cl sn k₁ tw₁ v ls cs) s₂ := by
  obtain ⟨clk, keys, kvMap, kvMap', lstMap', cts₁, lc₁, cc₁, rm₁, hcl_st, hk₁_in, hkv₁_none,
    hsn₁, hreg₁, htw₁_comm, hrm₁, hkv_upd, hlst_upd, hcls₁, hsvrs₁, hrts₁, hwcts₁, hord₁⟩ :=
    (eppTr_clRead_iff).mp htr₁
  have hs₁_st : (s₁.cls cl).clState = .rtxnInProg clk keys kvMap' := by
    rw [hcls₁, Function.update_self]
  have hs₁_sn : (s₁.cls cl).clSn = (s₀.cls cl).clSn := by
    rw [hcls₁, Function.update_self]
  have hs₁_gst : (s₁.cls cl).gst = (s₀.cls cl).gst := by
    rw [hcls₁, Function.update_self]
  obtain ⟨s₁', htr₂', hcls₁', hupd₁', hrts₁', hwcts₁', hord₁'⟩ :=
    registerRead_replay_rtxn htr₂ hs₁_st hcl_st hs₁_sn.symm hs₁_gst.symm (by rw [hsvrs₁])
  obtain ⟨hcls₂, hsvrs₂_ne, hrts₂, hwcts₂, hord₂⟩ :=
    server_step_unchanged (e := .registerRead cl sn k₂ tw₂) (k := k₂) trivial rfl htr₂
  refine ⟨s₁', htr₂', ?_⟩
  rw [eppTr_clRead_iff]
  have hk₁_svrs : s₁'.svrs k₁ = s₀.svrs k₁ := hupd₁'.of_ne k₁ hne
  refine ⟨clk, keys, kvMap, kvMap', lstMap', cts₁, lc₁, cc₁, rm₁, hcls₁' ▸ hcl_st, hk₁_in,
    hkv₁_none, hcls₁' ▸ hsn₁, hk₁_svrs ▸ hreg₁, hk₁_svrs ▸ htw₁_comm, hrm₁, hkv_upd,
    hcls₁' ▸ hlst_upd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcls₂, hcls₁, hcls₁']
  · funext k
    rcases Classical.em (k = k₂) with rfl | hk_ne
    · exact hupd₁'.at_key.symm
    · rw [hsvrs₂_ne k hk_ne, hsvrs₁, hupd₁'.of_ne k hk_ne]
  · rw [hrts₂, hrts₁, hrts₁']
  · rw [hwcts₂, hwcts₁, hwcts₁']
  · rw [hord₂, hord₁, hord₁']

private theorem commute_registerRead_clRead [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn : ℕ} {k₁ k₂ : Key} {tw₁ tw₂ : TxID ClientID} {v : Val} {ls cs : ℕ}
    (hne : k₁ ≠ k₂)
    (htr₁ : eppTr s₀ (.registerRead cl sn k₁ tw₁) s₁)
    (htr₂ : eppTr s₁ (.clRead cl sn k₂ tw₂ v ls cs) s₂) :
    ∃ s₁', eppTr s₀ (.clRead cl sn k₂ tw₂ v ls cs) s₁' ∧
      eppTr s₁' (.registerRead cl sn k₁ tw₁) s₂ := by
  obtain ⟨hcls₁, hsvrs₁_ne, hrts₁, hwcts₁, hord₁⟩ :=
    server_step_unchanged (e := .registerRead cl sn k₁ tw₁) (k := k₁) trivial rfl htr₁
  obtain ⟨clk, keys, kvMap, kvMap', lstMap', cts₂, lc₂, cc₂, rm₂, hcl_st, hk₂_in, hkv₂_none,
    hsn₂, hreg₂, htw₂_comm, hrm₂, hkv_upd, hlst_upd, hcls₂, hsvrs₂, hrts₂, hwcts₂, hord₂⟩ :=
    (eppTr_clRead_iff).mp htr₂
  have hk₂_svrs : s₁.svrs k₂ = s₀.svrs k₂ := hsvrs₁_ne k₂ hne.symm
  let s₁' : GlobalConf Key Val ClientID := { s₀ with cls := s₂.cls }
  have htr₂' : eppTr s₀ (.clRead cl sn k₂ tw₂ v ls cs) s₁' := by
    rw [eppTr_clRead_iff]
    refine ⟨clk, keys, kvMap, kvMap', lstMap', cts₂, lc₂, cc₂, rm₂, hcls₁ ▸ hcl_st, hk₂_in,
      hkv₂_none, hcls₁ ▸ hsn₂, hk₂_svrs ▸ hreg₂, hk₂_svrs ▸ htw₂_comm, hrm₂, hkv_upd,
      hcls₁ ▸ hlst_upd, ?_, rfl, rfl, rfl, rfl⟩
    dsimp only [s₁']; rw [hcls₂, hcls₁]
  have hs₁'_st : (s₁'.cls cl).clState = .rtxnInProg clk keys kvMap' := by
    dsimp only [s₁']; rw [hcls₂, Function.update_self]
  have hs₁'_sn : (s₁'.cls cl).clSn = (s₀.cls cl).clSn := by
    dsimp only [s₁']; rw [hcls₂, Function.update_self, hcls₁]
  have hs₁'_gst : (s₁'.cls cl).gst = (s₀.cls cl).gst := by
    dsimp only [s₁']; rw [hcls₂, Function.update_self, hcls₁]
  obtain ⟨s₂', htr₁', hcls₂', hupd₂', hrts₂', hwcts₂', hord₂'⟩ :=
    registerRead_replay_rtxn htr₁ (hcls₁ ▸ hcl_st) hs₁'_st hs₁'_sn hs₁'_gst rfl
  have hs₂_eq : s₂' = s₂ := by
    refine GlobalConf.ext hcls₂' ?_ (by rw [hrts₂', hrts₂, hrts₁])
      (by rw [hwcts₂', hwcts₂, hwcts₁]) (by rw [hord₂', hord₂, hord₁])
    funext k
    rcases Classical.em (k = k₁) with rfl | hk_ne
    · rw [hupd₂'.at_key, hsvrs₂]
    · rw [hupd₂'.of_ne k hk_ne, hsvrs₂, hsvrs₁_ne k hk_ne]
  exact ⟨s₁', htr₂', hs₂_eq ▸ htr₁'⟩

end CommutationHelpers

section MainCommutation

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Main step-commutation theorem for Eiger-PORT+: any two adjacent non-conflicting `EPP` steps
from a state satisfying `EPPInv` can be swapped modulo `sameAction`, preserving the final global
configuration. -/
theorem epp_commute_of_not_conflict [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {initVal : Key → Val} {s₀ s₁ s₂ : GlobalConf Key Val ClientID}
    {e₁ e₂ : EPPEvent Key Val ClientID}
    (hinv : EPPInv initVal s₀)
    (htr₁ : eppTr s₀ e₁ s₁) (htr₂ : eppTr s₁ e₂ s₂)
    (hnc : ¬ EPPConflict e₁ e₂) :
    ∃ e₂' e₁' s₁', sameAction e₂ e₂' ∧ sameAction e₁ e₁' ∧
      eppTr s₀ e₂' s₁' ∧ eppTr s₁' e₁' s₂ := by
  rcases event_trichotomy e₁ with rfl | ⟨hc₁, cl₁, hcl₁⟩ | ⟨hs₁, cl₁, k₁, hcl₁, hk₁⟩
  · have hEq : s₁ = s₀ := (eppTr_skip_iff).mp htr₁
    subst hEq
    exact ⟨e₂, .skip, s₂, sameAction_refl _, sameAction_refl _, htr₂, (eppTr_skip_iff).mpr rfl⟩
  · rcases event_trichotomy e₂ with rfl | ⟨hc₂, cl₂, hcl₂⟩ | ⟨hs₂, cl₂, k₂, hcl₂, hk₂⟩
    · have hEq : s₂ = s₁ := (eppTr_skip_iff).mp htr₂
      subst hEq
      exact ⟨.skip, e₁, s₀, sameAction_refl _, sameAction_refl _, (eppTr_skip_iff).mpr rfl, htr₁⟩
    · have hne : cl₁ ≠ cl₂ := fun heq => hnc (Or.inr (Or.inl ⟨hc₁, hc₂, by rw [hcl₁, hcl₂, heq]⟩))
      exact commute_client_client hinv hc₁ hcl₁ hc₂ hcl₂ hne htr₁ htr₂
    · by_cases hEq : cl₁ = cl₂
      · subst hEq
        have hpar : isReadParallel e₁ e₂ := by
          by_contra hnp
          exact hnc (Or.inr (Or.inr ⟨Or.inl ⟨hc₁, hs₂⟩, by rw [hcl₁, hcl₂], hnp⟩))
        cases e₁ with
        | clRead _ _ _ _ _ _ _ =>
          cases e₂ with
          | registerRead _ _ _ _ =>
            obtain ⟨rfl, rfl, hne_k⟩ := hpar
            obtain ⟨s₁', htr₂', htr₁'⟩ := commute_clRead_registerRead hne_k htr₁ htr₂
            exact ⟨_, _, s₁', sameAction_refl _, sameAction_refl _, htr₂', htr₁'⟩
          | _ => exact hpar.elim
        | registerRead _ _ _ _ => exact hc₁.elim
        | _ => exact hpar.elim
      · exact commute_client_server_other hc₁ hcl₁ hs₂ hcl₂ hk₂ hEq htr₁ htr₂
  · rcases event_trichotomy e₂ with rfl | ⟨hc₂, cl₂, hcl₂⟩ | ⟨hs₂, cl₂, k₂, hcl₂, hk₂⟩
    · have hEq : s₂ = s₁ := (eppTr_skip_iff).mp htr₂
      subst hEq
      exact ⟨.skip, e₁, s₀, sameAction_refl _, sameAction_refl _, (eppTr_skip_iff).mpr rfl, htr₁⟩
    · by_cases hEq : cl₁ = cl₂
      · subst hEq
        have hpar : isReadParallel e₁ e₂ := by
          by_contra hnp
          exact hnc (Or.inr (Or.inr ⟨Or.inr ⟨hs₁, hc₂⟩, by rw [hcl₁, hcl₂], hnp⟩))
        cases e₁ with
        | registerRead _ _ _ _ =>
          cases e₂ with
          | clRead _ _ _ _ _ _ _ =>
            obtain ⟨rfl, rfl, hne_k⟩ := hpar
            obtain ⟨s₁', htr₂', htr₁'⟩ := commute_registerRead_clRead hne_k htr₁ htr₂
            exact ⟨_, _, s₁', sameAction_refl _, sameAction_refl _, htr₂', htr₁'⟩
          | _ => exact hpar.elim
        | clRead _ _ _ _ _ _ _ => exact hs₁.elim
        | _ => exact hpar.elim
      · exact commute_server_client_other hs₁ hcl₁ hk₁ hc₂ hcl₂ hEq htr₁ htr₂
    · have hne : k₁ ≠ k₂ := fun heq => hnc (Or.inl ⟨k₁, hk₁, heq ▸ hk₂⟩)
      exact commute_server_server hs₁ hcl₁ hk₁ hs₂ hcl₂ hk₂ hne htr₁ htr₂

/-- Two `sameAction` transitions between identical pre- and post-states have equal events. -/
theorem sameAction_eq_of_same_step [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {e₁ e₂ : EPPEvent Key Val ClientID}
    (hsa : sameAction e₁ e₂) (htr₁ : eppTr s e₁ s') (htr₂ : eppTr s e₂ s') : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> simp only [sameAction] at hsa
  · rfl
  · obtain ⟨rfl, rfl⟩ := hsa
    obtain ⟨_, _, _, _, _, _, _, hu₁⟩ := (eppTr_clReadInvoke_iff).mp htr₁
    obtain ⟨_, _, _, _, _, _, _, hu₂⟩ := (eppTr_clReadInvoke_iff).mp htr₂
    rw [hu₁, hu₂]
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsa; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hsa; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := hsa
    obtain ⟨_, _, _, _, _, hu₁, _, _, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr₁
    obtain ⟨_, _, _, _, _, hu₂, _, _, _, _, _⟩ := (eppTr_clReadDone_iff).mp htr₂
    rw [hu₁, hu₂]
  · obtain ⟨rfl, rfl⟩ := hsa; rfl
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hsa; rfl
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsa
    obtain ⟨_, _, _, _, _, _, hu₁, _, _, _, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr₁)
    obtain ⟨_, _, _, _, _, _, hu₂, _, _, _, _, _, _⟩ :=
      (isClWriteCommit_iff).mp ((eppTr_clWriteCommit_iff).mp htr₂)
    rw [hu₁, hu₂]
  · obtain ⟨rfl, rfl, rfl⟩ := hsa; rfl
  · obtain ⟨rfl, rfl⟩ := hsa; rfl

/-- Server events do not modify client configurations. -/
theorem epp_step_cls_eq_of_server [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID}
    (hs : isServerEvent e) (htr : eppTr s e s') : s'.cls = s.cls := by
  cases e with
  | registerRead _ _ k _ => exact (server_step_unchanged (k := k) hs rfl htr).1
  | prepareWrite _ _ k _ => exact (server_step_unchanged (k := k) hs rfl htr).1
  | commitWrite _ _ k => exact (server_step_unchanged (k := k) hs rfl htr).1
  | _ => exact hs.elim

end MainCommutation

end Papers.arxiv_2411_07049

end
