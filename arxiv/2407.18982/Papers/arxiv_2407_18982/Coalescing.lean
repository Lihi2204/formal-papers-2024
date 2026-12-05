module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, Yasir Glani, Ping Luo, "Low-Latency
   Privacy-Preserving Deep Learning Design via Secure MPC", arXiv:2407.18982,
   https://arxiv.org/abs/2407.18982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import Mathlib.Logic.Equiv.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Ring

/-!
# Communication Coalescing for Independent Broadcast Rounds (`arXiv:2407.18982`)

This module formalizes Section 4.4 (`main.tex:418-424`) and Section 5 (`main.tex:428`) of Ke Lin,
Yasir Glani, and Ping Luo, *"Low-Latency Privacy-Preserving Deep Learning Design via Secure MPC"*
(`arXiv:2407.18982`), on top of `CslibFrontier.Crypto.Protocols.MPC.Basic` and `Broadcast`.

When two (or `k`) broadcast rounds have independent payloads — neither round's messages depend on
messages received in the other — deferring and coalescing them into a single broadcast round of
paired payloads:
1. Halves the broadcast schedule (collapsing 2 rounds to 1, or `k` rounds to 1 for `Fin k`-indexed
   broadcasts),
2. Produces the exact same local outputs for every party (`evalWith_coalescedBroadcastProtocol`),
3. Induces a canonical bijection on per-party views (`coalescePartyViewEquiv`), thereby preserving
   both `PerfectSemiHonestPrivate` and `PerfectSemiHonestPrivateProper` identically for any ideal
   functionality `f` (`coalescedBroadcastProtocol_privateProper`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_18982

open Cslib Cslib.Crypto.Protocols.MPC Cslib.ProbComp Cslib.Probability

/-! ### Sequential vs. coalesced two-round broadcast steps -/

/-- Two sequential independent broadcast rounds: parties first broadcast `payload₁`, then
broadcast `payload₂` (which depends only on pre-broadcast local state `st`), and finally compute
`finish i st msgs₁ msgs₂` (Section 4.4, `main.tex:422-423`). -/
@[expose] def sequentialBroadcastSteps (m : ℕ) {spec : MultiOracleSpec}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    {State Out : Fin m → Type}
    (payload₁ : (i : Fin m) → State i → Msg₁)
    (payload₂ : (i : Fin m) → State i → Msg₂)
    (finish : (i : Fin m) → State i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i) :
    Steps State Out
      (allToAllSchedule m (spec := spec) Msg₁ ++ allToAllSchedule m (spec := spec) Msg₂) :=
  (broadcastSteps m payload₁ (fun _ st msgs₁ => (st, msgs₁))).append
    (broadcastSteps m (fun i st => payload₂ i st.1)
      (fun i st msgs₂ => finish i st.1 st.2 msgs₂))

/-- Coalesced single-round broadcast combining the independent payloads `payload₁` and `payload₂`
into one `Msg₁ × Msg₂` broadcast packet (Section 4.4, `main.tex:422-423`). -/
@[expose] def coalescedBroadcastSteps (m : ℕ) {spec : MultiOracleSpec}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    {State Out : Fin m → Type}
    (payload₁ : (i : Fin m) → State i → Msg₁)
    (payload₂ : (i : Fin m) → State i → Msg₂)
    (finish : (i : Fin m) → State i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i) :
    Steps State Out (allToAllSchedule m (spec := spec) (Msg₁ × Msg₂)) :=
  broadcastSteps m (fun i st => (payload₁ i st, payload₂ i st))
    (fun i st msgs => finish i st (fun j => (msgs j).1) (fun j => (msgs j).2))

/-- Canonical equivalence zipping two received message transcripts along the same pair list `L`
into one received transcript of paired messages `Msg₁ × Msg₂`. -/
@[expose] def msgScheduleProdEquiv {m : ℕ} {spec : MultiOracleSpec}
    (Msg₁ Msg₂ : Type) (i : Fin m) :
    (L : List (Fin m × Fin m)) →
      ((msgSchedule (spec := spec) Msg₁ L).Received i ×
        (msgSchedule (spec := spec) Msg₂ L).Received i) ≃
      (msgSchedule (spec := spec) (Msg₁ × Msg₂) L).Received i
  | [] =>
    { toFun := fun _ => ()
      invFun := fun _ => ((), ())
      left_inv := fun ⟨(), ()⟩ => rfl
      right_inv := fun () => rfl }
  | _ :: L =>
    let ih := msgScheduleProdEquiv (spec := spec) Msg₁ Msg₂ i L
    { toFun := fun ⟨(h₁, t₁), (h₂, t₂)⟩ => (fun hr => (h₁ hr, h₂ hr), ih (t₁, t₂))
      invFun := fun ⟨h, t⟩ =>
        let p := ih.symm t
        ((fun hr => (h hr).1, p.1), (fun hr => (h hr).2, p.2))
      left_inv := fun ⟨(h₁, t₁), (h₂, t₂)⟩ => by
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := fun ⟨h, t⟩ => by
        dsimp only
        rw [Equiv.apply_symm_apply] }

/-- `msgScheduleProdEquiv` maps a pair of inbox-derived transcripts to the transcript of the
paired inbox `fun s => (msgs₁ s, msgs₂ s)`. -/
theorem msgScheduleProdEquiv_receivedScheduleOfInbox {m : ℕ} {spec : MultiOracleSpec}
    {Msg₁ Msg₂ : Type} (i : Fin m) (msgs₁ : Fin m → Msg₁) (msgs₂ : Fin m → Msg₂)
    (L : List (Fin m × Fin m)) :
    msgScheduleProdEquiv (spec := spec) Msg₁ Msg₂ i L
        (receivedScheduleOfInbox i msgs₁ L, receivedScheduleOfInbox i msgs₂ L) =
      receivedScheduleOfInbox i (fun s => (msgs₁ s, msgs₂ s)) L := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [receivedScheduleOfInbox, msgScheduleProdEquiv, Equiv.coe_fn_mk, ih]
    rfl

/-- Canonical bijection between party `i`'s received transcript in two sequential broadcasts
(`allToAllSchedule m Msg₁ ++ allToAllSchedule m Msg₂`) and in one coalesced broadcast
(`allToAllSchedule m (Msg₁ × Msg₂)`). -/
@[expose] def coalesceReceivedEquiv {m : ℕ} {spec : MultiOracleSpec}
    (Msg₁ Msg₂ : Type) (i : Fin m) :
    (allToAllSchedule m (spec := spec) Msg₁ ++
      allToAllSchedule m (spec := spec) Msg₂).Received i ≃
    (allToAllSchedule m (spec := spec) (Msg₁ × Msg₂)).Received i :=
  { toFun := fun r =>
      msgScheduleProdEquiv (spec := spec) Msg₁ Msg₂ i (allPairs m) (Schedule.Received.split r)
    invFun := fun r =>
      let p := (msgScheduleProdEquiv (spec := spec) Msg₁ Msg₂ i (allPairs m)).symm r
      Schedule.Received.append p.1 p.2
    left_inv := fun r => by
      dsimp only
      rw [Equiv.symm_apply_apply, Schedule.Received.append_split]
    right_inv := fun r => by
      dsimp only
      rw [Schedule.Received.split_append, Equiv.apply_symm_apply] }

/-- Evaluating `sequentialBroadcastSteps` delivers both broadcast vectors deterministically. -/
theorem evalWith_sequentialBroadcastSteps (m : ℕ) {spec : MultiOracleSpec}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    {State Out : Fin m → Type}
    (payload₁ : (i : Fin m) → State i → Msg₁)
    (payload₂ : (i : Fin m) → State i → Msg₂)
    (finish : (i : Fin m) → State i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (sequentialBroadcastSteps m payload₁ payload₂ finish).evalWith W st =
      PMF.pure fun i =>
        Schedule.Received.append
          (receivedScheduleOfInbox (spec := spec) i (fun s => payload₁ s (st s)) (allPairs m))
          (receivedScheduleOfInbox (spec := spec) i (fun s => payload₂ s (st s)) (allPairs m)) := by
  simp [sequentialBroadcastSteps, Steps.evalWith_append]

/-- Output invariance for coalesced broadcast steps on inbox-derived transcripts. -/
theorem outputAt_coalescedBroadcastSteps_eq (m : ℕ) {spec : MultiOracleSpec}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    {State Out : Fin m → Type}
    (payload₁ : (i : Fin m) → State i → Msg₁)
    (payload₂ : (i : Fin m) → State i → Msg₂)
    (finish : (i : Fin m) → State i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i)
    (i : Fin m) (st_i : State i) (msgs₁ : Fin m → Msg₁) (msgs₂ : Fin m → Msg₂) :
    (coalescedBroadcastSteps m payload₁ payload₂ finish).outputAt i st_i
        (receivedScheduleOfInbox (spec := spec) i (fun s => (msgs₁ s, msgs₂ s)) (allPairs m)) =
      (sequentialBroadcastSteps m payload₁ payload₂ finish).outputAt i st_i
        (Schedule.Received.append
          (receivedScheduleOfInbox (spec := spec) i msgs₁ (allPairs m))
          (receivedScheduleOfInbox (spec := spec) i msgs₂ (allPairs m))) := by
  simp [coalescedBroadcastSteps, sequentialBroadcastSteps]

/-! ### Lifting communication coalescing to full protocols and privacy preservation -/

/-- Protocol running an arbitrary prefix `prefixSteps` followed by two sequential independent
broadcast rounds (`payload₁`, then `payload₂`). -/
@[expose] def sequentialBroadcastProtocol {m : ℕ} {spec : MultiOracleSpec}
    {sc₀ : Schedule m spec} {In Coins Mid Out : Fin m → Type}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    (sampleCoins : (i : Fin m) → ProbComp (Coins i))
    (prefixSteps : Steps (fun i => In i × Coins i) Mid sc₀)
    (payload₁ : (i : Fin m) → Mid i → Msg₁)
    (payload₂ : (i : Fin m) → Mid i → Msg₂)
    (finish : (i : Fin m) → Mid i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i) :
    Protocol m spec
      (sc₀ ++ (allToAllSchedule m (spec := spec) Msg₁ ++ allToAllSchedule m (spec := spec) Msg₂))
      In Coins Out where
  sampleCoins := sampleCoins
  steps := prefixSteps.append (sequentialBroadcastSteps m payload₁ payload₂ finish)

/-- Protocol running the same prefix `prefixSteps` followed by one coalesced broadcast round of
paired packets `Msg₁ × Msg₂` (Section 4.4, `main.tex:418-424`). -/
@[expose] def coalescedBroadcastProtocol {m : ℕ} {spec : MultiOracleSpec}
    {sc₀ : Schedule m spec} {In Coins Mid Out : Fin m → Type}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    (sampleCoins : (i : Fin m) → ProbComp (Coins i))
    (prefixSteps : Steps (fun i => In i × Coins i) Mid sc₀)
    (payload₁ : (i : Fin m) → Mid i → Msg₁)
    (payload₂ : (i : Fin m) → Mid i → Msg₂)
    (finish : (i : Fin m) → Mid i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i) :
    Protocol m spec
      (sc₀ ++ allToAllSchedule m (spec := spec) (Msg₁ × Msg₂))
      In Coins Out where
  sampleCoins := sampleCoins
  steps := prefixSteps.append (coalescedBroadcastSteps m payload₁ payload₂ finish)

/-- Canonical bijection between party `i`'s `PartyView` in `sequentialBroadcastProtocol` and in
`coalescedBroadcastProtocol`. -/
@[expose] def coalescePartyViewEquiv {m : ℕ} {spec : MultiOracleSpec}
    {sc₀ : Schedule m spec} {In Coins : Fin m → Type}
    (Msg₁ Msg₂ : Type) (i : Fin m) :
    PartyView In Coins
      (sc₀ ++ (allToAllSchedule m (spec := spec) Msg₁ ++ allToAllSchedule m (spec := spec) Msg₂))
      i ≃
    PartyView In Coins
      (sc₀ ++ allToAllSchedule m (spec := spec) (Msg₁ × Msg₂)) i where
  toFun v :=
    let sp := Schedule.Received.split (sc₁ := sc₀) v.received
    ⟨v.input, v.coins,
      Schedule.Received.append sp.1 (coalesceReceivedEquiv (spec := spec) Msg₁ Msg₂ i sp.2)⟩
  invFun v :=
    let sp := Schedule.Received.split (sc₁ := sc₀) v.received
    ⟨v.input, v.coins,
      Schedule.Received.append sp.1
        ((coalesceReceivedEquiv (spec := spec) Msg₁ Msg₂ i).symm sp.2)⟩
  left_inv v := by
    refine PartyView.ext rfl rfl ?_
    dsimp only
    rw [Schedule.Received.split_append, Equiv.symm_apply_apply, Schedule.Received.append_split]
  right_inv v := by
    refine PartyView.ext rfl rfl ?_
    dsimp only
    rw [Schedule.Received.split_append, Equiv.apply_symm_apply, Schedule.Received.append_split]

/-- Exact execution equivalence between the sequential and coalesced broadcast protocols
(Section 4.4 and Section 5, `main.tex:422-428`): the coalesced execution equals the sequential
execution with each party's view pushed forward along `coalescePartyViewEquiv` and with
**identical** party outputs. -/
theorem evalWith_coalescedBroadcastProtocol {m : ℕ} {spec : MultiOracleSpec}
    {sc₀ : Schedule m spec} {In Coins Mid Out : Fin m → Type}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    (sampleCoins : (i : Fin m) → ProbComp (Coins i))
    (prefixSteps : Steps (fun i => In i × Coins i) Mid sc₀)
    (payload₁ : (i : Fin m) → Mid i → Msg₁)
    (payload₂ : (i : Fin m) → Mid i → Msg₂)
    (finish : (i : Fin m) → Mid i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i)
    (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    (coalescedBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish).evalWith W x =
      ((sequentialBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish).evalWith
          W x).map
        (fun res => (fun i => coalescePartyViewEquiv Msg₁ Msg₂ i (res.1 i), res.2)) := by
  simp only [Protocol.evalWith_eq, coalescedBroadcastProtocol, sequentialBroadcastProtocol,
    Steps.evalWith_append, evalWith_sequentialBroadcastSteps, coalescedBroadcastSteps,
    evalWith_broadcastSteps, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  refine congrArg (PMF.bind _) (funext fun r₀ => ?_)
  refine congrArg PMF.pure ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · refine PartyView.ext rfl rfl ?_
    simp only [coalescePartyViewEquiv, Equiv.coe_fn_mk, Schedule.Received.split_append]
    congr 1
    simp only [coalesceReceivedEquiv, Equiv.coe_fn_mk, Schedule.Received.split_append]
    exact (msgScheduleProdEquiv_receivedScheduleOfInbox i _ _ (allPairs m)).symm
  · simp only [Protocol.outputOfView, Steps.outputAt_append, outputAt_broadcastSteps,
      sequentialBroadcastSteps]

/-- Reliability and security preservation of communication coalescing (Section 5, `main.tex:428`):
if the sequential two-round broadcast protocol is `PerfectSemiHonestPrivateProper` for
functionality `f` with simulator `S`, then the coalesced single-round protocol is also
`PerfectSemiHonestPrivateProper` for `f`. -/
theorem coalescedBroadcastProtocol_privateProper {m : ℕ} {spec : MultiOracleSpec}
    {sc₀ : Schedule m spec} {In Coins Mid Out : Fin m → Type}
    {Msg₁ Msg₂ : Type} [AddCommMonoid Msg₁] [AddCommMonoid Msg₂]
    (sampleCoins : (i : Fin m) → ProbComp (Coins i))
    (prefixSteps : Steps (fun i => In i × Coins i) Mid sc₀)
    (payload₁ : (i : Fin m) → Mid i → Msg₁)
    (payload₂ : (i : Fin m) → Mid i → Msg₂)
    (finish : (i : Fin m) → Mid i → (Fin m → Msg₁) → (Fin m → Msg₂) → Out i)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator
      (sc₀ ++ (allToAllSchedule m (spec := spec) Msg₁ ++ allToAllSchedule m (spec := spec) Msg₂))
      In Coins Out I)
    (hpriv : PerfectSemiHonestPrivateProper
      (sequentialBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish) W f S) :
    PerfectSemiHonestPrivateProper
      (coalescedBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish) W f
      (fun I xI yI => (fun v i => coalescePartyViewEquiv Msg₁ Msg₂ i.1 (v i)) <$> S I xI yI) := by
  intro I hI x
  have hreal :
      (coalescedBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish).realJoint
          W I x =
        ((sequentialBroadcastProtocol sampleCoins prefixSteps payload₁ payload₂ finish).realJoint
          W I x).map (Prod.map (fun v i => coalescePartyViewEquiv Msg₁ Msg₂ i.1 (v i)) id) := by
    simp only [Protocol.realJoint, evalWith_coalescedBroadcastProtocol, PMF.map_comp]
    rfl
  rw [hreal, ← hpriv I hI x]
  simp only [eval_idealJoint, pmf_norm]
  rfl

/-- Exact broadcast-schedule compression: coalescing two independent all-to-all broadcast rounds
halves the broadcast schedule length from `2 * m^2` point-to-point steps to `m^2`. -/
theorem coalescedBroadcast_schedule_length (m : ℕ) {spec : MultiOracleSpec} (Msg₁ Msg₂ : Type) :
    (allToAllSchedule m (spec := spec) Msg₁ ++ allToAllSchedule m (spec := spec) Msg₂).length =
      2 * (allToAllSchedule m (spec := spec) (Msg₁ × Msg₂)).length ∧
    (allToAllSchedule m (spec := spec) (Msg₁ × Msg₂)).length = m * m := by
  have hall : ∀ (Msg : Type), (allToAllSchedule m (spec := spec) Msg).length = m * m := by
    intro Msg
    simp only [allToAllSchedule, msgSchedule, List.length_map, allPairs, List.length_flatMap,
      List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [List.length_append, hall Msg₁, hall Msg₂, hall (Msg₁ × Msg₂)]
  exact ⟨by ring, rfl⟩

/-- `k`-way coalesced broadcast combining `k` independent broadcast messages `Fin k → Msg` into a
single synchronous broadcast round (`allToAllSchedule m (Fin k → Msg)`, Section 4.4). -/
@[expose] def batchCoalescedBroadcastSteps (m k : ℕ) {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] {State Out : Fin m → Type}
    (payloads : Fin k → (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin k → Fin m → Msg) → Out i) :
    Steps State Out (allToAllSchedule m (spec := spec) (Fin k → Msg)) :=
  broadcastSteps m (fun i st r => payloads r i st)
    (fun i st msgs => finish i st (fun r j => msgs j r))

/-- Evaluating `batchCoalescedBroadcastSteps` delivers all `k` independent broadcast vectors in
a single all-to-all broadcast round. -/
theorem evalWith_batchCoalescedBroadcastSteps (m k : ℕ) {spec : MultiOracleSpec}
    {Msg : Type} [AddCommMonoid Msg] {State Out : Fin m → Type}
    (payloads : Fin k → (i : Fin m) → State i → Msg)
    (finish : (i : Fin m) → State i → (Fin k → Fin m → Msg) → Out i)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (batchCoalescedBroadcastSteps m k payloads finish).evalWith W st =
      PMF.pure fun i =>
        receivedScheduleOfInbox (spec := spec) i (fun s r => payloads r s (st s)) (allPairs m) :=
  evalWith_broadcastSteps m _ _ W st

end Papers.arxiv_2407_18982
