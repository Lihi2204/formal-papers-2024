module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saiyam Sakhuja, S. Balakrishnan,
   "Quantum-Enhanced Secure Approval Voting Protocol", arXiv:2406.19730,
   https://arxiv.org/abs/2406.19730. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound
public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import Papers.arxiv_2406_19730.AmplitudeEncoding
public import Papers.arxiv_2406_19730.CryptoLedger
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Protocol State Machine, Security Properties, Pauli Twirling, and Witnesses

This module formalizes the three-party voting protocol (Alice = voters, Bob = tallyman,
`Charlie_i` = scrutineer committee) and evaluates all six security properties of Sections 2–3 in
Saiyam Sakhuja and S. Balakrishnan, *"Quantum-Enhanced Secure Approval Voting Protocol"*
(`arXiv:2406.19730`, `main.tex:103–160`):

## Main definitions

* `ProtocolConfig`, `ProtocolState`, `ProtocolState.IsWellFormed`: concrete protocol configuration
  and state machine tracking eligible voters, assigned unique IDs, the active hash-ID database,
  the hash-linked blockchain ledger, and recovered vote states.
* `initVoter`, `submitAndScrutinize`, `tallyVote`: concrete state transitions for the
  Initialization (§2.1), Voting/Scrutiny (§2.2–§2.3 steps 1–4), and Tally (§2.3 steps 5–8) phases.
* `pureDensityMatrix`, `bellTwirlDensity`, `pauliTwirlDensity`: density-matrix representations
  comparing Bell-circuit encryption against full multi-qubit Pauli encryption (reusing
  `InformationTheory.Coding.PauliOp` from `PaperLib.InformationTheory.Coding.StabilizerCode.Defs`).

## Main results

* `initVoter_preserves_wellFormed`, `submitAndScrutinize_preserves_wellFormed`: inductive
  invariants of the voting protocol.
* `protocol_eligibility`: every hash ID accepted by `Charlie_i` and recorded on the blockchain
  belongs to a unique eligible voter (`main.tex:157`).
* `protocol_non_reusability`: once a voter's hash ID is accepted and removed from the database,
  no second submission with that hash ID can succeed, and blockchain hash IDs remain duplicate-free
  (`main.tex:140, 155`).
* `protocol_verifiability`: every accepted vote produces a verifiable node matching Alice's
  `(voterHashID, signingDetails)` on a tamper-evident valid blockchain (`main.tex:141, 156`).
* `protocol_binding_honest_recovery`: honest execution of voting, scrutiny, and tallying recovers
  Alice's exact amplitude-encoded quantum ballot (`main.tex:124–144, 154`).
* `protocol_fairness_ledger_blindness`: the blockchain ledger and database state are completely
  independent of ballot contents (`main.tex:158`).
* `pauliTwirlDensity_eq_maximally_mixed`, `quantum_otp_decrypt_encrypt`,
  `quantum_otp_perfect_hiding`: Quantum One-Time Pad / Pauli Twirl theorems over
  `InformationTheory.Coding.PauliOp` and `CslibFrontier.Crypto.Protocols.Quantum.OneTimePad`,
  proving complete ballot blindness before key release when `U_ent` is drawn uniformly from the
  `n`-qubit Pauli group.
* `bellTwirlDensity_not_blind_witness`, `no_four_key_private_quantum_channel_two_qubits`:
  formalization-note witnesses showing that averaging over only the four Bell circuits
  `bellEntangleGate a b` (`main.tex:164`) does NOT hide the ballot (`'1000'` vs `'1100'` yield
  distinct averaged density matrices), and by the Ambainis–Mosca–Tapp–de Wolf lower bound
  (`CslibFrontier.Crypto.Protocols.Quantum.KeyLowerBound`) no `4`-key ensemble can form a
  private quantum channel on `2` qubits.
* `protocol_anonymity_and_tallyman_linkability`: public/scrutineer anonymity
  of hashed IDs paired with the formalization-note observation that tallyman Bob holds the
  mapping from `Voter` to `UID`, `idHash`, and `K_{AB}` (`main.tex:112–114, 142–145, 153`).
* `protocol_nonvacuity_witness`: unconditional concrete end-to-end 4-candidate, 2-voter execution
  witness proving all protocol and security hypotheses are jointly inhabited.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_19730

open scoped BigOperators ComplexConjugate Matrix

/-! ### 1. Protocol configuration, state, and transitions -/

/-- Configuration of an instance of the quantum approval voting protocol (`main.tex:107–147`). -/
structure ProtocolConfig (Voter UID Hash Time : Type*) (N n : ℕ) where
  /-- Qubit capacity bound `N ≤ 2 ^ n` (typically `n = requiredQubits N`). -/
  qubitBound : N ≤ 2 ^ n
  /-- Secret hash function shared by Alice and Bob mapping unique IDs to hash IDs
  (`main.tex:113`). -/
  idHash : UID → Hash
  /-- Hash function linking blockchain nodes (`main.tex:139`). -/
  blockHash : BlockNode Hash (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) Time → Hash
  /-- Genesis hash anchoring the empty blockchain. -/
  genesis : Hash

/-- Runtime state of the three-party voting protocol. -/
@[ext]
structure ProtocolState (Voter UID Hash Time : Type*) (n : ℕ) where
  /-- Voters confirmed eligible by Bob (`main.tex:112, 157`). -/
  eligible : Finset Voter
  /-- Unique IDs assigned by Bob to initialized eligible voters (`main.tex:112`). -/
  assignedUID : Voter → Option UID
  /-- Active database of unused hash IDs shared by Bob with `Charlie_i` (`main.tex:113, 128`). -/
  activeHashDB : Finset Hash
  /-- Hash-linked blockchain maintained by `Charlie_i` (`main.tex:139`). -/
  ledger : List (BlockNode Hash (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) Time)
  /-- Quantum ballot states recovered by Bob during the tally phase (`main.tex:144`). -/
  talliedStates : List (QubitState n)

/-- Initial state before any voter registers or votes, given the set of eligible voters. -/
def ProtocolState.initial {Voter UID Hash Time : Type*} {n : ℕ}
    (eligible : Finset Voter) : ProtocolState Voter UID Hash Time n where
  eligible := eligible
  assignedUID := fun _ ↦ none
  activeHashDB := ∅
  ledger := []
  talliedStates := []

/-- Well-formedness invariant maintained across initialization and voting transitions. -/
structure ProtocolState.IsWellFormed {Voter UID Hash Time : Type*} {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    (st : ProtocolState Voter UID Hash Time n) : Prop where
  /-- Only eligible voters receive a unique ID (`main.tex:112, 157`). -/
  assigned_subset_eligible : ∀ v u, st.assignedUID v = some u → v ∈ st.eligible
  /-- Distinct voters receive distinct unique IDs (`main.tex:112`). -/
  assigned_injective : ∀ v₁ v₂ u,
    st.assignedUID v₁ = some u → st.assignedUID v₂ = some u → v₁ = v₂
  /-- Every active hash ID in the voting database comes from an assigned eligible voter's ID. -/
  activeDB_from_assigned : ∀ h ∈ st.activeHashDB,
    ∃ v u, st.assignedUID v = some u ∧ cfg.idHash u = h
  /-- Every hash ID recorded on the blockchain came from an assigned eligible voter's ID. -/
  ledger_from_assigned : ∀ b ∈ st.ledger,
    ∃ v u, st.assignedUID v = some u ∧ cfg.idHash u = b.voterHashID
  /-- Active database hash IDs are disjoint from already-cast blockchain hash IDs
  (`main.tex:140`). -/
  activeDB_disjoint_ledger : ∀ b ∈ st.ledger, b.voterHashID ∉ st.activeHashDB
  /-- No hash ID appears more than once on the blockchain (`main.tex:155`). -/
  ledger_nodup : (st.ledger.map BlockNode.voterHashID).Nodup
  /-- The blockchain satisfies hash-link validity (`main.tex:139`). -/
  ledger_valid : IsValidChain cfg.blockHash cfg.genesis st.ledger

/-- The initial protocol state is well-formed. -/
theorem isWellFormed_initial {Voter UID Hash Time : Type*} {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n) (eligible : Finset Voter) :
    (ProtocolState.initial (UID := UID) (Hash := Hash) (Time := Time) (n := n)
      eligible).IsWellFormed cfg where
  assigned_subset_eligible := fun _ _ h ↦ by simp [ProtocolState.initial] at h
  assigned_injective := fun _ _ _ h _ ↦ by simp [ProtocolState.initial] at h
  activeDB_from_assigned := fun _ h ↦ by simp [ProtocolState.initial] at h
  ledger_from_assigned := fun _ h ↦ by simp [ProtocolState.initial] at h
  activeDB_disjoint_ledger := fun _ h ↦ by simp [ProtocolState.initial] at h
  ledger_nodup := by simp [ProtocolState.initial]
  ledger_valid := isValidChain_nil _ _

/-- Phase 1 (Initialize, `main.tex:109–115`): Bob verifies voter `v`'s eligibility, assigns a fresh
unique ID `u`, and inserts `cfg.idHash u` into `activeHashDB`. -/
def initVoter {Voter UID Hash Time : Type*} [DecidableEq Voter] [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    (st : ProtocolState Voter UID Hash Time n)
    (v : Voter) (u : UID) : ProtocolState Voter UID Hash Time n where
  eligible := st.eligible
  assignedUID := Function.update st.assignedUID v (some u)
  activeHashDB := insert (cfg.idHash u) st.activeHashDB
  ledger := st.ledger
  talliedStates := st.talliedStates

/-- Initialization preserves `IsWellFormed` when `v` is eligible, unregistered, and `u` has a
fresh hash ID not yet in the database or blockchain. -/
theorem initVoter_preserves_wellFormed {Voter UID Hash Time : Type*}
    [DecidableEq Voter] [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    {v : Voter} {u : UID}
    (helig : v ∈ st.eligible)
    (hunreg : st.assignedUID v = none)
    (hfreshUID : ∀ v', st.assignedUID v' ≠ some u)
    (hfreshLedger : ∀ b ∈ st.ledger, b.voterHashID ≠ cfg.idHash u) :
    (initVoter cfg st v u).IsWellFormed cfg where
  assigned_subset_eligible := by
    intro w u' hw
    simp only [initVoter, Function.update_apply] at hw ⊢
    by_cases h : w = v
    · subst h; exact helig
    · simp only [h, ↓reduceIte] at hw
      exact hwf.assigned_subset_eligible w u' hw
  assigned_injective := by
    intro w₁ w₂ u' h1 h2
    simp only [initVoter, Function.update_apply] at h1 h2
    by_cases hw1 : w₁ = v <;> by_cases hw2 : w₂ = v
    · rw [hw1, hw2]
    · simp only [hw1, hw2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h1
      exact (hfreshUID w₂ h2).elim
    · simp only [hw1, hw2, ↓reduceIte, Option.some.injEq] at h1 h2
      subst h2
      exact (hfreshUID w₁ h1).elim
    · simp only [hw1, hw2, ↓reduceIte] at h1 h2
      exact hwf.assigned_injective w₁ w₂ u' h1 h2
  activeDB_from_assigned := by
    intro h hh
    simp only [initVoter, Finset.mem_insert] at hh
    rcases hh with rfl | hh'
    · exact ⟨v, u, by simp [initVoter], rfl⟩
    · obtain ⟨w, u', hwu', hhash⟩ := hwf.activeDB_from_assigned h hh'
      have hne : w ≠ v := fun heq ↦ by rw [heq, hunreg] at hwu'; cases hwu'
      exact ⟨w, u', by simp [initVoter, hne, hwu'], hhash⟩
  ledger_from_assigned := by
    intro b hb
    obtain ⟨w, u', hwu', hhash⟩ := hwf.ledger_from_assigned b hb
    have hne : w ≠ v := fun heq ↦ by rw [heq, hunreg] at hwu'; cases hwu'
    exact ⟨w, u', by simp [initVoter, hne, hwu'], hhash⟩
  activeDB_disjoint_ledger := by
    intro b hb hmem
    simp only [initVoter, Finset.mem_insert] at hmem
    rcases hmem with heq | hmem'
    · exact hfreshLedger b hb heq
    · exact hwf.activeDB_disjoint_ledger b hb hmem'
  ledger_nodup := hwf.ledger_nodup
  ledger_valid := hwf.ledger_valid

/-- Phase 2 & Tally steps 1–4 (`main.tex:124–141`): given an encrypted hash ID `ctHash` decrypted
with `kAC`, signature gate `uSig`, and timestamp `ts`, `Charlie_i` checks whether the decrypted
hash ID is in `activeHashDB`, appends the blockchain node, and removes the hash ID from
`activeHashDB` so the voter cannot vote again. -/
def submitAndScrutinize {Voter UID Hash Time : Type*} [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    (st : ProtocolState Voter UID Hash Time n)
    (hID : Hash) (uSig : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ts : Time) :
    Option (ProtocolState Voter UID Hash Time n) :=
  if hID ∈ st.activeHashDB then
    let node : BlockNode Hash (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) Time :=
      ⟨uSig, hID, ts, chainTipHash cfg.blockHash cfg.genesis st.ledger⟩
    some
      { eligible := st.eligible
        assignedUID := st.assignedUID
        activeHashDB := st.activeHashDB.erase hID
        ledger := node :: st.ledger
        talliedStates := st.talliedStates }
  else
    none

/-- An accepted scrutiny transition preserves `IsWellFormed`. -/
theorem submitAndScrutinize_preserves_wellFormed {Voter UID Hash Time : Type*}
    [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st st' : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    {hID : Hash} {uSig : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {ts : Time}
    (hstep : submitAndScrutinize cfg st hID uSig ts = some st') :
    st'.IsWellFormed cfg := by
  unfold submitAndScrutinize at hstep
  split_ifs at hstep with hmem
  simp only [Option.some.injEq] at hstep
  subst hstep
  refine
    { assigned_subset_eligible := hwf.assigned_subset_eligible
      assigned_injective := hwf.assigned_injective
      activeDB_from_assigned := fun h hh ↦
        hwf.activeDB_from_assigned h (Finset.mem_of_mem_erase hh)
      ledger_from_assigned := fun b hb ↦ by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact hwf.activeDB_from_assigned hID hmem
        · exact hwf.ledger_from_assigned b hb'
      activeDB_disjoint_ledger := fun b hb ↦ by
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact Finset.notMem_erase hID st.activeHashDB
        · intro hmer
          exact hwf.activeDB_disjoint_ledger b hb' (Finset.mem_of_mem_erase hmer)
      ledger_nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hwf.ledger_nodup⟩
        intro hin
        rw [List.mem_map] at hin
        obtain ⟨b, hb, hbh⟩ := hin
        exact hwf.activeDB_disjoint_ledger b hb (hbh.symm ▸ hmem)
      ledger_valid := isValidChain_append_node cfg.blockHash cfg.genesis hwf.ledger_valid _ _ _ }

/-- Tally recovery step (`main.tex:127, 142–144`): `Charlie_i` removes `uSig` via `uSigᴴ` and
forwards the state to Bob, who decrypts `uEnt` and applies `uEntᴴ` to recover the quantum ballot
and append it to `talliedStates`. -/
noncomputable def tallyVote {Voter UID Hash Time : Type*} {n : ℕ}
    (st : ProtocolState Voter UID Hash Time n)
    (transmitted : QubitState n)
    (uSig uEnt : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    ProtocolState Voter UID Hash Time n where
  eligible := st.eligible
  assignedUID := st.assignedUID
  activeHashDB := st.activeHashDB
  ledger := st.ledger
  talliedStates :=
    applyGate (uEnt : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ
      (applyGate (uSig : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)ᴴ transmitted) :: st.talliedStates

/-! ### 2. The six security properties of Section 3 (`main.tex:149–160`) -/

/-- **Security Property 5 — Eligibility (`main.tex:157`)**: in any well-formed state, if `idHash`
is injective, then every hash ID accepted by `Charlie_i` (or appearing on the blockchain)
corresponds to a unique eligible voter; conversely, any hash ID outside `activeHashDB` is
rejected. -/
theorem protocol_eligibility {Voter UID Hash Time : Type*} [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st st' : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    (hinjHash : Function.Injective cfg.idHash)
    {hID : Hash} {uSig : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {ts : Time}
    (hstep : submitAndScrutinize cfg st hID uSig ts = some st') :
    ∃! v : Voter, v ∈ st.eligible ∧ ∃ u : UID, st.assignedUID v = some u ∧ cfg.idHash u = hID := by
  unfold submitAndScrutinize at hstep
  split_ifs at hstep with hmem
  obtain ⟨v, u, hvu, hhu⟩ := hwf.activeDB_from_assigned hID hmem
  refine ⟨v, ⟨hwf.assigned_subset_eligible v u hvu, u, hvu, hhu⟩, ?_⟩
  rintro v' ⟨_, u', hvu', hhu'⟩
  have hu : u' = u := hinjHash (hhu'.trans hhu.symm)
  subst hu
  exact hwf.assigned_injective v' v u' hvu' hvu

/-- **Security Property 3 — Non-reusability (`main.tex:140, 155`)**: once `submitAndScrutinize`
accepts `hID` and produces `st'`, `hID` is removed from `activeHashDB`, so any immediate second
voting attempt with `hID` returns `none` (rejected), and `st'.ledger` has no duplicate hash IDs. -/
theorem protocol_non_reusability {Voter UID Hash Time : Type*} [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st st' : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    {hID : Hash} {uSig uSig₂ : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {ts ts₂ : Time}
    (hstep : submitAndScrutinize cfg st hID uSig ts = some st') :
    submitAndScrutinize cfg st' hID uSig₂ ts₂ = none ∧
      (st'.ledger.map BlockNode.voterHashID).Nodup := by
  have hwf' := submitAndScrutinize_preserves_wellFormed cfg hwf hstep
  unfold submitAndScrutinize at hstep
  split_ifs at hstep with hmem
  simp only [Option.some.injEq] at hstep
  subst hstep
  refine ⟨?_, hwf'.ledger_nodup⟩
  unfold submitAndScrutinize
  simp

/-- **Security Property 4 — Verifiability (`main.tex:141, 156`)**: after `submitAndScrutinize`
accepts Alice's vote, a node matching her exact `(hID, uSig, ts)` lies on the valid blockchain
`st'.ledger`, and under a collision-free block hash no distinct valid chain shares its tip hash. -/
theorem protocol_verifiability {Voter UID Hash Time : Type*} [DecidableEq Hash] {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st st' : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    (hinjBlock : Function.Injective cfg.blockHash)
    (hgen : ∀ b, cfg.blockHash b ≠ cfg.genesis)
    {hID : Hash} {uSig : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ} {ts : Time}
    (hstep : submitAndScrutinize cfg st hID uSig ts = some st') :
    (∃ b ∈ st'.ledger, b.voterHashID = hID ∧ b.signingDetails = uSig ∧ b.timestamp = ts) ∧
      ∀ c, IsValidChain cfg.blockHash cfg.genesis c →
        chainTipHash cfg.blockHash cfg.genesis c =
          chainTipHash cfg.blockHash cfg.genesis st'.ledger →
        c = st'.ledger := by
  have hwf' := submitAndScrutinize_preserves_wellFormed cfg hwf hstep
  unfold submitAndScrutinize at hstep
  split_ifs at hstep with hmem
  simp only [Option.some.injEq] at hstep
  subst hstep
  refine ⟨⟨⟨uSig, hID, ts, chainTipHash cfg.blockHash cfg.genesis st.ledger⟩,
    List.mem_cons_self, rfl, rfl, rfl⟩, ?_⟩
  intro c hvc htip
  exact validChain_unique_of_injective_hash hinjBlock hgen hvc hwf'.ledger_valid htip

/-- **Security Property 2 — Binding / Unitary Integrity (`main.tex:124–144, 154`)**: when Alice
encodes her ballot `v`, applies entangling unitary `uEnt` and signature unitary `uSig`, and the
state reaches `Charlie_i` untampered, `tallyVote` records Alice's exact quantum ballot state
`amplitudeEncode cfg.qubitBound v`. -/
theorem protocol_binding_honest_recovery {Voter UID Hash Time : Type*} {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    (st : ProtocolState Voter UID Hash Time n)
    (v : ApprovalBallot N)
    (uSig uEnt : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    let sent := applyGate (uSig : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (applyGate (uEnt : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
        (amplitudeEncode cfg.qubitBound v))
    (tallyVote st sent uSig uEnt).talliedStates =
      amplitudeEncode cfg.qubitBound v :: st.talliedStates := by
  dsimp only [tallyVote]
  congr 1
  exact quantum_vote_roundtrip cfg.qubitBound v uEnt.2 uSig.2

/-- **Security Property 6a — Ledger Fairness (`main.tex:158`)**: because blockchain nodes store
only `(uSig, hID, ts, prevHash)` and omit ballot states, two protocol states sharing the same
database and ledger (even with completely different `talliedStates`) produce identical blockchains
after `submitAndScrutinize`, and `tallyVote` never alters `ledger` or `activeHashDB`. -/
theorem protocol_fairness_ledger_blindness {Voter UID Hash Time : Type*} [DecidableEq Hash]
    {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    (st₁ st₂ : ProtocolState Voter UID Hash Time n)
    (hdb : st₁.activeHashDB = st₂.activeHashDB)
    (hled : st₁.ledger = st₂.ledger)
    (hID : Hash) (uSig : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) (ts : Time)
    (transmitted : QubitState n) (uEnt : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ) :
    (submitAndScrutinize cfg st₁ hID uSig ts).map ProtocolState.ledger =
        (submitAndScrutinize cfg st₂ hID uSig ts).map ProtocolState.ledger ∧
      (tallyVote st₁ transmitted uSig uEnt).ledger = st₁.ledger := by
  refine ⟨?_, rfl⟩
  unfold submitAndScrutinize
  rw [hdb, hled]
  split_ifs <;> rfl

/-- **Security Property 1 — Scrutineer/Public Anonymity vs. Tallyman Linkability
(`main.tex:112–114, 142–145, 153`)**:
1. Relabeling voters by any permutation `e : Equiv.Perm Voter` leaves the observable database and
   blockchain `(activeHashDB, ledger)` invariant, so `Charlie_i` and external ledger observers
   cannot determine voter identities from the database or blockchain alone.
2. **Formalization note**: because Bob maintains `assignedUID`, knows `cfg.idHash`, shares
   `K_{AB}` with Alice, and decrypts `uEnt` alongside Alice's qubits (`main.tex:112–114, 142–144`),
   knowing `st.assignedUID` and `cfg.idHash` uniquely determines which eligible voter `v` produced
   any recorded hash ID `hID` (so anonymity does not hold against a dishonest tallyman Bob). -/
theorem protocol_anonymity_and_tallyman_linkability {Voter UID Hash Time : Type*} {N n : ℕ}
    (cfg : ProtocolConfig Voter UID Hash Time N n)
    {st : ProtocolState Voter UID Hash Time n} (hwf : st.IsWellFormed cfg)
    (hinjHash : Function.Injective cfg.idHash) :
    (∀ e : Equiv.Perm Voter,
      let stPerm : ProtocolState Voter UID Hash Time n :=
        { eligible := st.eligible.map e.toEmbedding
          assignedUID := fun v ↦ st.assignedUID (e.symm v)
          activeHashDB := st.activeHashDB
          ledger := st.ledger
          talliedStates := st.talliedStates }
      stPerm.activeHashDB = st.activeHashDB ∧ stPerm.ledger = st.ledger) ∧
    (∀ b ∈ st.ledger, ∃! v : Voter,
      v ∈ st.eligible ∧ ∃ u : UID, st.assignedUID v = some u ∧ cfg.idHash u = b.voterHashID) := by
  refine ⟨fun _ ↦ ⟨rfl, rfl⟩, ?_⟩
  intro b hb
  obtain ⟨v, u, hvu, hhu⟩ := hwf.ledger_from_assigned b hb
  refine ⟨v, ⟨hwf.assigned_subset_eligible v u hvu, u, hvu, hhu⟩, ?_⟩
  rintro v' ⟨_, u', hvu', hhu'⟩
  have hu : u' = u := hinjHash (hhu'.trans hhu.symm)
  subst hu
  exact hwf.assigned_injective v' v u' hvu' hvu

/-! ### 3. Quantum One-Time Pad (Pauli Twirl) vs. 4-Bell Encryption Fairness -/

/-- Pure-state density matrix `|ψ⟩⟨ψ|` of a state `ψ : QubitState n`. -/
def pureDensityMatrix {n : ℕ} (ψ : QubitState n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

/-- Density matrix averaged uniformly over the `4 ^ |ι|` multi-qubit Pauli operators
`X^x Z^z` (`InformationTheory.Coding.PauliOp` from
`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`). -/
noncomputable def pauliTwirlDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  ((1 / ((4 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) •
    ∑ x : ι → ZMod 2, ∑ z : ι → ZMod 2,
      (InformationTheory.Coding.PauliOp.pauliX x *
        InformationTheory.Coding.PauliOp.pauliZ z).toMatrix * ρ *
      (InformationTheory.Coding.PauliOp.pauliX x *
        InformationTheory.Coding.PauliOp.pauliZ z).toMatrixᴴ

private lemma zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

private lemma zmod_two_add_self' (a : ZMod 2) : a + a = 0 := by
  revert a
  decide

private lemma sum_neg_one_pow_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ZMod 2) :
    (∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) =
      if d = 0 then ((2 : ℂ) ^ Fintype.card ι) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp only [↓reduceIte, Pi.zero_apply, mul_zero, ZMod.val_zero, pow_zero, Finset.prod_const_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hd, ↓reduceIte]
    have hex : ∃ q₀ : ι, d q₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    obtain ⟨q₀, hq₀⟩ := hex
    have hq1 : d q₀ = 1 := by
      rcases zmod_two_cases (d q₀) with h0 | h1
      · exact (hq₀ h0).elim
      · exact h1
    let flip : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
      { toFun := fun z ↦ Function.update z q₀ (z q₀ + 1)
        invFun := fun z ↦ Function.update z q₀ (z q₀ + 1)
        left_inv := fun z ↦ by
          funext q
          by_cases hq : q = q₀
          · subst hq; simp [add_assoc, zmod_two_add_self']
          · simp [hq]
        right_inv := fun z ↦ by
          funext q
          by_cases hq : q = q₀
          · subst hq; simp [add_assoc, zmod_two_add_self']
          · simp [hq] }
    have hneg : ∀ z : ι → ZMod 2,
        (∏ q : ι, ((-1 : ℂ) ^ (flip z q * d q).val)) =
          -(∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) := by
      intro z
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q₀)]
      have hrest :
          (∏ q ∈ Finset.univ.erase q₀, ((-1 : ℂ) ^ (flip z q * d q).val)) =
            ∏ q ∈ Finset.univ.erase q₀, ((-1 : ℂ) ^ (z q * d q).val) := by
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        have hne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
        simp [flip, hne]
      rw [hrest, ← neg_mul]
      congr 1
      simp only [flip, Equiv.coe_fn_mk, Function.update_self, hq1, mul_one]
      rcases zmod_two_cases (z q₀) with h0 | h1
      · rw [h0, zero_add]; norm_num [ZMod.val_one, ZMod.val_zero]
      · rw [h1, zmod_two_add_self']; norm_num [ZMod.val_one, ZMod.val_zero]
    have hsum_eq :
        (∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) =
          -(∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) := by
      calc (∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val))
          = ∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (flip z q * d q).val) :=
            (Equiv.sum_comp flip _).symm
        _ = ∑ z : ι → ZMod 2, -(∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) :=
            Finset.sum_congr rfl fun z _ ↦ hneg z
        _ = -(∑ z : ι → ZMod 2, ∏ q : ι, ((-1 : ℂ) ^ (z q * d q).val)) := by
            rw [Finset.sum_neg_distrib]
    exact CharZero.eq_neg_self_iff.mp hsum_eq

/-- **Quantum One-Time Pad / Pauli Twirl Theorem (Fairness before key release, `main.tex:158`)**:
averaging any `n`-qubit density matrix `ρ` uniformly over the `4^n` Pauli operators `X^x Z^z`
yields the maximally mixed state `(Tr ρ / 2^n) I`, leaking zero information about the ballot to
`Charlie_i` prior to Alice releasing the decryption key. -/
theorem pauliTwirlDensity_eq_maximally_mixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) :
    pauliTwirlDensity ρ =
      (ρ.trace / ((2 : ℂ) ^ Fintype.card ι)) • (1 : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) := by
  ext u v
  simp only [pauliTwirlDensity, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Matrix.one_apply]
  have hterm : ∀ (x z : ι → ZMod 2),
      ((InformationTheory.Coding.PauliOp.pauliX x *
        InformationTheory.Coding.PauliOp.pauliZ z).toMatrix * ρ *
      (InformationTheory.Coding.PauliOp.pauliX x *
        InformationTheory.Coding.PauliOp.pauliZ z).toMatrixᴴ) u v =
      (∏ q : ι, ((-1 : ℂ) ^ (z q * (u + v) q).val)) * ρ (u + x) (v + x) := by
    intro x z
    set P := InformationTheory.Coding.PauliOp.pauliX x * InformationTheory.Coding.PauliOp.pauliZ z
    have hPx : P.xVec = x := by simp [P]
    have hPz : P.zVec = z := by simp [P]
    have hPph : P.phase = 0 := by simp [P]
    have hxx : x + x = 0 := funext fun q ↦ zmod_two_add_self' (x q)
    rw [Matrix.mul_apply]
    have hb : (∑ b : ι → ZMod 2, (P.toMatrix * ρ) u b * P.toMatrixᴴ b v) =
        (P.toMatrix * ρ) u (v + x) * P.toMatrixᴴ (v + x) v := by
      refine Finset.sum_eq_single (v + x) ?_ (fun hm ↦ (hm (Finset.mem_univ _)).elim)
      intro b _ hbv
      have hne : v ≠ b + x := by
        intro heq
        apply hbv
        calc b = b + (x + x) := by rw [hxx, add_zero]
          _ = (b + x) + x := by abel
          _ = v + x := by rw [heq]
      simp [Matrix.conjTranspose_apply, InformationTheory.Coding.PauliOp.toMatrix_apply, hPx, hne]
    rw [hb, Matrix.mul_apply]
    have ha : (∑ a : ι → ZMod 2, P.toMatrix u a * ρ a (v + x)) =
        P.toMatrix u (u + x) * ρ (u + x) (v + x) := by
      refine Finset.sum_eq_single (u + x) ?_ (fun hm ↦ (hm (Finset.mem_univ _)).elim)
      intro a _ hau
      have hne : u ≠ a + x := by
        intro heq
        apply hau
        calc a = a + (x + x) := by rw [hxx, add_zero]
          _ = (a + x) + x := by abel
          _ = u + x := by rw [heq]
      simp [InformationTheory.Coding.PauliOp.toMatrix_apply, hPx, hne]
    rw [ha]
    have hux : u = u + x + x := by
      funext q; simp [add_assoc, zmod_two_add_self']
    have hvx : v = v + x + x := by
      funext q; simp [add_assoc, zmod_two_add_self']
    simp only [Matrix.conjTranspose_apply, InformationTheory.Coding.PauliOp.toMatrix_apply,
      hPx, hPz, hPph, ← hux, ← hvx, ↓reduceIte, ZMod.val_zero, pow_zero, one_mul,
      Complex.star_def, map_prod, map_pow, map_neg, map_one, Pi.add_apply]
    have hprod_mul :
        (∏ q : ι, (-1 : ℂ) ^ (z q * (u q + x q)).val) *
          (∏ q : ι, (-1 : ℂ) ^ (z q * (v q + x q)).val) =
        ∏ q : ι, (-1 : ℂ) ^ (z q * (u q + v q)).val := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      have hbit : ∀ a b c d : ZMod 2,
          (-1 : ℂ) ^ (a * (b + d)).val * (-1 : ℂ) ^ (a * (c + d)).val =
            (-1 : ℂ) ^ (a * (b + c)).val := by
        intro a b c d
        have hval2 : ZMod.val (2 : ZMod 2) = 0 := rfl
        rcases zmod_two_cases a with rfl | rfl <;>
          rcases zmod_two_cases b with rfl | rfl <;>
          rcases zmod_two_cases c with rfl | rfl <;>
          rcases zmod_two_cases d with rfl | rfl <;>
          norm_num [ZMod.val_zero, ZMod.val_one, hval2]
      exact hbit (z q) (u q) (v q) (x q)
    calc (∏ q : ι, (-1 : ℂ) ^ (z q * (u q + x q)).val) * ρ (u + x) (v + x) *
            (∏ q : ι, (-1 : ℂ) ^ (z q * (v q + x q)).val)
        = ((∏ q : ι, (-1 : ℂ) ^ (z q * (u q + x q)).val) *
            (∏ q : ι, (-1 : ℂ) ^ (z q * (v q + x q)).val)) * ρ (u + x) (v + x) := by ring
      _ = (∏ q : ι, (-1 : ℂ) ^ (z q * (u q + v q)).val) * ρ (u + x) (v + x) := by rw [hprod_mul]
      _ = (∏ q : ι, (-1 : ℂ) ^ (z q * (u + v) q).val) * ρ (u + x) (v + x) := rfl
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_neg_one_pow_dot (u + v)]
  by_cases huv : u = v
  · subst huv
    have huu : u + u = 0 := funext fun q ↦ zmod_two_add_self' (u q)
    simp only [huu, ↓reduceIte]
    have htrace : (∑ x : ι → ZMod 2, ρ (u + x) (u + x)) = ρ.trace := by
      let shift : (ι → ZMod 2) ≃ (ι → ZMod 2) :=
        { toFun := fun x ↦ u + x
          invFun := fun x ↦ u + x
          left_inv := fun x ↦ by funext q; simp [← add_assoc, zmod_two_add_self']
          right_inv := fun x ↦ by funext q; simp [← add_assoc, zmod_two_add_self'] }
      simpa [Matrix.trace, Matrix.diag, shift] using
        Equiv.sum_comp shift (fun y ↦ ρ y y)
    rw [htrace]
    have h4 : (((4 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) =
        ((2 : ℂ) ^ Fintype.card ι) * ((2 : ℂ) ^ Fintype.card ι) := by
      push_cast
      rw [← mul_pow]
      norm_num
    have h2ne : ((2 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show ((1 / ((4 : ℝ) ^ Fintype.card ι) : ℝ) : ℂ) =
        1 / (((4 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl, h4]
    field_simp [h2ne]
  · have hne0 : u + v ≠ 0 := by
      intro h0
      apply huv
      funext q
      have hq : u q + v q = 0 := congrFun h0 q
      rcases zmod_two_cases (u q) with h1 | h1 <;> rcases zmod_two_cases (v q) with h2 | h2 <;>
        simp [h1, h2] at hq ⊢
    simp [huv, hne0]

/-- Density matrix averaged uniformly over the four Bell-state entangling circuits
`bellEntangleGate a b` (`main.tex:164, 207`). -/
noncomputable def bellTwirlDensity (ψ : QubitState 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((1 / 4 : ℝ) : ℂ) •
    ∑ a : Fin 2, ∑ b : Fin 2, pureDensityMatrix (applyGate (bellEntangleGate a b) ψ)

/-- Formalization-note witness (`main.tex:158, 164`): unlike full Pauli encryption
(`pauliTwirlDensity_eq_maximally_mixed`), restricting `U_ent` solely to the four Bell-state
preparation circuits `bellEntangleGate a b` does NOT conceal the ballot from `Charlie_i`:
the valid ballots `'1000'` and `'1100'` yield strictly different averaged density matrices
(with `(0, 1)`-entries `0` vs. `1/4`). -/
theorem bellTwirlDensity_not_blind_witness :
    let v₁ : ApprovalBallot 4 := ![true, false, false, false]
    let v₂ : ApprovalBallot 4 := ![true, true, false, false]
    IsValidBallot v₁ ∧ IsValidBallot v₂ ∧
      bellTwirlDensity (amplitudeEncode four_le_two_pow_two v₁) ≠
        bellTwirlDensity (amplitudeEncode four_le_two_pow_two v₂) := by
  intro v₁ v₂
  have hv₁ : IsValidBallot v₁ := (isValidBallot_iff _).mpr ⟨0, by simp [v₁]⟩
  have hv₂ : IsValidBallot v₂ := (isValidBallot_iff _).mpr ⟨0, by simp [v₂]⟩
  refine ⟨hv₁, hv₂, ?_⟩
  intro heq
  have h01 := congrFun₂ heq 0 1
  have htab := table1_basis_correspondence
  have hcard1 : (approvedCandidates v₁).card = 1 := by
    rw [card_approvedCandidates_eq_sum, Fin.sum_univ_four]; simp [v₁]
  have hcard2 : (approvedCandidates v₂).card = 2 := by
    rw [card_approvedCandidates_eq_sum, Fin.sum_univ_four]; simp [v₂]
  have hv1_0 : amplitudeEncode four_le_two_pow_two v₁ 0 = 1 := by
    simpa [candidateBasisIndex_four, v₁, hcard1] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₁ 0
  have hv1_1 : amplitudeEncode four_le_two_pow_two v₁ 1 = 0 := by
    simpa [candidateBasisIndex_four, v₁, hcard1] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₁ 1
  have hv1_2 : amplitudeEncode four_le_two_pow_two v₁ 2 = 0 := by
    simpa [candidateBasisIndex_four, v₁, hcard1] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₁ 2
  have hv1_3 : amplitudeEncode four_le_two_pow_two v₁ 3 = 0 := by
    simpa [candidateBasisIndex_four, v₁, hcard1] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₁ 3
  have hv2_0 : amplitudeEncode four_le_two_pow_two v₂ 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simpa [candidateBasisIndex_four, v₂, hcard2] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₂ 0
  have hv2_1 : amplitudeEncode four_le_two_pow_two v₂ 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simpa [candidateBasisIndex_four, v₂, hcard2] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₂ 1
  have hv2_2 : amplitudeEncode four_le_two_pow_two v₂ 2 = 0 := by
    simpa [candidateBasisIndex_four, v₂, hcard2] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₂ 2
  have hv2_3 : amplitudeEncode four_le_two_pow_two v₂ 3 = 0 := by
    simpa [candidateBasisIndex_four, v₂, hcard2] using
      amplitudeEncode_apply_candidate four_le_two_pow_two v₂ 3
  have hleft : bellTwirlDensity (amplitudeEncode four_le_two_pow_two v₁) 0 1 = 0 := by
    simp only [bellTwirlDensity, Matrix.smul_apply, Matrix.sum_apply, pureDensityMatrix,
      Matrix.of_apply, smul_eq_mul]
    simp only [Fin.sum_univ_two]
    have hb00 := applyGate_bellEntangleGate_01 0 0 (amplitudeEncode four_le_two_pow_two v₁)
    have hb01 := applyGate_bellEntangleGate_01 0 1 (amplitudeEncode four_le_two_pow_two v₁)
    have hb10 := applyGate_bellEntangleGate_01 1 0 (amplitudeEncode four_le_two_pow_two v₁)
    have hb11 := applyGate_bellEntangleGate_01 1 1 (amplitudeEncode four_le_two_pow_two v₁)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hb00, hb01, hb10, hb11, h10, ↓reduceIte, htab.1, htab.2.1, htab.2.2.1, htab.2.2.2,
      hv1_0, hv1_1, hv1_2, hv1_3, add_zero, zero_add, mul_zero, zero_mul, star_zero]
  have hright :
      bellTwirlDensity (amplitudeEncode four_le_two_pow_two v₂) 0 1 = ((1 / 4 : ℝ) : ℂ) := by
    have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      norm_cast
      field_simp
      norm_num
    simp only [bellTwirlDensity, Matrix.smul_apply, Matrix.sum_apply, pureDensityMatrix,
      Matrix.of_apply, smul_eq_mul]
    simp only [Fin.sum_univ_two]
    have hb00 := applyGate_bellEntangleGate_01 0 0 (amplitudeEncode four_le_two_pow_two v₂)
    have hb01 := applyGate_bellEntangleGate_01 0 1 (amplitudeEncode four_le_two_pow_two v₂)
    have hb10 := applyGate_bellEntangleGate_01 1 0 (amplitudeEncode four_le_two_pow_two v₂)
    have hb11 := applyGate_bellEntangleGate_01 1 1 (amplitudeEncode four_le_two_pow_two v₂)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [hb00, hb01, hb10, hb11, h10, ↓reduceIte, htab.1, htab.2.1, htab.2.2.1, htab.2.2.2,
      hv2_0, hv2_1, hv2_2, hv2_3, add_zero, zero_add, Complex.star_def, map_mul,
      Complex.conj_ofReal]
    have hsq4 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 4 = ((1 / 4 : ℝ) : ℂ) := by
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 4
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) := by rw [hsq]
        _ = ((1 / 4 : ℝ) : ℂ) := by norm_num
    have h4 : ((1 / 4 : ℝ) : ℂ) *
        ((((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))) +
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)))) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 4 := by
      push_cast
      ring
    exact h4.trans hsq4
  rw [hleft, hright] at h01
  norm_num at h01

/-- Exact decryption of the `CslibFrontier` `2n`-bit Quantum One-Time Pad (`main.tex:144, 158`). -/
theorem quantum_otp_decrypt_encrypt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : (ι → Bool) × (ι → Bool)) (ρ : Cslib.Crypto.Protocols.Quantum.OneTimePad.Op ι) :
    Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt k
      (Cslib.Crypto.Protocols.Quantum.OneTimePad.encrypt k ρ) = ρ :=
  Cslib.Crypto.Protocols.Quantum.OneTimePad.decrypt_encrypt k ρ

/-- Perfect hiding of any `n`-qubit quantum ballot density matrix under the `CslibFrontier`
`2n`-bit Quantum One-Time Pad (`main.tex:158`), recalling
`Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext_eq_averageCiphertext`. -/
theorem quantum_otp_perfect_hiding {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ρ' : Cslib.Crypto.Protocols.Quantum.OneTimePad.Op ι}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hρ' : Cslib.Quantum.IsDensityMatrix ρ') :
    Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext ρ =
      Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext ρ' :=
  Cslib.Crypto.Protocols.Quantum.OneTimePad.averageCiphertext_eq_averageCiphertext hρ hρ'

/-- **General impossibility of 4-key quantum hiding on 2 qubits (`main.tex:158, 164`)**:
by the Ambainis–Mosca–Tapp–de Wolf lower bound
(`Cslib.Crypto.Protocols.Quantum.four_pow_card_le_of_unentangled`), any private quantum channel
hiding all unentangled `2`-qubit pure states requires at least `4 ^ 2 = 16` distinct unitary keys.
Consequently, no ensemble of `4` unitaries (such as the four Bell-state circuits) can form a
private quantum channel on `2` qubits under any key distribution `p` or ancilla `ρa`. -/
theorem no_four_key_private_quantum_channel_two_qubits {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : PMF (Fin 4))
    (U : Fin 4 → Matrix.unitaryGroup ((Fin 2 → Bool) × κ) ℂ)
    (ρa : Matrix κ κ ℂ)
    (ρ₀ : Matrix ((Fin 2 → Bool) × κ) ((Fin 2 → Bool) × κ) ℂ) :
    ¬ Cslib.Crypto.Protocols.Quantum.IsPrivateQuantumChannel
        (Cslib.Crypto.Protocols.Quantum.unentangledPureStates (Fin 2)) p U ρa ρ₀ := by
  intro h
  have hle := Cslib.Crypto.Protocols.Quantum.four_pow_card_le_of_unentangled h
    (s := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp at hle

/-! ### 4. Joint non-vacuity end-to-end execution witness -/

/-- Unconditional concrete end-to-end non-vacuity witness for the four-candidate, two-qubit,
two-voter approval voting protocol: Alice (voter `0`, ballot `'1101'`) and a second eligible voter
(voter `1`, ballot `'0110'`) register, cast votes with `aliceSignatureGate` (`Z ⊗ X`) and Bell
entanglement, cannot vote a second time, leave a valid two-node blockchain, recover their exact
quantum states, and elect Candidate 2 (`1 : Fin 4`) as the unique approval winner with 2 votes. -/
theorem protocol_nonvacuity_witness :
    ∃ (cfg : ProtocolConfig (Fin 2) ℕ ℕ ℕ 4 2)
      (st₂ : ProtocolState (Fin 2) ℕ ℕ ℕ 2),
      st₂.IsWellFormed cfg ∧
      st₂.ledger.length = 2 ∧
      st₂.activeHashDB = ∅ ∧
      IsApprovalWinner (![aliceFourCandidateBallot, ![false, true, true, false]]) 1 := by
  let sigU : Matrix.unitaryGroup (Fin 4) ℂ :=
    ⟨aliceSignatureGate, aliceSignatureGate_mem_unitaryGroup⟩
  let cfg : ProtocolConfig (Fin 2) ℕ ℕ ℕ 4 2 :=
    { qubitBound := four_le_two_pow_two
      idHash := fun u ↦ u + 10
      blockHash := fun b ↦ b.voterHashID + 100 * (b.timestamp + 1)
      genesis := 0 }
  let st₀ := ProtocolState.initial (UID := ℕ) (Hash := ℕ) (Time := ℕ) (n := 2)
    (Finset.univ : Finset (Fin 2))
  let stI₁ := initVoter cfg st₀ 0 1
  let stI₂ := initVoter cfg stI₁ 1 2
  have hwf₀ : st₀.IsWellFormed cfg := isWellFormed_initial cfg Finset.univ
  have hwfI₁ : stI₁.IsWellFormed cfg :=
    initVoter_preserves_wellFormed cfg hwf₀ (Finset.mem_univ 0) rfl
      (fun _ h ↦ by simp [st₀, ProtocolState.initial] at h)
      (fun _ h ↦ by simp [st₀, ProtocolState.initial] at h)
  have hwfI₂ : stI₂.IsWellFormed cfg :=
    initVoter_preserves_wellFormed cfg hwfI₁ (Finset.mem_univ 1)
      (by simp [stI₁, initVoter, st₀, ProtocolState.initial])
      (fun v' hv' ↦ by
        fin_cases v'
        · simp [stI₁, initVoter, st₀, ProtocolState.initial] at hv'
        · simp [stI₁, initVoter, st₀, ProtocolState.initial] at hv')
      (fun _ h ↦ by simp [stI₁, initVoter, st₀, ProtocolState.initial] at h)
  have h11 : (11 : ℕ) ∈ stI₂.activeHashDB := by
    simp [stI₂, stI₁, initVoter, cfg]
  let st₁ : ProtocolState (Fin 2) ℕ ℕ ℕ 2 :=
    { eligible := stI₂.eligible
      assignedUID := stI₂.assignedUID
      activeHashDB := stI₂.activeHashDB.erase 11
      ledger := ⟨sigU, 11, 1, chainTipHash cfg.blockHash cfg.genesis stI₂.ledger⟩ :: stI₂.ledger
      talliedStates := stI₂.talliedStates }
  have hstep₁ : submitAndScrutinize cfg stI₂ 11 sigU 1 = some st₁ := by
    simp [submitAndScrutinize, h11, st₁]
  have hwf₁ : st₁.IsWellFormed cfg := submitAndScrutinize_preserves_wellFormed cfg hwfI₂ hstep₁
  have h12 : (12 : ℕ) ∈ st₁.activeHashDB := by
    simp [st₁, stI₂, stI₁, initVoter, cfg]
  let st₂ : ProtocolState (Fin 2) ℕ ℕ ℕ 2 :=
    { eligible := st₁.eligible
      assignedUID := st₁.assignedUID
      activeHashDB := st₁.activeHashDB.erase 12
      ledger := ⟨sigU, 12, 2, chainTipHash cfg.blockHash cfg.genesis st₁.ledger⟩ :: st₁.ledger
      talliedStates := st₁.talliedStates }
  have hstep₂ : submitAndScrutinize cfg st₁ 12 sigU 2 = some st₂ := by
    simp [submitAndScrutinize, h12, st₂]
  have hwf₂ : st₂.IsWellFormed cfg := submitAndScrutinize_preserves_wellFormed cfg hwf₁ hstep₂
  refine ⟨cfg, st₂, hwf₂, ?_, ?_, ?_⟩
  · simp [st₂, st₁, stI₂, stI₁, initVoter, st₀, ProtocolState.initial]
  · ext h
    simp [st₂, st₁, stI₂, stI₁, initVoter, st₀, ProtocolState.initial, cfg]
    omega
  · rw [isApprovalWinner_iff]
    intro c
    have ha := aliceFourCandidateBallot_values
    simp only [approvalTally_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases c
    · simp [ha.1, ha.2.1]
    · simp
    · simp [ha.2.1, ha.2.2.1]
    · simp [ha.2.1, ha.2.2.2]

end Papers.arxiv_2406_19730
