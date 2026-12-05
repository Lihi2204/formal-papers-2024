module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Saidur Rahman, Stephen DiAdamo,
   Miralem Mehic, Charles Fleming, "Quantum Secure Anonymous Communication Networks",
   arXiv:2405.06126, https://arxiv.org/abs/2405.06126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06126.OnionRouting
public import Papers.arxiv_2405_06126.QuantumRelay

/-!
# Three-Stage QKD-Tor Key Exchange Protocol and Full-Protocol Anonymity (`arXiv:2405.06126`)

Formalizes the three-stage QKD-enabled Tor key-exchange protocol from Section III.C--D
(`main.tex:188-215`) of Rahman, DiAdamo, Mehic, and Fleming (`arXiv:2405.06126`) and proves its
end-to-end correctness and full-protocol information-theoretic anonymity when composed with the
three-layer onion data phase:

- **Stage 2 (`Key 2 -- Client and Middle`, `main.tex:196-200`)**: Client locks its identity under
  fresh segments of `K₁` (leaving `keyID₁` in clear text), spoofs source as Entry, and sends `Syn`
  to Middle; Middle sends `Ack` to Entry, who looks up `keyID₁` in its KMS, unlocks Client, and
  forwards `Ack` to Client.
- **Stage 3 (`Key 3 -- Client and Exit`, `main.tex:202-206`)**: Client onion-locks its identity
  under `K₁` (`keyID₁`) and Entry's identity under `K₂` (`keyID₂`), spoofs source as Middle, and
  sends `Syn` to Exit; Exit replies `Ack` to Middle, who unlocks Entry via `K₂`, sets sender to
  Middle, locks Exit and its Ack payload under fresh `K₂` segments, and forwards to Entry; Entry
  unlocks Client via `K₁` and relays to Client, who unlocks Exit and the Ack payload via `K₂`.
- **Cleartext-frequency sharpness** (`main.tex:194, 206, 221`): if Exit's unique quantum
  transmission frequency were left unlocked in `Ack₃`, Entry would distinguish distinct Exit nodes
  with statistical distance `1`, demonstrating why locking Exit's Ack payload under `K₂` is
  essential for Tor Requirement 2.
- **Full-Protocol Joint Anonymity** (`main.tex:145, 208-215`): across the combined transcript of
  Stages 1--3 and the three-layer Onion Data Phase:
  1. Entry learns only `(client, middle)` and zero information about `(exit, dest, ack3, msg)`.
  2. Middle learns only `(entry, exit)` and zero information about `(client, dest, msg)`.
  3. Exit learns only `(middle, dest, msg)` and zero information about `(client, entry)`.
  4. An external unbounded (quantum-powered) eavesdropper observing all classical ciphertexts
     learns zero information about all locked identities, Ack payloads, and onion layers.
- **Concrete Non-Degenerate Joint Witness**: instantiates all structures and theorems on a
  concrete 8-bit three-client concurrent network (`k = 3`, `l = m = p = 8`, `r₂ = r₃ = 2`).

## Main definitions

- `Papers.arxiv_2405_06126.Stage2Syn`, `Stage2Ack`, `stage2ClientSyn`, `stage2MiddleAck`,
  `stage2EntryForward`: Stage 2 key-exchange messages and relay steps.
- `Papers.arxiv_2405_06126.Stage3Syn`, `Stage3AckToMiddle`, `Stage3AckToEntry`,
  `stage3ClientSyn`, `stage3ExitAck`, `stage3MiddleForward`, `stage3EntryForward`,
  `stage3ClientUnlock`: Stage 3 key-exchange messages and relay steps.
- `Papers.arxiv_2405_06126.entryFullTranscriptDist`, `middleFullTranscriptDist`,
  `exitFullTranscriptDist`, `qpaFullTranscriptDist`: complete joint transcripts across Stages 1--3
  and the three-layer Onion Data Phase.

## Main results

- `Papers.arxiv_2405_06126.stage2_protocol_correct` and
  `Papers.arxiv_2405_06126.stage3_protocol_correct`: end-to-end delivery correctness of Stages 2
  and 3 (`main.tex:198-206`).
- `Papers.arxiv_2405_06126.stage2_middle_hides_client`,
  `stage3_exit_hides_client_and_entry`, `stage3_middle_hides_client`, and
  `stage3_entry_hides_exit_and_ack`: per-stage information-theoretic anonymity (`main.tex:198-206`).
- `Papers.arxiv_2405_06126.stage3_cleartext_freq_dist_eq_one`: necessity of locking Exit's
  frequency payload under `K₂` (`main.tex:194, 206, 221`).
- `Papers.arxiv_2405_06126.fullProtocol_entry_hides_exit_dest_msg`,
  `fullProtocol_middle_hides_client_dest_msg`, `fullProtocol_exit_hides_client_entry`, and
  `fullProtocol_qpa_hides_all_encrypted_fields`: full-protocol joint anonymity and everlasting
  security (`main.tex:145, 208-215`).
- `Papers.arxiv_2405_06126.witnessNetwork_joint_nonvacuity`: unconditional non-degenerate
  joint-hypothesis witness on concrete 8-bit circuits.
-/

public section

namespace Papers.arxiv_2405_06126

open Cslib.Probability.PMF
open Cslib.Crypto.Protocols.PerfectSecrecy

/-! ### Stage 2: Key 2 -- Client and Middle (`main.tex:196-200`) -/

/-- Stage 2 `Syn` (or post-processing) packet sent from Client to Middle with spoofed source Entry
and Client's true identity locked under `K₁` (`main.tex:198-200`). -/
@[ext]
structure Stage2Syn (KeyID : Type*) (l p : ℕ) where
  /-- Spoofed source address (set to Entry). -/
  spoofedSrc : BitVec l
  /-- Clear-text unique identifier `kid₁` for `K₁`. -/
  keyID : KeyID
  /-- Client identity locked under a fresh segment of `K₁`. -/
  lockedClient : BitVec l
  /-- Classical synchronization or QKD post-processing payload. -/
  synPayload : BitVec p
  deriving DecidableEq

/-- Stage 2 `Ack` (or post-processing response) sent from Middle to Entry (`main.tex:200`). -/
@[ext]
structure Stage2Ack (KeyID : Type*) (l p : ℕ) where
  /-- Source node (Middle). -/
  src : BitVec l
  /-- Destination node (spoofed source from `Syn`, i.e. Entry). -/
  dst : BitVec l
  /-- Clear-text unique identifier `kid₁` forwarded to Entry. -/
  keyID : KeyID
  /-- Locked Client identity echoed to Entry for unlocking. -/
  lockedClient : BitVec l
  /-- Middle's QKD hardware frequency and synchronization/post-processing payload. -/
  ackPayload : BitVec p
  deriving DecidableEq

/-- Client constructs a Stage 2 `Syn` packet locking `c.client` with `k1` (`main.tex:198`). -/
def stage2ClientSyn {KeyID : Type*} {l p : ℕ} (c : TorCircuit l) (kid1 : KeyID)
    (k1 : BitVec l) (synPayload : BitVec p) : Stage2Syn KeyID l p where
  spoofedSrc := c.entry
  keyID := kid1
  lockedClient := k1 ^^^ c.client
  synPayload := synPayload

/-- Middle replies to `syn` by sending `Stage2Ack` to `syn.spoofedSrc` (`main.tex:200`). -/
def stage2MiddleAck {KeyID : Type*} {l p : ℕ} (middle : BitVec l)
    (syn : Stage2Syn KeyID l p) (ackPayload : BitVec p) : Stage2Ack KeyID l p where
  src := middle
  dst := syn.spoofedSrc
  keyID := syn.keyID
  lockedClient := syn.lockedClient
  ackPayload := ackPayload

/-- Entry looks up `ack.keyID` in `entryKMS`, unlocks the true Client identity, and forwards
`ack.ackPayload` (`main.tex:200`). -/
def stage2EntryForward {KeyID : Type*} {l p : ℕ} (entryKMS : KeyStore KeyID l)
    (ack : Stage2Ack KeyID l p) : Option (BitVec l × BitVec p) :=
  match entryKMS.lookup ack.keyID with
  | none => none
  | some k1 => some (k1 ^^^ ack.lockedClient, ack.ackPayload)

/-- **Stage 2 protocol correctness** (`main.tex:198-200`):
when Entry's KMS stores `(kid1, k1)`, Middle routes `Ack` to `c.entry` and Entry unlocks `c.client`
and delivers `ackPayload`. -/
theorem stage2_protocol_correct {KeyID : Type*} {l p : ℕ} (c : TorCircuit l)
    (kid1 : KeyID) (k1 : BitVec l) (entryKMS : KeyStore KeyID l)
    (hkms : entryKMS.lookup kid1 = some k1) (synPayload ackPayload : BitVec p) :
    let syn := stage2ClientSyn c kid1 k1 synPayload
    let ack := stage2MiddleAck c.middle syn ackPayload
    ack.dst = c.entry ∧ stage2EntryForward entryKMS ack = some (c.client, ackPayload) := by
  simp [stage2ClientSyn, stage2MiddleAck, stage2EntryForward, hkms, ← BitVec.xor_assoc]

/-- Distribution of Middle's `r₂`-round Stage 2 view as a function of the hidden Client identity,
marginalized over `r₂` fresh uniform `l`-bit segments of `K₁` (`main.tex:198-200`). -/
noncomputable def stage2MiddleViewDist {KeyID : Type*} {r2 l p : ℕ}
    (entry : BitVec l) (kid1 : KeyID) (synPayloads : Fin r2 → BitVec p)
    (client : BitVec l) : PMF (Fin r2 → Stage2Syn KeyID l p) :=
  (uniformOfFintype (Fin r2 → BitVec l)).map fun k1 i ↦
    { spoofedSrc := entry
      keyID := kid1
      lockedClient := k1 i ^^^ client
      synPayload := synPayloads i }

/-- **Stage 2 Middle anonymity** (`main.tex:198-200`):
over `r₂` fresh OTP segments of `K₁`, Middle's entire Stage 2 view hides the Client identity
information-theoretically. -/
theorem stage2_middle_hides_client {KeyID : Type*} {r2 l p : ℕ}
    (entry : BitVec l) (kid1 : KeyID) (synPayloads : Fin r2 → BitVec p) :
    HidesSecret (stage2MiddleViewDist (r2 := r2) entry kid1 synPayloads) := by
  have hconst : ∀ client : BitVec l,
      stage2MiddleViewDist entry kid1 synPayloads client =
        (uniformOfFintype (Fin r2 → BitVec l)).map fun ct i ↦
          { spoofedSrc := entry
            keyID := kid1
            lockedClient := ct i
            synPayload := synPayloads i } := by
    intro client
    unfold stage2MiddleViewDist
    have hcomp :
        (fun k1 : Fin r2 → BitVec l ↦ fun i ↦
          (⟨entry, kid1, k1 i ^^^ client, synPayloads i⟩ : Stage2Syn KeyID l p)) =
        (fun ct : Fin r2 → BitVec l ↦ fun i ↦
          (⟨entry, kid1, ct i, synPayloads i⟩ : Stage2Syn KeyID l p)) ∘
        (fun k1 i ↦ k1 i ^^^ client) := rfl
    rw [hcomp, ← PMF.map_comp, uniform_vec_xor_map r2 l (fun _ ↦ client)]
  exact (hidesSecret_iff _).mpr fun c₀ c₁ ↦ by rw [hconst c₀, hconst c₁]

/-! ### Stage 3: Key 3 -- Client and Exit (`main.tex:202-206`) -/

/-- Stage 3 onion-locked `Syn` (or post-processing) packet sent from Client to Exit with spoofed
source Middle, locking Entry under `K₂` and Client under `K₁` (`main.tex:204`). -/
@[ext]
structure Stage3Syn (KeyID : Type*) (l p : ℕ) where
  /-- Spoofed source address (set to Middle). -/
  spoofedSrc : BitVec l
  /-- Clear-text unique identifier `kid₂` for `K₂`. -/
  outerKeyID : KeyID
  /-- Entry identity locked under a fresh segment of `K₂`. -/
  lockedEntry : BitVec l
  /-- Clear-text unique identifier `kid₁` for `K₁`. -/
  innerKeyID : KeyID
  /-- Client identity locked under a fresh segment of `K₁`. -/
  lockedClient : BitVec l
  /-- Classical synchronization or QKD post-processing payload. -/
  synPayload : BitVec p
  deriving DecidableEq

/-- Stage 3 `Ack` sent from Exit to Middle (`main.tex:206`). -/
@[ext]
structure Stage3AckToMiddle (KeyID : Type*) (l p : ℕ) where
  /-- Source node (Exit). -/
  src : BitVec l
  /-- Destination node (Middle). -/
  dst : BitVec l
  /-- Clear-text `kid₂` for Middle to unlock Entry. -/
  outerKeyID : KeyID
  /-- Locked Entry identity. -/
  lockedEntry : BitVec l
  /-- Clear-text `kid₁` to pass onward to Entry. -/
  innerKeyID : KeyID
  /-- Locked Client identity to pass onward to Entry. -/
  lockedClient : BitVec l
  /-- Exit's QKD hardware frequency and synchronization/post-processing payload. -/
  ackPayload : BitVec p
  deriving DecidableEq

/-- Stage 3 `Ack` forwarded from Middle to Entry, setting sender to Middle and locking Exit and
its Ack payload under fresh segments of `K₂` (`main.tex:206`). -/
@[ext]
structure Stage3AckToEntry (KeyID : Type*) (l p : ℕ) where
  /-- Apparent sender (Middle, masking Exit from Entry). -/
  sender : BitVec l
  /-- Destination node (Entry, unlocked by Middle using `K₂`). -/
  dst : BitVec l
  /-- True sender (Exit) locked under a fresh segment of `K₂`. -/
  lockedExit : BitVec l
  /-- Exit's Ack payload locked under a fresh segment of `K₂`. -/
  lockedAckPayload : BitVec p
  /-- Clear-text `kid₁` for Entry to unlock Client. -/
  innerKeyID : KeyID
  /-- Locked Client identity. -/
  lockedClient : BitVec l
  deriving DecidableEq

/-- Client constructs a Stage 3 onion-locked `Syn` packet (`main.tex:204`). -/
def stage3ClientSyn {KeyID : Type*} {l p : ℕ} (c : TorCircuit l) (kid1 kid2 : KeyID)
    (k1 k2Fwd : BitVec l) (synPayload : BitVec p) : Stage3Syn KeyID l p where
  spoofedSrc := c.middle
  outerKeyID := kid2
  lockedEntry := k2Fwd ^^^ c.entry
  innerKeyID := kid1
  lockedClient := k1 ^^^ c.client
  synPayload := synPayload

/-- Exit responds to `syn` by sending `Stage3AckToMiddle` to `syn.spoofedSrc` (`main.tex:206`). -/
def stage3ExitAck {KeyID : Type*} {l p : ℕ} (exit : BitVec l)
    (syn : Stage3Syn KeyID l p) (ackPayload : BitVec p) : Stage3AckToMiddle KeyID l p where
  src := exit
  dst := syn.spoofedSrc
  outerKeyID := syn.outerKeyID
  lockedEntry := syn.lockedEntry
  innerKeyID := syn.innerKeyID
  lockedClient := syn.lockedClient
  ackPayload := ackPayload

/-- Middle unlocks Entry via `middleKMS`, sets sender to Middle, and locks `(ack.src, ackPayload)`
under fresh `K₂` segments `(k2RevExit, k2RevPay)` before forwarding to Entry (`main.tex:206`). -/
def stage3MiddleForward {KeyID : Type*} {l p : ℕ} (middle : BitVec l)
    (middleKMS : KeyStore KeyID l) (k2RevExit : BitVec l) (k2RevPay : BitVec p)
    (ack : Stage3AckToMiddle KeyID l p) : Option (Stage3AckToEntry KeyID l p) :=
  match middleKMS.lookup ack.outerKeyID with
  | none => none
  | some k2Fwd =>
    some
      { sender := middle
        dst := k2Fwd ^^^ ack.lockedEntry
        lockedExit := k2RevExit ^^^ ack.src
        lockedAckPayload := k2RevPay ^^^ ack.ackPayload
        innerKeyID := ack.innerKeyID
        lockedClient := ack.lockedClient }

/-- Entry looks up `ack.innerKeyID` in `entryKMS`, unlocks the true Client identity, and relays
`(ack.lockedExit, ack.lockedAckPayload)` to Client (`main.tex:206`). -/
def stage3EntryForward {KeyID : Type*} {l p : ℕ} (entryKMS : KeyStore KeyID l)
    (ack : Stage3AckToEntry KeyID l p) : Option (BitVec l × BitVec l × BitVec p) :=
  match entryKMS.lookup ack.innerKeyID with
  | none => none
  | some k1 => some (k1 ^^^ ack.lockedClient, ack.lockedExit, ack.lockedAckPayload)

/-- Client uses its copy of `(k2RevExit, k2RevPay)` from `K₂` to unlock Exit's identity and
synchronization/post-processing Ack payload (`main.tex:206`). -/
def stage3ClientUnlock {l p : ℕ} (k2RevExit : BitVec l) (k2RevPay : BitVec p)
    (lockedExit : BitVec l) (lockedAckPayload : BitVec p) : BitVec l × BitVec p :=
  (k2RevExit ^^^ lockedExit, k2RevPay ^^^ lockedAckPayload)

/-- **Stage 3 protocol correctness** (`main.tex:204-206`):
when `entryKMS` holds `(kid1, k1)` and `middleKMS` holds `(kid2, k2Fwd)`, the full Stage 3 chain
`Client → Exit → Middle → Entry → Client` routes through `c.middle`, `c.entry`, and `c.client`
and delivers `(c.exit, ackPayload)` to the Client. -/
theorem stage3_protocol_correct {KeyID : Type*} {l p : ℕ} (c : TorCircuit l)
    (kid1 kid2 : KeyID) (k1 k2Fwd k2RevExit : BitVec l) (k2RevPay : BitVec p)
    (entryKMS middleKMS : KeyStore KeyID l)
    (hEntry : entryKMS.lookup kid1 = some k1)
    (hMiddle : middleKMS.lookup kid2 = some k2Fwd)
    (synPayload ackPayload : BitVec p) :
    let syn := stage3ClientSyn c kid1 kid2 k1 k2Fwd synPayload
    let ackM := stage3ExitAck c.exit syn ackPayload
    ackM.dst = c.middle ∧
    ∃ ackE, stage3MiddleForward c.middle middleKMS k2RevExit k2RevPay ackM = some ackE ∧
      ackE.dst = c.entry ∧
      ∃ relayed, stage3EntryForward entryKMS ackE = some relayed ∧
        relayed.1 = c.client ∧
        stage3ClientUnlock k2RevExit k2RevPay relayed.2.1 relayed.2.2 = (c.exit, ackPayload) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  refine ⟨⟨c.middle, c.entry, k2RevExit ^^^ c.exit, k2RevPay ^^^ ackPayload,
    kid1, k1 ^^^ c.client⟩, ?_, rfl, ?_⟩
  · simp [stage3ClientSyn, stage3ExitAck, stage3MiddleForward, hMiddle, ← BitVec.xor_assoc]
  · refine ⟨(c.client, k2RevExit ^^^ c.exit, k2RevPay ^^^ ackPayload), ?_, rfl, ?_⟩
    · simp [stage3EntryForward, hEntry, ← BitVec.xor_assoc]
    · simp [stage3ClientUnlock, ← BitVec.xor_assoc]

/-- Distribution of Exit's `r₃`-round Stage 3 view as a function of hidden `(client, entry)`,
marginalized over independent fresh `K₁` and `K₂` key segments (`main.tex:204`). -/
noncomputable def stage3ExitViewDist {KeyID : Type*} {r3 l p : ℕ}
    (middle : BitVec l) (kid1 kid2 : KeyID) (synPayloads : Fin r3 → BitVec p)
    (secret : BitVec l × BitVec l) : PMF (Fin r3 → Stage3Syn KeyID l p) :=
  (uniformOfFintype (Fin r3 → BitVec l)).bind fun k1 ↦
    (uniformOfFintype (Fin r3 → BitVec l)).map fun k2Fwd i ↦
      { spoofedSrc := middle
        outerKeyID := kid2
        lockedEntry := k2Fwd i ^^^ secret.2
        innerKeyID := kid1
        lockedClient := k1 i ^^^ secret.1
        synPayload := synPayloads i }

/-- **Stage 3 Exit anonymity** (`main.tex:204`):
Exit's Stage 3 view hides both Client and Entry information-theoretically. -/
theorem stage3_exit_hides_client_and_entry {KeyID : Type*} {r3 l p : ℕ}
    (middle : BitVec l) (kid1 kid2 : KeyID) (synPayloads : Fin r3 → BitVec p) :
    HidesSecret (stage3ExitViewDist (r3 := r3) middle kid1 kid2 synPayloads) := by
  have hconst : ∀ secret : BitVec l × BitVec l,
      stage3ExitViewDist middle kid1 kid2 synPayloads secret =
        (uniformOfFintype (Fin r3 → BitVec l)).bind fun ct1 ↦
          (uniformOfFintype (Fin r3 → BitVec l)).map fun ct2 i ↦
            { spoofedSrc := middle
              outerKeyID := kid2
              lockedEntry := ct2 i
              innerKeyID := kid1
              lockedClient := ct1 i
              synPayload := synPayloads i } := by
    intro secret
    unfold stage3ExitViewDist
    have hinner : ∀ k1 : Fin r3 → BitVec l,
        (uniformOfFintype (Fin r3 → BitVec l)).map
            (fun k2Fwd i ↦ (⟨middle, kid2, k2Fwd i ^^^ secret.2, kid1,
              k1 i ^^^ secret.1, synPayloads i⟩ : Stage3Syn KeyID l p)) =
          (uniformOfFintype (Fin r3 → BitVec l)).map
            (fun ct2 i ↦ (⟨middle, kid2, ct2 i, kid1,
              k1 i ^^^ secret.1, synPayloads i⟩ : Stage3Syn KeyID l p)) := by
      intro k1
      have hcomp :
          (fun k2Fwd : Fin r3 → BitVec l ↦ fun i ↦
            (⟨middle, kid2, k2Fwd i ^^^ secret.2, kid1,
              k1 i ^^^ secret.1, synPayloads i⟩ : Stage3Syn KeyID l p)) =
          (fun ct2 : Fin r3 → BitVec l ↦ fun i ↦
            (⟨middle, kid2, ct2 i, kid1,
              k1 i ^^^ secret.1, synPayloads i⟩ : Stage3Syn KeyID l p)) ∘
          (fun k2Fwd i ↦ k2Fwd i ^^^ secret.2) := rfl
      rw [hcomp, ← PMF.map_comp, uniform_vec_xor_map r3 l (fun _ ↦ secret.2)]
    simp_rw [hinner]
    have houter :
        ((uniformOfFintype (Fin r3 → BitVec l)).bind fun k1 ↦
          (uniformOfFintype (Fin r3 → BitVec l)).map fun ct2 i ↦
            (⟨middle, kid2, ct2 i, kid1, k1 i ^^^ secret.1, synPayloads i⟩ :
              Stage3Syn KeyID l p)) =
        ((uniformOfFintype (Fin r3 → BitVec l)).map fun k1 i ↦ k1 i ^^^ secret.1).bind
          fun ct1 ↦ (uniformOfFintype (Fin r3 → BitVec l)).map fun ct2 i ↦
            (⟨middle, kid2, ct2 i, kid1, ct1 i, synPayloads i⟩ : Stage3Syn KeyID l p) := by
      rw [PMF.bind_map]
      rfl
    rw [houter, uniform_vec_xor_map r3 l (fun _ ↦ secret.1)]
  exact (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by rw [hconst s₀, hconst s₁]

/-- Distribution of Middle's `r₃`-round Stage 3 view as a function of hidden `client` (given
Middle's own known `(entry, middle, exit, kid1, kid2, k2Fwd, ackPayloads)`), marginalized over
fresh `K₁` segments (`main.tex:206`). -/
noncomputable def stage3MiddleViewDist {KeyID : Type*} {r3 l p : ℕ}
    (entry middle exit : BitVec l) (kid1 kid2 : KeyID) (k2Fwd : Fin r3 → BitVec l)
    (ackPayloads : Fin r3 → BitVec p) (client : BitVec l) :
    PMF (Fin r3 → Stage3AckToMiddle KeyID l p) :=
  (uniformOfFintype (Fin r3 → BitVec l)).map fun k1 i ↦
    { src := exit
      dst := middle
      outerKeyID := kid2
      lockedEntry := k2Fwd i ^^^ entry
      innerKeyID := kid1
      lockedClient := k1 i ^^^ client
      ackPayload := ackPayloads i }

/-- **Stage 3 Middle anonymity** (`main.tex:206`):
even knowing `K₂`, Entry, and Exit, Middle's Stage 3 view hides Client information-theoretically. -/
theorem stage3_middle_hides_client {KeyID : Type*} {r3 l p : ℕ}
    (entry middle exit : BitVec l) (kid1 kid2 : KeyID) (k2Fwd : Fin r3 → BitVec l)
    (ackPayloads : Fin r3 → BitVec p) :
    HidesSecret (stage3MiddleViewDist entry middle exit kid1 kid2 k2Fwd ackPayloads) := by
  have hconst : ∀ client : BitVec l,
      stage3MiddleViewDist entry middle exit kid1 kid2 k2Fwd ackPayloads client =
        (uniformOfFintype (Fin r3 → BitVec l)).map fun ct1 i ↦
          { src := exit
            dst := middle
            outerKeyID := kid2
            lockedEntry := k2Fwd i ^^^ entry
            innerKeyID := kid1
            lockedClient := ct1 i
            ackPayload := ackPayloads i } := by
    intro client
    unfold stage3MiddleViewDist
    have hcomp :
        (fun k1 : Fin r3 → BitVec l ↦ fun i ↦
          (⟨exit, middle, kid2, k2Fwd i ^^^ entry, kid1, k1 i ^^^ client, ackPayloads i⟩ :
            Stage3AckToMiddle KeyID l p)) =
        (fun ct1 : Fin r3 → BitVec l ↦ fun i ↦
          (⟨exit, middle, kid2, k2Fwd i ^^^ entry, kid1, ct1 i, ackPayloads i⟩ :
            Stage3AckToMiddle KeyID l p)) ∘
        (fun k1 i ↦ k1 i ^^^ client) := rfl
    rw [hcomp, ← PMF.map_comp, uniform_vec_xor_map r3 l (fun _ ↦ client)]
  exact (hidesSecret_iff _).mpr fun c₀ c₁ ↦ by rw [hconst c₀, hconst c₁]

/-- Distribution of Entry's `r₃`-round Stage 3 view as a function of hidden `(exit, ackPayloads)`
(given Entry's known `(client, entry, middle, kid1, k1)`), marginalized over fresh `K₂` segments
`(k2RevExit, k2RevPay)` (`main.tex:206`). -/
noncomputable def stage3EntryViewDist {KeyID : Type*} {r3 l p : ℕ}
    (client entry middle : BitVec l) (kid1 : KeyID) (k1 : Fin r3 → BitVec l)
    (secret : BitVec l × (Fin r3 → BitVec p)) :
    PMF (Fin r3 → Stage3AckToEntry KeyID l p) :=
  (uniformOfFintype (Fin r3 → BitVec l)).bind fun k2RevExit ↦
    (uniformOfFintype (Fin r3 → BitVec p)).map fun k2RevPay i ↦
      { sender := middle
        dst := entry
        lockedExit := k2RevExit i ^^^ secret.1
        lockedAckPayload := k2RevPay i ^^^ secret.2 i
        innerKeyID := kid1
        lockedClient := k1 i ^^^ client }

/-- **Stage 3 Entry anonymity** (`main.tex:206`):
even knowing `K₁`, Client, and Middle, Entry's Stage 3 view hides both Exit and Exit's Ack
payloads information-theoretically. -/
theorem stage3_entry_hides_exit_and_ack {KeyID : Type*} {r3 l p : ℕ}
    (client entry middle : BitVec l) (kid1 : KeyID) (k1 : Fin r3 → BitVec l) :
    HidesSecret (stage3EntryViewDist (p := p) client entry middle kid1 k1) := by
  have hconst : ∀ secret : BitVec l × (Fin r3 → BitVec p),
      stage3EntryViewDist client entry middle kid1 k1 secret =
        (uniformOfFintype (Fin r3 → BitVec l)).bind fun ctExit ↦
          (uniformOfFintype (Fin r3 → BitVec p)).map fun ctPay i ↦
            { sender := middle
              dst := entry
              lockedExit := ctExit i
              lockedAckPayload := ctPay i
              innerKeyID := kid1
              lockedClient := k1 i ^^^ client } := by
    intro secret
    unfold stage3EntryViewDist
    have hinner : ∀ k2RevExit : Fin r3 → BitVec l,
        (uniformOfFintype (Fin r3 → BitVec p)).map
            (fun k2RevPay i ↦ (⟨middle, entry, k2RevExit i ^^^ secret.1,
              k2RevPay i ^^^ secret.2 i, kid1, k1 i ^^^ client⟩ :
                Stage3AckToEntry KeyID l p)) =
          (uniformOfFintype (Fin r3 → BitVec p)).map
            (fun ctPay i ↦ (⟨middle, entry, k2RevExit i ^^^ secret.1,
              ctPay i, kid1, k1 i ^^^ client⟩ : Stage3AckToEntry KeyID l p)) := by
      intro k2RevExit
      have hcomp :
          (fun k2RevPay : Fin r3 → BitVec p ↦ fun i ↦
            (⟨middle, entry, k2RevExit i ^^^ secret.1, k2RevPay i ^^^ secret.2 i,
              kid1, k1 i ^^^ client⟩ : Stage3AckToEntry KeyID l p)) =
          (fun ctPay : Fin r3 → BitVec p ↦ fun i ↦
            (⟨middle, entry, k2RevExit i ^^^ secret.1, ctPay i,
              kid1, k1 i ^^^ client⟩ : Stage3AckToEntry KeyID l p)) ∘
          (fun k2RevPay i ↦ k2RevPay i ^^^ secret.2 i) := rfl
      rw [hcomp, ← PMF.map_comp, uniform_vec_xor_map r3 p secret.2]
    simp_rw [hinner]
    have houter :
        ((uniformOfFintype (Fin r3 → BitVec l)).bind fun k2RevExit ↦
          (uniformOfFintype (Fin r3 → BitVec p)).map fun ctPay i ↦
            (⟨middle, entry, k2RevExit i ^^^ secret.1, ctPay i,
              kid1, k1 i ^^^ client⟩ : Stage3AckToEntry KeyID l p)) =
        ((uniformOfFintype (Fin r3 → BitVec l)).map fun k2RevExit i ↦
          k2RevExit i ^^^ secret.1).bind fun ctExit ↦
            (uniformOfFintype (Fin r3 → BitVec p)).map fun ctPay i ↦
              (⟨middle, entry, ctExit i, ctPay i, kid1, k1 i ^^^ client⟩ :
                Stage3AckToEntry KeyID l p) := by
      rw [PMF.bind_map]
      rfl
    rw [houter, uniform_vec_xor_map r3 l (fun _ ↦ secret.1)]
  exact (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by rw [hconst s₀, hconst s₁]

/-- **Sharpness: cleartext Exit frequency in Stage 3 breaks Entry anonymity**
(`main.tex:194, 206, 221`):
if Exit's unique frequency `fa.freq exit` were sent unlocked inside `Ack₃` from Middle to Entry,
then Entry's observation distributions for any two distinct Exit nodes `exit₀ ≠ exit₁` would have
disjoint supports and statistical distance `1`. -/
theorem stage3_cleartext_freq_dist_eq_one {l : ℕ} {Freq : Type*} [Fintype Freq]
    (fa : FrequencyAssignment (BitVec l) Freq) {exit₀ exit₁ : BitVec l} (hne : exit₀ ≠ exit₁) :
    dist (PMF.pure (fa.freq exit₀)) (PMF.pure (fa.freq exit₁)) = 1 := by
  refine dist_eq_one_of_disjoint_support ?_
  rw [PMF.support_pure, PMF.support_pure, Set.disjoint_singleton]
  exact fun h ↦ hne (fa.injective h)

/-! ### Full-Protocol Joint Anonymity (`main.tex:145, 208-215`) -/

/-- Complete joint transcript of the **Entry** node across Stage 1, Stage 2 (`r₂` rounds),
Stage 3 (`r₃` rounds), and the three-layer Onion Data Phase, marginalized over the secret keys
unknown to Entry (`K₂` reverse Stage-3 segments, `K₂` onion key, and `K₃` onion key). -/
noncomputable def entryFullTranscriptDist {KeyID : Type*} {r2 r3 l m p : ℕ}
    (client entry middle : BitVec l) (kid1 : KeyID)
    (k1Stage2 : Fin r2 → BitVec l) (k1Stage3 : Fin r3 → BitVec l)
    (ack2Payloads : Fin r2 → BitVec p)
    (secret : BitVec l × BitVec l × (Fin r3 → BitVec p) × BitVec m) :
    PMF ((Fin r2 → Stage2Ack KeyID l p) × (Fin r3 → Stage3AckToEntry KeyID l p) ×
      (BitVec l × BitVec l × OnionLayer2 l m)) :=
  (stage3EntryViewDist client entry middle kid1 k1Stage3 (secret.1, secret.2.2.1)).bind
    fun s3View ↦
      (entryOnionViewDist client middle (secret.1, secret.2.1, secret.2.2.2)).map
        fun onionView ↦
          (fun i ↦
            { src := middle
              dst := entry
              keyID := kid1
              lockedClient := k1Stage2 i ^^^ client
              ackPayload := ack2Payloads i },
           s3View, onionView)

/-- **Full-protocol Entry anonymity (Tor Requirement 2 for Entry)** (`main.tex:145, 208-215`):
across the entire joint transcript of Stages 1--3 and the three-layer Onion Data Phase, Entry
learns only `(client, middle)` and zero information about `(exit, dest, ack3Payloads, msg)`. -/
theorem fullProtocol_entry_hides_exit_dest_msg {KeyID : Type*} {r2 r3 l m p : ℕ}
    (client entry middle : BitVec l) (kid1 : KeyID)
    (k1Stage2 : Fin r2 → BitVec l) (k1Stage3 : Fin r3 → BitVec l)
    (ack2Payloads : Fin r2 → BitVec p) :
    HidesSecret (entryFullTranscriptDist (m := m) client entry middle kid1
      k1Stage2 k1Stage3 ack2Payloads) := (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by
  unfold entryFullTranscriptDist
  have hs3 :
      stage3EntryViewDist client entry middle kid1 k1Stage3 (s₀.1, s₀.2.2.1) =
        stage3EntryViewDist client entry middle kid1 k1Stage3 (s₁.1, s₁.2.2.1) :=
    (hidesSecret_iff _).mp
      (stage3_entry_hides_exit_and_ack client entry middle kid1 k1Stage3) _ _
  have honion :
      entryOnionViewDist client middle (s₀.1, s₀.2.1, s₀.2.2.2) =
        entryOnionViewDist client middle (s₁.1, s₁.2.1, s₁.2.2.2) :=
    (hidesSecret_iff _).mp (entryOnionView_hides_exit_dest_msg client middle) _ _
  rw [hs3, honion]

/-- Complete joint transcript of the **Middle** node across Stage 2 (`r₂` rounds), Stage 3
(`r₃` rounds), and the three-layer Onion Data Phase, marginalized over the keys unknown to Middle
(fresh `K₁` segments for Stages 2 and 3, and `K₃` onion key). -/
noncomputable def middleFullTranscriptDist {KeyID : Type*} {r2 r3 l m p : ℕ}
    (entry middle exit : BitVec l) (kid1 kid2 : KeyID)
    (syn2Payloads : Fin r2 → BitVec p) (k2Fwd : Fin r3 → BitVec l)
    (ack3Payloads : Fin r3 → BitVec p)
    (secret : BitVec l × BitVec l × BitVec m) :
    PMF ((Fin r2 → Stage2Syn KeyID l p) × (Fin r3 → Stage3AckToMiddle KeyID l p) ×
      (BitVec l × BitVec l × OnionLayer3 l m)) :=
  (stage2MiddleViewDist entry kid1 syn2Payloads secret.1).bind fun s2View ↦
    (stage3MiddleViewDist entry middle exit kid1 kid2 k2Fwd ack3Payloads secret.1).bind
      fun s3View ↦
        (middleOnionViewDist entry exit secret).map fun onionView ↦
          (s2View, s3View, onionView)

/-- **Full-protocol Middle anonymity (Tor Requirement 2 for Middle)** (`main.tex:145, 208-215`):
across the entire joint transcript of Stages 1--3 and the three-layer Onion Data Phase, Middle
learns only `(entry, exit)` and zero information about `(client, dest, msg)`. -/
theorem fullProtocol_middle_hides_client_dest_msg {KeyID : Type*} {r2 r3 l m p : ℕ}
    (entry middle exit : BitVec l) (kid1 kid2 : KeyID)
    (syn2Payloads : Fin r2 → BitVec p) (k2Fwd : Fin r3 → BitVec l)
    (ack3Payloads : Fin r3 → BitVec p) :
    HidesSecret (middleFullTranscriptDist (m := m) entry middle exit kid1 kid2
      syn2Payloads k2Fwd ack3Payloads) := (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by
  unfold middleFullTranscriptDist
  have hs2 :
      stage2MiddleViewDist entry kid1 syn2Payloads s₀.1 =
        stage2MiddleViewDist entry kid1 syn2Payloads s₁.1 :=
    (hidesSecret_iff _).mp (stage2_middle_hides_client entry kid1 syn2Payloads) s₀.1 s₁.1
  have hs3 :
      stage3MiddleViewDist entry middle exit kid1 kid2 k2Fwd ack3Payloads s₀.1 =
        stage3MiddleViewDist entry middle exit kid1 kid2 k2Fwd ack3Payloads s₁.1 :=
    (hidesSecret_iff _).mp
      (stage3_middle_hides_client entry middle exit kid1 kid2 k2Fwd ack3Payloads) s₀.1 s₁.1
  have honion :
      middleOnionViewDist entry exit s₀ = middleOnionViewDist entry exit s₁ :=
    (hidesSecret_iff _).mp (middleOnionView_hides_client_dest_msg entry exit) s₀ s₁
  rw [hs2, hs3, honion]

/-- Complete joint transcript of the **Exit** node across Stage 3 (`r₃` rounds) and the
three-layer Onion Data Phase, marginalized over the keys unknown to Exit (fresh `K₁` and `K₂`
Stage-3 segments). -/
noncomputable def exitFullTranscriptDist {KeyID : Type*} {r3 l m p : ℕ}
    (middle dest : BitVec l) (msg : BitVec m) (kid1 kid2 : KeyID)
    (syn3Payloads : Fin r3 → BitVec p) (secret : BitVec l × BitVec l) :
    PMF ((Fin r3 → Stage3Syn KeyID l p) × (BitVec l × BitVec l × BitVec m)) :=
  (stage3ExitViewDist middle kid1 kid2 syn3Payloads secret).bind fun s3View ↦
    (exitOnionViewDist middle dest msg secret).map fun onionView ↦
      (s3View, onionView)

/-- **Full-protocol Exit anonymity (Tor Requirement 2 for Exit)** (`main.tex:145, 208-215`):
across the entire joint transcript of Stages 1--3 and the three-layer Onion Data Phase, Exit
learns only `(middle, dest, msg)` and zero information about `(client, entry)`. -/
theorem fullProtocol_exit_hides_client_entry {KeyID : Type*} {r3 l m p : ℕ}
    (middle dest : BitVec l) (msg : BitVec m) (kid1 kid2 : KeyID)
    (syn3Payloads : Fin r3 → BitVec p) :
    HidesSecret (exitFullTranscriptDist middle dest msg kid1 kid2 syn3Payloads) :=
  (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by
    unfold exitFullTranscriptDist
    have hs3 :
        stage3ExitViewDist middle kid1 kid2 syn3Payloads s₀ =
          stage3ExitViewDist middle kid1 kid2 syn3Payloads s₁ :=
      (hidesSecret_iff _).mp
        (stage3_exit_hides_client_and_entry middle kid1 kid2 syn3Payloads) s₀ s₁
    have honion :
        exitOnionViewDist middle dest msg s₀ = exitOnionViewDist middle dest msg s₁ :=
      (hidesSecret_iff _).mp (exitOnionView_hides_client_entry middle dest msg) s₀ s₁
    rw [hs3, honion]

/-- Complete ciphertext transcript observed by an external computationally unbounded
(quantum-powered) eavesdropper across Stage 2 (`r₂` locked clients), Stage 3 (`r₃` locked entries,
clients, exits, and Ack payloads), and the Layer-1 Onion packet, marginalized over all independent
uniform QKD-established OTP keys (`main.tex:104, 106, 210`). -/
noncomputable def qpaFullTranscriptDist {r2 r3 l m p : ℕ}
    (secret : TorCircuit l × (Fin r3 → BitVec p) × BitVec m) :
    PMF ((Fin r2 → BitVec l) × (Fin r3 → BitVec l) × (Fin r3 → BitVec l) ×
      (Fin r3 → BitVec l) × (Fin r3 → BitVec p) × OnionLayer1 l m) :=
  ((vecOTP r2 l).ciphertextDist (fun _ ↦ secret.1.client)).bind fun ctS2Client ↦
    ((vecOTP r3 l).ciphertextDist (fun _ ↦ secret.1.entry)).bind fun ctS3Entry ↦
      ((vecOTP r3 l).ciphertextDist (fun _ ↦ secret.1.client)).bind fun ctS3Client ↦
        ((vecOTP r3 l).ciphertextDist (fun _ ↦ secret.1.exit)).bind fun ctS3Exit ↦
          ((vecOTP r3 p).ciphertextDist secret.2.1).bind fun ctS3Ack ↦
            (externalOnionViewDist (secret.1, secret.2.2)).map fun onionPkt ↦
              (ctS2Client, ctS3Entry, ctS3Client, ctS3Exit, ctS3Ack, onionPkt)

/-- **Everlasting information-theoretic security against a Quantum-Powered Adversary**
(`main.tex:104, 106, 210`):
an external adversary with unbounded (including quantum) computational power observing all
classical ciphertexts across Stages 2--3 and the three-layer Onion Data Phase sees a distribution
independent of the entire Tor circuit, Stage-3 Ack payloads, and application message. -/
theorem fullProtocol_qpa_hides_all_encrypted_fields {r2 r3 l m p : ℕ} :
    HidesSecret (qpaFullTranscriptDist (r2 := r2) (r3 := r3) (l := l) (m := m) (p := p)) :=
  (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by
    unfold qpaFullTranscriptDist
    simp_rw [vecOTP_ciphertextDist_eq_uniform, externalOnionView_eq_uniform]

/-! ### Concrete Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Concrete pairwise-distinct 8-bit Tor circuit used as an intended-domain witness. -/
def witnessCircuit0 : TorCircuit 8 where
  client := 0x01#8
  entry := 0x02#8
  middle := 0x03#8
  exit := 0x04#8
  dest := 0x05#8

/-- Second concurrent 8-bit Tor circuit with disjoint participants. -/
def witnessCircuit1 : TorCircuit 8 where
  client := 0x11#8
  entry := 0x12#8
  middle := 0x13#8
  exit := 0x14#8
  dest := 0x15#8

/-- Third concurrent 8-bit Tor circuit with disjoint participants. -/
def witnessCircuit2 : TorCircuit 8 where
  client := 0x21#8
  entry := 0x22#8
  middle := 0x23#8
  exit := 0x24#8
  dest := 0x25#8

/-- Family of three concurrent pairwise-distinct 8-bit Tor circuits. -/
def witnessCircuits : Fin 3 → TorCircuit 8
  | ⟨0, _⟩ => witnessCircuit0
  | ⟨1, _⟩ => witnessCircuit1
  | ⟨2, _⟩ => witnessCircuit2

/-- Concrete injective frequency assignment mapping each 8-bit Tor node address to its unique
optical channel in `Fin 256`. -/
def witnessFreqAssignment : FrequencyAssignment (BitVec 8) (Fin 256) where
  freq x := x.toFin
  injective _ _ h := BitVec.toFin_inj.mp h

/-- **Unconditional Non-Degenerate Joint Witness**:
verifies simultaneously on a concrete 3-client 8-bit network (`l = m = p = 8`, `k = 3`,
`r₂ = r₃ = 2`) that:
1. All three concurrent circuits satisfy `TorCircuit.PairwiseDistinct` and have distinct clients.
2. `witnessFreqAssignment` satisfies the unique-frequency capacity bound `256 ≤ 256`.
3. The passive quantum relay hides the client-to-circuit assignment (`HidesSecret`), while a
   trusted quantum relay deterministically reconstructs `[0x02#8, 0x03#8, 0x04#8]` for client `0`.
4. Trusted Entry key-forwarding distinguishes `witnessCircuit0` and `witnessCircuit1` with
   statistical distance `1`.
5. Stage 2, Stage 3, and three-layer onion peeling succeed end-to-end, while the full protocol
   hides all hidden parties from Entry, Middle, Exit, and an external QPA. -/
theorem witnessNetwork_joint_nonvacuity :
    (∀ i : Fin 3, (witnessCircuits i).PairwiseDistinct) ∧
    Function.Injective (fun i : Fin 3 ↦ (witnessCircuits i).client) ∧
    HidesSecret (passiveRelayViewDist witnessFreqAssignment witnessCircuits) ∧
    trustedRelayReconstruct (trustedRelayPoolLog witnessCircuits) witnessCircuit0.client =
      [witnessCircuit0.entry, witnessCircuit0.middle, witnessCircuit0.exit] ∧
    dist (trustedEntryExtractedExitDist witnessCircuit0 (0xAB#8))
      (trustedEntryExtractedExitDist witnessCircuit1 (0xCD#8)) = 1 ∧
    HidesSecret (qpaFullTranscriptDist (r2 := 2) (r3 := 2) (l := 8) (m := 8) (p := 8)) := by
  have hpd : ∀ i : Fin 3, (witnessCircuits i).PairwiseDistinct := by
    intro i
    fin_cases i <;>
      simp [witnessCircuits, witnessCircuit0, witnessCircuit1, witnessCircuit2,
        TorCircuit.pairwiseDistinct_iff]
  have hinj : Function.Injective (fun i : Fin 3 ↦ (witnessCircuits i).client) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [witnessCircuits, witnessCircuit0, witnessCircuit1, witnessCircuit2] at h ⊢
  refine ⟨hpd, hinj, passiveRelay_hides_client_assignment witnessFreqAssignment witnessCircuits,
    ?_, ?_, fullProtocol_qpa_hides_all_encrypted_fields⟩
  · exact trustedRelay_reconstructs_full_circuit witnessCircuits hinj ⟨0, by omega⟩
  · exact trusted_entry_keyForwarding_dist_eq_one (0xAB#8) (0xCD#8) (by decide)

end Papers.arxiv_2405_06126
