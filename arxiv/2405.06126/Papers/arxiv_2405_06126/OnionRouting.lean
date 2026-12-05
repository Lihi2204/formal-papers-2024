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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2405_06126.Defs

/-!
# Three-Layer Onion Routing, Trusted-Node Impossibility, and OTP Bounds (`arXiv:2405.06126`)

Formalizes the three-layer onion encryption scheme of Tor under one-time-pad (OTP) keys,
the impossibility of trusted key-forwarding nodes, and the OTP key-reuse and key-length bounds
from Sections I--IV of Rahman, DiAdamo, Mehic, and Fleming (`arXiv:2405.06126`):

- Three-layer onion wrapping and peeling (`OnionLayer1`, `OnionLayer2`, `OnionLayer3`, `wrapOnion`,
  `peelEntry`, `peelMiddle`, `peelExit`) (`main.tex:87-92, 96-98, 178`).
- Information-theoretic secrecy of every uncompromised onion layer against each Tor node and
  against a computationally unbounded quantum-powered eavesdropper (`main.tex:98, 106, 128, 145`).
- **Trusted Key-Forwarding Impossibility** (`main.tex:176`): if the Entry node holds a copy of
  the Client--Middle key `K₂`, Entry deterministically recovers the Exit node identity from the
  Layer-1 onion packet (distinguishing distinct Exit nodes with statistical distance `1`),
  violating Tor Requirement 2.
- **OTP Non-Reuse and Key-Size Lower Bound** (`main.tex:200, 223`): reusing a single OTP key
  across two messages leaks their XOR deterministically and yields statistical distance `1`
  between pairs with distinct XORs; any perfectly secret scheme over `r` messages of `l` bits
  requires key space cardinality at least `2 ^ (r * l)` (via Shannon's theorem
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`).

## Main definitions

- `Papers.arxiv_2405_06126.OnionLayer3`, `OnionLayer2`, `OnionLayer1`: the three nested onion
  packet layers (also serving as matching OTP key segments).
- `Papers.arxiv_2405_06126.wrapOnion`, `peelEntry`, `peelMiddle`, `peelExit`: three-layer onion
  encapsulation and hop-by-hop peeling.
- `Papers.arxiv_2405_06126.reusedOtpDist`: two-message ciphertext distribution under a reused
  one-time pad key.

## Main results

- `Papers.arxiv_2405_06126.peelExit_peelMiddle_peelEntry_wrapOnion`: three-hop peeling recovers
  `(c.dest, msg)` exactly (`main.tex:98`).
- `Papers.arxiv_2405_06126.entryOnionView_hides_exit_dest_msg`,
  `middleOnionView_hides_client_dest_msg`, `exitOnionView_hides_client_entry`, and
  `externalOnionView_hides_circuit_and_msg`: per-node and eavesdropper information-theoretic
  secrecy (`main.tex:98, 106, 145`).
- `Papers.arxiv_2405_06126.trusted_entry_keyForwarding_reveals_exit` and
  `trusted_entry_keyForwarding_dist_eq_one`: trusted key forwarding through Entry breaks Tor
  Requirement 2 (`main.tex:176`).
- `Papers.arxiv_2405_06126.otp_reuse_leaks_xor`, `otp_reuse_dist_eq_one`, and
  `perfectlySecret_multiRound_keySpace_lower_bound`: OTP non-reuse and key-size bounds
  (`main.tex:200, 223`).
-/

public section

namespace Papers.arxiv_2405_06126

open Cslib.Probability.PMF
open Cslib.Crypto.Protocols.PerfectSecrecy

/-- Innermost (Layer 3) onion packet intended for the Exit node, encapsulating the `l`-bit
destination address and `m`-bit application payload (`main.tex:87-92, 98`). -/
@[ext]
structure OnionLayer3 (l m : ℕ) where
  /-- Encrypted destination address (or matching key segment). -/
  encDest : BitVec l
  /-- Encrypted message payload (or matching key segment). -/
  encPayload : BitVec m
  deriving DecidableEq

/-- Equivalence between `OnionLayer3 l m` and `BitVec l × BitVec m`. -/
def OnionLayer3.toProdEquiv (l m : ℕ) : OnionLayer3 l m ≃ BitVec l × BitVec m where
  toFun x := (x.encDest, x.encPayload)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `OnionLayer3 l m`. -/
instance instFintypeOnionLayer3 (l m : ℕ) : Fintype (OnionLayer3 l m) :=
  Fintype.ofEquiv (BitVec l × BitVec m) (OnionLayer3.toProdEquiv l m).symm

/-- `Nonempty` instance for `OnionLayer3 l m`. -/
instance instNonemptyOnionLayer3 (l m : ℕ) : Nonempty (OnionLayer3 l m) :=
  ⟨⟨0, 0⟩⟩

/-- Componentwise XOR on `OnionLayer3 l m`. -/
def OnionLayer3.xor {l m : ℕ} (a b : OnionLayer3 l m) : OnionLayer3 l m where
  encDest := a.encDest ^^^ b.encDest
  encPayload := a.encPayload ^^^ b.encPayload

@[simp]
theorem OnionLayer3.xor_cancel_left {l m : ℕ} (k x : OnionLayer3 l m) :
    k.xor (k.xor x) = x := by
  ext <;> simp [OnionLayer3.xor, ← BitVec.xor_assoc]

/-- Middle (Layer 2) onion packet intended for the Middle node, encapsulating the Exit node
address and the encrypted Layer 3 packet (`main.tex:87-92, 98`). -/
@[ext]
structure OnionLayer2 (l m : ℕ) where
  /-- Encrypted Exit node address (or matching key segment). -/
  encExit : BitVec l
  /-- Encrypted Layer 3 packet (or matching key segment). -/
  encInner : OnionLayer3 l m
  deriving DecidableEq

/-- Equivalence between `OnionLayer2 l m` and `BitVec l × OnionLayer3 l m`. -/
def OnionLayer2.toProdEquiv (l m : ℕ) : OnionLayer2 l m ≃ BitVec l × OnionLayer3 l m where
  toFun x := (x.encExit, x.encInner)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `OnionLayer2 l m`. -/
instance instFintypeOnionLayer2 (l m : ℕ) : Fintype (OnionLayer2 l m) :=
  Fintype.ofEquiv (BitVec l × OnionLayer3 l m) (OnionLayer2.toProdEquiv l m).symm

/-- `Nonempty` instance for `OnionLayer2 l m`. -/
instance instNonemptyOnionLayer2 (l m : ℕ) : Nonempty (OnionLayer2 l m) :=
  ⟨⟨0, ⟨0, 0⟩⟩⟩

/-- Componentwise XOR on `OnionLayer2 l m`. -/
def OnionLayer2.xor {l m : ℕ} (a b : OnionLayer2 l m) : OnionLayer2 l m where
  encExit := a.encExit ^^^ b.encExit
  encInner := a.encInner.xor b.encInner

@[simp]
theorem OnionLayer2.xor_cancel_left {l m : ℕ} (k x : OnionLayer2 l m) :
    k.xor (k.xor x) = x := by
  ext <;> simp [OnionLayer2.xor, OnionLayer3.xor, ← BitVec.xor_assoc]

/-- Outermost (Layer 1) onion packet sent from the Tor Client to the Entry node, encapsulating
the Middle node address and the encrypted Layer 2 packet (`main.tex:87-92, 98`). -/
@[ext]
structure OnionLayer1 (l m : ℕ) where
  /-- Encrypted Middle node address (or matching key segment). -/
  encMiddle : BitVec l
  /-- Encrypted Layer 2 packet (or matching key segment). -/
  encInner : OnionLayer2 l m
  deriving DecidableEq

/-- Equivalence between `OnionLayer1 l m` and `BitVec l × OnionLayer2 l m`. -/
def OnionLayer1.toProdEquiv (l m : ℕ) : OnionLayer1 l m ≃ BitVec l × OnionLayer2 l m where
  toFun x := (x.encMiddle, x.encInner)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance for `OnionLayer1 l m`. -/
instance instFintypeOnionLayer1 (l m : ℕ) : Fintype (OnionLayer1 l m) :=
  Fintype.ofEquiv (BitVec l × OnionLayer2 l m) (OnionLayer1.toProdEquiv l m).symm

/-- `Nonempty` instance for `OnionLayer1 l m`. -/
instance instNonemptyOnionLayer1 (l m : ℕ) : Nonempty (OnionLayer1 l m) :=
  ⟨⟨0, ⟨0, ⟨0, 0⟩⟩⟩⟩

/-- Componentwise XOR on `OnionLayer1 l m`. -/
def OnionLayer1.xor {l m : ℕ} (a b : OnionLayer1 l m) : OnionLayer1 l m where
  encMiddle := a.encMiddle ^^^ b.encMiddle
  encInner := a.encInner.xor b.encInner

@[simp]
theorem OnionLayer1.xor_cancel_left {l m : ℕ} (k x : OnionLayer1 l m) :
    k.xor (k.xor x) = x := by
  ext <;> simp [OnionLayer1.xor, OnionLayer2.xor, OnionLayer3.xor, ← BitVec.xor_assoc]

/-- Wrap Layer 3 `(dest, msg)` under Exit's OTP key `k3`. -/
def wrapLayer3 {l m : ℕ} (k3 : OnionLayer3 l m) (dest : BitVec l) (msg : BitVec m) :
    OnionLayer3 l m :=
  k3.xor ⟨dest, msg⟩

/-- Exit peels Layer 3 using `k3` to obtain `(dest, msg)`. -/
def peelExit {l m : ℕ} (k3 : OnionLayer3 l m) (pkt3 : OnionLayer3 l m) : BitVec l × BitVec m :=
  let plain := k3.xor pkt3
  (plain.encDest, plain.encPayload)

/-- Wrap Layer 2 `(exit, pkt3)` under Middle's OTP key `k2`. -/
def wrapLayer2 {l m : ℕ} (k2 : OnionLayer2 l m) (exit : BitVec l) (pkt3 : OnionLayer3 l m) :
    OnionLayer2 l m :=
  k2.xor ⟨exit, pkt3⟩

/-- Middle peels Layer 2 using `k2` to obtain `(exit, pkt3)`. -/
def peelMiddle {l m : ℕ} (k2 : OnionLayer2 l m) (pkt2 : OnionLayer2 l m) :
    BitVec l × OnionLayer3 l m :=
  let plain := k2.xor pkt2
  (plain.encExit, plain.encInner)

/-- Wrap Layer 1 `(middle, pkt2)` under Entry's OTP key `k1`. -/
def wrapLayer1 {l m : ℕ} (k1 : OnionLayer1 l m) (middle : BitVec l) (pkt2 : OnionLayer2 l m) :
    OnionLayer1 l m :=
  k1.xor ⟨middle, pkt2⟩

/-- Entry peels Layer 1 using `k1` to obtain `(middle, pkt2)`. -/
def peelEntry {l m : ℕ} (k1 : OnionLayer1 l m) (pkt1 : OnionLayer1 l m) :
    BitVec l × OnionLayer2 l m :=
  let plain := k1.xor pkt1
  (plain.encMiddle, plain.encInner)

/-- Construct the full three-layer Tor onion packet for circuit `c` and payload `msg` using
keys `(k1, k2, k3)` (`main.tex:87-92, 98`). -/
def wrapOnion {l m : ℕ} (c : TorCircuit l) (msg : BitVec m)
    (k1 : OnionLayer1 l m) (k2 : OnionLayer2 l m) (k3 : OnionLayer3 l m) : OnionLayer1 l m :=
  wrapLayer1 k1 c.middle (wrapLayer2 k2 c.exit (wrapLayer3 k3 c.dest msg))

@[simp]
theorem peelExit_wrapLayer3 {l m : ℕ} (k3 : OnionLayer3 l m) (dest : BitVec l) (msg : BitVec m) :
    peelExit k3 (wrapLayer3 k3 dest msg) = (dest, msg) := by
  simp [peelExit, wrapLayer3]

@[simp]
theorem peelMiddle_wrapLayer2 {l m : ℕ} (k2 : OnionLayer2 l m) (exit : BitVec l)
    (pkt3 : OnionLayer3 l m) :
    peelMiddle k2 (wrapLayer2 k2 exit pkt3) = (exit, pkt3) := by
  simp [peelMiddle, wrapLayer2]

@[simp]
theorem peelEntry_wrapLayer1 {l m : ℕ} (k1 : OnionLayer1 l m) (middle : BitVec l)
    (pkt2 : OnionLayer2 l m) :
    peelEntry k1 (wrapLayer1 k1 middle pkt2) = (middle, pkt2) := by
  simp [peelEntry, wrapLayer1]

/-- **Three-layer onion peeling correctness** (`main.tex:98`):
sequentially peeling `wrapOnion c msg k1 k2 k3` at Entry, Middle, and Exit recovers the exact
next-hop sequence `c.middle`, `c.exit`, `c.dest`, and final payload `msg`. -/
theorem peelExit_peelMiddle_peelEntry_wrapOnion {l m : ℕ} (c : TorCircuit l) (msg : BitVec m)
    (k1 : OnionLayer1 l m) (k2 : OnionLayer2 l m) (k3 : OnionLayer3 l m) :
    let hop1 := peelEntry k1 (wrapOnion c msg k1 k2 k3)
    let hop2 := peelMiddle k2 hop1.2
    let hop3 := peelExit k3 hop2.2
    hop1.1 = c.middle ∧ hop2.1 = c.exit ∧ hop3 = (c.dest, msg) := by
  simp [wrapOnion]

private def xorEquiv3 {l m : ℕ} (x : OnionLayer3 l m) : OnionLayer3 l m ≃ OnionLayer3 l m where
  toFun k := k.xor x
  invFun c := c.xor x
  left_inv k := by ext <;> simp [OnionLayer3.xor, BitVec.xor_assoc]
  right_inv c := by ext <;> simp [OnionLayer3.xor, BitVec.xor_assoc]

private def xorEquiv2 {l m : ℕ} (x : OnionLayer2 l m) : OnionLayer2 l m ≃ OnionLayer2 l m where
  toFun k := k.xor x
  invFun c := c.xor x
  left_inv k := by ext <;> simp [OnionLayer2.xor, OnionLayer3.xor, BitVec.xor_assoc]
  right_inv c := by ext <;> simp [OnionLayer2.xor, OnionLayer3.xor, BitVec.xor_assoc]

private def xorEquiv1 {l m : ℕ} (x : OnionLayer1 l m) : OnionLayer1 l m ≃ OnionLayer1 l m where
  toFun k := k.xor x
  invFun c := c.xor x
  left_inv k := by
    ext <;> simp [OnionLayer1.xor, OnionLayer2.xor, OnionLayer3.xor, BitVec.xor_assoc]
  right_inv c := by
    ext <;> simp [OnionLayer1.xor, OnionLayer2.xor, OnionLayer3.xor, BitVec.xor_assoc]

/-- Under a uniform OTP key `k3`, Layer 3 is uniformly distributed independent of `(dest, msg)`. -/
theorem wrapLayer3_dist_uniform {l m : ℕ} (dest : BitVec l) (msg : BitVec m) :
    (uniformOfFintype (OnionLayer3 l m)).map (fun k3 ↦ wrapLayer3 k3 dest msg) =
      uniformOfFintype (OnionLayer3 l m) :=
  uniformOfFintype_map_equiv (xorEquiv3 ⟨dest, msg⟩)

/-- Under a uniform OTP key `k2`, Layer 2 is uniformly distributed independent of `(exit, pkt3)`. -/
theorem wrapLayer2_dist_uniform {l m : ℕ} (exit : BitVec l) (pkt3 : OnionLayer3 l m) :
    (uniformOfFintype (OnionLayer2 l m)).map (fun k2 ↦ wrapLayer2 k2 exit pkt3) =
      uniformOfFintype (OnionLayer2 l m) :=
  uniformOfFintype_map_equiv (xorEquiv2 ⟨exit, pkt3⟩)

/-- Under a uniform OTP key `k1`, Layer 1 is uniformly distributed independent of
`(middle, pkt2)`. -/
theorem wrapLayer1_dist_uniform {l m : ℕ} (middle : BitVec l) (pkt2 : OnionLayer2 l m) :
    (uniformOfFintype (OnionLayer1 l m)).map (fun k1 ↦ wrapLayer1 k1 middle pkt2) =
      uniformOfFintype (OnionLayer1 l m) :=
  uniformOfFintype_map_equiv (xorEquiv1 ⟨middle, pkt2⟩)

/-- Distribution of Entry's peeled onion data-phase view `(client, middle, layer2)` for fixed
`(client, middle)` and hidden `(exit, dest, msg)`, marginalized over uniform independent keys
`k2, k3`. -/
noncomputable def entryOnionViewDist {l m : ℕ} (client middle : BitVec l)
    (secret : BitVec l × BitVec l × BitVec m) :
    PMF (BitVec l × BitVec l × OnionLayer2 l m) :=
  (uniformOfFintype (OnionLayer3 l m)).bind fun k3 ↦
    (uniformOfFintype (OnionLayer2 l m)).map fun k2 ↦
      (client, middle, wrapLayer2 k2 secret.1 (wrapLayer3 k3 secret.2.1 secret.2.2))

/-- **Entry's onion view hides `(exit, dest, msg)`** (`main.tex:98, 145`):
Entry observes `(client, middle)` and a uniformly distributed `OnionLayer2`, learning zero
information about the exit node, destination, or message payload. -/
theorem entryOnionView_hides_exit_dest_msg {l m : ℕ} (client middle : BitVec l) :
    HidesSecret (entryOnionViewDist (m := m) client middle) := by
  have hconst : ∀ s : BitVec l × BitVec l × BitVec m,
      entryOnionViewDist client middle s =
        (uniformOfFintype (OnionLayer2 l m)).map (fun pkt2 ↦ (client, middle, pkt2)) := by
    intro s
    unfold entryOnionViewDist
    have hinner : ∀ k3 : OnionLayer3 l m,
        (uniformOfFintype (OnionLayer2 l m)).map
            (fun k2 ↦ (client, middle, wrapLayer2 k2 s.1 (wrapLayer3 k3 s.2.1 s.2.2))) =
          (uniformOfFintype (OnionLayer2 l m)).map (fun pkt2 ↦ (client, middle, pkt2)) := by
      intro k3
      have hcomp :
          (fun k2 ↦ (client, middle, wrapLayer2 k2 s.1 (wrapLayer3 k3 s.2.1 s.2.2))) =
            (fun pkt2 ↦ (client, middle, pkt2)) ∘
              (fun k2 ↦ wrapLayer2 k2 s.1 (wrapLayer3 k3 s.2.1 s.2.2)) := rfl
      rw [hcomp, ← PMF.map_comp, wrapLayer2_dist_uniform]
    simp_rw [hinner]
    exact PMF.bind_const _ _
  exact (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by rw [hconst s₀, hconst s₁]

/-- Distribution of Middle's peeled onion data-phase view `(entry, exit, layer3)` for fixed
`(entry, exit)` and hidden `(client, dest, msg)`, marginalized over uniform key `k3`. -/
noncomputable def middleOnionViewDist {l m : ℕ} (entry exit : BitVec l)
    (secret : BitVec l × BitVec l × BitVec m) :
    PMF (BitVec l × BitVec l × OnionLayer3 l m) :=
  (uniformOfFintype (OnionLayer3 l m)).map fun k3 ↦
    (entry, exit, wrapLayer3 k3 secret.2.1 secret.2.2)

/-- **Middle's onion view hides `(client, dest, msg)`** (`main.tex:98, 145`). -/
theorem middleOnionView_hides_client_dest_msg {l m : ℕ} (entry exit : BitVec l) :
    HidesSecret (middleOnionViewDist (m := m) entry exit) := by
  have hconst : ∀ s : BitVec l × BitVec l × BitVec m,
      middleOnionViewDist entry exit s =
        (uniformOfFintype (OnionLayer3 l m)).map (fun pkt3 ↦ (entry, exit, pkt3)) := by
    intro s
    unfold middleOnionViewDist
    have hcomp : (fun k3 ↦ (entry, exit, wrapLayer3 k3 s.2.1 s.2.2)) =
        (fun pkt3 ↦ (entry, exit, pkt3)) ∘ (fun k3 ↦ wrapLayer3 k3 s.2.1 s.2.2) := rfl
    rw [hcomp, ← PMF.map_comp, wrapLayer3_dist_uniform]
  exact (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by rw [hconst s₀, hconst s₁]

/-- Distribution of Exit's peeled onion data-phase view `(middle, dest, msg)` for fixed
`(middle, dest, msg)` and hidden `(client, entry)`. -/
noncomputable def exitOnionViewDist {l m : ℕ} (middle dest : BitVec l) (msg : BitVec m)
    (_secret : BitVec l × BitVec l) : PMF (BitVec l × BitVec l × BitVec m) :=
  PMF.pure (middle, dest, msg)

/-- **Exit's onion view hides `(client, entry)`** (`main.tex:98, 145`). -/
theorem exitOnionView_hides_client_entry {l m : ℕ} (middle dest : BitVec l) (msg : BitVec m) :
    HidesSecret (exitOnionViewDist middle dest msg) :=
  hidesSecret_const _

/-- Distribution of the Layer-1 onion packet seen by an external eavesdropper holding no keys,
marginalized over uniform independent keys `(k1, k2, k3)`. -/
noncomputable def externalOnionViewDist {l m : ℕ} (input : TorCircuit l × BitVec m) :
    PMF (OnionLayer1 l m) :=
  (uniformOfFintype (OnionLayer3 l m)).bind fun k3 ↦
    (uniformOfFintype (OnionLayer2 l m)).bind fun k2 ↦
      (uniformOfFintype (OnionLayer1 l m)).map fun k1 ↦
        wrapOnion input.1 input.2 k1 k2 k3

/-- **External eavesdropper secrecy** (`main.tex:98, 106, 210`):
without the QKD-established OTP keys, the outermost onion packet is uniformly distributed on
`OnionLayer1 l m`, hiding the entire circuit and message payload information-theoretically. -/
theorem externalOnionView_eq_uniform {l m : ℕ} (input : TorCircuit l × BitVec m) :
    externalOnionViewDist input = uniformOfFintype (OnionLayer1 l m) := by
  unfold externalOnionViewDist wrapOnion
  simp_rw [wrapLayer1_dist_uniform, PMF.bind_const]

/-- **External QPA eavesdropper hides the circuit and message** (`main.tex:106, 210`). -/
theorem externalOnionView_hides_circuit_and_msg {l m : ℕ} :
    HidesSecret (externalOnionViewDist (l := l) (m := m)) := (hidesSecret_iff _).mpr fun s₀ s₁ ↦ by
  rw [externalOnionView_eq_uniform s₀, externalOnionView_eq_uniform s₁]

/-- **Cascading decryption effect (`main.tex:128`)**:
an adversary who compromises `k1` recovers the middle node identity `c.middle`; if it also
compromises `k2`, it recovers `c.exit`; if it compromises `k3`, it recovers `(c.dest, msg)`. -/
theorem qpa_layer_compromise_cascade {l m : ℕ} (c : TorCircuit l) (msg : BitVec m)
    (k1 : OnionLayer1 l m) (k2 : OnionLayer2 l m) (k3 : OnionLayer3 l m) :
    (peelEntry k1 (wrapOnion c msg k1 k2 k3)).1 = c.middle ∧
    (peelMiddle k2 (peelEntry k1 (wrapOnion c msg k1 k2 k3)).2).1 = c.exit ∧
    peelExit k3 (peelMiddle k2 (peelEntry k1 (wrapOnion c msg k1 k2 k3)).2).2 = (c.dest, msg) :=
  peelExit_peelMiddle_peelEntry_wrapOnion c msg k1 k2 k3

/-- **Trusted Key-Forwarding Node Impossibility** (`main.tex:176`):
if keys between Client and Middle are forwarded through Entry as a trusted node so that Entry
possesses both `k1` and `k2`, then Entry deterministically recovers the Exit node identity `c.exit`
from the Layer-1 onion packet, violating Tor Requirement 2. -/
theorem trusted_entry_keyForwarding_reveals_exit {l m : ℕ} (c : TorCircuit l) (msg : BitVec m)
    (k1 : OnionLayer1 l m) (k2 : OnionLayer2 l m) (k3 : OnionLayer3 l m) :
    (peelMiddle k2 (peelEntry k1 (wrapOnion c msg k1 k2 k3)).2).1 = c.exit := by
  simp [wrapOnion]

/-- Distribution of the Exit identity extracted by a trusted Entry node holding `(k1, k2)` across
uniformly random `k1, k2, k3`. -/
noncomputable def trustedEntryExtractedExitDist {l m : ℕ} (c : TorCircuit l) (msg : BitVec m) :
    PMF (BitVec l) :=
  (uniformOfFintype (OnionLayer3 l m)).bind fun k3 ↦
    (uniformOfFintype (OnionLayer2 l m)).bind fun k2 ↦
      (uniformOfFintype (OnionLayer1 l m)).map fun k1 ↦
        (peelMiddle k2 (peelEntry k1 (wrapOnion c msg k1 k2 k3)).2).1

/-- A trusted Entry node holding `(k1, k2)` distinguishes any two circuits with distinct Exit nodes
`c₀.exit ≠ c₁.exit` with maximum statistical distance `1` (`main.tex:176`). -/
theorem trusted_entry_keyForwarding_dist_eq_one {l m : ℕ}
    {c₀ c₁ : TorCircuit l} (msg₀ msg₁ : BitVec m) (hne : c₀.exit ≠ c₁.exit) :
    dist (trustedEntryExtractedExitDist c₀ msg₀) (trustedEntryExtractedExitDist c₁ msg₁) = 1 := by
  have hpure : ∀ (c : TorCircuit l) (msg : BitVec m),
      trustedEntryExtractedExitDist c msg = PMF.pure c.exit := by
    intro c msg
    unfold trustedEntryExtractedExitDist
    simp [trusted_entry_keyForwarding_reveals_exit, PMF.map, Function.comp_def, PMF.bind_const]
  rw [hpure c₀ msg₀, hpure c₁ msg₁]
  refine dist_eq_one_of_disjoint_support ?_
  rw [PMF.support_pure, PMF.support_pure, Set.disjoint_singleton]
  exact hne

/-- **OTP Key-Reuse Leakage** (`main.tex:200`):
reusing a single OTP key `k` on two messages `m₁` and `m₂` leaks `m₁ ^^^ m₂` deterministically. -/
theorem otp_reuse_leaks_xor {l : ℕ} (k m₁ m₂ : BitVec l) :
    (k ^^^ m₁) ^^^ (k ^^^ m₂) = m₁ ^^^ m₂ := by
  rw [BitVec.xor_comm k m₁, BitVec.xor_assoc, ← BitVec.xor_assoc k k m₂,
    BitVec.xor_self, BitVec.zero_xor]

/-- Distribution of two ciphertexts encrypted by reusing a single uniform `l`-bit OTP key
(`main.tex:200`). -/
noncomputable def reusedOtpDist (l : ℕ) (m₁ m₂ : BitVec l) : PMF (BitVec l × BitVec l) :=
  (uniformOfFintype (BitVec l)).map fun k ↦ (k ^^^ m₁, k ^^^ m₂)

/-- **OTP Key Reuse Destroys Secrecy** (`main.tex:200`):
whenever two message pairs have distinct XORs `m₁ ^^^ m₂ ≠ m₁' ^^^ m₂'`, their reused-key
ciphertext distributions have disjoint supports and statistical distance `1`. -/
theorem otp_reuse_dist_eq_one {l : ℕ} {m₁ m₂ m₁' m₂' : BitVec l}
    (hne : m₁ ^^^ m₂ ≠ m₁' ^^^ m₂') :
    dist (reusedOtpDist l m₁ m₂) (reusedOtpDist l m₁' m₂') = 1 := by
  refine dist_eq_one_of_disjoint_support ?_
  rw [Set.disjoint_left]
  intro ⟨c₁, c₂⟩ h₁ h₂
  unfold reusedOtpDist at h₁ h₂
  rw [PMF.mem_support_map_iff] at h₁ h₂
  rcases h₁ with ⟨k, _, hk⟩
  rcases h₂ with ⟨k', _, hk'⟩
  have hx₁ : c₁ ^^^ c₂ = m₁ ^^^ m₂ := by
    have hc₁ : c₁ = k ^^^ m₁ := (Prod.mk.inj hk).1.symm
    have hc₂ : c₂ = k ^^^ m₂ := (Prod.mk.inj hk).2.symm
    rw [hc₁, hc₂, otp_reuse_leaks_xor]
  have hx₂ : c₁ ^^^ c₂ = m₁' ^^^ m₂' := by
    have hc₁ : c₁ = k' ^^^ m₁' := (Prod.mk.inj hk').1.symm
    have hc₂ : c₂ = k' ^^^ m₂' := (Prod.mk.inj hk').2.symm
    rw [hc₁, hc₂, otp_reuse_leaks_xor]
  exact hne (hx₁.symm.trans hx₂)

/-- **Multi-Round OTP Key-Size Lower Bound** (`main.tex:200, 223`):
by Shannon's theorem (`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.perfectlySecret_keySpace_ge`)
any perfectly secret encryption scheme protecting `r` messages of `l` bits each requires a key space
of cardinality at least `2 ^ (r * l)` (i.e., at least `r * l` bits of fresh key material). -/
theorem perfectlySecret_multiRound_keySpace_lower_bound {K C : Type} [Finite K] (r l : ℕ)
    (scheme : EncScheme (Fin r → BitVec l) K C) (hsec : scheme.PerfectlySecret) :
    2 ^ (r * l) ≤ Nat.card K := by
  have hge := EncScheme.perfectlySecret_keySpace_ge scheme hsec
  have hbv : Fintype.card (BitVec l) = 2 ^ l := by
    have e : BitVec l ≃ Fin (2 ^ l) :=
      ⟨BitVec.toFin, BitVec.ofFin, BitVec.ofFin_toFin, BitVec.toFin_ofFin⟩
    rw [Fintype.card_congr e, Fintype.card_fin]
  have hcard : Nat.card (Fin r → BitVec l) = 2 ^ (r * l) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, hbv, Fintype.card_fin,
      ← pow_mul, mul_comm]
  omega

end Papers.arxiv_2405_06126
