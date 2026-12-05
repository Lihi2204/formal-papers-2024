module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kempen, Johan Pouwelse, "Offline
   Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs", arXiv:2407.13776,
   https://arxiv.org/abs/2407.13776. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13776.BlindSchnorr
public import Papers.arxiv_2407_13776.GrothSahai
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import Mathlib.Tactic.FieldSimp

/-!
# Offline Digital Euro Protocol and Double-Spending Detection

Formalizes Section 6.1–6.5 (including Equations 4a and 4b, `LinkVerficationEquations`) of Leon
Kempen and Johan Pouwelse, "Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs"
(`arXiv:2407.13776`).

## Main definitions

* `TransactionRecord`: a single transaction entry `(proof, target, thetaSig)` stored in `GS`
  (§6.3, lines 489–500).
* `DigitalEuro`: the digital euro tuple `(SN, θ₁, σ, GS)` (§6.2, line 473).
* `TransferPackage`: the message `(record, v^s, Y)` sent from spender to receiver during an
  offline transaction (§6.3, line 491).
* `txTargetAt`, `prevTheta1At`, `lastTheta1`, `nextTargetScalar`: target chaining (`T₀ = e^σ`,
  `T_i = e^{T_{i-1}}`) and `θ₁`-link indexing (§6.3, Eqs. 4a–b).
* `withdrawEuro`, `makeTransferPackage`, `applyTransfer`: Withdrawal (§6.2) and Transfer/Deposit
  (§6.3–6.4) state transitions.
* `ValidTransferPackage`, `ValidEuroChain`: receiver verification predicates for a single hop and
  for the complete offline transaction chain.

## Main results

* `tx_pairing_target`: `e(x • g₁, (k / x) • g₂) = k • e(g₁, g₂)` (§6.3, line 485).
* `tx_link_inverse`, `tx_link_unique_d1`: correctness and uniqueness of the inverse-randomness
  link check `e(θ₁_{prev}, d₁) = e(g₁, g₂)` (Eq. 4b, lines 506 & 510).
* `withdrawEuro_valid`, `makeTransferPackage_valid`, `applyTransfer_valid`,
  `transfer_preserves_valid`: end-to-end completeness of multi-hop offline transfers and deposit.
* `validChain_targets_determined`: deterministic recomputation of every `T_i` from `bankSig`
  (§6.6, line 527).
* `validChain_every_proof_extracts`: TTP extraction recovers a valid `(X_i, Y_i)` satisfying
  `e(X_i, Y_i) = T_i` at every hop of any valid chain.
* `exists_unique_first_divergence`: unique minimal divergence index of two non-prefix chains.
* `doubleSpend_distinct_theta1_of_ne_rand`, `doubleSpend_randomness_collision_prob`,
  `doubleSpend_randomness_collision_negligible`: distinct receiver randomness guarantees distinct
  proofs, and collision probability `1 / (p - 1)` is negligible under CDH (§6.5, line 522).
* `doubleSpend_ttp_identifies_cheater`: TTP extraction at the first divergence index recovers the
  identical public key `X` of the double-spender (§6.5, lines 522–524).
* `doubleSpend_same_rand_mismatch`: identical receiver randomness can shift divergence to the next
  hop where distinct receivers yield distinct extracted keys (§6.5, line 524).
-/

public section

namespace Papers.arxiv_2407_13776

open Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.PairingGroupFamily
open Cslib.Probability
open scoped ENNReal NNReal

section ProtocolDefs

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- A single transaction entry stored in the digital euro's history `GS` (§6.3, lines 489–500):
the Groth–Sahai proof, the chained target `T_i`, and the spender's auxiliary Schnorr signature on
`θ₁` under commitment randomness `r` (public key `c₁ = r • g₁`). -/
@[ext]
structure TransactionRecord where
  /-- Groth–Sahai proof `(c₁, c₂, d₁, d₂, π₁, π₂, θ₁, θ₂)` of `e(X, Y) = T`. -/
  proof : GSProof P d
  /-- Chained target `T_i ∈ G_T`. -/
  target : P.GT.Carrier d
  /-- Auxiliary Schnorr signature on `proof.θ₁` verifiable with public key `proof.c₁` (§6.3). -/
  thetaSig : BlindSchnorrSignature P.G₀ d
  deriving DecidableEq

/-- A digital euro `(SN, θ₁, σ, GS)` (§6.2, line 473). -/
@[ext]
structure DigitalEuro (SN : Type*) where
  /-- Serial number `SN`. -/
  serialNumber : SN
  /-- Initial randomization element `θ₁ = (-t₀) • g₁` chosen during withdrawal. -/
  initTheta1 : P.G₀.Carrier d
  /-- Bank's Blind Schnorr signature `σ` on `(SN, θ₁)`. -/
  bankSig : BlindSchnorrSignature P.G₀ d
  /-- Ordered list `GS` of transaction records (empty upon withdrawal). -/
  proofs : List (TransactionRecord P d)
  deriving DecidableEq

/-- Transfer message sent from spender to receiver during a transaction (§6.3, line 491):
carries the transaction record together with `v^s` and `Y` so the receiver can also check
`d₂ = v^s + Y`. -/
@[ext]
structure TransferPackage where
  /-- The transaction record appended to `GS`. -/
  record : TransactionRecord P d
  /-- Helper element `s • v` (multiplicatively `v^s`). -/
  vPowS : P.G₁.Carrier d
  /-- Witness element `Y = (k / x) • g₂`. -/
  witnessY : P.G₁.Carrier d
  deriving DecidableEq

/-- Recursive target chain `T_i` (§6.3, lines 483 & 505):
`T₀ = sigmaToScalar(σ) • e(g₁, g₂)` and `T_{i+1} = targetToScalar(T_i) • e(g₁, g₂)`. -/
def txTargetAt (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (bankSig : BlindSchnorrSignature P.G₀ d) : ℕ → P.GT.Carrier d
  | 0 => sigmaToScalar bankSig • P.pair d (P.G₀.generator d) (P.G₁.generator d)
  | i + 1 =>
      targetToScalar (txTargetAt sigmaToScalar targetToScalar bankSig i) •
        P.pair d (P.G₀.generator d) (P.G₁.generator d)

/-- Base case `i = 0` of `txTargetAt`. -/
@[simp] theorem txTargetAt_zero
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (bankSig : BlindSchnorrSignature P.G₀ d) :
    txTargetAt P d sigmaToScalar targetToScalar bankSig 0 =
      sigmaToScalar bankSig • P.pair d (P.G₀.generator d) (P.G₁.generator d) := by
  rfl

/-- Recursive step `i + 1` of `txTargetAt`. -/
@[simp] theorem txTargetAt_succ
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (bankSig : BlindSchnorrSignature P.G₀ d) (i : ℕ) :
    txTargetAt P d sigmaToScalar targetToScalar bankSig (i + 1) =
      targetToScalar (txTargetAt P d sigmaToScalar targetToScalar bankSig i) •
        P.pair d (P.G₀.generator d) (P.G₁.generator d) := by
  rfl

/-- The previous `θ₁` element linked into transaction index `i`: `initTheta1` for `i = 0`, and
`proofs[i - 1].proof.θ₁` for `i > 0`. -/
def prevTheta1At (initTheta1 : P.G₀.Carrier d) (proofs : List (TransactionRecord P d))
    (i : ℕ) (hi : i ≤ proofs.length) : P.G₀.Carrier d :=
  if h0 : i = 0 then initTheta1 else (proofs[i - 1]'(by omega)).proof.θ₁

/-- The most recent `θ₁` element of a digital euro: `initTheta1` when `proofs = []`, and the last
proof's `θ₁` otherwise. -/
def lastTheta1 {SN : Type*} (de : DigitalEuro P d SN) : P.G₀.Carrier d :=
  prevTheta1At P d de.initTheta1 de.proofs de.proofs.length le_rfl

/-- The scalar `k` determining the next transaction's target (§6.3, line 485):
`sigmaToScalar de.bankSig` before the first transfer, and `targetToScalar` of the last target
otherwise. -/
def nextTargetScalar {SN : Type*}
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (de : DigitalEuro P d SN) : ZMod (P.G₀.order d) :=
  match de.proofs.getLast? with
  | none => sigmaToScalar de.bankSig
  | some lastRec => targetToScalar lastRec.target

/-- **Phase 2 — Withdrawal (§6.2, lines 468–475)**: creates a fresh digital euro `(SN, θ₁, σ, [])`
with `θ₁ = (-t₀) • g₁` blindly signed by the bank. -/
def withdrawEuro {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (x_bank k_bank α β : ZMod (P.G₀.order d)) (sn : SN) (t₀ : (ZMod (P.G₀.order d))ˣ) :
    DigitalEuro P d SN :=
  let θ₁ := (-t₀.val) • P.G₀.generator d
  let sig := (bssRun P.G₀ d H_bank x_bank k_bank α β (sn, θ₁)).2
  ⟨sn, θ₁, sig, []⟩

/-- A freshly withdrawn digital euro has an empty proof list. -/
@[simp] theorem withdrawEuro_proofs {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (x_bank k_bank α β : ZMod (P.G₀.order d)) (sn : SN) (t₀ : (ZMod (P.G₀.order d))ˣ) :
    (withdrawEuro P d H_bank x_bank k_bank α β sn t₀).proofs = [] := by
  rfl

/-- The initial `lastTheta1` of a freshly withdrawn digital euro is `(-t₀) • g₁`. -/
@[simp] theorem withdrawEuro_lastTheta1 {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (x_bank k_bank α β : ZMod (P.G₀.order d)) (sn : SN) (t₀ : (ZMod (P.G₀.order d))ˣ) :
    lastTheta1 P d (withdrawEuro P d H_bank x_bank k_bank α β sn t₀) =
      (-t₀.val) • P.G₀.generator d := by
  rfl

/-- **Phase 3 — Transfer package construction (§6.3, lines 477–491)**: spender with nonzero secret
key `x`, prior randomness `tPrev`, commitment randomness `r`, Schnorr nonce `kSig`, and receiver
randomization `rand` creates the Groth–Sahai transaction proof, auxiliary Schnorr signature on
`θ₁`, and helper values `(s • v, Y)`. -/
def makeTransferPackage {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r kSig : ZMod (P.G₀.order d))
    (rand : GSRandomization P d) : TransferPackage P d :=
  let k := nextTargetScalar P d sigmaToScalar targetToScalar de
  let T := k • P.pair d (P.G₀.generator d) (P.G₁.generator d)
  let X := x.val • P.G₀.generator d
  let y := k * x.val⁻¹
  let Y := y • P.G₁.generator d
  let s := (-tPrev.val)⁻¹
  let pf := gsProveWithRand P d crs X Y r s rand
  let thetaSig := schnorrSign P.G₀ d H_tx r kSig pf.θ₁
  ⟨⟨pf, T, thetaSig⟩, s • crs.v, Y⟩

/-- Appends a verified transfer record to the digital euro's proof history `GS`. -/
def applyTransfer {SN : Type*} (de : DigitalEuro P d SN) (pkg : TransferPackage P d) :
    DigitalEuro P d SN :=
  { de with proofs := de.proofs ++ [pkg.record] }

/-- Applying a transfer appends `pkg.record` to `de.proofs`. -/
@[simp] theorem applyTransfer_proofs {SN : Type*} (de : DigitalEuro P d SN)
    (pkg : TransferPackage P d) :
    (applyTransfer P d de pkg).proofs = de.proofs ++ [pkg.record] := by
  rfl

/-- Receiver verification predicate for an incoming transfer package `pkg` on digital euro `de`
(§6.3, lines 489–510): verifies Eq. 2 (GS proof), `d₂ = v^s + Y`, Eq. 4a (target link),
Eq. 4b (inverse-randomness link), and the auxiliary Schnorr signature on `θ₁`. -/
def ValidTransferPackage {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (de : DigitalEuro P d SN) (pkg : TransferPackage P d) : Prop :=
  gsVerify P d crs pkg.record.target pkg.record.proof ∧
    pkg.record.proof.d₂ = pkg.vPowS + pkg.witnessY ∧
    pkg.record.target =
      nextTargetScalar P d sigmaToScalar targetToScalar de •
        P.pair d (P.G₀.generator d) (P.G₁.generator d) ∧
    P.pair d (lastTheta1 P d de) pkg.record.proof.d₁ =
      P.pair d (P.G₀.generator d) (P.G₁.generator d) ∧
    bssVerify P.G₀ d H_tx pkg.record.proof.c₁ pkg.record.proof.θ₁ pkg.record.thetaSig

/-- Full validity predicate for a digital euro `(SN, θ₁, σ, GS)` (§6.2–6.4):
valid bank blind signature on `(SN, θ₁)` together with Eq. 2, Eq. 4a, Eq. 4b, and auxiliary
Schnorr verification at every hop in `GS`. -/
def ValidEuroChain {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN) : Prop :=
  bssVerify P.G₀ d H_bank y_bank (de.serialNumber, de.initTheta1) de.bankSig ∧
    ∀ (i : ℕ) (hi : i < de.proofs.length),
      let rec_i := de.proofs[i]'hi
      gsVerify P d crs rec_i.target rec_i.proof ∧
        rec_i.target = txTargetAt P d sigmaToScalar targetToScalar de.bankSig i ∧
        P.pair d (prevTheta1At P d de.initTheta1 de.proofs i (le_of_lt hi)) rec_i.proof.d₁ =
          P.pair d (P.G₀.generator d) (P.G₁.generator d) ∧
        bssVerify P.G₀ d H_tx rec_i.proof.c₁ rec_i.proof.θ₁ rec_i.thetaSig

end ProtocolDefs

section ProtocolCorrectness

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- **Pairing target identity (§6.3, line 485)**: for any nonzero spender secret key `x` and
scalar `k`, `e(x • g₁, (k * x⁻¹) • g₂) = k • e(g₁, g₂)`. -/
theorem tx_pairing_target (x : (ZMod (P.G₀.order d))ˣ) (k : ZMod (P.G₀.order d)) :
    P.pair d (x.val • P.G₀.generator d) ((k * x.val⁻¹) • P.G₁.generator d) =
      k • P.pair d (P.G₀.generator d) (P.G₁.generator d) := by
  rw [P.pair_smul_smul]
  congr 1
  have hx : (x.val : ZMod (P.G₀.order d)) ≠ 0 := x.ne_zero
  field_simp [hx]

/-- **Link equation correctness (§6.3, Equation 4b, lines 506 & 510)**:
setting `s = (-tPrev)⁻¹` yields `e((-tPrev) • g₁, s • g₂) = e(g₁, g₂)`. -/
theorem tx_link_inverse (tPrev : (ZMod (P.G₀.order d))ˣ) :
    P.pair d ((-tPrev.val) • P.G₀.generator d) ((-tPrev.val)⁻¹ • P.G₁.generator d) =
      P.pair d (P.G₀.generator d) (P.G₁.generator d) := by
  rw [P.pair_smul_smul]
  have hneg : (-tPrev.val : ZMod (P.G₀.order d)) ≠ 0 := neg_ne_zero.mpr tPrev.ne_zero
  rw [mul_inv_cancel₀ hneg, one_smul]

/-- **Link equation soundness (uniqueness of `d₁`, Eq. 4b)**: for nonzero `tPrev`, a group element
`d₁ ∈ G₂` satisfies `e((-tPrev) • g₁, d₁) = e(g₁, g₂)` if and only if `d₁ = (-tPrev)⁻¹ • g₂`. -/
theorem tx_link_unique_d1 (tPrev : (ZMod (P.G₀.order d))ˣ) (d₁ : P.G₁.Carrier d) :
    P.pair d ((-tPrev.val) • P.G₀.generator d) d₁ =
        P.pair d (P.G₀.generator d) (P.G₁.generator d) ↔
      d₁ = (-tPrev.val)⁻¹ • P.G₁.generator d := by
  constructor
  · intro h
    obtain ⟨s, rfl⟩ : ∃ s : ZMod (P.G₀.order d), s • P.G₁.generator d = d₁ :=
      P.G₁.toFamily.smul_generator_surjective d d₁
    rw [P.pair_smul_smul, P.pair_generator] at h
    have hmul : (-tPrev.val) * s = 1 :=
      P.GT.toFamily.smul_generator_injective d (by simpa using h)
    have hneg : (-tPrev.val : ZMod (P.G₀.order d)) ≠ 0 := neg_ne_zero.mpr tPrev.ne_zero
    have hs : s = (-tPrev.val)⁻¹ := by
      calc
        s = (-tPrev.val)⁻¹ * ((-tPrev.val) * s) := by
          rw [← mul_assoc, inv_mul_cancel₀ hneg, one_mul]
        _ = (-tPrev.val)⁻¹ := by rw [hmul, mul_one]
    rw [hs]
  · intro h
    rw [h]
    exact tx_link_inverse P d tPrev

/-- **Withdrawal validity (§6.2)**: an honestly withdrawn digital euro satisfies `ValidEuroChain`
under the bank's public key `x_bank • g₁`. -/
theorem withdrawEuro_valid {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (x_bank k_bank α β : ZMod (P.G₀.order d)) (sn : SN)
    (t₀ : (ZMod (P.G₀.order d))ˣ) :
    ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs
      (x_bank • P.G₀.generator d) (withdrawEuro P d H_bank x_bank k_bank α β sn t₀) := by
  refine ⟨?_, ?_⟩
  · exact bss_complete P.G₀ d H_bank x_bank k_bank α β (sn, (-t₀.val) • P.G₀.generator d)
  · intro i hi
    simp [withdrawEuro] at hi

/-- **Transfer package completeness (§6.3)**: whenever the spender knows the prior randomness
`tPrev` (so `lastTheta1 de = (-tPrev) • g₁`) and uses the receiver's honest randomization
`GSRandomization.ofScalar crs tRecv`, the generated `TransferPackage` passes all five checks of
`ValidTransferPackage`. -/
theorem makeTransferPackage_valid {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r kSig tRecv : ZMod (P.G₀.order d))
    (hprev : lastTheta1 P d de = (-tPrev.val) • P.G₀.generator d) :
    ValidTransferPackage P d H_tx sigmaToScalar targetToScalar crs de
      (makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r kSig
        (GSRandomization.ofScalar P d crs tRecv)) := by
  unfold ValidTransferPackage makeTransferPackage
  dsimp only
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · exact gsVerify_gsProveWithRand P d crs _ _ _
      (tx_pairing_target P d x (nextTargetScalar P d sigmaToScalar targetToScalar de)) r _ tRecv
  · exact gsProveWithRand_d₂ P d crs _ _ r _ _
  · rw [hprev, gsProveWithRand_d₁]
    exact tx_link_inverse P d tPrev
  · rw [gsProveWithRand_c₁]
    exact schnorrSign_complete P.G₀ d H_tx r kSig _

private theorem prevTheta1At_append_lt (initTheta1 : P.G₀.Carrier d)
    (proofs : List (TransactionRecord P d)) (rec : TransactionRecord P d)
    (i : ℕ) (hi : i < proofs.length) :
    prevTheta1At P d initTheta1 (proofs ++ [rec]) i
        (Nat.le_of_lt (Nat.lt_trans hi (by simp))) =
      prevTheta1At P d initTheta1 proofs i (Nat.le_of_lt hi) := by
  unfold prevTheta1At
  split_ifs with h0
  · rfl
  · rw [List.getElem_append_left (by omega)]

private theorem prevTheta1At_append_eq (initTheta1 : P.G₀.Carrier d)
    (proofs : List (TransactionRecord P d)) (rec : TransactionRecord P d) :
    prevTheta1At P d initTheta1 (proofs ++ [rec]) proofs.length (by simp) =
      prevTheta1At P d initTheta1 proofs proofs.length le_rfl := by
  unfold prevTheta1At
  split_ifs with h0
  · rfl
  · rw [List.getElem_append_left (by omega)]

private theorem nextTargetScalar_eq_txTargetAt {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN)
    (hval : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank de) :
    nextTargetScalar P d sigmaToScalar targetToScalar de •
        P.pair d (P.G₀.generator d) (P.G₁.generator d) =
      txTargetAt P d sigmaToScalar targetToScalar de.bankSig de.proofs.length := by
  unfold nextTargetScalar
  cases hlast : de.proofs.getLast? with
  | none =>
    have hnil : de.proofs = [] := List.getLast?_eq_none_iff.mp hlast
    rw [hnil]
    rfl
  | some lastRec =>
    dsimp only
    have hne : de.proofs ≠ [] := by
      intro hnil
      simp [hnil] at hlast
    have hpos : 0 < de.proofs.length := List.length_pos_of_ne_nil hne
    have hj : de.proofs.length - 1 < de.proofs.length := Nat.sub_lt hpos Nat.one_pos
    have hget : de.proofs[de.proofs.length - 1]'hj = lastRec := by
      have h1 : de.proofs.getLast? = de.proofs[de.proofs.length - 1]? := List.getLast?_eq_getElem?
      rw [hlast, List.getElem?_eq_getElem hj] at h1
      exact Option.some.inj h1.symm
    have ht : lastRec.target =
        txTargetAt P d sigmaToScalar targetToScalar de.bankSig (de.proofs.length - 1) := by
      rw [← hget]
      exact (hval.2 (de.proofs.length - 1) hj).2.1
    have hlen : de.proofs.length = (de.proofs.length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hlen, txTargetAt_succ, ht]

/-- **Chain-extension validity (§6.3–6.4)**: appending any valid `TransferPackage` to a valid
digital euro chain yields a valid digital euro chain of length `de.proofs.length + 1`. -/
theorem applyTransfer_valid {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN)
    (pkg : TransferPackage P d)
    (hval : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank de)
    (hpkg : ValidTransferPackage P d H_tx sigmaToScalar targetToScalar crs de pkg) :
    ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank
      (applyTransfer P d de pkg) := by
  refine ⟨hval.1, ?_⟩
  intro i hi
  dsimp only [applyTransfer] at hi ⊢
  have hlen : (de.proofs ++ [pkg.record]).length = de.proofs.length + 1 := by simp
  by_cases hlt : i < de.proofs.length
  · have hget : (de.proofs ++ [pkg.record])[i]'hi = de.proofs[i]'hlt :=
      List.getElem_append_left hlt
    rcases hval.2 i hlt with ⟨hgs, hT, hlink, hsig⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hget] using hgs
    · simpa only [hget] using hT
    · rw [hget, prevTheta1At_append_lt P d de.initTheta1 de.proofs pkg.record i hlt]
      exact hlink
    · simpa only [hget] using hsig
  · have heq : i = de.proofs.length := by omega
    subst heq
    have hget : (de.proofs ++ [pkg.record])[de.proofs.length]'hi = pkg.record := by
      simp
    rcases hpkg with ⟨hgs, _, hT, hlink, hsig⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hget] using hgs
    · rw [hget, hT]
      exact nextTargetScalar_eq_txTargetAt P d H_bank H_tx sigmaToScalar targetToScalar
        crs y_bank de hval
    · rw [hget, prevTheta1At_append_eq P d de.initTheta1 de.proofs pkg.record]
      exact hlink
    · simpa only [hget] using hsig

/-- **Honest multi-hop transfer preservation (§6.3–6.4)**: an honest transfer using `tPrev` and
receiver randomization `tRecv` preserves `ValidEuroChain` and updates `lastTheta1` to
`(-tRecv) • g₁`. -/
theorem transfer_preserves_valid {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r kSig tRecv : ZMod (P.G₀.order d))
    (hval : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank de)
    (hprev : lastTheta1 P d de = (-tPrev.val) • P.G₀.generator d) :
    let pkg := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r kSig
      (GSRandomization.ofScalar P d crs tRecv)
    ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank
        (applyTransfer P d de pkg) ∧
      lastTheta1 P d (applyTransfer P d de pkg) = (-tRecv) • P.G₀.generator d := by
  dsimp only
  refine ⟨applyTransfer_valid P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank de _ hval
    (makeTransferPackage_valid P d H_tx sigmaToScalar targetToScalar crs de x tPrev r kSig
      tRecv hprev), ?_⟩
  unfold lastTheta1 applyTransfer prevTheta1At
  simp only [List.length_append, List.length_singleton, Nat.add_one_ne_zero, ↓reduceDIte,
    Nat.add_sub_cancel, List.getElem_append_right (le_refl de.proofs.length), Nat.sub_self,
    List.getElem_cons_zero, makeTransferPackage, gsProveWithRand_θ₁,
    GSRandomization.ofScalar_g1NegPow]

/-- **Deterministic target recomputation (§6.6, line 527)**: in any valid digital euro chain,
the target `T_i` at hop `i` is uniquely determined by `de.bankSig` and `i` alone, justifying
omitting explicit `T_i` elements for size optimization. -/
theorem validChain_targets_determined {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN)
    (hval : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar crs y_bank de)
    (i : ℕ) (hi : i < de.proofs.length) :
    (de.proofs[i]'hi).target = txTargetAt P d sigmaToScalar targetToScalar de.bankSig i :=
  (hval.2 i hi).2.1

/-- **Per-hop TTP extractability on arbitrary valid chains**: for any valid digital euro chain
under trapdoor CRS `td.toCrs`, TTP extraction recovers `(X_i, Y_i)` satisfying
`e(X_i, Y_i) = T_i` at every hop `i`. -/
theorem validChain_every_proof_extracts {SN : Type*}
    (H_bank : P.G₀.Carrier d → SN × P.G₀.Carrier d → ZMod (P.G₀.order d))
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (td : GSTrapdoor P d) (y_bank : P.G₀.Carrier d) (de : DigitalEuro P d SN)
    (hval : ValidEuroChain P d H_bank H_tx sigmaToScalar targetToScalar (td.toCrs P d) y_bank de)
    (i : ℕ) (hi : i < de.proofs.length) :
    P.pair d (gsExtractX P d td.α (de.proofs[i]'hi).proof)
      (gsExtractY P d td.β (de.proofs[i]'hi).proof) = (de.proofs[i]'hi).target :=
  gsVerify_sound P d td (de.proofs[i]'hi).target (de.proofs[i]'hi).proof (hval.2 i hi).1

end ProtocolCorrectness

section DoubleSpending

/-- **Unique First-Divergence Lemma (§6.5, line 522)**: for any two lists `L₁, L₂` such that
neither is a prefix of the other, there exists a unique index `i < min L₁.length L₂.length`
where `L₁` and `L₂` agree on all indices `< i` and differ at `i`. -/
theorem exists_unique_first_divergence {α : Type*} (L₁ L₂ : List α)
    (hnp₁ : ¬ L₁ <+: L₂) (hnp₂ : ¬ L₂ <+: L₁) :
    ∃! i : ℕ, ∃ (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      (∀ (j : ℕ) (hj : j < i),
        L₁[j]'(Nat.lt_trans hj h₁) = L₂[j]'(Nat.lt_trans hj h₂)) ∧
      L₁[i]'h₁ ≠ L₂[i]'h₂ := by
  induction L₁ generalizing L₂ with
  | nil => exact absurd (List.nil_prefix) hnp₁
  | cons a₁ t₁ ih =>
    cases L₂ with
    | nil => exact absurd (List.nil_prefix) hnp₂
    | cons a₂ t₂ =>
      by_cases ha : a₁ = a₂
      · subst ha
        have ht₁ : ¬ t₁ <+: t₂ := fun h => hnp₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have ht₂ : ¬ t₂ <+: t₁ := fun h => hnp₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        obtain ⟨k, ⟨hk₁, hk₂, hpre, hne⟩, huniq⟩ := ih t₂ ht₁ ht₂
        refine ⟨k + 1, ⟨Nat.succ_lt_succ hk₁, Nat.succ_lt_succ hk₂, ?_, ?_⟩, ?_⟩
        · intro j hj
          cases j with
          | zero => rfl
          | succ m => exact hpre m (Nat.lt_of_succ_lt_succ hj)
        · exact hne
        · rintro i ⟨hi₁, hi₂, hpre', hne'⟩
          cases i with
          | zero => exact absurd rfl hne'
          | succ m =>
            have hm : m = k := huniq m ⟨Nat.lt_of_succ_lt_succ hi₁, Nat.lt_of_succ_lt_succ hi₂,
              fun j hj => hpre' (j + 1) (Nat.succ_lt_succ hj), hne'⟩
            rw [hm]
      · refine ⟨0, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _,
          fun _ hj => absurd hj (Nat.not_lt_zero _), ha⟩, ?_⟩
        rintro i ⟨hi₁, hi₂, hpre', _⟩
        cases i with
        | zero => rfl
        | succ m => exact absurd (hpre' 0 (Nat.zero_lt_succ m)) ha

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- **Distinct receiver randomness forces distinct proofs (§6.5, line 522)**: if two receivers
provide distinct randomization scalars `t₁ ≠ t₂`, the resulting transaction proofs have distinct
`θ₁` elements (and hence distinct transaction records). -/
theorem doubleSpend_distinct_theta1_of_ne_rand {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (crs : GSCrs P d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r₁ r₂ kSig₁ kSig₂ t₁ t₂ : ZMod (P.G₀.order d))
    (hne : t₁ ≠ t₂) :
    let pkg₁ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₁ kSig₁
      (GSRandomization.ofScalar P d crs t₁)
    let pkg₂ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₂ kSig₂
      (GSRandomization.ofScalar P d crs t₂)
    pkg₁.record.proof.θ₁ ≠ pkg₂.record.proof.θ₁ ∧ pkg₁.record ≠ pkg₂.record := by
  dsimp only
  have hθ : (makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₁ kSig₁
        (GSRandomization.ofScalar P d crs t₁)).record.proof.θ₁ ≠
      (makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₂ kSig₂
        (GSRandomization.ofScalar P d crs t₂)).record.proof.θ₁ := by
    intro h
    simp only [makeTransferPackage, gsProveWithRand_θ₁, GSRandomization.ofScalar_g1NegPow] at h
    exact hne (neg_inj.mp (P.G₀.smul_generator_injective d h))
  refine ⟨hθ, fun hrec => hθ (congrArg (fun r => r.proof.θ₁) hrec)⟩

/-- **Exact receiver randomness collision probability (§6.5, line 522)**: when two receivers draw
independent uniform scalars `t₁, t₂ ∈ (ZMod p)ˣ`, the probability that `t₁ = t₂` is exactly
`1 / (p - 1)`. -/
theorem doubleSpend_randomness_collision_prob :
    ((PMF.uniformOfFintype ((ZMod (P.G₀.order d))ˣ)).bind fun t₁ =>
      (PMF.uniformOfFintype ((ZMod (P.G₀.order d))ˣ)).map fun t₂ => decide (t₁ = t₂)) true =
      ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hcard : Fintype.card (ZMod (P.G₀.order d))ˣ = P.G₀.order d - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (P.G₀.prime_order d)]
  have hneNat : P.G₀.order d - 1 ≠ 0 := by
    have hgt : 1 < P.G₀.order d := (P.G₀.prime_order d).one_lt
    omega
  have hpos : ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hneNat
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype, hcard]
  have hinner : ∀ t₁ : (ZMod (P.G₀.order d))ˣ,
      (∑ t₂ : (ZMod (P.G₀.order d))ˣ,
        if true = decide (t₁ = t₂) then (((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) else 0) =
        ((P.G₀.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro t₁
    rw [Finset.sum_eq_single t₁]
    · simp
    · intro t₂ _ hne
      simp [hne.symm]
    · intro h
      exact absurd (Finset.mem_univ t₁) h
  simp only [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _), one_mul]

/-- **Negligibility of receiver randomness collisions under CDH (§4 & §6.5)**: under the paper's
CDH assumption for a family of descriptions `desc : ℕ → P.G₀.Desc`, the randomness collision
probability `1 / (order (desc n) - 1)` is negligible in the security parameter `n`. -/
theorem doubleSpend_randomness_collision_negligible (desc : ℕ → P.G₀.Desc)
    (hCDH : P.G₀.CDH fun n => PMF.pure (desc n)) :
    Negligible fun n => ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0)⁻¹ := by
  have hinv : Negligible fun n => (P.G₀.order (desc n) : ℝ≥0)⁻¹ :=
    hCDH.negligible_inv_order
  have h2 : Negligible fun n =>
      (P.G₀.order (desc n) : ℝ≥0)⁻¹ + (P.G₀.order (desc n) : ℝ≥0)⁻¹ :=
    hinv.add hinv
  refine negligible_of_le h2 fun n => ?_
  have hp : 2 ≤ P.G₀.order (desc n) := (P.G₀.prime_order (desc n)).two_le
  have hpos1 : (0 : ℝ≥0) < ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast (show 0 < P.G₀.order (desc n) - 1 by omega)
  have hpos2 : (0 : ℝ≥0) < (P.G₀.order (desc n) : ℝ≥0) := by
    exact_mod_cast (show 0 < P.G₀.order (desc n) by omega)
  have hle : (P.G₀.order (desc n) : ℝ≥0) ≤ 2 * ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0) := by
    exact_mod_cast (show P.G₀.order (desc n) ≤ 2 * (P.G₀.order (desc n) - 1) by omega)
  rw [inv_le_iff_one_le_mul₀' hpos1]
  calc
    (1 : ℝ≥0) = (P.G₀.order (desc n) : ℝ≥0) * (P.G₀.order (desc n) : ℝ≥0)⁻¹ :=
      (mul_inv_cancel₀ hpos2.ne').symm
    _ ≤ (2 * ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0)) * (P.G₀.order (desc n) : ℝ≥0)⁻¹ := by
      gcongr
    _ = ((P.G₀.order (desc n) - 1 : ℕ) : ℝ≥0) *
        ((P.G₀.order (desc n) : ℝ≥0)⁻¹ + (P.G₀.order (desc n) : ℝ≥0)⁻¹) := by
      ring

/-- **Double-Spending Detection — Case 1 (identical pre-deposit history, §6.5, line 520)**:
if two deposited euros share the same pre-deposit history `de.proofs` and both end with an honest
deposit proof by the same user `x`, TTP extraction on both final deposit proofs recovers
`x • g₁`. -/
theorem doubleSpend_case1_equal_pre_deposit {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (td : GSTrapdoor P d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r₁ r₂ kSig₁ kSig₂ t₁ t₂ : ZMod (P.G₀.order d)) :
    let crs := td.toCrs P d
    let dep₁ := applyTransfer P d de (makeTransferPackage P d H_tx sigmaToScalar targetToScalar
      crs de x tPrev r₁ kSig₁ (GSRandomization.ofScalar P d crs t₁))
    let dep₂ := applyTransfer P d de (makeTransferPackage P d H_tx sigmaToScalar targetToScalar
      crs de x tPrev r₂ kSig₂ (GSRandomization.ofScalar P d crs t₂))
    dep₁.proofs.dropLast = dep₂.proofs.dropLast ∧
      gsExtractX P d td.α (dep₁.proofs[de.proofs.length]'(by simp [dep₁, applyTransfer])).proof =
        x.val • P.G₀.generator d ∧
      gsExtractX P d td.α (dep₂.proofs[de.proofs.length]'(by simp [dep₂, applyTransfer])).proof =
        x.val • P.G₀.generator d := by
  dsimp only
  refine ⟨by simp [applyTransfer], ?_, ?_⟩
  · simp only [applyTransfer, makeTransferPackage,
      List.getElem_append_right (le_refl de.proofs.length), Nat.sub_self, List.getElem_cons_zero,
      gsExtractX_gsProveWithRand]
  · simp only [applyTransfer, makeTransferPackage,
      List.getElem_append_right (le_refl de.proofs.length), Nat.sub_self, List.getElem_cons_zero,
      gsExtractX_gsProveWithRand]

/-- **Double-Spending Detection — Case 2 (TTP anonymity revocation, §6.5, lines 522–524)**:
suppose a spender with public key `X = x • g₁` double-spends digital euro `de` in two transactions
whose receivers pick distinct randomness `t₁ ≠ t₂`, followed by arbitrary subsequent transfer
histories `tail₁, tail₂`. Then:
1. The two resulting proof histories `L₁, L₂` agree on all hops `< de.proofs.length` and diverge
   at exact first index `i = de.proofs.length`.
2. TTP knowledge extraction (`gsExtractX`, Eq. 3a) on both `L₁[i]` and `L₂[i]` yields the EXACT
   same public key `X = x • g₁`, revealing the double-spender's registered identity. -/
theorem doubleSpend_ttp_identifies_cheater {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (td : GSTrapdoor P d) (de : DigitalEuro P d SN)
    (x tPrev : (ZMod (P.G₀.order d))ˣ) (r₁ r₂ kSig₁ kSig₂ t₁ t₂ : ZMod (P.G₀.order d))
    (hne : t₁ ≠ t₂) (tail₁ tail₂ : List (TransactionRecord P d)) :
    let crs := td.toCrs P d
    let pkg₁ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₁ kSig₁
      (GSRandomization.ofScalar P d crs t₁)
    let pkg₂ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de x tPrev r₂ kSig₂
      (GSRandomization.ofScalar P d crs t₂)
    let L₁ := de.proofs ++ pkg₁.record :: tail₁
    let L₂ := de.proofs ++ pkg₂.record :: tail₂
    let i := de.proofs.length
    ∃ (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      (∀ (j : ℕ) (hj : j < i), L₁[j]'(Nat.lt_trans hj h₁) = L₂[j]'(Nat.lt_trans hj h₂)) ∧
      L₁[i]'h₁ ≠ L₂[i]'h₂ ∧
      gsExtractX P d td.α (L₁[i]'h₁).proof = x.val • P.G₀.generator d ∧
      gsExtractX P d td.α (L₂[i]'h₂).proof = x.val • P.G₀.generator d ∧
      gsExtractX P d td.α (L₁[i]'h₁).proof = gsExtractX P d td.α (L₂[i]'h₂).proof := by
  dsimp only
  have h₁ : de.proofs.length < (de.proofs ++
      (makeTransferPackage P d H_tx sigmaToScalar targetToScalar (td.toCrs P d) de x tPrev r₁ kSig₁
        (GSRandomization.ofScalar P d (td.toCrs P d) t₁)).record :: tail₁).length := by simp
  have h₂ : de.proofs.length < (de.proofs ++
      (makeTransferPackage P d H_tx sigmaToScalar targetToScalar (td.toCrs P d) de x tPrev r₂ kSig₂
        (GSRandomization.ofScalar P d (td.toCrs P d) t₂)).record :: tail₂).length := by simp
  refine ⟨h₁, h₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [List.getElem_append_left hj, List.getElem_append_left hj]
  · simp only [List.getElem_append_right (le_refl de.proofs.length), Nat.sub_self,
      List.getElem_cons_zero]
    exact (doubleSpend_distinct_theta1_of_ne_rand P d H_tx sigmaToScalar targetToScalar
      (td.toCrs P d) de x tPrev r₁ r₂ kSig₁ kSig₂ t₁ t₂ hne).2
  · simp only [makeTransferPackage, List.getElem_append_right (le_refl de.proofs.length),
      Nat.sub_self, List.getElem_cons_zero, gsExtractX_gsProveWithRand]
  · simp only [makeTransferPackage, List.getElem_append_right (le_refl de.proofs.length),
      Nat.sub_self, List.getElem_cons_zero, gsExtractX_gsProveWithRand]
  · simp only [makeTransferPackage, List.getElem_append_right (le_refl de.proofs.length),
      Nat.sub_self, List.getElem_cons_zero, gsExtractX_gsProveWithRand]

/-- **Same-randomness double-spending mismatch (§6.5, line 524)**: if a double-spender happens to
receive identical randomization `t` from two distinct receivers `x₁ ≠ x₂` and reuses `(r, kSig)` so
that hop `i` produces identical records, and the two receivers then spend their copies at hop
`i + 1` with distinct next randomizations `t₁' ≠ t₂'`, then the first divergence shifts to `i + 1`
where TTP extraction yields distinct public keys `x₁ • g₁ ≠ x₂ • g₁`. -/
theorem doubleSpend_same_rand_mismatch {SN : Type*}
    (H_tx : P.G₀.Carrier d → P.G₀.Carrier d → ZMod (P.G₀.order d))
    (sigmaToScalar : BlindSchnorrSignature P.G₀ d → ZMod (P.G₀.order d))
    (targetToScalar : P.GT.Carrier d → ZMod (P.G₀.order d))
    (td : GSTrapdoor P d) (de : DigitalEuro P d SN)
    (xCheater tPrev : (ZMod (P.G₀.order d))ˣ) (r kSig : ZMod (P.G₀.order d))
    (tShared : (ZMod (P.G₀.order d))ˣ)
    (xRecv₁ xRecv₂ : (ZMod (P.G₀.order d))ˣ) (hRecvNe : xRecv₁ ≠ xRecv₂)
    (r₁' r₂' kSig₁' kSig₂' t₁' t₂' : ZMod (P.G₀.order d)) (htNe : t₁' ≠ t₂') :
    let crs := td.toCrs P d
    let sharedPkg := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de
      xCheater tPrev r kSig (GSRandomization.ofScalar P d crs tShared.val)
    let deMid := applyTransfer P d de sharedPkg
    let next₁ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs deMid
      xRecv₁ tShared r₁' kSig₁' (GSRandomization.ofScalar P d crs t₁')
    let next₂ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs deMid
      xRecv₂ tShared r₂' kSig₂' (GSRandomization.ofScalar P d crs t₂')
    let L₁ := (applyTransfer P d deMid next₁).proofs
    let L₂ := (applyTransfer P d deMid next₂).proofs
    let idx := de.proofs.length + 1
    ∃ (h₁ : idx < L₁.length) (h₂ : idx < L₂.length),
      (∀ (j : ℕ) (hj : j < idx), L₁[j]'(Nat.lt_trans hj h₁) = L₂[j]'(Nat.lt_trans hj h₂)) ∧
      L₁[idx]'h₁ ≠ L₂[idx]'h₂ ∧
      gsExtractX P d td.α (L₁[idx]'h₁).proof ≠ gsExtractX P d td.α (L₂[idx]'h₂).proof := by
  dsimp only
  set crs := td.toCrs P d
  set sharedPkg := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs de
    xCheater tPrev r kSig (GSRandomization.ofScalar P d crs tShared.val)
  set deMid := applyTransfer P d de sharedPkg
  set next₁ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs deMid
    xRecv₁ tShared r₁' kSig₁' (GSRandomization.ofScalar P d crs t₁')
  set next₂ := makeTransferPackage P d H_tx sigmaToScalar targetToScalar crs deMid
    xRecv₂ tShared r₂' kSig₂' (GSRandomization.ofScalar P d crs t₂')
  have hmidLen : deMid.proofs.length = de.proofs.length + 1 := by simp [deMid, applyTransfer]
  have h₁ : de.proofs.length + 1 < (applyTransfer P d deMid next₁).proofs.length := by
    simp [applyTransfer, hmidLen]
  have h₂ : de.proofs.length + 1 < (applyTransfer P d deMid next₂).proofs.length := by
    simp [applyTransfer, hmidLen]
  refine ⟨h₁, h₂, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : j < deMid.proofs.length := by omega
    simp only [applyTransfer]
    rw [List.getElem_append_left hj', List.getElem_append_left hj']
  · simp only [applyTransfer, ← hmidLen, List.getElem_append_right (le_refl deMid.proofs.length),
      Nat.sub_self, List.getElem_cons_zero]
    intro hrec
    have hθ : next₁.record.proof.θ₁ = next₂.record.proof.θ₁ :=
      congrArg (fun rec => rec.proof.θ₁) hrec
    simp only [next₁, next₂, makeTransferPackage, gsProveWithRand_θ₁,
      GSRandomization.ofScalar_g1NegPow] at hθ
    exact htNe (neg_inj.mp (P.G₀.smul_generator_injective d hθ))
  · simp only [applyTransfer, ← hmidLen, List.getElem_append_right (le_refl deMid.proofs.length),
      Nat.sub_self, List.getElem_cons_zero]
    have hx₁ : gsExtractX P d td.α next₁.record.proof = xRecv₁.val • P.G₀.generator d := by
      simp only [next₁, makeTransferPackage, crs, gsExtractX_gsProveWithRand]
    have hx₂ : gsExtractX P d td.α next₂.record.proof = xRecv₂.val • P.G₀.generator d := by
      simp only [next₂, makeTransferPackage, crs, gsExtractX_gsProveWithRand]
    rw [hx₁, hx₂]
    intro heq
    exact hRecvNe (Units.ext (P.G₀.smul_generator_injective d heq))

end DoubleSpending

end Papers.arxiv_2407_13776

end
