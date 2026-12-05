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

public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.LawfulXor.Equiv

/-!
# Core Definitions and Quantum Threat Context for QKD-Tor (`arXiv:2405.06126`)

Formalizes the foundational structures for the Quantum-Resistant Tor architecture of
Rahman, DiAdamo, Mehic, and Fleming (`arXiv:2405.06126`, Sections I--III):

- Three-hop Tor circuits (`TorCircuit`) and pairwise-distinctness of circuit participants
  (`main.tex:96-98, 145, 161`).
- Identity-decoupled Key Management System (`KeyStore`), indexing symmetric keys by network-wide
  unique key identifiers rather than remote party identities (`main.tex:151-152`).
- Information-theoretic secrecy and anonymity (`HidesSecret`), proved equivalent to posterior
  invariance under arbitrary priors via
  `Cslib.Probability.PMF.posteriorDist_eq_prior_of_outputIndist` (`main.tex:106, 145, 208-215`).
- Multi-round fresh one-time-pad locking (`vecOTP`) built directly on
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp` (`main.tex:200, 223`).
- Direct upstream recalls of `CslibFrontier` results formalizing the Section I--II quantum threat
  model: Grover's quadratic speedup halving `n`-bit symmetric security to `n / 2` bits
  (`main.tex:113`), and the reliance of RSA and Diffie-Hellman key exchange on computational
  hardness assumptions (`main.tex:98, 100`).

## Main definitions

- `Papers.arxiv_2405_06126.TorCircuit`: five-party Tor circuit
  `(client, entry, middle, exit, dest)`.
- `Papers.arxiv_2405_06126.KeyStore`: identity-decoupled KMS keyed by unique key identifiers.
- `Papers.arxiv_2405_06126.HidesSecret`: information-theoretic output indistinguishability.
- `Papers.arxiv_2405_06126.vecOTP`: `r`-round fresh one-time pad over `BitVec l`.

## Main results

- `Papers.arxiv_2405_06126.HidesSecret.posteriorDist_eq_prior`: exact posterior invariance under
  any prior distribution (everlasting / information-theoretic secrecy against unbounded
  adversaries).
- `Papers.arxiv_2405_06126.vecOTP_perfectlySecret`: fresh multi-round OTP locking achieves
  perfect secrecy.
- `Papers.arxiv_2405_06126.grover_symmetric_key_halving`: `n`-bit key search succeeds with
  probability `≥ 1 - 2⁻ⁿ` in at most `π · 2^(n/2) / 4` quantum queries (`main.tex:113`).
- `Papers.arxiv_2405_06126.rsa_keyExchange_security_iff_oneWay` and
  `Papers.arxiv_2405_06126.dh_keyExchange_security_of_ddh`: classical Tor key-exchange security
  depends on computational RSA / DDH assumptions (`main.tex:98, 100`).
-/

public section

namespace Papers.arxiv_2405_06126

open Cslib.Probability.PMF
open Cslib.Crypto.Protocols.PerfectSecrecy

/-- A three-hop Tor circuit with `l`-bit node addresses: the Tor client, entry node, middle node,
exit node, and final destination (`main.tex:96, 145, 161`). -/
@[ext]
structure TorCircuit (l : ℕ) where
  /-- The initiating Tor client identity. -/
  client : BitVec l
  /-- The entry (guard) relay node. -/
  entry : BitVec l
  /-- The middle relay node. -/
  middle : BitVec l
  /-- The exit relay node. -/
  exit : BitVec l
  /-- The final destination host. -/
  dest : BitVec l
  deriving DecidableEq

/-- All five participants of a Tor circuit are pairwise distinct (`main.tex:96, 145`). -/
def TorCircuit.PairwiseDistinct {l : ℕ} (c : TorCircuit l) : Prop :=
  [c.client, c.entry, c.middle, c.exit, c.dest].Nodup

/-- Characterization of `TorCircuit.PairwiseDistinct` in terms of list non-duplication. -/
theorem TorCircuit.pairwiseDistinct_iff {l : ℕ} (c : TorCircuit l) :
    c.PairwiseDistinct ↔ [c.client, c.entry, c.middle, c.exit, c.dest].Nodup := by
  rfl

/-- An identity-decoupled Key Management System (KMS) mapping network-wide unique key identifiers
to locally stored `l`-bit symmetric keys without storing partner identities (`main.tex:151-152`). -/
@[ext]
structure KeyStore (KeyID : Type*) (l : ℕ) where
  /-- Lookup a symmetric key by its network-wide unique key identifier. -/
  lookup : KeyID → Option (BitVec l)

/-- The empty KMS containing no keys. -/
def KeyStore.empty {KeyID : Type*} {l : ℕ} : KeyStore KeyID l where
  lookup := fun _ ↦ none

/-- A KMS storing a single key `k` under unique identifier `kid`. -/
def KeyStore.singleton {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    (kid : KeyID) (k : BitVec l) : KeyStore KeyID l where
  lookup := fun id ↦ if id = kid then some k else none

/-- Insert a key `k` under unique identifier `kid` into an existing KMS. -/
def KeyStore.insert {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    (kms : KeyStore KeyID l) (kid : KeyID) (k : BitVec l) : KeyStore KeyID l where
  lookup := fun id ↦ if id = kid then some k else kms.lookup id

/-- Predicate asserting that a KMS locally stores a key for identifier `kid`. -/
def KeyStore.HasKey {KeyID : Type*} {l : ℕ} (kms : KeyStore KeyID l) (kid : KeyID) : Prop :=
  (kms.lookup kid).isSome

@[simp]
theorem KeyStore.lookup_empty {KeyID : Type*} {l : ℕ} (kid : KeyID) :
    (KeyStore.empty : KeyStore KeyID l).lookup kid = none := by
  simp [KeyStore.empty]

@[simp]
theorem KeyStore.lookup_singleton_self {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    (kid : KeyID) (k : BitVec l) :
    (KeyStore.singleton kid k).lookup kid = some k := by
  simp [KeyStore.singleton]

@[simp]
theorem KeyStore.lookup_singleton_ne {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    {kid₁ kid₂ : KeyID} (h : kid₁ ≠ kid₂) (k : BitVec l) :
    (KeyStore.singleton kid₂ k).lookup kid₁ = none := by
  simp [KeyStore.singleton, h]

@[simp]
theorem KeyStore.lookup_insert_self {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    (kms : KeyStore KeyID l) (kid : KeyID) (k : BitVec l) :
    (kms.insert kid k).lookup kid = some k := by
  simp [KeyStore.insert]

@[simp]
theorem KeyStore.lookup_insert_ne {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    (kms : KeyStore KeyID l) {kid₁ kid₂ : KeyID} (h : kid₁ ≠ kid₂) (k : BitVec l) :
    (kms.insert kid₂ k).lookup kid₁ = kms.lookup kid₁ := by
  simp [KeyStore.insert, h]

/-- A node whose KMS holds only `kid₂` cannot look up a key stored under a distinct identifier
`kid₁ ≠ kid₂` (`main.tex:152`). -/
theorem KeyStore.not_hasKey_singleton_of_ne {KeyID : Type*} [DecidableEq KeyID] {l : ℕ}
    {kid₁ kid₂ : KeyID} (h : kid₁ ≠ kid₂) (k : BitVec l) :
    ¬ (KeyStore.singleton kid₂ k).HasKey kid₁ := by
  simp [KeyStore.HasKey, h]

/-- Information-theoretic zero-leakage secrecy/anonymity: the observable view distribution
`viewDist s` is identical for all values of the hidden secret `s` (`main.tex:106, 145, 208-215`). -/
def HidesSecret {Secret View : Type*} (viewDist : Secret → PMF View) : Prop :=
  ∀ s₀ s₁ : Secret, viewDist s₀ = viewDist s₁

/-- Characterization of `HidesSecret`. -/
theorem hidesSecret_iff {Secret View : Type*} (viewDist : Secret → PMF View) :
    HidesSecret viewDist ↔ ∀ s₀ s₁ : Secret, viewDist s₀ = viewDist s₁ := by
  rfl

/-- If `viewDist` satisfies `HidesSecret`, then conditioning on any observable view `v` leaves any
prior distribution `prior` over secrets completely unchanged — formalizing information-theoretic
("everlasting") secrecy against computationally unbounded adversaries (`main.tex:104, 106`). -/
theorem HidesSecret.posteriorDist_eq_prior {Secret View : Type*}
    {viewDist : Secret → PMF View} (h : HidesSecret viewDist)
    (prior : PMF Secret) (v : View) (hv : v ∈ (prior.bind viewDist).support) :
    posteriorDist prior viewDist v hv = prior :=
  posteriorDist_eq_prior_of_outputIndist prior viewDist h v hv

/-- Post-processing a secret-hiding view by any deterministic function `f` preserves secrecy. -/
theorem HidesSecret.map {Secret View View' : Type*}
    {viewDist : Secret → PMF View} (h : HidesSecret viewDist) (f : View → View') :
    HidesSecret (fun s ↦ (viewDist s).map f) := fun s₀ s₁ ↦ by
  dsimp only
  rw [h s₀ s₁]

/-- Post-processing a secret-hiding view by any randomized channel `g` preserves secrecy. -/
theorem HidesSecret.bind {Secret View View' : Type*}
    {viewDist : Secret → PMF View} (h : HidesSecret viewDist) (g : View → PMF View') :
    HidesSecret (fun s ↦ (viewDist s).bind g) := fun s₀ s₁ ↦ by
  dsimp only
  rw [h s₀ s₁]

/-- A channel whose output distribution does not depend on the secret satisfies `HidesSecret`. -/
theorem hidesSecret_const {Secret View : Type*} (d : PMF View) :
    HidesSecret (fun _ : Secret ↦ d) := fun _ _ ↦ rfl

/-- Single-block `l`-bit one-time pad achieves perfect secrecy (recalled directly from
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`, `main.tex:200, 212`). -/
theorem otp_single_perfectlySecret (l : ℕ) : (otp l).PerfectlySecret :=
  otp_perfectlySecret l

/-- Masking a fixed `l`-bit string `m` with a uniformly random `l`-bit key produces the uniform
distribution on `BitVec l`. -/
theorem uniform_bitVec_xor_map (l : ℕ) (m : BitVec l) :
    (uniformOfFintype (BitVec l)).map (fun k ↦ k ^^^ m) = uniformOfFintype (BitVec l) := by
  have hfun : (fun k : BitVec l ↦ k ^^^ m) = ⇑(Equiv.xor m) :=
    funext fun k ↦ BitVec.xor_comm k m
  rw [hfun]
  exact uniformOfFintype_map_equiv (Equiv.xor m)

/-- Componentwise XOR equivalence on `r`-round `l`-bit vectors. -/
private def vecXorEquiv (r l : ℕ) (m : Fin r → BitVec l) :
    (Fin r → BitVec l) ≃ (Fin r → BitVec l) where
  toFun k i := k i ^^^ m i
  invFun c i := c i ^^^ m i
  left_inv k := funext fun i ↦ by
    change (k i ^^^ m i) ^^^ m i = k i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv c := funext fun i ↦ by
    change (c i ^^^ m i) ^^^ m i = c i
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Multi-round fresh one-time pad over `r` independent `l`-bit messages, modeling the
non-reused OTP key segments used across synchronization and post-processing rounds
(`main.tex:200, 223`). -/
noncomputable def vecOTP (r l : ℕ) :
    EncScheme (Fin r → BitVec l) (Fin r → BitVec l) (Fin r → BitVec l) :=
  EncScheme.ofPure
    (uniformOfFintype (Fin r → BitVec l))
    (fun k m i ↦ k i ^^^ m i)
    (fun k c i ↦ k i ^^^ c i)
    fun k m ↦ funext fun i ↦ by
      change k i ^^^ (k i ^^^ m i) = m i
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- The ciphertext distribution of `vecOTP r l` is uniform over `Fin r → BitVec l`, independent
of the `r`-round plaintext vector `m`. -/
theorem vecOTP_ciphertextDist_eq_uniform (r l : ℕ) (m : Fin r → BitVec l) :
    (vecOTP r l).ciphertextDist m = uniformOfFintype (Fin r → BitVec l) := by
  have hmap : (vecOTP r l).ciphertextDist m =
      (uniformOfFintype (Fin r → BitVec l)).map (vecXorEquiv r l m) := by
    simp [vecOTP, EncScheme.ciphertextDist, EncScheme.ofPure, PMF.map, Function.comp_def,
      vecXorEquiv]
  rw [hmap, uniformOfFintype_map_equiv]

/-- Masking an `r`-round vector `m : Fin r → BitVec l` with uniform fresh OTP segments produces
the uniform distribution on `Fin r → BitVec l`. -/
theorem uniform_vec_xor_map (r l : ℕ) (m : Fin r → BitVec l) :
    (uniformOfFintype (Fin r → BitVec l)).map (fun k i ↦ k i ^^^ m i) =
      uniformOfFintype (Fin r → BitVec l) :=
  uniformOfFintype_map_equiv (vecXorEquiv r l m)

/-- Multi-round fresh OTP locking achieves perfect secrecy (`main.tex:200`). -/
theorem vecOTP_perfectlySecret (r l : ℕ) : (vecOTP r l).PerfectlySecret :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mpr fun m₀ m₁ ↦
    (vecOTP_ciphertextDist_eq_uniform r l m₀).trans
      (vecOTP_ciphertextDist_eq_uniform r l m₁).symm

/-- Multi-round fresh OTP locking hides the entire `r`-round plaintext vector. -/
theorem vecOTP_hidesSecret (r l : ℕ) :
    HidesSecret (fun m : Fin r → BitVec l ↦ (vecOTP r l).ciphertextDist m) :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist _).mp (vecOTP_perfectlySecret r l)

/-- **Grover's quadratic speedup against `n`-bit symmetric keys** (`main.tex:113`):
searching an `n`-bit key space (`N = 2ⁿ`, `n ≥ 1`) with Grover's quantum search algorithm succeeds
with probability at least `1 - 2⁻ⁿ` in at most `π · 2^(n/2) / 4` quantum queries, halving the
effective symmetric bit-security from `n` to `n / 2`. Instantiates
`Cslib.Quantum.grover_success`. -/
theorem grover_symmetric_key_halving {n : ℕ} (hn : 1 ≤ n) (z : Fin (2 ^ n)) :
    1 - ((2 ^ n : ℕ) : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ n)) (Cslib.Quantum.uniform (2 ^ n))
          (Cslib.Quantum.marked z) ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ n))⌋₊ : ℝ) ≤
        Real.pi * (2 : ℝ) ^ ((n : ℝ) / 2) / 4 := by
  have hN : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have ⟨hprob, hqueries⟩ := Cslib.Quantum.grover_success hN z
  refine ⟨hprob, ?_⟩
  have hsqrt : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div, ← div_eq_mul_inv]
  rw [← hsqrt]
  exact hqueries

/-- **Grover's halving on `2m`-bit symmetric keys** (`main.tex:113`): for even key length `2m`
(`m ≥ 1`), Grover's algorithm finds the key with probability `≥ 1 - 2⁻²ᵐ` in at most
`π · 2ᵐ / 4` quantum queries. -/
theorem grover_even_key_halving {m : ℕ} (hm : 1 ≤ m) (z : Fin (2 ^ (2 * m))) :
    1 - ((2 ^ (2 * m) : ℕ) : ℝ)⁻¹ ≤
      Cslib.Quantum.regProb
        (Cslib.Quantum.run (Cslib.Quantum.grover (2 ^ (2 * m)))
          (Cslib.Quantum.uniform (2 ^ (2 * m)))
          (Cslib.Quantum.marked z)
          ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ (2 * m)))⌋₊) z ∧
      (⌊Real.pi / (4 * Cslib.Quantum.groverAngle (2 ^ (2 * m)))⌋₊ : ℝ) ≤
        Real.pi * (2 ^ m : ℝ) / 4 := by
  have h2m : 1 ≤ 2 * m := by omega
  have ⟨hprob, hqueries⟩ := grover_symmetric_key_halving h2m z
  refine ⟨hprob, ?_⟩
  have hexp : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 ^ m : ℝ) := by
    push_cast
    rw [mul_div_cancel_left₀ (m : ℝ) (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  simpa [hexp] using hqueries

/-- **RSA key-exchange computational assumption** (`main.tex:98, 100`): anonymous key-exchange
security of RSA key exchange is equivalent to the computational one-wayness assumption
`RSAOneWay` (recalled directly from `CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA`). -/
theorem rsa_keyExchange_security_iff_oneWay (gen : Cslib.Crypto.RSAGen) :
    (Cslib.Crypto.rsaKeyExchange gen).AnonKESecure
      (Cslib.Crypto.TrapdoorFunction.encTranscript Cslib.Crypto.encRSAPublicKey
        Cslib.Crypto.RSAPublicKey.encResidue)
      (fun t ↦ t.publicKey.encResidue) ↔ Cslib.Crypto.RSAOneWay gen :=
  Cslib.Crypto.rsaKeyExchange_anonKESecure_iff_rsaOneWay gen

/-- **Diffie-Hellman key-exchange computational assumption** (`main.tex:98, 100`): eavesdropper
security of Diffie-Hellman key exchange holds under the computational DDH assumption
(recalled directly from `CslibFrontier.Crypto.Computational.KeyExchange`). -/
theorem dh_keyExchange_security_of_ddh {F : Cslib.Crypto.PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) :
    (F.dhKeyExchange setup).EavSecure F.encDHTranscript F.encDHKey (fun _ ↦ F.dhIdealKey) :=
  Cslib.Crypto.PrimeOrderGroupFamily.DDH.dhKeyExchange_eavSecure_ideal hDDH

end Papers.arxiv_2405_06126
