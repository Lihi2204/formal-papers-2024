module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolun Li, Srijoni Majumdar, Evangelos
   Pournaras, "Send Message to the Future? Blockchain-based Time Machines for Decentralized
   Reveal of Locked Information", arXiv:2401.05947, https://arxiv.org/abs/2401.05947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Crypto.Protocols.SecretSharing.Shamir
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import Mathlib.Data.BitVec
public import Mathlib.Data.Nat.Bitwise
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Lagrange

/-!
# Reveal-Verifiable Secret Sharing Protocol on a Public Broadcast Channel

This module formalizes the cryptographic protocol of Section 5 ("Secret Sharing with
Reveal-Verifiability on Public Communication Channel", `main.tex:248-329`) and the cryptographic
background of Section 2.2 (`main.tex:123-149`) from Li, Majumdar, and Pournaras
(`arXiv:2401.05947`).

The protocol operates over a prime-order pairing group family `Cslib.Crypto.PairingGroupFamily`
`(G₁, G₂, G_T, e)` (using the additive group convention of `CslibFrontier`, where the paper's
`g^a` is written `a • g`), together with a finite-field Shamir parameter bundle
`Cslib.Crypto.Protocols.SecretSharing.Shamir.Params F (Fin n)` whose reconstruction threshold is
`t = params.threshold + 1` (with `1 ≤ t ≤ n`).

## Main definitions

- `Papers.arxiv_2401_05947.OneTimeMask`: an invertible one-time masking primitive (instantiated
  by field addition `OneTimeMask.add`, `BitVec` XOR `OneTimeMask.bitVecXor`, and `ZMod p` bitwise
  XOR `OneTimeMask.zmodNatXor` matching Appendix A).
- `Papers.arxiv_2401_05947.publicKey`, `clientShare`, `holderShare`, `clientBroadcast`:
  Diffie–Hellman key setup and share derivation (`main.tex:289-291, 315, 318, 324`).
- `Papers.arxiv_2401_05947.verifyClient`, `verifyShare`: bilinear-pairing checks
  `e(a, g₂) = e(g₁, b)` and `e(s, g₂) = e(pk, b)` (`main.tex:291, 326, 383`).
- `Papers.arxiv_2401_05947.directNodes`, `sharingPoly`, `maskedEval`, `recoverEval`,
  `reconstructKey`: the degree-`< t` Lagrange interpolation through
  `(0, k), (1, s₁), ..., (t-1, s_{t-1})`, masked ciphertexts `α_t, ..., α_n`, and threshold-`t`
  recovery (`main.tex:293, 316-317, 327`).

## Main results

- `Papers.arxiv_2401_05947.holderShare_eq_clientShare`: secret holders and clients derive the
  same share `(r * sk) • g₁`.
- `Papers.arxiv_2401_05947.verifyShare_iff_eq_clientShare`: under an honest client broadcast,
  bilinear pairing verification is both complete and sound.
- `Papers.arxiv_2401_05947.reconstructKey_eq_secret` and `reconstructKey_of_verified_shares`:
  any `t` verified shares reconstruct the symmetric key `k` and decrypt the message `m`.
- `Papers.arxiv_2401_05947.background_shamir_correct`, `background_shamir_privacy`, and
  `background_otp_perfectlySecret`: 1:1 recalls of upstream `Cslib` Shamir and OTP theorems.
-/

public section

namespace Papers.arxiv_2401_05947

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing

/-! ### Invertible one-time masking primitive -/

/-- An invertible one-time masking operation (`main.tex:293, 317, 327`): a one-time key masks a
polynomial evaluation `P(i)` into a published ciphertext `α_i`, and recovers `P(i)` upon reveal. -/
@[ext]
structure OneTimeMask (Key Plain Cipher : Type*) where
  /-- Encrypts a plaintext evaluation using a one-time share key. -/
  enc : Key → Plain → Cipher
  /-- Decrypts a published ciphertext using the revealed share key. -/
  dec : Key → Cipher → Plain
  /-- Decryption inverts encryption for every key and plaintext. -/
  dec_enc : ∀ k x, dec k (enc k x) = x

attribute [simp] OneTimeMask.dec_enc

/-- Additive one-time masking `enc k x = x + k`, `dec k c = c - k` over any additive group
(which equals XOR in characteristic 2). -/
@[expose] def OneTimeMask.add (G : Type*) [AddGroup G] : OneTimeMask G G G where
  enc k x := x + k
  dec k c := c - k
  dec_enc _ _ := add_sub_cancel_right _ _

/-- Bitwise XOR one-time masking on `BitVec l`, matching `Cslib.Crypto.Protocols.PerfectSecrecy.otp`
(`main.tex:293`). -/
@[expose] def OneTimeMask.bitVecXor (l : ℕ) : OneTimeMask (BitVec l) (BitVec l) (BitVec l) where
  enc k x := x ^^^ k
  dec k c := c ^^^ k
  dec_enc k x := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Bitwise natural-number XOR masking on `ZMod p`, matching the Appendix A encoding
`α_i = P(i).val ^^^ s_i.val` (`main.tex:528-530`). -/
@[expose] def OneTimeMask.zmodNatXor (p : ℕ) [NeZero p] :
    OneTimeMask (ZMod p) (ZMod p) ℕ where
  enc k x := x.val ^^^ k.val
  dec k c := ((c ^^^ k.val : ℕ) : ZMod p)
  dec_enc k x := by
    simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, ZMod.natCast_zmod_val]

/-! ### Diffie–Hellman shares and bilinear-pairing verification -/

section PairingOps

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Holder public key `pk = g₁^{sk}`, written additively as `sk • g₁` (`main.tex:289`). -/
@[expose] def publicKey (sk : ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  sk • P.G₀.generator d

/-- Client-computed secret share `s = pk^r`, written additively as `r • pk` (`main.tex:315`). -/
@[expose] def clientShare (pk : P.G₀.Carrier d) (r : ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  r • pk

/-- Holder-derived secret share `s = a^{sk}`, written additively as `sk • a` (`main.tex:324`). -/
@[expose] def holderShare (a : P.G₀.Carrier d) (sk : ZMod (P.G₀.order d)) : P.G₀.Carrier d :=
  sk • a

/-- Client broadcast pair `(g₁^r, g₂^r)`, written additively as `(r • g₁, r • g₂)`
(`main.tex:318-319`). -/
@[expose] def clientBroadcast (r : ZMod (P.G₀.order d)) : P.G₀.Carrier d × P.G₁.Carrier d :=
  (r • P.G₀.generator d, r • P.G₁.generator d)

/-- Public bilinear-pairing consistency check on a client broadcast `(a, b)`:
`e(a, g₂) = e(g₁, b)` (`main.tex:390`). -/
def verifyClient (a : P.G₀.Carrier d) (b : P.G₁.Carrier d) : Prop :=
  P.pair d a (P.G₁.generator d) = P.pair d (P.G₀.generator d) b

/-- Public bilinear-pairing reveal-verification check on a submitted share `s`:
`e(s, g₂) = e(pk, b)` (`main.tex:291, 326, 383`). -/
def verifyShare (pk : P.G₀.Carrier d) (b : P.G₁.Carrier d) (s : P.G₀.Carrier d) : Prop :=
  P.pair d s (P.G₁.generator d) = P.pair d pk b

/-- Pairing equation characterization of `verifyClient`. -/
theorem verifyClient_iff (a : P.G₀.Carrier d) (b : P.G₁.Carrier d) :
    verifyClient P d a b ↔ P.pair d a (P.G₁.generator d) = P.pair d (P.G₀.generator d) b :=
  Iff.rfl

/-- Pairing equation characterization of `verifyShare`. -/
theorem verifyShare_iff (pk : P.G₀.Carrier d) (b : P.G₁.Carrier d) (s : P.G₀.Carrier d) :
    verifyShare P d pk b s ↔ P.pair d s (P.G₁.generator d) = P.pair d pk b :=
  Iff.rfl

/-- First component of `clientBroadcast P d r` is `r • g₁`. -/
theorem clientBroadcast_fst (r : ZMod (P.G₀.order d)) :
    (clientBroadcast P d r).1 = r • P.G₀.generator d :=
  rfl

/-- Second component of `clientBroadcast P d r` is `r • g₂`. -/
theorem clientBroadcast_snd (r : ZMod (P.G₀.order d)) :
    (clientBroadcast P d r).2 = r • P.G₁.generator d :=
  rfl

/-- The holder-derived share on `r • g₁` equals `(sk * r) • g₁`. -/
theorem holderShare_smul_generator (r sk : ZMod (P.G₀.order d)) :
    holderShare P d (r • P.G₀.generator d) sk = (sk * r) • P.G₀.generator d :=
  smul_smul sk r _

/-- Pairing verification of `holderShare P d (r • g₁) sk` against `r' • g₂` reduces to scalar
equality `sk * r = sk * r'` (`main.tex:390`). -/
theorem verifyShare_holderShare_smul_iff (sk r r' : ZMod (P.G₀.order d)) :
    verifyShare P d (publicKey P d sk) (r' • P.G₁.generator d)
      (holderShare P d (r • P.G₀.generator d) sk) ↔ sk * r = sk * r' := by
  simp only [verifyShare, publicKey, holderShare, smul_smul, map_smul, LinearMap.smul_apply,
    P.pair_generator, mul_comm r' sk]
  exact (P.GT.toFamily.smul_generator_injective d).eq_iff

/-- The client-computed share of `publicKey P d sk` equals `(r * sk) • g₁`. -/
theorem clientShare_publicKey (sk r : ZMod (P.G₀.order d)) :
    clientShare P d (publicKey P d sk) r = (r * sk) • P.G₀.generator d := by
  simp only [clientShare, publicKey, smul_smul]

/-- The holder-derived share from `(clientBroadcast P d r).1` equals `(r * sk) • g₁`. -/
theorem holderShare_clientBroadcast (sk r : ZMod (P.G₀.order d)) :
    holderShare P d (clientBroadcast P d r).1 sk = (r * sk) • P.G₀.generator d := by
  simp only [holderShare, clientBroadcast, smul_smul, mul_comm]

/-- Client and holder agree on the secret share: `a^{sk} = pk^r = g₁^{r · sk}`
(`main.tex:289, 315, 324`). -/
theorem holderShare_eq_clientShare (sk r : ZMod (P.G₀.order d)) :
    holderShare P d (clientBroadcast P d r).1 sk = clientShare P d (publicKey P d sk) r := by
  rw [holderShare_clientBroadcast, clientShare_publicKey]

/-- An honest client broadcast `(g₁^r, g₂^r)` always passes the client consistency check. -/
theorem verifyClient_clientBroadcast (r : ZMod (P.G₀.order d)) :
    verifyClient P d (clientBroadcast P d r).1 (clientBroadcast P d r).2 := by
  simp only [verifyClient, clientBroadcast, map_smul, LinearMap.smul_apply]

/-- Characterization of `verifyShare` under an honest client broadcast `b = r • g₂`
(`main.tex:291, 304, 326`): a submitted share `s'` passes pairing verification if and only if it
equals the exact secret share `(r * sk) • g₁`. -/
theorem verifyShare_iff_eq_clientShare (sk r : ZMod (P.G₀.order d)) (s' : P.G₀.Carrier d) :
    verifyShare P d (publicKey P d sk) (clientBroadcast P d r).2 s' ↔
      s' = clientShare P d (publicKey P d sk) r := by
  obtain ⟨α, rfl⟩ := P.G₀.smul_generator_surjective d s'
  simp only [verifyShare, publicKey, clientBroadcast, clientShare, smul_smul,
    map_smul, LinearMap.smul_apply, P.pair_generator]
  constructor
  · intro h
    rw [P.GT.toFamily.smul_generator_injective d h]
  · intro h
    rw [P.G₀.smul_generator_injective d h]

/-- An honest holder's derived share always passes reveal-verification (`main.tex:291, 326`). -/
theorem verifyShare_holderShare (sk r : ZMod (P.G₀.order d)) :
    verifyShare P d (publicKey P d sk) (clientBroadcast P d r).2
      (holderShare P d (clientBroadcast P d r).1 sk) := by
  rw [verifyShare_iff_eq_clientShare, holderShare_eq_clientShare]

end PairingOps

/-! ### Polynomial construction, masked evaluations, and threshold reconstruction -/

section SecretSharingProtocol

variable {F C : Type*} [Field F] {n : ℕ}

/-- The `t = params.threshold + 1` direct interpolation nodes: `none` (corresponding to `(0, k)`)
together with `some i` for the first `t - 1 = params.threshold` holders `i.1 < params.threshold`
(`main.tex:293, 316`). -/
def directNodes (params : Shamir.Params F (Fin n)) : Finset (Option (Fin n)) :=
  insert none ((Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).image some)

/-- The cardinality of `directNodes params` equals the reconstruction threshold
`t = params.threshold + 1`. -/
theorem card_directNodes (params : Shamir.Params F (Fin n)) :
    (directNodes params).card = params.threshold + 1 := by
  have hnotmem : (none : Option (Fin n)) ∉
      (Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).image some := by
    simp
  rw [directNodes, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ (Option.some_injective _)]
  have hlt : params.threshold < n := by
    simpa [Fintype.card_fin] using params.threshold_lt_card
  have hbij :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).card = params.threshold := by
    refine (Finset.card_bij (fun (i : Fin n) _ ↦ (i.1 : ℕ)) ?_ ?_ ?_).trans
      (Finset.card_range params.threshold)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro m hm
      have hm' : m < params.threshold := Finset.mem_range.mp hm
      refine ⟨⟨m, lt_trans hm' hlt⟩, ?_, rfl⟩
      simp [hm']
  rw [hbij]

/-- The degree-`< t` Lagrange sharing polynomial `P` interpolating `(0, k)` and
`(point i, s i)` for the first `t - 1 = params.threshold` holders (`main.tex:293, 316`). -/
noncomputable def sharingPoly (params : Shamir.Params F (Fin n)) (k : F) (s : Fin n → F) :
    Polynomial F := by
  classical
  exact Lagrange.interpolate (directNodes params) params.pointOrZero (fun o ↦ o.elim k s)

/-- `sharingPoly` has degree strictly less than the threshold `t = params.threshold + 1`. -/
theorem sharingPoly_degree_lt (params : Shamir.Params F (Fin n)) (k : F) (s : Fin n → F) :
    (sharingPoly params k s).degree < ((params.threshold + 1 : ℕ) : WithBot ℕ) := by
  classical
  have hdeg := Lagrange.degree_interpolate_lt (s := directNodes params)
    (v := params.pointOrZero) (r := fun o ↦ o.elim k s)
    (params.pointOrZero_injective.injOn)
  rw [card_directNodes] at hdeg
  simpa only [sharingPoly] using hdeg

/-- Evaluating `sharingPoly` at `0` recovers the secret key `k` (`main.tex:293, 316, 327`). -/
theorem sharingPoly_eval_zero (params : Shamir.Params F (Fin n)) (k : F) (s : Fin n → F) :
    (sharingPoly params k s).eval 0 = k := by
  classical
  have hmem : (none : Option (Fin n)) ∈ directNodes params := by
    simp [directNodes]
  simpa only [sharingPoly, Shamir.Params.pointOrZero_none, Option.elim_none] using
    Lagrange.eval_interpolate_at_node (r := fun o ↦ o.elim k s)
      (params.pointOrZero_injective.injOn) hmem

/-- For each direct holder `i` with `i.1 < params.threshold`, `sharingPoly` evaluates to `s i`
at `params.point i` (`main.tex:293, 316`). -/
theorem sharingPoly_eval_direct (params : Shamir.Params F (Fin n)) (k : F) (s : Fin n → F)
    {i : Fin n} (hi : i.1 < params.threshold) :
    (sharingPoly params k s).eval (params.point i) = s i := by
  classical
  have hmem : (some i : Option (Fin n)) ∈ directNodes params := by
    simp [directNodes, hi]
  simpa only [sharingPoly, Shamir.Params.pointOrZero_some, Option.elim_some] using
    Lagrange.eval_interpolate_at_node (r := fun o ↦ o.elim k s)
      (params.pointOrZero_injective.injOn) hmem

/-- Masked evaluation ciphertext `α_i = enc(s_i, P(i))` for holder `i` (`main.tex:293, 317`).
Only the `n - t + 1` entries with `params.threshold ≤ i.1` need to be broadcast. -/
@[expose] noncomputable def maskedEval (params : Shamir.Params F (Fin n))
    (mask : OneTimeMask F F C) (k : F) (s : Fin n → F) (i : Fin n) : C :=
  mask.enc (s i) ((sharingPoly params k s).eval (params.point i))

/-- For any masked holder `i` (`params.threshold ≤ i.1`), the polynomial evaluation
`k ↦ (sharingPoly params k s).eval (params.point i)` is a non-degenerate affine map `c₀ * k + b`
with `c₀ ≠ 0`. -/
theorem sharingPoly_eval_affine_of_masked (params : Shamir.Params F (Fin n)) (s : Fin n → F)
    {i : Fin n} (hi : params.threshold ≤ i.1) :
    ∃ c₀ offset : F, c₀ ≠ 0 ∧ ∀ k : F,
      (sharingPoly params k s).eval (params.point i) = c₀ * k + offset := by
  classical
  let nodes := directNodes params
  let c₀ : F := (Lagrange.basis nodes params.pointOrZero none).eval (params.point i)
  let offset : F := ∑ o ∈ nodes.erase none,
    o.elim (0 : F) s * (Lagrange.basis nodes params.pointOrZero o).eval (params.point i)
  refine ⟨c₀, offset, ?_, ?_⟩
  · refine Lagrange.eval_basis_ne_zero (params.pointOrZero_injective.injOn)
      (by simp [nodes, directNodes]) fun j hj hjne ↦ ?_
    have hmem' : j ∈ (Finset.univ.filter fun m : Fin n ↦ m.1 < params.threshold).image some := by
      simpa [nodes, directNodes, hjne] using hj
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hmem'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hmi : i ≠ m := fun heq ↦ by omega
    exact fun heq ↦ hmi (params.point_injective (by simpa using heq))
  · intro k
    have hnone : (none : Option (Fin n)) ∈ nodes := by simp [nodes, directNodes]
    simp only [sharingPoly, Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [← Finset.add_sum_erase _ _ hnone, Option.elim_none]
    refine congrArg₂ (· + ·) (mul_comm k c₀) (Finset.sum_congr rfl fun o ho ↦ ?_)
    have hone : o ≠ none := (Finset.mem_erase.mp ho).1
    cases o with
    | none => exact absurd rfl hone
    | some m => rfl

/-- For any masked holder `i` (`params.threshold ≤ i.1`), the additive masked ciphertext
`k ↦ maskedEval params (OneTimeMask.add F) k s i` is a non-degenerate affine map `c₀ * k + b`
with `c₀ ≠ 0`. -/
theorem maskedEval_add_affine_of_masked (params : Shamir.Params F (Fin n)) (s : Fin n → F)
    {i : Fin n} (hi : params.threshold ≤ i.1) :
    ∃ c₀ offset : F, c₀ ≠ 0 ∧ ∀ k : F,
      maskedEval params (OneTimeMask.add F) k s i = c₀ * k + offset := by
  obtain ⟨c₀, b, hc₀, haff⟩ := sharingPoly_eval_affine_of_masked params s hi
  refine ⟨c₀, b + s i, hc₀, fun k ↦ ?_⟩
  simp only [maskedEval, OneTimeMask.add, haff k, add_assoc]

/-- Number of masked ciphertexts `α_t, ..., α_n` broadcast by the client: `n - (t - 1) = n - t + 1`
(`main.tex:251, 317, 319`). -/
def maskedHolderFinset (params : Shamir.Params F (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ params.threshold ≤ i.1

/-- Exactly `n - params.threshold` (`= n - t + 1`) ciphertexts `α_t, ..., α_n` are published. -/
theorem card_maskedHolderFinset (params : Shamir.Params F (Fin n)) :
    (maskedHolderFinset params).card = n - params.threshold := by
  have hlt : params.threshold < n := by
    simpa [Fintype.card_fin] using params.threshold_lt_card
  have hcompl :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).card +
        (maskedHolderFinset params).card = n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < params.threshold)
    simpa [maskedHolderFinset, not_lt, Fintype.card_fin] using hpart
  have hdirect :
      (Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).card = params.threshold := by
    have hcard := card_directNodes params
    have hnotmem : (none : Option (Fin n)) ∉
        (Finset.univ.filter fun i : Fin n ↦ i.1 < params.threshold).image some := by
      simp
    rw [directNodes, Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (Option.some_injective _)] at hcard
    omega
  omega

/-- Converts holder `i`'s revealed share `si` into its polynomial evaluation `P(i)`: directly `si`
for `i.1 < params.threshold`, and `mask.dec si (α i)` for `params.threshold ≤ i.1`
(`main.tex:293, 327`). -/
@[expose] def recoverEval (params : Shamir.Params F (Fin n)) (mask : OneTimeMask F F C)
    (α : Fin n → C) (i : Fin n) (si : F) : F :=
  if i.1 < params.threshold then si else mask.dec si (α i)

/-- For every holder `i : Fin n`, `recoverEval` recovers the exact polynomial evaluation
`(sharingPoly params k s).eval (params.point i)` (`main.tex:293, 327`). -/
theorem recoverEval_eq_eval (params : Shamir.Params F (Fin n)) (mask : OneTimeMask F F C)
    (k : F) (s : Fin n → F) (i : Fin n) :
    recoverEval params mask (maskedEval params mask k s) i (s i) =
      (sharingPoly params k s).eval (params.point i) := by
  by_cases hi : i.1 < params.threshold
  · simp only [recoverEval, hi, ↓reduceIte, sharingPoly_eval_direct params k s hi]
  · simp only [recoverEval, hi, ↓reduceIte, maskedEval, OneTimeMask.dec_enc]

/-- Reconstructs the symmetric key `k = P(0)` from an authorized subset `S` of revealed shares via
`Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct` (`main.tex:304, 327`). -/
noncomputable def reconstructKey (params : Shamir.Params F (Fin n)) (mask : OneTimeMask F F C)
    (α : Fin n → C) (S : Finset (Fin n)) (σ : S → F) : F :=
  Shamir.reconstruct params S (fun i ↦ recoverEval params mask α i.1 (σ i))

/-- **Threshold Reconstruction Correctness** (`main.tex:293, 304, 327`): from any authorized
coalition `S` of at least `t = params.threshold + 1` holders whose revealed shares match `s`,
Lagrange interpolation reconstructs the secret key `k`. -/
theorem reconstructKey_eq_secret (params : Shamir.Params F (Fin n)) (mask : OneTimeMask F F C)
    (k : F) (s : Fin n → F) {S : Finset (Fin n)} (hS : Shamir.authorized params S) :
    reconstructKey params mask (maskedEval params mask k s) S (fun i ↦ s i.1) = k := by
  have hfun : (fun i : S ↦ recoverEval params mask (maskedEval params mask k s) i.1 (s i.1)) =
      (fun i : S ↦ (sharingPoly params k s).eval (params.point i.1)) := by
    funext i
    exact recoverEval_eq_eval params mask k s i.1
  have hdeg : (sharingPoly params k s).degree < (Fintype.card S : WithBot ℕ) := by
    refine lt_of_lt_of_le (sharingPoly_degree_lt params k s) ?_
    have hcard : params.threshold + 1 ≤ S.card := hS
    simpa only [Fintype.card_coe] using (show ((params.threshold + 1 : ℕ) : WithBot ℕ) ≤ S.card
      from by exact_mod_cast hcard)
  have hinj : Function.Injective (fun i : S ↦ params.point i.1) := fun i j hij ↦
    Subtype.ext (params.point_injective hij)
  change Shamir.Polynomial.reconstruct (fun i : S ↦ params.point i.1)
    (fun i : S ↦ recoverEval params mask (maskedEval params mask k s) i.1 (s i.1)) = k
  rw [hfun, Shamir.Polynomial.reconstruct_eq_constantCoeff_of_eval_eq hinj hdeg,
    Polynomial.constantCoeff_apply, Polynomial.coeff_zero_eq_eval_zero,
    sharingPoly_eval_zero]

/-- **End-to-End Protocol Correctness with Pairing Reveal-Verification and Symmetric Decryption**
(`main.tex:308-329`): given an honest client broadcast `(g₁^r, g₂^r)`, holder secret keys `sk`,
ciphertexts `α`, and a symmetric encryption scheme `sym`, any authorized subset `S` of submitted
shares that pass `verifyShare` reconstructs `k` and decrypts `c` back to the message `m`. -/
theorem reconstructKey_and_decrypt_of_verified_shares
    {M CT : Type*}
    (P : PairingGroupFamily) (d : P.G₀.Desc)
    (params : Shamir.Params F (Fin n)) (mask : OneTimeMask F F C)
    (shareToField : P.G₀.Carrier d → F)
    (sym : PerfectSecrecy.EncScheme M F CT)
    (sk : Fin n → ZMod (P.G₀.order d)) (r : ZMod (P.G₀.order d))
    (k : F) (hk : k ∈ sym.gen.support) (m : M) (c : CT) (hc : c ∈ (sym.enc k m).support)
    {S : Finset (Fin n)} (hS : Shamir.authorized params S)
    (submitted : S → P.G₀.Carrier d)
    (hver : ∀ i : S, verifyShare P d (publicKey P d (sk i.1))
      (clientBroadcast P d r).2 (submitted i)) :
    let s : Fin n → F := fun i ↦ shareToField (clientShare P d (publicKey P d (sk i)) r)
    let kRec := reconstructKey params mask (maskedEval params mask k s) S
      (fun i ↦ shareToField (submitted i))
    kRec = k ∧ sym.dec kRec c = m := by
  intro s kRec
  have hsub : (fun i : S ↦ shareToField (submitted i)) = (fun i : S ↦ s i.1) := by
    funext i
    have hi := (verifyShare_iff_eq_clientShare P d (sk i.1) r (submitted i)).mp (hver i)
    simp only [s, hi]
  have hkRec : kRec = k := by
    simpa only [kRec, hsub] using reconstructKey_eq_secret params mask k s hS
  exact ⟨hkRec, hkRec ▸ sym.correct k hk m c hc⟩

end SecretSharingProtocol

/-- Bitwise XOR evaluation formula for `maskedEval` under `OneTimeMask.zmodNatXor`
(`main.tex:528`). -/
theorem maskedEval_zmodNatXor {p n : ℕ} [NeZero p] [Fact p.Prime]
    (params : Shamir.Params (ZMod p) (Fin n)) (k : ZMod p) (s : Fin n → ZMod p) (i : Fin n) :
    maskedEval params (OneTimeMask.zmodNatXor p) k s i =
      ((sharingPoly params k s).eval (params.point i)).val ^^^ (s i).val :=
  rfl

/-- Bitwise XOR decryption formula for `recoverEval` on masked holders (`params.threshold ≤ i.1`)
under `OneTimeMask.zmodNatXor` (`main.tex:530`). -/
theorem recoverEval_zmodNatXor_of_le {p n : ℕ} [NeZero p] [Fact p.Prime]
    (params : Shamir.Params (ZMod p) (Fin n)) (α : Fin n → ℕ) {i : Fin n}
    (hi : params.threshold ≤ i.1) (si : ZMod p) :
    recoverEval params (OneTimeMask.zmodNatXor p) α i si = ((α i ^^^ si.val : ℕ) : ZMod p) := by
  simp only [recoverEval, Nat.not_lt.mpr hi, ↓reduceIte, OneTimeMask.zmodNatXor]

/-! ### Cryptographic background recalls (§2.2 and §5.2) -/

/-- Recall of Shamir's Secret Sharing reconstruction correctness (`main.tex:125-130`), directly
instantiating `Cslib.Crypto.Protocols.SecretSharing.Shamir.reconstruct_view_eq_secret`. -/
theorem background_shamir_correct {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (sampler : Shamir.TailSampler params)
    (coeffs : Shamir.Randomness params) (secretValue : F) {s : Finset Party}
    (hs : (Shamir.schemeWith params sampler).authorized s) :
    (Shamir.schemeWith params sampler).reconstruct s
      ((Shamir.schemeWith params sampler).view s coeffs secretValue) = secretValue :=
  Shamir.reconstruct_view_eq_secret params sampler coeffs secretValue hs

/-- Recall of Shamir's Secret Sharing information-theoretic privacy (`main.tex:125-130`), directly
instantiating `Cslib.Crypto.Protocols.SecretSharing.Shamir.view_indist_of_tailSampler`. -/
theorem background_shamir_privacy {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (sampler : Shamir.TailSampler params)
    {s : Finset Party} (hs : ¬ Shamir.authorized params s) (secret₀ secret₁ : F) :
    SecretSharing.viewDistOf sampler.gen (Shamir.share params) s secret₀ =
      SecretSharing.viewDistOf sampler.gen (Shamir.share params) s secret₁ :=
  Shamir.view_indist_of_tailSampler params sampler s hs secret₀ secret₁

/-- Recall of One-Time Pad perfect secrecy (`main.tex:293`), directly instantiating
`Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`. -/
theorem background_otp_perfectlySecret (l : ℕ) :
    (PerfectSecrecy.otp l).PerfectlySecret :=
  PerfectSecrecy.otp_perfectlySecret l

end Papers.arxiv_2401_05947
