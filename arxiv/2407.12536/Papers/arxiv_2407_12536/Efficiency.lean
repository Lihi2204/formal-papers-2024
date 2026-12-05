module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Perugini, Andrea Vesco, "An
   Efficient TLS 1.3 Handshake Protocol with VC Certificate Type", arXiv:2407.12536,
   https://arxiv.org/abs/2407.12536, DOI: https://doi.org/10.1109/CCNC54725.2025.10975914.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Defs

/-!
# Handshake Wire Size, Signature Count, DID Resolution Cost, and Key-Storage Scaling

Formalization of the structural resource-accounting and scaling claims in Sections 3.2, 4.1, and 6
(`main.tex:207, 209, 223-227, 294-311, 349-363`) of Perugini and Vesco,
*An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type* (`arXiv:2407.12536`).

## Main definitions

* `Papers.arxiv_2407_12536.AuthProfile`: the six authentication profiles evaluated in Section 6
  (unilateral/mutual X.509, unilateral/mutual VC, and both hybrid directions).
* `Papers.arxiv_2407_12536.x509UnilateralSigCount`,
  `Papers.arxiv_2407_12536.vcUnilateralSigCount`,
  `Papers.arxiv_2407_12536.x509UnilateralPKObjectBytes`,
  `Papers.arxiv_2407_12536.vcUnilateralPKObjectBytes`, and
  `Papers.arxiv_2407_12536.profilePKObjectBytes`: parametric signature-count and public-key-object
  wire-size formulas (`main.tex:207`, `main.tex:294-311`).
* `Papers.arxiv_2407_12536.didResolveCount` and `Papers.arxiv_2407_12536.DLTChannelMode`:
  DID-resolution multiplicity with and without trusted Issuer caching (`main.tex:209, 349-362`)
  and DLT transport channel comparison (`main.tex:223-227, 278, 350-351`).
* `Papers.arxiv_2407_12536.iotNodeKeysIpsecRpk`, `Papers.arxiv_2407_12536.totalKeysIpsecRpk`,
  `Papers.arxiv_2407_12536.iotNodeKeysDirectRpk`, and
  `Papers.arxiv_2407_12536.totalKeysDirectRpk`: public-key storage scaling comparing IPSec+RPK
  towards DLT nodes against direct peer-to-peer RPK authentication (`main.tex:223`).

## Main results

* `Papers.arxiv_2407_12536.vc_fewer_signatures_than_x509`: VC authentication verifies strictly
  fewer signatures than any X.509 certificate chain of length `L ≥ 3` (`main.tex:207`).
* `Papers.arxiv_2407_12536.vc_half_pk_objects_bytes_general` and
  `Papers.arxiv_2407_12536.table1_ed25519_exact`: exact 50% reduction in public-key-object wire
  bytes for a 3-link X.509 chain whenever `sigBytes = 2 * pkBytes`, specializing to Table 1
  (`256` B vs `128` B for Ed25519, `main.tex:294, 305-306`).
* `Papers.arxiv_2407_12536.mutual_pk_objects_double` and
  `Papers.arxiv_2407_12536.hybrid_pk_objects_symmetric`: mutual doubling (`main.tex:296`) and
  hybrid symmetry (`main.tex:362`).
* `Papers.arxiv_2407_12536.issuer_caching_halves_did_resolves` and
  `Papers.arxiv_2407_12536.handshakeLatency_cached_lt_uncached`: local caching of a single
  trusted Issuer's public key halves DID resolutions and strictly lowers latency (`main.tex:353`,
  `main.tex:358`).
* `Papers.arxiv_2407_12536.ipsecRpk_iot_keys_lt_directRpk` and
  `Papers.arxiv_2407_12536.ipsecRpk_total_keys_lt_directRpk`: key-storage scaling advantage of
  IPSec+RPK with DLT nodes over direct peer-to-peer RPK (`main.tex:223`).
-/

public section

namespace Papers.arxiv_2407_12536

open scoped NNReal

/-- Authentication profile of a TLS 1.3 handshake (`main.tex:288-363`). -/
inductive AuthProfile where
  /-- Unilateral server authentication using X.509 (`main.tex:305, 320`). -/
  | unilateralX509
  /-- Unilateral server authentication using VC (`main.tex:306, 320`). -/
  | unilateralVC
  /-- Mutual authentication where both peers use X.509 (`main.tex:323`). -/
  | mutualX509
  /-- Mutual authentication where both peers use VC (`main.tex:323`). -/
  | mutualVC
  /-- Hybrid mutual handshake: X.509 client and VC server (`main.tex:211, 335-336`). -/
  | hybridClientX509ServerVC
  /-- Hybrid mutual handshake: VC client and X.509 server (`main.tex:211, 335-336`). -/
  | hybridClientVCServerX509
deriving DecidableEq, Repr

/-- Transport protection mode for the endpoint-to-DLT DID resolution channel
(`main.tex:221-227`, `main.tex:278`). -/
inductive DLTChannelMode where
  /-- Unencrypted HTTP over TCP (`main.tex:278(i)`). -/
  | httpClear
  /-- HTTP over TCP with pre-established IPSec in transport mode (`main.tex:278(ii)`). -/
  | ipsecPreEstablished
  /-- HTTPS with a TLS channel established on the fly during the handshake (`main.tex:278(iii)`). -/
  | tlsOnTheFly
deriving DecidableEq, Repr

/-- Number of signatures verified in a unilateral X.509 handshake with a `chainLen`-link chain
(Root CA excluded from wire, so `chainLen - 1` CA signatures + `1` `CertificateVerify` signature
when `1 ≤ chainLen`, `main.tex:139, 207, 288, 305`). -/
@[expose] def x509UnilateralSigCount (chainLen : ℕ) : ℕ :=
  chainLen

/-- Number of public keys transmitted on the wire in a unilateral X.509 handshake with a
`chainLen`-link chain (Root CA excluded, `main.tex:139, 305`). -/
@[expose] def x509UnilateralPKCount (chainLen : ℕ) : ℕ :=
  chainLen - 1

/-- Number of signatures verified in a unilateral VC handshake: `1` Issuer signature inside the VC
plus `1` peer signature in `CertificateVerify` (`main.tex:207, 306`). -/
@[expose] def vcUnilateralSigCount : ℕ :=
  2

/-- Number of raw public keys transmitted on the wire in a unilateral VC handshake (`0`, because
public keys are retrieved from the DLT via DIDs, `main.tex:306`). -/
@[expose] def vcUnilateralPKCount : ℕ :=
  0

/-- Fixed byte size of public-key objects transmitted by the authenticating peer in a unilateral
X.509 handshake (`(chainLen - 1) * pkBytes + chainLen * sigBytes`, `main.tex:294, 305`). -/
@[expose] def x509UnilateralPKObjectBytes (chainLen pkBytes sigBytes : ℕ) : ℕ :=
  x509UnilateralPKCount chainLen * pkBytes + x509UnilateralSigCount chainLen * sigBytes

/-- Fixed byte size of public-key objects transmitted by the authenticating peer in a unilateral
VC handshake (`2 * sigBytes`, `main.tex:294, 306`). -/
@[expose] def vcUnilateralPKObjectBytes (sigBytes : ℕ) : ℕ :=
  vcUnilateralPKCount * 0 + vcUnilateralSigCount * sigBytes

/-- Total public-key-object wire bytes exchanged across both directions for any authentication
profile (`main.tex:294-296, 305-306, 362`). -/
@[expose] def profilePKObjectBytes (profile : AuthProfile) (chainLen pkBytes sigBytes : ℕ) : ℕ :=
  match profile with
  | .unilateralX509 => x509UnilateralPKObjectBytes chainLen pkBytes sigBytes
  | .unilateralVC => vcUnilateralPKObjectBytes sigBytes
  | .mutualX509 => 2 * x509UnilateralPKObjectBytes chainLen pkBytes sigBytes
  | .mutualVC => 2 * vcUnilateralPKObjectBytes sigBytes
  | .hybridClientX509ServerVC =>
      x509UnilateralPKObjectBytes chainLen pkBytes sigBytes + vcUnilateralPKObjectBytes sigBytes
  | .hybridClientVCServerX509 =>
      vcUnilateralPKObjectBytes sigBytes + x509UnilateralPKObjectBytes chainLen pkBytes sigBytes

/-- **Signature count reduction** (`main.tex:207`): because VC Issuers are not organized
hierarchically, a unilateral VC handshake verifies strictly fewer signatures than any X.509
certificate chain of length `chainLen ≥ 3`. -/
theorem vc_fewer_signatures_than_x509 {chainLen : ℕ} (hL : 3 ≤ chainLen) :
    vcUnilateralSigCount < x509UnilateralSigCount chainLen := by
  unfold vcUnilateralSigCount x509UnilateralSigCount
  omega

/-- **General halving of public-key-object wire bytes** (`main.tex:294, 305-306`): for a 3-link
X.509 certificate chain and any signature algorithm whose signature length is twice its public key
length (such as Ed25519 with `32`-byte public keys and `64`-byte signatures), a unilateral VC
handshake transmits exactly half the public-key-object bytes of X.509. -/
theorem vc_half_pk_objects_bytes_general (pkBytes : ℕ) :
    2 * vcUnilateralPKObjectBytes (2 * pkBytes) =
      x509UnilateralPKObjectBytes 3 pkBytes (2 * pkBytes) := by
  unfold vcUnilateralPKObjectBytes vcUnilateralPKCount vcUnilateralSigCount
    x509UnilateralPKObjectBytes x509UnilateralPKCount x509UnilateralSigCount
  omega

/-- **Exact Table 1 verification for Ed25519** (`main.tex:288, 294, 305-306`): with `3`-link X.509
chain, `32`-byte Ed25519 public keys, and `64`-byte Ed25519 signatures, X.509 sends `2 * 32 = 64`
public-key bytes and `3 * 64 = 192` signature bytes (`256` total), whereas VC sends `0` public-key
bytes and `2 * 64 = 128` signature bytes (`128` total, exactly half). -/
theorem table1_ed25519_exact :
    x509UnilateralPKCount 3 * 32 = 64 ∧
    x509UnilateralSigCount 3 * 64 = 192 ∧
    x509UnilateralPKObjectBytes 3 32 64 = 256 ∧
    vcUnilateralSigCount * 64 = 128 ∧
    vcUnilateralPKObjectBytes 64 = 128 ∧
    2 * vcUnilateralPKObjectBytes 64 = x509UnilateralPKObjectBytes 3 32 64 := by
  decide

/-- **Mutual authentication doubling** (`main.tex:296`): public-key-object wire bytes double in
mutually authenticated handshakes for both X.509 and VC, preserving the exact 2:1 ratio for a
3-link Ed25519 chain. -/
theorem mutual_pk_objects_double (chainLen pkBytes sigBytes : ℕ) :
    profilePKObjectBytes .mutualX509 chainLen pkBytes sigBytes =
      2 * profilePKObjectBytes .unilateralX509 chainLen pkBytes sigBytes ∧
    profilePKObjectBytes .mutualVC chainLen pkBytes sigBytes =
      2 * profilePKObjectBytes .unilateralVC chainLen pkBytes sigBytes := by
  exact ⟨rfl, rfl⟩

/-- **Hybrid public-key-object wire-byte symmetry** (`main.tex:362`): `(X.509 client, VC server)`
and `(VC client, X.509 server)` transmit identical total public-key-object wire bytes. -/
theorem hybrid_pk_objects_symmetric (chainLen pkBytes sigBytes : ℕ) :
    profilePKObjectBytes .hybridClientX509ServerVC chainLen pkBytes sigBytes =
      profilePKObjectBytes .hybridClientVCServerX509 chainLen pkBytes sigBytes := by
  simp only [profilePKObjectBytes]
  exact Nat.add_comm _ _

/-- Number of DID resolution operations performed during a TLS 1.3 handshake (`main.tex:209, 295,
349, 353, 358, 362`), parameterized by whether the trusted Issuer's public key is cached locally. -/
@[expose] def didResolveCount (profile : AuthProfile) (issuerCached : Bool) : ℕ :=
  match profile with
  | .unilateralX509 | .mutualX509 => 0
  | .unilateralVC | .hybridClientX509ServerVC | .hybridClientVCServerX509 =>
      if issuerCached then 1 else 2
  | .mutualVC =>
      if issuerCached then 2 else 4

/-- Whether an authentication profile involves at least one VC-authenticated endpoint. -/
@[expose] def AuthProfile.usesVC (profile : AuthProfile) : Bool :=
  match profile with
  | .unilateralX509 | .mutualX509 => false
  | .unilateralVC | .mutualVC | .hybridClientX509ServerVC | .hybridClientVCServerX509 => true

/-- **Issuer-key caching halves DID resolution operations** (`main.tex:209, 353, 358`): for every
profile, caching the trusted Issuer's public key locally halves the number of DID resolutions
required during the handshake. -/
theorem issuer_caching_halves_did_resolves (profile : AuthProfile) :
    2 * didResolveCount profile true = didResolveCount profile false := by
  cases profile <;> rfl

/-- **Strict DID-resolution reduction for VC profiles** (`main.tex:353, 358`): whenever a profile
uses VC authentication, local Issuer caching strictly reduces the DID-resolution count. -/
theorem issuer_caching_strictly_reduces_did_resolves {profile : AuthProfile}
    (hvc : profile.usesVC = true) :
    didResolveCount profile true < didResolveCount profile false := by
  cases profile <;> simp [AuthProfile.usesVC, didResolveCount] at hvc ⊢

/-- **Mutual VC doubles DID resolutions relative to unilateral VC** (`main.tex:358`). -/
theorem mutual_vc_doubles_did_resolves (issuerCached : Bool) :
    didResolveCount .mutualVC issuerCached = 2 * didResolveCount .unilateralVC issuerCached := by
  cases issuerCached <;> rfl

/-- **Hybrid DID-resolution symmetry** (`main.tex:362`): both hybrid handshake directions execute
the exact same number of DID resolutions. -/
theorem hybrid_did_resolves_symmetric (issuerCached : Bool) :
    didResolveCount .hybridClientX509ServerVC issuerCached =
      didResolveCount .hybridClientVCServerX509 issuerCached := by
  rfl

/-- Number of endpoints establishing a fresh DLT channel during the handshake (`0` for X.509, `1`
for unilateral/hybrid VC, `2` for mutual VC, `main.tex:295`). -/
@[expose] def dltClientEndpoints (profile : AuthProfile) : ℕ :=
  match profile with
  | .unilateralX509 | .mutualX509 => 0
  | .unilateralVC | .hybridClientX509ServerVC | .hybridClientVCServerX509 => 1
  | .mutualVC => 2

/-- Additional on-the-fly channel setup overhead incurred during the TLS handshake for a DLT
transport mode (`0` for HTTP and pre-established IPSec, `tlsSetupCost` per resolving endpoint for
on-the-fly TLS, `main.tex:223-227, 295-296, 350-351`). -/
@[expose] def dltSetupOverheadDuringHandshake (channel : DLTChannelMode) (profile : AuthProfile)
    (tlsSetupCost : ℝ≥0) : ℝ≥0 :=
  match channel with
  | .httpClear | .ipsecPreEstablished => 0
  | .tlsOnTheFly => (dltClientEndpoints profile : ℝ≥0) * tlsSetupCost

/-- Additive handshake latency decomposition model (`main.tex:347-362`): base cryptographic + wire
handshake latency plus `didResolveCount * resolveMs` plus any on-the-fly DLT channel setup cost. -/
@[expose] def handshakeLatency (baseMs resolveMs tlsSetupMs : ℝ≥0) (profile : AuthProfile)
    (channel : DLTChannelMode) (issuerCached : Bool) : ℝ≥0 :=
  baseMs + (didResolveCount profile issuerCached : ℝ≥0) * resolveMs +
    dltSetupOverheadDuringHandshake channel profile tlsSetupMs

/-- **Caching strictly reduces VC handshake latency** (`main.tex:353, 358`): for every VC profile
with strictly positive per-resolution latency `resolveMs > 0`, caching the Issuer public key
strictly lowers overall handshake latency. -/
theorem handshakeLatency_cached_lt_uncached (baseMs resolveMs tlsSetupMs : ℝ≥0)
    {profile : AuthProfile} (channel : DLTChannelMode)
    (hvc : profile.usesVC = true) (hpos : 0 < resolveMs) :
    handshakeLatency baseMs resolveMs tlsSetupMs profile channel true <
      handshakeLatency baseMs resolveMs tlsSetupMs profile channel false := by
  unfold handshakeLatency
  have hlt : didResolveCount profile true < didResolveCount profile false :=
    issuer_caching_strictly_reduces_did_resolves hvc
  have hcast : (didResolveCount profile true : ℝ≥0) < (didResolveCount profile false : ℝ≥0) :=
    Nat.cast_lt.mpr hlt
  have hmul :
      (didResolveCount profile true : ℝ≥0) * resolveMs <
        (didResolveCount profile false : ℝ≥0) * resolveMs :=
    mul_lt_mul_of_pos_right hcast hpos
  exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt le_rfl hmul) le_rfl

/-- **Pre-established IPSec outperforms on-the-fly TLS to DLT** (`main.tex:225-227, 350-351`):
when both modes incur the same per-resolution latency `resolveMs` and establishing a fresh TLS
connection to the DLT node adds positive overhead `tlsSetupMs > 0`, pre-established IPSec achieves
strictly lower handshake latency on every VC profile. -/
theorem handshakeLatency_ipsec_lt_tls (baseMs resolveMs tlsSetupMs : ℝ≥0)
    {profile : AuthProfile} (issuerCached : Bool)
    (hvc : profile.usesVC = true) (hsetup : 0 < tlsSetupMs) :
    handshakeLatency baseMs resolveMs tlsSetupMs profile .ipsecPreEstablished issuerCached <
      handshakeLatency baseMs resolveMs tlsSetupMs profile .tlsOnTheFly issuerCached := by
  unfold handshakeLatency dltSetupOverheadDuringHandshake
  have hposEnd : 0 < dltClientEndpoints profile := by
    cases profile <;> simp [AuthProfile.usesVC, dltClientEndpoints] at hvc ⊢
  have hposCast : (0 : ℝ≥0) < (dltClientEndpoints profile : ℝ≥0) := Nat.cast_pos.mpr hposEnd
  have hmul : (0 : ℝ≥0) < (dltClientEndpoints profile : ℝ≥0) * tlsSetupMs :=
    mul_pos hposCast hsetup
  simpa only [add_zero] using
    add_lt_add_of_le_of_lt (le_refl (baseMs + (didResolveCount profile issuerCached : ℝ≥0) *
      resolveMs)) hmul

/-- **Hybrid latency symmetry** (`main.tex:362`): both hybrid handshake directions have identical
modeled latency under identical cryptographic and DLT parameters. -/
theorem handshakeLatency_hybrid_symmetric (baseMs resolveMs tlsSetupMs : ℝ≥0)
    (channel : DLTChannelMode) (issuerCached : Bool) :
    handshakeLatency baseMs resolveMs tlsSetupMs .hybridClientX509ServerVC channel issuerCached =
      handshakeLatency baseMs resolveMs tlsSetupMs .hybridClientVCServerX509 channel
        issuerCached := by
  rfl

/-- Public keys stored locally on each IoT node under IPSec + RPK authentication towards `numDLT`
internal DLT nodes (`main.tex:223`). -/
@[expose] def iotNodeKeysIpsecRpk (numDLT : ℕ) : ℕ :=
  numDLT

/-- Public keys stored locally on each DLT node under IPSec + RPK authentication for `numIoT` IoT
nodes (`main.tex:223`). -/
@[expose] def dltNodeKeysIpsecRpk (numIoT : ℕ) : ℕ :=
  numIoT

/-- Total public keys stored across all `numIoT` IoT nodes and `numDLT` DLT nodes under IPSec +
RPK (`numIoT * numDLT + numDLT * numIoT = 2 * numIoT * numDLT`, `main.tex:223`). -/
@[expose] def totalKeysIpsecRpk (numIoT numDLT : ℕ) : ℕ :=
  numIoT * iotNodeKeysIpsecRpk numDLT + numDLT * dltNodeKeysIpsecRpk numIoT

/-- Public keys stored locally on each IoT node under direct peer-to-peer RPK authentication among
`numIoT` IoT nodes (`numIoT - 1` peers, `main.tex:223`). -/
@[expose] def iotNodeKeysDirectRpk (numIoT : ℕ) : ℕ :=
  numIoT - 1

/-- Total public keys stored across all `numIoT` IoT nodes under direct peer-to-peer RPK
authentication (`numIoT * (numIoT - 1)`, `main.tex:223`). -/
@[expose] def totalKeysDirectRpk (numIoT : ℕ) : ℕ :=
  numIoT * iotNodeKeysDirectRpk numIoT

/-- Exact formula for `totalKeysIpsecRpk`. -/
theorem totalKeysIpsecRpk_eq (numIoT numDLT : ℕ) :
    totalKeysIpsecRpk numIoT numDLT = 2 * numIoT * numDLT := by
  unfold totalKeysIpsecRpk iotNodeKeysIpsecRpk dltNodeKeysIpsecRpk
  have hcomm : numDLT * numIoT = numIoT * numDLT := Nat.mul_comm numDLT numIoT
  rw [hcomm, ← two_mul, Nat.mul_assoc]

/-- **Per-IoT-node key-storage advantage** (`main.tex:223`): whenever the number of internal DLT
nodes satisfies `numDLT + 1 < numIoT`, each IoT node stores strictly fewer public keys under
IPSec+RPK-to-DLT than under direct peer-to-peer RPK authentication. -/
theorem ipsecRpk_iot_keys_lt_directRpk {numIoT numDLT : ℕ} (h : numDLT + 1 < numIoT) :
    iotNodeKeysIpsecRpk numDLT < iotNodeKeysDirectRpk numIoT := by
  unfold iotNodeKeysIpsecRpk iotNodeKeysDirectRpk
  omega

/-- **System-wide key-storage advantage** (`main.tex:223`): whenever `0 < numIoT` and
`2 * numDLT + 1 < numIoT`, even the combined public-key storage across all IoT and DLT nodes under
IPSec+RPK is strictly smaller than direct peer-to-peer RPK storage. -/
theorem ipsecRpk_total_keys_lt_directRpk {numIoT numDLT : ℕ}
    (hn : 0 < numIoT) (h : 2 * numDLT + 1 < numIoT) :
    totalKeysIpsecRpk numIoT numDLT < totalKeysDirectRpk numIoT := by
  rw [totalKeysIpsecRpk_eq]
  unfold totalKeysDirectRpk iotNodeKeysDirectRpk
  have h1 : 2 * numDLT < numIoT - 1 := by omega
  calc
    2 * numIoT * numDLT = numIoT * (2 * numDLT) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    _ < numIoT * (numIoT - 1) := Nat.mul_lt_mul_of_pos_left h1 hn

end Papers.arxiv_2407_12536
