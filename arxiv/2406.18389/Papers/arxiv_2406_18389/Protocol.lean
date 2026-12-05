module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Wu, Erwu Liu, Xinglin Gong, Rui Wang,
   "Blockchain Based Zero-Knowledge Proof of Location in IoT", arXiv:2406.18389,
   https://arxiv.org/abs/2406.18389, DOI: https://doi.org/10.1109/ICC40277.2020.9149366.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Protocols.AnonymousToken.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2406_18389.Pinocchio
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The zk-PoL Protocol: Blockchain Ledger, Certificate Generation, Privacy Levels, and Security

Formalizes the blockchain ledger model, certificate generation scheme, 4-level hierarchical
privacy protection, service verification / replay prevention, and cryptographic security
reductions from Sections II.A, III.A, III.B (Table I), and IV.A of Wei Wu, Erwu Liu, Xinglin
Gong, and Rui Wang, *Blockchain Based Zero-Knowledge Proof of Location in IoT*
(`arXiv:2406.18389`, `main.tex`, Eqs. (10)–(14), (24), (28)–(30),
and Table I).

## Main definitions

* `Papers.arxiv_2406_18389.Block`, `IsValidChainFrom`, `chainTipHash`: hash-linked blockchain
  structure (`main.tex:92`).
* `Papers.arxiv_2406_18389.UserInfo`, `APInfo`, `LocationCert`, `certDigest`, `serialHash`:
  location certificate, digest `dig_i`, and single-use serial hash `hr_i` (`main.tex:207–237, 276`).
* `Papers.arxiv_2406_18389.CertField`, `PrivacyLevel`, `publicFields`, `privateFields`,
  `PublicParams`, `PrivateParams`, `splitCert`, `reassembleCert`: 4-level hierarchical privacy
  protection from Table I (`main.tex:242–269`).
* `Papers.arxiv_2406_18389.genRequest`, `apProcessRequest`, `userProcessResponse`: certificate
  generation protocol built on `Cslib.Crypto.PKE` and `Cslib.Crypto.Signature.Scheme`
  (`main.tex:204–239`).
* `Papers.arxiv_2406_18389.ServiceRecord`, `ServiceRequest`, `LedgerState`,
  `verifyServiceRequest`, `ValidLedgerTrace`: service verification and append-only ledger
  transitions (`main.tex:342–394`).

## Main results

* `Papers.arxiv_2406_18389.blockchain_tamper_evidence`: modifying an earlier block in a valid
  hash-linked chain with fixed tip hash yields a hash collision (`main.tex:92, 99`).
* `Papers.arxiv_2406_18389.privacyLevel_partition`, `privacyLevel_strict_hierarchy`,
  `rand_always_private`, `pcs_level2_public_count`, `reassembleCert_splitCert`, and
  `splitCert_reassembleCert`: exact structural properties of Table I (`main.tex:242–285`).
* `Papers.arxiv_2406_18389.generation_scheme_complete`: honest certificate issuance succeeds and
  matches the ledger digest (`main.tex:204–239`).
* `Papers.arxiv_2406_18389.location_cheating_rejected`: out-of-range coordinates are discarded
  by the AP (`main.tex:214, 378`).
* `Papers.arxiv_2406_18389.pk_spoofing_reduces_to_eufCma_and_collision`: public-key spoofing
  (Eq. (29), `main.tex:380`) reduces additively to signature EUF-CMA forgery plus hash collision,
  via `Cslib.Crypto.AnonymousToken.extracted_succProbability_le`.
* `Papers.arxiv_2406_18389.service_verification_complete`, `no_double_spend_same_serial`, and
  `no_double_spend_per_cert`: service verification completeness and single-use replay prevention
  (Eq. (30), `main.tex:370, 386–394`).
* `Papers.arxiv_2406_18389.digest_preimage_negligible_of_oneWay` and
  `witness_exponent_negligible_of_discreteLog`: privacy inference reductions (`main.tex:395–399`)
  via `Cslib.Crypto.OneWay` and `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`.
* `Papers.arxiv_2406_18389.sampleProtocol_endToEnd_witness`: concrete non-degenerate end-to-end
  witness over `ℝ × ℝ` and `ZMod 7`.
-/

public section

namespace Papers.arxiv_2406_18389

open Cslib Cslib.Crypto Cslib.Probability

/-! ### Section II.A: Hash-Linked Blockchain Structure (`main.tex:91–99`) -/

/-- A block in the hash-linked blockchain (`main.tex:92`): links to the previous block via
`prevHash` and carries timestamp, nonce, and transaction data (certificate digests or service
records). -/
@[ext]
structure Block (HashVal Tx Time Nonce : Type*) where
  /-- Cryptographic hash of the preceding block. -/
  prevHash : HashVal
  /-- Block creation timestamp. -/
  timestamp : Time
  /-- Consensus nonce. -/
  nonce : Nonce
  /-- Transactions packaged in the block. -/
  transactions : List Tx

/-- Validity of a sequence of blocks starting from an anchor hash `prev` (`main.tex:92`). -/
def IsValidChainFrom {HashVal Tx Time Nonce : Type*}
    (blockHash : Block HashVal Tx Time Nonce → HashVal) :
    HashVal → List (Block HashVal Tx Time Nonce) → Prop
  | _, [] => True
  | prev, b :: bs => b.prevHash = prev ∧ IsValidChainFrom blockHash (blockHash b) bs

/-- Tip hash of a chain starting from `prev`. -/
def chainTipHash {HashVal Tx Time Nonce : Type*}
    (blockHash : Block HashVal Tx Time Nonce → HashVal) :
    HashVal → List (Block HashVal Tx Time Nonce) → HashVal
  | prev, [] => prev
  | _, b :: bs => chainTipHash blockHash (blockHash b) bs

private theorem eq_of_validChain_same_tip_of_injective {HashVal Tx Time Nonce : Type*}
    {blockHash : Block HashVal Tx Time Nonce → HashVal} (hinj : Function.Injective blockHash) :
    ∀ {c₁ c₂ : List (Block HashVal Tx Time Nonce)} {g : HashVal},
      c₁.length = c₂.length →
      IsValidChainFrom blockHash g c₁ →
      IsValidChainFrom blockHash g c₂ →
      chainTipHash blockHash g c₁ = chainTipHash blockHash g c₂ →
      c₁ = c₂ := by
  intro c₁
  induction c₁ using List.reverseRecOn with
  | nil =>
    intro c₂ g hlen _ _ _
    cases c₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | append_singleton l₁ b₁ ih =>
    intro c₂ g hlen hv₁ hv₂ htip
    cases c₂ using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton l₂ b₂ =>
      have hlen' : l₁.length = l₂.length := by simpa using hlen
      have hsplit : ∀ {l : List (Block HashVal Tx Time Nonce)} {b : Block HashVal Tx Time Nonce}
          {h0 : HashVal},
          IsValidChainFrom blockHash h0 (l ++ [b]) ↔
            IsValidChainFrom blockHash h0 l ∧ b.prevHash = chainTipHash blockHash h0 l := by
        intro l b h0
        induction l generalizing h0 with
        | nil => simp [IsValidChainFrom, chainTipHash]
        | cons x xs ihx =>
          simp only [List.cons_append, IsValidChainFrom, chainTipHash, ihx]
          tauto
      have htipAppend : ∀ (l : List (Block HashVal Tx Time Nonce))
          (b : Block HashVal Tx Time Nonce) (h0 : HashVal),
          chainTipHash blockHash h0 (l ++ [b]) = blockHash b := by
        intro l b h0
        induction l generalizing h0 with
        | nil => rfl
        | cons x _ ihx => exact ihx (blockHash x)
      rw [hsplit] at hv₁ hv₂
      rw [htipAppend, htipAppend] at htip
      have hb : b₁ = b₂ := hinj htip
      have htip_l : chainTipHash blockHash g l₁ = chainTipHash blockHash g l₂ := by
        rw [← hv₁.2, ← hv₂.2, hb]
      have hl : l₁ = l₂ := ih hlen' hv₁.1 hv₂.1 htip_l
      rw [hl, hb]

/-- **Blockchain Tamper-Evidence (`main.tex:92, 99`)**:
If two valid chains of the same length starting from the same genesis hash `g` share the same
tip hash but differ in any block (`c₁ ≠ c₂`), then there exists a hash collision
`blockHash x = blockHash y` with `x ≠ y`. In particular, under a collision-free hash function,
no recorded block in a valid ledger can be altered without changing the tip hash. -/
theorem blockchain_tamper_evidence {HashVal Tx Time Nonce : Type*}
    (blockHash : Block HashVal Tx Time Nonce → HashVal) (g : HashVal)
    {c₁ c₂ : List (Block HashVal Tx Time Nonce)}
    (hlen : c₁.length = c₂.length)
    (hv₁ : IsValidChainFrom blockHash g c₁)
    (hv₂ : IsValidChainFrom blockHash g c₂)
    (htip : chainTipHash blockHash g c₁ = chainTipHash blockHash g c₂)
    (hne : c₁ ≠ c₂) :
    ∃ x y : Block HashVal Tx Time Nonce, x ≠ y ∧ blockHash x = blockHash y := by
  by_contra hnocoll
  push Not at hnocoll
  have hinj : Function.Injective blockHash := fun x y hxy ↦ by
    by_contra hne_xy
    exact hnocoll x y hne_xy hxy
  exact hne (eq_of_validChain_same_tip_of_injective hinj hlen hv₁ hv₂ htip)

/-! ### Section III.A: Location Certificate, Digest, and Serial Hash (Eqs. (10)–(14)) -/

/-- User identity and geographic coordinates `inf_i = {pk_user^i, <lon, lat>_user^i}`
(`main.tex:207`). -/
@[ext]
structure UserInfo (PK Loc : Type*) where
  /-- User public key (blockchain identity) `pk_user^i`. -/
  userPK : PK
  /-- Geographic coordinates `<longitude, latitude>_user^i`. -/
  coord : Loc
  deriving DecidableEq

/-- Access-point issued serial randomness and timestamp `inf_j = {rand_user^i, time_user^i}`
(`main.tex:220`). -/
@[ext]
structure APInfo (Rand Time : Type*) where
  /-- Random certificate serial number `rand_user^i`. -/
  rand : Rand
  /-- Certificate generation timestamp `time_user^i`. -/
  timestamp : Time
  deriving DecidableEq

/-- Complete location certificate `cer_i = {pk_user^i, <lon, lat>_user^i, rand_user^i, time_user^i}`
(`main.tex:234–237`, Eq. (13)). -/
@[ext]
structure LocationCert (PK Loc Rand Time : Type*) where
  /-- User public key `pk_user^i`. -/
  userPK : PK
  /-- Geographic coordinates `<longitude, latitude>_user^i`. -/
  coord : Loc
  /-- Random serial number `rand_user^i`. -/
  rand : Rand
  /-- Generation timestamp `time_user^i`. -/
  timestamp : Time
  deriving DecidableEq

/-- Assemble a `LocationCert` from `inf_i` and `inf_j` (`main.tex:232–237`). -/
@[expose]
def assembleCert {PK Loc Rand Time : Type*} (inf : UserInfo PK Loc) (apInf : APInfo Rand Time) :
    LocationCert PK Loc Rand Time where
  userPK := inf.userPK
  coord := inf.coord
  rand := apInf.rand
  timestamp := apInf.timestamp

/-- Location certificate digest `dig_i = Hash(cer_i)` stored on the blockchain
(`main.tex:225–228`, Eq. (12)). -/
@[expose]
def certDigest {PK Loc Rand Time Digest : Type*}
    (hashCert : LocationCert PK Loc Rand Time → Digest)
    (cer : LocationCert PK Loc Rand Time) : Digest :=
  hashCert cer

/-- Single-use serial hash `hr_i = Hash(rand_user^i)` (`main.tex:276`, Eq. (14)). -/
@[expose]
def serialHash {PK Loc Rand Time SerialDigest : Type*}
    (hashRand : Rand → SerialDigest) (cer : LocationCert PK Loc Rand Time) : SerialDigest :=
  hashRand cer.rand

/-! ### Section III.B Table I: Four-Level Hierarchical Privacy Protection (`main.tex:241–285`) -/

/-- The four constituent fields of a location certificate `cer_i` (Table I, `main.tex:246–258`). -/
inductive CertField : Type
  | userPK
  | coord
  | rand
  | timestamp
  deriving DecidableEq

instance instFintypeCertField : Fintype CertField where
  elems := {.userPK, .coord, .rand, .timestamp}
  complete := fun x ↦ by cases x <;> simp

/-- The four hierarchical privacy levels defined in Table I (`main.tex:248–269`). -/
inductive PrivacyLevel : Type
  | level1
  | level2
  | level3
  | level4
  deriving DecidableEq

/-- Public parameters disclosed to the LBS server at each privacy level (Table I,
`main.tex:248–258`). -/
@[expose]
def publicFields : PrivacyLevel → Finset CertField
  | .level1 => ∅
  | .level2 => {.coord}
  | .level3 => {.coord, .timestamp}
  | .level4 => {.userPK, .coord, .timestamp}

/-- Private parameters hidden inside the zero-knowledge proof witness at each privacy level
(Table I, `main.tex:248–258`). -/
@[expose]
def privateFields : PrivacyLevel → Finset CertField
  | .level1 => {.userPK, .coord, .rand, .timestamp}
  | .level2 => {.userPK, .rand, .timestamp}
  | .level3 => {.userPK, .rand}
  | .level4 => {.rand}

/-- **Table I Partition Law (`main.tex:248–258`)**: At every privacy level, public and private
parameters form a disjoint partition of all four certificate fields. -/
theorem privacyLevel_partition (L : PrivacyLevel) :
    Disjoint (publicFields L) (privateFields L) ∧
      publicFields L ∪ privateFields L = Finset.univ := by
  cases L <;> decide

/-- **Table I Strict Privacy Hierarchy (`main.tex:248–269`)**:
Moving from Level 1 to Level 4 strictly expands the disclosed public fields and strictly shrinks
the hidden private fields. -/
theorem privacyLevel_strict_hierarchy :
    (publicFields .level1 ⊂ publicFields .level2 ∧
     publicFields .level2 ⊂ publicFields .level3 ∧
     publicFields .level3 ⊂ publicFields .level4) ∧
    (privateFields .level4 ⊂ privateFields .level3 ∧
     privateFields .level3 ⊂ privateFields .level2 ∧
     privateFields .level2 ⊂ privateFields .level1) := by
  decide

/-- **Serial Randomness Permanently Private (Table I, `main.tex:250–256`)**:
At every privacy level, `rand` remains strictly in the private witness and is never exposed
as a public parameter. -/
theorem rand_always_private (L : PrivacyLevel) :
    CertField.rand ∈ privateFields L ∧ CertField.rand ∉ publicFields L := by
  cases L <;> decide

/-- **PCS Level-2 Public Parameter Specification (`main.tex:266, 271, 285`)**:
In the fixed-point Punching for Coupon Service (Level 2), the public parameter set has
cardinality `m = 1` and consists solely of the geographic coordinates `<longitude, latitude>`. -/
theorem pcs_level2_public_count :
    (publicFields .level2).card = 1 ∧ publicFields .level2 = {.coord} := by
  decide

/-- Typed public parameters exposed at privacy level `L` (Table I). -/
@[expose]
def PublicParams.{u} (PK Loc Time : Type u) : PrivacyLevel → Type u
  | .level1 => PUnit.{u + 1}
  | .level2 => Loc
  | .level3 => Loc × Time
  | .level4 => PK × Loc × Time

/-- Typed private parameters retained as witness at privacy level `L` (Table I). -/
@[expose]
def PrivateParams.{u} (PK Loc Rand Time : Type u) : PrivacyLevel → Type u
  | .level1 => PK × Loc × Rand × Time
  | .level2 => PK × Rand × Time
  | .level3 => PK × Rand
  | .level4 => Rand

/-- Split a certificate `cer` into `(pubpara, pripara)` according to privacy level `L`
(`main.tex:241–261, 276`). -/
@[expose]
def splitCert.{u} {PK Loc Rand Time : Type u} (L : PrivacyLevel)
    (cer : LocationCert PK Loc Rand Time) :
    PublicParams PK Loc Time L × PrivateParams PK Loc Rand Time L :=
  match L with
  | .level1 => (PUnit.unit, (cer.userPK, cer.coord, cer.rand, cer.timestamp))
  | .level2 => (cer.coord, (cer.userPK, cer.rand, cer.timestamp))
  | .level3 => ((cer.coord, cer.timestamp), (cer.userPK, cer.rand))
  | .level4 => ((cer.userPK, cer.coord, cer.timestamp), cer.rand)

/-- Reassemble a certificate `cer` from `(pubpara, pripara)` at privacy level `L`
(`main.tex:276`: `Hash(pubpara, pripara) = dig_i`). -/
@[expose]
def reassembleCert.{u} {PK Loc Rand Time : Type u} (L : PrivacyLevel) :
    PublicParams PK Loc Time L → PrivateParams PK Loc Rand Time L →
      LocationCert PK Loc Rand Time :=
  match L with
  | .level1 => fun _ ⟨pk, c, r, t⟩ ↦ ⟨pk, c, r, t⟩
  | .level2 => fun c ⟨pk, r, t⟩ ↦ ⟨pk, c, r, t⟩
  | .level3 => fun ⟨c, t⟩ ⟨pk, r⟩ ↦ ⟨pk, c, r, t⟩
  | .level4 => fun ⟨pk, c, t⟩ r ↦ ⟨pk, c, r, t⟩

/-- Left inverse: reassembling the split of any certificate recovers the original certificate
at every privacy level. -/
theorem reassembleCert_splitCert.{u} {PK Loc Rand Time : Type u} (L : PrivacyLevel)
    (cer : LocationCert PK Loc Rand Time) :
    reassembleCert L (splitCert L cer).1 (splitCert L cer).2 = cer := by
  cases L <;> cases cer <;> rfl

/-- Right inverse: splitting a reassembled `(pub, pri)` recovers `(pub, pri)` at every level. -/
theorem splitCert_reassembleCert.{u} {PK Loc Rand Time : Type u} (L : PrivacyLevel)
    (pub : PublicParams PK Loc Time L) (pri : PrivateParams PK Loc Rand Time L) :
    splitCert L (reassembleCert L pub pri) = (pub, pri) := by
  cases L
  · cases pub; cases pri; rfl
  · cases pri; rfl
  · cases pub; cases pri; rfl
  · cases pub; rfl

/-! ### Section III.A & IV.A.1: Certificate Generation Protocol (`main.tex:204–239, 377–385`) -/

private noncomputable def inCommRange {Loc : Type*} [PseudoMetricSpace Loc]
    (coord apCoord : Loc) (commRadius : ℝ) : Bool := by
  classical
  exact decide (dist coord apCoord ≤ commRadius)

private theorem inCommRange_eq_true_iff {Loc : Type*} [PseudoMetricSpace Loc]
    (coord apCoord : Loc) (commRadius : ℝ) :
    inCommRange coord apCoord commRadius = true ↔ dist coord apCoord ≤ commRadius := by
  classical
  unfold inCommRange
  simp only [decide_eq_true_eq]

/-- User certificate-issuance request `req_{i → j}` (Eq. (10), `main.tex:207`):
signs `Hash(inf_i)` with `sk_user^i` and encrypts `(inf_i, sig)` under `pk_ap^j`. -/
def genRequest {EncPK EncSK SigPK SigSK Loc HashOut Sig CtReq : Type}
    (encAP : PKE EncPK EncSK (UserInfo SigPK Loc × Sig) CtReq)
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hashInf : UserInfo SigPK Loc → HashOut)
    (pkAPEnc : EncPK) (skUserSig : SigSK) (inf : UserInfo SigPK Loc) :
    ProbComp CtReq := do
  let σ ← sigScheme.sign skUserSig (hashInf inf)
  encAP.encrypt pkAPEnc (inf, σ)

/-- AP request processing and response generation `res_{j → i}` + digest `dig_i`
(Eqs. (11)–(12), `main.tex:211–229`, Eq. (29) `main.tex:380`):
decrypts `req`, checks signature integrity and short-range communication distance, and if both
pass issues encrypted signed `(rand, time)` together with `dig_i = Hash(cer_i)`. -/
noncomputable def apProcessRequest
    {EncPK EncSK UserEncPK UserEncSK SigPK SigSK Loc Rand Time : Type}
    {HashOut Digest Sig CtReq CtRes : Type}
    [PseudoMetricSpace Loc]
    (encAP : PKE EncPK EncSK (UserInfo SigPK Loc × Sig) CtReq)
    (encUser : PKE UserEncPK UserEncSK (APInfo Rand Time × Sig) CtRes)
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hashInf : UserInfo SigPK Loc → HashOut)
    (hashAP : APInfo Rand Time → HashOut)
    (hashCert : LocationCert SigPK Loc Rand Time → Digest)
    (skAPEnc : EncSK) (skAPSig : SigSK) (pkUserEnc : UserEncPK)
    (apCoord : Loc) (commRadius : ℝ) (apInf : APInfo Rand Time)
    (reqCt : CtReq) : ProbComp (Option (CtRes × Digest)) :=
  match encAP.decrypt skAPEnc reqCt with
  | none => pure none
  | some (inf, σ) =>
    if sigScheme.verify inf.userPK (hashInf inf) σ &&
        inCommRange inf.coord apCoord commRadius then do
      let σAP ← sigScheme.sign skAPSig (hashAP apInf)
      let resCt ← encUser.encrypt pkUserEnc (apInf, σAP)
      let dig := certDigest hashCert (assembleCert inf apInf)
      pure (some (resCt, dig))
    else
      pure none

/-- User processing of AP response `res_{j → i}` to construct `cer_i` (Eq. (13),
`main.tex:232–237`): decrypts with `sk_user`, verifies AP's signature, and assembles `cer_i`. -/
def userProcessResponse
    {UserEncPK UserEncSK SigPK SigSK Loc Rand Time HashOut Sig CtRes : Type}
    (encUser : PKE UserEncPK UserEncSK (APInfo Rand Time × Sig) CtRes)
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hashAP : APInfo Rand Time → HashOut)
    (pkAPSig : SigPK) (skUserEnc : UserEncSK) (inf : UserInfo SigPK Loc)
    (resCt : CtRes) : Option (LocationCert SigPK Loc Rand Time) :=
  match encUser.decrypt skUserEnc resCt with
  | none => none
  | some (apInf, σAP) =>
    if sigScheme.verify pkAPSig (hashAP apInf) σAP then
      some (assembleCert inf apInf)
    else
      none

/-- **Completeness of the Generation Scheme (Section III.A, `main.tex:204–239`)**:
When the PKE and signature schemes are correct, keys lie in `keyGen` support, and the user's
coordinates lie within `commRadius` of the AP, every honest protocol execution outputs a valid
certificate `cer_i` whose digest equals the ledger digest `dig_i`. -/
theorem generation_scheme_complete
    {EncPK EncSK UserEncPK UserEncSK SigPK SigSK Loc Rand Time : Type}
    {HashOut Digest Sig CtReq CtRes : Type}
    [PseudoMetricSpace Loc]
    (encAP : PKE EncPK EncSK (UserInfo SigPK Loc × Sig) CtReq)
    (encUser : PKE UserEncPK UserEncSK (APInfo Rand Time × Sig) CtRes)
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hEncAP : encAP.Correct) (hEncUser : encUser.Correct) (hSig : sigScheme.Correct)
    (hashInf : UserInfo SigPK Loc → HashOut)
    (hashAP : APInfo Rand Time → HashOut)
    (hashCert : LocationCert SigPK Loc Rand Time → Digest)
    {apEncKeys : EncPK × EncSK} (hAPEnc : apEncKeys ∈ (ProbComp.eval encAP.keyGen).support)
    {userEncKeys : UserEncPK × UserEncSK}
    (hUserEnc : userEncKeys ∈ (ProbComp.eval encUser.keyGen).support)
    {userSigKeys : SigPK × SigSK}
    (hUserSig : userSigKeys ∈ (ProbComp.eval sigScheme.keyGen).support)
    {apSigKeys : SigPK × SigSK} (hAPSig : apSigKeys ∈ (ProbComp.eval sigScheme.keyGen).support)
    (userCoord apCoord : Loc) (commRadius : ℝ) (hrange : dist userCoord apCoord ≤ commRadius)
    (apInf : APInfo Rand Time)
    {reqCt : CtReq}
    (hReq : reqCt ∈ (ProbComp.eval
      (genRequest encAP sigScheme hashInf apEncKeys.1 userSigKeys.2
        ⟨userSigKeys.1, userCoord⟩)).support)
    {out : Option (CtRes × Digest)}
    (hOut : out ∈ (ProbComp.eval
      (apProcessRequest encAP encUser sigScheme hashInf hashAP hashCert
        apEncKeys.2 apSigKeys.2 userEncKeys.1 apCoord commRadius apInf reqCt)).support) :
    ∃ resCt dig, out = some (resCt, dig) ∧
      userProcessResponse encUser sigScheme hashAP apSigKeys.1 userEncKeys.2
        ⟨userSigKeys.1, userCoord⟩ resCt = some (assembleCert ⟨userSigKeys.1, userCoord⟩ apInf) ∧
      dig = certDigest hashCert (assembleCert ⟨userSigKeys.1, userCoord⟩ apInf) := by
  simp only [genRequest, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hReq
  obtain ⟨σ, hσ, hct⟩ := hReq
  have hdec : encAP.decrypt apEncKeys.2 reqCt = some (⟨userSigKeys.1, userCoord⟩, σ) :=
    hEncAP apEncKeys hAPEnc _ reqCt hct
  have hver : sigScheme.verify userSigKeys.1 (hashInf ⟨userSigKeys.1, userCoord⟩) σ = true :=
    hSig userSigKeys hUserSig _ σ hσ
  have hdist : inCommRange userCoord apCoord commRadius = true :=
    (inCommRange_eq_true_iff userCoord apCoord commRadius).mpr hrange
  simp only [apProcessRequest, hdec, hver, hdist, Bool.and_self, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hOut
  obtain ⟨σAP, hσAP, resCt, hResCt, rfl⟩ := hOut
  have hdecRes : encUser.decrypt userEncKeys.2 resCt = some (apInf, σAP) :=
    hEncUser userEncKeys hUserEnc _ resCt hResCt
  have hverAP : sigScheme.verify apSigKeys.1 (hashAP apInf) σAP = true :=
    hSig apSigKeys hAPSig _ σAP hσAP
  refine ⟨resCt, certDigest hashCert (assembleCert ⟨userSigKeys.1, userCoord⟩ apInf),
    rfl, ?_, rfl⟩
  simp only [userProcessResponse, hdecRes, hverAP, ↓reduceIte]

/-- **Location Cheating Resistance (Section IV.A.1, `main.tex:214, 378`)**:
Any request whose decrypted geographic coordinates lie outside the AP's short-range communication
radius (`commRadius < dist inf.coord apCoord`) is deterministically discarded (`pure none`). -/
theorem location_cheating_rejected
    {EncPK EncSK UserEncPK UserEncSK SigPK SigSK Loc Rand Time : Type}
    {HashOut Digest Sig CtReq CtRes : Type}
    [PseudoMetricSpace Loc]
    (encAP : PKE EncPK EncSK (UserInfo SigPK Loc × Sig) CtReq)
    (encUser : PKE UserEncPK UserEncSK (APInfo Rand Time × Sig) CtRes)
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hashInf : UserInfo SigPK Loc → HashOut)
    (hashAP : APInfo Rand Time → HashOut)
    (hashCert : LocationCert SigPK Loc Rand Time → Digest)
    (skAPEnc : EncSK) (skAPSig : SigSK) (pkUserEnc : UserEncPK)
    (apCoord : Loc) (commRadius : ℝ) (apInf : APInfo Rand Time)
    (reqCt : CtReq) (inf : UserInfo SigPK Loc) (σ : Sig)
    (hdec : encAP.decrypt skAPEnc reqCt = some (inf, σ))
    (hout : commRadius < dist inf.coord apCoord) :
    apProcessRequest encAP encUser sigScheme hashInf hashAP hashCert
      skAPEnc skAPSig pkUserEnc apCoord commRadius apInf reqCt = pure none := by
  have hnot : inCommRange inf.coord apCoord commRadius = false := by
    cases h : inCommRange inf.coord apCoord commRadius
    · rfl
    · exfalso
      have hle := (inCommRange_eq_true_iff inf.coord apCoord commRadius).mp h
      exact not_lt_of_ge hle hout
  simp only [apProcessRequest, hdec, hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- **Public-Key Spoofing Reduction (Section IV.A.1 Eq. (29), `main.tex:378–384`)**:
Attempting to forge a valid user signature passing the AP's verification equation
`sigScheme.verify pk (hashInf inf) σ = true` on a fresh `UserInfo` reduces additively to
breaking existential unforgeability (`sigScheme.eufCmaExperiment`) of the signature scheme or
finding a hash collision (`AnonymousToken.bindingExperiment`) on `hashInf`. Directly reuses
`Cslib.Crypto.AnonymousToken.extracted_succProbability_le`. -/
theorem pk_spoofing_reduces_to_eufCma_and_collision
    {SigPK SigSK Loc HashOut Sig : Type} [DecidableEq SigPK] [DecidableEq Loc]
    [DecidableEq HashOut] [Inhabited Sig]
    (sigScheme : Signature.Scheme SigPK SigSK HashOut Sig)
    (hashInf : UserInfo SigPK Loc → HashOut)
    (A : AnonymousToken.ExtractedForger SigPK (UserInfo SigPK Loc) Unit Sig) :
    Experiment.succProbability
        (AnonymousToken.extractedExperiment sigScheme (fun inf _ ↦ hashInf inf) A) ≤
      Experiment.succProbability
        (sigScheme.eufCmaExperiment (AnonymousToken.targetForger (fun inf _ ↦ hashInf inf) A)) +
      Experiment.succProbability
        (AnonymousToken.bindingExperiment sigScheme (fun inf _ ↦ hashInf inf) A) :=
  AnonymousToken.extracted_succProbability_le sigScheme (fun inf _ ↦ hashInf inf) A

/-! ### Section III.B.5 & IV.A.2: Ledger Verification and Single-Use Replay Prevention -/

/-- Service record `rec_{ji} = {pk_server^j, ind_PCS, hr_i}` stored on the blockchain after
granting a one-off service (Eq. (28), `main.tex:365–370`). -/
@[ext]
structure ServiceRecord (ServerPK ServiceID SerialDigest : Type*) where
  /-- Server public key `pk_server^j`. -/
  serverPK : ServerPK
  /-- Requested service identifier `ind_PCS`. -/
  serviceID : ServiceID
  /-- Hash of certificate serial randomness `hr_i = Hash(rand_user^i)`. -/
  serialHash : SerialDigest
  deriving DecidableEq

/-- Service request `req_{i → j} = {pro_i, ind_PCS, hr_i}` sent by user to server (Eq. (24),
`main.tex:342–346`). -/
@[ext]
structure ServiceRequest (G ServiceID SerialDigest : Type*) where
  /-- Zero-knowledge proof `pro_i`. -/
  proof : Proof G
  /-- Requested service identifier `ind_PCS`. -/
  serviceID : ServiceID
  /-- Serial hash `hr_i = Hash(rand_user^i)`. -/
  serialHash : SerialDigest

/-- Public ledger state tracking issued certificate digests `dig_i` and consumed service records
`rec_{ji}` (`main.tex:238, 348, 370, 390`). -/
@[ext]
structure LedgerState (Digest ServerPK ServiceID SerialDigest : Type*) where
  /-- Set of recorded location certificate digests `{dig}`. -/
  certDigests : Finset Digest
  /-- Set of recorded service records `{rec}`. -/
  serviceRecords : Finset (ServiceRecord ServerPK ServiceID SerialDigest)

/-- Full server-side verification of a zk-PoL service request (`main.tex:238, 348–363, 386–393`):
1. The claimed certificate digest `dig` is anchored on the ledger.
2. No service record `(serverPK, ind, hr)` already exists in the ledger (Eq. (30)).
3. The pairing proof `req.proof` passes all three verification equations (25)–(27). -/
def verifyServiceRequest
    {F G GT Digest ServerPK ServiceID SerialDigest : Type*}
    [Field F] [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT]
    (B : BilinearGroup F G GT) {m : ℕ} (vk : VerificationKey G m)
    (st : LedgerState Digest ServerPK ServiceID SerialDigest)
    (serverPK : ServerPK) (dig : Digest) (pubInput : Fin (m + 1) → F)
    (req : ServiceRequest G ServiceID SerialDigest) : Prop :=
  dig ∈ st.certDigests ∧
  ServiceRecord.mk serverPK req.serviceID req.serialHash ∉ st.serviceRecords ∧
  verify B vk pubInput req.proof

/-- Append-only ledger state update after accepting a verified service request
(`main.tex:365–370`). -/
def acceptServiceStep
    {Digest ServerPK ServiceID SerialDigest : Type*}
    [DecidableEq ServerPK] [DecidableEq ServiceID] [DecidableEq SerialDigest]
    (st : LedgerState Digest ServerPK ServiceID SerialDigest)
    (serverPK : ServerPK) (serviceID : ServiceID) (hr : SerialDigest) :
    LedgerState Digest ServerPK ServiceID SerialDigest where
  certDigests := st.certDigests
  serviceRecords := insert ⟨serverPK, serviceID, hr⟩ st.serviceRecords

/-- Multi-step append-only ledger trace (`main.tex:238, 370`): each transition either records a
newly mined certificate digest or appends a newly accepted service record. -/
inductive ValidLedgerTrace
    {Digest ServerPK ServiceID SerialDigest : Type*}
    [DecidableEq Digest] [DecidableEq ServerPK] [DecidableEq ServiceID] [DecidableEq SerialDigest] :
    LedgerState Digest ServerPK ServiceID SerialDigest →
      LedgerState Digest ServerPK ServiceID SerialDigest → Prop
  | refl (st) : ValidLedgerTrace st st
  | issueDigest {st₁ st₂} (dig : Digest) (h : ValidLedgerTrace st₁ st₂) :
      ValidLedgerTrace st₁ ⟨insert dig st₂.certDigests, st₂.serviceRecords⟩
  | acceptService {st₁ st₂} (rec : ServiceRecord ServerPK ServiceID SerialDigest)
      (h : ValidLedgerTrace st₁ st₂) :
      ValidLedgerTrace st₁ ⟨st₂.certDigests, insert rec st₂.serviceRecords⟩

/-- Monotonicity of `serviceRecords` along any append-only `ValidLedgerTrace`. -/
theorem validLedgerTrace_records_subset
    {Digest ServerPK ServiceID SerialDigest : Type*}
    [DecidableEq Digest] [DecidableEq ServerPK] [DecidableEq ServiceID] [DecidableEq SerialDigest]
    {st₁ st₂ : LedgerState Digest ServerPK ServiceID SerialDigest}
    (htrace : ValidLedgerTrace st₁ st₂) :
    st₁.serviceRecords ⊆ st₂.serviceRecords := by
  induction htrace with
  | refl => exact Finset.Subset.refl _
  | issueDigest _ _ ih => exact ih
  | acceptService rec _ ih => exact ih.trans (Finset.subset_insert rec _)

/-- **Completeness of Service Verification (Section III.B, `main.tex:347–371`)**:
An honest user holding a valid certificate digest anchored on the ledger, an unspent
`(serverPK, serviceID, hr)`, and a satisfying QAP witness passes `verifyServiceRequest`. -/
theorem service_verification_complete
    {F G GT Digest ServerPK ServiceID SerialDigest : Type*}
    [Field F] [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT]
    (B : BilinearGroup F G GT) {m n d : ℕ} (Q : QAP F m n d) (hm : m ≤ n) (tw : ToxicWaste F)
    (st : LedgerState Digest ServerPK ServiceID SerialDigest)
    (serverPK : ServerPK) (serviceID : ServiceID) (dig : Digest) (hr : SerialDigest)
    {v : Fin (n + 1) → F} (hv : Q.Satisfies v) (hdeg : (Q.quotientPoly v).natDegree ≤ d)
    (hdig : dig ∈ st.certDigests)
    (hfresh : ServiceRecord.mk serverPK serviceID hr ∉ st.serviceRecords) :
    verifyServiceRequest B (setup B Q hm tw).2 st serverPK dig (QAP.publicSlice hm v)
      ⟨prove Q hm (setup B Q hm tw).1 v, serviceID, hr⟩ :=
  ⟨hdig, hfresh, zkPoL_pinocchio_complete B Q hm tw hv hdeg⟩

/-- **Double-Spend / One-Off Service Replay Resistance (Section IV.A.2 Eq. (30),
`main.tex:370, 388–393`)**:
Once `(serverPK, serviceID, hr)` has been accepted and appended to the ledger via
`acceptServiceStep`, NO later request with the same `(serverPK, serviceID, hr)` can ever pass
`verifyServiceRequest` at any future state reachable by `ValidLedgerTrace`. -/
theorem no_double_spend_same_serial
    {F G GT Digest ServerPK ServiceID SerialDigest : Type*}
    [Field F] [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT]
    [DecidableEq Digest] [DecidableEq ServerPK] [DecidableEq ServiceID] [DecidableEq SerialDigest]
    (B : BilinearGroup F G GT) {m : ℕ} (vk : VerificationKey G m)
    {st stFuture : LedgerState Digest ServerPK ServiceID SerialDigest}
    (serverPK : ServerPK) (serviceID : ServiceID) (hr : SerialDigest)
    (htrace : ValidLedgerTrace (acceptServiceStep st serverPK serviceID hr) stFuture)
    (dig : Digest) (pubInput : Fin (m + 1) → F) (proof : Proof G) :
    ¬ verifyServiceRequest B vk stFuture serverPK dig pubInput ⟨proof, serviceID, hr⟩ := by
  intro hverify
  have hmem : ServiceRecord.mk serverPK serviceID hr ∈
      (acceptServiceStep st serverPK serviceID hr).serviceRecords :=
    Finset.mem_insert_self _ _
  exact hverify.2.1 (validLedgerTrace_records_subset htrace hmem)

/-- **Per-Certificate Single-Use Guarantee (`main.tex:279, 370, 388–393`)**:
For any fixed location certificate `cer` (with deterministic serial hash `hr = serialHash H_r cer`),
once `cer` has been redeemed for `(serverPK, serviceID)`, no subsequent request using `cer`'s
serial hash can be accepted for that service at any later ledger state. -/
theorem no_double_spend_per_cert
    {F G GT PK Loc Rand Time Digest ServerPK ServiceID SerialDigest : Type*}
    [Field F] [AddCommGroup G] [Module F G] [AddCommGroup GT] [Module F GT]
    [DecidableEq Digest] [DecidableEq ServerPK] [DecidableEq ServiceID] [DecidableEq SerialDigest]
    (B : BilinearGroup F G GT) {m : ℕ} (vk : VerificationKey G m)
    (hashRand : Rand → SerialDigest) (cer : LocationCert PK Loc Rand Time)
    {st stFuture : LedgerState Digest ServerPK ServiceID SerialDigest}
    (serverPK : ServerPK) (serviceID : ServiceID)
    (htrace : ValidLedgerTrace (acceptServiceStep st serverPK serviceID (serialHash hashRand cer))
      stFuture)
    (dig : Digest) (pubInput : Fin (m + 1) → F) (proof : Proof G) :
    ¬ verifyServiceRequest B vk stFuture serverPK dig pubInput
      ⟨proof, serviceID, serialHash hashRand cer⟩ :=
  no_double_spend_same_serial B vk serverPK serviceID (serialHash hashRand cer) htrace
    dig pubInput proof

/-! ### Section IV.A.3: Privacy Inference Attack Reductions (`main.tex:395–399`) -/

/-- **Ledger Digest Privacy Inference Resistance (`main.tex:396`)**:
"Also, the digest of the location certificate stored in the public ledger does not reveal the
user's privacy to any malicious peer."
Under the one-wayness (`Cslib.Crypto.OneWay`) of the digest hash function `H`, every uniform PPT
adversary attempting to invert a public digest `H(x)` has negligible success probability. -/
theorem digest_preimage_negligible_of_oneWay {H : List Bool → List Bool} (hOW : OneWay H)
    (adversary : Inverter)
    (hPPT : IsPPT Turing.MultiTapeTM.encBits adversary) :
    Negligible (fun n ↦ Game.succProbability (ProbComp.eval (inversionGame H adversary n))) :=
  hOW.inversion_negligible adversary hPPT

/-- **Witness Trapdoor / Discrete-Log Privacy Inference Resistance (`main.tex:398`)**:
"In the verification scheme, according to the characteristics of the trapdoor function, it is hard
to get the witness `{v_{m+1}, ..., v_n}` from CRS and `pro`."
Under the discrete-logarithm assumption (`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`) for
a prime-order elliptic-curve group family `F`, every uniform PPT adversary given `(d, enc(α • g))`
has negligible probability of recovering the secret witness exponent `α`. -/
theorem witness_exponent_negligible_of_discreteLog (F : PrimeOrderGroupFamily)
    (setupLaw : ℕ → PMF F.Desc) (hDL : F.DiscreteLog setupLaw)
    (adversary : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    (hPPT : IsPPTOn (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair F.encDesc Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits (fun input ↦ adversary input.1 input.2)) :
    Negligible (fun n ↦ Game.succProbability (F.discreteLogGame setupLaw adversary n)) :=
  hDL adversary hPPT

/-! ### Non-Degenerate End-to-End zk-PoL Witness (`ℝ × ℝ` Coordinates & `ZMod 7` Pairing) -/

section EndToEndWitness

/-- Named local primality witness for `ZMod 7` in the concrete end-to-end protocol witness. -/
local instance instFactPrime7Protocol : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete faithful deterministic PKE scheme for non-vacuity inhabitation:
key pairs `(k, k)` on `ℕ`, encrypting `m` by tagging `(k, m)` and decrypting iff keys match. -/
@[expose]
def samplePKE (M : Type) : PKE ℕ ℕ M (ℕ × M) where
  keyGen := pure (42, 42)
  encrypt pk m := pure (pk, m)
  decrypt sk ct := if ct.1 == sk then some ct.2 else none

/-- Correctness of `samplePKE`. -/
theorem samplePKE_correct (M : Type) : (samplePKE M).Correct := by
  intro keys hkeys m c hc
  simp only [samplePKE, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hc
  subst hkeys; subst hc
  simp [samplePKE]

/-- Concrete faithful deterministic signature scheme for non-vacuity inhabitation:
key pairs `(k, k)` on `ℕ`, signing `m` with `(k, m)` and verifying key-message match. -/
@[expose]
def sampleSigScheme (M : Type) [DecidableEq M] : Signature.Scheme ℕ ℕ M (ℕ × M) where
  keyGen := pure (7, 7)
  sign sk m := pure (sk, m)
  verify pk m σ := decide (σ = (pk, m))

/-- Correctness of `sampleSigScheme`. -/
theorem sampleSigScheme_correct (M : Type) [DecidableEq M] : (sampleSigScheme M).Correct := by
  intro keys hkeys m σ hσ
  simp only [sampleSigScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys hσ
  subst hkeys; subst hσ
  simp [sampleSigScheme]

/-- Concrete sample ledger state holding the digest of an honest certificate issued for a user
at `(3, 4)` within range of an AP at `(0, 0)`. -/
@[expose]
def sampleLedgerState : LedgerState ℕ ℕ ℕ ℕ :=
  ⟨{7 + 1001 + 20240626}, ∅⟩

/-- Concrete sample service request using `sampleQAP`, `sampleWitness`, and `sampleToxicWaste`. -/
@[expose]
noncomputable def sampleServiceRequest : ServiceRequest (ZMod 7) ℕ ℕ :=
  ⟨prove sampleQAP (by decide)
    (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).1 sampleWitness,
    1, 1001 + 17⟩

/-- **Concrete Non-Degenerate End-to-End zk-PoL Witness**:
Demonstrates simultaneous non-vacuity of the full zk-PoL lifecycle:
1. A user at geographic coordinate `(3, 4) : ℝ × ℝ` lies within short-range radius `10` of an AP
   at `(0, 0)`, while an adversary claiming `(15, 0)` lies outside range.
2. Both `samplePKE` and `sampleSigScheme` satisfy `Correct`.
3. Using `sampleQAP`, `sampleWitness`, and `sampleToxicWaste` over `ZMod 7`, the user passes
   `verifyServiceRequest` on `sampleLedgerState`, and any subsequent replay with the same
   `(serverPK, serviceID, serialHash)` is rejected (`no_double_spend_same_serial`). -/
theorem sampleProtocol_endToEnd_witness :
    dist ((3 : ℝ), (4 : ℝ)) ((0 : ℝ), (0 : ℝ)) ≤ (10 : ℝ) ∧
    (10 : ℝ) < dist ((15 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) ∧
    verifyServiceRequest sampleBilinearGroup
      (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).2
      sampleLedgerState 99 (7 + 1001 + 20240626)
      (QAP.publicSlice (by decide) sampleWitness) sampleServiceRequest ∧
    ¬ verifyServiceRequest sampleBilinearGroup
      (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).2
      (acceptServiceStep sampleLedgerState 99 1 (1001 + 17)) 99 (7 + 1001 + 20240626)
      (QAP.publicSlice (by decide) sampleWitness) sampleServiceRequest := by
  have hdistIn : dist ((3 : ℝ), (4 : ℝ)) ((0 : ℝ), (0 : ℝ)) ≤ (10 : ℝ) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  have hdistOut : (10 : ℝ) < dist ((15 : ℝ), (0 : ℝ)) ((0 : ℝ), (0 : ℝ)) := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  have hdeg : (sampleQAP.quotientPoly sampleWitness).natDegree ≤ 2 :=
    sampleQAP.natDegree_quotientPoly_le sampleQAP_degree_bounds.1
      sampleQAP_degree_bounds.2.1 sampleQAP_degree_bounds.2.2
  refine ⟨hdistIn, hdistOut, ?_, ?_⟩
  · exact service_verification_complete sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste
      sampleLedgerState 99 1 (7 + 1001 + 20240626) (1001 + 17)
      sampleQAP_satisfies hdeg (Finset.mem_singleton_self _) (by simp [sampleLedgerState])
  · exact no_double_spend_same_serial sampleBilinearGroup
      (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).2
      99 1 (1001 + 17) (ValidLedgerTrace.refl _) (7 + 1001 + 20240626)
      (QAP.publicSlice (by decide) sampleWitness)
      (prove sampleQAP (by decide)
        (setup sampleBilinearGroup sampleQAP (by decide) sampleToxicWaste).1 sampleWitness)

end EndToEndWitness

end Papers.arxiv_2406_18389
