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

public import Papers.arxiv_2407_12536.SSI

/-!
# RFC-7250 Certificate Types and the `did_methods` TLS 1.3 Extension

Formalization of the TLS 1.3 certificate-type negotiation and `did_methods` extension introduced in
Section 1 (`main.tex:54`) and Section 3.2 (`sec:vc-handshake`, `main.tex:173-213`) of Perugini and
Vesco, *An Efficient TLS 1.3 Handshake Protocol with VC Certificate Type* (`arXiv:2407.12536`).

## Main definitions

* `Papers.arxiv_2407_12536.CertificateType`: certificate types `X.509`, `RawPublicKey`, and the
  newly added `VC` certificate type (`main.tex:180`).
* `Papers.arxiv_2407_12536.DIDMethodList`: RFC-8446 vector `DIDMethod did_methods<2..2^16-2>`
  enforcing 2-byte enum elements and wire-length bounds `2 ≤ 2 * len ≤ 2^16 - 2`
  (`main.tex:185-199`).
* `Papers.arxiv_2407_12536.ClientExtensions`, `Papers.arxiv_2407_12536.ServerCapabilities`,
  `Papers.arxiv_2407_12536.ServerEncryptedExtensions`, and
  `Papers.arxiv_2407_12536.negotiateExtensions`: RFC-7250 + `did_methods` negotiation logic
  (`main.tex:181-212`).
* `Papers.arxiv_2407_12536.vcMethodCompatible`: authentication-phase check that a VC's subject
  DID method appears in the peer's `did_methods` list (`main.tex:203`).

## Main results

* `Papers.arxiv_2407_12536.DIDMethodList.byteLength_bounds`: exact RFC-8446 wire-length bounds
  `2 ≤ byteLength ≤ 65534` and parity (`main.tex:195`).
* `Papers.arxiv_2407_12536.negotiateExtensions_wellFormed`: every successful negotiation obeys
  all wire obligations from `main.tex:181, 201`.
* `Papers.arxiv_2407_12536.negotiateExtensions_full_vc`: mutual VC negotiation when both peers
  support `VC` and share a DID method (`main.tex:181, 201`).
* `Papers.arxiv_2407_12536.negotiateExtensions_hybrid_x509_client_vc_server` and
  `Papers.arxiv_2407_12536.negotiateExtensions_hybrid_vc_client_x509_server`: hybrid
  interoperability (`main.tex:176, 211, 360-362`).
* `Papers.arxiv_2407_12536.negotiateExtensions_fallback_no_rfc7250` and
  `Papers.arxiv_2407_12536.negotiateExtensions_fallback_x509_only`: automatic fallback to the
  original X.509 handshake (`main.tex:54, 212, 363`).
-/

public section

namespace Papers.arxiv_2407_12536

/-- TLS certificate types negotiated via RFC-7250 `client_certificate_type` and
`server_certificate_type`, extended with `VC` (`main.tex:54`, `main.tex:178-181`). -/
inductive CertificateType where
  /-- Standard PKI X.509 certificate chain (`RFC-5280`, default fallback). -/
  | x509
  /-- Raw Public Key (`RFC-7250`). -/
  | rawPublicKey
  /-- Verifiable Credential certificate type introduced by the paper (`main.tex:180`). -/
  | vc
deriving DecidableEq, Repr

/-- The `DIDMethodList` wire structure (`struct { DIDMethod did_methods<2..2^16-2> }`,
`main.tex:194-197`), encoding between `1` and `32767` two-byte `DIDMethod` entries. -/
@[ext]
structure DIDMethodList where
  /-- Ordered list of supported DID methods. -/
  methods : List DIDMethod
  /-- Wire lower bound: at least 1 method (`2` bytes). -/
  nonempty : 1 ≤ methods.length
  /-- Wire upper bound: at most `32767` methods (`2^16 - 2 = 65534` bytes). -/
  length_le : methods.length ≤ 32767
deriving DecidableEq, Repr

namespace DIDMethodList

/-- Encoded payload length in bytes (2 bytes per 16-bit `DIDMethod` entry). -/
def byteLength (l : DIDMethodList) : ℕ :=
  2 * l.methods.length

/-- Wire byte-length formula. -/
theorem byteLength_eq (l : DIDMethodList) : l.byteLength = 2 * l.methods.length := by rfl

/-- Exact RFC-8446 vector bounds `2 ≤ byteLength ≤ 2^16 - 2` (`main.tex:195`). -/
theorem byteLength_bounds (l : DIDMethodList) :
    2 ≤ l.byteLength ∧ l.byteLength ≤ 2 ^ 16 - 2 := by
  have h1 := l.nonempty
  have h2 := l.length_le
  rw [byteLength_eq]
  omega

/-- Every valid `DIDMethodList` wire payload has even byte length. -/
theorem even_byteLength (l : DIDMethodList) : Even l.byteLength :=
  ⟨l.methods.length, by rw [byteLength_eq]; omega⟩

/-- Smart constructor checking the RFC-8446 vector length bounds on an arbitrary method list. -/
def ofList? (ms : List DIDMethod) : Option DIDMethodList :=
  if h : 1 ≤ ms.length ∧ ms.length ≤ 32767 then
    some { methods := ms, nonempty := h.1, length_le := h.2 }
  else
    none

/-- Characterization of `DIDMethodList.ofList?`. -/
theorem ofList?_eq_some_iff (ms : List DIDMethod) (l : DIDMethodList) :
    ofList? ms = some l ↔ 1 ≤ ms.length ∧ ms.length ≤ 32767 ∧ l.methods = ms := by
  unfold ofList?
  by_cases h : 1 ≤ ms.length ∧ ms.length ≤ 32767
  · simp only [h, ↓reduceDIte, Option.some.injEq, true_and]
    constructor
    · intro heq
      rw [← heq]
    · intro hm
      exact DIDMethodList.ext hm.symm
  · simp only [h, ↓reduceDIte, reduceCtorEq, false_iff, not_and]
    intro h1 h2 _
    exact h ⟨h1, h2⟩

end DIDMethodList

/-- Extensions advertised by the client in `ClientHello` (`main.tex:181`, `main.tex:201`). -/
@[ext]
structure ClientExtensions where
  /-- Optional `client_certificate_type` preference list (`RFC-7250`). -/
  clientCertTypes : Option (List CertificateType)
  /-- Optional `server_certificate_type` preference list (`RFC-7250`). -/
  serverCertTypes : Option (List CertificateType)
  /-- Optional `did_methods` extension listing ledgers the client can resolve (`main.tex:183`). -/
  didMethods : Option DIDMethodList
deriving DecidableEq, Repr

/-- Client-side wire obligation (`main.tex:201`): a client sending `server_certificate_type`
containing `VC` must also send the `did_methods` extension. -/
def ClientExtensions.WellFormed (ext : ClientExtensions) : Prop :=
  ∀ offered, ext.serverCertTypes = some offered →
    CertificateType.vc ∈ offered → ext.didMethods.isSome = true

/-- Characterization of `ClientExtensions.WellFormed`. -/
theorem ClientExtensions.wellFormed_iff (ext : ClientExtensions) :
    ext.WellFormed ↔
      ∀ offered, ext.serverCertTypes = some offered →
        CertificateType.vc ∈ offered → ext.didMethods.isSome = true := by rfl

/-- Server configuration describing RFC-7250 support, accepted certificate types, and supported
DID methods (`main.tex:181-212`). -/
@[ext]
structure ServerCapabilities where
  /-- Whether the server implements RFC-7250 certificate-type negotiation (`main.tex:212, 363`). -/
  supportsRFC7250 : Bool
  /-- Certificate types accepted by the server for client authentication. -/
  clientCertTypes : List CertificateType
  /-- Certificate types the server can present for server authentication. -/
  serverCertTypes : List CertificateType
  /-- DID methods supported by the server for resolving peer DID Documents. -/
  didMethods : List DIDMethod
deriving DecidableEq, Repr

/-- Extensions selected by the server in `EncryptedExtensions` (`main.tex:181`, `main.tex:201`). -/
@[ext]
structure ServerEncryptedExtensions where
  /-- Selected `client_certificate_type`, or `none` when defaulting to `X.509`. -/
  selectedClientCertType : Option CertificateType
  /-- Selected `server_certificate_type`, or `none` when defaulting to `X.509`. -/
  selectedServerCertType : Option CertificateType
  /-- Shared `did_methods` list returned when DID methods are negotiated (`main.tex:201`). -/
  sharedDidMethods : Option DIDMethodList
deriving DecidableEq, Repr

namespace ServerEncryptedExtensions

/-- Effective client certificate type after RFC-7250 fallback (`X.509` if omitted). -/
def effectiveClientType (resp : ServerEncryptedExtensions) : CertificateType :=
  resp.selectedClientCertType.getD .x509

/-- Effective server certificate type after RFC-7250 fallback (`X.509` if omitted). -/
def effectiveServerType (resp : ServerEncryptedExtensions) : CertificateType :=
  resp.selectedServerCertType.getD .x509

/-- When `selectedClientCertType = some t`, the effective client certificate type is `t`. -/
theorem effectiveClientType_eq_of_some {resp : ServerEncryptedExtensions} {t : CertificateType}
    (h : resp.selectedClientCertType = some t) : resp.effectiveClientType = t := by
  simp [effectiveClientType, h]

/-- When `selectedServerCertType = some t`, the effective server certificate type is `t`. -/
theorem effectiveServerType_eq_of_some {resp : ServerEncryptedExtensions} {t : CertificateType}
    (h : resp.selectedServerCertType = some t) : resp.effectiveServerType = t := by
  simp [effectiveServerType, h]

/-- Server-side wire obligations (`main.tex:181`, `main.tex:201`):
1. Any selected server or client certificate type comes from the client's offered list and is
   supported by the server.
2. Under RFC-7250, whenever the client sends `server_certificate_type` or
   `client_certificate_type`, a matching certificate type is selected.
3. Selecting `VC` for `client_certificate_type` requires sending `did_methods`.
4. Selecting `VC` for `server_certificate_type` requires a negotiated shared `did_methods` list.
5. Any sent `sharedDidMethods` list contains the DID methods shared by client and server when the
   client sent `did_methods`, or the server's supported methods when `client.didMethods = none` and
   `selectedClientCertType = some .vc`. -/
def WellFormed (client : ClientExtensions) (server : ServerCapabilities)
    (resp : ServerEncryptedExtensions) : Prop :=
  (∀ t, resp.selectedServerCertType = some t →
      ∃ offered, client.serverCertTypes = some offered ∧
        t ∈ offered ∧ t ∈ server.serverCertTypes) ∧
  (∀ t, resp.selectedClientCertType = some t →
      ∃ offered, client.clientCertTypes = some offered ∧
        t ∈ offered ∧ t ∈ server.clientCertTypes) ∧
  (server.supportsRFC7250 = true →
      client.serverCertTypes.isSome = true → resp.selectedServerCertType.isSome = true) ∧
  (server.supportsRFC7250 = true →
      client.clientCertTypes.isSome = true → resp.selectedClientCertType.isSome = true) ∧
  (resp.selectedClientCertType = some .vc → resp.sharedDidMethods.isSome = true) ∧
  (resp.selectedServerCertType = some .vc → resp.sharedDidMethods.isSome = true) ∧
  (∀ shared, resp.sharedDidMethods = some shared →
      (∃ cList, client.didMethods = some cList ∧
        ∀ m, m ∈ shared.methods ↔ m ∈ cList.methods ∧ m ∈ server.didMethods) ∨
      (client.didMethods = none ∧ resp.selectedClientCertType = some .vc ∧
        ∀ m, m ∈ shared.methods ↔ m ∈ server.didMethods))

/-- Extracting the shared `did_methods` membership characterization from `WellFormed`. -/
theorem wellFormed_sharedDidMethods_iff {client : ClientExtensions} {server : ServerCapabilities}
    {resp : ServerEncryptedExtensions} (hwf : resp.WellFormed client server)
    {cList shared : DIDMethodList}
    (hc : client.didMethods = some cList) (hs : resp.sharedDidMethods = some shared)
    (m : DIDMethod) :
    m ∈ shared.methods ↔ m ∈ cList.methods ∧ m ∈ server.didMethods := by
  rcases hwf.2.2.2.2.2.2 shared hs with ⟨cList', hc', hiff⟩ | ⟨hnone, _⟩
  · have hEq : cList' = cList := Option.some.inj (hc'.symm.trans hc)
    subst hEq
    exact hiff m
  · simp [hnone] at hc

end ServerEncryptedExtensions

/-- First client-preferred certificate type supported by the server (`RFC-7250`). -/
def selectCertType (offered supported : List CertificateType) : Option CertificateType :=
  offered.find? (fun t ↦ supported.contains t)

/-- Characterization of `selectCertType` returning `some t`. -/
theorem selectCertType_eq_some_mem {offered supported : List CertificateType}
    {t : CertificateType} (h : selectCertType offered supported = some t) :
    t ∈ offered ∧ t ∈ supported := by
  unfold selectCertType at h
  have hmem := List.mem_of_find?_eq_some h
  have hsat := List.find?_some h
  simp only [List.contains_eq_mem, decide_eq_true_eq] at hsat
  exact ⟨hmem, hsat⟩

/-- Characterization of `selectCertType` returning `none`. -/
theorem selectCertType_eq_none_iff (offered supported : List CertificateType) :
    selectCertType offered supported = none ↔ ∀ t ∈ offered, t ∉ supported := by
  simp [selectCertType, List.find?_eq_none]

/-- Compute the shared `DIDMethodList` from a client's `DIDMethodList` and the server's supported
methods (`main.tex:201`), returning `none` if their intersection is empty. -/
def intersectDIDMethods (clientList : DIDMethodList) (serverMethods : List DIDMethod) :
    Option DIDMethodList :=
  let shared := clientList.methods.filter (fun m ↦ serverMethods.contains m)
  if h : 1 ≤ shared.length then
    some {
      methods := shared
      nonempty := h
      length_le := Nat.le_trans (List.length_filter_le _ _) clientList.length_le
    }
  else
    none

/-- Membership characterization of `intersectDIDMethods` (`main.tex:201`). -/
theorem intersectDIDMethods_mem_iff {clientList : DIDMethodList}
    {serverMethods : List DIDMethod} {shared : DIDMethodList}
    (h : intersectDIDMethods clientList serverMethods = some shared) (m : DIDMethod) :
    m ∈ shared.methods ↔ m ∈ clientList.methods ∧ m ∈ serverMethods := by
  unfold intersectDIDMethods at h
  dsimp only at h
  split_ifs at h with hne
  simp only [Option.some.injEq] at h
  rw [← h]
  simp [List.mem_filter]

/-- `intersectDIDMethods` returns `none` iff client and server share no DID method. -/
theorem intersectDIDMethods_eq_none_iff (clientList : DIDMethodList)
    (serverMethods : List DIDMethod) :
    intersectDIDMethods clientList serverMethods = none ↔
      ∀ m ∈ clientList.methods, m ∉ serverMethods := by
  unfold intersectDIDMethods
  dsimp only
  split_ifs with hne
  · simp only [false_iff, not_forall, Classical.not_not]
    have hpos : 0 < (clientList.methods.filter (fun m ↦ serverMethods.contains m)).length := by
      omega
    obtain ⟨m, hm⟩ := List.exists_mem_of_length_pos hpos
    rw [List.mem_filter] at hm
    exact ⟨m, hm.1, by simpa using hm.2⟩
  · simp only [true_iff]
    intro m hm hms
    have hmem : m ∈ clientList.methods.filter (fun x ↦ serverMethods.contains x) :=
      List.mem_filter.mpr ⟨hm, by simpa using hms⟩
    have hpos : 1 ≤ (clientList.methods.filter (fun x ↦ serverMethods.contains x)).length :=
      List.length_pos_of_mem hmem
    exact hne hpos

/-- Deterministic RFC-7250 + `did_methods` extension negotiation performed by the server upon
receiving `ClientHello` (`main.tex:181-212`). Aborts (`none`) if the server supports RFC-7250 and
the client's offered certificate types have no supported match, or if `VC` is selected without a
valid `did_methods` list. When `client.didMethods = none` and `client_certificate_type = some .vc`,
the server advertises its own `did_methods` list (`main.tex:201, 211`). -/
def negotiateExtensions (client : ClientExtensions) (server : ServerCapabilities) :
    Option ServerEncryptedExtensions :=
  if !server.supportsRFC7250 then
    some {
      selectedClientCertType := none
      selectedServerCertType := none
      sharedDidMethods := none
    }
  else
    let selServer := client.serverCertTypes.bind (fun offered ↦
      selectCertType offered server.serverCertTypes)
    let selClient := client.clientCertTypes.bind (fun offered ↦
      selectCertType offered server.clientCertTypes)
    if (client.serverCertTypes.isSome && selServer.isNone) ||
        (client.clientCertTypes.isSome && selClient.isNone) then
      none
    else
      let shared :=
        match client.didMethods with
        | some cList => intersectDIDMethods cList server.didMethods
        | none =>
            if selClient == some .vc then DIDMethodList.ofList? server.didMethods else none
      if (selServer == some .vc || selClient == some .vc) && shared.isNone then
        none
      else
        some {
          selectedClientCertType := selClient
          selectedServerCertType := selServer
          sharedDidMethods := shared
        }

/-- Authentication-phase DID-method compatibility check (`main.tex:203`): an endpoint
authenticating with a `VC` checks that its VC's subject DID method is in the peer's `did_methods`
list. -/
def vcMethodCompatible {Id Claim Sig : Type*} (vc : VerifiableCredential Id Claim Sig)
    (peerMethods : DIDMethodList) : Bool :=
  peerMethods.methods.contains vc.claims.subject.method

/-- Characterization of `vcMethodCompatible`. -/
theorem vcMethodCompatible_eq_true_iff {Id Claim Sig : Type*}
    (vc : VerifiableCredential Id Claim Sig) (peerMethods : DIDMethodList) :
    vcMethodCompatible vc peerMethods = true ↔
      vc.claims.subject.method ∈ peerMethods.methods := by
  dsimp only [vcMethodCompatible]
  rw [List.contains_eq_mem (as := peerMethods.methods) (a := vc.claims.subject.method),
    decide_eq_true_eq]

/-- **Server extension negotiation soundness** (`main.tex:181`, `main.tex:201`): every successful
output of `negotiateExtensions` satisfies all RFC-7250 and `did_methods` well-formedness rules. -/
theorem negotiateExtensions_wellFormed {client : ClientExtensions} {server : ServerCapabilities}
    {resp : ServerEncryptedExtensions}
    (h : negotiateExtensions client server = some resp) :
    resp.WellFormed client server := by
  unfold negotiateExtensions at h
  by_cases hrfc : server.supportsRFC7250 = true
  · simp only [hrfc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    set selServer := client.serverCertTypes.bind (fun offered ↦
      selectCertType offered server.serverCertTypes)
    set selClient := client.clientCertTypes.bind (fun offered ↦
      selectCertType offered server.clientCertTypes)
    set shared :=
      match client.didMethods with
      | some cList => intersectDIDMethods cList server.didMethods
      | none =>
          if selClient == some CertificateType.vc then
            DIDMethodList.ofList? server.didMethods
          else none
    change ((if (client.serverCertTypes.isSome && selServer.isNone) ||
        (client.clientCertTypes.isSome && selClient.isNone) then none
      else if (selServer == some CertificateType.vc || selClient == some CertificateType.vc) &&
          shared.isNone then none
      else some (ServerEncryptedExtensions.mk selClient selServer shared)) = some resp) at h
    by_cases hcert : ((client.serverCertTypes.isSome && selServer.isNone) ||
        (client.clientCertTypes.isSome && selClient.isNone)) = true
    · simp [hcert] at h
    · simp only [hcert, Bool.false_eq_true, ↓reduceIte] at h
      by_cases habort : ((selServer == some CertificateType.vc ||
          selClient == some CertificateType.vc) && shared.isNone) = true
      · simp [habort] at h
      · simp only [habort, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro t ht
          cases hcs : client.serverCertTypes with
          | none => simp [selServer, hcs] at ht
          | some offered =>
              simp only [selServer, hcs, Option.bind_some] at ht
              obtain ⟨hm1, hm2⟩ := selectCertType_eq_some_mem ht
              exact ⟨offered, rfl, hm1, hm2⟩
        · intro t ht
          cases hcc : client.clientCertTypes with
          | none => simp [selClient, hcc] at ht
          | some offered =>
              simp only [selClient, hcc, Option.bind_some] at ht
              obtain ⟨hm1, hm2⟩ := selectCertType_eq_some_mem ht
              exact ⟨offered, rfl, hm1, hm2⟩
        · intro _ hsome
          simp only [Bool.or_eq_true, Bool.and_eq_true, hsome, Bool.true_and, not_or] at hcert
          simpa [Option.isSome_iff_ne_none] using hcert.1
        · intro _ hsome
          simp only [Bool.or_eq_true, Bool.and_eq_true, hsome, Bool.true_and, not_or] at hcert
          simpa [Option.isSome_iff_ne_none] using hcert.2
        · intro hvc
          dsimp only at hvc
          rw [hvc] at habort
          simp only [beq_self_eq_true, Bool.or_true, Bool.true_and,
            Option.isNone_iff_eq_none] at habort
          exact Option.isSome_iff_ne_none.mpr habort
        · intro hvc
          dsimp only at hvc
          rw [hvc] at habort
          simp only [beq_self_eq_true, Bool.true_or, Bool.true_and,
            Option.isNone_iff_eq_none] at habort
          exact Option.isSome_iff_ne_none.mpr habort
        · intro sh hsh
          dsimp only [shared] at hsh
          cases hcd : client.didMethods with
          | none =>
              simp only [hcd] at hsh
              split_ifs at hsh with hsel
              right
              refine ⟨rfl, beq_iff_eq.mp hsel, ?_⟩
              obtain ⟨_, _, hm⟩ :=
                (DIDMethodList.ofList?_eq_some_iff server.didMethods sh).mp hsh
              intro m
              rw [hm]
          | some cList =>
              left
              simp only [hcd] at hsh
              exact ⟨cList, rfl, intersectDIDMethods_mem_iff hsh⟩
  · simp only [hrfc, Bool.not_false, ↓reduceIte, Option.some.injEq] at h
    subst h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hrfc]

/-- **Fallback when server does not implement RFC-7250** (`main.tex:54`, `main.tex:212`,
`main.tex:363`): negotiation succeeds without certificate-type extensions and defaults both roles to
`X.509`. -/
theorem negotiateExtensions_fallback_no_rfc7250 (client : ClientExtensions)
    {server : ServerCapabilities} (hno : server.supportsRFC7250 = false) :
    ∃ resp, negotiateExtensions client server = some resp ∧
      resp.selectedClientCertType = none ∧
      resp.selectedServerCertType = none ∧
      resp.effectiveClientType = .x509 ∧
      resp.effectiveServerType = .x509 := by
  refine ⟨⟨none, none, none⟩, ?_, rfl, rfl, rfl, rfl⟩
  simp [negotiateExtensions, hno]

/-- **Fallback when server supports RFC-7250 with X.509 only** (`main.tex:212`, `main.tex:363`):
a client offering `[VC, X.509]` falls back cleanly to `(X.509, X.509)`. -/
theorem negotiateExtensions_fallback_x509_only {client : ClientExtensions}
    {server : ServerCapabilities}
    (hrfc : server.supportsRFC7250 = true)
    (hcc : client.clientCertTypes = some [.vc, .x509])
    (hcs : client.serverCertTypes = some [.vc, .x509])
    (hsc : server.clientCertTypes = [.x509])
    (hss : server.serverCertTypes = [.x509]) :
    ∃ resp, negotiateExtensions client server = some resp ∧
      resp.effectiveClientType = .x509 ∧
      resp.effectiveServerType = .x509 := by
  refine ⟨⟨some .x509, some .x509,
    client.didMethods.bind (fun cList ↦ intersectDIDMethods cList server.didMethods)⟩,
    ?_, rfl, rfl⟩
  cases hcd : client.didMethods <;>
    simp [negotiateExtensions, hrfc, hcc, hcs, hsc, hss, hcd, selectCertType]

/-- **Full VC negotiation** (`main.tex:181`, `main.tex:201`): when client prefers `VC` for both
roles and shares at least one DID method with a `VC`-capable server, negotiation selects `(VC, VC)`
together with their nonempty shared `DIDMethodList`. -/
theorem negotiateExtensions_full_vc {client : ClientExtensions} {server : ServerCapabilities}
    {cList : DIDMethodList} {m : DIDMethod}
    (hrfc : server.supportsRFC7250 = true)
    (hcc : ∃ rest, client.clientCertTypes = some (.vc :: rest))
    (hcs : ∃ rest, client.serverCertTypes = some (.vc :: rest))
    (hcd : client.didMethods = some cList)
    (hsc : .vc ∈ server.clientCertTypes)
    (hss : .vc ∈ server.serverCertTypes)
    (hmc : m ∈ cList.methods)
    (hms : m ∈ server.didMethods) :
    ∃ resp shared, negotiateExtensions client server = some resp ∧
      resp.selectedClientCertType = some .vc ∧
      resp.selectedServerCertType = some .vc ∧
      resp.sharedDidMethods = some shared ∧
      m ∈ shared.methods := by
  obtain ⟨restC, hcc⟩ := hcc
  obtain ⟨restS, hcs⟩ := hcs
  have hne : intersectDIDMethods cList server.didMethods ≠ none := by
    rw [ne_eq, intersectDIDMethods_eq_none_iff]
    push Not
    exact ⟨m, hmc, hms⟩
  cases hsh : intersectDIDMethods cList server.didMethods with
  | none => exact absurd hsh hne
  | some shared =>
      refine ⟨⟨some .vc, some .vc, some shared⟩, shared, ?_, rfl, rfl, rfl,
        (intersectDIDMethods_mem_iff hsh m).mpr ⟨hmc, hms⟩⟩
      simp [negotiateExtensions, hrfc, hcc, hcs, hcd, selectCertType, hsc, hss, hsh]

/-- **Hybrid negotiation: X.509 client with VC server** (`main.tex:176`, `main.tex:211`,
Fig. 2a, `main.tex:360-362`). -/
theorem negotiateExtensions_hybrid_x509_client_vc_server {client : ClientExtensions}
    {server : ServerCapabilities} {cList : DIDMethodList} {m : DIDMethod}
    (hrfc : server.supportsRFC7250 = true)
    (hcc : client.clientCertTypes = some [.x509])
    (hcs : ∃ rest, client.serverCertTypes = some (.vc :: rest))
    (hcd : client.didMethods = some cList)
    (hsc : .x509 ∈ server.clientCertTypes)
    (hss : .vc ∈ server.serverCertTypes)
    (hmc : m ∈ cList.methods)
    (hms : m ∈ server.didMethods) :
    ∃ resp shared, negotiateExtensions client server = some resp ∧
      resp.effectiveClientType = .x509 ∧
      resp.effectiveServerType = .vc ∧
      resp.sharedDidMethods = some shared ∧
      m ∈ shared.methods := by
  obtain ⟨restS, hcs⟩ := hcs
  have hne : intersectDIDMethods cList server.didMethods ≠ none := by
    rw [ne_eq, intersectDIDMethods_eq_none_iff]
    push Not
    exact ⟨m, hmc, hms⟩
  cases hsh : intersectDIDMethods cList server.didMethods with
  | none => exact absurd hsh hne
  | some shared =>
      refine ⟨⟨some .x509, some .vc, some shared⟩, shared, ?_, rfl, rfl, rfl,
        (intersectDIDMethods_mem_iff hsh m).mpr ⟨hmc, hms⟩⟩
      simp [negotiateExtensions, hrfc, hcc, hcs, hcd, selectCertType, hsc, hss, hsh]

/-- **Hybrid negotiation: VC client with X.509 server** (`main.tex:176`, `main.tex:211`,
`main.tex:360-362`): holds both when `client.didMethods = none` (permitted because
`server_certificate_type` does not contain `VC`, so the server advertises its own `did_methods`)
and when `client.didMethods = some cList` sharing `m`. -/
theorem negotiateExtensions_hybrid_vc_client_x509_server {client : ClientExtensions}
    {server : ServerCapabilities} {m : DIDMethod}
    (hrfc : server.supportsRFC7250 = true)
    (hcc : ∃ rest, client.clientCertTypes = some (.vc :: rest))
    (hcs : client.serverCertTypes = some [.x509])
    (hsc : .vc ∈ server.clientCertTypes)
    (hss : .x509 ∈ server.serverCertTypes)
    (hms : m ∈ server.didMethods)
    (hbound : server.didMethods.length ≤ 32767)
    (hclient : ∀ cList, client.didMethods = some cList → m ∈ cList.methods) :
    ∃ resp shared, negotiateExtensions client server = some resp ∧
      resp.effectiveClientType = .vc ∧
      resp.effectiveServerType = .x509 ∧
      resp.sharedDidMethods = some shared ∧
      m ∈ shared.methods := by
  obtain ⟨restC, hcc⟩ := hcc
  cases hcd : client.didMethods with
  | none =>
      have hlen : 1 ≤ server.didMethods.length := List.length_pos_of_mem hms
      have hof : DIDMethodList.ofList? server.didMethods =
          some ⟨server.didMethods, hlen, hbound⟩ := by
        simp [DIDMethodList.ofList?, hlen, hbound]
      refine ⟨⟨some .vc, some .x509, some ⟨server.didMethods, hlen, hbound⟩⟩,
        ⟨server.didMethods, hlen, hbound⟩, ?_, rfl, rfl, rfl, hms⟩
      simp [negotiateExtensions, hrfc, hcc, hcs, hcd, selectCertType, hsc, hss, hof]
  | some cList =>
      have hmc : m ∈ cList.methods := hclient cList hcd
      have hne : intersectDIDMethods cList server.didMethods ≠ none := by
        rw [ne_eq, intersectDIDMethods_eq_none_iff]
        push Not
        exact ⟨m, hmc, hms⟩
      cases hsh : intersectDIDMethods cList server.didMethods with
      | none => exact absurd hsh hne
      | some shared =>
          refine ⟨⟨some .vc, some .x509, some shared⟩, shared, ?_, rfl, rfl, rfl,
            (intersectDIDMethods_mem_iff hsh m).mpr ⟨hmc, hms⟩⟩
          simp [negotiateExtensions, hrfc, hcc, hcs, hcd, selectCertType, hsc, hss, hsh]

/-- **Abort when offered certificate types are disjoint from server capabilities** (`RFC-7250`,
`main.tex:181, 212`): when an RFC-7250 server supports none of the client's offered server
certificate types (e.g. client offers only `[VC]` and server supports only `[X.509]`), extension
negotiation aborts (`none`) rather than silently falling back to `X.509`. -/
theorem negotiateExtensions_aborts_when_cert_types_disjoint {client : ClientExtensions}
    {server : ServerCapabilities} {offered : List CertificateType}
    (hrfc : server.supportsRFC7250 = true)
    (hcs : client.serverCertTypes = some offered)
    (hdisj : ∀ t ∈ offered, t ∉ server.serverCertTypes) :
    negotiateExtensions client server = none := by
  have hnone : selectCertType offered server.serverCertTypes = none :=
    (selectCertType_eq_none_iff offered server.serverCertTypes).mpr hdisj
  simp [negotiateExtensions, hrfc, hcs, hnone]

/-- **Abort when VC is selected with disjoint DID methods** (`main.tex:201`, `main.tex:203`):
if server selects `VC` for server authentication and shares no DID method with the client,
extension negotiation aborts (`none`). -/
theorem negotiateExtensions_aborts_when_vc_selected_disjoint {client : ClientExtensions}
    {server : ServerCapabilities} {cList : DIDMethodList}
    (hrfc : server.supportsRFC7250 = true)
    (hcs : ∃ rest, client.serverCertTypes = some (.vc :: rest))
    (hcd : client.didMethods = some cList)
    (hss : .vc ∈ server.serverCertTypes)
    (hdisj : ∀ m ∈ cList.methods, m ∉ server.didMethods) :
    negotiateExtensions client server = none := by
  obtain ⟨restS, hcs⟩ := hcs
  have hsh : intersectDIDMethods cList server.didMethods = none :=
    (intersectDIDMethods_eq_none_iff cList server.didMethods).mpr hdisj
  simp [negotiateExtensions, hrfc, hcs, hcd, selectCertType, hss, hsh]

end Papers.arxiv_2407_12536
