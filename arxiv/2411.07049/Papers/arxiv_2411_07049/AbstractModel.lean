module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shabnam Ghasemirad, Christoph Sprenger, Si
   Liu, Luca Multazzu, David Basin, "Pushing the Limit: Verified Performance-Optimal
   Causally-Consistent Database Transactions", arXiv:2411.07049,
   https://arxiv.org/abs/2411.07049. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07049.TransitionSystem
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic

/-!
# Abstract Transaction Model for TCCv

Formalization of Section 2.3 (`subsec:abstract-transaction-model`) of Ghasemirad et al.,
"Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database Transactions"
(`arXiv:2411.07049`), presenting Xiong et al.'s centralized operational transaction model
instantiated to Transactional Causal Consistency with convergence (`I_TCCv`).

## Main definitions

* `TxID`: Transaction identifiers (`t0` for the initial transaction, `tn sn cl` for client
  `cl`'s transaction at sequence number `sn`).
* `Op`, `Fingerprint`: Read/write operation tags and per-transaction fingerprints
  `Key × Op → Option Val`.
* `AbsVersion`, `AbsKVS`, `View`, `Views`, `AbsConfig`: Multi-versioned key-value store, client
  views, and abstract configurations `(K, U)`.
* `WR`, `SO`, `visTx`, `rdonly`, `canCommitTCCv`: Write-read and session-order relations, visible
  and read-only transaction sets, and the causal closedness condition (`eq:closedness`).
* `viewLe`, `viewWf`, `LWW`, `RYW`, `nextTxids`, `IsUpdateKV`, `updateKV`: View ordering,
  well-formedness (in-bounds and atomic visibility), last-write-wins, read-your-writes, transaction
  ID freshness, and atomic KVS update.
* `AbsEvent`, `absTCCv`: The abstract LTS `I_TCCv` with `commit`, `xview`, and `skip` events.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

/-- Transaction identifiers: the initial database transaction `t0` and client-issued transactions
`tn sn cl` indexed by sequence number `sn` and client identifier `cl`. -/
inductive TxID (ClientID : Type uC) : Type uC where
  /-- The initial transaction populating version 0 of each key. -/
  | t0 : TxID ClientID
  /-- Transaction with sequence number `sn` issued by client `cl`. -/
  | tn (sn : ℕ) (cl : ClientID) : TxID ClientID
  deriving DecidableEq

/-- Operation kind in a transaction fingerprint (`R` for read, `W` for write). -/
inductive Op : Type where
  /-- Read operation. -/
  | r : Op
  /-- Write operation. -/
  | w : Op
  deriving DecidableEq

/-- A transaction fingerprint `F : Key × Op ⇀ Val`, mapping each `(key, op)` pair to at most one
value (snapshot property, Section 2.3). -/
abbrev Fingerprint (Key : Type uK) (Val : Type uV) : Type (max uK uV) :=
  Key × Op → Option Val

/-- A single version stored in the abstract multi-versioned key-value store, recording its stored
value, writer transaction ID, and reader set. -/
@[ext]
structure AbsVersion (Val : Type uV) (ClientID : Type uC) : Type (max uV uC) where
  /-- Value stored in this version (`v_value`). -/
  val : Val
  /-- Transaction that wrote this version (`v_writer`). -/
  writer : TxID ClientID
  /-- Set of transactions that read this version (`v_readers`). -/
  readers : Set (TxID ClientID)

/-- Abstract centralized multi-versioned key-value store `K : Key → List Version`. -/
abbrev AbsKVS (Key : Type uK) (Val : Type uV) (ClientID : Type uC) : Type (max uK uV uC) :=
  Key → List (AbsVersion Val ClientID)

/-- A client's partial view of the KVS, mapping each key to its set of visible version indices. -/
abbrev View (Key : Type uK) : Type uK :=
  Key → Set ℕ

/-- Map from clients to their current views `U : ClientID → View Key`. -/
abbrev Views (Key : Type uK) (ClientID : Type uC) : Type (max uK uC) :=
  ClientID → View Key

/-- Abstract configuration `(K, U)` of the transaction model `I_TCCv`. -/
@[ext]
structure AbsConfig (Key : Type uK) (Val : Type uV) (ClientID : Type uC) :
    Type (max uK uV uC) where
  /-- The centralized multi-versioned KVS. -/
  kvs : AbsKVS Key Val ClientID
  /-- Per-client partial views of the KVS. -/
  views : Views Key ClientID

section Relations

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Pointwise inclusion order `u₁ ⊑ u₂` on client views. -/
def viewLe (u₁ u₂ : View Key) : Prop :=
  ∀ k, u₁ k ⊆ u₂ k

/-- Reflexivity of `viewLe`. -/
theorem viewLe_refl (u : View Key) : viewLe u u :=
  fun _ _ h => h

/-- Transitivity of `viewLe`. -/
theorem viewLe_trans {u₁ u₂ u₃ : View Key} (h₁ : viewLe u₁ u₂) (h₂ : viewLe u₂ u₃) :
    viewLe u₁ u₃ :=
  fun k _ h => h₂ k (h₁ k h)

/-- Write-read dependency relation `WR_K`: `(t₁, t₂) ∈ WR_K` iff `t₂` read a version written by
`t₁` in `kvs`. -/
def WR (kvs : AbsKVS Key Val ClientID) (t₁ t₂ : TxID ClientID) : Prop :=
  ∃ k, ∃ v ∈ kvs k, v.writer = t₁ ∧ t₂ ∈ v.readers

/-- Session order relation `SO`: `(t₁, t₂) ∈ SO` iff `t₁` and `t₂` are issued by the same client
with strictly increasing sequence numbers. -/
def SO (t₁ t₂ : TxID ClientID) : Prop :=
  ∃ cl sn₁ sn₂, t₁ = .tn sn₁ cl ∧ t₂ = .tn sn₂ cl ∧ sn₁ < sn₂

/-- Combined causal dependency step `SO ∪ WR_K`. -/
def causalStep (kvs : AbsKVS Key Val ClientID) (t₁ t₂ : TxID ClientID) : Prop :=
  SO t₁ t₂ ∨ WR kvs t₁ t₂

/-- The set of visible transactions `visTx(K, u)`: all writers of versions pointed to by `u`. -/
def visTx (kvs : AbsKVS Key Val ClientID) (u : View Key) : Set (TxID ClientID) :=
  { t | ∃ k i, ∃ hi : i < (kvs k).length, i ∈ u k ∧ ((kvs k)[i]).writer = t }

/-- The set of read-only transactions `rdonly(K)`: transactions that have written no version
in `kvs`. -/
def rdonly (kvs : AbsKVS Key Val ClientID) : Set (TxID ClientID) :=
  { t | ∀ k, ∀ v ∈ kvs k, v.writer ≠ t }

/-- The TCCv commit condition `canCommit_TCCv(K, u, F)` (Equation `eq:closedness`):
following `(SO ∪ WR_K)⁻¹` transitively backwards from any visible transaction only reaches
visible or read-only transactions. -/
def canCommitTCCv (kvs : AbsKVS Key Val ClientID) (u : View Key)
    (_fp : Fingerprint Key Val) : Prop :=
  ∀ t₁ t₂, t₂ ∈ visTx kvs u → Relation.TransGen (causalStep kvs) t₁ t₂ →
    t₁ ∈ visTx kvs u ∨ t₁ ∈ rdonly kvs

/-- Index `i` is the greatest index in `u k` and lies within `(kvs k).length`. -/
def IsLatestInView (kvs : AbsKVS Key Val ClientID) (u : View Key) (k : Key) (i : ℕ) : Prop :=
  i ∈ u k ∧ i < (kvs k).length ∧ ∀ j ∈ u k, j ≤ i

/-- Uniqueness of the latest index in `u k`. -/
theorem isLatestInView_unique {kvs : AbsKVS Key Val ClientID} {u : View Key} {k : Key}
    {i₁ i₂ : ℕ} (h₁ : IsLatestInView kvs u k i₁) (h₂ : IsLatestInView kvs u k i₂) :
    i₁ = i₂ :=
  Nat.le_antisymm (h₂.2.2 i₁ h₁.1) (h₁.2.2 i₂ h₂.1)

/-- View well-formedness `wf(K, u)`: every view index points to an existing version, every key's
view contains the initial version `0`, and `u` is atomic (if any version written by `t` is in `u`,
then every version written by `t` across all keys is in `u`). -/
def viewWf (kvs : AbsKVS Key Val ClientID) (u : View Key) : Prop :=
  (∀ k i, i ∈ u k → i < (kvs k).length) ∧
  (∀ k, 0 ∈ u k) ∧
  (∀ t ∈ visTx kvs u, ∀ k i (hi : i < (kvs k).length), ((kvs k)[i]).writer = t → i ∈ u k)

/-- Last-write-wins `LWW(K, u, F)`: every read operation `(k, R) ↦ v` in `fp` observes the value of
the latest version in `u k`. -/
def LWW (kvs : AbsKVS Key Val ClientID) (u : View Key) (fp : Fingerprint Key Val) : Prop :=
  ∀ k v, fp (k, .r) = some v →
    ∃ i, ∃ hi : i < (kvs k).length, IsLatestInView kvs u k i ∧ ((kvs k)[i]).val = v

/-- Read-your-writes `RYW(cl, K, K', u')`: client `cl`'s post-commit view `u'` observes all
versions written by `cl` in `kvs'` (including any newly appended versions). -/
def RYW (cl : ClientID) (_kvs kvs' : AbsKVS Key Val ClientID) (u' : View Key) : Prop :=
  ∀ k i (hi : i < (kvs' k).length) sn, ((kvs' k)[i]).writer = .tn sn cl → i ∈ u' k

/-- Freshness of transaction identifiers `t ∈ nextTxids(K, cl)`: `t = tn sn cl` where `sn` is
strictly larger than every sequence number of `cl` occurring as a writer or reader in `kvs`. -/
def nextTxids (kvs : AbsKVS Key Val ClientID) (cl : ClientID) : Set (TxID ClientID) :=
  { t | ∃ sn, t = .tn sn cl ∧
    ∀ k, ∀ v ∈ kvs k,
      (∀ sn', v.writer = .tn sn' cl → sn' < sn) ∧
      (∀ sn', TxID.tn sn' cl ∈ v.readers → sn' < sn) }

/-- Relational specification of `kvs' = UpdateKV(kvs, t, u, fp)`:
for each key `k`, reads add `t` to the reader set of the latest version in `u k` (preserving
lengths and values/writers), and writes append a new version `⟨v, t, ∅⟩` to the end of `kvs k`. -/
def IsUpdateKV (kvs : AbsKVS Key Val ClientID) (t : TxID ClientID) (u : View Key)
    (fp : Fingerprint Key Val) (kvs' : AbsKVS Key Val ClientID) : Prop :=
  ∀ k, ∃ base : List (AbsVersion Val ClientID),
    (match fp (k, .r) with
    | none => base = kvs k
    | some _ =>
      base.length = (kvs k).length ∧
      ∀ i (hi : i < (kvs k).length) (hi' : i < base.length),
        (base[i]).val = ((kvs k)[i]).val ∧
        (base[i]).writer = ((kvs k)[i]).writer ∧
        ∀ t', t' ∈ (base[i]).readers ↔
          t' ∈ ((kvs k)[i]).readers ∨ (t' = t ∧ IsLatestInView kvs u k i)) ∧
    (match fp (k, .w) with
    | none => kvs' k = base
    | some v => kvs' k = base ++ [⟨v, t, ∅⟩])

/-- Noncomputable functional `UpdateKV` satisfying `IsUpdateKV`. -/
noncomputable def updateKV (kvs : AbsKVS Key Val ClientID) (t : TxID ClientID) (u : View Key)
    (fp : Fingerprint Key Val) : AbsKVS Key Val ClientID := by
  classical
  exact fun k =>
    let base : List (AbsVersion Val ClientID) :=
      match fp (k, .r) with
      | none => kvs k
      | some _ =>
        (kvs k).mapIdx fun i ver =>
          if IsLatestInView kvs u k i then
            { ver with readers := insert t ver.readers }
          else ver
    match fp (k, .w) with
    | none => base
    | some v => base ++ [⟨v, t, ∅⟩]

/-- `IsUpdateKV` determines `kvs'` uniquely and coincides with `updateKV`. -/
theorem isUpdateKV_iff_eq {kvs kvs' : AbsKVS Key Val ClientID} {t : TxID ClientID}
    {u : View Key} {fp : Fingerprint Key Val} :
    IsUpdateKV kvs t u fp kvs' ↔ kvs' = updateKV kvs t u fp := by
  classical
  constructor
  · intro h
    funext k
    obtain ⟨base, hbase, hwrite⟩ := h k
    have hbase_eq : base =
        match fp (k, .r) with
        | none => kvs k
        | some _ =>
          (kvs k).mapIdx fun i ver =>
            if IsLatestInView kvs u k i then
              { ver with readers := insert t ver.readers }
            else ver := by
      cases hfr : fp (k, .r) with
      | none => simpa [hfr] using hbase
      | some _ =>
        simp only [hfr] at hbase
        obtain ⟨hlen, hget⟩ := hbase
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi₁ hi₂
          have hi₀ : i < (kvs k).length := hlen ▸ hi₁
          obtain ⟨hval, hwr, hrds⟩ := hget i hi₀ hi₁
          simp only [List.getElem_mapIdx]
          split_ifs with hlat
          · refine AbsVersion.ext hval hwr ?_
            ext t'
            simp [hrds t', hlat, or_comm]
          · refine AbsVersion.ext hval hwr ?_
            ext t'
            simp [hrds t', hlat]
    cases hfw : fp (k, .w) with
    | none =>
      simp only [hfw] at hwrite
      simpa [updateKV, hfw, hbase_eq] using hwrite
    | some v =>
      simp only [hfw] at hwrite
      simpa [updateKV, hfw, hbase_eq] using hwrite
  · rintro rfl k
    refine ⟨match fp (k, .r) with
      | none => kvs k
      | some _ =>
        (kvs k).mapIdx fun i ver =>
          if IsLatestInView kvs u k i then
            { ver with readers := insert t ver.readers }
          else ver, ?_, ?_⟩
    · cases fp (k, .r) with
      | none => rfl
      | some _ =>
        refine ⟨by simp, fun i hi hi' => ?_⟩
        simp only [List.getElem_mapIdx]
        split_ifs with hlat
        · exact ⟨rfl, rfl, fun t' => by simp [hlat, or_comm]⟩
        · exact ⟨rfl, rfl, fun t' => by simp [hlat]⟩
    · cases hfw : fp (k, .w) with
      | none => simp [updateKV, hfw]
      | some v => simp [updateKV, hfw]

/-- Events of the abstract transaction model `I_TCCv` (Section 2.3). -/
inductive AbsEvent (Key : Type uK) (Val : Type uV) (ClientID : Type uC) :
    Type (max uK uV uC) where
  /-- Idling transition. -/
  | skip : AbsEvent Key Val ClientID
  /-- Atomic transaction commit `commit(cl, sn, u, F)`. -/
  | commit (cl : ClientID) (sn : ℕ) (u : View Key) (fp : Fingerprint Key Val) :
      AbsEvent Key Val ClientID
  /-- Monotonic client view extension `xview(cl, u)`. -/
  | xview (cl : ClientID) (u : View Key) : AbsEvent Key Val ClientID

/-- Initial abstract configuration for initial key values `initVal : Key → Val`:
each key holds a single initial version written by `t0` with empty reader set, and every client
sees version `0` of every key. -/
def absInitConfig (initVal : Key → Val) : AbsConfig Key Val ClientID where
  kvs := fun k => [⟨initVal k, .t0, ∅⟩]
  views := fun _ _ => {0}

/-- Initial KVS of `absInitConfig`. -/
@[simp]
theorem absInitConfig_kvs (initVal : Key → Val) (k : Key) :
    (absInitConfig (ClientID := ClientID) initVal).kvs k = [⟨initVal k, .t0, ∅⟩] := by
  rfl

/-- Initial client view of `absInitConfig`. -/
@[simp]
theorem absInitConfig_views (initVal : Key → Val) (cl : ClientID) (k : Key) :
    (absInitConfig (ClientID := ClientID) initVal).views cl k = {0} := by
  rfl

/-- Client view update relation `views' = views[cl ↦ u']`, avoiding unnecessary `[DecidableEq]`
assumptions on `ClientID`. -/
def IsViewUpdate (views views' : Views Key ClientID) (cl : ClientID) (u' : View Key) : Prop :=
  views' cl = u' ∧ ∀ cl', cl' ≠ cl → views' cl' = views cl'

/-- Transition relation of the TCCv abstract transaction model `I_TCCv` (Section 2.3). -/
def absTCCvTr (s : AbsConfig Key Val ClientID) (e : AbsEvent Key Val ClientID)
    (s' : AbsConfig Key Val ClientID) : Prop :=
  match e with
  | .skip => s' = s
  | .commit cl sn u fp =>
    ∃ u',
      viewLe (s.views cl) u ∧
      canCommitTCCv s.kvs u fp ∧
      viewLe u u' ∧
      RYW cl s.kvs s'.kvs u' ∧
      LWW s.kvs u fp ∧
      viewWf s.kvs u ∧
      viewWf s'.kvs u' ∧
      TxID.tn sn cl ∈ nextTxids s.kvs cl ∧
      IsUpdateKV s.kvs (.tn sn cl) u fp s'.kvs ∧
      IsViewUpdate s.views s'.views cl u'
  | .xview cl u =>
    viewLe (s.views cl) u ∧
    viewWf s.kvs u ∧
    s'.kvs = s.kvs ∧
    IsViewUpdate s.views s'.views cl u

/-- The TCCv abstract transaction model `I_TCCv` as a `TransitionSystem`. -/
def absTCCv (initVal : Key → Val) :
    TransitionSystem (AbsConfig Key Val ClientID) (AbsEvent Key Val ClientID) where
  lts := ⟨absTCCvTr⟩
  init := {absInitConfig initVal}
  init_nonempty := ⟨absInitConfig initVal, Set.mem_singleton _⟩
  skip := .skip
  tr_skip := fun _ => rfl

/-- Initial state set of `absTCCv`. -/
@[simp]
theorem absTCCv_init (initVal : Key → Val) :
    (absTCCv (ClientID := ClientID) initVal).init = {absInitConfig initVal} := by
  rfl

/-- Transition relation of `absTCCv`. -/
@[simp]
theorem absTCCv_tr (initVal : Key → Val) (s s' : AbsConfig Key Val ClientID)
    (e : AbsEvent Key Val ClientID) :
    (absTCCv initVal).lts.Tr s e s' ↔ absTCCvTr s e s' := by
  rfl

/-- Characterization of `absTCCv` skip transitions. -/
theorem absTCCvTr_skip_iff {s s' : AbsConfig Key Val ClientID} :
    absTCCvTr s .skip s' ↔ s' = s :=
  Iff.rfl

/-- Characterization of `absTCCv` view-extension transitions. -/
theorem absTCCvTr_xview_iff {s s' : AbsConfig Key Val ClientID} {cl : ClientID} {u : View Key} :
    absTCCvTr s (.xview cl u) s' ↔
      viewLe (s.views cl) u ∧
      viewWf s.kvs u ∧
      s'.kvs = s.kvs ∧
      IsViewUpdate s.views s'.views cl u :=
  Iff.rfl

/-- Characterization of `absTCCv` commit transitions. -/
theorem absTCCvTr_commit_iff {s s' : AbsConfig Key Val ClientID} {cl : ClientID} {sn : ℕ}
    {u : View Key} {fp : Fingerprint Key Val} :
    absTCCvTr s (.commit cl sn u fp) s' ↔
      ∃ u',
        viewLe (s.views cl) u ∧
        canCommitTCCv s.kvs u fp ∧
        viewLe u u' ∧
        RYW cl s.kvs s'.kvs u' ∧
        LWW s.kvs u fp ∧
        viewWf s.kvs u ∧
        viewWf s'.kvs u' ∧
        TxID.tn sn cl ∈ nextTxids s.kvs cl ∧
        IsUpdateKV s.kvs (.tn sn cl) u fp s'.kvs ∧
        IsViewUpdate s.views s'.views cl u' :=
  Iff.rfl

/-- Pure write-only fingerprint derived from a key-value map `kv`. -/
def writeFingerprint (kv : Key → Option Val) : Fingerprint Key Val
  | (k, .w) => kv k
  | (_, .r) => none

/-- Pure read-only fingerprint derived from a key-value map `kv`. -/
def readFingerprint (kv : Key → Option Val) : Fingerprint Key Val
  | (k, .r) => kv k
  | (_, .w) => none

/-- Evaluation of `writeFingerprint` on reads. -/
@[simp]
theorem writeFingerprint_read (kv : Key → Option Val) (k : Key) :
    writeFingerprint kv (k, .r) = none := by
  rfl

/-- Evaluation of `writeFingerprint` on writes. -/
@[simp]
theorem writeFingerprint_write (kv : Key → Option Val) (k : Key) :
    writeFingerprint kv (k, .w) = kv k := by
  rfl

/-- Evaluation of `readFingerprint` on reads. -/
@[simp]
theorem readFingerprint_read (kv : Key → Option Val) (k : Key) :
    readFingerprint kv (k, .r) = kv k := by
  rfl

/-- Evaluation of `readFingerprint` on writes. -/
@[simp]
theorem readFingerprint_write (kv : Key → Option Val) (k : Key) :
    readFingerprint kv (k, .w) = none := by
  rfl

/-- Characterization of `IsUpdateKV` for a write-only fingerprint. -/
theorem isUpdateKV_writeFingerprint_iff {kvs kvs' : AbsKVS Key Val ClientID}
    {t : TxID ClientID} {u : View Key} {kv : Key → Option Val} :
    IsUpdateKV kvs t u (writeFingerprint kv) kvs' ↔
      ∀ k, kvs' k = match kv k with
        | none => kvs k
        | some v => kvs k ++ [⟨v, t, ∅⟩] := by
  constructor
  · intro h k
    obtain ⟨base, hbase, hwrite⟩ := h k
    simp only [writeFingerprint_read, writeFingerprint_write] at hbase hwrite
    rw [hbase] at hwrite
    cases hkv : kv k <;> simpa [hkv] using hwrite
  · intro h k
    refine ⟨kvs k, rfl, ?_⟩
    simp only [writeFingerprint_write]
    cases hkv : kv k <;> simpa [hkv] using h k

/-- Characterization of `IsUpdateKV` for a read-only fingerprint. -/
theorem isUpdateKV_readFingerprint_iff {kvs kvs' : AbsKVS Key Val ClientID}
    {t : TxID ClientID} {u : View Key} {kv : Key → Option Val} :
    IsUpdateKV kvs t u (readFingerprint kv) kvs' ↔
      ∀ k, match kv k with
        | none => kvs' k = kvs k
        | some _ =>
          (kvs' k).length = (kvs k).length ∧
          ∀ i (hi : i < (kvs k).length) (hi' : i < (kvs' k).length),
            ((kvs' k)[i]).val = ((kvs k)[i]).val ∧
            ((kvs' k)[i]).writer = ((kvs k)[i]).writer ∧
            ∀ t', t' ∈ ((kvs' k)[i]).readers ↔
              t' ∈ ((kvs k)[i]).readers ∨ (t' = t ∧ IsLatestInView kvs u k i) := by
  constructor
  · intro h k
    obtain ⟨base, hbase, hwrite⟩ := h k
    simp only [readFingerprint_read, readFingerprint_write] at hbase hwrite
    rw [hwrite]
    exact hbase
  · intro h k
    refine ⟨kvs' k, ?_, rfl⟩
    simp only [readFingerprint_read]
    cases hkv : kv k <;> simpa [hkv] using h k

/-- Any write-only fingerprint vacuously satisfies `LWW`. -/
theorem lww_writeFingerprint (kvs : AbsKVS Key Val ClientID) (u : View Key)
    (kv : Key → Option Val) : LWW kvs u (writeFingerprint kv) :=
  fun _ _ h => by cases h

/-- Characterization of `viewLe` on arbitrary views. -/
theorem viewLe_iff {u₁ u₂ : View Key} : viewLe u₁ u₂ ↔ ∀ k i, i ∈ u₁ k → i ∈ u₂ k :=
  Iff.rfl

/-- Characterization of `visTx` membership. -/
theorem mem_visTx_iff {kvs : AbsKVS Key Val ClientID} {u : View Key} {t : TxID ClientID} :
    t ∈ visTx kvs u ↔ ∃ k i, ∃ hi : i < (kvs k).length, i ∈ u k ∧ ((kvs k)[i]).writer = t :=
  Iff.rfl

/-- Characterization of `rdonly` membership. -/
theorem mem_rdonly_iff {kvs : AbsKVS Key Val ClientID} {t : TxID ClientID} :
    t ∈ rdonly kvs ↔ ∀ k, ∀ v ∈ kvs k, v.writer ≠ t :=
  Iff.rfl

/-- Characterization of `WR`. -/
theorem wr_iff {kvs : AbsKVS Key Val ClientID} {t₁ t₂ : TxID ClientID} :
    WR kvs t₁ t₂ ↔ ∃ k, ∃ v ∈ kvs k, v.writer = t₁ ∧ t₂ ∈ v.readers :=
  Iff.rfl

/-- Characterization of `SO`. -/
theorem so_iff {t₁ t₂ : TxID ClientID} :
    SO t₁ t₂ ↔ ∃ cl sn₁ sn₂, t₁ = .tn sn₁ cl ∧ t₂ = .tn sn₂ cl ∧ sn₁ < sn₂ :=
  Iff.rfl

/-- Characterization of `causalStep`. -/
theorem causalStep_iff {kvs : AbsKVS Key Val ClientID} {t₁ t₂ : TxID ClientID} :
    causalStep kvs t₁ t₂ ↔ SO t₁ t₂ ∨ WR kvs t₁ t₂ :=
  Iff.rfl

/-- Characterization of `canCommitTCCv`. -/
theorem canCommitTCCv_iff {kvs : AbsKVS Key Val ClientID} {u : View Key}
    {fp : Fingerprint Key Val} :
    canCommitTCCv kvs u fp ↔
      ∀ t₁ t₂, t₂ ∈ visTx kvs u → Relation.TransGen (causalStep kvs) t₁ t₂ →
        t₁ ∈ visTx kvs u ∨ t₁ ∈ rdonly kvs :=
  Iff.rfl

/-- Characterization of `viewWf`. -/
theorem viewWf_iff {kvs : AbsKVS Key Val ClientID} {u : View Key} :
    viewWf kvs u ↔
      (∀ k i, i ∈ u k → i < (kvs k).length) ∧
      (∀ k, 0 ∈ u k) ∧
      (∀ t ∈ visTx kvs u, ∀ k i (hi : i < (kvs k).length), ((kvs k)[i]).writer = t → i ∈ u k) :=
  Iff.rfl

/-- Characterization of `RYW`. -/
theorem ryw_iff {cl : ClientID} {kvs kvs' : AbsKVS Key Val ClientID} {u' : View Key} :
    RYW cl kvs kvs' u' ↔
      ∀ k i (hi : i < (kvs' k).length) sn, ((kvs' k)[i]).writer = .tn sn cl → i ∈ u' k :=
  Iff.rfl

/-- Characterization of `LWW`. -/
theorem lww_iff {kvs : AbsKVS Key Val ClientID} {u : View Key} {fp : Fingerprint Key Val} :
    LWW kvs u fp ↔
      ∀ k v, fp (k, .r) = some v →
        ∃ i, ∃ hi : i < (kvs k).length, IsLatestInView kvs u k i ∧ ((kvs k)[i]).val = v :=
  Iff.rfl

/-- Characterization of `IsLatestInView`. -/
theorem isLatestInView_iff {kvs : AbsKVS Key Val ClientID} {u : View Key} {k : Key} {i : ℕ} :
    IsLatestInView kvs u k i ↔ i ∈ u k ∧ i < (kvs k).length ∧ ∀ j ∈ u k, j ≤ i :=
  Iff.rfl

/-- Characterization of `nextTxids`. -/
theorem mem_nextTxids_iff {kvs : AbsKVS Key Val ClientID} {cl : ClientID} {t : TxID ClientID} :
    t ∈ nextTxids kvs cl ↔
      ∃ sn, t = .tn sn cl ∧
        ∀ k, ∀ v ∈ kvs k,
          (∀ sn', v.writer = .tn sn' cl → sn' < sn) ∧
          (∀ sn', TxID.tn sn' cl ∈ v.readers → sn' < sn) :=
  Iff.rfl

/-- Characterization of `IsViewUpdate`. -/
theorem isViewUpdate_iff {views views' : Views Key ClientID} {cl : ClientID} {u' : View Key} :
    IsViewUpdate views views' cl u' ↔
      views' cl = u' ∧ ∀ cl', cl' ≠ cl → views' cl' = views cl' :=
  Iff.rfl

end Relations

end Papers.arxiv_2411_07049
