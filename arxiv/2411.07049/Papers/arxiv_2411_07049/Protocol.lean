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

public import Papers.arxiv_2411_07049.AbstractModel
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Pairwise
import Mathlib.Order.Lattice.Nat

/-!
# Eiger-PORT+ Protocol Model, Restricted Model, and Refinement Mapping

Formalization of Sections 4.1, 4.3, 4.4 (restricted model `EPP_hat`), and Appendix A of
Ghasemirad et al., "Pushing the Limit: Verified Performance-Optimal Causally-Consistent Database
Transactions" (`arXiv:2411.07049`).

## Main definitions

* `TxnState`, `VerState`, `ClientConf`, `ServerConf`, `GlobalConf`: Client, server, and global
  configurations of Eiger-PORT+ (Figure 4, `fig:ep+-configs`).
* `UniqueTS`, `txUniqueTS`, `uniqueTSOf`, `insertByUT`, `extendCtsOrder`: Lexicographically
  ordered unique commit timestamps `(cts, cl)` and sorted insertion into `ctsOrder`.
* `extractVersion`, `kvsOf`, `getView`, `viewsOf`, `refMapEPP`, `eventMapEPP`: Refinement
  mappings `r_EPP` and `π_EPP` reconstructing abstract KVS states, client views, and events
  (Section 4.3, `ssec:epp-refinement-mapping`).
* `EPPEvent`, `eppTr`, `epp`: The Eiger-PORT+ protocol LTS `EPP` (Section 4.1, Figure 5,
  Appendix A).
* `eppOrderedTr`, `eppOrdered`: The restricted protocol LTS `EPP_hat` prohibiting inverted
  commits (Section 4.4, `ssec:epp-correctness`).

## Main results

* `insertByUT_eq_append_of_gt`: Sorted insertion appends at the end when the new unique commit
  timestamp exceeds all existing entries.
* `pairwise_insertByUT`: Sorted insertion preserves strict `Pairwise` ordering.
* `insertByUT_comm`: Sorted insertions of two transactions with distinct unique commit timestamps
  commute.
-/

public section

namespace Papers.arxiv_2411_07049

open Cslib

universe uK uV uC

/-- Client transaction control state `txn_state` (Figure 4, `fig:ep+-configs`). -/
inductive TxnState (Key : Type uK) (Val : Type uV) : Type (max uK uV) where
  /-- Client is idle between transactions. -/
  | idle : TxnState Key Val
  /-- Read-only transaction in progress with initial client clock `clk`, target key set `keys`,
  and partially accumulated read map `kvMap`. -/
  | rtxnInProg (clk : ℕ) (keys : Finset Key) (kvMap : Key → Option Val) : TxnState Key Val
  /-- Write-only transaction in prepare phase with target write map `kvMap`. -/
  | wtxnPrep (kvMap : Key → Option Val) : TxnState Key Val
  /-- Write-only transaction in commit phase with commit timestamp `cts` and write map `kvMap`. -/
  | wtxnCommit (cts : ℕ) (kvMap : Key → Option Val) : TxnState Key Val

/-- Server-side version state `ver_state` for a transaction ID (Figure 4, `fig:ep+-configs`). -/
inductive VerState (Val : Type uV) (ClientID : Type uC) : Type (max uV uC) where
  /-- No version or read registered yet for this transaction. -/
  | noVer : VerState Val ClientID
  /-- Read transaction registered on this server. -/
  | reg : VerState Val ClientID
  /-- Prepared write version with pending timestamp `pendTs`, prepared timestamp `prepTs`, and
  value `val`. -/
  | prep (pendTs prepTs : ℕ) (val : Val) : VerState Val ClientID
  /-- Committed write version with commit timestamp `cts`, commit-time server `lstTs`, commit-time
  server clock `clkTs`, value `val`, and readermap recording `(lst, svr_clock)` per reader. -/
  | commit (cts lstTs clkTs : ℕ) (val : Val)
      (readerMap : TxID ClientID → Option (ℕ × ℕ)) : VerState Val ClientID

/-- Client local configuration `cl_conf` (Figure 4, `fig:ep+-configs`). -/
@[ext]
structure ClientConf (Key : Type uK) (Val : Type uV) : Type (max uK uV) where
  /-- Current transaction control state. -/
  clState : TxnState Key Val
  /-- Next/current transaction sequence number (`cl_sn`). -/
  clSn : ℕ
  /-- Client's Lamport clock (`cl_clock`). -/
  clClock : ℕ
  /-- Client's global safe time (`gst`). -/
  gst : ℕ
  /-- Client's map of latest known server local safe times (`lst_map`). -/
  lstMap : Key → ℕ

/-- Server local configuration `svr_conf` (Figure 4, `fig:ep+-configs`). -/
@[ext]
structure ServerConf (Val : Type uV) (ClientID : Type uC) : Type (max uV uC) where
  /-- Version state indexed by transaction ID (`svr_state`). -/
  svrState : TxID ClientID → VerState Val ClientID
  /-- Server's Lamport clock (`svr_clock`). -/
  svrClock : ℕ
  /-- Server's local safe time (`lst`). -/
  lst : ℕ

/-- Global configuration `global_conf` of Eiger-PORT+, combining client configurations, server
configurations, and the three history variables `rtxnRts`, `wtxnCts`, and `ctsOrder`
(Figure 4, `fig:ep+-configs`). -/
@[ext]
structure GlobalConf (Key : Type uK) (Val : Type uV) (ClientID : Type uC) :
    Type (max uK uV uC) where
  /-- Per-client local configurations (`cls`). -/
  cls : ClientID → ClientConf Key Val
  /-- Per-server (per-key) local configurations (`svrs`). -/
  svrs : Key → ServerConf Val ClientID
  /-- History variable mapping committed read-only transaction IDs to their read timestamps
  (`rtxn_rts`). -/
  rtxnRts : TxID ClientID → Option ℕ
  /-- History variable mapping client-committed write-only transaction IDs (and `t0`) to their
  commit timestamps (`wtxn_cts`). -/
  wtxnCts : TxID ClientID → Option ℕ
  /-- History variable mapping each key to its list of client-committed write transactions ordered
  by unique commit timestamp (`cts_order`). -/
  ctsOrder : Key → List (TxID ClientID)

section Helpers

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Predicate testing whether transaction `t` was issued by client `cl`. -/
def isWriter (cl : ClientID) : TxID ClientID → Prop
  | .t0 => False
  | .tn _ cl' => cl' = cl

/-- `isWriter` on `t0` is false. -/
@[simp]
theorem isWriter_t0 (cl : ClientID) : ¬ isWriter cl .t0 := by
  intro h; exact h

/-- `isWriter` on `tn sn cl'` reduces to client equality. -/
@[simp]
theorem isWriter_tn (cl cl' : ClientID) (sn : ℕ) : isWriter cl (.tn sn cl') ↔ cl' = cl := by
  rfl

/-- Predicate testing whether a `VerState` is in the `prep` state. -/
def VerState.isPrepared : VerState Val ClientID → Prop
  | .prep _ _ _ => True
  | _ => False

/-- Predicate testing whether a `VerState` is in the `commit` state. -/
def VerState.isCommitted : VerState Val ClientID → Prop
  | .commit _ _ _ _ _ => True
  | _ => False

/-- Extract the prepared timestamp if the version state is `prep`. -/
def VerState.prepTs? : VerState Val ClientID → Option ℕ
  | .prep _ p _ => some p
  | _ => none

/-- Extract the commit timestamp if the version state is `commit`. -/
def VerState.commitTs? : VerState Val ClientID → Option ℕ
  | .commit c _ _ _ _ => some c
  | _ => none

/-- Predicate `IsFnUpdate f f' k v` asserting `f'` agrees with `f` everywhere except at `k`, where
it takes value `v`. -/
structure IsFnUpdate {α β : Type*} (f f' : α → β) (k : α) (v : β) : Prop where
  /-- Value at the updated point `k`. -/
  at_key : f' k = v
  /-- Preservation away from `k`. -/
  of_ne : ∀ k', k' ≠ k → f' k' = f k'

/-- Uniqueness of relational function updates. -/
theorem isFnUpdate_unique {α β : Type*} {f f₁ f₂ : α → β} {k : α} {v : β}
    (h₁ : IsFnUpdate f f₁ k v) (h₂ : IsFnUpdate f f₂ k v) : f₁ = f₂ := by
  classical
  funext x
  by_cases hx : x = k
  · subst hx; rw [h₁.1, h₂.1]
  · rw [h₁.2 x hx, h₂.2 x hx]

/-- `Function.update` satisfies `IsFnUpdate`. -/
theorem isFnUpdate_update {α β : Type*} [DecidableEq α] (f : α → β) (k : α) (v : β) :
    IsFnUpdate f (Function.update f k v) k v :=
  ⟨Function.update_self k v f, fun _ hne => Function.update_of_ne hne v f⟩

/-- Unique commit timestamp type `WithBot (ℕ ×ₗ ClientID)`: `⊥` represents the initial transaction
`t0` and `↑(toLex (cts, cl))` represents a client commit `(cts, cl)` under lexicographic order
(Section 3.1 & Section 4.4). -/
abbrev UniqueTS (ClientID : Type uC) : Type uC :=
  WithBot (ℕ ×ₗ ClientID)

/-- Unique commit timestamp of transaction `t` with scalar commit timestamp `cts`. -/
def txUniqueTS (t : TxID ClientID) (cts : ℕ) : UniqueTS ClientID :=
  match t with
  | .t0 => ⊥
  | .tn _ cl => ↑(toLex (cts, cl))

/-- Unique commit timestamp of `t` read from `wtxnCts`. -/
def uniqueTSOf (wcts : TxID ClientID → Option ℕ) (t : TxID ClientID) : UniqueTS ClientID :=
  match t with
  | .t0 => ⊥
  | .tn _ cl =>
    match wcts t with
    | some cts => ↑(toLex (cts, cl))
    | none => ⊥

/-- `txUniqueTS` at `t0` is `⊥`. -/
@[simp]
theorem txUniqueTS_t0 (cts : ℕ) : txUniqueTS (ClientID := ClientID) .t0 cts = ⊥ := by
  rfl

/-- `txUniqueTS` at `tn sn cl` is `↑(toLex (cts, cl))`. -/
@[simp]
theorem txUniqueTS_tn (sn : ℕ) (cl : ClientID) (cts : ℕ) :
    txUniqueTS (.tn sn cl) cts = ↑(toLex (cts, cl)) := by
  rfl

/-- `uniqueTSOf` at `t0` is `⊥`. -/
@[simp]
theorem uniqueTSOf_t0 (wcts : TxID ClientID → Option ℕ) : uniqueTSOf wcts .t0 = ⊥ := by
  rfl

/-- `uniqueTSOf` at `tn sn cl` when `wcts (.tn sn cl) = some cts`. -/
theorem uniqueTSOf_tn_of_some {wcts : TxID ClientID → Option ℕ} {sn cts : ℕ} {cl : ClientID}
    (h : wcts (.tn sn cl) = some cts) :
    uniqueTSOf wcts (.tn sn cl) = txUniqueTS (.tn sn cl) cts := by
  simp [uniqueTSOf, txUniqueTS, h]

/-- `uniqueTSOf` at `tn sn cl` when `wcts (.tn sn cl) = none`. -/
theorem uniqueTSOf_tn_of_none {wcts : TxID ClientID → Option ℕ} {sn : ℕ} {cl : ClientID}
    (h : wcts (.tn sn cl) = none) :
    uniqueTSOf wcts (.tn sn cl) = ⊥ := by
  simp [uniqueTSOf, h]

/-- `txUniqueTS` is strictly greater than `⊥` for every client transaction. -/
theorem bot_lt_txUniqueTS_tn [LinearOrder ClientID] (sn cts : ℕ) (cl : ClientID) :
    (⊥ : UniqueTS ClientID) < txUniqueTS (.tn sn cl) cts :=
  WithBot.bot_lt_coe _

/-- Lexicographic comparison of two client unique commit timestamps. -/
theorem txUniqueTS_lt_iff [LinearOrder ClientID] {sn₁ sn₂ c₁ c₂ : ℕ} {cl₁ cl₂ : ClientID} :
    txUniqueTS (.tn sn₁ cl₁) c₁ < txUniqueTS (.tn sn₂ cl₂) c₂ ↔
      c₁ < c₂ ∨ (c₁ = c₂ ∧ cl₁ < cl₂) := by
  simp [txUniqueTS, WithBot.coe_lt_coe, Prod.Lex.lt_iff]

/-- Equality of client unique commit timestamps implies equal scalar timestamps and clients. -/
theorem txUniqueTS_tn_inj {sn₁ sn₂ c₁ c₂ : ℕ} {cl₁ cl₂ : ClientID}
    (h : txUniqueTS (.tn sn₁ cl₁) c₁ = txUniqueTS (.tn sn₂ cl₂) c₂) :
    c₁ = c₂ ∧ cl₁ = cl₂ := by
  have hpair : toLex (c₁, cl₁) = toLex (c₂, cl₂) := WithBot.coe_injective h
  exact ⟨congrArg (fun p => (ofLex p).1) hpair, congrArg (fun p => (ofLex p).2) hpair⟩

/-- Lexicographic `≤` implies scalar `≤` for client unique commit timestamps. -/
theorem scalar_le_of_txUniqueTS_le [LinearOrder ClientID] {sn₁ sn₂ c₁ c₂ : ℕ}
    {cl₁ cl₂ : ClientID} (h : txUniqueTS (.tn sn₁ cl₁) c₁ ≤ txUniqueTS (.tn sn₂ cl₂) c₂) :
    c₁ ≤ c₂ := by
  rcases eq_or_lt_of_le h with heq | hlt
  · have : toLex (c₁, cl₁) = toLex (c₂, cl₂) := WithBot.coe_injective heq
    have hc : c₁ = c₂ := congrArg (fun p => (ofLex p).1) this
    exact hc.le
  · rcases txUniqueTS_lt_iff.mp hlt with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- Insert transaction `t` into a transaction list sorted by `uniqueTSOf wcts`. -/
def insertByUT [LinearOrder ClientID] (wcts : TxID ClientID → Option ℕ)
    (t : TxID ClientID) : List (TxID ClientID) → List (TxID ClientID)
  | [] => [t]
  | x :: xs =>
    if uniqueTSOf wcts t ≤ uniqueTSOf wcts x then t :: x :: xs
    else x :: insertByUT wcts t xs

/-- Membership in `insertByUT`. -/
theorem mem_insertByUT [LinearOrder ClientID] {wcts : TxID ClientID → Option ℕ}
    {t a : TxID ClientID} {l : List (TxID ClientID)} :
    a ∈ insertByUT wcts t l ↔ a = t ∨ a ∈ l := by
  induction l with
  | nil => simp [insertByUT]
  | cons x xs ih =>
    simp only [insertByUT]
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]
      tauto

/-- Length of `insertByUT`. -/
theorem length_insertByUT [LinearOrder ClientID] (wcts : TxID ClientID → Option ℕ)
    (t : TxID ClientID) (l : List (TxID ClientID)) :
    (insertByUT wcts t l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertByUT]
    split_ifs <;> simp [ih]

/-- When `t` has a strictly larger unique commit timestamp than every element of `l`,
`insertByUT wcts t l` appends `t` at the end of `l`. -/
theorem insertByUT_eq_append_of_gt [LinearOrder ClientID] {wcts : TxID ClientID → Option ℕ}
    {t : TxID ClientID} {l : List (TxID ClientID)}
    (hgt : ∀ x ∈ l, uniqueTSOf wcts x < uniqueTSOf wcts t) :
    insertByUT wcts t l = l ++ [t] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : ¬ uniqueTSOf wcts t ≤ uniqueTSOf wcts x :=
      not_le_of_gt (hgt x (List.mem_cons_self))
    simp only [insertByUT, hx, ↓reduceIte, List.cons_append]
    congr 1
    exact ih fun y hy => hgt y (List.mem_cons_of_mem x hy)

/-- `insertByUT` preserves strict `Pairwise` ordering when `t`'s unique commit timestamp is distinct
from those of all elements of `l`. -/
theorem pairwise_insertByUT [LinearOrder ClientID] {wcts : TxID ClientID → Option ℕ}
    {t : TxID ClientID} {l : List (TxID ClientID)}
    (hpw : l.Pairwise (fun a b => uniqueTSOf wcts a < uniqueTSOf wcts b))
    (hne : ∀ x ∈ l, uniqueTSOf wcts x ≠ uniqueTSOf wcts t) :
    (insertByUT wcts t l).Pairwise (fun a b => uniqueTSOf wcts a < uniqueTSOf wcts b) := by
  induction l with
  | nil => simp [insertByUT]
  | cons x xs ih =>
    simp only [insertByUT]
    rw [List.pairwise_cons] at hpw
    split_ifs with hle
    · have hlt : uniqueTSOf wcts t < uniqueTSOf wcts x :=
        lt_of_le_of_ne hle (hne x List.mem_cons_self).symm
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hpw⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · exact hlt
      · exact lt_trans hlt (hpw.1 y hys)
    · have hlt : uniqueTSOf wcts x < uniqueTSOf wcts t := lt_of_not_ge hle
      rw [List.pairwise_cons]
      refine ⟨?_, ih hpw.2 fun y hy => hne y (List.mem_cons_of_mem x hy)⟩
      intro y hy
      rcases mem_insertByUT.mp hy with rfl | hys
      · exact hlt
      · exact hpw.1 y hys

/-- Congruence of `insertByUT` under changes to `wcts` outside `{t} ∪ l`. -/
theorem insertByUT_congr [LinearOrder ClientID] {wcts₁ wcts₂ : TxID ClientID → Option ℕ}
    {t : TxID ClientID} {l : List (TxID ClientID)}
    (ht : uniqueTSOf wcts₁ t = uniqueTSOf wcts₂ t)
    (hl : ∀ x ∈ l, uniqueTSOf wcts₁ x = uniqueTSOf wcts₂ x) :
    insertByUT wcts₁ t l = insertByUT wcts₂ t l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertByUT, ht, hl x List.mem_cons_self]
    split_ifs
    · rfl
    · congr 1
      exact ih fun y hy => hl y (List.mem_cons_of_mem x hy)

/-- Two sorted insertions with distinct unique commit timestamps commute on any list. -/
theorem insertByUT_comm [LinearOrder ClientID] {wcts : TxID ClientID → Option ℕ}
    {t₁ t₂ : TxID ClientID} (hne : uniqueTSOf wcts t₁ ≠ uniqueTSOf wcts t₂)
    (l : List (TxID ClientID)) :
    insertByUT wcts t₁ (insertByUT wcts t₂ l) = insertByUT wcts t₂ (insertByUT wcts t₁ l) := by
  induction l with
  | nil =>
    simp only [insertByUT]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt.le, not_le_of_gt hlt]
    · simp [hgt.le, not_le_of_gt hgt]
  | cons x xs ih =>
    simp only [insertByUT]
    by_cases h₁ : uniqueTSOf wcts t₁ ≤ uniqueTSOf wcts x
    · by_cases h₂ : uniqueTSOf wcts t₂ ≤ uniqueTSOf wcts x
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [insertByUT, h₁, h₂, hlt.le, not_le_of_gt hlt]
        · simp [insertByUT, h₁, h₂, hgt.le, not_le_of_gt hgt]
      · have hlt : uniqueTSOf wcts t₁ < uniqueTSOf wcts t₂ :=
          lt_of_le_of_lt h₁ (lt_of_not_ge h₂)
        simp [insertByUT, h₁, h₂, not_le_of_gt hlt]
    · by_cases h₂ : uniqueTSOf wcts t₂ ≤ uniqueTSOf wcts x
      · have hgt : uniqueTSOf wcts t₂ < uniqueTSOf wcts t₁ :=
          lt_of_le_of_lt h₂ (lt_of_not_ge h₁)
        simp [insertByUT, h₁, h₂, not_le_of_gt hgt]
      · simp [insertByUT, h₁, h₂, ih]

/-- Extend `ctsOrder` for a newly client-committed write transaction `t` with commit timestamp `cts`
and write map `kvMap` (`extend_cts_order`, Figure 5). -/
def extendCtsOrder [LinearOrder ClientID] (s : GlobalConf Key Val ClientID)
    (t : TxID ClientID) (cts : ℕ) (kvMap : Key → Option Val) : Key → List (TxID ClientID) :=
  let wcts' := Function.update s.wtxnCts t (some cts)
  fun k =>
    if (kvMap k).isSome then insertByUT wcts' t (s.ctsOrder k) else s.ctsOrder k

/-- Evaluation of `extendCtsOrder` at key `k`. -/
theorem extendCtsOrder_apply [LinearOrder ClientID] (s : GlobalConf Key Val ClientID)
    (t : TxID ClientID) (cts : ℕ) (kvMap : Key → Option Val) (k : Key) :
    extendCtsOrder s t cts kvMap k =
      if (kvMap k).isSome then
        insertByUT (Function.update s.wtxnCts t (some cts)) t (s.ctsOrder k)
      else s.ctsOrder k := by
  rfl

end Helpers

section RefinementMapping

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Extract the abstract version for `(k, t)` from server `k`'s local version state and the
committed-read history variable `rtxnRts` (Section 4.3, `Abstract KVS`). -/
def extractVersion (initVal : Key → Val) (s : GlobalConf Key Val ClientID)
    (k : Key) (t : TxID ClientID) : AbsVersion Val ClientID :=
  match (s.svrs k).svrState t with
  | .prep _ _ v => ⟨v, t, ∅⟩
  | .commit _ _ _ v rm => ⟨v, t, { tr | (rm tr).isSome ∧ (s.rtxnRts tr).isSome }⟩
  | _ => ⟨initVal k, t, ∅⟩

/-- `extractVersion` always sets `writer = t`. -/
@[simp]
theorem extractVersion_writer (initVal : Key → Val) (s : GlobalConf Key Val ClientID)
    (k : Key) (t : TxID ClientID) : (extractVersion initVal s k t).writer = t := by
  unfold extractVersion
  cases (s.svrs k).svrState t <;> rfl

/-- `extractVersion` on a prepared version. -/
theorem extractVersion_of_prep {initVal : Key → Val} {s : GlobalConf Key Val ClientID}
    {k : Key} {t : TxID ClientID} {p q : ℕ} {v : Val}
    (h : (s.svrs k).svrState t = .prep p q v) :
    extractVersion initVal s k t = ⟨v, t, ∅⟩ := by
  simp [extractVersion, h]

/-- `extractVersion` on a committed version. -/
theorem extractVersion_of_commit {initVal : Key → Val} {s : GlobalConf Key Val ClientID}
    {k : Key} {t : TxID ClientID} {c l cc : ℕ} {v : Val}
    {rm : TxID ClientID → Option (ℕ × ℕ)}
    (h : (s.svrs k).svrState t = .commit c l cc v rm) :
    extractVersion initVal s k t = ⟨v, t, { tr | (rm tr).isSome ∧ (s.rtxnRts tr).isSome }⟩ := by
  simp [extractVersion, h]

/-- `extractVersion` on `noVer`. -/
theorem extractVersion_of_noVer {initVal : Key → Val} {s : GlobalConf Key Val ClientID}
    {k : Key} {t : TxID ClientID} (h : (s.svrs k).svrState t = .noVer) :
    extractVersion initVal s k t = ⟨initVal k, t, ∅⟩ := by
  simp [extractVersion, h]

/-- `extractVersion` on `reg`. -/
theorem extractVersion_of_reg {initVal : Key → Val} {s : GlobalConf Key Val ClientID}
    {k : Key} {t : TxID ClientID} (h : (s.svrs k).svrState t = .reg) :
    extractVersion initVal s k t = ⟨initVal k, t, ∅⟩ := by
  simp [extractVersion, h]

/-- Reconstructed abstract KVS `kvs_of s` (Section 4.3): maps each key's `ctsOrder` list to a list
of abstract versions. -/
def kvsOf (initVal : Key → Val) (s : GlobalConf Key Val ClientID) : AbsKVS Key Val ClientID :=
  fun k => (s.ctsOrder k).map (extractVersion initVal s k)

/-- Membership characterization of `kvsOf initVal s k`. -/
theorem mem_kvsOf_iff {initVal : Key → Val} {s : GlobalConf Key Val ClientID} {k : Key}
    {ver : AbsVersion Val ClientID} :
    ver ∈ kvsOf initVal s k ↔ ∃ t ∈ s.ctsOrder k, extractVersion initVal s k t = ver := by
  simp [kvsOf]

/-- Length of `kvsOf initVal s k` equals `(s.ctsOrder k).length`. -/
@[simp]
theorem length_kvsOf (initVal : Key → Val) (s : GlobalConf Key Val ClientID) (k : Key) :
    (kvsOf initVal s k).length = (s.ctsOrder k).length := by
  simp [kvsOf]

/-- Indexing into `kvsOf initVal s k`. -/
theorem getElem_kvsOf (initVal : Key → Val) (s : GlobalConf Key Val ClientID) (k : Key)
    (i : ℕ) (hi : i < (kvsOf initVal s k).length) :
    (kvsOf initVal s k)[i] =
      extractVersion initVal s k ((s.ctsOrder k)[i]'(by simpa using hi)) := by
  simp [kvsOf]

/-- Set of client-committed transactions visible to client `cl` on key `k` (`get_view`,
Section 4.3): those with `wtxnCts ≤ gst` or written by `cl` itself (for RYW). -/
def getView (s : GlobalConf Key Val ClientID) (cl : ClientID) (k : Key) : Set (TxID ClientID) :=
  { t | t ∈ s.ctsOrder k ∧
    ((∃ c, s.wtxnCts t = some c ∧ c ≤ (s.cls cl).gst) ∨ isWriter cl t) }

/-- Characterization of `getView` membership. -/
theorem mem_getView_iff {s : GlobalConf Key Val ClientID} {cl : ClientID} {k : Key}
    {t : TxID ClientID} :
    t ∈ getView s cl k ↔
      t ∈ s.ctsOrder k ∧
      ((∃ c, s.wtxnCts t = some c ∧ c ≤ (s.cls cl).gst) ∨ isWriter cl t) :=
  Iff.rfl

/-- Reconstructed abstract client views `views_of s` (Section 4.3): indices in `ctsOrder s k` of
transactions belonging to `getView s cl k`. -/
def viewsOf (s : GlobalConf Key Val ClientID) : Views Key ClientID :=
  fun cl k =>
    { i | ∃ hi : i < (s.ctsOrder k).length, (s.ctsOrder k)[i] ∈ getView s cl k }

/-- Characterization of `viewsOf` membership. -/
theorem mem_viewsOf_iff {s : GlobalConf Key Val ClientID} {cl : ClientID} {k : Key} {i : ℕ} :
    i ∈ viewsOf s cl k ↔
      ∃ hi : i < (s.ctsOrder k).length, (s.ctsOrder k)[i] ∈ getView s cl k :=
  Iff.rfl

/-- State refinement mapping `r_EPP s = (kvs_of s, views_of s)` (Section 4.3). -/
def refMapEPP (initVal : Key → Val) (s : GlobalConf Key Val ClientID) :
    AbsConfig Key Val ClientID where
  kvs := kvsOf initVal s
  views := viewsOf s

end RefinementMapping

section ProtocolLTS

variable {Key : Type uK} {Val : Type uV} {ClientID : Type uC}

/-- Events of the Eiger-PORT+ protocol LTS `EPP` (Section 4.1, Figure 5, Appendix A). -/
inductive EPPEvent (Key : Type uK) (Val : Type uV) (ClientID : Type uC) :
    Type (max uK uV uC) where
  /-- Idling transition. -/
  | skip : EPPEvent Key Val ClientID
  /-- Client invokes a read-only transaction on `keys`, updating `gst` and extending its view to
  `u`. -/
  | clReadInvoke (cl : ClientID) (keys : Finset Key) (u : View Key) :
      EPPEvent Key Val ClientID
  /-- Server `k` registers read transaction `(sn, cl)` and selects committed version `tw`. -/
  | registerRead (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) :
      EPPEvent Key Val ClientID
  /-- Client `cl` receives read result `(v, ls, cs)` from server `k` for version `tw`. -/
  | clRead (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) (v : Val)
      (ls cs : ℕ) : EPPEvent Key Val ClientID
  /-- Client `cl` finishes read-only transaction `(sn, cl)` with view `u` and read map `kvMap`. -/
  | clReadDone (cl : ClientID) (sn : ℕ) (u : View Key) (kvMap : Key → Option Val) :
      EPPEvent Key Val ClientID
  /-- Client `cl` invokes a write-only transaction with write map `kvMap`. -/
  | clWriteInvoke (cl : ClientID) (kvMap : Key → Option Val) :
      EPPEvent Key Val ClientID
  /-- Server `k` prepares write `(k, v)` for write transaction `(sn, cl)`. -/
  | prepareWrite (cl : ClientID) (sn : ℕ) (k : Key) (v : Val) :
      EPPEvent Key Val ClientID
  /-- Client `cl` commits write transaction `(sn, cl)` with parameters `(kvMap, cts, sn, u, clk)`
  matching Figure 5 (`fig:epp-client-commit`). -/
  | clWriteCommit (cl : ClientID) (kvMap : Key → Option Val) (cts sn : ℕ)
      (u : View Key) (clk : ℕ) : EPPEvent Key Val ClientID
  /-- Server `k` commits prepared write transaction `(sn, cl)`. -/
  | commitWrite (cl : ClientID) (sn : ℕ) (k : Key) :
      EPPEvent Key Val ClientID
  /-- Client `cl` completes write transaction `(sn, cl)` after all involved servers commit. -/
  | clWriteDone (cl : ClientID) (sn : ℕ) :
      EPPEvent Key Val ClientID

/-- Event refinement mapping `π_EPP : EPPEvent → AbsEvent` (Section 4.3,
`ssec:epp-refinement-mapping`): `cl_read_invoke` refines `xview`, `cl_read_done` and
`cl_write_commit` refine `commit`, and all other events refine `skip`. -/
def eventMapEPP : EPPEvent Key Val ClientID → AbsEvent Key Val ClientID
  | .clReadInvoke cl _ u => .xview cl u
  | .clReadDone cl sn u kvMap => .commit cl sn u (readFingerprint kvMap)
  | .clWriteCommit cl kvMap _ sn u _ => .commit cl sn u (writeFingerprint kvMap)
  | _ => .skip

/-- Evaluation of `eventMapEPP` on `clReadInvoke`. -/
@[simp]
theorem eventMapEPP_clReadInvoke (cl : ClientID) (keys : Finset Key) (u : View Key) :
    eventMapEPP (Val := Val) (.clReadInvoke cl keys u) = .xview cl u := by
  rfl

/-- Evaluation of `eventMapEPP` on `clReadDone`. -/
@[simp]
theorem eventMapEPP_clReadDone (cl : ClientID) (sn : ℕ) (u : View Key)
    (kvMap : Key → Option Val) :
    eventMapEPP (.clReadDone cl sn u kvMap) = .commit cl sn u (readFingerprint kvMap) := by
  rfl

/-- Evaluation of `eventMapEPP` on `clWriteCommit`. -/
@[simp]
theorem eventMapEPP_clWriteCommit (cl : ClientID) (kvMap : Key → Option Val) (cts sn : ℕ)
    (u : View Key) (clk : ℕ) :
    eventMapEPP (.clWriteCommit cl kvMap cts sn u clk) =
      .commit cl sn u (writeFingerprint kvMap) := by
  rfl

/-- Evaluation of `eventMapEPP` on `skip`. -/
@[simp]
theorem eventMapEPP_skip :
    eventMapEPP (Key := Key) (Val := Val) (ClientID := ClientID) .skip = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `registerRead`. -/
@[simp]
theorem eventMapEPP_registerRead (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) :
    eventMapEPP (Val := Val) (.registerRead cl sn k tw) = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `clRead`. -/
@[simp]
theorem eventMapEPP_clRead (cl : ClientID) (sn : ℕ) (k : Key) (tw : TxID ClientID) (v : Val)
    (ls cs : ℕ) :
    eventMapEPP (.clRead cl sn k tw v ls cs) = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `clWriteInvoke`. -/
@[simp]
theorem eventMapEPP_clWriteInvoke (cl : ClientID) (kvMap : Key → Option Val) :
    eventMapEPP (.clWriteInvoke cl kvMap) = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `prepareWrite`. -/
@[simp]
theorem eventMapEPP_prepareWrite (cl : ClientID) (sn : ℕ) (k : Key) (v : Val) :
    eventMapEPP (.prepareWrite cl sn k v) = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `commitWrite`. -/
@[simp]
theorem eventMapEPP_commitWrite (cl : ClientID) (sn : ℕ) (k : Key) :
    eventMapEPP (Val := Val) (.commitWrite cl sn k) = .skip := by
  rfl

/-- Evaluation of `eventMapEPP` on `clWriteDone`. -/
@[simp]
theorem eventMapEPP_clWriteDone (cl : ClientID) (sn : ℕ) :
    eventMapEPP (Key := Key) (Val := Val) (.clWriteDone cl sn) = .skip := by
  rfl

/-- Initial global configuration of Eiger-PORT+ for initial key values `initVal : Key → Val`. -/
def eppInitConfig [DecidableEq ClientID] (initVal : Key → Val) :
    GlobalConf Key Val ClientID where
  cls := fun _ =>
    { clState := .idle
      clSn := 0
      clClock := 0
      gst := 0
      lstMap := fun _ => 0 }
  svrs := fun k =>
    { svrState := fun t => if t = .t0 then .commit 0 0 0 (initVal k) (fun _ => none) else .noVer
      svrClock := 0
      lst := 0 }
  rtxnRts := fun _ => none
  wtxnCts := fun t => if t = .t0 then some 0 else none
  ctsOrder := fun _ => [.t0]

/-- `refMapEPP` maps `eppInitConfig` to `absInitConfig`. -/
theorem refMapEPP_init [DecidableEq ClientID] (initVal : Key → Val) :
    refMapEPP initVal (eppInitConfig (ClientID := ClientID) initVal) =
      absInitConfig (ClientID := ClientID) initVal := by
  ext k
  · simp [refMapEPP, kvsOf, eppInitConfig, extractVersion]
  · simp [refMapEPP, viewsOf, getView, eppInitConfig]

/-- Predicate specifying that `lst'` is the minimum pending timestamp on server `k` excluding `tw`,
or `svrClock'` if no other transaction is currently prepared on server `k`
(Appendix A, `fig:epp-server` lines 36–39). -/
structure IsNextLst (svr : ServerConf Val ClientID) (tw : TxID ClientID)
    (svrClock' lst' : ℕ) : Prop where
  /-- `lst'` is a lower bound on all other prepared writes' pending timestamps. -/
  le_pending : ∀ t' pend prep v, t' ≠ tw → svr.svrState t' = .prep pend prep v → lst' ≤ pend
  /-- `lst'` equals either some other prepared write's pending timestamp or `svrClock'`. -/
  min_or_clock :
    (∃ t' pend prep v, t' ≠ tw ∧ svr.svrState t' = .prep pend prep v ∧ lst' = pend) ∨
    ((∀ t' pend prep v, t' ≠ tw → svr.svrState t' ≠ .prep pend prep v) ∧ lst' = svrClock')

/-- `IsNextLst` determines `lst'` uniquely. -/
theorem isNextLst_unique {svr : ServerConf Val ClientID} {tw : TxID ClientID}
    {svrClock' l₁ l₂ : ℕ}
    (h₁ : IsNextLst svr tw svrClock' l₁) (h₂ : IsNextLst svr tw svrClock' l₂) : l₁ = l₂ := by
  rcases h₁.2 with ⟨t₁, _, q₁, v₁, hne₁, hst₁, rfl⟩ | ⟨hnone₁, rfl⟩
  · rcases h₂.2 with ⟨t₂, _, q₂, v₂, hne₂, hst₂, rfl⟩ | ⟨hnone₂, _⟩
    · exact Nat.le_antisymm (h₁.1 t₂ l₂ q₂ v₂ hne₂ hst₂) (h₂.1 t₁ l₁ q₁ v₁ hne₁ hst₁)
    · exact absurd hst₁ (hnone₂ t₁ l₁ q₁ v₁ hne₁)
  · rcases h₂.2 with ⟨t₂, p₂, q₂, v₂, hne₂, hst₂, _⟩ | ⟨_, rfl⟩
    · exact absurd hst₂ (hnone₁ t₂ p₂ q₂ v₂ hne₂)
    · rfl

/-- Existence of a valid `lst'` satisfying `IsNextLst` (using well-ordering of `ℕ`). -/
theorem exists_isNextLst (svr : ServerConf Val ClientID) (tw : TxID ClientID) (svrClock' : ℕ) :
    ∃ lst', IsNextLst svr tw svrClock' lst' := by
  classical
  let S : Set ℕ := { pend | ∃ t' prep v, t' ≠ tw ∧ svr.svrState t' = .prep pend prep v }
  by_cases hS : S.Nonempty
  · refine ⟨sInf S, ?_, Or.inl ?_⟩
    · intro t' pend prep v hne hst
      exact Nat.sInf_le ⟨t', prep, v, hne, hst⟩
    · obtain ⟨t', prep, v, hne, hst⟩ := Nat.sInf_mem hS
      exact ⟨t', sInf S, prep, v, hne, hst, rfl⟩
  · refine ⟨svrClock', ?_, Or.inr ⟨?_, rfl⟩⟩
    · intro t' pend prep v hne hst
      exact absurd ⟨pend, t', prep, v, hne, hst⟩ hS
    · intro t' pend prep v hne hst
      exact absurd ⟨pend, t', prep, v, hne, hst⟩ hS

/-- Predicate characterizing `cl_write_commit` (Figure 5, `fig:epp-client-commit`). -/
def IsClWriteCommit [LinearOrder ClientID] (cl : ClientID) (kvMap : Key → Option Val)
    (cts sn : ℕ) (u : View Key) (clk : ℕ) (s s' : GlobalConf Key Val ClientID) : Prop :=
  let tw := TxID.tn sn cl
  (s.cls cl).clState = .wtxnPrep kvMap ∧
  (∃ k, (kvMap k).isSome) ∧
  (∀ k, (kvMap k).isSome → ((s.svrs k).svrState tw).isPrepared) ∧
  (∃ k, (kvMap k).isSome ∧ ((s.svrs k).svrState tw).prepTs? = some cts) ∧
  (∀ k p, (kvMap k).isSome → ((s.svrs k).svrState tw).prepTs? = some p → p ≤ cts) ∧
  sn = (s.cls cl).clSn ∧
  u = viewsOf s cl ∧
  clk = cts + 1 ∧
  s'.cls = Function.update s.cls cl
    { s.cls cl with clState := .wtxnCommit cts kvMap, clClock := clk } ∧
  s'.svrs = s.svrs ∧
  s'.rtxnRts = s.rtxnRts ∧
  s'.wtxnCts = Function.update s.wtxnCts tw (some cts) ∧
  s'.ctsOrder = extendCtsOrder s tw cts kvMap

/-- Transition relation of the Eiger-PORT+ protocol LTS `EPP` (Section 4.1 & Appendix A). -/
def eppTr [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    (s : GlobalConf Key Val ClientID) (e : EPPEvent Key Val ClientID)
    (s' : GlobalConf Key Val ClientID) : Prop :=
  match e with
  | .skip => s' = s
  | .clReadInvoke cl keys u =>
    let gst' := Finset.univ.inf' Finset.univ_nonempty (s.cls cl).lstMap
    (s.cls cl).clState = .idle ∧
    keys.Nonempty ∧
    s'.cls = Function.update s.cls cl
      { s.cls cl with
        clState := .rtxnInProg (s.cls cl).clClock keys (fun _ => none)
        gst := gst' } ∧
    s'.svrs = s.svrs ∧
    s'.rtxnRts = s.rtxnRts ∧
    s'.wtxnCts = s.wtxnCts ∧
    s'.ctsOrder = s.ctsOrder ∧
    u = viewsOf s' cl
  | .registerRead cl sn k tw =>
    let tr := TxID.tn sn cl
    ∃ clk keys kvMap cts lc cc v rm,
      (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
      k ∈ keys ∧
      sn = (s.cls cl).clSn ∧
      (s.svrs k).svrState tr = .noVer ∧
      (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
      (cts ≤ (s.cls cl).gst ∨ isWriter cl tw) ∧
      (∀ tw' cts' lc' cc' v' rm',
        (s.svrs k).svrState tw' = .commit cts' lc' cc' v' rm' →
        (cts' ≤ (s.cls cl).gst ∨ isWriter cl tw') →
        txUniqueTS tw' cts' ≤ txUniqueTS tw cts) ∧
      let cs := max (s.svrs k).svrClock clk + 1
      let ls := (s.svrs k).lst
      let svr' : ServerConf Val ClientID :=
        { svrState := Function.update
            (Function.update (s.svrs k).svrState tw
              (.commit cts lc cc v (Function.update rm tr (some (ls, cs)))))
            tr .reg
          svrClock := cs
          lst := ls }
      s'.cls = s.cls ∧
      IsFnUpdate s.svrs s'.svrs k svr' ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder
  | .clRead cl sn k tw v ls cs =>
    let tr := TxID.tn sn cl
    ∃ clk keys kvMap kvMap' lstMap' cts lc cc rm,
      (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
      k ∈ keys ∧
      kvMap k = none ∧
      sn = (s.cls cl).clSn ∧
      (s.svrs k).svrState tr = .reg ∧
      (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
      rm tr = some (ls, cs) ∧
      IsFnUpdate kvMap kvMap' k (some v) ∧
      IsFnUpdate (s.cls cl).lstMap lstMap' k ls ∧
      s'.cls = Function.update s.cls cl
        { s.cls cl with
          clState := .rtxnInProg clk keys kvMap'
          clClock := max (s.cls cl).clClock cs + 1
          lstMap := lstMap' } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder
  | .clReadDone cl sn u kvMap =>
    let tr := TxID.tn sn cl
    ∃ clk keys,
      (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
      (∀ k, k ∈ keys ↔ (kvMap k).isSome) ∧
      sn = (s.cls cl).clSn ∧
      u = viewsOf s cl ∧
      s'.cls = Function.update s.cls cl
        { s.cls cl with
          clState := .idle
          clSn := sn + 1 } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = Function.update s.rtxnRts tr (some (s.cls cl).gst) ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder
  | .clWriteInvoke cl kvMap =>
    (s.cls cl).clState = .idle ∧
    (∃ k, (kvMap k).isSome) ∧
    s'.cls = Function.update s.cls cl { s.cls cl with clState := .wtxnPrep kvMap } ∧
    s'.svrs = s.svrs ∧
    s'.rtxnRts = s.rtxnRts ∧
    s'.wtxnCts = s.wtxnCts ∧
    s'.ctsOrder = s.ctsOrder
  | .prepareWrite cl sn k v =>
    let tw := TxID.tn sn cl
    ∃ kvMap,
      (s.cls cl).clState = .wtxnPrep kvMap ∧
      kvMap k = some v ∧
      sn = (s.cls cl).clSn ∧
      (s.svrs k).svrState tw = .noVer ∧
      let pendTs := (s.svrs k).svrClock
      let prepTs := max (s.svrs k).svrClock (s.cls cl).clClock + 1
      let svr' : ServerConf Val ClientID :=
        { s.svrs k with
          svrState := Function.update (s.svrs k).svrState tw (.prep pendTs prepTs v)
          svrClock := prepTs }
      s'.cls = s.cls ∧
      IsFnUpdate s.svrs s'.svrs k svr' ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder
  | .clWriteCommit cl kvMap cts sn u clk =>
    IsClWriteCommit cl kvMap cts sn u clk s s'
  | .commitWrite cl sn k =>
    let tw := TxID.tn sn cl
    ∃ cts kvMap pendTs prepTs v lst',
      (s.cls cl).clState = .wtxnCommit cts kvMap ∧
      (kvMap k).isSome ∧
      sn = (s.cls cl).clSn ∧
      (s.svrs k).svrState tw = .prep pendTs prepTs v ∧
      let svrClock' := max (s.svrs k).svrClock (s.cls cl).clClock + 1
      IsNextLst (s.svrs k) tw svrClock' lst' ∧
      let svr' : ServerConf Val ClientID :=
        { svrState := Function.update (s.svrs k).svrState tw
            (.commit cts lst' svrClock' v (fun _ => none))
          svrClock := svrClock'
          lst := lst' }
      s'.cls = s.cls ∧
      IsFnUpdate s.svrs s'.svrs k svr' ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder
  | .clWriteDone cl sn =>
    let tw := TxID.tn sn cl
    ∃ cts kvMap,
      (s.cls cl).clState = .wtxnCommit cts kvMap ∧
      sn = (s.cls cl).clSn ∧
      (∀ k, (kvMap k).isSome → ((s.svrs k).svrState tw).isCommitted) ∧
      let lstMap' : Key → ℕ := fun k =>
        match kvMap k, (s.svrs k).svrState tw with
        | some _, .commit _ lc _ _ _ => lc
        | _, _ => (s.cls cl).lstMap k
      let maxSvrClk : ℕ :=
        Finset.univ.sup fun k =>
          match kvMap k, (s.svrs k).svrState tw with
          | some _, .commit _ _ cc _ _ => cc
          | _, _ => 0
      s'.cls = Function.update s.cls cl
        { s.cls cl with
          clState := .idle
          clSn := sn + 1
          clClock := max (s.cls cl).clClock maxSvrClk + 1
          lstMap := lstMap' } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder

/-- The Eiger-PORT+ protocol LTS `EPP` (Section 4.1). -/
def epp [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val) :
    TransitionSystem (GlobalConf Key Val ClientID) (EPPEvent Key Val ClientID) where
  lts := ⟨eppTr⟩
  init := {eppInitConfig initVal}
  init_nonempty := ⟨eppInitConfig initVal, Set.mem_singleton _⟩
  skip := .skip
  tr_skip := fun _ => rfl

/-- Guard added in the restricted model `EPP_hat` (Section 4.4): the committing transaction's
unique commit timestamp `(cts, cl)` exceeds every commit timestamp already present in `ctsOrder`.
-/
def IsOrderedCommit [LinearOrder ClientID] (s : GlobalConf Key Val ClientID)
    (cl : ClientID) (sn cts : ℕ) : Prop :=
  ∀ k, ∀ t ∈ s.ctsOrder k, uniqueTSOf s.wtxnCts t < txUniqueTS (.tn sn cl) cts

/-- Transition relation of the restricted protocol model `EPP_hat` (Section 4.4), identical to
`eppTr` except that `cl_write_commit` additionally enforces `IsOrderedCommit`. -/
def eppOrderedTr [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    (s : GlobalConf Key Val ClientID) (e : EPPEvent Key Val ClientID)
    (s' : GlobalConf Key Val ClientID) : Prop :=
  eppTr s e s' ∧
  match e with
  | .clWriteCommit cl _ cts sn _ _ => IsOrderedCommit s cl sn cts
  | _ => True

/-- The restricted Eiger-PORT+ protocol LTS `EPP_hat` (Section 4.4). -/
def eppOrdered [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val) :
    TransitionSystem (GlobalConf Key Val ClientID) (EPPEvent Key Val ClientID) where
  lts := ⟨eppOrderedTr⟩
  init := {eppInitConfig initVal}
  init_nonempty := ⟨eppInitConfig initVal, Set.mem_singleton _⟩
  skip := .skip
  tr_skip := fun _ => ⟨rfl, trivial⟩

/-- Every `eppOrdered` transition is an `epp` transition. -/
theorem eppTr_of_eppOrderedTr [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID}
    (h : eppOrderedTr s e s') : eppTr s e s' :=
  h.1

/-- `eppOrdered` directly refines `epp` under the identity mappings. -/
theorem eppOrdered_refines_epp [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).Refines id id
      (epp (ClientID := ClientID) initVal) where
  init_map := fun _ h => h
  step_map := fun _ _ _ h =>
    (LTS.mapLabel_tr (lts := (epp (ClientID := ClientID) initVal).lts)).mpr h.1

/-- Every state reachable in `EPP_hat` is reachable in `EPP` (the `⊇` direction of Lemma 1). -/
theorem eppOrdered_reach_subset [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).reach ⊆
      (epp (ClientID := ClientID) initVal).reach := by
  have h := TransitionSystem.reach_subset_of_refines
    (eppOrdered_refines_epp (ClientID := ClientID) initVal)
  simpa using h

/-- For an ordered commit, `extendCtsOrder` appends the new transaction at the end of `ctsOrder k`
for every written key `k`. -/
theorem extendCtsOrder_eq_append_of_ordered [LinearOrder ClientID]
    {s : GlobalConf Key Val ClientID} {cl : ClientID} {sn cts : ℕ}
    {kvMap : Key → Option Val}
    (hord : IsOrderedCommit s cl sn cts)
    (hfresh : ∀ k, TxID.tn sn cl ∉ s.ctsOrder k) (k : Key) :
    extendCtsOrder s (.tn sn cl) cts kvMap k =
      if (kvMap k).isSome then s.ctsOrder k ++ [.tn sn cl] else s.ctsOrder k := by
  simp only [extendCtsOrder]
  split_ifs with hk
  · apply insertByUT_eq_append_of_gt
    intro x hx
    have hne : x ≠ .tn sn cl := fun heq => hfresh k (heq ▸ hx)
    have hcongr : uniqueTSOf (Function.update s.wtxnCts (.tn sn cl) (some cts)) x =
        uniqueTSOf s.wtxnCts x := by
      cases x with
      | t0 => rfl
      | tn sn' cl' =>
        simp [uniqueTSOf, Function.update_of_ne hne]
    rw [hcongr, uniqueTSOf_tn_of_some (Function.update_self _ _ _)]
    exact hord k x hx
  · rfl

/-- Helper: `eppTr` at `clWriteCommit` unfolds to `IsClWriteCommit`. -/
theorem eppTr_clWriteCommit_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {kvMap : Key → Option Val}
    {cts sn : ℕ} {u : View Key} {clk : ℕ} :
    eppTr s (.clWriteCommit cl kvMap cts sn u clk) s' ↔
      IsClWriteCommit cl kvMap cts sn u clk s s' :=
  Iff.rfl

/-- Projection of `refMapEPP` to `kvs`. -/
@[simp]
theorem refMapEPP_kvs (initVal : Key → Val) (s : GlobalConf Key Val ClientID) :
    (refMapEPP initVal s).kvs = kvsOf initVal s := by
  rfl

/-- Projection of `refMapEPP` to `views`. -/
@[simp]
theorem refMapEPP_views (initVal : Key → Val) (s : GlobalConf Key Val ClientID) :
    (refMapEPP initVal s).views = viewsOf s := by
  rfl

/-- Initial state set of `epp`. -/
@[simp]
theorem epp_init [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val) :
    (epp (ClientID := ClientID) initVal).init = {eppInitConfig initVal} := by
  rfl

/-- Transition relation of `epp`. -/
@[simp]
theorem epp_tr [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val)
    (s s' : GlobalConf Key Val ClientID) (e : EPPEvent Key Val ClientID) :
    (epp initVal).lts.Tr s e s' ↔ eppTr s e s' := by
  rfl

/-- Initial state set of `eppOrdered`. -/
@[simp]
theorem eppOrdered_init [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val) :
    (eppOrdered (ClientID := ClientID) initVal).init = {eppInitConfig initVal} := by
  rfl

/-- Transition relation of `eppOrdered`. -/
@[simp]
theorem eppOrdered_tr [Fintype Key] [Nonempty Key] [LinearOrder ClientID] (initVal : Key → Val)
    (s s' : GlobalConf Key Val ClientID) (e : EPPEvent Key Val ClientID) :
    (eppOrdered initVal).lts.Tr s e s' ↔ eppOrderedTr s e s' := by
  rfl

/-- Initial client configuration in `eppInitConfig`. -/
@[simp]
theorem eppInitConfig_cls [DecidableEq ClientID] (initVal : Key → Val) (cl : ClientID) :
    (eppInitConfig initVal).cls cl =
      { clState := .idle, clSn := 0, clClock := 0, gst := 0, lstMap := fun _ => 0 } := by
  rfl

/-- Initial server configuration in `eppInitConfig`. -/
@[simp]
theorem eppInitConfig_svrs [DecidableEq ClientID] (initVal : Key → Val) (k : Key) :
    (eppInitConfig (ClientID := ClientID) initVal).svrs k =
      { svrState := fun t =>
          if t = .t0 then .commit 0 0 0 (initVal k) (fun _ => none) else .noVer
        svrClock := 0
        lst := 0 } := by
  rfl

/-- Initial `rtxnRts` in `eppInitConfig`. -/
@[simp]
theorem eppInitConfig_rtxnRts [DecidableEq ClientID] (initVal : Key → Val)
    (t : TxID ClientID) : (eppInitConfig initVal).rtxnRts t = none := by
  rfl

/-- Initial `wtxnCts` in `eppInitConfig`. -/
@[simp]
theorem eppInitConfig_wtxnCts [DecidableEq ClientID] (initVal : Key → Val)
    (t : TxID ClientID) :
    (eppInitConfig initVal).wtxnCts t = if t = .t0 then some 0 else none := by
  rfl

/-- Initial `ctsOrder` in `eppInitConfig`. -/
@[simp]
theorem eppInitConfig_ctsOrder [DecidableEq ClientID] (initVal : Key → Val) (k : Key) :
    (eppInitConfig (ClientID := ClientID) initVal).ctsOrder k = [.t0] := by
  rfl

/-- `VerState.isPrepared` holds on `prep`. -/
@[simp]
theorem verState_isPrepared_prep (p q : ℕ) (v : Val) :
    (VerState.prep (ClientID := ClientID) p q v).isPrepared := by
  trivial

/-- `VerState.isCommitted` holds on `commit`. -/
@[simp]
theorem verState_isCommitted_commit (c l cc : ℕ) (v : Val)
    (rm : TxID ClientID → Option (ℕ × ℕ)) :
    (VerState.commit c l cc v rm).isCommitted := by
  trivial

/-- `VerState.isCommitted` is false on `noVer`. -/
@[simp]
theorem verState_not_isCommitted_noVer :
    ¬ (VerState.noVer (Val := Val) (ClientID := ClientID)).isCommitted := by
  intro h; exact h

/-- `VerState.isCommitted` is false on `prep`. -/
@[simp]
theorem verState_not_isCommitted_prep (p q : ℕ) (v : Val) :
    ¬ (VerState.prep (ClientID := ClientID) p q v).isCommitted := by
  intro h; exact h

/-- `VerState.prepTs?` on `prep`. -/
@[simp]
theorem verState_prepTs_prep (p q : ℕ) (v : Val) :
    (VerState.prep (ClientID := ClientID) p q v).prepTs? = some q := by
  rfl

/-- `VerState.isPrepared` holds iff the state is `prep`. -/
theorem verState_isPrepared_iff {vs : VerState Val ClientID} :
    vs.isPrepared ↔ ∃ p q v, vs = .prep p q v := by
  cases vs <;> simp [VerState.isPrepared]

/-- `VerState.isCommitted` holds iff the state is `commit`. -/
theorem verState_isCommitted_iff {vs : VerState Val ClientID} :
    vs.isCommitted ↔ ∃ c l cc v rm, vs = .commit c l cc v rm := by
  cases vs <;> simp [VerState.isCommitted]

/-- `VerState.prepTs?` returns `some p` iff the state is `prep _ p _`. -/
theorem verState_prepTs_eq_some_iff {vs : VerState Val ClientID} {p : ℕ} :
    vs.prepTs? = some p ↔ ∃ pend v, vs = .prep pend p v := by
  cases vs <;> simp [VerState.prepTs?]

/-- `VerState.commitTs?` returns `some c` iff the state is `commit c _ _ _ _`. -/
theorem verState_commitTs_eq_some_iff {vs : VerState Val ClientID} {c : ℕ} :
    vs.commitTs? = some c ↔ ∃ l cc v rm, vs = .commit c l cc v rm := by
  cases vs <;> simp [VerState.commitTs?]

/-- Characterization of `eppTr` on `skip`. -/
theorem eppTr_skip_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} :
    eppTr s .skip s' ↔ s' = s :=
  Iff.rfl

/-- Characterization of `eppTr` on `clReadInvoke`. -/
theorem eppTr_clReadInvoke_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {keys : Finset Key} {u : View Key} :
    eppTr s (.clReadInvoke cl keys u) s' ↔
      let gst' := Finset.univ.inf' Finset.univ_nonempty (s.cls cl).lstMap
      (s.cls cl).clState = .idle ∧
      keys.Nonempty ∧
      s'.cls = Function.update s.cls cl
        { s.cls cl with
          clState := .rtxnInProg (s.cls cl).clClock keys (fun _ => none)
          gst := gst' } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder ∧
      u = viewsOf s' cl :=
  Iff.rfl

/-- Characterization of `eppTr` on `registerRead`. -/
theorem eppTr_registerRead_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key}
    {tw : TxID ClientID} :
    eppTr s (.registerRead cl sn k tw) s' ↔
      let tr := TxID.tn sn cl
      ∃ clk keys kvMap cts lc cc v rm,
        (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
        k ∈ keys ∧
        sn = (s.cls cl).clSn ∧
        (s.svrs k).svrState tr = .noVer ∧
        (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
        (cts ≤ (s.cls cl).gst ∨ isWriter cl tw) ∧
        (∀ tw' cts' lc' cc' v' rm',
          (s.svrs k).svrState tw' = .commit cts' lc' cc' v' rm' →
          (cts' ≤ (s.cls cl).gst ∨ isWriter cl tw') →
          txUniqueTS tw' cts' ≤ txUniqueTS tw cts) ∧
        let cs := max (s.svrs k).svrClock clk + 1
        let ls := (s.svrs k).lst
        let svr' : ServerConf Val ClientID :=
          { svrState := Function.update
              (Function.update (s.svrs k).svrState tw
                (.commit cts lc cc v (Function.update rm tr (some (ls, cs)))))
              tr .reg
            svrClock := cs
            lst := ls }
        s'.cls = s.cls ∧ IsFnUpdate s.svrs s'.svrs k svr' ∧
        s'.rtxnRts = s.rtxnRts ∧ s'.wtxnCts = s.wtxnCts ∧ s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `clRead`. -/
theorem eppTr_clRead_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key}
    {tw : TxID ClientID} {v : Val} {ls cs : ℕ} :
    eppTr s (.clRead cl sn k tw v ls cs) s' ↔
      let tr := TxID.tn sn cl
      ∃ clk keys kvMap kvMap' lstMap' cts lc cc rm,
        (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
        k ∈ keys ∧
        kvMap k = none ∧
        sn = (s.cls cl).clSn ∧
        (s.svrs k).svrState tr = .reg ∧
        (s.svrs k).svrState tw = .commit cts lc cc v rm ∧
        rm tr = some (ls, cs) ∧
        IsFnUpdate kvMap kvMap' k (some v) ∧
        IsFnUpdate (s.cls cl).lstMap lstMap' k ls ∧
        s'.cls = Function.update s.cls cl
          { s.cls cl with
            clState := .rtxnInProg clk keys kvMap'
            clClock := max (s.cls cl).clClock cs + 1
            lstMap := lstMap' } ∧
        s'.svrs = s.svrs ∧
        s'.rtxnRts = s.rtxnRts ∧
        s'.wtxnCts = s.wtxnCts ∧
        s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `clReadDone`. -/
theorem eppTr_clReadDone_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} {u : View Key}
    {kvMap : Key → Option Val} :
    eppTr s (.clReadDone cl sn u kvMap) s' ↔
      let tr := TxID.tn sn cl
      ∃ clk keys,
        (s.cls cl).clState = .rtxnInProg clk keys kvMap ∧
        (∀ k, k ∈ keys ↔ (kvMap k).isSome) ∧
        sn = (s.cls cl).clSn ∧
        u = viewsOf s cl ∧
        s'.cls = Function.update s.cls cl
          { s.cls cl with
            clState := .idle
            clSn := sn + 1 } ∧
        s'.svrs = s.svrs ∧
        s'.rtxnRts = Function.update s.rtxnRts tr (some (s.cls cl).gst) ∧
        s'.wtxnCts = s.wtxnCts ∧
        s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `clWriteInvoke`. -/
theorem eppTr_clWriteInvoke_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {kvMap : Key → Option Val} :
    eppTr s (.clWriteInvoke cl kvMap) s' ↔
      (s.cls cl).clState = .idle ∧
      (∃ k, (kvMap k).isSome) ∧
      s'.cls = Function.update s.cls cl { s.cls cl with clState := .wtxnPrep kvMap } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = s.wtxnCts ∧
      s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `prepareWrite`. -/
theorem eppTr_prepareWrite_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key} {v : Val} :
    eppTr s (.prepareWrite cl sn k v) s' ↔
      let tw := TxID.tn sn cl
      ∃ kvMap,
        (s.cls cl).clState = .wtxnPrep kvMap ∧
        kvMap k = some v ∧
        sn = (s.cls cl).clSn ∧
        (s.svrs k).svrState tw = .noVer ∧
        let pendTs := (s.svrs k).svrClock
        let prepTs := max (s.svrs k).svrClock (s.cls cl).clClock + 1
        let svr' : ServerConf Val ClientID :=
          { s.svrs k with
            svrState := Function.update (s.svrs k).svrState tw (.prep pendTs prepTs v)
            svrClock := prepTs }
        s'.cls = s.cls ∧ IsFnUpdate s.svrs s'.svrs k svr' ∧
        s'.rtxnRts = s.rtxnRts ∧ s'.wtxnCts = s.wtxnCts ∧ s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `commitWrite`. -/
theorem eppTr_commitWrite_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} {k : Key} :
    eppTr s (.commitWrite cl sn k) s' ↔
      let tw := TxID.tn sn cl
      ∃ cts kvMap pendTs prepTs v lst',
        (s.cls cl).clState = .wtxnCommit cts kvMap ∧
        (kvMap k).isSome ∧
        sn = (s.cls cl).clSn ∧
        (s.svrs k).svrState tw = .prep pendTs prepTs v ∧
        let svrClock' := max (s.svrs k).svrClock (s.cls cl).clClock + 1
        IsNextLst (s.svrs k) tw svrClock' lst' ∧
        let svr' : ServerConf Val ClientID :=
          { svrState := Function.update (s.svrs k).svrState tw
              (.commit cts lst' svrClock' v (fun _ => none))
            svrClock := svrClock'
            lst := lst' }
        s'.cls = s.cls ∧ IsFnUpdate s.svrs s'.svrs k svr' ∧
        s'.rtxnRts = s.rtxnRts ∧ s'.wtxnCts = s.wtxnCts ∧ s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `eppTr` on `clWriteDone`. -/
theorem eppTr_clWriteDone_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {cl : ClientID} {sn : ℕ} :
    eppTr s (.clWriteDone cl sn) s' ↔
      let tw := TxID.tn sn cl
      ∃ cts kvMap,
        (s.cls cl).clState = .wtxnCommit cts kvMap ∧
        sn = (s.cls cl).clSn ∧
        (∀ k, (kvMap k).isSome → ((s.svrs k).svrState tw).isCommitted) ∧
        let lstMap' : Key → ℕ := fun k =>
          match kvMap k, (s.svrs k).svrState tw with
          | some _, .commit _ lc _ _ _ => lc
          | _, _ => (s.cls cl).lstMap k
        let maxSvrClk : ℕ :=
          Finset.univ.sup fun k =>
            match kvMap k, (s.svrs k).svrState tw with
            | some _, .commit _ _ cc _ _ => cc
            | _, _ => 0
        s'.cls = Function.update s.cls cl
          { s.cls cl with
            clState := .idle
            clSn := sn + 1
            clClock := max (s.cls cl).clClock maxSvrClk + 1
            lstMap := lstMap' } ∧
        s'.svrs = s.svrs ∧
        s'.rtxnRts = s.rtxnRts ∧
        s'.wtxnCts = s.wtxnCts ∧
        s'.ctsOrder = s.ctsOrder :=
  Iff.rfl

/-- Characterization of `IsClWriteCommit`. -/
theorem isClWriteCommit_iff [LinearOrder ClientID] {cl : ClientID} {kvMap : Key → Option Val}
    {cts sn : ℕ} {u : View Key} {clk : ℕ} {s s' : GlobalConf Key Val ClientID} :
    IsClWriteCommit cl kvMap cts sn u clk s s' ↔
      let tw := TxID.tn sn cl
      (s.cls cl).clState = .wtxnPrep kvMap ∧
      (∃ k, (kvMap k).isSome) ∧
      (∀ k, (kvMap k).isSome → ((s.svrs k).svrState tw).isPrepared) ∧
      (∃ k, (kvMap k).isSome ∧ ((s.svrs k).svrState tw).prepTs? = some cts) ∧
      (∀ k p, (kvMap k).isSome → ((s.svrs k).svrState tw).prepTs? = some p → p ≤ cts) ∧
      sn = (s.cls cl).clSn ∧
      u = viewsOf s cl ∧
      clk = cts + 1 ∧
      s'.cls = Function.update s.cls cl
        { s.cls cl with clState := .wtxnCommit cts kvMap, clClock := clk } ∧
      s'.svrs = s.svrs ∧
      s'.rtxnRts = s.rtxnRts ∧
      s'.wtxnCts = Function.update s.wtxnCts tw (some cts) ∧
      s'.ctsOrder = extendCtsOrder s tw cts kvMap :=
  Iff.rfl

/-- Characterization of `IsNextLst`. -/
theorem isNextLst_iff {svr : ServerConf Val ClientID} {tw : TxID ClientID} {svrClock' lst' : ℕ} :
    IsNextLst svr tw svrClock' lst' ↔
      (∀ t' pend prep v, t' ≠ tw → svr.svrState t' = .prep pend prep v → lst' ≤ pend) ∧
      ((∃ t' pend prep v, t' ≠ tw ∧ svr.svrState t' = .prep pend prep v ∧ lst' = pend) ∨
       ((∀ t' pend prep v, t' ≠ tw → svr.svrState t' ≠ .prep pend prep v) ∧ lst' = svrClock')) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Characterization of `IsFnUpdate`. -/
theorem isFnUpdate_iff {α β : Type*} {f f' : α → β} {k : α} {v : β} :
    IsFnUpdate f f' k v ↔ f' k = v ∧ ∀ k', k' ≠ k → f' k' = f k' :=
  ⟨fun h => ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- Characterization of `IsOrderedCommit`. -/
theorem isOrderedCommit_iff [LinearOrder ClientID] {s : GlobalConf Key Val ClientID}
    {cl : ClientID} {sn cts : ℕ} :
    IsOrderedCommit s cl sn cts ↔
      ∀ k, ∀ t ∈ s.ctsOrder k, uniqueTSOf s.wtxnCts t < txUniqueTS (.tn sn cl) cts :=
  Iff.rfl

/-- Characterization of `eppOrderedTr`. -/
theorem eppOrderedTr_iff [Fintype Key] [Nonempty Key] [LinearOrder ClientID]
    {s s' : GlobalConf Key Val ClientID} {e : EPPEvent Key Val ClientID} :
    eppOrderedTr s e s' ↔
      eppTr s e s' ∧
      match e with
      | .clWriteCommit cl _ cts sn _ _ => IsOrderedCommit s cl sn cts
      | _ => True :=
  Iff.rfl

end ProtocolLTS

end Papers.arxiv_2411_07049
