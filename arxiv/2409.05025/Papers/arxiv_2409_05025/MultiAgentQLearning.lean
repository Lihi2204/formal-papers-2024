module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai Doan, Marios Avgeris, Aris Leivadeas,
   Ioannis Lambadaris, Wonjae Shin, "Cooperative Learning-Based Framework for VNF Caching and
   Placement Optimization over Low Earth Orbit Satellite Networks", arXiv:2409.05025 (v1),
   https://arxiv.org/abs/2409.05025v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05025.SystemModel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV-B: Cooperative Multi-Agent Q-Learning for VNF Placement

This module formalizes Section IV-B of Khai Doan, Marios Avgeris, Aris Leivadeas, Ioannis
Lambadaris, and Wonjae Shin, *Cooperative Learning-Based Framework for VNF Caching and Placement
Optimization over Low Earth Orbit Satellite Networks* (`arXiv:2409.05025v1`), in Lean with
standard axioms.

## Main declarations

- `MAQLRequest`, `AgentState`, `IsTimestampOrdered`: request tuples $(h, n, f, \hat{t})$,
  agent states $((r_v, z_v), \mathbb{Y}_v)$, and ascending timestamp ordering equivalent to
  pairwise `<` ordering.
- `SatSubAction`, `satSubActionEquivFin`: $V + 2$ satellite sub-actions identified with
  $\mathrm{Fin}\,(V + 2)$ and partitioned into `(A1)` forward, `(A2)` execute, `(A3)` reject,
  and `(A4)` stall.
- `forwardedStorReq`, `rawForwardStorReq?`, `rawForwardStorReq`: repaired forwarding storage
  demand versus literal source indexing, separated on SFC `[0, 1]` with `g = ![3, 1]`.
- `SubActionPermitted`, `availableActions`, `algo1AvailableActions`: feasible action set
  $\mathbb{A}_v(\mathbf{y})$ (always nonempty) compared against Algorithm 1 lines 5–9.
- `instantCost`, `agentTotalCost`: per-request cost $c_v(\mathbf{y}, a)$ and discounted buffer
  cost $C_v(\mathbf{s}_v, \mathbf{a}_v)$ with nonnegativity and linear/geometric upper bounds.
- `nextRequestState`, `QTableSpec`, `sharedMinQ`, `literalSelfTableHatQ`, `maqlQUpdate`,
  `maqlUpdatedQVal`, `maqlBestAction`: cooperative Q-table sharing, Eq. (17) convex-combination
  update with contraction identity, and Eq. (18) `argmin` action selection.
- `ex3LSNSpec`: worked Example 3 ($V = 3, F = 5, H = 2$) tracing slots $t = 1, \ldots, 4$ and
  Satellite 3's ordered buffer `[(2, 1, 1, 1), (1, 2, 2, 2)]`.

## Source correspondence

- Section IV-B (Agent's State, Eqs. (12)–(13)):
  `MAQLRequest`, `AgentState`, `IsTimestampOrdered`, `isTimestampOrdered_iff_pairwise`.
- Section IV-B Example 3 and Fig. 4: `ex3CrossLink`,
  `ex3LSNSpec`, `ex3_slot1_sat1_availableActions`, `ex3_slot2_sat1_availableActions`,
  `ex3_slot2_sat2_execute_permitted`, `ex3_slot3_forwards_permitted`,
  `ex3_slot4_sat3_buffer_verified`.
- Section IV-B (Agent's Action, Eq. (14), `(A1)`–`(A4)`):
  `SatSubAction`, `satSubActionEquivFin`, `SubActionPermitted`, `availableActions`,
  `availableActions_nonempty`, `availableActions_eq_periodSlot`,
  `availableActions_add_networkPeriod`.
- Section IV-B (Instant Cost and Eq. (15)): `instantCost`, `agentTotalCost`,
  `agentTotalCost_nonneg`, `agentTotalCost_le_card_mul`, `agentTotalCost_le_geom`.
- Section IV-B (Learning Mechanism, Eqs. (17)–(18)) and Algorithm 1 (lines 5–9):
  `nextRequestState`, `QTableSpec`, `sharedMinQ`, `maqlQUpdate`,
  `maqlQUpdate_mem_Icc`, `maqlQUpdate_error_abs`, `maqlUpdatedQVal`, `maqlBestAction`,
  `algo1AvailableActions`, `availableActions_subset_algo1AvailableActions`.

## Formalization Notes

- Section IV-B (`arXiv:2409.05025v1`, lines 565 and 576) indexes forwarded storage as
  $g^{h_i}_{f_i}$ rather than $g^{h_i}_{f_i - 1}$ ($f_i \ge 2$) and omits the $f_i = 1$ guard in
  the cost indicator: $g^{h_i}_{l_{h_i} + 1}$ is out of bounds (`rawForwardStorReq?_eq_none_iff`),
  and at $f_i = 2$ on SFC `[0, 1]` with `g = ![3, 1]` and receiver storage $2$, literal checks
  falsely permit forwarding at cost $1$ instead of penalty $C_p$ (`storErr_separation_at_two`).
- Section IV-B (`arXiv:2409.05025v1`, Eq. (17), line 608) writes
  $\hat{Q} = \min_{a' \in \mathbb{A}_w(\mathbf{y}')} Q_v^{(\zeta)}(\mathbf{y}', a')$, using
  local $v$ instead of $w$ and omitting $Q_{\mathrm{init}}$
  (`sharedMinQ_ne_literalSelfTableHatQ_populated`,
  `sharedMinQ_ne_literalSelfTableHatQ_unpopulated`).
- Section IV-B Algorithm 1 (lines 5–9) omits storage and compute resource
  guards (`availableActions_subset_algo1AvailableActions`,
  `storErr_algo1_includes_infeasible_forward`).
-/

public section

namespace Papers.arxiv_2409_05025

open scoped BigOperators

section RequestStates

/-- Buffered SFC request $\mathbf{y} = (h, n, f, \hat{t})$ with $0$-based `nextVnf` in
$\{0, \ldots, l_h\}$ (`l_h` denotes all VNFs executed). -/
structure MAQLRequest (spec : LSNSpec) where
  /-- Requested SFC index $h \in \mathrm{Fin}\,H$. -/
  sfc : Fin spec.sfcCount
  /-- Requester satellite index $n \in \mathrm{Fin}\,V$. -/
  requester : Fin spec.satCount
  /-- Zero-based next VNF index, or `vnfs.length` once all VNFs complete. -/
  nextVnf : Fin ((spec.chains sfc).vnfs.length + 1)
  /-- Initiation time slot timestamp $\hat{t}$. -/
  initSlot : ℕ
  deriving DecidableEq

/-- One-based index $f \in \{1, \ldots, l_h + 1\}$ of the next VNF to execute. -/
def MAQLRequest.oneBasedNextVnf {spec : LSNSpec} (y : MAQLRequest spec) : ℕ :=
  y.nextVnf.val + 1

/-- Unfolding formula for `MAQLRequest.oneBasedNextVnf`. -/
lemma MAQLRequest.oneBasedNextVnf_def {spec : LSNSpec} (y : MAQLRequest spec) :
    y.oneBasedNextVnf = y.nextVnf.val + 1 := by rfl

/-- `MAQLRequest.oneBasedNextVnf` satisfies $1 \le f \le l_h + 1$. -/
lemma MAQLRequest.oneBasedNextVnf_bounds {spec : LSNSpec} (y : MAQLRequest spec) :
    1 ≤ y.oneBasedNextVnf ∧ y.oneBasedNextVnf ≤ (spec.chains y.sfc).vnfs.length + 1 :=
  ⟨Nat.succ_pos _, Nat.succ_le_of_lt y.nextVnf.isLt⟩

/-- Predicate asserting that all VNFs of `y.sfc` have already been executed ($f = l_h + 1$). -/
def MAQLRequest.allExecuted {spec : LSNSpec} (y : MAQLRequest spec) : Prop :=
  y.nextVnf.val = (spec.chains y.sfc).vnfs.length

/-- Unfolding formula for `MAQLRequest.allExecuted`. -/
lemma MAQLRequest.allExecuted_def {spec : LSNSpec} (y : MAQLRequest spec) :
    y.allExecuted = (y.nextVnf.val = (spec.chains y.sfc).vnfs.length) := by rfl

/-- Characterization of `MAQLRequest.allExecuted`. -/
@[simp, grind =]
lemma MAQLRequest.allExecuted_iff {spec : LSNSpec} (y : MAQLRequest spec) :
    y.allExecuted ↔ y.nextVnf.val = (spec.chains y.sfc).vnfs.length := by rfl

/-- Characterization of `MAQLRequest.allExecuted` via `oneBasedNextVnf`. -/
lemma MAQLRequest.allExecuted_iff_oneBasedNextVnf {spec : LSNSpec} (y : MAQLRequest spec) :
    y.allExecuted ↔ y.oneBasedNextVnf = (spec.chains y.sfc).vnfs.length + 1 := by
  rw [MAQLRequest.allExecuted_iff y, MAQLRequest.oneBasedNextVnf_def y]; omega

/-- Decidability of `MAQLRequest.allExecuted`. -/
instance {spec : LSNSpec} (y : MAQLRequest spec) : Decidable y.allExecuted :=
  inferInstanceAs (Decidable (y.nextVnf.val = (spec.chains y.sfc).vnfs.length))

/-- One-based quadruple $(h, n, f, \hat{t})$ representation of a `MAQLRequest`. -/
def MAQLRequest.oneBasedQuad {spec : LSNSpec} (y : MAQLRequest spec) : ℕ × ℕ × ℕ × ℕ :=
  (y.sfc.val + 1, y.requester.val + 1, y.oneBasedNextVnf, y.initSlot)

/-- State $\mathbf{s}_v = ((r_v, z_v), \mathbb{Y}_v)$ of a satellite agent. -/
@[ext]
structure AgentState (spec : LSNSpec) where
  /-- Available computational resource units $r_v$. -/
  compAvail : ℕ
  /-- Available storage resource units $z_v$. -/
  storAvail : ℕ
  /-- Ordered buffer $\mathbb{Y}_v$ of requests currently handled by the satellite. -/
  buffer : List (MAQLRequest spec)

/-- Predicate asserting that requests in `buffer` appear in strictly ascending `initSlot` order. -/
def IsTimestampOrdered {spec : LSNSpec} (buffer : List (MAQLRequest spec)) : Prop :=
  ∀ i j (hi : i < buffer.length) (hj : j < buffer.length),
    i < j → buffer[i].initSlot < buffer[j].initSlot

/-- Unfolding formula for `IsTimestampOrdered`. -/
lemma isTimestampOrdered_def {spec : LSNSpec} (buffer : List (MAQLRequest spec)) :
    IsTimestampOrdered buffer =
      (∀ i j (hi : i < buffer.length) (hj : j < buffer.length),
        i < j → buffer[i].initSlot < buffer[j].initSlot) := by rfl

/-- Equivalence between `IsTimestampOrdered` and pairwise strict `<` ordering on `initSlot`. -/
@[simp, grind =]
lemma isTimestampOrdered_iff_pairwise {spec : LSNSpec} (buffer : List (MAQLRequest spec)) :
    IsTimestampOrdered buffer ↔ buffer.Pairwise (fun y₁ y₂ ↦ y₁.initSlot < y₂.initSlot) := by
  rw [isTimestampOrdered_def, List.pairwise_iff_getElem]

/-- Empty buffer is timestamp-ordered. -/
lemma isTimestampOrdered_nil {spec : LSNSpec} :
    IsTimestampOrdered ([] : List (MAQLRequest spec)) := by
  rw [isTimestampOrdered_iff_pairwise]; exact List.Pairwise.nil

/-- Cons characterization of `IsTimestampOrdered`. -/
@[grind =]
lemma isTimestampOrdered_cons {spec : LSNSpec} (y : MAQLRequest spec)
    (ys : List (MAQLRequest spec)) :
    IsTimestampOrdered (y :: ys) ↔
      (∀ y' ∈ ys, y.initSlot < y'.initSlot) ∧ IsTimestampOrdered ys := by
  have _ := y.initSlot; simp only [isTimestampOrdered_iff_pairwise, List.pairwise_cons]

/-- In a timestamp-ordered buffer, earlier timestamps correspond strictly to earlier indices. -/
lemma IsTimestampOrdered.index_lt_of_initSlot_lt {spec : LSNSpec}
    {buffer : List (MAQLRequest spec)} (h : IsTimestampOrdered buffer)
    {i j : ℕ} (hi : i < buffer.length) (hj : j < buffer.length)
    (ht : buffer[i].initSlot < buffer[j].initSlot) : i < j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact absurd ht (lt_irrefl _)
  · exact absurd (lt_trans ht (h j i hj hi hji)) (lt_irrefl _)

/-- Every timestamp-ordered buffer has no duplicate requests. -/
lemma IsTimestampOrdered.nodup {spec : LSNSpec} {buffer : List (MAQLRequest spec)}
    (h : IsTimestampOrdered buffer) : buffer.Nodup := by
  rw [isTimestampOrdered_iff_pairwise] at h
  rw [List.Nodup]
  exact h.imp fun {y₁ y₂} hlt heq ↦ absurd (congrArg MAQLRequest.initSlot heq) hlt.ne

/-- In a timestamp-ordered buffer, element `i` has initiation timestamp at least `i`. -/
lemma IsTimestampOrdered.index_le_initSlot {spec : LSNSpec} {buffer : List (MAQLRequest spec)}
    (h : IsTimestampOrdered buffer) :
    ∀ (i : ℕ) (hi : i < buffer.length), i ≤ buffer[i].initSlot := by
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
      intro hk
      have hk' : k < buffer.length := Nat.lt_of_succ_lt hk
      have ihk := ih hk'
      have hlt := h k (k + 1) hk' hk (Nat.lt_succ_self k)
      omega

end RequestStates

section SubActions

/-- The $V + 2$ satellite sub-actions: transferring to `dest` (`dest ≠ v` forwards, `dest = v`
stalls), executing the next VNF, or rejecting the request. -/
inductive SatSubAction (V : ℕ) : Type
  | transfer (dest : Fin V) : SatSubAction V
  | execute : SatSubAction V
  | reject : SatSubAction V
  deriving DecidableEq

/-- Canonical bijection identifying `SatSubAction V` with `Fin (V + 2)`. -/
def satSubActionEquivFin (V : ℕ) : SatSubAction V ≃ Fin (V + 2) where
  toFun
    | .transfer dest => ⟨dest.val, by omega⟩
    | .execute => ⟨V, by omega⟩
    | .reject => ⟨V + 1, by omega⟩
  invFun k :=
    if h : k.val < V then .transfer ⟨k.val, h⟩
    else if k.val = V then .execute
    else .reject
  left_inv a := by cases a <;> simp
  right_inv k := by
    dsimp only
    split_ifs with h1 h2
    · exact Fin.ext rfl
    · exact Fin.ext h2.symm
    · have h3 : k.val = V + 1 := by have hk := k.isLt; omega
      exact Fin.ext h3.symm

/-- Finite-type structure on `SatSubAction V` induced by `satSubActionEquivFin`. -/
instance (V : ℕ) : Fintype (SatSubAction V) :=
  Fintype.ofEquiv (Fin (V + 2)) (satSubActionEquivFin V).symm

/-- Every `SatSubAction V` type has exact cardinality $V + 2$. -/
@[simp]
lemma card_satSubAction (V : ℕ) : Fintype.card (SatSubAction V) = V + 2 := by
  rw [Fintype.card_congr (satSubActionEquivFin V), Fintype.card_fin]

/-- Category `(A1)` predicate: forwarding the request to a distinct satellite $u \ne v$. -/
def SatSubAction.IsForward {V : ℕ} (v : Fin V) (a : SatSubAction V) : Prop :=
  ∃ u : Fin V, u ≠ v ∧ a = .transfer u

/-- Category `(A2)` predicate: executing the next VNF locally. -/
def SatSubAction.IsExecute {V : ℕ} (a : SatSubAction V) : Prop := a = .execute

/-- Category `(A3)` predicate: rejecting the request. -/
def SatSubAction.IsReject {V : ℕ} (a : SatSubAction V) : Prop := a = .reject

/-- Category `(A4)` predicate: stalling and carrying the request locally to the next slot. -/
def SatSubAction.IsStall {V : ℕ} (v : Fin V) (a : SatSubAction V) : Prop := a = .transfer v

/-- Characterization of `SatSubAction.IsForward`. -/
@[grind =]
lemma SatSubAction.isForward_iff {V : ℕ} (v : Fin V) (a : SatSubAction V) :
    a.IsForward v ↔ ∃ u : Fin V, u ≠ v ∧ a = .transfer u := by rfl

/-- Characterization of `SatSubAction.IsExecute`. -/
@[simp, grind =]
lemma SatSubAction.isExecute_iff {V : ℕ} (a : SatSubAction V) :
    a.IsExecute ↔ a = .execute := by rfl

/-- Characterization of `SatSubAction.IsReject`. -/
@[simp, grind =]
lemma SatSubAction.isReject_iff {V : ℕ} (a : SatSubAction V) :
    a.IsReject ↔ a = .reject := by rfl

/-- Characterization of `SatSubAction.IsStall`. -/
@[simp, grind =]
lemma SatSubAction.isStall_iff {V : ℕ} (v : Fin V) (a : SatSubAction V) :
    a.IsStall v ↔ a = .transfer v := by rfl

/-- Every sub-action belongs to at least one of `(A1)`–`(A4)`. -/
lemma satSubAction_exhaustive {V : ℕ} (v : Fin V) (a : SatSubAction V) :
    a.IsForward v ∨ a.IsExecute ∨ a.IsReject ∨ a.IsStall v := by
  cases a with
  | transfer dest =>
      by_cases h : dest = v
      · right; right; right; simp [h]
      · left; exact ⟨dest, h, rfl⟩
  | execute => right; left; rfl
  | reject => right; right; left; rfl

/-- The four sub-action categories `(A1)`–`(A4)` are pairwise disjoint. -/
lemma satSubAction_partition_disjoint {V : ℕ} (v : Fin V) (a : SatSubAction V) :
    ¬ (a.IsForward v ∧ a.IsExecute) ∧ ¬ (a.IsForward v ∧ a.IsReject) ∧
    ¬ (a.IsForward v ∧ a.IsStall v) ∧ ¬ (a.IsExecute ∧ a.IsReject) ∧
    ¬ (a.IsExecute ∧ a.IsStall v) ∧ ¬ (a.IsReject ∧ a.IsStall v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, rfl⟩, h⟩; cases h
  · rintro ⟨⟨_, _, rfl⟩, h⟩; cases h
  · rintro ⟨⟨u, huv, rfl⟩, h⟩
    rw [SatSubAction.isStall_iff] at h; exact huv (SatSubAction.transfer.inj h)
  · rintro ⟨h1, h2⟩; rw [SatSubAction.isExecute_iff] at h1; rw [SatSubAction.isReject_iff] at h2
    cases h1.symm.trans h2
  · rintro ⟨h1, h2⟩; rw [SatSubAction.isExecute_iff] at h1; rw [SatSubAction.isStall_iff] at h2
    cases h1.symm.trans h2
  · rintro ⟨h1, h2⟩; rw [SatSubAction.isReject_iff] at h1; rw [SatSubAction.isStall_iff] at h2
    cases h1.symm.trans h2

/-- Decidability of `SatSubAction.IsForward`. -/
instance {V : ℕ} (v : Fin V) (a : SatSubAction V) : Decidable (a.IsForward v) :=
  match a with
  | .transfer dest => decidable_of_iff (dest ≠ v) (by
      rw [SatSubAction.isForward_iff]
      exact ⟨fun h ↦ ⟨dest, h, rfl⟩,
        fun ⟨_, huv, heq⟩ ↦ by cases SatSubAction.transfer.inj heq; exact huv⟩)
  | .execute => isFalse (by rintro ⟨_, _, h⟩; cases h)
  | .reject => isFalse (by rintro ⟨_, _, h⟩; cases h)

/-- Exactly $V - 1$ sub-actions belong to the forwarding category `(A1)`. -/
lemma card_forward_subActions {V : ℕ} (v : Fin V) :
    (Finset.univ.filter (fun a : SatSubAction V ↦ a.IsForward v)).card = V - 1 := by
  have hImg :
      Finset.univ.filter (fun a : SatSubAction V ↦ a.IsForward v) =
        (Finset.univ.erase v).image SatSubAction.transfer := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SatSubAction.isForward_iff,
      Finset.mem_image, Finset.mem_erase, and_true]
    exact ⟨fun ⟨u, huv, ha⟩ ↦ ⟨u, huv, ha.symm⟩, fun ⟨u, huv, ha⟩ ↦ ⟨u, huv, ha.symm⟩⟩
  rw [hImg, Finset.card_image_of_injective _ (fun _ _ h ↦ SatSubAction.transfer.inj h),
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]

end SubActions

section ForwardingAndActions

/-- Repaired storage requirement when forwarding request `y`: `0` when $f_i = 1$
(`y.nextVnf.val = 0`), and $g^{h_i}_{f_i - 1}$ when $2 \le f_i \le l_{h_i} + 1$. -/
def forwardedStorReq {spec : LSNSpec} (y : MAQLRequest spec) : ℕ :=
  if h0 : y.nextVnf.val = 0 then 0
  else (spec.chains y.sfc).storReq ⟨y.nextVnf.val - 1, by have := y.nextVnf.isLt; omega⟩

/-- Unfolding formula for `forwardedStorReq`. -/
lemma forwardedStorReq_def {spec : LSNSpec} (y : MAQLRequest spec) :
    forwardedStorReq y =
      if h0 : y.nextVnf.val = 0 then 0
      else (spec.chains y.sfc).storReq ⟨y.nextVnf.val - 1, by have := y.nextVnf.isLt; omega⟩ := by
  rfl

/-- Before the first VNF executes (`nextVnf.val = 0`), forwarding requires $0$ storage. -/
@[simp, grind =]
lemma forwardedStorReq_zero {spec : LSNSpec} {y : MAQLRequest spec} (h : y.nextVnf.val = 0) :
    forwardedStorReq y = 0 := by
  rw [forwardedStorReq_def]; split_ifs; rfl

/-- After executing VNF index `k` (`nextVnf.val = k + 1`), forwarding requires `storReq k`. -/
lemma forwardedStorReq_succ {spec : LSNSpec} {y : MAQLRequest spec} {k : ℕ}
    (hk : y.nextVnf.val = k + 1) :
    forwardedStorReq y =
      (spec.chains y.sfc).storReq ⟨k, by have := y.nextVnf.isLt; omega⟩ := by
  rw [forwardedStorReq_def]; split_ifs
  · omega
  · congr 1; ext; dsimp only; omega

/-- Literal `Option`-valued forwarding storage index $g^{h_i}_{f_i}$, returning `none` when
$f_i = l_{h_i} + 1$. -/
def rawForwardStorReq? {spec : LSNSpec} (y : MAQLRequest spec) : Option ℕ :=
  if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
    some ((spec.chains y.sfc).storReq ⟨y.nextVnf.val, h⟩)
  else none

/-- Unfolding formula for `rawForwardStorReq?`. -/
lemma rawForwardStorReq?_def {spec : LSNSpec} (y : MAQLRequest spec) :
    rawForwardStorReq? y =
      if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
        some ((spec.chains y.sfc).storReq ⟨y.nextVnf.val, h⟩)
      else none := by rfl

/-- `rawForwardStorReq? y = none` precisely when all VNFs of `y.sfc` have executed. -/
@[simp, grind =]
lemma rawForwardStorReq?_eq_none_iff {spec : LSNSpec} (y : MAQLRequest spec) :
    rawForwardStorReq? y = none ↔ y.allExecuted := by
  rw [rawForwardStorReq?_def, MAQLRequest.allExecuted_iff]
  have := y.nextVnf.isLt
  split_ifs <;> simp <;> omega

/-- Value of `rawForwardStorReq?` when `y.nextVnf.val < (spec.chains y.sfc).vnfs.length`. -/
lemma rawForwardStorReq?_of_lt {spec : LSNSpec} {y : MAQLRequest spec}
    (h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length) :
    rawForwardStorReq? y = some ((spec.chains y.sfc).storReq ⟨y.nextVnf.val, h⟩) := by
  rw [rawForwardStorReq?_def]; split_ifs; rfl

/-- Totalized `ℕ` version of the literal source storage index, defaulting to `0` at
$f_i = l_{h_i} + 1$. -/
def rawForwardStorReq {spec : LSNSpec} (y : MAQLRequest spec) : ℕ :=
  (rawForwardStorReq? y).getD 0

/-- Unfolding formula for `rawForwardStorReq`. -/
lemma rawForwardStorReq_def {spec : LSNSpec} (y : MAQLRequest spec) :
    rawForwardStorReq y = (rawForwardStorReq? y).getD 0 := by rfl

/-- Repaired feasibility predicate determining whether satellite `v` may perform sub-action `a`
on request `y` at slot `t` under per-satellite states `states`. -/
def SubActionPermitted (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SatSubAction spec.satCount → Prop
  | .transfer u =>
      if u = v then True
      else (spec.graph.links v u).active t = true ∧ forwardedStorReq y ≤ (states u).storAvail
  | .execute =>
      ∃ h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length,
        (spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v ∧
        (spec.chains y.sfc).compReq ⟨y.nextVnf.val, h⟩ ≤ (states v).compAvail
  | .reject => True

/-- Unfolding formula for `SubActionPermitted`. -/
lemma subActionPermitted_def (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) :
    SubActionPermitted spec t v states y a =
      match a with
      | .transfer u =>
          if u = v then True
          else (spec.graph.links v u).active t = true ∧ forwardedStorReq y ≤ (states u).storAvail
      | .execute =>
          ∃ h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length,
            (spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v ∧
            (spec.chains y.sfc).compReq ⟨y.nextVnf.val, h⟩ ≤ (states v).compAvail
      | .reject => True := by
  cases a with
  | transfer u => exact Eq.refl (SubActionPermitted spec t v states y (.transfer u))
  | execute => exact Eq.refl (SubActionPermitted spec t v states y .execute)
  | reject => exact Eq.refl _

/-- Stalling (`transfer v`) is always permitted. -/
@[simp]
lemma subActionPermitted_transfer_self (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SubActionPermitted spec t v states y (.transfer v) := by
  rw [subActionPermitted_def spec t v states y (.transfer v)]; simp

/-- Characterization of forwarding permission (`transfer u` with `u ≠ v`). -/
@[simp, grind =]
lemma subActionPermitted_transfer_ne (spec : LSNSpec) (t : ℕ) {v u : Fin spec.satCount}
    (huv : u ≠ v) (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SubActionPermitted spec t v states y (.transfer u) ↔
      (spec.graph.links v u).active t = true ∧ forwardedStorReq y ≤ (states u).storAvail := by
  rw [subActionPermitted_def spec t v states y (.transfer u)]; simp [huv]

/-- Characterization of execution permission (`execute`). -/
@[simp, grind =]
lemma subActionPermitted_execute (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SubActionPermitted spec t v states y .execute ↔
      ∃ h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length,
        (spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v ∧
        (spec.chains y.sfc).compReq ⟨y.nextVnf.val, h⟩ ≤ (states v).compAvail := by rfl

/-- Rejection (`reject`) is always permitted. -/
@[simp]
lemma subActionPermitted_reject (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SubActionPermitted spec t v states y .reject := by
  rw [subActionPermitted_def spec t v states y .reject]; trivial

/-- Decidability of `SubActionPermitted`. -/
instance (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    DecidablePred (SubActionPermitted spec t v states y) := fun a ↦
  match a with
  | .transfer u =>
      if huv : u = v then
        isTrue (by subst huv; exact subActionPermitted_transfer_self spec t u states y)
      else
        decidable_of_iff
          ((spec.graph.links v u).active t = true ∧ forwardedStorReq y ≤ (states u).storAvail)
          (subActionPermitted_transfer_ne spec t huv states y).symm
  | .execute =>
      if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
        decidable_of_iff
          ((spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v ∧
            (spec.chains y.sfc).compReq ⟨y.nextVnf.val, h⟩ ≤ (states v).compAvail)
          (by rw [subActionPermitted_execute]; exact ⟨fun hr ↦ ⟨h, hr⟩, fun ⟨_, hr⟩ ↦ hr⟩)
      else isFalse (by rw [subActionPermitted_execute]; rintro ⟨hlt, _⟩; exact h hlt)
  | .reject => isTrue (subActionPermitted_reject spec t v states y)

/-- Literal forwarding permission condition checking $z_u \ge g^{h_i}_{f_i}$ for $f_i \ge 2$
via `rawForwardStorReq?`. -/
def LiteralForwardPermitted (spec : LSNSpec) (t : ℕ) (v u : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) : Prop :=
  u ≠ v ∧ (spec.graph.links v u).active t = true ∧
    (1 ≤ y.nextVnf.val → ∃ req, rawForwardStorReq? y = some req ∧ req ≤ (states u).storAvail)

/-- Characterization of `LiteralForwardPermitted`. -/
@[grind =]
lemma literalForwardPermitted_iff (spec : LSNSpec) (t : ℕ) (v u : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    LiteralForwardPermitted spec t v u states y ↔
      u ≠ v ∧ (spec.graph.links v u).active t = true ∧
        (1 ≤ y.nextVnf.val →
          ∃ req, rawForwardStorReq? y = some req ∧ req ≤ (states u).storAvail) := by rfl

/-- Finite set $\mathbb{A}_v(\mathbf{y})$ of permitted sub-actions for request `y` on satellite
`v` at slot `t` under `states`. -/
def availableActions (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    Finset (SatSubAction spec.satCount) :=
  Finset.univ.filter (fun a ↦ decide (SubActionPermitted spec t v states y a))

/-- Unfolding formula for `availableActions`. -/
lemma availableActions_def (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    availableActions spec t v states y =
      Finset.univ.filter (fun a ↦ decide (SubActionPermitted spec t v states y a)) := by rfl

/-- Membership characterization for `availableActions`. -/
@[simp, grind =]
lemma mem_availableActions_iff (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) :
    a ∈ availableActions spec t v states y ↔ SubActionPermitted spec t v states y a := by
  simp [availableActions_def spec t v states y]

/-- `reject` is always in `availableActions`. -/
lemma reject_mem_availableActions (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    .reject ∈ availableActions spec t v states y := by
  simp [mem_availableActions_iff spec t v states y]

/-- Self-stall `transfer v` is always in `availableActions`. -/
lemma transfer_self_mem_availableActions (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    .transfer v ∈ availableActions spec t v states y := by
  simp [mem_availableActions_iff spec t v states y]

/-- The available action set $\mathbb{A}_v(\mathbf{y})$ is always nonempty. -/
lemma availableActions_nonempty (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    (availableActions spec t v states y).Nonempty :=
  ⟨.reject, reject_mem_availableActions spec t v states y⟩

/-- For $t \ge 1$, `availableActions` depends on `t` only via `periodSlot`. -/
lemma availableActions_eq_periodSlot (spec : LSNSpec) {t : ℕ} (ht : 1 ≤ t)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    availableActions spec t v states y =
      availableActions spec (periodSlot (networkPeriod spec.graph) t) v states y := by
  ext a
  simp only [mem_availableActions_iff spec _ v states y]
  cases a with
  | transfer u =>
      by_cases huv : u = v
      · simp [huv]
      · simp only [subActionPermitted_transfer_ne _ _ huv]
        rw [islActive_periodSlot spec.graph v u ht]
  | execute => rfl
  | reject => rfl

/-- For $t \ge 1$, `availableActions` is invariant under shifting by `networkPeriod`. -/
lemma availableActions_add_networkPeriod (spec : LSNSpec) {t : ℕ} (ht : 1 ≤ t)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    availableActions spec (t + networkPeriod spec.graph) v states y =
      availableActions spec t v states y := by
  rw [availableActions_eq_periodSlot spec (by omega) v states y,
    periodSlot_add (networkPeriod_pos spec.graph) ht,
    ← availableActions_eq_periodSlot spec ht v states y]

/-- Boolean action filter matching ISL activity and local VNF cache membership. -/
def algo1Check (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount) (y : MAQLRequest spec) :
    SatSubAction spec.satCount → Bool
  | .transfer u => if u = v then true else (spec.graph.links v u).active t
  | .execute =>
      if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
        decide ((spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v)
      else false
  | .reject => true

/-- Action set constructed from ISL activity and local VNF cache membership without forwarding
storage or execution computational resource guards. -/
def algo1AvailableActions (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (y : MAQLRequest spec) : Finset (SatSubAction spec.satCount) :=
  Finset.univ.filter (fun a ↦ algo1Check spec t v y a = true)

/-- Membership characterization for `algo1AvailableActions`. -/
@[grind =]
lemma mem_algo1AvailableActions_iff (spec : LSNSpec) (t : ℕ) (v : Fin spec.satCount)
    (y : MAQLRequest spec) (a : SatSubAction spec.satCount) :
    a ∈ algo1AvailableActions spec t v y ↔
      match a with
      | .transfer u => u = v ∨ (spec.graph.links v u).active t = true
      | .execute =>
          ∃ h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length,
            (spec.chains y.sfc).vnfs[y.nextVnf.val]'h ∈ spec.cached v
      | .reject => True := by
  rw [algo1AvailableActions, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  cases a with
  | transfer u => dsimp only [algo1Check]; by_cases huv : u = v <;> simp [huv]
  | execute =>
      dsimp only [algo1Check]
      by_cases h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length <;> simp [h]
  | reject => dsimp only [algo1Check]; simp

/-- Every permitted action in `availableActions` belongs to `algo1AvailableActions`. -/
lemma availableActions_subset_algo1AvailableActions (spec : LSNSpec) (t : ℕ)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    availableActions spec t v states y ⊆ algo1AvailableActions spec t v y := by
  intro a ha
  rw [mem_availableActions_iff] at ha; rw [mem_algo1AvailableActions_iff]
  cases a with
  | transfer u =>
      by_cases huv : u = v
      · left; exact huv
      · right; rw [subActionPermitted_transfer_ne _ _ huv] at ha; exact ha.1
  | execute => rcases (subActionPermitted_execute _ _ _ _ _).mp ha with ⟨h, hc, _⟩; exact ⟨h, hc⟩
  | reject => trivial

end ForwardingAndActions

section Costs

/-- Repaired instant cost $c_v(\mathbf{y}, a)$ incurred when satellite `v` applies sub-action `a`
to request `y` under satellite states `states`. -/
noncomputable def instantCost (spec : LSNSpec) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    SatSubAction spec.satCount → ℝ
  | .transfer u =>
      if u = v then 1
      else if forwardedStorReq y ≤ (states u).storAvail then 1 else spec.penaltyCost
  | .execute =>
      if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
        ((spec.chains y.sfc).execTime ⟨y.nextVnf.val, h⟩ v : ℝ)
      else spec.penaltyCost
  | .reject => spec.penaltyCost

/-- Stalling (`transfer v`) always incurs instant cost $1$. -/
@[simp, grind =]
lemma instantCost_transfer_self (spec : LSNSpec) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    instantCost spec v states y (.transfer v) = 1 := by
  rw [show instantCost spec v states y (.transfer v) = 1 from by simp [instantCost]]

/-- Forwarding (`transfer u`, `u ≠ v`) costs $1$ if receiver storage suffices and `penaltyCost`
otherwise. -/
@[simp, grind =]
lemma instantCost_transfer_ne (spec : LSNSpec) {v u : Fin spec.satCount} (huv : u ≠ v)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    instantCost spec v states y (.transfer u) =
      if forwardedStorReq y ≤ (states u).storAvail then 1 else spec.penaltyCost := by
  rw [show instantCost spec v states y (.transfer u) =
      if forwardedStorReq y ≤ (states u).storAvail then 1 else spec.penaltyCost from by
    simp [instantCost, huv]]

/-- Permitted forwarding always incurs instant cost $1$. -/
lemma instantCost_transfer_of_permitted (spec : LSNSpec) (t : ℕ) {v u : Fin spec.satCount}
    (huv : u ≠ v) (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (hperm : SubActionPermitted spec t v states y (.transfer u)) :
    instantCost spec v states y (.transfer u) = 1 := by
  rw [subActionPermitted_transfer_ne spec t huv states y] at hperm
  rw [instantCost_transfer_ne spec huv states y, ite_eq_left hperm.2]

/-- Executing VNF `y.nextVnf` (when not all VNFs are finished) incurs its execution duration. -/
@[simp, grind =]
lemma instantCost_execute_of_lt (spec : LSNSpec) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length) :
    instantCost spec v states y .execute =
      ((spec.chains y.sfc).execTime ⟨y.nextVnf.val, h⟩ v : ℝ) := by
  rw [show instantCost spec v states y .execute =
      ((spec.chains y.sfc).execTime ⟨y.nextVnf.val, h⟩ v : ℝ) from by simp [instantCost, h]]

/-- Rejecting a request always incurs `spec.penaltyCost`. -/
@[simp, grind =]
lemma instantCost_reject (spec : LSNSpec) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) :
    instantCost spec v states y .reject = spec.penaltyCost := by rfl

/-- Literal forwarding cost formula using `rawForwardStorReq` ($g^{h_i}_{f_i}$). -/
noncomputable def rawForwardCost (spec : LSNSpec) (u : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec) : ℝ :=
  if rawForwardStorReq y ≤ (states u).storAvail then 1 else spec.penaltyCost

/-- Maximum VNF execution duration of a `ServiceChain` across all positions and satellites. -/
def ServiceChain.maxExecTime {V F_cnt : ℕ} (hV : 0 < V) (chain : ServiceChain V F_cnt) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, chain.length_pos⟩⟩) fun f ↦
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hV⟩⟩) fun v ↦ chain.execTime f v

/-- Maximum VNF execution duration across all SFCs, VNFs, and satellites in `spec`. -/
def LSNSpec.maxExecTime (spec : LSNSpec) : ℕ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, spec.sfcCount_pos⟩⟩)
    fun h ↦ (spec.chains h).maxExecTime spec.satCount_pos

/-- Every VNF execution duration in `spec` is bounded above by `spec.maxExecTime`. -/
lemma LSNSpec.execTime_le_maxExecTime (spec : LSNSpec) (h : Fin spec.sfcCount)
    (f : Fin (spec.chains h).vnfs.length) (v : Fin spec.satCount) :
    (spec.chains h).execTime f v ≤ spec.maxExecTime := by
  have h1 : (spec.chains h).execTime f v ≤ (spec.chains h).maxExecTime spec.satCount_pos :=
    le_trans (Finset.le_sup' (fun v' ↦ (spec.chains h).execTime f v') (Finset.mem_univ v))
      (Finset.le_sup' (fun f' ↦ Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, spec.satCount_pos⟩⟩)
        (fun v' ↦ (spec.chains h).execTime f' v')) (Finset.mem_univ f))
  exact le_trans h1 (Finset.le_sup' (fun h' ↦ (spec.chains h').maxExecTime spec.satCount_pos)
    (Finset.mem_univ h))

/-- Every `instantCost` value is nonnegative provided `0 ≤ spec.penaltyCost`. -/
lemma instantCost_nonneg (spec : LSNSpec) (hCp : 0 ≤ spec.penaltyCost) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) : 0 ≤ instantCost spec v states y a := by
  cases a with
  | transfer u =>
      by_cases huv : u = v
      · rw [huv, instantCost_transfer_self spec v states y]; norm_num
      · rw [instantCost_transfer_ne spec huv states y]; split_ifs <;> linarith
  | execute => simp only [instantCost]; split_ifs <;> [positivity; exact hCp]
  | reject => exact hCp

/-- Every `instantCost` value is at most `max 1 (max spec.penaltyCost spec.maxExecTime)`. -/
lemma instantCost_le (spec : LSNSpec) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec) (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) :
    instantCost spec v states y a ≤ max 1 (max spec.penaltyCost (spec.maxExecTime : ℝ)) := by
  cases a with
  | transfer u =>
      simp only [instantCost]
      split_ifs
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
  | execute =>
      simp only [instantCost]
      split_ifs with h
      · have hex : ((spec.chains y.sfc).execTime ⟨y.nextVnf.val, h⟩ v : ℝ) ≤
            (spec.maxExecTime : ℝ) := by
          exact_mod_cast spec.execTime_le_maxExecTime y.sfc ⟨y.nextVnf.val, h⟩ v
        exact le_trans hex (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
  | reject => exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- Total discounted buffer cost $C_v(\mathbf{s}_v, \mathbf{a}_v) =
\sum_i \gamma^{\hat{t}_i + 1} c_v(\mathbf{y}_i, a_i)$. -/
noncomputable def agentTotalCost (spec : LSNSpec) (γ : ℝ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec)
    (actions : Fin (states v).buffer.length → SatSubAction spec.satCount) : ℝ :=
  ∑ i : Fin (states v).buffer.length,
    γ ^ ((states v).buffer[i].initSlot + 1) *
      instantCost spec v states (states v).buffer[i] (actions i)

/-- Unfolding formula for `agentTotalCost`. -/
lemma agentTotalCost_def (spec : LSNSpec) (γ : ℝ) (v : Fin spec.satCount)
    (states : Fin spec.satCount → AgentState spec)
    (actions : Fin (states v).buffer.length → SatSubAction spec.satCount) :
    agentTotalCost spec γ v states actions =
      ∑ i : Fin (states v).buffer.length,
        γ ^ ((states v).buffer[i].initSlot + 1) *
          instantCost spec v states (states v).buffer[i] (actions i) := by rfl

/-- `agentTotalCost` is nonnegative whenever `0 ≤ γ` and `0 ≤ spec.penaltyCost`. -/
lemma agentTotalCost_nonneg (spec : LSNSpec) {γ : ℝ} (hγ : 0 ≤ γ) (hCp : 0 ≤ spec.penaltyCost)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec)
    (actions : Fin (states v).buffer.length → SatSubAction spec.satCount) :
    0 ≤ agentTotalCost spec γ v states actions :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (pow_nonneg hγ _) (instantCost_nonneg spec hCp v states _ _)

/-- Linear upper bound on `agentTotalCost` in terms of buffer length when $\gamma \in [0, 1]$. -/
lemma agentTotalCost_le_card_mul (spec : LSNSpec) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 1)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec)
    (actions : Fin (states v).buffer.length → SatSubAction spec.satCount) :
    agentTotalCost spec γ v states actions ≤
      ((states v).buffer.length : ℝ) * max 1 (max spec.penaltyCost (spec.maxExecTime : ℝ)) := by
  let M : ℝ := max 1 (max spec.penaltyCost (spec.maxExecTime : ℝ))
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  rw [agentTotalCost_def]
  calc
    ∑ i : Fin (states v).buffer.length,
        γ ^ ((states v).buffer[i].initSlot + 1) *
          instantCost spec v states (states v).buffer[i] (actions i)
      ≤ ∑ _i : Fin (states v).buffer.length, M := by
          refine Finset.sum_le_sum fun i _ ↦ le_trans
            (mul_le_mul_of_nonneg_left (instantCost_le spec v states _ _) (pow_nonneg hγ.1 _))
            (by simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hγ.1 hγ.2) hM)
    _ = ((states v).buffer.length : ℝ) * M := by simp

private lemma sum_fin_pow_succ_mul (γ : ℝ) (n : ℕ) :
    (∑ i : Fin n, γ ^ (i.val + 1)) * (1 - γ) = γ * (1 - γ ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, add_mul, ih]
      ring

/-- Geometric-series upper bound on `agentTotalCost` for timestamp-ordered buffers when
$\gamma \in [0, 1)$. -/
lemma agentTotalCost_le_geom (spec : LSNSpec) {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (v : Fin spec.satCount) (states : Fin spec.satCount → AgentState spec)
    (hord : IsTimestampOrdered (states v).buffer)
    (actions : Fin (states v).buffer.length → SatSubAction spec.satCount) :
    agentTotalCost spec γ v states actions ≤
      max 1 (max spec.penaltyCost (spec.maxExecTime : ℝ)) * (γ / (1 - γ)) := by
  let M : ℝ := max 1 (max spec.penaltyCost (spec.maxExecTime : ℝ))
  have hM : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hsum_le : ∑ i : Fin (states v).buffer.length, γ ^ (i.val + 1) ≤ γ / (1 - γ) := by
    rw [le_div_iff₀ h1γ, sum_fin_pow_succ_mul]
    exact mul_le_of_le_one_right hγ.1 (sub_le_self 1 (pow_nonneg hγ.1 _))
  rw [agentTotalCost_def]
  calc
    ∑ i : Fin (states v).buffer.length,
        γ ^ ((states v).buffer[i].initSlot + 1) *
          instantCost spec v states (states v).buffer[i] (actions i)
      ≤ ∑ i : Fin (states v).buffer.length, γ ^ (i.val + 1) * M := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpow_mono := pow_le_pow_of_le_one hγ.1 hγ.2.le
            (Nat.succ_le_succ (hord.index_le_initSlot i.val i.isLt))
          exact le_trans
            (mul_le_mul_of_nonneg_left (instantCost_le spec v states _ _) (pow_nonneg hγ.1 _))
            (mul_le_mul_of_nonneg_right hpow_mono hM)
    _ = (∑ i : Fin (states v).buffer.length, γ ^ (i.val + 1)) * M := by rw [← Finset.sum_mul]
    _ ≤ (γ / (1 - γ)) * M := mul_le_mul_of_nonneg_right hsum_le hM
    _ = M * (γ / (1 - γ)) := mul_comm _ _

end Costs

section StorageErratumSeparation

/-- Computable SFC specification `[0, 1]` with `g = ![3, 1]` used in `storErrLSNSpec`. -/
def storErrChains : Fin 1 → ServiceChain 2 2 := fun _ ↦
  { vnfs := [0, 1], vnfs_nonempty := by decide, delayTol := 10, delayTol_pos := by decide
    compReq := ![5, 4], storReq := ![3, 1], execTime := fun _ _ ↦ 1
    execTime_pos := fun _ _ ↦ by decide }

/-- Computable always-active $2$-satellite graph used in `storErrLSNSpec`. -/
def storErrGraph : LSNLinkGraph 2 where
  links := fun _ _ ↦ selfLink
  diag_active := fun _ _ ↦ rfl
  symm_active := fun _ _ _ ↦ rfl

/-- Two-satellite LSN specification with SFC `[0, 1]` and storage demands `g = ![3, 1]` separating
repaired forwarding storage requirements from the literal source indexing. -/
noncomputable def storErrLSNSpec : LSNSpec where
  satCount := 2
  satCount_pos := by decide
  vnfCount := 2
  vnfCount_pos := by decide
  sfcCount := 1
  sfcCount_pos := by decide
  compCap := fun _ ↦ 10
  storCap := fun _ ↦ 10
  graph := storErrGraph
  chains := storErrChains
  cached := fun v ↦ if v = 0 then {0} else {1}
  reqProb := 9 / 10
  requesterProb := fun _ ↦ 1 / 2
  sfcProb := fun _ ↦ 1
  penaltyCost := 100

/-- `storErrLSNSpec` satisfies `IsArrivalDist`. -/
lemma isArrivalDist_storErrLSNSpec : IsArrivalDist storErrLSNSpec := by
  rw [isArrivalDist_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [storErrLSNSpec]; norm_num
  · dsimp only [storErrLSNSpec]; norm_num
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [storErrLSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1; simp
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [storErrLSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 1, (1 : ℝ) = 1; simp

/-- Receiver states with $2$ available storage units on both satellites in `storErrLSNSpec`. -/
noncomputable def storErrStates : Fin storErrLSNSpec.satCount → AgentState storErrLSNSpec :=
  fun _ ↦ ⟨10, 2, []⟩

/-- Request at 1-based stage $f_i = 2$ (post-first-VNF output of size $g^1_1 = 3$). -/
noncomputable def storErrReqAtTwo : MAQLRequest storErrLSNSpec :=
  ⟨⟨0, by dsimp [storErrLSNSpec]; decide⟩, ⟨0, by dsimp [storErrLSNSpec]; decide⟩,
    ⟨1, by dsimp [storErrLSNSpec, storErrChains]; decide⟩, 1⟩

/-- Request at 1-based stage $f_i = 3 = l_1 + 1$ (all VNFs executed, output size $g^1_2 = 1$). -/
noncomputable def storErrReqAtEnd : MAQLRequest storErrLSNSpec :=
  ⟨⟨0, by dsimp [storErrLSNSpec]; decide⟩, ⟨0, by dsimp [storErrLSNSpec]; decide⟩,
    ⟨2, by dsimp [storErrLSNSpec, storErrChains]; decide⟩, 1⟩

/-- Concrete separation at $f_i = 2$ on SFC `[0, 1]` with `g = ![3, 1]` and receiver storage $2$:
repaired `forwardedStorReq` equals $3$ (forwarding infeasible, cost $C_p = 100$), whereas literal
`rawForwardStorReq` equals $1$ (falsely permitted, cost $1$). -/
theorem storErr_separation_at_two :
    forwardedStorReq storErrReqAtTwo = 3 ∧
    rawForwardStorReq? storErrReqAtTwo = some 1 ∧
    rawForwardStorReq storErrReqAtTwo = 1 ∧
    ¬ SubActionPermitted storErrLSNSpec 1 0 storErrStates storErrReqAtTwo (.transfer 1) ∧
    LiteralForwardPermitted storErrLSNSpec 1 0 1 storErrStates storErrReqAtTwo ∧
    instantCost storErrLSNSpec 0 storErrStates storErrReqAtTwo (.transfer 1) = 100 ∧
    rawForwardCost storErrLSNSpec 1 storErrStates storErrReqAtTwo = 1 := by
  have h1 : forwardedStorReq storErrReqAtTwo = 3 := by
    rw [forwardedStorReq_succ (k := 0) rfl]
    change (storErrChains 0).storReq ⟨0, by decide⟩ = 3; rfl
  have h2 : rawForwardStorReq? storErrReqAtTwo = some 1 := by
    rw [rawForwardStorReq?_of_lt (by change 1 < (storErrChains 0).vnfs.length; decide)]
    change some ((storErrChains 0).storReq ⟨1, by decide⟩) = some 1; rfl
  have h3 : rawForwardStorReq storErrReqAtTwo = 1 := by rw [rawForwardStorReq_def, h2]; rfl
  have hne : (1 : Fin storErrLSNSpec.satCount) ≠ 0 := by decide
  have h4 : ¬ SubActionPermitted storErrLSNSpec 1 0 storErrStates storErrReqAtTwo
      (.transfer 1) := by
    rw [subActionPermitted_transfer_ne _ _ hne]
    rintro ⟨_, hle⟩; rw [h1] at hle
    have hstor : (storErrStates 1).storAvail = 2 := rfl; omega
  have h5 : LiteralForwardPermitted storErrLSNSpec 1 0 1 storErrStates storErrReqAtTwo := by
    rw [literalForwardPermitted_iff]
    refine ⟨hne, rfl, fun _ ↦ ⟨1, h2, ?_⟩⟩
    have hstor : (storErrStates 1).storAvail = 2 := rfl; omega
  have h6 : instantCost storErrLSNSpec 0 storErrStates storErrReqAtTwo (.transfer 1) = 100 := by
    rw [instantCost_transfer_ne _ hne, h1]
    have hstor : (storErrStates 1).storAvail = 2 := rfl
    rw [hstor]; norm_num [storErrLSNSpec]
  have h7 : rawForwardCost storErrLSNSpec 1 storErrStates storErrReqAtTwo = 1 := by
    rw [rawForwardCost, h3]; have hstor : (storErrStates 1).storAvail = 2 := rfl
    rw [hstor]; simp
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- At $f_i = l_1 + 1 = 3$, `rawForwardStorReq?` is out of bounds (`none`), while repaired
`forwardedStorReq` returns $g^1_2 = 1$. -/
theorem storErr_end_out_of_bounds :
    storErrReqAtEnd.allExecuted ∧
    rawForwardStorReq? storErrReqAtEnd = none ∧
    forwardedStorReq storErrReqAtEnd = 1 ∧
    SubActionPermitted storErrLSNSpec 1 0 storErrStates storErrReqAtEnd (.transfer 1) ∧
    ¬ LiteralForwardPermitted storErrLSNSpec 1 0 1 storErrStates storErrReqAtEnd := by
  have hall : storErrReqAtEnd.allExecuted := by
    rw [MAQLRequest.allExecuted_iff]
    change 2 = (storErrChains 0).vnfs.length; rfl
  have hnone := (rawForwardStorReq?_eq_none_iff storErrReqAtEnd).mpr hall
  have hfwd : forwardedStorReq storErrReqAtEnd = 1 := by
    rw [forwardedStorReq_succ (k := 1) rfl]
    change (storErrChains 0).storReq ⟨1, by decide⟩ = 1; rfl
  have hne : (1 : Fin storErrLSNSpec.satCount) ≠ 0 := by decide
  have hperm : SubActionPermitted storErrLSNSpec 1 0 storErrStates storErrReqAtEnd
      (.transfer 1) := by
    rw [subActionPermitted_transfer_ne _ _ hne]
    refine ⟨rfl, ?_⟩; rw [hfwd]
    have hstor : (storErrStates 1).storAvail = 2 := rfl; omega
  have hlit : ¬ LiteralForwardPermitted storErrLSNSpec 1 0 1 storErrStates storErrReqAtEnd := by
    rw [literalForwardPermitted_iff]
    rintro ⟨_, _, hreq⟩
    rcases hreq (by change 1 ≤ 2; omega) with ⟨_, hsome, _⟩
    rw [hnone] at hsome; cases hsome
  exact ⟨hall, hnone, hfwd, hperm, hlit⟩

/-- In `storErrLSNSpec`, `algo1AvailableActions` includes forwarding to satellite `1` despite
insufficient receiver storage (`2 < 3`), whereas `availableActions` excludes it. -/
lemma storErr_algo1_includes_infeasible_forward :
    .transfer 1 ∈ algo1AvailableActions storErrLSNSpec 1 0 storErrReqAtTwo ∧
    .transfer 1 ∉ availableActions storErrLSNSpec 1 0 storErrStates storErrReqAtTwo :=
  ⟨(mem_algo1AvailableActions_iff _ _ _ _ _).mpr (Or.inr rfl),
   fun hm ↦ storErr_separation_at_two.2.2.2.1 ((mem_availableActions_iff _ _ _ _ _ _).mp hm)⟩

end StorageErratumSeparation

section CooperativeQTable

/-- Next request state $\mathbf{y}'$ produced after applying sub-action `a` to `y`. -/
def nextRequestState {spec : LSNSpec} (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) : MAQLRequest spec :=
  match a with
  | .execute =>
      if h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length then
        { y with nextVnf := ⟨y.nextVnf.val + 1, Nat.succ_lt_succ h⟩ }
      else y
  | .transfer _ => y
  | .reject => y

/-- Transferring leaves `y` unchanged. -/
@[simp, grind =]
lemma nextRequestState_transfer {spec : LSNSpec} (y : MAQLRequest spec)
    (u : Fin spec.satCount) : nextRequestState y (.transfer u) = y := by rfl

/-- Rejecting leaves `y` unchanged. -/
@[simp, grind =]
lemma nextRequestState_reject {spec : LSNSpec} (y : MAQLRequest spec) :
    nextRequestState y .reject = y := by rfl

/-- Executing an uncompleted VNF increments `nextVnf.val` and `oneBasedNextVnf` by $1$. -/
lemma nextRequestState_execute_of_lt {spec : LSNSpec} (y : MAQLRequest spec)
    (h : y.nextVnf.val < (spec.chains y.sfc).vnfs.length) :
    (nextRequestState y .execute).nextVnf.val = y.nextVnf.val + 1 ∧
    (nextRequestState y .execute).oneBasedNextVnf = y.oneBasedNextVnf + 1 := by
  have heq : nextRequestState y .execute =
      { y with nextVnf := ⟨y.nextVnf.val + 1, Nat.succ_lt_succ h⟩ } := by
    dsimp only [nextRequestState]; split_ifs; rfl
  have h1 : (nextRequestState y .execute).nextVnf.val = y.nextVnf.val + 1 := by rw [heq]
  exact ⟨h1, by rw [MAQLRequest.oneBasedNextVnf_def, MAQLRequest.oneBasedNextVnf_def, h1]⟩

/-- Per-satellite Q-table collection indexed by `(v, ζ, y, a)` together with row population
flags and initial fallback value $Q_{\mathrm{init}}$. -/
structure QTableSpec (spec : LSNSpec) where
  /-- Learned Q-value $Q_v^{(\zeta)}(\mathbf{y}, a)$. -/
  qVal : Fin spec.satCount → ℕ → MAQLRequest spec → SatSubAction spec.satCount → ℝ
  /-- Whether satellite `v` has populated the row for `(ζ, y)`. -/
  populated : Fin spec.satCount → ℕ → MAQLRequest spec → Bool
  /-- Default value $Q_{\mathrm{init}}$ shared when a receiving satellite's row is unpopulated. -/
  qInit : ℝ

/-- Minimum of `f` over a nonempty finite set `A` of satellite sub-actions. -/
noncomputable def minOverAvailable {V : ℕ} (A : Finset (SatSubAction V)) (hA : A.Nonempty)
    (f : SatSubAction V → ℝ) : ℝ :=
  (A.image f).min' (hA.image f)

/-- Every element `a ∈ A` bounds `minOverAvailable A hA f` from above. -/
lemma minOverAvailable_le {V : ℕ} (A : Finset (SatSubAction V)) (hA : A.Nonempty)
    (f : SatSubAction V → ℝ) {a : SatSubAction V} (ha : a ∈ A) :
    minOverAvailable A hA f ≤ f a :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem f ha)

/-- A lower bound on `f` over `A` bounds `minOverAvailable A hA f` from below. -/
lemma le_minOverAvailable {V : ℕ} (A : Finset (SatSubAction V)) (hA : A.Nonempty)
    (f : SatSubAction V → ℝ) {r : ℝ} (hr : ∀ a ∈ A, r ≤ f a) :
    r ≤ minOverAvailable A hA f := by
  refine Finset.le_min' (A.image f) (hA.image f) r ?_
  intro x hx; rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact hr a ha

/-- Repaired cooperative target Q-value $\hat{Q}$ querying $w = u$ (or $Q_{\mathrm{init}}$ if
unpopulated) when forwarding to $u \ne v$, and $w = v$ otherwise. -/
noncomputable def sharedMinQ {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) (a : SatSubAction spec.satCount) : ℝ :=
  let ζ := periodSlot (networkPeriod spec.graph) t
  let y' := nextRequestState y a
  match a with
  | .transfer u =>
      if u ≠ v ∧ ¬ qt.populated u ζ y' then qt.qInit
      else minOverAvailable (availableActions spec t u states y')
        (availableActions_nonempty spec t u states y') (fun a' ↦ qt.qVal u ζ y' a')
  | _ =>
      minOverAvailable (availableActions spec t v states y')
        (availableActions_nonempty spec t v states y') (fun a' ↦ qt.qVal v ζ y' a')

/-- `sharedMinQ` when forwarding to a populated neighbor `u` (or self). -/
lemma sharedMinQ_forward_populated {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    {v u : Fin spec.satCount} (y : MAQLRequest spec)
    (hpop : qt.populated u (periodSlot (networkPeriod spec.graph) t) y = true) :
    sharedMinQ t states qt v y (.transfer u) =
      minOverAvailable (availableActions spec t u states y)
        (availableActions_nonempty spec t u states y)
        (fun a' ↦ qt.qVal u (periodSlot (networkPeriod spec.graph) t) y a') := by
  have _ := qt.qVal
  have _ := y.sfc
  simp [sharedMinQ, hpop]

/-- `sharedMinQ` when forwarding to an unpopulated neighbor `u ≠ v`. -/
lemma sharedMinQ_forward_unpopulated {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    {v u : Fin spec.satCount} (huv : u ≠ v) (y : MAQLRequest spec)
    (hpop : qt.populated u (periodSlot (networkPeriod spec.graph) t) y = false) :
    sharedMinQ t states qt v y (.transfer u) = qt.qInit := by
  have _ := qt.qInit
  have _ := y.sfc
  simp [sharedMinQ, huv, hpop]

/-- Literal target expression from the source equation, minimizing over $\mathbb{A}_w(\mathbf{y}')$
but indexing $Q_v^{(\zeta)}$ even when $w = u \ne v$. -/
noncomputable def literalSelfTableHatQ {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) (a : SatSubAction spec.satCount) : ℝ :=
  let ζ := periodSlot (networkPeriod spec.graph) t
  let y' := nextRequestState y a
  let w := match a with | .transfer u => u | _ => v
  minOverAvailable (availableActions spec t w states y')
    (availableActions_nonempty spec t w states y') (fun a' ↦ qt.qVal v ζ y' a')

/-- On non-forwarding actions, `sharedMinQ` agrees with `literalSelfTableHatQ`. -/
lemma sharedMinQ_eq_literalSelfTableHatQ_local {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) {a : SatSubAction spec.satCount}
    (hnotfwd : ¬ a.IsForward v) :
    sharedMinQ t states qt v y a = literalSelfTableHatQ t states qt v y a := by
  cases a with
  | transfer u =>
      have huv : u = v := by by_contra hne; exact hnotfwd ⟨u, hne, rfl⟩
      subst huv
      dsimp only [sharedMinQ, literalSelfTableHatQ]
      simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  | execute => rfl
  | reject => rfl

/-- Counterexample in the populated regime proving `sharedMinQ ≠ literalSelfTableHatQ`. -/
theorem sharedMinQ_ne_literalSelfTableHatQ_populated :
    let states : Fin ex1LSNSpec.satCount → AgentState ex1LSNSpec := fun _ ↦ ⟨2, 2, []⟩
    let qt : QTableSpec ex1LSNSpec :=
      { qVal := fun w _ _ _ ↦ if w = 0 then 10 else 3
        populated := fun _ _ _ ↦ true, qInit := 0 }
    let y : MAQLRequest ex1LSNSpec := ⟨0, 0, ⟨0, Nat.zero_lt_succ _⟩, 1⟩
    sharedMinQ 1 states qt 0 y (.transfer 1) = 3 ∧
    literalSelfTableHatQ 1 states qt 0 y (.transfer 1) = 10 ∧
    sharedMinQ 1 states qt 0 y (.transfer 1) ≠
      literalSelfTableHatQ 1 states qt 0 y (.transfer 1) := by
  intro states qt y
  have h10 : (1 : Fin ex1LSNSpec.satCount) ≠ 0 := by decide
  have hs : sharedMinQ 1 states qt 0 y (.transfer 1) = 3 := by
    rw [sharedMinQ_forward_populated 1 states qt y rfl]
    apply le_antisymm
    · refine le_trans (minOverAvailable_le _ _ _ (reject_mem_availableActions _ _ _ _ _)) ?_
      simp [qt, h10]
    · refine le_minOverAvailable _ _ _ fun a _ ↦ ?_; simp [qt, h10]
  have hl : literalSelfTableHatQ 1 states qt 0 y (.transfer 1) = 10 := by
    change minOverAvailable (availableActions ex1LSNSpec 1 1 states y)
      (availableActions_nonempty ex1LSNSpec 1 1 states y) _ = 10
    apply le_antisymm
    · refine le_trans (minOverAvailable_le _ _ _ (reject_mem_availableActions _ _ _ _ _)) ?_
      simp [qt]
    · refine le_minOverAvailable _ _ _ fun a _ ↦ ?_; simp [qt]
  refine ⟨hs, hl, ?_⟩; rw [hs, hl]; norm_num

/-- Counterexample in the unpopulated regime proving `sharedMinQ ≠ literalSelfTableHatQ`. -/
theorem sharedMinQ_ne_literalSelfTableHatQ_unpopulated :
    let states : Fin ex1LSNSpec.satCount → AgentState ex1LSNSpec := fun _ ↦ ⟨2, 2, []⟩
    let qt : QTableSpec ex1LSNSpec :=
      { qVal := fun w _ _ _ ↦ if w = 0 then 10 else 3
        populated := fun _ _ _ ↦ false, qInit := 0 }
    let y : MAQLRequest ex1LSNSpec := ⟨0, 0, ⟨0, Nat.zero_lt_succ _⟩, 1⟩
    sharedMinQ 1 states qt 0 y (.transfer 1) = 0 ∧
    literalSelfTableHatQ 1 states qt 0 y (.transfer 1) = 10 ∧
    sharedMinQ 1 states qt 0 y (.transfer 1) ≠
      literalSelfTableHatQ 1 states qt 0 y (.transfer 1) := by
  intro states qt y
  have h10 : (1 : Fin ex1LSNSpec.satCount) ≠ 0 := by decide
  have hs := sharedMinQ_forward_unpopulated 1 states qt h10 y rfl
  have hl : literalSelfTableHatQ 1 states qt 0 y (.transfer 1) = 10 := by
    change minOverAvailable (availableActions ex1LSNSpec 1 1 states y)
      (availableActions_nonempty ex1LSNSpec 1 1 states y) _ = 10
    apply le_antisymm
    · refine le_trans (minOverAvailable_le _ _ _ (reject_mem_availableActions _ _ _ _ _)) ?_
      simp [qt]
    · refine le_minOverAvailable _ _ _ fun a _ ↦ ?_; simp [qt]
  refine ⟨hs, hl, ?_⟩; rw [hs, hl]; norm_num

/-- Convex-combination Q-value update $(1 - \lambda) q + \lambda \cdot \mathrm{target}$. -/
def maqlQUpdate (q target rate : ℝ) : ℝ := (1 - rate) * q + rate * target

/-- Unfolding formula for `maqlQUpdate`. -/
lemma maqlQUpdate_def (q target rate : ℝ) :
    maqlQUpdate q target rate = (1 - rate) * q + rate * target := by rfl

/-- At $\lambda = 0$, `maqlQUpdate` preserves `q`. -/
@[simp, grind =]
lemma maqlQUpdate_zero (q target : ℝ) : maqlQUpdate q target 0 = q := by simp [maqlQUpdate]

/-- At $\lambda = 1$, `maqlQUpdate` equals `target`. -/
@[simp, grind =]
lemma maqlQUpdate_one (q target : ℝ) : maqlQUpdate q target 1 = target := by simp [maqlQUpdate]

/-- For $\lambda \in [0, 1]$, `maqlQUpdate` preserves any closed interval `[a, b]`. -/
lemma maqlQUpdate_mem_Icc {q target rate a b : ℝ} (hrate : rate ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc a b) (htarget : target ∈ Set.Icc a b) :
    maqlQUpdate q target rate ∈ Set.Icc a b := by
  rw [maqlQUpdate_def]
  have h1 : 0 ≤ 1 - rate := sub_nonneg.mpr hrate.2
  exact ⟨by nlinarith [hq.1, htarget.1, hrate.1, h1], by nlinarith [hq.2, htarget.2, hrate.1, h1]⟩

/-- Error-contraction identity for `maqlQUpdate` when $\lambda \in [0, 1]$. -/
lemma maqlQUpdate_error_abs (q target : ℝ) {rate : ℝ} (hrate : rate ∈ Set.Icc (0 : ℝ) 1) :
    |maqlQUpdate q target rate - target| = (1 - rate) * |q - target| := by
  have hdiff : maqlQUpdate q target rate - target = (1 - rate) * (q - target) := by
    rw [maqlQUpdate_def]; ring
  rw [hdiff, abs_mul, abs_of_nonneg (sub_nonneg.mpr hrate.2)]

/-- Updated Q-value $Q_v^{(\zeta)}(\mathbf{y}, a)$: returns `spec.penaltyCost` on `reject`, and
the convex-combination update toward `instantCost + disc * sharedMinQ` otherwise. -/
noncomputable def maqlUpdatedQVal {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (rate disc : ℝ) (v : Fin spec.satCount) (y : MAQLRequest spec)
    (a : SatSubAction spec.satCount) : ℝ :=
  let ζ := periodSlot (networkPeriod spec.graph) t
  match a with
  | .reject => spec.penaltyCost
  | _ =>
      maqlQUpdate (qt.qVal v ζ y a)
        (instantCost spec v states y a + disc * sharedMinQ t states qt v y a) rate

/-- On `reject`, `maqlUpdatedQVal` equals `spec.penaltyCost`. -/
@[simp, grind =]
lemma maqlUpdatedQVal_reject {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (rate disc : ℝ) (v : Fin spec.satCount) (y : MAQLRequest spec) :
    maqlUpdatedQVal t states qt rate disc v y .reject = spec.penaltyCost := by rfl

/-- On any non-`reject` action, `maqlUpdatedQVal` equals `maqlQUpdate` toward the target. -/
lemma maqlUpdatedQVal_ne_reject {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (rate disc : ℝ) (v : Fin spec.satCount) (y : MAQLRequest spec)
    {a : SatSubAction spec.satCount} (ha : a ≠ .reject) :
    maqlUpdatedQVal t states qt rate disc v y a =
      maqlQUpdate (qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a)
        (instantCost spec v states y a + disc * sharedMinQ t states qt v y a) rate := by
  have _ := (qt.qVal, y.sfc)
  cases a with | transfer _ => rfl | execute => rfl | reject => exact absurd rfl ha

/-- Error contraction of `maqlUpdatedQVal` toward the Bellman target for `a ≠ .reject`. -/
lemma maqlUpdatedQVal_error_abs {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    {rate : ℝ} (hrate : rate ∈ Set.Icc (0 : ℝ) 1) (disc : ℝ)
    (v : Fin spec.satCount) (y : MAQLRequest spec) {a : SatSubAction spec.satCount}
    (ha : a ≠ .reject) :
    let ζ := periodSlot (networkPeriod spec.graph) t
    let target := instantCost spec v states y a + disc * sharedMinQ t states qt v y a
    |maqlUpdatedQVal t states qt rate disc v y a - target| =
      (1 - rate) * |qt.qVal v ζ y a - target| := by
  rw [maqlUpdatedQVal_ne_reject t states qt rate disc v y ha]
  exact maqlQUpdate_error_abs _ _ hrate

/-- Greedy action achieving $\min_{a \in \mathbb{A}_v(\mathbf{y})} Q_v^{(\zeta)}(\mathbf{y}, a)$
on satellite `v` at slot `t`. -/
noncomputable def maqlBestAction {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) : SatSubAction spec.satCount :=
  Classical.choose
    (Finset.exists_min_image (availableActions spec t v states y)
      (fun a ↦ qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a)
      (availableActions_nonempty spec t v states y))

/-- `maqlBestAction` belongs to `availableActions`. -/
lemma maqlBestAction_mem_availableActions {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) :
    maqlBestAction t states qt v y ∈ availableActions spec t v states y :=
  (Classical.choose_spec
    (Finset.exists_min_image (availableActions spec t v states y)
      (fun a ↦ qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a)
      (availableActions_nonempty spec t v states y))).1

/-- `maqlBestAction` attains the minimum Q-value over `availableActions`. -/
lemma maqlBestAction_le {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) {a : SatSubAction spec.satCount}
    (ha : a ∈ availableActions spec t v states y) :
    qt.qVal v (periodSlot (networkPeriod spec.graph) t) y (maqlBestAction t states qt v y) ≤
      qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a :=
  (Classical.choose_spec
    (Finset.exists_min_image (availableActions spec t v states y)
      (fun a' ↦ qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a')
      (availableActions_nonempty spec t v states y))).2 a ha

/-- The Q-value of `maqlBestAction` equals `minOverAvailable` on `availableActions`. -/
lemma maqlBestAction_qVal_eq_min {spec : LSNSpec} (t : ℕ)
    (states : Fin spec.satCount → AgentState spec) (qt : QTableSpec spec)
    (v : Fin spec.satCount) (y : MAQLRequest spec) :
    qt.qVal v (periodSlot (networkPeriod spec.graph) t) y (maqlBestAction t states qt v y) =
      minOverAvailable (availableActions spec t v states y)
        (availableActions_nonempty spec t v states y)
        (fun a' ↦ qt.qVal v (periodSlot (networkPeriod spec.graph) t) y a') :=
  le_antisymm (le_minOverAvailable _ _ _ fun _ ha ↦ maqlBestAction_le t states qt v y ha)
    (minOverAvailable_le _ _ _ (maqlBestAction_mem_availableActions t states qt v y))

end CooperativeQTable

section ExampleThree

/-- Cross-satellite periodic ISL schedule with period $3$ and active duration $1$ aligned to
slot $3$, so slots $1, 2$ are inactive and slot $3$ is active. -/
def ex3CrossLink : PeriodicLink :=
  periodicWindowLink 3 1 3 (by decide) (by decide)

/-- Three-satellite ISL connectivity graph realizing the worked three-satellite trace. -/
def ex3Graph : LSNLinkGraph 3 where
  links := fun u v ↦ if u = v then selfLink else ex3CrossLink
  diag_active := fun v _ ↦ by simp
  symm_active := fun u v _ ↦ by
    by_cases huv : u = v
    · simp [huv]
    · have hvu : v ≠ u := fun h ↦ huv h.symm
      simp [huv, hvu]

/-- Computable SFC catalog for the worked three-satellite trace (`VNF 2 → VNF 3` and
`VNF 2 → VNF 1 → VNF 3`). -/
def ex3Chains : Fin 2 → ServiceChain 3 5 := fun h ↦
  if h = 0 then
    { vnfs := [1, 2], vnfs_nonempty := by decide, delayTol := 10, delayTol_pos := by decide
      compReq := fun _ ↦ 1, storReq := fun _ ↦ 1, execTime := fun _ _ ↦ 1
      execTime_pos := fun _ _ ↦ by decide }
  else
    { vnfs := [1, 0, 2], vnfs_nonempty := by decide, delayTol := 10, delayTol_pos := by decide
      compReq := fun _ ↦ 1, storReq := fun _ ↦ 1, execTime := fun _ _ ↦ 1
      execTime_pos := fun _ _ ↦ by decide }

/-- Computable cached VNF sets for Satellites 1, 2, 3. -/
def ex3Cached : Fin 3 → Finset (Fin 5) := fun v ↦
  if v = 0 then {2, 4} else if v = 1 then {1, 3} else {0, 2}

/-- Three-satellite LSN specification ($V = 3, F = 5, H = 2$) with SFC 1 (`VNF 2 → VNF 3`),
SFC 2 (`VNF 2 → VNF 1 → VNF 3`), cached sets `{VNF 3, VNF 5}`, `{VNF 2, VNF 4}`,
`{VNF 1, VNF 3}`, unit execution durations, and `ex3Graph`. -/
noncomputable def ex3LSNSpec : LSNSpec where
  satCount := 3
  satCount_pos := by decide
  vnfCount := 5
  vnfCount_pos := by decide
  sfcCount := 2
  sfcCount_pos := by decide
  compCap := fun _ ↦ 4
  storCap := fun _ ↦ 4
  graph := ex3Graph
  chains := ex3Chains
  cached := ex3Cached
  reqProb := 9 / 10
  requesterProb := fun _ ↦ 1 / 3
  sfcProb := fun _ ↦ 1 / 2
  penaltyCost := 100

/-- `ex3LSNSpec` satisfies `IsArrivalDist`. -/
lemma isArrivalDist_ex3LSNSpec : IsArrivalDist ex3LSNSpec := by
  rw [isArrivalDist_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [ex3LSNSpec]; norm_num
  · dsimp only [ex3LSNSpec]; norm_num
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex3LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 3, (1 / 3 : ℝ) = 1; simp
  · rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [ex3LSNSpec]; norm_num, ?_⟩
    change ∑ _ : Fin 2, (1 / 2 : ℝ) = 1; simp

/-- The global connectivity period of `ex3LSNSpec` equals $3$. -/
lemma networkPeriod_ex3LSNSpec : networkPeriod ex3LSNSpec.graph = 3 := by
  apply Nat.dvd_antisymm
  · rw [networkPeriod_def, Finset.lcm_dvd_iff]
    rintro ⟨u, v⟩ _; change (ex3Graph.links u v).period ∣ 3; fin_cases u <;> fin_cases v <;> decide
  · have h := period_dvd_networkPeriod ex3LSNSpec.graph (0 : Fin 3) (2 : Fin 3)
    have h3 : (ex3LSNSpec.graph.links (0 : Fin 3) (2 : Fin 3)).period = 3 := by
      change (ex3Graph.links 0 2).period = 3; decide
    rwa [h3] at h

/-- Request `y₁`: SFC 2 requested by Satellite 1 at slot $1$, awaiting its 1st VNF. -/
noncomputable def ex3Req1 : MAQLRequest ex3LSNSpec :=
  ⟨⟨1, by dsimp [ex3LSNSpec]; decide⟩, ⟨0, by dsimp [ex3LSNSpec]; decide⟩,
    ⟨0, Nat.zero_lt_succ _⟩, 1⟩

/-- Initial request for SFC 1 created on Satellite 2 at slot $2$, awaiting its 1st VNF. -/
noncomputable def ex3Req2Init : MAQLRequest ex3LSNSpec :=
  ⟨⟨0, by dsimp [ex3LSNSpec]; decide⟩, ⟨1, by dsimp [ex3LSNSpec]; decide⟩,
    ⟨0, Nat.zero_lt_succ _⟩, 2⟩

/-- Request `y₂` after Satellite 2 executes $F^1_1$ at slot $2$, now awaiting its 2nd VNF. -/
noncomputable def ex3Req2 : MAQLRequest ex3LSNSpec :=
  nextRequestState ex3Req2Init .execute

/-- Satellite 3's resulting buffer `[y₁, y₂]` at time slot $4$. -/
noncomputable def ex3Sat3Buffer : List (MAQLRequest ex3LSNSpec) := [ex3Req1, ex3Req2]

/-- Agent states at slot $t = 1$: Satellite 1 holds `ex3Req1`. -/
noncomputable def ex3StatesAt1 : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec
  | ⟨0, _⟩ => ⟨4, 4, [ex3Req1]⟩
  | _ => ⟨4, 4, []⟩

/-- Agent states at slot $t = 2$: Satellite 1 holds `ex3Req1`, Satellite 2 holds `ex3Req2Init`. -/
noncomputable def ex3StatesAt2 : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec
  | ⟨0, _⟩ => ⟨4, 4, [ex3Req1]⟩
  | ⟨1, _⟩ => ⟨4, 4, [ex3Req2Init]⟩
  | _ => ⟨4, 4, []⟩

/-- Agent states at slot $t = 3$: Satellite 1 holds `ex3Req1`, Satellite 2 holds `ex3Req2`. -/
noncomputable def ex3StatesAt3 : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec
  | ⟨0, _⟩ => ⟨4, 4, [ex3Req1]⟩
  | ⟨1, _⟩ => ⟨4, 3, [ex3Req2]⟩
  | _ => ⟨4, 4, []⟩

/-- Agent states at slot $t = 4$: Satellite 3 holds `ex3Sat3Buffer = [ex3Req1, ex3Req2]`. -/
noncomputable def ex3StatesAt4 : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec
  | ⟨0, _⟩ => ⟨4, 4, []⟩
  | ⟨1, _⟩ => ⟨4, 4, []⟩
  | _ => ⟨4, 3, ex3Sat3Buffer⟩

private lemma ex3_sat1_cannot_execute (t : ℕ)
    (states : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec) :
    ¬ SubActionPermitted ex3LSNSpec t 0 states ex3Req1 .execute := by
  rw [subActionPermitted_execute]
  rintro ⟨_, hmem, _⟩
  have hvnf : (ex3Chains 1).vnfs[0] = (1 : Fin 5) := rfl
  change (ex3Chains 1).vnfs[0] ∈ ex3Cached 0 at hmem
  rw [hvnf] at hmem
  exact (by decide : (1 : Fin 5) ∉ ex3Cached 0) hmem

private lemma ex3_sat1_actions_of_inactive {t : ℕ}
    (hin1 : (ex3Graph.links 0 1).active t = false)
    (hin2 : (ex3Graph.links 0 2).active t = false)
    (states : Fin ex3LSNSpec.satCount → AgentState ex3LSNSpec) :
    availableActions ex3LSNSpec t 0 states ex3Req1 = {.transfer 0, .reject} := by
  ext a
  simp only [mem_availableActions_iff, Finset.mem_insert, Finset.mem_singleton]
  cases a with
  | transfer u =>
      fin_cases u
      · simp
      · have hne : (⟨1, by decide⟩ : Fin ex3LSNSpec.satCount) ≠ 0 := by decide
        rw [subActionPermitted_transfer_ne _ _ hne]
        change ((ex3Graph.links 0 1).active t = true ∧ _) ↔ _
        simp [hin1, hne]
      · have hne : (⟨2, by decide⟩ : Fin ex3LSNSpec.satCount) ≠ 0 := by decide
        rw [subActionPermitted_transfer_ne _ _ hne]
        change ((ex3Graph.links 0 2).active t = true ∧ _) ↔ _
        simp [hin2, hne]
  | execute => have hne := ex3_sat1_cannot_execute t states; simp [hne]
  | reject => simp

/-- Slot $t = 1$ verification: Satellite 1 stalls `ex3Req1` with cost $1$ (no active ISLs and
VNF 2 uncached). -/
theorem ex3_slot1_sat1_availableActions :
    availableActions ex3LSNSpec 1 0 ex3StatesAt1 ex3Req1 = {.transfer 0, .reject} ∧
    nextRequestState ex3Req1 (.transfer 0) = ex3Req1 ∧
    instantCost ex3LSNSpec 0 ex3StatesAt1 ex3Req1 (.transfer 0) = 1 :=
  ⟨ex3_sat1_actions_of_inactive (by decide) (by decide) ex3StatesAt1,
   rfl, instantCost_transfer_self _ _ _ _⟩

/-- Slot $t = 2$ verification on Satellite 1: Satellite 1 stalls `ex3Req1` again. -/
theorem ex3_slot2_sat1_availableActions :
    availableActions ex3LSNSpec 2 0 ex3StatesAt2 ex3Req1 = {.transfer 0, .reject} ∧
    nextRequestState ex3Req1 (.transfer 0) = ex3Req1 :=
  ⟨ex3_sat1_actions_of_inactive (by decide) (by decide) ex3StatesAt2, rfl⟩

/-- Slot $t = 2$ verification on Satellite 2: Satellite 2 executes $F^1_1$ on `ex3Req2Init`,
producing `ex3Req2` with instant cost $1$. -/
theorem ex3_slot2_sat2_execute_permitted :
    SubActionPermitted ex3LSNSpec 2 1 ex3StatesAt2 ex3Req2Init .execute ∧
    nextRequestState ex3Req2Init .execute = ex3Req2 ∧
    instantCost ex3LSNSpec 1 ex3StatesAt2 ex3Req2Init .execute = 1 := by
  have hlt : ex3Req2Init.nextVnf.val < (ex3LSNSpec.chains ex3Req2Init.sfc).vnfs.length := by
    change 0 < (ex3Chains 0).vnfs.length; decide
  refine ⟨?_, rfl, ?_⟩
  · rw [subActionPermitted_execute]
    refine ⟨hlt, ?_, by change (ex3Chains 0).compReq ⟨0, by decide⟩ ≤ 4; decide⟩
    have hvnf : (ex3Chains 0).vnfs[0] = (1 : Fin 5) := rfl
    change (ex3Chains 0).vnfs[0] ∈ ex3Cached 1
    rw [hvnf]; decide
  · rw [instantCost_execute_of_lt _ _ _ _ hlt]
    change ((ex3Chains 0).execTime ⟨0, by decide⟩ 1 : ℝ) = 1
    simp [ex3Chains]

/-- Slot $t = 3$ verification: both $(1, 3)$- and $(2, 3)$-ISLs are active so Satellites 1 and 2
forward `ex3Req1` and `ex3Req2` to Satellite 3 with instant cost $1$. -/
theorem ex3_slot3_forwards_permitted :
    SubActionPermitted ex3LSNSpec 3 0 ex3StatesAt3 ex3Req1 (.transfer 2) ∧
    SubActionPermitted ex3LSNSpec 3 1 ex3StatesAt3 ex3Req2 (.transfer 2) ∧
    instantCost ex3LSNSpec 0 ex3StatesAt3 ex3Req1 (.transfer 2) = 1 ∧
    instantCost ex3LSNSpec 1 ex3StatesAt3 ex3Req2 (.transfer 2) = 1 := by
  have h02 : (2 : Fin ex3LSNSpec.satCount) ≠ 0 := by decide
  have h12 : (2 : Fin ex3LSNSpec.satCount) ≠ 1 := by decide
  have hact02 : (ex3LSNSpec.graph.links 0 2).active 3 = true := by
    change (ex3Graph.links 0 2).active 3 = true; decide
  have hact12 : (ex3LSNSpec.graph.links 1 2).active 3 = true := by
    change (ex3Graph.links 1 2).active 3 = true; decide
  have hlt2 : ex3Req2Init.nextVnf.val < (ex3LSNSpec.chains ex3Req2Init.sfc).vnfs.length := by
    change 0 < (ex3Chains 0).vnfs.length; decide
  have hreq2_vnf : ex3Req2.nextVnf.val = 1 :=
    (nextRequestState_execute_of_lt ex3Req2Init hlt2).1
  have hfwd1 : forwardedStorReq ex3Req1 = 0 := forwardedStorReq_zero rfl
  have hfwd2 : forwardedStorReq ex3Req2 = 1 := by
    rw [forwardedStorReq_succ (k := 0) hreq2_vnf]
    change (ex3Chains 0).storReq ⟨0, by decide⟩ = 1; rfl
  have hp1 : SubActionPermitted ex3LSNSpec 3 0 ex3StatesAt3 ex3Req1 (.transfer 2) := by
    rw [subActionPermitted_transfer_ne _ _ h02]
    exact ⟨hact02, by rw [hfwd1]; exact Nat.zero_le _⟩
  have hp2 : SubActionPermitted ex3LSNSpec 3 1 ex3StatesAt3 ex3Req2 (.transfer 2) := by
    rw [subActionPermitted_transfer_ne _ _ h12]
    exact ⟨hact12, by rw [hfwd2]; have hstor : (ex3StatesAt3 2).storAvail = 4 := rfl; omega⟩
  exact ⟨hp1, hp2, instantCost_transfer_of_permitted _ 3 h02 _ _ hp1,
    instantCost_transfer_of_permitted _ 3 h12 _ _ hp2⟩

/-- Slot $t = 4$ verification: Satellite 3's buffer `[ex3Req1, ex3Req2]` is strictly
timestamp-ordered with $1$-based quadruples `(2, 1, 1, 1)` and `(1, 2, 2, 2)`. -/
theorem ex3_slot4_sat3_buffer_verified :
    (ex3StatesAt4 2).buffer = [ex3Req1, ex3Req2] ∧
    IsTimestampOrdered [ex3Req1, ex3Req2] ∧
    ex3Req1.oneBasedQuad = (2, 1, 1, 1) ∧
    ex3Req2.oneBasedQuad = (1, 2, 2, 2) := by
  have hlt2 : ex3Req2Init.nextVnf.val < (ex3LSNSpec.chains ex3Req2Init.sfc).vnfs.length := by
    change 0 < (ex3Chains 0).vnfs.length; decide
  have hreq2_one : ex3Req2.oneBasedNextVnf = 2 :=
    (nextRequestState_execute_of_lt ex3Req2Init hlt2).2
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [isTimestampOrdered_cons, isTimestampOrdered_cons]
    refine ⟨fun y hy ↦ ?_, fun _ hmem ↦ (List.not_mem_nil hmem).elim, isTimestampOrdered_nil⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy; change 1 < 2; decide
  · rw [MAQLRequest.oneBasedQuad, hreq2_one]; rfl

end ExampleThree

end Papers.arxiv_2409_05025
