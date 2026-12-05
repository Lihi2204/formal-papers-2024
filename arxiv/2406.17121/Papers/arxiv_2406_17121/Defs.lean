module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghada Almashaqbeh, Sixia Chen, Alexander
   Russell, "Competitive Policies for Online Collateral Maintenance", arXiv:2406.17121,
   https://arxiv.org/abs/2406.17121. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Collateral Maintenance: Core Models and Conservation Bounds

Core mathematical definitions and foundational lemmas for Section 2 (`sec:model`) of
Ghada Almashaqbeh, Sixia Chen, and Alexander Russell, *"Competitive Policies for Online Collateral
Maintenance"* (`arXiv:2406.17121`).

## Main definitions

- `IsValidTxSeq`: valid transaction sequences with values in `[0, T]`.
- `GenSchedule`, `ValidGenSchedule`, `genValue`, `genFlushes`, `genProfit`, `genOpt`,
  `genProfitOpt`, `OnlineGenAlg`, `IsGenCompetitive`, `IsGenProfitCompetitive`: the general
  collateral models `Gen^C_T` and `Gen^{C;τ}_{T;p}` (Definitions 2 and 3).
- `DiscAction`, `DiscSchedule`, `DiscState`, `ValidDiscSchedule`, `discValue`, `discFlushes`,
  `discProfit`, `discOpt`, `discProfitOpt`, `OnlineDiscAlg`, `IsDiscCompetitive`,
  `IsDiscProfitCompetitive`: the discrete `k`-wallet model `Disc^{C,k}_T` (Definition 1).

## Main results

- `genAvailable_add_genCommitted_add_genInFlight`: exact collateral conservation at every time slot.
- `ValidGenSchedule.genValue_interval_le_collateral`: any valid general schedule settles at most
  `C` in any window `[a, b]` with `b - a ≤ F`.
- `ValidGenSchedule.genValue_le_flushes_add_one_mul`: any valid general schedule settles at most
  `(f + 1) * C`.
- `genProfitOpt_one_zero_eq_genOpt`: coincidence of `Gen^{C;0}_{T;1}` and `Gen^C_T`
  (`main.tex:504-505`).
-/

public section

namespace Papers.arxiv_2406_17121

/-! ### Transaction Sequences -/

/-- A transaction sequence `tx` is valid for maximum transaction size `T` if every arriving
transaction value lies in `[0, T]` (with `0` denoting a slot in which no transaction arrives). -/
def IsValidTxSeq (T : ℝ) (tx : List ℝ) : Prop :=
  ∀ x ∈ tx, 0 ≤ x ∧ x ≤ T

/-- Characterization of `IsValidTxSeq`. -/
theorem isValidTxSeq_iff {T : ℝ} {tx : List ℝ} :
    IsValidTxSeq T tx ↔ ∀ x ∈ tx, 0 ≤ x ∧ x ≤ T := by
  rfl

/-- The empty sequence is valid for every `T`. -/
@[simp]
theorem isValidTxSeq_nil (T : ℝ) : IsValidTxSeq T [] :=
  fun _ h => nomatch h

/-- Validity of a `cons` sequence. -/
theorem isValidTxSeq_cons {T x : ℝ} {tx : List ℝ} :
    IsValidTxSeq T (x :: tx) ↔ (0 ≤ x ∧ x ≤ T) ∧ IsValidTxSeq T tx := by
  simp only [IsValidTxSeq, List.mem_cons, forall_eq_or_imp]

/-- Validity of an appended sequence. -/
theorem isValidTxSeq_append {T : ℝ} {tx₁ tx₂ : List ℝ} :
    IsValidTxSeq T (tx₁ ++ tx₂) ↔ IsValidTxSeq T tx₁ ∧ IsValidTxSeq T tx₂ := by
  simp only [IsValidTxSeq, List.mem_append]
  constructor
  · intro h
    exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h₁, h₂⟩ x (hx | hx)
    · exact h₁ x hx
    · exact h₂ x hx

/-- Every entry of a valid transaction sequence is nonnegative. -/
theorem IsValidTxSeq.nonneg_get {T : ℝ} {tx : List ℝ} (h : IsValidTxSeq T tx)
    (i : Fin tx.length) : 0 ≤ tx[i] :=
  (h tx[i] (List.getElem_mem i.isLt)).1

/-- Every entry of a valid transaction sequence is at most `T`. -/
theorem IsValidTxSeq.le_max_get {T : ℝ} {tx : List ℝ} (h : IsValidTxSeq T tx)
    (i : Fin tx.length) : tx[i] ≤ T :=
  (h tx[i] (List.getElem_mem i.isLt)).2

/-- Any prefix of a valid transaction sequence is valid. -/
theorem IsValidTxSeq.take {T : ℝ} {tx : List ℝ} (h : IsValidTxSeq T tx) (m : ℕ) :
    IsValidTxSeq T (tx.take m) :=
  fun x hx => h x (List.mem_of_mem_take hx)

/-- Monotonicity of transaction sequence validity in the upper bound `T`. -/
theorem IsValidTxSeq.mono {T₁ T₂ : ℝ} {tx : List ℝ} (h : IsValidTxSeq T₁ tx)
    (hT : T₁ ≤ T₂) : IsValidTxSeq T₂ tx :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.trans hT⟩

/-- Every element of a valid sequence of replicates satisfies the validity predicate. -/
theorem isValidTxSeq_replicate {T x : ℝ} (n : ℕ) (hx0 : 0 ≤ x) (hxT : x ≤ T) :
    IsValidTxSeq T (List.replicate n x) := by
  intro y hy
  rw [List.mem_replicate] at hy
  rw [hy.2]
  exact ⟨hx0, hxT⟩

/-! ### The General Collateral Model -/

/-- A schedule in the general collateral model on a transaction sequence of length `n`:
at each slot `t`, `settled t` chooses whether to settle the arriving transaction and
`flushAmt t` specifies the amount of committed collateral flushed at slot `t`. -/
@[ext]
structure GenSchedule (n : ℕ) where
  /-- Whether the transaction arriving at time `t` is settled. -/
  settled : Fin n → Bool
  /-- Amount of committed collateral flushed at time `t`. -/
  flushAmt : Fin n → ℝ

/-- The idle schedule that settles no transactions and performs no flushes. -/
def GenSchedule.empty (n : ℕ) : GenSchedule n where
  settled := fun _ => false
  flushAmt := fun _ => 0

@[simp]
theorem GenSchedule.empty_settled (n : ℕ) (t : Fin n) :
    (GenSchedule.empty n).settled t = false := by
  rfl

@[simp]
theorem GenSchedule.empty_flushAmt (n : ℕ) (t : Fin n) :
    (GenSchedule.empty n).flushAmt t = 0 := by
  rfl

/-- Value settled by general schedule `s` at time slot `i`. -/
def genStepVal (tx : List ℝ) (s : GenSchedule tx.length) (i : Fin tx.length) : ℝ :=
  if s.settled i then tx[i] else 0

/-- Expansion of `genStepVal`. -/
theorem genStepVal_eq (tx : List ℝ) (s : GenSchedule tx.length) (i : Fin tx.length) :
    genStepVal tx s i = if s.settled i then tx[i] else 0 := by
  rfl

/-- Simplification of `genStepVal` when `s.settled i = true`. -/
theorem genStepVal_of_settled {tx : List ℝ} {s : GenSchedule tx.length} {i : Fin tx.length}
    (h : s.settled i = true) : genStepVal tx s i = tx[i] := by
  simp [genStepVal, h]

/-- Simplification of `genStepVal` when `s.settled i = false`. -/
theorem genStepVal_of_not_settled {tx : List ℝ} {s : GenSchedule tx.length} {i : Fin tx.length}
    (h : s.settled i = false) : genStepVal tx s i = 0 := by
  simp [genStepVal, h]

/-- Nonnegativity of `genStepVal` for a valid transaction sequence. -/
theorem genStepVal_nonneg {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : GenSchedule tx.length) (i : Fin tx.length) : 0 ≤ genStepVal tx s i := by
  unfold genStepVal
  split_ifs
  · exact htx.nonneg_get i
  · exact le_rfl

/-- Upper bound `genStepVal tx s i ≤ tx[i]` for a valid transaction sequence. -/
theorem genStepVal_le_tx {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : GenSchedule tx.length) (i : Fin tx.length) : genStepVal tx s i ≤ tx[i] := by
  unfold genStepVal
  split_ifs
  · exact le_rfl
  · exact htx.nonneg_get i

/-- Total value settled by general schedule `s` strictly before time `t`. -/
def genSettledBefore (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  ∑ i : Fin tx.length with i.val < t, genStepVal tx s i

/-- Total collateral flushed by general schedule `s` strictly before time `t`. -/
def genFlushedBefore (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  ∑ i : Fin tx.length with i.val < t, s.flushAmt i

/-- Total flushed collateral that has already returned by the start of slot `t`
(flushes initiated at `i` with `i + F < t`, since a flush at `i` is offline on `(i, i + F]`). -/
def genReturnedBefore (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  ∑ i : Fin tx.length with i.val + F < t, s.flushAmt i

/-- Total collateral currently in-flight (offline) at the start of slot `t`. -/
def genInFlight (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, s.flushAmt i

/-- Committed (unflushed) collateral at the start of time slot `t`. -/
def genCommitted (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  genSettledBefore tx s t - genFlushedBefore tx s t

/-- Available (uncommitted, online) collateral at the start of time slot `t`. -/
def genAvailable (C : ℝ) (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) : ℝ :=
  C - genSettledBefore tx s t + genReturnedBefore F tx s t

/-- Formula for `genCommitted`. -/
theorem genCommitted_eq (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genCommitted tx s t = genSettledBefore tx s t - genFlushedBefore tx s t := by
  rfl

/-- Formula for `genAvailable`. -/
theorem genAvailable_eq (C : ℝ) (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genAvailable C F tx s t = C - genSettledBefore tx s t + genReturnedBefore F tx s t := by
  rfl

/-- Formula for `genInFlight`. -/
theorem genInFlight_eq_sum (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genInFlight F tx s t =
      ∑ i : Fin tx.length with i.val < t ∧ t ≤ i.val + F, s.flushAmt i := by
  rfl

@[simp]
theorem genSettledBefore_zero (tx : List ℝ) (s : GenSchedule tx.length) :
    genSettledBefore tx s 0 = 0 := by
  simp [genSettledBefore]

@[simp]
theorem genFlushedBefore_zero (tx : List ℝ) (s : GenSchedule tx.length) :
    genFlushedBefore tx s 0 = 0 := by
  simp [genFlushedBefore]

@[simp]
theorem genReturnedBefore_zero (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) :
    genReturnedBefore F tx s 0 = 0 := by
  simp [genReturnedBefore]

@[simp]
theorem genInFlight_zero (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) :
    genInFlight F tx s 0 = 0 := by
  simp [genInFlight]

@[simp]
theorem genCommitted_zero (tx : List ℝ) (s : GenSchedule tx.length) :
    genCommitted tx s 0 = 0 := by
  simp [genCommitted]

@[simp]
theorem genAvailable_zero (C : ℝ) (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) :
    genAvailable C F tx s 0 = C := by
  simp [genAvailable]

/-- Step identity for `genSettledBefore`. -/
theorem genSettledBefore_succ (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genSettledBefore tx s (t + 1) =
      genSettledBefore tx s t + if h : t < tx.length then genStepVal tx s ⟨t, h⟩ else 0 := by
  unfold genSettledBefore
  by_cases h : t < tx.length
  · rw [dite_eq_left h]
    have hset : (Finset.univ.filter fun i : Fin tx.length => i.val < t + 1) =
        insert ⟨t, h⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨t, h⟩ : Fin tx.length) ∉
        Finset.univ.filter (fun i : Fin tx.length => i.val < t) := by
      simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  · rw [dite_eq_right h, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Step identity for `genFlushedBefore`. -/
theorem genFlushedBefore_succ (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genFlushedBefore tx s (t + 1) =
      genFlushedBefore tx s t + if h : t < tx.length then s.flushAmt ⟨t, h⟩ else 0 := by
  unfold genFlushedBefore
  by_cases h : t < tx.length
  · rw [dite_eq_left h]
    have hset : (Finset.univ.filter fun i : Fin tx.length => i.val < t + 1) =
        insert ⟨t, h⟩ (Finset.univ.filter fun i : Fin tx.length => i.val < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨t, h⟩ : Fin tx.length) ∉
        Finset.univ.filter (fun i : Fin tx.length => i.val < t) := by
      simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  · rw [dite_eq_right h, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Step identity for `genReturnedBefore`. -/
theorem genReturnedBefore_succ (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) (t : ℕ) :
    genReturnedBefore F tx s (t + 1) =
      genReturnedBefore F tx s t +
        if h : F ≤ t ∧ t - F < tx.length then s.flushAmt ⟨t - F, h.2⟩ else 0 := by
  unfold genReturnedBefore
  by_cases h : F ≤ t ∧ t - F < tx.length
  · rw [dite_eq_left h]
    have hset : (Finset.univ.filter fun i : Fin tx.length => i.val + F < t + 1) =
        insert ⟨t - F, h.2⟩ (Finset.univ.filter fun i : Fin tx.length => i.val + F < t) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨t - F, h.2⟩ : Fin tx.length) ∉
        Finset.univ.filter (fun i : Fin tx.length => i.val + F < t) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hset, Finset.sum_insert hnot, add_comm]
  · rw [dite_eq_right h, add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Step identity for `genCommitted` at an in-bounds slot `t`. -/
theorem genCommitted_succ_of_lt {tx : List ℝ} (s : GenSchedule tx.length) {t : ℕ}
    (ht : t < tx.length) :
    genCommitted tx s (t + 1) =
      genCommitted tx s t + genStepVal tx s ⟨t, ht⟩ - s.flushAmt ⟨t, ht⟩ := by
  unfold genCommitted
  rw [genSettledBefore_succ, genFlushedBefore_succ, dite_eq_left ht, dite_eq_left ht]
  ring

/-- Step identity for `genAvailable` at an in-bounds slot `t`. -/
theorem genAvailable_succ_of_lt (C : ℝ) (F : ℕ) {tx : List ℝ} (s : GenSchedule tx.length) {t : ℕ}
    (ht : t < tx.length) :
    genAvailable C F tx s (t + 1) =
      genAvailable C F tx s t - genStepVal tx s ⟨t, ht⟩ +
        if h : F ≤ t ∧ t - F < tx.length then s.flushAmt ⟨t - F, h.2⟩ else 0 := by
  unfold genAvailable
  rw [genSettledBefore_succ, genReturnedBefore_succ, dite_eq_left ht]
  ring

/-- Returned plus in-flight collateral equals total flushed collateral before `t`. -/
theorem genReturnedBefore_add_genInFlight (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length)
    (t : ℕ) :
    genReturnedBefore F tx s t + genInFlight F tx s t = genFlushedBefore tx s t := by
  unfold genReturnedBefore genInFlight genFlushedBefore
  have hret : (Finset.univ.filter fun i : Fin tx.length => i.val + F < t) =
      (Finset.univ.filter fun i : Fin tx.length => i.val < t).filter
        (fun i : Fin tx.length => i.val + F < t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hinf : (Finset.univ.filter fun i : Fin tx.length => i.val < t ∧ t ≤ i.val + F) =
      (Finset.univ.filter fun i : Fin tx.length => i.val < t).filter
        (fun i : Fin tx.length => ¬ i.val + F < t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hret, hinf]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

/-- Exact conservation of collateral in the general model: at every time slot `t`,
available + committed + in-flight collateral equals `C`. -/
theorem genAvailable_add_genCommitted_add_genInFlight (C : ℝ) (F : ℕ) (tx : List ℝ)
    (s : GenSchedule tx.length) (t : ℕ) :
    genAvailable C F tx s t + genCommitted tx s t + genInFlight F tx s t = C := by
  unfold genAvailable genCommitted
  have h := genReturnedBefore_add_genInFlight F tx s t
  linarith

/-- Validity of a general collateral schedule `s` on `tx` for collateral `C` and flush delay `F`. -/
def ValidGenSchedule (C : ℝ) (F : ℕ) (tx : List ℝ) (s : GenSchedule tx.length) : Prop :=
  (∀ t : Fin tx.length, s.settled t = true → tx[t] ≤ genAvailable C F tx s t.val) ∧
  (∀ t : Fin tx.length, 0 ≤ s.flushAmt t) ∧
  (∀ t : Fin tx.length, s.flushAmt t ≤ genCommitted tx s t.val + genStepVal tx s t)

/-- Characterization of `ValidGenSchedule`. -/
theorem validGenSchedule_iff {C : ℝ} {F : ℕ} {tx : List ℝ} {s : GenSchedule tx.length} :
    ValidGenSchedule C F tx s ↔
      (∀ t : Fin tx.length, s.settled t = true → tx[t] ≤ genAvailable C F tx s t.val) ∧
      (∀ t : Fin tx.length, 0 ≤ s.flushAmt t) ∧
      (∀ t : Fin tx.length, s.flushAmt t ≤ genCommitted tx s t.val + genStepVal tx s t) := by
  rfl

/-- Settling in a valid general schedule requires sufficient available collateral. -/
theorem ValidGenSchedule.settle_le_avail {C : ℝ} {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : Fin tx.length)
    (h : s.settled t = true) : tx[t] ≤ genAvailable C F tx s t.val :=
  hs.1 t h

/-- Flushed amounts in a valid general schedule are nonnegative. -/
theorem ValidGenSchedule.flush_nonneg {C : ℝ} {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : Fin tx.length) :
    0 ≤ s.flushAmt t :=
  hs.2.1 t

/-- Flushed amounts in a valid general schedule cannot exceed committed collateral. -/
theorem ValidGenSchedule.flush_le_committed {C : ℝ} {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : Fin tx.length) :
    s.flushAmt t ≤ genCommitted tx s t.val + genStepVal tx s t :=
  hs.2.2 t

/-- The empty schedule is always valid. -/
theorem validGenSchedule_empty (C : ℝ) (F : ℕ) (tx : List ℝ) :
    ValidGenSchedule C F tx (GenSchedule.empty tx.length) := by
  refine ⟨fun t ht => by simp at ht, fun _ => le_rfl, fun t => ?_⟩
  simp [GenSchedule.empty, genCommitted, genSettledBefore, genFlushedBefore, genStepVal]

/-- In a valid general schedule, committed collateral is always nonnegative. -/
theorem ValidGenSchedule.genCommitted_nonneg {C : ℝ} {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : ℕ) :
    0 ≤ genCommitted tx s t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < tx.length
    · rw [genCommitted_succ_of_lt s ht]
      linarith [hs.flush_le_committed ⟨t, ht⟩]
    · unfold genCommitted
      rw [genSettledBefore_succ, genFlushedBefore_succ, dite_eq_right ht, dite_eq_right ht,
        add_zero, add_zero]
      exact ih

/-- In a valid general schedule, in-flight collateral is always nonnegative. -/
theorem ValidGenSchedule.genInFlight_nonneg {C : ℝ} {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : ℕ) :
    0 ≤ genInFlight F tx s t :=
  Finset.sum_nonneg fun i _ => hs.flush_nonneg i

/-- In a valid general schedule with `0 ≤ C`, available collateral is always nonnegative. -/
theorem ValidGenSchedule.genAvailable_nonneg {C : ℝ} (hC : 0 ≤ C) {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : ℕ) :
    0 ≤ genAvailable C F tx s t := by
  induction t with
  | zero => simpa using hC
  | succ t ih =>
    by_cases ht : t < tx.length
    · rw [genAvailable_succ_of_lt C F s ht]
      have hret : 0 ≤ if h : F ≤ t ∧ t - F < tx.length then s.flushAmt ⟨t - F, h.2⟩ else 0 := by
        split_ifs with h
        · exact hs.flush_nonneg ⟨t - F, h.2⟩
        · exact le_rfl
      have hstep : genStepVal tx s ⟨t, ht⟩ ≤ genAvailable C F tx s t := by
        unfold genStepVal
        cases hset : s.settled ⟨t, ht⟩
        · simp [ih]
        · simpa [hset] using hs.settle_le_avail ⟨t, ht⟩ hset
      linarith
    · have hret : 0 ≤ if h : F ≤ t ∧ t - F < tx.length then s.flushAmt ⟨t - F, h.2⟩ else 0 := by
        split_ifs with h
        · exact hs.flush_nonneg ⟨t - F, h.2⟩
        · exact le_rfl
      unfold genAvailable at ih ⊢
      rw [genSettledBefore_succ, genReturnedBefore_succ, dite_eq_right ht, add_zero]
      linarith

/-- In a valid general schedule with `0 ≤ C`, the value settled at slot `t` never exceeds
available collateral at slot `t`. -/
theorem ValidGenSchedule.genStepVal_le_available {C : ℝ} (hC : 0 ≤ C) {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : Fin tx.length) :
    genStepVal tx s t ≤ genAvailable C F tx s t.val := by
  unfold genStepVal
  cases hset : s.settled t
  · simpa using hs.genAvailable_nonneg hC t.val
  · simpa using hs.settle_le_avail t hset

/-- Total settled value of a general collateral schedule. -/
def genValue (tx : List ℝ) (s : GenSchedule tx.length) : ℝ :=
  ∑ i : Fin tx.length, genStepVal tx s i

/-- Expansion of `genValue` as a sum over slots. -/
theorem genValue_eq_sum (tx : List ℝ) (s : GenSchedule tx.length) :
    genValue tx s = ∑ i : Fin tx.length, genStepVal tx s i := by
  rfl

/-- `genSettledBefore` at `tx.length` equals `genValue`. -/
theorem genSettledBefore_length (tx : List ℝ) (s : GenSchedule tx.length) :
    genSettledBefore tx s tx.length = genValue tx s := by
  unfold genSettledBefore genValue
  congr 1
  ext i
  simp

/-- `genFlushedBefore` at `tx.length` equals the total flushed collateral. -/
theorem genFlushedBefore_length (tx : List ℝ) (s : GenSchedule tx.length) :
    genFlushedBefore tx s tx.length = ∑ i : Fin tx.length, s.flushAmt i := by
  unfold genFlushedBefore
  congr 1
  ext i
  simp

/-- Total value settled over a half-open slot range `[a, b)`. -/
theorem genSettledBefore_sub_eq_sum (tx : List ℝ) (s : GenSchedule tx.length) {a b : ℕ}
    (hab : a ≤ b) :
    genSettledBefore tx s b - genSettledBefore tx s a =
      ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < b, genStepVal tx s i := by
  unfold genSettledBefore
  have hsub : (Finset.univ.filter fun i : Fin tx.length => i.val < a) ⊆
      (Finset.univ.filter fun i : Fin tx.length => i.val < b) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [← Finset.sum_sdiff hsub]
  have hsdiff :
      (Finset.univ.filter fun i : Fin tx.length => i.val < b) \
        (Finset.univ.filter fun i : Fin tx.length => i.val < a) =
      Finset.univ.filter (fun i : Fin tx.length => a ≤ i.val ∧ i.val < b) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    tauto
  rw [hsdiff]
  ring

/-- Total collateral flushed over a half-open slot range `[a, b)`. -/
theorem genFlushedBefore_sub_eq_sum (tx : List ℝ) (s : GenSchedule tx.length) {a b : ℕ}
    (hab : a ≤ b) :
    genFlushedBefore tx s b - genFlushedBefore tx s a =
      ∑ i : Fin tx.length with a ≤ i.val ∧ i.val < b, s.flushAmt i := by
  unfold genFlushedBefore
  have hsub : (Finset.univ.filter fun i : Fin tx.length => i.val < a) ⊆
      (Finset.univ.filter fun i : Fin tx.length => i.val < b) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  rw [← Finset.sum_sdiff hsub]
  have hsdiff :
      (Finset.univ.filter fun i : Fin tx.length => i.val < b) \
        (Finset.univ.filter fun i : Fin tx.length => i.val < a) =
      Finset.univ.filter (fun i : Fin tx.length => a ≤ i.val ∧ i.val < b) := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    tauto
  rw [hsdiff]
  ring

/-- Telescoping conservation over `[a, b)`: settled value on `[a, b)` equals flushed collateral on
`[a, b)` plus the net change in committed collateral `R(b) - R(a)`. -/
theorem genSettledBefore_sub_eq_flushed_add_committed (tx : List ℝ) (s : GenSchedule tx.length)
    (a b : ℕ) :
    genSettledBefore tx s b - genSettledBefore tx s a =
      (genFlushedBefore tx s b - genFlushedBefore tx s a) +
        (genCommitted tx s b - genCommitted tx s a) := by
  unfold genCommitted
  ring

/-- Key conservation window bound: in any closed interval `[a, b]` with `b - a ≤ F`
(at most `F + 1` discrete slots), any valid general collateral schedule settles at most `C`. -/
theorem ValidGenSchedule.genValue_interval_le_collateral {C : ℝ} (hC : 0 ≤ C) {F : ℕ}
    {tx : List ℝ} {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s)
    {a b : ℕ} (hab : a ≤ b) (hspan : b - a ≤ F) :
    genSettledBefore tx s (b + 1) - genSettledBefore tx s a ≤ C := by
  have h1 : genSettledBefore tx s (b + 1) ≤ C + genReturnedBefore F tx s b := by
    by_cases hb : b < tx.length
    · have hav : genStepVal tx s ⟨b, hb⟩ ≤ genAvailable C F tx s b :=
        hs.genStepVal_le_available hC ⟨b, hb⟩
      unfold genAvailable at hav
      rw [genSettledBefore_succ, dite_eq_left hb]
      linarith
    · have hav := hs.genAvailable_nonneg hC b
      unfold genAvailable at hav
      rw [genSettledBefore_succ, dite_eq_right hb, add_zero]
      linarith
  have h2 : genReturnedBefore F tx s b ≤ genFlushedBefore tx s a := by
    unfold genReturnedBefore genFlushedBefore
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i _ _
      exact hs.flush_nonneg i
  have h3 : genFlushedBefore tx s a ≤ genSettledBefore tx s a := by
    have hcomm := hs.genCommitted_nonneg a
    unfold genCommitted at hcomm
    linarith
  linarith

/-- Nonnegativity of `genValue` on a valid transaction sequence. -/
theorem genValue_nonneg {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : GenSchedule tx.length) : 0 ≤ genValue tx s :=
  Finset.sum_nonneg fun i _ => genStepVal_nonneg htx s i

/-- `genValue` of the empty schedule is `0`. -/
@[simp]
theorem genValue_empty (tx : List ℝ) : genValue tx (GenSchedule.empty tx.length) = 0 := by
  simp [genValue, genStepVal, GenSchedule.empty]

/-- Number of flushes performed by a general schedule (slots with strictly positive flush). -/
noncomputable def genFlushes {n : ℕ} (s : GenSchedule n) : ℕ := by
  classical
  exact (Finset.univ.filter fun t : Fin n => 0 < s.flushAmt t).card

/-- Formula for `genFlushes` as the cardinality of positive-flush slots. -/
theorem genFlushes_eq_card {n : ℕ} (s : GenSchedule n) [DecidablePred fun t : Fin n =>
    0 < s.flushAmt t] :
    genFlushes s = (Finset.univ.filter fun t : Fin n => 0 < s.flushAmt t).card := by
  classical
  unfold genFlushes
  congr 1
  ext t
  simp

@[simp]
theorem genFlushes_empty (n : ℕ) : genFlushes (GenSchedule.empty n) = 0 := by
  classical
  simp [genFlushes, GenSchedule.empty]

/-- Each single flush in a valid general schedule flushes at most `C` collateral. -/
theorem ValidGenSchedule.flushAmt_le_collateral {C : ℝ} (hC : 0 ≤ C) {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) (t : Fin tx.length) :
    s.flushAmt t ≤ C := by
  have hcons := genAvailable_add_genCommitted_add_genInFlight C F tx s t.val
  have hstep := hs.genStepVal_le_available hC t
  have hinf := hs.genInFlight_nonneg t.val
  have hfl := hs.flush_le_committed t
  linarith

/-- Total flushed collateral is at most `genFlushes s * C`. -/
theorem ValidGenSchedule.genFlushedBefore_length_le {C : ℝ} (hC : 0 ≤ C) {F : ℕ} {tx : List ℝ}
    {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) :
    genFlushedBefore tx s tx.length ≤ (genFlushes s : ℝ) * C := by
  classical
  unfold genFlushedBefore genFlushes
  have hfilt : (Finset.univ.filter fun i : Fin tx.length => i.val < tx.length) = Finset.univ := by
    ext i
    simp
  rw [hfilt]
  calc
    ∑ i : Fin tx.length, s.flushAmt i
      = ∑ i : Fin tx.length with 0 < s.flushAmt i, s.flushAmt i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact le_antisymm hi (hs.flush_nonneg i)
    _ ≤ ∑ _i : Fin tx.length with 0 < s.flushAmt _i, C :=
        Finset.sum_le_sum fun i _ => hs.flushAmt_le_collateral hC i
    _ = ((Finset.univ.filter fun i : Fin tx.length => 0 < s.flushAmt i).card : ℝ) * C := by
        simp

/-- Every valid general schedule settles at most `(genFlushes s + 1) * C` total value. -/
theorem ValidGenSchedule.genValue_le_flushes_add_one_mul {C : ℝ} (hC : 0 ≤ C) {F : ℕ}
    {tx : List ℝ} {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) :
    genValue tx s ≤ ((genFlushes s : ℝ) + 1) * C := by
  rw [← genSettledBefore_length]
  have hav := hs.genAvailable_nonneg hC tx.length
  unfold genAvailable at hav
  have hret : genReturnedBefore F tx s tx.length ≤ genFlushedBefore tx s tx.length := by
    have hinf := hs.genInFlight_nonneg tx.length
    have hsum := genReturnedBefore_add_genInFlight F tx s tx.length
    linarith
  have hfl := hs.genFlushedBefore_length_le hC
  linarith

/-- Total net profit `p * V - τ * f` in the general collateral model with flush costs
`Gen^{C;τ}_{T;p}`. -/
noncomputable def genProfit (p τ : ℝ) (tx : List ℝ) (s : GenSchedule tx.length) : ℝ :=
  p * genValue tx s - τ * (genFlushes s : ℝ)

/-- Expansion of `genProfit`. -/
theorem genProfit_eq (p τ : ℝ) (tx : List ℝ) (s : GenSchedule tx.length) :
    genProfit p τ tx s = p * genValue tx s - τ * (genFlushes s : ℝ) := by
  rfl

@[simp]
theorem genProfit_empty (p τ : ℝ) (tx : List ℝ) :
    genProfit p τ tx (GenSchedule.empty tx.length) = 0 := by
  simp [genProfit]

@[simp]
theorem genProfit_one_zero (tx : List ℝ) (s : GenSchedule tx.length) :
    genProfit 1 0 tx s = genValue tx s := by
  simp [genProfit]

/-- Profit upper bound for any valid general schedule without assuming end-of-sequence flushing:
`p * V - τ * f ≤ V * (p - τ / C) + τ` whenever `0 < C` and `0 ≤ τ`. -/
theorem ValidGenSchedule.genProfit_le_value_bound {C p τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    {F : ℕ} {tx : List ℝ} {s : GenSchedule tx.length} (hs : ValidGenSchedule C F tx s) :
    genProfit p τ tx s ≤ genValue tx s * (p - τ / C) + τ := by
  have hV := hs.genValue_le_flushes_add_one_mul hC.le
  have hfl : genValue tx s / C - 1 ≤ (genFlushes s : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hC]
    exact hV
  unfold genProfit
  have hmul : τ * (genValue tx s / C - 1) ≤ τ * (genFlushes s : ℝ) :=
    mul_le_mul_of_nonneg_left hfl hτ
  have heq : genValue tx s * (p - τ / C) + τ =
      p * genValue tx s - τ * (genValue tx s / C - 1) := by
    ring
  linarith

private theorem finite_genValue_range (C : ℝ) (F : ℕ) (tx : List ℝ) :
    Set.Finite { v : ℝ | ∃ s, ValidGenSchedule C F tx s ∧ genValue tx s = v } := by
  let f : (Fin tx.length → Bool) → ℝ := fun b =>
    ∑ i : Fin tx.length, if b i then tx[i] else 0
  refine (Set.finite_range f).subset ?_
  rintro v ⟨s, _, rfl⟩
  exact ⟨s.settled, rfl⟩

private theorem finite_genProfit_range (C : ℝ) (F : ℕ) (p τ : ℝ) (tx : List ℝ) :
    Set.Finite { v : ℝ | ∃ s, ValidGenSchedule C F tx s ∧ genProfit p τ tx s = v } := by
  classical
  let f : (Fin tx.length → Bool) × (Fin tx.length → Bool) → ℝ := fun bp =>
    p * (∑ i : Fin tx.length, if bp.1 i then tx[i] else 0) -
      τ * ((Finset.univ.filter fun i : Fin tx.length => bp.2 i = true).card : ℝ)
  refine (Set.finite_range f).subset ?_
  rintro v ⟨s, _, rfl⟩
  refine ⟨(s.settled, fun i => decide (0 < s.flushAmt i)), ?_⟩
  simp [f, genProfit, genValue, genStepVal, genFlushes]

/-- Optimal offline settled value `OPT[Gen^C_T; Tx]` in the general collateral model. -/
noncomputable def genOpt (C : ℝ) (F : ℕ) (tx : List ℝ) : ℝ :=
  sSup { v : ℝ | ∃ s, ValidGenSchedule C F tx s ∧ genValue tx s = v }

/-- Optimal offline net profit `OPT[Gen^{C;τ}_{T;p}; Tx]` in the general collateral model with
flush costs. -/
noncomputable def genProfitOpt (C : ℝ) (F : ℕ) (p τ : ℝ) (tx : List ℝ) : ℝ :=
  sSup { v : ℝ | ∃ s, ValidGenSchedule C F tx s ∧ genProfit p τ tx s = v }

/-- Every valid general schedule achieves value at most `genOpt`. -/
theorem genValue_le_genOpt {C : ℝ} {F : ℕ} {tx : List ℝ} {s : GenSchedule tx.length}
    (hs : ValidGenSchedule C F tx s) : genValue tx s ≤ genOpt C F tx :=
  le_csSup (finite_genValue_range C F tx).bddAbove ⟨s, hs, rfl⟩

/-- Upper bound criterion for `genOpt`. -/
theorem genOpt_le {C B : ℝ} {F : ℕ} {tx : List ℝ}
    (h : ∀ s, ValidGenSchedule C F tx s → genValue tx s ≤ B) : genOpt C F tx ≤ B := by
  refine csSup_le
    ⟨0, GenSchedule.empty tx.length, validGenSchedule_empty C F tx, genValue_empty tx⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- `genOpt` is attained by some valid general schedule. -/
theorem exists_genOpt_attained (C : ℝ) (F : ℕ) (tx : List ℝ) :
    ∃ s, ValidGenSchedule C F tx s ∧ genValue tx s = genOpt C F tx := by
  have hfin := finite_genValue_range C F tx
  have hne : { v : ℝ | ∃ s, ValidGenSchedule C F tx s ∧ genValue tx s = v }.Nonempty :=
    ⟨0, GenSchedule.empty tx.length, validGenSchedule_empty C F tx, genValue_empty tx⟩
  exact hne.csSup_mem hfin

/-- Every valid general schedule achieves profit at most `genProfitOpt`. -/
theorem genProfit_le_genProfitOpt {C p τ : ℝ} {F : ℕ} {tx : List ℝ} {s : GenSchedule tx.length}
    (hs : ValidGenSchedule C F tx s) : genProfit p τ tx s ≤ genProfitOpt C F p τ tx :=
  le_csSup (finite_genProfit_range C F p τ tx).bddAbove ⟨s, hs, rfl⟩

/-- Upper bound criterion for `genProfitOpt`. -/
theorem genProfitOpt_le {C p τ B : ℝ} {F : ℕ} {tx : List ℝ}
    (h : ∀ s, ValidGenSchedule C F tx s → genProfit p τ tx s ≤ B) :
    genProfitOpt C F p τ tx ≤ B := by
  refine csSup_le ⟨0, GenSchedule.empty tx.length, validGenSchedule_empty C F tx,
    genProfit_empty p τ tx⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- Coincidence of `Gen^{C;0}_{T;1}` and `Gen^C_T` (`main.tex:504-505`). -/
theorem genProfitOpt_one_zero_eq_genOpt (C : ℝ) (F : ℕ) (tx : List ℝ) :
    genProfitOpt C F 1 0 tx = genOpt C F tx := by
  unfold genProfitOpt genOpt
  congr 1
  ext v
  simp [genProfit_one_zero]

/-- An online algorithm in the general collateral model: produces a valid schedule for every
valid sequence, with slot-`t` decisions depending only on the prefix `tx.take (t + 1)`. -/
structure OnlineGenAlg (C T : ℝ) (F : ℕ) where
  /-- The schedule produced on each transaction sequence. -/
  run : (tx : List ℝ) → GenSchedule tx.length
  /-- Validity on every valid transaction sequence. -/
  valid : ∀ tx, IsValidTxSeq T tx → ValidGenSchedule C F tx (run tx)
  /-- Causality: slot-`t` decisions depend only on `tx.take (t + 1)`. -/
  online : ∀ (tx₁ tx₂ : List ℝ) (t : ℕ) (h₁ : t < tx₁.length) (h₂ : t < tx₂.length),
    IsValidTxSeq T tx₁ → IsValidTxSeq T tx₂ →
    tx₁.take (t + 1) = tx₂.take (t + 1) →
    (run tx₁).settled ⟨t, h₁⟩ = (run tx₂).settled ⟨t, h₂⟩ ∧
    (run tx₁).flushAmt ⟨t, h₁⟩ = (run tx₂).flushAmt ⟨t, h₂⟩

/-- Definition 2 (`main.tex:476-486`): `α`-competitiveness in the general collateral model
`Gen^C_T`. -/
def IsGenCompetitive {C T : ℝ} {F : ℕ} (A : OnlineGenAlg C T F) (α : ℝ) : Prop :=
  ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
    genOpt C F tx ≤ α * genValue tx (A.run tx) + B

/-- Characterization of `IsGenCompetitive`. -/
theorem isGenCompetitive_iff {C T : ℝ} {F : ℕ} {A : OnlineGenAlg C T F} {α : ℝ} :
    IsGenCompetitive A α ↔
      ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
        genOpt C F tx ≤ α * genValue tx (A.run tx) + B := by
  rfl

/-- Definition 3 (`main.tex:512-520`): `α`-competitiveness in the general collateral model with
flush costs `Gen^{C;τ}_{T;p}`. -/
def IsGenProfitCompetitive {C T : ℝ} {F : ℕ} (p τ : ℝ) (A : OnlineGenAlg C T F) (α : ℝ) : Prop :=
  ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
    genProfitOpt C F p τ tx ≤ α * genProfit p τ tx (A.run tx) + B

/-- Characterization of `IsGenProfitCompetitive`. -/
theorem isGenProfitCompetitive_iff {C T : ℝ} {F : ℕ} {p τ : ℝ} {A : OnlineGenAlg C T F} {α : ℝ} :
    IsGenProfitCompetitive p τ A α ↔
      ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
        genProfitOpt C F p τ tx ≤ α * genProfit p τ tx (A.run tx) + B := by
  rfl

/-! ### The Discrete `k`-Wallet Model -/

/-- A single-slot action in the discrete `k`-wallet model:
`settle` chooses an optional wallet for the arriving transaction, and `flush` selects which
wallets are flushed at the end of the slot. -/
@[ext]
structure DiscAction (k : ℕ) where
  /-- Wallet settling the arriving transaction, or `none` if discarded. -/
  settle : Option (Fin k)
  /-- Whether wallet `w` is flushed at this time slot. -/
  flush : Fin k → Bool

/-- A schedule in the discrete `k`-wallet model on a transaction sequence of length `n`. -/
abbrev DiscSchedule (k n : ℕ) : Type := Fin n → DiscAction k

/-- The idle discrete action that settles nothing and flushes no wallet. -/
def DiscAction.idle (k : ℕ) : DiscAction k where
  settle := none
  flush := fun _ => false

@[simp]
theorem DiscAction.idle_settle (k : ℕ) : (DiscAction.idle k).settle = none := by
  rfl

@[simp]
theorem DiscAction.idle_flush (k : ℕ) (w : Fin k) : (DiscAction.idle k).flush w = false := by
  rfl

/-- The idle discrete schedule. -/
def DiscSchedule.empty (k n : ℕ) : DiscSchedule k n :=
  fun _ => DiscAction.idle k

@[simp]
theorem DiscSchedule.empty_apply (k n : ℕ) (t : Fin n) :
    DiscSchedule.empty k n t = DiscAction.idle k := by
  rfl

/-- State of all `k` wallets at the start of a time slot:
`rem w` is the available collateral of wallet `w` and `cooldown w` is the number of remaining
offline slots (`0` iff online). -/
@[ext]
structure DiscState (k : ℕ) where
  /-- Available collateral in each wallet. -/
  rem : Fin k → ℝ
  /-- Remaining offline slots for each wallet (`0` iff online). -/
  cooldown : Fin k → ℕ

/-- Initial discrete state: all `k` wallets online with full capacity `C / k`. -/
noncomputable def discInit (C : ℝ) (k : ℕ) : DiscState k where
  rem := fun _ => C / k
  cooldown := fun _ => 0

@[simp]
theorem discInit_rem (C : ℝ) (k : ℕ) (w : Fin k) : (discInit C k).rem w = C / k := by
  rfl

@[simp]
theorem discInit_cooldown (C : ℝ) (k : ℕ) (w : Fin k) : (discInit C k).cooldown w = 0 := by
  rfl

/-- Remaining collateral of wallet `w` immediately after the settlement choice of `act`. -/
def discRemAfterSettle {k : ℕ} (st : DiscState k) (v : ℝ) (act : DiscAction k) (w : Fin k) : ℝ :=
  if act.settle = some w then st.rem w - v else st.rem w

/-- Expansion of `discRemAfterSettle`. -/
theorem discRemAfterSettle_eq {k : ℕ} (st : DiscState k) (v : ℝ) (act : DiscAction k)
    (w : Fin k) :
    discRemAfterSettle st v act w = if act.settle = some w then st.rem w - v else st.rem w := by
  rfl

/-- Single-slot transition of the discrete `k`-wallet state. -/
noncomputable def discStep (C : ℝ) (k F : ℕ) (st : DiscState k) (v : ℝ) (act : DiscAction k) :
    DiscState k where
  rem w := if act.flush w then C / k else discRemAfterSettle st v act w
  cooldown w := if act.flush w then F else st.cooldown w - 1

@[simp]
theorem discStep_rem (C : ℝ) (k F : ℕ) (st : DiscState k) (v : ℝ) (act : DiscAction k)
    (w : Fin k) :
    (discStep C k F st v act).rem w =
      if act.flush w then C / k else discRemAfterSettle st v act w := by
  rfl

@[simp]
theorem discStep_cooldown (C : ℝ) (k F : ℕ) (st : DiscState k) (v : ℝ) (act : DiscAction k)
    (w : Fin k) :
    (discStep C k F st v act).cooldown w =
      if act.flush w then F else st.cooldown w - 1 := by
  rfl

/-- State of the `k` wallets at the start of time slot `t` along schedule `s`. -/
noncomputable def discStateAt (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length) :
    ℕ → DiscState k
  | 0 => discInit C k
  | t + 1 =>
    if h : t < tx.length then
      discStep C k F (discStateAt C k F tx s t) tx[t] (s ⟨t, h⟩)
    else
      discStateAt C k F tx s t

@[simp]
theorem discStateAt_zero (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length) :
    discStateAt C k F tx s 0 = discInit C k := by
  rfl

/-- Step equation for `discStateAt` at an in-bounds slot `t`. -/
theorem discStateAt_succ_of_lt (C : ℝ) (k F : ℕ) {tx : List ℝ} (s : DiscSchedule k tx.length)
    {t : ℕ} (ht : t < tx.length) :
    discStateAt C k F tx s (t + 1) =
      discStep C k F (discStateAt C k F tx s t) tx[t] (s ⟨t, ht⟩) := by
  simp [discStateAt, ht]

/-- Single-slot validity of a discrete `k`-wallet action. -/
def ValidDiscAction {k : ℕ} (st : DiscState k) (v : ℝ) (act : DiscAction k) : Prop :=
  (∀ w : Fin k, act.settle = some w → st.cooldown w = 0 ∧ v ≤ st.rem w) ∧
  (∀ w : Fin k, act.flush w = true → st.cooldown w = 0)

/-- Characterization of `ValidDiscAction`. -/
theorem validDiscAction_iff {k : ℕ} {st : DiscState k} {v : ℝ} {act : DiscAction k} :
    ValidDiscAction st v act ↔
      (∀ w : Fin k, act.settle = some w → st.cooldown w = 0 ∧ v ≤ st.rem w) ∧
      (∀ w : Fin k, act.flush w = true → st.cooldown w = 0) := by
  rfl

/-- Validity of a discrete `k`-wallet schedule on `tx`. -/
def ValidDiscSchedule (C : ℝ) (k F : ℕ) (tx : List ℝ) (s : DiscSchedule k tx.length) : Prop :=
  ∀ t : Fin tx.length, ValidDiscAction (discStateAt C k F tx s t.val) tx[t] (s t)

/-- Characterization of `ValidDiscSchedule`. -/
theorem validDiscSchedule_iff {C : ℝ} {k F : ℕ} {tx : List ℝ} {s : DiscSchedule k tx.length} :
    ValidDiscSchedule C k F tx s ↔
      ∀ t : Fin tx.length, ValidDiscAction (discStateAt C k F tx s t.val) tx[t] (s t) := by
  rfl

/-- The idle discrete schedule is always valid. -/
theorem validDiscSchedule_empty (C : ℝ) (k F : ℕ) (tx : List ℝ) :
    ValidDiscSchedule C k F tx (DiscSchedule.empty k tx.length) := by
  intro t
  refine ⟨fun w hw => by simp [DiscSchedule.empty, DiscAction.idle] at hw,
    fun w hw => by simp [DiscSchedule.empty, DiscAction.idle] at hw⟩

/-- Value settled by discrete schedule `s` at slot `t`. -/
def discStepVal {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length) (t : Fin tx.length) : ℝ :=
  if (s t).settle.isSome then tx[t] else 0

/-- Expansion of `discStepVal`. -/
theorem discStepVal_eq {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length) (t : Fin tx.length) :
    discStepVal tx s t = if (s t).settle.isSome then tx[t] else 0 := by
  rfl

/-- Simplification of `discStepVal` when `(s t).settle = some w`. -/
theorem discStepVal_of_some {k : ℕ} {tx : List ℝ} {s : DiscSchedule k tx.length}
    {t : Fin tx.length} {w : Fin k} (h : (s t).settle = some w) :
    discStepVal tx s t = tx[t] := by
  simp [discStepVal, h]

/-- Simplification of `discStepVal` when `(s t).settle = none`. -/
theorem discStepVal_of_none {k : ℕ} {tx : List ℝ} {s : DiscSchedule k tx.length}
    {t : Fin tx.length} (h : (s t).settle = none) :
    discStepVal tx s t = 0 := by
  simp [discStepVal, h]

/-- Nonnegativity of `discStepVal` on a valid transaction sequence. -/
theorem discStepVal_nonneg {k : ℕ} {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : DiscSchedule k tx.length) (t : Fin tx.length) : 0 ≤ discStepVal tx s t := by
  unfold discStepVal
  split_ifs
  · exact htx.nonneg_get t
  · exact le_rfl

/-- Upper bound `discStepVal tx s t ≤ tx[t]` on a valid transaction sequence. -/
theorem discStepVal_le_tx {k : ℕ} {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : DiscSchedule k tx.length) (t : Fin tx.length) : discStepVal tx s t ≤ tx[t] := by
  unfold discStepVal
  split_ifs
  · exact le_rfl
  · exact htx.nonneg_get t

/-- Total value settled by discrete schedule `s` on `tx`. -/
def discValue {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length) : ℝ :=
  ∑ t : Fin tx.length, discStepVal tx s t

/-- Expansion of `discValue` as a sum over slots. -/
theorem discValue_eq_sum {k : ℕ} (tx : List ℝ) (s : DiscSchedule k tx.length) :
    discValue tx s = ∑ t : Fin tx.length, discStepVal tx s t := by
  rfl

@[simp]
theorem discValue_empty (k : ℕ) (tx : List ℝ) :
    discValue tx (DiscSchedule.empty k tx.length) = 0 := by
  simp [discValue, discStepVal, DiscSchedule.empty, DiscAction.idle]

/-- Nonnegativity of `discValue` on a valid transaction sequence. -/
theorem discValue_nonneg {k : ℕ} {T : ℝ} {tx : List ℝ} (htx : IsValidTxSeq T tx)
    (s : DiscSchedule k tx.length) : 0 ≤ discValue tx s :=
  Finset.sum_nonneg fun t _ => discStepVal_nonneg htx s t

/-- Total number of individual wallet flushes performed by discrete schedule `s`. -/
def discFlushes {k n : ℕ} (s : DiscSchedule k n) : ℕ :=
  ∑ t : Fin n, (Finset.univ.filter fun w : Fin k => (s t).flush w = true).card

/-- Expansion of `discFlushes`. -/
theorem discFlushes_eq_sum {k n : ℕ} (s : DiscSchedule k n) :
    discFlushes s =
      ∑ t : Fin n, (Finset.univ.filter fun w : Fin k => (s t).flush w = true).card := by
  rfl

@[simp]
theorem discFlushes_empty (k n : ℕ) : discFlushes (DiscSchedule.empty k n) = 0 := by
  simp [discFlushes, DiscSchedule.empty, DiscAction.idle]

/-- Net profit `p * V - τ * f` in the discrete `k`-wallet model with profit margin `p` and
per-wallet flush cost `τ`. -/
def discProfit {k : ℕ} (p τ : ℝ) (tx : List ℝ) (s : DiscSchedule k tx.length) : ℝ :=
  p * discValue tx s - τ * (discFlushes s : ℝ)

/-- Expansion of `discProfit`. -/
theorem discProfit_eq {k : ℕ} (p τ : ℝ) (tx : List ℝ) (s : DiscSchedule k tx.length) :
    discProfit p τ tx s = p * discValue tx s - τ * (discFlushes s : ℝ) := by
  rfl

@[simp]
theorem discProfit_empty (k : ℕ) (p τ : ℝ) (tx : List ℝ) :
    discProfit p τ tx (DiscSchedule.empty k tx.length) = 0 := by
  simp [discProfit]

private theorem finite_discValue_range (C : ℝ) (k F : ℕ) (tx : List ℝ) :
    Set.Finite { v : ℝ | ∃ s, ValidDiscSchedule C k F tx s ∧ discValue tx s = v } := by
  let e : DiscAction k ≃ Option (Fin k) × (Fin k → Bool) :=
    { toFun := fun a => (a.settle, a.flush)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Finite (DiscAction k) := Finite.of_equiv _ e.symm
  refine (Set.finite_range (discValue (k := k) tx)).subset ?_
  rintro v ⟨s, _, rfl⟩
  exact ⟨s, rfl⟩

private theorem finite_discProfit_range (C : ℝ) (k F : ℕ) (p τ : ℝ) (tx : List ℝ) :
    Set.Finite { v : ℝ | ∃ s, ValidDiscSchedule C k F tx s ∧ discProfit p τ tx s = v } := by
  let e : DiscAction k ≃ Option (Fin k) × (Fin k → Bool) :=
    { toFun := fun a => (a.settle, a.flush)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Finite (DiscAction k) := Finite.of_equiv _ e.symm
  refine (Set.finite_range (discProfit (k := k) p τ tx)).subset ?_
  rintro v ⟨s, _, rfl⟩
  exact ⟨s, rfl⟩

/-- Optimal offline settled value `OPT[Disc^{C,k}_T; Tx]` in the discrete `k`-wallet model. -/
noncomputable def discOpt (C : ℝ) (k F : ℕ) (tx : List ℝ) : ℝ :=
  sSup { v : ℝ | ∃ s, ValidDiscSchedule C k F tx s ∧ discValue tx s = v }

/-- Optimal offline net profit in the discrete `k`-wallet model with profit margin `p` and
per-wallet flush cost `τ`. -/
noncomputable def discProfitOpt (C : ℝ) (k F : ℕ) (p τ : ℝ) (tx : List ℝ) : ℝ :=
  sSup { v : ℝ | ∃ s, ValidDiscSchedule C k F tx s ∧ discProfit p τ tx s = v }

/-- Every valid discrete schedule achieves value at most `discOpt`. -/
theorem discValue_le_discOpt {C : ℝ} {k F : ℕ} {tx : List ℝ} {s : DiscSchedule k tx.length}
    (hs : ValidDiscSchedule C k F tx s) : discValue tx s ≤ discOpt C k F tx :=
  le_csSup (finite_discValue_range C k F tx).bddAbove ⟨s, hs, rfl⟩

/-- Upper bound criterion for `discOpt`. -/
theorem discOpt_le {C B : ℝ} {k F : ℕ} {tx : List ℝ}
    (h : ∀ s, ValidDiscSchedule C k F tx s → discValue tx s ≤ B) : discOpt C k F tx ≤ B := by
  refine csSup_le ⟨0, DiscSchedule.empty k tx.length, validDiscSchedule_empty C k F tx,
    discValue_empty k tx⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- `discOpt` is attained by some valid discrete schedule. -/
theorem exists_discOpt_attained (C : ℝ) (k F : ℕ) (tx : List ℝ) :
    ∃ s, ValidDiscSchedule C k F tx s ∧ discValue tx s = discOpt C k F tx := by
  have hne : { v : ℝ | ∃ s, ValidDiscSchedule C k F tx s ∧ discValue tx s = v }.Nonempty :=
    ⟨0, DiscSchedule.empty k tx.length, validDiscSchedule_empty C k F tx, discValue_empty k tx⟩
  exact hne.csSup_mem (finite_discValue_range C k F tx)

/-- Every valid discrete schedule achieves profit at most `discProfitOpt`. -/
theorem discProfit_le_discProfitOpt {C p τ : ℝ} {k F : ℕ} {tx : List ℝ}
    {s : DiscSchedule k tx.length} (hs : ValidDiscSchedule C k F tx s) :
    discProfit p τ tx s ≤ discProfitOpt C k F p τ tx :=
  le_csSup (finite_discProfit_range C k F p τ tx).bddAbove ⟨s, hs, rfl⟩

/-- Upper bound criterion for `discProfitOpt`. -/
theorem discProfitOpt_le {C p τ B : ℝ} {k F : ℕ} {tx : List ℝ}
    (h : ∀ s, ValidDiscSchedule C k F tx s → discProfit p τ tx s ≤ B) :
    discProfitOpt C k F p τ tx ≤ B := by
  refine csSup_le ⟨0, DiscSchedule.empty k tx.length, validDiscSchedule_empty C k F tx,
    discProfit_empty k p τ tx⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- An online algorithm in the discrete `k`-wallet model: produces a valid schedule for every
valid transaction sequence, with slot-`t` decisions depending only on `tx.take (t + 1)`. -/
structure OnlineDiscAlg (C : ℝ) (k : ℕ) (T : ℝ) (F : ℕ) where
  /-- The schedule produced on each transaction sequence. -/
  run : (tx : List ℝ) → DiscSchedule k tx.length
  /-- Validity on every valid transaction sequence. -/
  valid : ∀ tx, IsValidTxSeq T tx → ValidDiscSchedule C k F tx (run tx)
  /-- Causality: slot-`t` decisions depend only on `tx.take (t + 1)`. -/
  online : ∀ (tx₁ tx₂ : List ℝ) (t : ℕ) (h₁ : t < tx₁.length) (h₂ : t < tx₂.length),
    IsValidTxSeq T tx₁ → IsValidTxSeq T tx₂ →
    tx₁.take (t + 1) = tx₂.take (t + 1) →
    run tx₁ ⟨t, h₁⟩ = run tx₂ ⟨t, h₂⟩

/-- Definition 1 (`main.tex:427-437`): `α`-competitiveness in the discrete `k`-wallet model
`Disc^{C,k}_T`. -/
def IsDiscCompetitive {C : ℝ} {k : ℕ} {T : ℝ} {F : ℕ}
    (A : OnlineDiscAlg C k T F) (α : ℝ) : Prop :=
  ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
    discOpt C k F tx ≤ α * discValue tx (A.run tx) + B

/-- Characterization of `IsDiscCompetitive`. -/
theorem isDiscCompetitive_iff {C : ℝ} {k : ℕ} {T : ℝ} {F : ℕ}
    {A : OnlineDiscAlg C k T F} {α : ℝ} :
    IsDiscCompetitive A α ↔
      ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
        discOpt C k F tx ≤ α * discValue tx (A.run tx) + B := by
  rfl

/-- `α`-competitiveness of a `k`-wallet algorithm in the profit-margin / flush-cost model
(`main.tex:722-730`). -/
def IsDiscProfitCompetitive {C : ℝ} {k : ℕ} {T : ℝ} {F : ℕ} (p τ : ℝ)
    (A : OnlineDiscAlg C k T F) (α : ℝ) : Prop :=
  ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
    discProfitOpt C k F p τ tx ≤ α * discProfit p τ tx (A.run tx) + B

/-- Characterization of `IsDiscProfitCompetitive`. -/
theorem isDiscProfitCompetitive_iff {C : ℝ} {k : ℕ} {T : ℝ} {F : ℕ} {p τ : ℝ}
    {A : OnlineDiscAlg C k T F} {α : ℝ} :
    IsDiscProfitCompetitive p τ A α ↔
      ∃ B : ℝ, ∀ tx : List ℝ, IsValidTxSeq T tx →
        discProfitOpt C k F p τ tx ≤ α * discProfit p τ tx (A.run tx) + B := by
  rfl

end Papers.arxiv_2406_17121

end
