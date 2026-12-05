module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanhui Zhu, Samik Basu, A. Pavan,
   "Regularized Unconstrained Weakly Submodular Maximization", arXiv:2408.04620,
   https://arxiv.org/abs/2408.04620, DOI: https://doi.org/10.1145/3627673.3679651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04620.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2408_04620.CaseAnalysis

/-!
# Algorithm 1 (`UP`): Relational Execution Semantics, Invariants, and Claim 5

This module formalizes the tie-breaking-independent execution semantics of Algorithm 1
(`alg:up`, `main.tex:769-795`) of Yanhui Zhu, Samik Basu, and A. Pavan,
*Regularized Unconstrained Weakly Submodular Maximization* (`arXiv:2408.04620`).

The deterministic executable implementation `upAlg`, `FreeM (ValueQuery α ℝ)` query program
`upQuery`, and Lemma 9 (`lem:time`) live in `Papers.arxiv_2408_04620.AlgorithmUPQuery`.

## Main definitions

* `Papers.arxiv_2408_04620.upEvalLimit`, `upEvalLimitNat`: the line-18 evaluation bound
  `(log (n / (γ * ε))) / ε` and its natural-number floor.
* `Papers.arxiv_2408_04620.UPState`, `UPStep`, `UPReachable`, `IsUPExecution`: relational
  specification of Algorithm 1 covering every valid priority-queue tie-breaking rule.
* `Papers.arxiv_2408_04620.UPInvariant`: full loop invariant (disjoint ground-set partition,
  key/decay tracking, and per-step domination).

## Main results

* `one_sub_pow_lt_of_gt_upEvalLimit`: exponential decay `(1 - ε)^k < (γ * ε) / n` beyond line 18.
* `upReachable_invariant`: every reachable Algorithm 1 state preserves `UPInvariant`.
* `up_claim_cost_St`: Claim 5 (`claim:cost-St`, `main.tex:1008-1011`), valid unconditionally for
  all valid executions of Algorithm 1.
-/

public section

namespace Papers.arxiv_2408_04620

open Cslib.Algorithms.Lean.Submodular

/-! ## Algorithm 1 Threshold and Exponential Decay -/

/-- Re-insertion evaluation limit `(log (n / (γ * ε))) / ε` at line 18 of Algorithm 1
(`main.tex:790`). -/
@[expose] noncomputable def upEvalLimit (n : ℕ) (γ ε : ℝ) : ℝ :=
  Real.log ((n : ℝ) / (γ * ε)) / ε

theorem upEvalLimit_eq_log_div (n : ℕ) (γ ε : ℝ) :
    upEvalLimit n γ ε = Real.log ((n : ℝ) / (γ * ε)) / ε :=
  rfl

theorem le_upEvalLimit_iff {n : ℕ} {γ ε x : ℝ} (hε : 0 < ε) :
    x ≤ upEvalLimit n γ ε ↔ x * ε ≤ Real.log ((n : ℝ) / (γ * ε)) :=
  le_div_iff₀ hε

theorem upEvalLimit_lt_iff {n : ℕ} {γ ε x : ℝ} (hε : 0 < ε) :
    upEvalLimit n γ ε < x ↔ Real.log ((n : ℝ) / (γ * ε)) < x * ε :=
  div_lt_iff₀ hε

/-- Integer floor of the evaluation limit `upEvalLimit`, governing how many failed evaluations an
element may undergo before being discarded at line 18. -/
@[expose] noncomputable def upEvalLimitNat (n : ℕ) (γ ε : ℝ) : ℕ :=
  Nat.floor (upEvalLimit n γ ε)

/-- For any positive natural number `k ≥ 1`, `(k : ℝ) ≤ upEvalLimit n γ ε` iff
`k ≤ upEvalLimitNat n γ ε`. -/
theorem nat_le_upEvalLimit_iff {n : ℕ} {γ ε : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ upEvalLimit n γ ε ↔ k ≤ upEvalLimitNat n γ ε := by
  unfold upEvalLimitNat
  by_cases h0 : 0 ≤ upEvalLimit n γ ε
  · exact (Nat.le_floor_iff h0).symm
  · push Not at h0
    have hfl : Nat.floor (upEvalLimit n γ ε) = 0 := Nat.floor_of_nonpos h0.le
    rw [hfl]
    constructor
    · intro hle
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    · intro hle; omega

/-- Exponential decay bound (`main.tex:951-957`, proved via `1 - ε ≤ exp (-ε)`): if
`0 < n`, `0 < γ`, `0 < ε < 1`, and `(k : ℝ) > log (n / (γ * ε)) / ε`, then
`(1 - ε) ^ k < (γ * ε) / n`. -/
theorem one_sub_pow_lt_of_gt_upEvalLimit {n : ℕ} {γ ε : ℝ} {k : ℕ}
    (hn : 0 < n) (hγ : 0 < γ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : upEvalLimit n γ ε < (k : ℝ)) :
    (1 - ε) ^ k < (γ * ε) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγε_pos : 0 < γ * ε := mul_pos hγ hε0
  have h1 : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hpow : (1 - ε) ^ k ≤ Real.exp (-((k : ℝ) * ε)) := by
    calc
      (1 - ε) ^ k ≤ (Real.exp (-ε)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp ((k : ℝ) * (-ε)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-((k : ℝ) * ε)) := by ring_nf
  have hlog_lt : Real.log ((n : ℝ) / (γ * ε)) < (k : ℝ) * ε := by
    have := (div_lt_iff₀ hε0).mp hk
    linarith
  have hexp_lt : Real.exp (-((k : ℝ) * ε)) < Real.exp (-Real.log ((n : ℝ) / (γ * ε))) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_eq : Real.exp (-Real.log ((n : ℝ) / (γ * ε))) = (γ * ε) / (n : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (div_pos hn_pos hγε_pos), inv_div]
  exact lt_of_le_of_lt hpow (hexp_eq ▸ hexp_lt)

/-! ## Relational Semantics of Algorithm 1 (Tie-Breaking Independent) -/

/-- One accepted addition record `(elem, tau, prevSet)` in an execution of Algorithm 1. -/
structure UPAcceptRecord (α : Type*) where
  /-- Element `v_i` added at line 14. -/
  elem : α
  /-- Priority-queue key `τ_i` popped at line 11. -/
  tau : ℝ
  /-- Partial solution `S_{i-1}` before adding `elem`. -/
  prevSet : Finset α

/-- Full state of Algorithm 1 (`alg:up`, `main.tex:769-795`) before line 7 of an iteration. -/
structure UPState (α : Type*) where
  /-- Current partial solution `S_{i-1}`. -/
  curSet : Finset α
  /-- Elements currently residing in the priority queue `PQ`. -/
  active : Finset α
  /-- Priority-queue key for each element in `active`. -/
  key : α → ℝ
  /-- Number of pops / evaluations `u(e)` performed so far for each element `e`. -/
  evalCount : α → ℕ
  /-- Sequence of accepted steps `[(v_1, τ_1, S_0), ..., (v_{i-1}, τ_{i-1}, S_{i-2})]`. -/
  accepted : List (UPAcceptRecord α)
  /-- Elements permanently discarded at line 7 (`key ≤ γ`). -/
  removedLow : Finset α
  /-- Elements permanently discarded at line 18 (`u(v) > log(n / (γ * ε)) / ε`). -/
  evicted : Finset α
  /-- Set `S_u` at which element `u` was most recently evaluated (`∅` if `evalCount u = 0`). -/
  lastEvalSet : α → Finset α

/-- Initial state of Algorithm 1 (`main.tex:775-777`) on finite ground set `V`. -/
@[expose, simps] noncomputable def upInitState {α : Type*} (g : Finset α → ℝ) (w : α → ℝ)
    (V : Finset α) : UPState α where
  curSet := ∅
  active := V
  key := fun e => g {e} / w e
  evalCount := fun _ => 0
  accepted := []
  removedLow := ∅
  evicted := ∅
  lastEvalSet := fun _ => ∅

/-- Prefix set `S_k` (`0 ≤ k ≤ records.length`) formed by the first `k` accepted elements. -/
@[expose] def upPrefixSet {α : Type*} [DecidableEq α] (records : List (UPAcceptRecord α))
    (k : ℕ) : Finset α :=
  ((records.take k).map UPAcceptRecord.elem).toFinset

@[simp] theorem upPrefixSet_zero {α : Type*} [DecidableEq α] (records : List (UPAcceptRecord α)) :
    upPrefixSet records 0 = ∅ := by
  simp [upPrefixSet]

@[simp] theorem upPrefixSet_nil {α : Type*} [DecidableEq α] (k : ℕ) :
    upPrefixSet ([] : List (UPAcceptRecord α)) k = ∅ := by
  simp [upPrefixSet]

@[simp] theorem upPrefixSet_cons_succ {α : Type*} [DecidableEq α]
    (r : UPAcceptRecord α) (rs : List (UPAcceptRecord α)) (k : ℕ) :
    upPrefixSet (r :: rs) (k + 1) = insert r.elem (upPrefixSet rs k) := by
  ext x
  simp [upPrefixSet]

theorem upPrefixSet_append_singleton {α : Type*} [DecidableEq α]
    (rs : List (UPAcceptRecord α)) (r : UPAcceptRecord α) :
    upPrefixSet (rs ++ [r]) (rs.length + 1) = insert r.elem (upPrefixSet rs rs.length) := by
  have htake : (rs ++ [r]).take (rs.length + 1) = rs ++ [r] :=
    List.take_of_length_le (by simp)
  ext x
  simp only [upPrefixSet, htake, List.take_length, List.map_append, List.map_singleton,
    List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
  tauto

theorem upPrefixSet_append_of_le {α : Type*} [DecidableEq α]
    (rs : List (UPAcceptRecord α)) (r : UPAcceptRecord α) {i : ℕ} (hi : i ≤ rs.length) :
    upPrefixSet (rs ++ [r]) i = upPrefixSet rs i := by
  simp only [upPrefixSet, List.take_append_of_le_length hi]

/-- Line 7 surviving entries: entries in `st.active` with `st.key e > γ`. -/
noncomputable def upFilteredActive {α : Type*} (γ : ℝ) (st : UPState α) :
    Finset α := by
  classical
  exact st.active.filter fun e => γ < st.key e

/-- Line 7 removed entries: entries in `st.active` with `st.key e ≤ γ`. -/
noncomputable def upLowEntries {α : Type*} (γ : ℝ) (st : UPState α) :
    Finset α := by
  classical
  exact st.active.filter fun e => st.key e ≤ γ

theorem mem_upFilteredActive {α : Type*} {γ : ℝ} {st : UPState α} {e : α} :
    e ∈ upFilteredActive γ st ↔ e ∈ st.active ∧ γ < st.key e := by
  classical
  simp [upFilteredActive]

theorem mem_upLowEntries {α : Type*} {γ : ℝ} {st : UPState α} {e : α} :
    e ∈ upLowEntries γ st ↔ e ∈ st.active ∧ st.key e ≤ γ := by
  classical
  simp [upLowEntries]

theorem upFilteredActive_subset {α : Type*} (γ : ℝ) (st : UPState α) :
    upFilteredActive γ st ⊆ st.active := fun _ h => (mem_upFilteredActive.mp h).1

theorem upLowEntries_subset {α : Type*} (γ : ℝ) (st : UPState α) :
    upLowEntries γ st ⊆ st.active := fun _ h => (mem_upLowEntries.mp h).1

private theorem upFilteredActive_union_upLowEntries {α : Type*} [DecidableEq α]
    (γ : ℝ) (st : UPState α) :
    upFilteredActive γ st ∪ upLowEntries γ st = st.active := by
  ext e
  simp only [Finset.mem_union, mem_upFilteredActive, mem_upLowEntries]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hgt : γ < st.key e
    · exact Or.inl ⟨h, hgt⟩
    · exact Or.inr ⟨h, le_of_not_gt hgt⟩

private theorem disjoint_upFilteredActive_upLowEntries {α : Type*}
    (γ : ℝ) (st : UPState α) :
    Disjoint (upFilteredActive γ st) (upLowEntries γ st) := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  rw [mem_upFilteredActive] at he1
  rw [mem_upLowEntries] at he2
  linarith

/-- Single iteration of the `while True` loop in Algorithm 1 (`main.tex:778-793`), allowing
arbitrary tie-breaking among maximum-key elements in `PQ.getTopAndRemove()`. -/
inductive UPStep {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (n : ℕ) (γ ε : ℝ) : UPState α → UPState α → Prop
  /-- Accept branch (lines 11–16): popped top element `v` satisfies
  `density g w curSet v ≥ max γ ((1 - ε) * key v)`. -/
  | accept (st : UPState α) (v : α)
      (hv_act : v ∈ upFilteredActive γ st)
      (hv_top : ∀ e ∈ upFilteredActive γ st, st.key e ≤ st.key v)
      (hpass : max γ ((1 - ε) * st.key v) ≤ density g w st.curSet v) :
      UPStep g w n γ ε st
        { curSet := insert v st.curSet
          active := (upFilteredActive γ st).erase v
          key := st.key
          evalCount := Function.update st.evalCount v (st.evalCount v + 1)
          accepted := st.accepted ++ [⟨v, st.key v, st.curSet⟩]
          removedLow := st.removedLow ∪ upLowEntries γ st
          evicted := st.evicted
          lastEvalSet := Function.update st.lastEvalSet v st.curSet }
  /-- Re-push branch (lines 11–19): `v` fails line 13 and `u(v) ≤ log(n/(γ ε))/ε`. -/
  | repush (st : UPState α) (v : α)
      (hv_act : v ∈ upFilteredActive γ st)
      (hv_top : ∀ e ∈ upFilteredActive γ st, st.key e ≤ st.key v)
      (hfail : density g w st.curSet v < max γ ((1 - ε) * st.key v))
      (hkeep : ((st.evalCount v + 1 : ℕ) : ℝ) ≤ upEvalLimit n γ ε) :
      UPStep g w n γ ε st
        { curSet := st.curSet
          active := upFilteredActive γ st
          key := Function.update st.key v (density g w st.curSet v)
          evalCount := Function.update st.evalCount v (st.evalCount v + 1)
          accepted := st.accepted
          removedLow := st.removedLow ∪ upLowEntries γ st
          evicted := st.evicted
          lastEvalSet := Function.update st.lastEvalSet v st.curSet }
  /-- Evict branch (lines 11–20): `v` fails line 13 and `u(v) > log(n/(γ ε))/ε`. -/
  | evict (st : UPState α) (v : α)
      (hv_act : v ∈ upFilteredActive γ st)
      (hv_top : ∀ e ∈ upFilteredActive γ st, st.key e ≤ st.key v)
      (hfail : density g w st.curSet v < max γ ((1 - ε) * st.key v))
      (hdrop : upEvalLimit n γ ε < ((st.evalCount v + 1 : ℕ) : ℝ)) :
      UPStep g w n γ ε st
        { curSet := st.curSet
          active := (upFilteredActive γ st).erase v
          key := Function.update st.key v (density g w st.curSet v)
          evalCount := Function.update st.evalCount v (st.evalCount v + 1)
          accepted := st.accepted
          removedLow := st.removedLow ∪ upLowEntries γ st
          evicted := insert v st.evicted
          lastEvalSet := Function.update st.lastEvalSet v st.curSet }

/-- Reflexive-transitive closure of `UPStep` starting from `upInitState g w V`. -/
inductive UPReachable {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (V : Finset α) (γ ε : ℝ) : UPState α → Prop
  | init : UPReachable g w V γ ε (upInitState g w V)
  | step {s₁ s₂ : UPState α} :
      UPReachable g w V γ ε s₁ → UPStep g w V.card γ ε s₁ s₂ → UPReachable g w V γ ε s₂

/-- Every reachable state has `st.curSet = upPrefixSet st.accepted st.accepted.length`. -/
theorem upReachable_curSet_eq {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ} {st : UPState α}
    (hreach : UPReachable g w V γ ε st) :
    st.curSet = upPrefixSet st.accepted st.accepted.length := by
  induction hreach with
  | init => simp [upInitState, upPrefixSet]
  | step _ hstep ih =>
    cases hstep with
    | accept _ _ _ _ =>
      simp only [List.length_append, List.length_singleton, upPrefixSet_append_singleton, ← ih]
    | repush _ _ _ _ _ => exact ih
    | evict _ _ _ _ _ => exact ih

/-- A complete execution of Algorithm 1 (`alg:up`, `main.tex:769-795`) on ground set `V`, ending in
a terminal state `finalState` (where `upFilteredActive γ finalState = ∅`) and outputting a prefix
set `output` maximizing `profit g w` over `{S_0, S_1, ..., S_ℓ}`. -/
structure IsUPExecution {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (V : Finset α) (γ ε : ℝ)
    (finalState : UPState α) (output : Finset α) : Prop where
  /-- `finalState` is reachable via valid `UPStep` transitions from `upInitState`. -/
  reachable : UPReachable g w V γ ε finalState
  /-- Termination condition at lines 7–9: no entry in `PQ` has key `> γ`. -/
  terminated : upFilteredActive γ finalState = ∅
  /-- Output is one of the prefix sets `S_k` (`0 ≤ k ≤ ℓ`). -/
  output_mem : ∃ k ≤ finalState.accepted.length, output = upPrefixSet finalState.accepted k
  /-- Output maximizes `profit g w` over all prefix sets `S_k` (`main.tex:774`). -/
  output_max : ∀ k ≤ finalState.accepted.length,
    profit g w (upPrefixSet finalState.accepted k) ≤ profit g w output

/-! ## Loop Invariants of Algorithm 1 -/

/-- Full invariant maintained by every `UPReachable` state. -/
structure UPInvariant {α : Type*} [DecidableEq α]
    (g : Finset α → ℝ) (w : α → ℝ) (V : Finset α) (γ ε : ℝ) (st : UPState α) : Prop where
  /-- Every ground element belongs to one of the four disjoint buckets. -/
  cover : st.curSet ∪ st.active ∪ st.removedLow ∪ st.evicted = V
  disj_cur_act : Disjoint st.curSet st.active
  disj_cur_low : Disjoint st.curSet st.removedLow
  disj_cur_ev : Disjoint st.curSet st.evicted
  disj_act_low : Disjoint st.active st.removedLow
  disj_act_ev : Disjoint st.active st.evicted
  disj_low_ev : Disjoint st.removedLow st.evicted
  /-- `curSet` equals the union of all accepted elements. -/
  curSet_eq : st.curSet = upPrefixSet st.accepted st.accepted.length
  /-- Each recorded accepted step `i` records `S_i` as `prevSet`, `v_i ∈ V \ S_i`,
  `S_{i+1} = insert v_i S_i`, and `max γ ((1 - ε) * τ_i) ≤ density g w S_i v_i`. -/
  prefix_valid : ∀ (i : ℕ) (hi : i < st.accepted.length),
    let r := st.accepted[i]
    r.elem ∈ V ∧
    r.prevSet = upPrefixSet st.accepted i ∧
    upPrefixSet st.accepted (i + 1) = insert r.elem r.prevSet ∧
    r.elem ∉ r.prevSet ∧
    max γ ((1 - ε) * r.tau) ≤ density g w r.prevSet r.elem
  /-- Every element's most recent evaluation set is a subset of `curSet`. -/
  lastEval_sub : ∀ e ∈ V, st.lastEvalSet e ⊆ st.curSet
  /-- Exact key characterization on elements not yet in `curSet`. -/
  key_spec : ∀ e ∈ V, e ∉ st.curSet →
    (st.evalCount e = 0 ∧ st.lastEvalSet e = ∅ ∧ st.key e = g {e} / w e) ∨
    (0 < st.evalCount e ∧ st.key e = density g w (st.lastEvalSet e) e)
  /-- Decay invariant on `active`: either `key e ≤ γ` or `key e ≤ (1 - ε)^u(e) * (g {e} / w e)`. -/
  active_decay : ∀ e ∈ st.active,
    st.key e ≤ γ ∨ st.key e ≤ (1 - ε) ^ st.evalCount e * (g {e} / w e)
  /-- Every element in `removedLow` satisfied `key e ≤ γ` at its last evaluation set. -/
  removedLow_le : ∀ e ∈ st.removedLow, st.key e ≤ γ
  /-- Every element in `evicted` was evaluated at least once and either had `key e ≤ γ` or
  satisfied strict exponential decay with `evalCount e > upEvalLimit V.card γ ε`. -/
  evicted_spec : ∀ e ∈ st.evicted,
    0 < st.evalCount e ∧
    (st.key e ≤ γ ∨
      (upEvalLimit V.card γ ε < (st.evalCount e : ℝ) ∧
        st.key e < (1 - ε) ^ st.evalCount e * (g {e} / w e)))
  /-- At every accepted step `i`, every element `u ∈ V \ S_i` falls into one of three cases:
  initial key `≤ max γ τ_i`, evaluated density `≤ max γ τ_i` at some `Su ⊆ S_i`, or `u ≠ v_i`
  evicted at some `Su ⊆ S_i` with `k > upEvalLimit V.card γ ε` and
  `density g w Su u < (1 - ε)^k * (g {u} / w u)`. -/
  step_domination : ∀ (i : ℕ) (hi : i < st.accepted.length),
    let r := st.accepted[i]
    ∀ u ∈ V, u ∉ r.prevSet →
      (g {u} / w u ≤ max γ r.tau) ∨
      (∃ Su, Su ⊆ r.prevSet ∧ density g w Su u ≤ max γ r.tau) ∨
      (u ≠ r.elem ∧ ∃ (Su : Finset α) (k : ℕ), Su ⊆ r.prevSet ∧
        upEvalLimit V.card γ ε < (k : ℝ) ∧
        density g w Su u < (1 - ε) ^ k * (g {u} / w u))

private theorem upInvariant_pop_facts {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ} {s₁ : UPState α}
    (ih : UPInvariant g w V γ ε s₁) {v : α} (hv_act : v ∈ upFilteredActive γ s₁) :
    upFilteredActive γ s₁ ⊆ s₁.active ∧
    upLowEntries γ s₁ ⊆ s₁.active ∧
    Disjoint (upFilteredActive γ s₁) (upLowEntries γ s₁) ∧
    upFilteredActive γ s₁ ∪ upLowEntries γ s₁ = s₁.active ∧
    v ∈ s₁.active ∧
    γ < s₁.key v ∧
    v ∉ s₁.curSet ∧
    v ∉ s₁.removedLow ∧
    v ∉ s₁.evicted ∧
    v ∉ upLowEntries γ s₁ ∧
    s₁.key v ≤ (1 - ε) ^ s₁.evalCount v * (g {v} / w v) := by
  have hfilt_sub := upFilteredActive_subset γ s₁
  have hlow_sub := upLowEntries_subset γ s₁
  have hfilt_low_disj := disjoint_upFilteredActive_upLowEntries γ s₁
  have hfilt_union := upFilteredActive_union_upLowEntries γ s₁
  have hv_in_act : v ∈ s₁.active := hfilt_sub hv_act
  have hv_gt_γ : γ < s₁.key v := (mem_upFilteredActive.mp hv_act).2
  exact ⟨hfilt_sub, hlow_sub, hfilt_low_disj, hfilt_union, hv_in_act, hv_gt_γ,
    Finset.disjoint_right.mp ih.disj_cur_act hv_in_act,
    Finset.disjoint_left.mp ih.disj_act_low hv_in_act,
    Finset.disjoint_left.mp ih.disj_act_ev hv_in_act,
    Finset.disjoint_left.mp hfilt_low_disj hv_act,
    (ih.active_decay v hv_in_act).resolve_left (not_le_of_gt hv_gt_γ)⟩

private theorem upInvariant_accept {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ} {s₁ : UPState α}
    (ih : UPInvariant g w V γ ε s₁) {v : α}
    (hv_act : v ∈ upFilteredActive γ s₁)
    (hv_top : ∀ e ∈ upFilteredActive γ s₁, s₁.key e ≤ s₁.key v)
    (hpass : max γ ((1 - ε) * s₁.key v) ≤ density g w s₁.curSet v) :
    UPInvariant g w V γ ε
      { curSet := insert v s₁.curSet
        active := (upFilteredActive γ s₁).erase v
        key := s₁.key
        evalCount := Function.update s₁.evalCount v (s₁.evalCount v + 1)
        accepted := s₁.accepted ++ [⟨v, s₁.key v, s₁.curSet⟩]
        removedLow := s₁.removedLow ∪ upLowEntries γ s₁
        evicted := s₁.evicted
        lastEvalSet := Function.update s₁.lastEvalSet v s₁.curSet } := by
  obtain ⟨hfilt_sub, hlow_sub, hfilt_low_disj, hfilt_union, hv_in_act, _, hv_not_cur,
    hv_not_low, hv_not_ev, hv_not_newlow, _⟩ := upInvariant_pop_facts ih hv_act
  have hv_V : v ∈ V := by
    rw [← ih.cover]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv_in_act))
  refine
    { cover := by
        rw [← ih.cover]
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        have hx_split : x ∈ s₁.active ↔ x ∈ upFilteredActive γ s₁ ∨ x ∈ upLowEntries γ s₁ := by
          rw [← hfilt_union, Finset.mem_union]
        by_cases hxv : x = v
        · subst hxv; tauto
        · tauto
      disj_cur_act := by
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.notMem_erase v _,
          ih.disj_cur_act.mono_right ((Finset.erase_subset _ _).trans hfilt_sub)⟩
      disj_cur_low := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_union_right]
        exact ⟨by simp [hv_not_low, hv_not_newlow],
          ih.disj_cur_low, ih.disj_cur_act.mono_right hlow_sub⟩
      disj_cur_ev := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hv_not_ev, ih.disj_cur_ev⟩
      disj_act_low := by
        rw [Finset.disjoint_union_right]
        exact ⟨ih.disj_act_low.mono_left ((Finset.erase_subset _ _).trans hfilt_sub),
          hfilt_low_disj.mono_left (Finset.erase_subset _ _)⟩
      disj_act_ev := ih.disj_act_ev.mono_left ((Finset.erase_subset _ _).trans hfilt_sub)
      disj_low_ev := by
        rw [Finset.disjoint_union_left]
        exact ⟨ih.disj_low_ev, ih.disj_act_ev.mono_left hlow_sub⟩
      curSet_eq := by
        rw [List.length_append, List.length_singleton, upPrefixSet_append_singleton, ← ih.curSet_eq]
      prefix_valid := fun i hi => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < s₁.accepted.length
        · have hget : (s₁.accepted ++ [⟨v, s₁.key v, s₁.curSet⟩])[i] = s₁.accepted[i] :=
            List.getElem_append_left hilt
          dsimp only
          rw [hget, upPrefixSet_append_of_le _ _ hilt.le,
            upPrefixSet_append_of_le _ _ (Nat.succ_le_of_lt hilt)]
          exact ih.prefix_valid i hilt
        · have hieq : i = s₁.accepted.length := by omega
          subst hieq
          have hget : (s₁.accepted ++ [⟨v, s₁.key v, s₁.curSet⟩])[s₁.accepted.length] =
              ⟨v, s₁.key v, s₁.curSet⟩ := by simp
          dsimp only
          rw [hget, upPrefixSet_append_of_le _ _ le_rfl, upPrefixSet_append_singleton,
            ← ih.curSet_eq]
          exact ⟨hv_V, rfl, rfl, hv_not_cur, hpass⟩
      lastEval_sub := fun e he => by
        dsimp only
        by_cases hev : e = v
        · subst hev; rw [Function.update_self]; exact Finset.subset_insert _ _
        · rw [Function.update_of_ne hev]
          exact (ih.lastEval_sub e he).trans (Finset.subset_insert _ _)
      key_spec := fun e he henot => by
        dsimp only at henot ⊢
        have hev : e ≠ v := fun h => by subst h; exact henot (Finset.mem_insert_self e _)
        have he_not_s1 : e ∉ s₁.curSet := fun h => henot (Finset.mem_insert_of_mem h)
        rw [Function.update_of_ne hev, Function.update_of_ne hev]
        exact ih.key_spec e he he_not_s1
      active_decay := fun e he => by
        dsimp only at he ⊢
        have he_ne : e ≠ v := Finset.ne_of_mem_erase he
        rw [Function.update_of_ne he_ne]
        exact ih.active_decay e (hfilt_sub (Finset.mem_of_mem_erase he))
      removedLow_le := fun e he => by
        dsimp only at he ⊢
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ih.removedLow_le e h1
        · exact (mem_upLowEntries.mp h2).2
      evicted_spec := fun e he => by
        dsimp only at he ⊢
        have he_ne : e ≠ v := fun h => hv_not_ev (h ▸ he)
        rw [Function.update_of_ne he_ne]
        exact ih.evicted_spec e he
      step_domination := fun i hi u huV huNot => by
        rw [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < s₁.accepted.length
        · have hget : (s₁.accepted ++ [⟨v, s₁.key v, s₁.curSet⟩])[i] = s₁.accepted[i] :=
            List.getElem_append_left hilt
          dsimp only at huNot ⊢
          rw [hget] at huNot ⊢
          exact ih.step_domination i hilt u huV huNot
        · have hieq : i = s₁.accepted.length := by omega
          subst hieq
          have hget : (s₁.accepted ++ [⟨v, s₁.key v, s₁.curSet⟩])[s₁.accepted.length] =
              ⟨v, s₁.key v, s₁.curSet⟩ := by simp
          dsimp only at huNot ⊢
          rw [hget] at huNot ⊢
          have hu_buck : u ∈ s₁.active ∨ u ∈ s₁.removedLow ∨ u ∈ s₁.evicted := by
            rw [← ih.cover] at huV
            simp only [Finset.mem_union] at huV
            tauto
          rcases hu_buck with hu_act | hu_low | hu_ev
          · have hkey_le : s₁.key u ≤ max γ (s₁.key v) := by
              by_cases hgt : γ < s₁.key u
              · exact (hv_top u (mem_upFilteredActive.mpr ⟨hu_act, hgt⟩)).trans (le_max_right _ _)
              · exact (le_of_not_gt hgt).trans (le_max_left _ _)
            rcases ih.key_spec u huV huNot with ⟨_, _, hku⟩ | ⟨_, hku⟩
            · exact Or.inl (hku ▸ hkey_le)
            · exact Or.inr (Or.inl ⟨s₁.lastEvalSet u, ih.lastEval_sub u huV, hku ▸ hkey_le⟩)
          · have hkey_le : s₁.key u ≤ max γ (s₁.key v) :=
              (ih.removedLow_le u hu_low).trans (le_max_left _ _)
            rcases ih.key_spec u huV huNot with ⟨_, _, hku⟩ | ⟨_, hku⟩
            · exact Or.inl (hku ▸ hkey_le)
            · exact Or.inr (Or.inl ⟨s₁.lastEvalSet u, ih.lastEval_sub u huV, hku ▸ hkey_le⟩)
          · obtain ⟨hpos, hev_spec⟩ := ih.evicted_spec u hu_ev
            rcases hev_spec with hle | ⟨hlim, hdec⟩
            · have hkey_le : s₁.key u ≤ max γ (s₁.key v) := hle.trans (le_max_left _ _)
              rcases ih.key_spec u huV huNot with ⟨_, _, hku⟩ | ⟨_, hku⟩
              · exact Or.inl (hku ▸ hkey_le)
              · exact Or.inr (Or.inl ⟨s₁.lastEvalSet u, ih.lastEval_sub u huV, hku ▸ hkey_le⟩)
            · rcases ih.key_spec u huV huNot with ⟨h0, _, _⟩ | ⟨_, hku⟩
              · omega
              · have huv : u ≠ v := fun h => hv_not_ev (h ▸ hu_ev)
                exact Or.inr (Or.inr ⟨huv, s₁.lastEvalSet u, s₁.evalCount u,
                  ih.lastEval_sub u huV, hlim, hku ▸ hdec⟩) }

private theorem upInvariant_repush {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ} {s₁ : UPState α}
    (hε1 : ε < 1) (ih : UPInvariant g w V γ ε s₁) {v : α}
    (hv_act : v ∈ upFilteredActive γ s₁)
    (hfail : density g w s₁.curSet v < max γ ((1 - ε) * s₁.key v)) :
    UPInvariant g w V γ ε
      { curSet := s₁.curSet
        active := upFilteredActive γ s₁
        key := Function.update s₁.key v (density g w s₁.curSet v)
        evalCount := Function.update s₁.evalCount v (s₁.evalCount v + 1)
        accepted := s₁.accepted
        removedLow := s₁.removedLow ∪ upLowEntries γ s₁
        evicted := s₁.evicted
        lastEvalSet := Function.update s₁.lastEvalSet v s₁.curSet } := by
  obtain ⟨hfilt_sub, hlow_sub, hfilt_low_disj, hfilt_union, _, _, _,
    hv_not_low, hv_not_ev, hv_not_newlow, hv_decay_old⟩ := upInvariant_pop_facts ih hv_act
  refine
    { cover := by
        rw [← ih.cover]
        ext x
        simp only [Finset.mem_union]
        have hx_split : x ∈ s₁.active ↔ x ∈ upFilteredActive γ s₁ ∨ x ∈ upLowEntries γ s₁ := by
          rw [← hfilt_union, Finset.mem_union]
        tauto
      disj_cur_act := ih.disj_cur_act.mono_right hfilt_sub
      disj_cur_low := Finset.disjoint_union_right.mpr
        ⟨ih.disj_cur_low, ih.disj_cur_act.mono_right hlow_sub⟩
      disj_cur_ev := ih.disj_cur_ev
      disj_act_low := Finset.disjoint_union_right.mpr
        ⟨ih.disj_act_low.mono_left hfilt_sub, hfilt_low_disj⟩
      disj_act_ev := ih.disj_act_ev.mono_left hfilt_sub
      disj_low_ev := Finset.disjoint_union_left.mpr
        ⟨ih.disj_low_ev, ih.disj_act_ev.mono_left hlow_sub⟩
      curSet_eq := ih.curSet_eq
      prefix_valid := ih.prefix_valid
      lastEval_sub := fun e he => by
        dsimp only
        by_cases hev : e = v
        · subst hev; rw [Function.update_self]
        · rw [Function.update_of_ne hev]; exact ih.lastEval_sub e he
      key_spec := fun e he henot => by
        dsimp only at henot ⊢
        by_cases hev : e = v
        · subst hev
          rw [Function.update_self, Function.update_self, Function.update_self]
          exact Or.inr ⟨Nat.succ_pos _, rfl⟩
        · rw [Function.update_of_ne hev, Function.update_of_ne hev, Function.update_of_ne hev]
          exact ih.key_spec e he henot
      active_decay := fun e he => by
        dsimp only at he ⊢
        by_cases hev : e = v
        · subst hev
          rw [Function.update_self, Function.update_self]
          by_cases hle : density g w s₁.curSet e ≤ γ
          · exact Or.inl hle
          · push Not at hle
            have hlt : density g w s₁.curSet e < (1 - ε) * s₁.key e := by
              rcases lt_max_iff.mp hfail with h1 | h2
              · linarith
              · exact h2
            have hmul : (1 - ε) * s₁.key e ≤
                (1 - ε) ^ (s₁.evalCount e + 1) * (g {e} / w e) := by
              rw [pow_succ', mul_assoc]
              exact mul_le_mul_of_nonneg_left hv_decay_old (by linarith)
            exact Or.inr (hlt.le.trans hmul)
        · rw [Function.update_of_ne hev, Function.update_of_ne hev]
          exact ih.active_decay e (hfilt_sub he)
      removedLow_le := fun e he => by
        dsimp only at he ⊢
        have hev : e ≠ v := by
          intro h; subst h
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hv_not_low h1
          · exact hv_not_newlow h2
        rw [Function.update_of_ne hev]
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ih.removedLow_le e h1
        · exact (mem_upLowEntries.mp h2).2
      evicted_spec := fun e he => by
        dsimp only at he ⊢
        have hev : e ≠ v := fun h => hv_not_ev (h ▸ he)
        rw [Function.update_of_ne hev, Function.update_of_ne hev]
        exact ih.evicted_spec e he
      step_domination := ih.step_domination }

private theorem upInvariant_evict {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ} {s₁ : UPState α}
    (hε1 : ε < 1) (ih : UPInvariant g w V γ ε s₁) {v : α}
    (hv_act : v ∈ upFilteredActive γ s₁)
    (hfail : density g w s₁.curSet v < max γ ((1 - ε) * s₁.key v))
    (hdrop : upEvalLimit V.card γ ε < ((s₁.evalCount v + 1 : ℕ) : ℝ)) :
    UPInvariant g w V γ ε
      { curSet := s₁.curSet
        active := (upFilteredActive γ s₁).erase v
        key := Function.update s₁.key v (density g w s₁.curSet v)
        evalCount := Function.update s₁.evalCount v (s₁.evalCount v + 1)
        accepted := s₁.accepted
        removedLow := s₁.removedLow ∪ upLowEntries γ s₁
        evicted := insert v s₁.evicted
        lastEvalSet := Function.update s₁.lastEvalSet v s₁.curSet } := by
  obtain ⟨hfilt_sub, hlow_sub, hfilt_low_disj, hfilt_union, _, _, hv_not_cur,
    hv_not_low, hv_not_ev, hv_not_newlow, hv_decay_old⟩ := upInvariant_pop_facts ih hv_act
  refine
    { cover := by
        rw [← ih.cover]
        ext x
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        have hx_split : x ∈ s₁.active ↔ x ∈ upFilteredActive γ s₁ ∨ x ∈ upLowEntries γ s₁ := by
          rw [← hfilt_union, Finset.mem_union]
        by_cases hxv : x = v
        · subst hxv; tauto
        · tauto
      disj_cur_act := ih.disj_cur_act.mono_right ((Finset.erase_subset _ _).trans hfilt_sub)
      disj_cur_low := Finset.disjoint_union_right.mpr
        ⟨ih.disj_cur_low, ih.disj_cur_act.mono_right hlow_sub⟩
      disj_cur_ev := Finset.disjoint_insert_right.mpr ⟨hv_not_cur, ih.disj_cur_ev⟩
      disj_act_low := Finset.disjoint_union_right.mpr
        ⟨ih.disj_act_low.mono_left ((Finset.erase_subset _ _).trans hfilt_sub),
          hfilt_low_disj.mono_left (Finset.erase_subset _ _)⟩
      disj_act_ev := Finset.disjoint_insert_right.mpr
        ⟨Finset.notMem_erase v _,
          ih.disj_act_ev.mono_left ((Finset.erase_subset _ _).trans hfilt_sub)⟩
      disj_low_ev := by
        rw [Finset.disjoint_union_left, Finset.disjoint_insert_right,
          Finset.disjoint_insert_right]
        exact ⟨⟨hv_not_low, ih.disj_low_ev⟩, ⟨hv_not_newlow, ih.disj_act_ev.mono_left hlow_sub⟩⟩
      curSet_eq := ih.curSet_eq
      prefix_valid := ih.prefix_valid
      lastEval_sub := fun e he => by
        dsimp only
        by_cases hev : e = v
        · subst hev; rw [Function.update_self]
        · rw [Function.update_of_ne hev]; exact ih.lastEval_sub e he
      key_spec := fun e he henot => by
        dsimp only at henot ⊢
        by_cases hev : e = v
        · subst hev
          rw [Function.update_self, Function.update_self, Function.update_self]
          exact Or.inr ⟨Nat.succ_pos _, rfl⟩
        · rw [Function.update_of_ne hev, Function.update_of_ne hev, Function.update_of_ne hev]
          exact ih.key_spec e he henot
      active_decay := fun e he => by
        dsimp only at he ⊢
        have hev : e ≠ v := Finset.ne_of_mem_erase he
        rw [Function.update_of_ne hev, Function.update_of_ne hev]
        exact ih.active_decay e (hfilt_sub (Finset.mem_of_mem_erase he))
      removedLow_le := fun e he => by
        dsimp only at he ⊢
        have hev : e ≠ v := by
          intro h; subst h
          rcases Finset.mem_union.mp he with h1 | h2
          · exact hv_not_low h1
          · exact hv_not_newlow h2
        rw [Function.update_of_ne hev]
        rcases Finset.mem_union.mp he with h1 | h2
        · exact ih.removedLow_le e h1
        · exact (mem_upLowEntries.mp h2).2
      evicted_spec := fun e he => by
        dsimp only at he ⊢
        rcases Finset.mem_insert.mp he with rfl | he_old
        · rw [Function.update_self, Function.update_self]
          refine ⟨Nat.succ_pos _, ?_⟩
          by_cases hle : density g w s₁.curSet e ≤ γ
          · exact Or.inl hle
          · push Not at hle
            have hlt : density g w s₁.curSet e < (1 - ε) * s₁.key e := by
              rcases lt_max_iff.mp hfail with h1 | h2
              · linarith
              · exact h2
            have hmul : (1 - ε) * s₁.key e ≤
                (1 - ε) ^ (s₁.evalCount e + 1) * (g {e} / w e) := by
              rw [pow_succ', mul_assoc]
              exact mul_le_mul_of_nonneg_left hv_decay_old (by linarith)
            exact Or.inr ⟨hdrop, lt_of_lt_of_le hlt hmul⟩
        · have hev : e ≠ v := fun h => hv_not_ev (h ▸ he_old)
          rw [Function.update_of_ne hev, Function.update_of_ne hev]
          exact ih.evicted_spec e he_old
      step_domination := ih.step_domination }

/-- Every state reachable by `UPStep` preserves `UPInvariant` (for `ε < 1`). -/
theorem upReachable_invariant {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε : ℝ}
    (hε1 : ε < 1) {st : UPState α} (hreach : UPReachable g w V γ ε st) :
    UPInvariant g w V γ ε st := by
  induction hreach with
  | init =>
    exact
      { cover := by simp [upInitState]
        disj_cur_act := by simp [upInitState]
        disj_cur_low := by simp [upInitState]
        disj_cur_ev := by simp [upInitState]
        disj_act_low := by simp [upInitState]
        disj_act_ev := by simp [upInitState]
        disj_low_ev := by simp [upInitState]
        curSet_eq := by simp [upInitState, upPrefixSet]
        prefix_valid := fun i hi => by simp [upInitState] at hi
        lastEval_sub := fun _ _ => by simp [upInitState]
        key_spec := fun _ _ _ => Or.inl ⟨rfl, rfl, rfl⟩
        active_decay := fun _ _ => Or.inr (by simp [upInitState])
        removedLow_le := fun _ h => by simp [upInitState] at h
        evicted_spec := fun _ h => by simp [upInitState] at h
        step_domination := fun i hi => by simp [upInitState] at hi }
  | step _ hstep ih =>
    cases hstep with
    | accept v hv_act hv_top hpass => exact upInvariant_accept ih hv_act hv_top hpass
    | repush v hv_act _ hfail _ => exact upInvariant_repush hε1 ih hv_act hfail
    | evict v hv_act _ hfail hdrop => exact upInvariant_evict hε1 ih hv_act hfail hdrop

/-! ## Claim 5 (`claim:cost-St`, `main.tex:1008-1011`) -/

/-- **Claim 5 (`claim:cost-St`, `main.tex:1008-1011`)**: unconditionally valid for every valid
execution of Algorithm 1 (`UP`) with `γ ∈ (0, 1]` and `ε ∈ (0, 1)`. If `t` (`1 ≤ t ≤ ℓ`) satisfies
`c(S_{t-1}) < A / (γ * (1 - ε)) ≤ c(S_t)`, then `A - γ * (1 - ε) * c(S_{t-1}) < w (v_t)`. -/
theorem up_claim_cost_St {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {V : Finset α} {γ ε A : ℝ}
    {st : UPState α} {out : Finset α}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hexec : IsUPExecution g w V γ ε st out)
    {t : ℕ} (ht1 : 1 ≤ t) (ht_le : t ≤ st.accepted.length)
    (hprev : modularCost w (upPrefixSet st.accepted (t - 1)) < A / (γ * (1 - ε)))
    (hcurr : A / (γ * (1 - ε)) ≤ modularCost w (upPrefixSet st.accepted t)) :
    A - γ * (1 - ε) * modularCost w (upPrefixSet st.accepted (t - 1)) <
      w (st.accepted[t - 1]'(by omega)).elem := by
  have hinv := upReachable_invariant hε1 hexec.reachable
  obtain ⟨_, hprev_eq, hnext_eq, hnotmem, _⟩ := hinv.prefix_valid (t - 1) (by omega)
  have ht_sub : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  have hset_eq : upPrefixSet st.accepted t =
      insert (st.accepted[t - 1]'(by omega)).elem (upPrefixSet st.accepted (t - 1)) := by
    calc
      upPrefixSet st.accepted t = upPrefixSet st.accepted (t - 1 + 1) := by rw [ht_sub]
      _ = insert (st.accepted[t - 1]'(by omega)).elem (st.accepted[t - 1]'(by omega)).prevSet :=
        hnext_eq
      _ = insert (st.accepted[t - 1]'(by omega)).elem (upPrefixSet st.accepted (t - 1)) := by
        rw [hprev_eq]
  have hcost_eq : modularCost w (upPrefixSet st.accepted t) =
      modularCost w (upPrefixSet st.accepted (t - 1)) +
        w (st.accepted[t - 1]'(by omega)).elem := by
    rw [hset_eq]
    exact modularCost_insert w (hprev_eq ▸ hnotmem)
  have hα0 : 0 < γ * (1 - ε) := mul_pos hγ0 (by linarith)
  have hα1 : γ * (1 - ε) < 1 := by nlinarith
  exact (claim_cost_St_strict hα0 hα1 hprev (hcost_eq ▸ hcurr)).2

/-! ## Deterministic-Step Uniqueness Lemmas for Strict-Maximum Keys -/

private theorem upFilteredActive_eq_of_strict_max {α : Type*}
    {γ : ℝ} {st : UPState α} {v₀ v : α}
    (hv₀ : v₀ ∈ upFilteredActive γ st)
    (hstrict : ∀ e ∈ upFilteredActive γ st, e ≠ v₀ → st.key e < st.key v₀)
    (hv : v ∈ upFilteredActive γ st)
    (htop : ∀ e ∈ upFilteredActive γ st, st.key e ≤ st.key v) :
    v = v₀ := by
  by_contra hne
  have hlt := hstrict v hv hne
  have hle := htop v₀ hv₀
  linarith

/-- If `v₀` is the unique strict maximum in `upFilteredActive γ st` and passes line 13, then every
`UPStep` from `st` must take the `accept` branch on `v₀`. -/
theorem upStep_unique_accept {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {γ ε : ℝ} {st s' : UPState α}
    (v₀ : α) (hv₀ : v₀ ∈ upFilteredActive γ st)
    (hstrict : ∀ e ∈ upFilteredActive γ st, e ≠ v₀ → st.key e < st.key v₀)
    (hpass₀ : max γ ((1 - ε) * st.key v₀) ≤ density g w st.curSet v₀)
    (hstep : UPStep g w n γ ε st s') :
    s' =
      { curSet := insert v₀ st.curSet
        active := (upFilteredActive γ st).erase v₀
        key := st.key
        evalCount := Function.update st.evalCount v₀ (st.evalCount v₀ + 1)
        accepted := st.accepted ++ [⟨v₀, st.key v₀, st.curSet⟩]
        removedLow := st.removedLow ∪ upLowEntries γ st
        evicted := st.evicted
        lastEvalSet := Function.update st.lastEvalSet v₀ st.curSet } := by
  cases hstep with
  | accept v hv htop _ =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    rfl
  | repush v hv htop hfail _ =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith
  | evict v hv htop hfail _ =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith

/-- If `v₀` is the unique strict maximum in `upFilteredActive γ st`, fails line 13, and remains
within the line-18 evaluation budget, then every `UPStep` from `st` must take the `repush` branch
on `v₀`. -/
theorem upStep_unique_repush {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {γ ε : ℝ} {st s' : UPState α}
    (v₀ : α) (hv₀ : v₀ ∈ upFilteredActive γ st)
    (hstrict : ∀ e ∈ upFilteredActive γ st, e ≠ v₀ → st.key e < st.key v₀)
    (hfail₀ : density g w st.curSet v₀ < max γ ((1 - ε) * st.key v₀))
    (hkeep₀ : ((st.evalCount v₀ + 1 : ℕ) : ℝ) ≤ upEvalLimit n γ ε)
    (hstep : UPStep g w n γ ε st s') :
    s' =
      { curSet := st.curSet
        active := upFilteredActive γ st
        key := Function.update st.key v₀ (density g w st.curSet v₀)
        evalCount := Function.update st.evalCount v₀ (st.evalCount v₀ + 1)
        accepted := st.accepted
        removedLow := st.removedLow ∪ upLowEntries γ st
        evicted := st.evicted
        lastEvalSet := Function.update st.lastEvalSet v₀ st.curSet } := by
  cases hstep with
  | accept v hv htop hpass =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith
  | repush v hv htop _ _ =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    rfl
  | evict v hv htop _ hdrop =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith

/-- If `v₀` is the unique strict maximum in `upFilteredActive γ st`, fails line 13, and exceeds the
line-18 evaluation budget, then every `UPStep` from `st` must take the `evict` branch on `v₀`. -/
theorem upStep_unique_evict {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {γ ε : ℝ} {st s' : UPState α}
    (v₀ : α) (hv₀ : v₀ ∈ upFilteredActive γ st)
    (hstrict : ∀ e ∈ upFilteredActive γ st, e ≠ v₀ → st.key e < st.key v₀)
    (hfail₀ : density g w st.curSet v₀ < max γ ((1 - ε) * st.key v₀))
    (hdrop₀ : upEvalLimit n γ ε < ((st.evalCount v₀ + 1 : ℕ) : ℝ))
    (hstep : UPStep g w n γ ε st s') :
    s' =
      { curSet := st.curSet
        active := (upFilteredActive γ st).erase v₀
        key := Function.update st.key v₀ (density g w st.curSet v₀)
        evalCount := Function.update st.evalCount v₀ (st.evalCount v₀ + 1)
        accepted := st.accepted
        removedLow := st.removedLow ∪ upLowEntries γ st
        evicted := insert v₀ st.evicted
        lastEvalSet := Function.update st.lastEvalSet v₀ st.curSet } := by
  cases hstep with
  | accept v hv htop hpass =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith
  | repush v hv htop _ hkeep =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    linarith
  | evict v hv htop _ _ =>
    have heq := upFilteredActive_eq_of_strict_max hv₀ hstrict hv htop
    subst heq
    rfl

/-- No `UPStep` can leave a terminal state (`upFilteredActive γ st = ∅`). -/
theorem upStep_none_of_empty {α : Type*} [DecidableEq α]
    {g : Finset α → ℝ} {w : α → ℝ} {n : ℕ} {γ ε : ℝ} {st s' : UPState α}
    (hempty : upFilteredActive γ st = ∅) (hstep : UPStep g w n γ ε st s') : False := by
  cases hstep with
  | accept v hv _ _ => rw [hempty] at hv; exact Finset.notMem_empty v hv
  | repush v hv _ _ _ => rw [hempty] at hv; exact Finset.notMem_empty v hv
  | evict v hv _ _ _ => rw [hempty] at hv; exact Finset.notMem_empty v hv

end Papers.arxiv_2408_04620
