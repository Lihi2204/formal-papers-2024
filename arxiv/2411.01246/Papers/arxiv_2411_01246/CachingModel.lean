module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Basic
public import CslibFrontier.DataStructure.Paging.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Insert
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Variable-Size Cost-Aware Caching Model and Offline Benchmark

This module defines the variable-size, variable-cost caching model underlying GDS and CAMP in
`main.tex` (Section 2, `arXiv:2411.01246`), together with the
offline schedule cost, the optimal offline cost `OPT(σ)`, and a bridge to the upstream
`Cslib.DataStructure.Online.Problem` and `Cslib.DataStructure.Paging` abstractions.

## Main definitions

* `Papers.arxiv_2411_01246.usedSize`: total memory footprint `∑ q ∈ M, size q` of a cache `M`.
* `Papers.arxiv_2411_01246.ValidStep`, `ValidSchedule`, `scheduleCost`, `finalState`:
  variable-size cost-aware caching transitions, trajectories, and total miss cost.
* `Papers.arxiv_2411_01246.optCost`: optimal offline cost `OPT(σ)` as the infimum of
  `scheduleCost` over all valid offline schedules.
* `Papers.arxiv_2411_01246.weightedCachingProblem`: `Cslib.DataStructure.Online.Problem`
  instance for integer-size, integer-cost caching.

## Main results

* `Papers.arxiv_2411_01246.scheduleCost_mono_cost` and `optCost_mono_cost`: monotonicity of
  offline schedule cost and `OPT(σ)` under pointwise cost reduction (`OPT(σ̄) ≤ OPT(σ)`,
  `main.tex:478-482`).
* `Papers.arxiv_2411_01246.weightedCachingProblem_validStep_of_paging`: unit-size, unit-cost
  compatibility with `Cslib.DataStructure.Paging.problem`.
-/

public section

namespace Papers.arxiv_2411_01246

open Cslib.DataStructure.Online

universe u

section BasicCache

variable {α : Type u}

/-- Total memory used by the key-value pairs currently in cache `M`. -/
@[expose]
def usedSize (size : α → ℝ) (M : Finset α) : ℝ :=
  ∑ q ∈ M, size q

@[simp]
theorem usedSize_empty (size : α → ℝ) : usedSize size ∅ = 0 :=
  Finset.sum_empty

@[simp]
theorem usedSize_singleton (size : α → ℝ) (q : α) : usedSize size {q} = size q :=
  Finset.sum_singleton size q

theorem usedSize_nonneg {size : α → ℝ} (hsize : ∀ q, 0 ≤ size q) (M : Finset α) :
    0 ≤ usedSize size M :=
  Finset.sum_nonneg fun q _ ↦ hsize q

theorem usedSize_mono {size : α → ℝ} (hsize : ∀ q, 0 ≤ size q) {M₁ M₂ : Finset α}
    (hsub : M₁ ⊆ M₂) : usedSize size M₁ ≤ usedSize size M₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ hsize q

theorem size_le_usedSize {size : α → ℝ} (hsize : ∀ q, 0 ≤ size q) {M : Finset α} {q : α}
    (hq : q ∈ M) : size q ≤ usedSize size M :=
  Finset.single_le_sum (fun x _ ↦ hsize x) hq

/-- Distributing a scalar multiple across `usedSize`. -/
theorem mul_usedSize (c : ℝ) (size : α → ℝ) (M : Finset α) :
    c * usedSize size M = ∑ q ∈ M, c * size q := by
  unfold usedSize
  rw [Finset.mul_sum]

/-- A cache configuration `M` is admissible for capacity `C` when its total size is at most `C`. -/
@[expose]
def ValidCache (size : α → ℝ) (C : ℝ) (M : Finset α) : Prop :=
  usedSize size M ≤ C

@[simp]
theorem validCache_empty {size : α → ℝ} {C : ℝ} (hC : 0 ≤ C) :
    ValidCache size C (∅ : Finset α) := by
  simpa only [ValidCache, usedSize_empty] using hC

/-- Final cache configuration reached after traversing `states` starting from `M`. -/
@[expose]
def finalState (M : Finset α) : List (Finset α) → Finset α
  | [] => M
  | M' :: Ms => finalState M' Ms

@[simp]
theorem finalState_nil (M : Finset α) : finalState M [] = M := rfl

@[simp]
theorem finalState_cons (M M' : Finset α) (Ms : List (Finset α)) :
    finalState M (M' :: Ms) = finalState M' Ms := rfl

theorem finalState_append (M : Finset α) (Ms₁ Ms₂ : List (Finset α)) :
    finalState M (Ms₁ ++ Ms₂) = finalState (finalState M Ms₁) Ms₂ := by
  induction Ms₁ generalizing M with
  | nil => rfl
  | cons M' Ms₁ ih => exact ih M'

end BasicCache

section RealModel

variable {α : Type u} [DecidableEq α]

theorem usedSize_insert_of_notMem {size : α → ℝ} {M : Finset α} {p : α} (hp : p ∉ M) :
    usedSize size (insert p M) = size p + usedSize size M :=
  Finset.sum_insert hp

theorem usedSize_erase {size : α → ℝ} {M : Finset α} {q : α} (hq : q ∈ M) :
    usedSize size (M.erase q) + size q = usedSize size M :=
  Finset.sum_erase_add M size hq

theorem usedSize_sdiff_add_inter (size : α → ℝ) (M O : Finset α) :
    usedSize size (M \ O) + usedSize size (M ∩ O) = usedSize size M := by
  unfold usedSize
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter M O), Finset.sdiff_union_inter]

/-- Valid single-step transition `M ↦ M'` serving request `p` under cache capacity `C`:
both configurations respect capacity `C`, `p` resides in `M'`, and only items from `insert p M`
are retained. (Evictions are permitted on hits as well as misses, making offline optimality
stronger.) -/
@[expose]
def ValidStep (size : α → ℝ) (C : ℝ) (M : Finset α) (p : α) (M' : Finset α) : Prop :=
  usedSize size M ≤ C ∧ usedSize size M' ≤ C ∧ p ∈ M' ∧ M' ⊆ insert p M

/-- Single-step caching cost: `0` on a cache hit (`p ∈ M`) and `cost p` on a miss (`p ∉ M`). -/
@[expose]
def stepCost (cost : α → ℝ) (M : Finset α) (p : α) : ℝ :=
  if p ∈ M then 0 else cost p

@[simp]
theorem stepCost_of_mem {cost : α → ℝ} {M : Finset α} {p : α} (hp : p ∈ M) :
    stepCost cost M p = 0 := by
  simp only [stepCost, hp, ↓reduceIte]

@[simp]
theorem stepCost_of_notMem {cost : α → ℝ} {M : Finset α} {p : α} (hp : p ∉ M) :
    stepCost cost M p = cost p := by
  simp only [stepCost, hp, ↓reduceIte]

theorem stepCost_nonneg {cost : α → ℝ} (hcost : ∀ q, 0 ≤ cost q) (M : Finset α) (p : α) :
    0 ≤ stepCost cost M p := by
  by_cases hp : p ∈ M
  · simp only [stepCost_of_mem hp, le_refl]
  · simp only [stepCost_of_notMem hp, hcost p]

@[gcongr]
theorem stepCost_mono_cost {cost₁ cost₂ : α → ℝ} (h : ∀ q, cost₁ q ≤ cost₂ q)
    (M : Finset α) (p : α) : stepCost cost₁ M p ≤ stepCost cost₂ M p := by
  by_cases hp : p ∈ M
  · simp only [stepCost_of_mem hp, le_refl]
  · simp only [stepCost_of_notMem hp, h p]

/-- A state trajectory `states` validly serves `reqs` starting from initial cache `M`. -/
@[expose]
def ValidSchedule (size : α → ℝ) (C : ℝ) (M : Finset α) :
    List α → List (Finset α) → Prop
  | [], [] => True
  | p :: ps, M' :: Ms => ValidStep size C M p M' ∧ ValidSchedule size C M' ps Ms
  | _, _ => False

/-- Total miss cost incurred along state trajectory `states` serving `reqs` starting from `M`. -/
@[expose]
def scheduleCost (cost : α → ℝ) (M : Finset α) : List α → List (Finset α) → ℝ
  | [], [] => 0
  | p :: ps, M' :: Ms => stepCost cost M p + scheduleCost cost M' ps Ms
  | _, _ => 0

@[simp]
theorem validSchedule_nil (size : α → ℝ) (C : ℝ) (M : Finset α) :
    ValidSchedule size C M [] [] :=
  trivial

@[simp]
theorem validSchedule_cons (size : α → ℝ) (C : ℝ) (M M' : Finset α) (p : α)
    (ps : List α) (Ms : List (Finset α)) :
    ValidSchedule size C M (p :: ps) (M' :: Ms) ↔
      ValidStep size C M p M' ∧ ValidSchedule size C M' ps Ms :=
  Iff.rfl

@[simp]
theorem scheduleCost_nil (cost : α → ℝ) (M : Finset α) : scheduleCost cost M [] [] = 0 := rfl

@[simp]
theorem scheduleCost_cons (cost : α → ℝ) (M M' : Finset α) (p : α)
    (ps : List α) (Ms : List (Finset α)) :
    scheduleCost cost M (p :: ps) (M' :: Ms) =
      stepCost cost M p + scheduleCost cost M' ps Ms :=
  rfl

/-- Lockstep induction along a valid caching schedule. -/
theorem ValidSchedule.induction {size : α → ℝ} {C : ℝ}
    {motive : (M : Finset α) → (reqs : List α) → (states : List (Finset α)) →
      ValidSchedule size C M reqs states → Prop}
    (nil : ∀ M, motive M [] [] trivial)
    (cons : ∀ M p ps M' Ms (hstep : ValidStep size C M p M')
      (hrest : ValidSchedule size C M' ps Ms),
      motive M' ps Ms hrest → motive M (p :: ps) (M' :: Ms) ⟨hstep, hrest⟩)
    {M : Finset α} {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size C M reqs states) : motive M reqs states hv := by
  induction reqs generalizing M states with
  | nil =>
    cases states with
    | nil => exact nil M
    | cons _ _ => cases hv
  | cons p ps ih =>
    cases states with
    | nil => cases hv
    | cons M' Ms => exact cons M p ps M' Ms hv.1 hv.2 (ih hv.2)

theorem ValidSchedule.length_eq {size : α → ℝ} {C : ℝ} {M : Finset α} {reqs : List α}
    {states : List (Finset α)} (hv : ValidSchedule size C M reqs states) :
    states.length = reqs.length := by
  induction hv using ValidSchedule.induction <;> simp only [List.length_nil, List.length_cons, *]

theorem validSchedule_append {size : α → ℝ} {C : ℝ} {M : Finset α}
    {reqs₁ reqs₂ : List α} {states₁ states₂ : List (Finset α)}
    (h₁ : ValidSchedule size C M reqs₁ states₁)
    (h₂ : ValidSchedule size C (finalState M states₁) reqs₂ states₂) :
    ValidSchedule size C M (reqs₁ ++ reqs₂) (states₁ ++ states₂) := by
  induction h₁ using ValidSchedule.induction with
  | nil => exact h₂
  | cons _ _ _ _ _ hstep _ ih => exact ⟨hstep, ih h₂⟩

theorem scheduleCost_append {cost : α → ℝ} {M : Finset α}
    {reqs₁ reqs₂ : List α} {states₁ states₂ : List (Finset α)}
    (hlen : states₁.length = reqs₁.length) :
    scheduleCost cost M (reqs₁ ++ reqs₂) (states₁ ++ states₂) =
      scheduleCost cost M reqs₁ states₁ +
        scheduleCost cost (finalState M states₁) reqs₂ states₂ := by
  induction reqs₁ generalizing M states₁ with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hlen
    subst hlen
    simp only [List.nil_append, scheduleCost_nil, finalState_nil, zero_add]
  | cons p ps ih =>
    cases states₁ with
    | nil => cases hlen
    | cons M' Ms =>
      simp only [List.cons_append, scheduleCost_cons, finalState_cons,
        ih (Nat.succ.inj hlen), add_assoc]

theorem scheduleCost_nonneg {cost : α → ℝ} (hcost : ∀ q, 0 ≤ cost q)
    (M : Finset α) (reqs : List α) (states : List (Finset α)) :
    0 ≤ scheduleCost cost M reqs states := by
  induction reqs generalizing M states with
  | nil =>
    cases states <;> simp only [scheduleCost, le_refl]
  | cons p ps ih =>
    cases states with
    | nil => simp only [scheduleCost, le_refl]
    | cons M' Ms =>
      simp only [scheduleCost_cons]
      exact add_nonneg (stepCost_nonneg hcost M p) (ih M' Ms)

theorem scheduleCost_mono_cost {cost₁ cost₂ : α → ℝ} (h : ∀ q, cost₁ q ≤ cost₂ q)
    (M : Finset α) (reqs : List α) (states : List (Finset α)) :
    scheduleCost cost₁ M reqs states ≤ scheduleCost cost₂ M reqs states := by
  induction reqs generalizing M states with
  | nil =>
    cases states <;> simp only [scheduleCost, le_refl]
  | cons p ps ih =>
    cases states with
    | nil => simp only [scheduleCost, le_refl]
    | cons M' Ms =>
      simp only [scheduleCost_cons]
      exact add_le_add (stepCost_mono_cost h M p) (ih M' Ms)

theorem scheduleCost_le_mul_of_le_mul {cost₁ cost₂ : α → ℝ} {c : ℝ}
    (h : ∀ q, cost₁ q ≤ c * cost₂ q)
    (M : Finset α) (reqs : List α) (states : List (Finset α)) :
    scheduleCost cost₁ M reqs states ≤ c * scheduleCost cost₂ M reqs states := by
  induction reqs generalizing M states with
  | nil =>
    cases states <;> simp only [scheduleCost, mul_zero, le_refl]
  | cons p ps ih =>
    cases states with
    | nil => simp only [scheduleCost, mul_zero, le_refl]
    | cons M' Ms =>
      simp only [scheduleCost_cons, mul_add]
      refine add_le_add ?_ (ih M' Ms)
      by_cases hp : p ∈ M
      · simp only [stepCost_of_mem hp, mul_zero, le_refl]
      · simp only [stepCost_of_notMem hp, h p]

/-- Optimal offline cost `OPT(σ)` from initial cache `M₀`: the infimum of `scheduleCost` over all
valid offline state trajectories serving `reqs`. -/
noncomputable def optCost (size cost : α → ℝ) (C : ℝ) (M₀ : Finset α) (reqs : List α) : ℝ :=
  sInf {v : ℝ | ∃ states, ValidSchedule size C M₀ reqs states ∧
    scheduleCost cost M₀ reqs states = v}

/-- `optCost` is bounded above by the cost of every valid offline schedule. -/
theorem optCost_le_scheduleCost {size cost : α → ℝ} {C : ℝ}
    (hcost : ∀ q, 0 ≤ cost q) {M₀ : Finset α} {reqs : List α} {states : List (Finset α)}
    (hv : ValidSchedule size C M₀ reqs states) :
    optCost size cost C M₀ reqs ≤ scheduleCost cost M₀ reqs states := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro v ⟨st, _, rfl⟩
    exact scheduleCost_nonneg hcost M₀ reqs st
  · exact ⟨states, hv, rfl⟩

/-- Any lower bound valid for every offline schedule is a lower bound on `optCost`, provided at
least one valid offline schedule exists. -/
theorem le_optCost {size cost : α → ℝ} {C b : ℝ} {M₀ : Finset α} {reqs : List α}
    (hne : ∃ states, ValidSchedule size C M₀ reqs states)
    (hb : ∀ states, ValidSchedule size C M₀ reqs states → b ≤ scheduleCost cost M₀ reqs states) :
    b ≤ optCost size cost C M₀ reqs := by
  apply le_csInf
  · rcases hne with ⟨st, hst⟩
    exact ⟨scheduleCost cost M₀ reqs st, st, hst, rfl⟩
  · rintro v ⟨st, hst, rfl⟩
    exact hb st hst

/-- A trivial valid offline schedule always exists when the initial cache is admissible and every
requested item fits in capacity `C` (keeping only `{p}` at each step). -/
theorem exists_validSchedule {size : α → ℝ} {C : ℝ} {M₀ : Finset α} {reqs : List α}
    (hM₀ : ValidCache size C M₀) (hfit : ∀ p ∈ reqs, size p ≤ C) :
    ∃ states, ValidSchedule size C M₀ reqs states := by
  induction reqs generalizing M₀ with
  | nil => exact ⟨[], trivial⟩
  | cons p ps ih =>
    have hp : size p ≤ C := hfit p List.mem_cons_self
    have hstep : ValidStep size C M₀ p {p} := by
      refine ⟨hM₀, by simpa only [usedSize_singleton] using hp, Finset.mem_singleton_self p, ?_⟩
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self p M₀)
    have hM₁ : ValidCache size C {p} := by
      simpa only [ValidCache, usedSize_singleton] using hp
    obtain ⟨Ms, hMs⟩ := ih hM₁ (fun q hq ↦ hfit q (List.mem_cons_of_mem p hq))
    exact ⟨{p} :: Ms, hstep, hMs⟩

/-- Monotonicity of `OPT` with respect to item costs (`OPT(σ̄) ≤ OPT(σ)`, `main.tex:478-482`). -/
theorem optCost_mono_cost {size cost₁ cost₂ : α → ℝ} {C : ℝ} {M₀ : Finset α} {reqs : List α}
    (hM₀ : ValidCache size C M₀) (hfit : ∀ p ∈ reqs, size p ≤ C)
    (hcost₁ : ∀ q, 0 ≤ cost₁ q) (hle : ∀ q, cost₁ q ≤ cost₂ q) :
    optCost size cost₁ C M₀ reqs ≤ optCost size cost₂ C M₀ reqs := by
  apply le_optCost (exists_validSchedule hM₀ hfit)
  intro states hv
  exact le_trans (optCost_le_scheduleCost hcost₁ hv) (scheduleCost_mono_cost hle M₀ reqs states)

end RealModel

/-! ### Bridge to `Cslib.DataStructure.Online` and `Cslib.DataStructure.Paging` -/

section CslibBridge

/-- Total integer memory footprint `∑ q ∈ M, size q` of a cache configuration `M`. -/
@[expose]
def usedSizeNat {α : Type} (size : α → ℕ) (M : Finset α) : ℕ :=
  ∑ q ∈ M, size q

/-- The variable-size, integer-cost caching problem packaged as a
`Cslib.DataStructure.Online.Problem`. -/
abbrev weightedCachingProblem (α : Type) [DecidableEq α] (size cost : α → ℕ) (k : ℕ) :
    Problem where
  State := Finset α
  Req := α
  ValidInit M := usedSizeNat size M ≤ k
  ValidStep M p M' :=
    usedSizeNat size M ≤ k ∧ usedSizeNat size M' ≤ k ∧ p ∈ M' ∧ M' ⊆ insert p M
  stepCost M p _ := if p ∈ M then 0 else cost p

/-- The empty cache is always a valid initial state for `weightedCachingProblem`. -/
theorem weightedCachingProblem_validInit_empty {α : Type} [DecidableEq α]
    (size cost : α → ℕ) (k : ℕ) :
    (weightedCachingProblem α size cost k).ValidInit ∅ := by
  simp only [weightedCachingProblem, usedSizeNat, Finset.sum_empty, Nat.zero_le]

/-- Unit-size, unit-cost `weightedCachingProblem` accepts every valid step of
`Cslib.DataStructure.Paging.problem α k` with the exact same step cost. -/
theorem weightedCachingProblem_validStep_of_paging {α : Type} [DecidableEq α]
    {k : ℕ} {M M' : Finset α} {p : α}
    (hv : Cslib.DataStructure.Paging.ValidStep k M p M') :
    (weightedCachingProblem α (fun _ ↦ 1) (fun _ ↦ 1) k).ValidStep M p M' ∧
      (weightedCachingProblem α (fun _ ↦ 1) (fun _ ↦ 1) k).stepCost M p M' =
        Cslib.DataStructure.Paging.stepCost M p M' := by
  rcases hv with ⟨hM, hM', hp', hrest⟩
  have hsub : M' ⊆ insert p M := by
    by_cases hp : p ∈ M
    · simp only [hp, ↓reduceIte] at hrest
      rw [hrest]
      exact Finset.subset_insert p M
    · simpa only [hp, ↓reduceIte] using hrest
  refine ⟨⟨?_, ?_, hp', hsub⟩, rfl⟩
  · simpa only [usedSizeNat, Finset.sum_const, smul_eq_mul, mul_one] using hM
  · simpa only [usedSizeNat, Finset.sum_const, smul_eq_mul, mul_one] using hM'

/-- Real-cast equality between `usedSizeNat` and `usedSize`. -/
theorem usedSize_natCast {α : Type} (size : α → ℕ) (M : Finset α) :
    usedSize (fun q ↦ (size q : ℝ)) M = (usedSizeNat size M : ℝ) := by
  classical
  induction M using Finset.induction_on with
  | empty => simp only [usedSize_empty, usedSizeNat, Finset.sum_empty, Nat.cast_zero]
  | insert a s ha ih =>
    simp only [usedSize_insert_of_notMem ha, usedSizeNat, Finset.sum_insert ha, Nat.cast_add]
    rw [ih]
    rfl

/-- Every valid schedule of `weightedCachingProblem α size cost k` is a real-valued `ValidSchedule`
with real-cast `scheduleCost`. -/
theorem weightedCachingProblem_validSchedule_toReal {α : Type} [DecidableEq α]
    {size cost : α → ℕ} {k : ℕ}
    {M₀ : Finset α} {reqs : List α} {states : List (Finset α)}
    (hv : (weightedCachingProblem α size cost k).ValidSchedule M₀ reqs states) :
    ValidSchedule (fun q ↦ (size q : ℝ)) (k : ℝ) M₀ reqs states ∧
      ((weightedCachingProblem α size cost k).scheduleCost M₀ reqs states : ℝ) =
        scheduleCost (fun q ↦ (cost q : ℝ)) M₀ reqs states := by
  induction reqs generalizing M₀ states with
  | nil =>
    cases states with
    | nil =>
      exact ⟨trivial, by simp only [Problem.scheduleCost, Nat.cast_zero, scheduleCost_nil]⟩
    | cons _ _ => cases hv
  | cons p ps ih =>
    cases states with
    | nil => cases hv
    | cons M' Ms =>
      rcases hv with ⟨⟨hM, hM', hp', hsub⟩, hrest⟩
      have hM_r : usedSize (fun q ↦ (size q : ℝ)) M₀ ≤ (k : ℝ) := by
        rw [usedSize_natCast]
        exact_mod_cast hM
      have hM'_r : usedSize (fun q ↦ (size q : ℝ)) M' ≤ (k : ℝ) := by
        rw [usedSize_natCast]
        exact_mod_cast hM'
      have hih := ih hrest
      refine ⟨⟨⟨hM_r, hM'_r, hp', hsub⟩, hih.1⟩, ?_⟩
      change (((if p ∈ M₀ then 0 else cost p) +
          (weightedCachingProblem α size cost k).scheduleCost M' ps Ms : ℕ) : ℝ) =
        stepCost (fun q ↦ (cost q : ℝ)) M₀ p +
          scheduleCost (fun q ↦ (cost q : ℝ)) M' ps Ms
      rw [Nat.cast_add, hih.2]
      congr 1
      by_cases hp : p ∈ M₀
      · simp only [hp, ↓reduceIte, Nat.cast_zero, stepCost_of_mem hp]
      · simp only [hp, ↓reduceIte, stepCost_of_notMem hp]

end CslibBridge

end Papers.arxiv_2411_01246
