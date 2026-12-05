module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11109.AdversaryLowerBound
public import Papers.arxiv_2402_11109.Agreeable
public import Papers.arxiv_2402_11109.AgreeableRuntime
public import Papers.arxiv_2402_11109.Defs
public import Papers.arxiv_2402_11109.LowerBoundOpt
public import Papers.arxiv_2402_11109.MainAlgorithm
public import Papers.arxiv_2402_11109.Reduction
public import Papers.arxiv_2402_11109.TheoremMain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate instances (`K = 3` heterogeneous machine types with
non-power-of-2 costs, `n = 4` agreeable jobs, `n = 5` non-agreeable jobs, and a 4-interval valid
interval assignment across 3 machine types) witnessing joint satisfiability and non-vacuity of the
main definitions and theorems in `Papers.arxiv_2402_11109`.

## Main definitions

- `witnessSpec`: concrete 3-type `MachineSpec` with capacities `(1, 3, 8)` and costs `(1, 5/2, 5)`.
- `witnessPow2Spec`: concrete `Pow2MachineSpec` with doubling capacities `B_k = 2^k`.
- `witnessAgreeableJobs`: 4-job agreeable instance on `{0, 1, 2, 3}`.
- `witnessNonAgreeableJobs`: 5-job non-agreeable instance on `{0, 1, 2, 3, 4}`.
- `witnessIntervalAssignment`: 4-entry `IsValidIntervalAssignment` exercising types `0, 1, 2` and
  non-trivial same-type disjointness on type `0`.

## Main results

- `witness_agreeable_nonvacuous`: concrete instantiation of `theorem_agreeable` on `witnessSpec` and
  `witnessAgreeableJobs` with strictly positive optimal cost.
- `witness_main_nonvacuous`: concrete instantiation of `theorem_main` on `witnessSpec` and
  `witnessNonAgreeableJobs` with strictly positive optimal cost.
- `witness_intervalAssignment_valid`: `IsValidIntervalAssignment` and `2 ≤ optCost` on
  `witnessPow2Spec` and `witnessNonAgreeableJobs`.
- `witness_lb_nonvacuous`: concrete instantiation of `theorem_lb` at `c = 3 / 2 < 2`.
- `witness_cost_per_person_nonvacuous`: concrete instantiation of `prop_cost_per_person`.
-/

public section

namespace Papers.arxiv_2402_11109

/-- Concrete 3-type heterogeneous `MachineSpec`: capacities `(1, 3, 8)` and non-power-of-2 costs
`(1, 5/2, 5)`. -/
noncomputable def witnessSpec : MachineSpec where
  numTypes := 3
  numTypes_pos := by omega
  capacity := ![1, 3, 8]
  cost := ![1, 5 / 2, 5]
  capacity_pos k := by fin_cases k <;> simp
  capacity_strictMono i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  cost_ge_one k := by fin_cases k <;> norm_num
  cost_strictMono i j hij := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_lt_mk] at hij <;> try omega
    all_goals norm_num

/-- Concrete normalized `Pow2MachineSpec` with doubling capacities `B_k = 2 ^ k`. -/
def witnessPow2Spec : Pow2MachineSpec where
  capacity k := 2 ^ k
  capacity_pos k := Nat.one_le_two_pow
  two_mul_capacity_le k := by rw [pow_succ, mul_comm]

/-- Concrete 4-job agreeable instance on `{0, 1, 2, 3}` with overlapping windows
`[0, 3], [1, 4], [2, 5], [2, 6]`. -/
def witnessAgreeableJobs : ℕ → Job
  | 0 => ⟨0, 3, by omega⟩
  | 1 => ⟨1, 4, by omega⟩
  | 2 => ⟨2, 5, by omega⟩
  | 3 => ⟨2, 6, by omega⟩
  | _ => ⟨7, 8, by omega⟩

/-- `witnessAgreeableJobs` has agreeable deadlines on `{0, 1, 2, 3}`. -/
theorem witnessAgreeableJobs_agreeable :
    Agreeable witnessAgreeableJobs ({0, 1, 2, 3} : Finset ℕ) := by
  rw [agreeable_iff]
  intro i hi j hj hrel
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
    simp [witnessAgreeableJobs] at hrel ⊢

/-- Concrete 5-job non-agreeable instance on `{0, 1, 2, 3, 4}` with windows
`[0, 6], [1, 3], [2, 5], [2, 4], [5, 7]`. -/
def witnessNonAgreeableJobs : ℕ → Job
  | 0 => ⟨0, 6, by omega⟩
  | 1 => ⟨1, 3, by omega⟩
  | 2 => ⟨2, 5, by omega⟩
  | 3 => ⟨2, 4, by omega⟩
  | 4 => ⟨5, 7, by omega⟩
  | _ => ⟨8, 9, by omega⟩

/-- `witnessNonAgreeableJobs` is genuinely non-agreeable on `{0, 1, 2, 3, 4}`: job `0` arrives
strictly before job `1` (`0 < 1`) but has a strictly later deadline (`6 > 3`). -/
theorem witnessNonAgreeableJobs_not_agreeable :
    ¬ Agreeable witnessNonAgreeableJobs ({0, 1, 2, 3, 4} : Finset ℕ) := by
  rw [agreeable_iff]
  intro h
  have hle := h 0 (by simp) 1 (by simp) (by simp [witnessNonAgreeableJobs])
  simp [witnessNonAgreeableJobs] at hle

/-- Helper: any nonempty job set has `optCost ≥ M.cost M.typeZero > 0`. -/
private theorem optCost_pos_of_nonempty (M : MachineSpec) (job : ℕ → Job) {J : Finset ℕ}
    (hne : J.Nonempty) : 0 < optCost M.capacity M.cost job J := by
  have hc0 : 0 < M.cost M.typeZero := M.cost_pos M.typeZero
  have hle : M.cost M.typeZero ≤ optCost M.capacity M.cost job J := by
    apply le_optCost M.typeZero (M.capacity_pos M.typeZero)
    intro S hS
    obtain ⟨j, hj⟩ := hne
    obtain ⟨X, hX, _⟩ := hS.covers j hj
    cases S with
    | nil => simp at hX
    | cons Y tl =>
      rw [scheduleCost_cons]
      have hY : M.cost M.typeZero ≤ M.cost Y.machineType := M.cost_typeZero_le Y.machineType
      have htl : 0 ≤ scheduleCost M.cost tl := scheduleCost_nonneg M.cost_nonneg tl
      linarith
  linarith

/-- Non-vacuity witness for `theorem_agreeable`: on `witnessSpec` (`K = 3`) and
`witnessAgreeableJobs` (`n = 4`), `optCost > 0`, `greedyOnlineAlg` is 2-competitive, and
`greedyTimed` produces a valid 2-competitive schedule in `O(n K + n log n)` time. -/
theorem witness_agreeable_nonvacuous :
    0 < optCost witnessSpec.capacity witnessSpec.cost witnessAgreeableJobs {0, 1, 2, 3} ∧
    IsValidSchedule witnessSpec.capacity witnessAgreeableJobs {0, 1, 2, 3}
      (greedyTimed witnessSpec witnessAgreeableJobs [0, 1, 2, 3]).ret ∧
    scheduleCost witnessSpec.cost
      (greedyTimed witnessSpec witnessAgreeableJobs [0, 1, 2, 3]).ret ≤
      2 * optCost witnessSpec.capacity witnessSpec.cost witnessAgreeableJobs {0, 1, 2, 3} ∧
    (greedyTimed witnessSpec witnessAgreeableJobs [0, 1, 2, 3]).time ≤
      4 * 3 + 4 * Nat.clog 2 4 + 2 * 4 * (Nat.clog 2 5 + 7) + 2 := by
  have hnd : ([0, 1, 2, 3] : List ℕ).Nodup := by decide
  have hset : ([0, 1, 2, 3] : List ℕ).toFinset = ({0, 1, 2, 3} : Finset ℕ) := by decide
  have hthm := (theorem_agreeable witnessSpec).2 witnessAgreeableJobs [0, 1, 2, 3] hnd
    (hset.symm ▸ witnessAgreeableJobs_agreeable)
  rw [hset] at hthm
  refine ⟨optCost_pos_of_nonempty witnessSpec witnessAgreeableJobs ⟨0, by simp⟩,
    hthm.1, hthm.2.1, ?_⟩
  simpa [witnessSpec] using hthm.2.2

/-- Non-vacuity witness for `theorem_main`: on `witnessSpec` (`K = 3`) and the non-agreeable
instance `witnessNonAgreeableJobs` (`n = 5`), `optCost > 0`, `mainOnlineAlg` is 8-competitive, and
`mainTimed` produces a valid 8-competitive schedule in `O(n log n)` time. -/
theorem witness_main_nonvacuous :
    0 < optCost witnessSpec.capacity witnessSpec.cost witnessNonAgreeableJobs {0, 1, 2, 3, 4} ∧
    IsValidSchedule witnessSpec.capacity witnessNonAgreeableJobs {0, 1, 2, 3, 4}
      (mainTimed witnessSpec witnessNonAgreeableJobs [0, 1, 2, 3, 4]).ret ∧
    scheduleCost witnessSpec.cost
      (mainTimed witnessSpec witnessNonAgreeableJobs [0, 1, 2, 3, 4]).ret ≤
      8 * optCost witnessSpec.capacity witnessSpec.cost witnessNonAgreeableJobs {0, 1, 2, 3, 4} ∧
    (mainTimed witnessSpec witnessNonAgreeableJobs [0, 1, 2, 3, 4]).time ≤
      5 * Nat.clog 2 5 + 5 * (5 * Nat.clog 2 6 + 22) + 2 := by
  have hnd : ([0, 1, 2, 3, 4] : List ℕ).Nodup := by decide
  have hset : ([0, 1, 2, 3, 4] : List ℕ).toFinset = ({0, 1, 2, 3, 4} : Finset ℕ) := by decide
  have hthm := (theorem_main witnessSpec).2 witnessNonAgreeableJobs [0, 1, 2, 3, 4] hnd
  rw [hset] at hthm
  refine ⟨optCost_pos_of_nonempty witnessSpec witnessNonAgreeableJobs ⟨0, by simp⟩,
    hthm.1, hthm.2.1, ?_⟩
  simpa using hthm.2.2

/-- Concrete 4-entry interval assignment on `witnessPow2Spec` and `witnessNonAgreeableJobs` across
machine types `0, 1, 2` (with two disjoint type-`0` intervals `[1, 3]` and `[5, 7]`). -/
def witnessIntervalAssignment : List (IntervalEntry ℕ) :=
  [ ⟨1, 3, by omega, 0, {1}⟩,
    ⟨2, 4, by omega, 1, {3}⟩,
    ⟨0, 6, by omega, 2, {0, 2}⟩,
    ⟨5, 7, by omega, 0, {4}⟩ ]

/-- Non-vacuity witness for Definition `def: characterization` and Lemma `lem: valid-assgn-lb`:
`witnessIntervalAssignment` is a valid interval assignment of total weight `sigma = 8`, yielding
the non-trivial lower bound `2 ≤ optCost` on `witnessPow2Spec` and `witnessNonAgreeableJobs`. -/
theorem witness_intervalAssignment_valid :
    IsValidIntervalAssignment witnessPow2Spec witnessNonAgreeableJobs {0, 1, 2, 3, 4}
      witnessIntervalAssignment ∧
    sigma witnessIntervalAssignment = 8 ∧
    2 ≤ optCost witnessPow2Spec.capacity Pow2MachineSpec.cost
      witnessNonAgreeableJobs {0, 1, 2, 3, 4} := by
  have hval : IsValidIntervalAssignment witnessPow2Spec witnessNonAgreeableJobs {0, 1, 2, 3, 4}
      witnessIntervalAssignment := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [witnessIntervalAssignment, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e he
      simp only [witnessIntervalAssignment, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · simp [intervalTargetCard_zero]
      · simp [intervalTargetCard_of_ne_zero, witnessPow2Spec]
      · simp [intervalTargetCard_of_ne_zero, witnessPow2Spec]
      · simp [intervalTargetCard_zero]
    · intro e he j hj
      simp only [witnessIntervalAssignment, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj <;>
        rcases hj with rfl | rfl <;> simp [witnessNonAgreeableJobs]
    · simp only [witnessIntervalAssignment, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, by simp⟩
      · rintro e (rfl | rfl | rfl) hty <;> simp at hty ⊢
      · rintro e (rfl | rfl) hty <;> simp at hty
      · rintro e rfl hty; simp at hty
    · simp only [witnessIntervalAssignment, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
        or_false, List.Pairwise.nil, and_true]
      refine ⟨?_, ?_, ?_, by simp⟩
      · rintro e (rfl | rfl | rfl) <;> decide
      · rintro e (rfl | rfl) <;> decide
      · rintro e rfl; decide
  have hsig : sigma witnessIntervalAssignment = 8 := by
    rw [sigma_eq_sum]
    simp only [witnessIntervalAssignment, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Pow2MachineSpec.cost_eq_pow]
    norm_num
  have hlb := valid_interval_assignment_opt_lb witnessPow2Spec witnessNonAgreeableJobs
    {0, 1, 2, 3, 4} witnessIntervalAssignment hval
  exact ⟨hval, hsig, by linarith⟩

/-- Non-vacuity witness for Theorem `thm: lb`: at `c = 3 / 2 < 2`, there exists a heterogeneous
machine specification `M` on which no deterministic online algorithm is `(3 / 2)`-competitive,
even on agreeable instances. -/
theorem witness_lb_nonvacuous :
    ∃ M : MachineSpec, ∀ A : OnlineAlgorithm (Fin M.numTypes),
      ¬ A.IsCompetitiveOn M.capacity M.cost Agreeable (3 / 2) :=
  theorem_lb (3 / 2) (by norm_num)

/-- Non-vacuity witness for Proposition `prop: cost-per-person`: with capacities `B_0 = 2, B_1 = 3`
(where `c_0 / B_0 = 1/2 < 2/3 = c_1 / B_1`), a valid 3-job schedule using type `1` transforms into
an equal-cost valid schedule avoiding type `1`. -/
theorem witness_cost_per_person_nonvacuous :
    let cap : ℕ → ℕ := fun k ↦ if k = 0 then 2 else 3
    let job : ℕ → Job := fun _ ↦ ⟨0, 2, by omega⟩
    ∃ S' : List (Batch ℕ ℕ),
      IsValidSchedule cap job {0, 1, 2} S' ∧
      scheduleCost Pow2MachineSpec.cost S' = 2 ∧
      ∀ X ∈ S', X.machineType ≠ 1 := by
  intro cap job
  have hS : IsValidSchedule cap job {0, 1, 2} [⟨{0, 1, 2}, 1, 1⟩] := by
    refine ⟨?_, ?_, ?_, by simp, ?_⟩
    · intro X hX; rw [List.mem_singleton] at hX; subst hX; exact Finset.Subset.refl _
    · intro X hX; rw [List.mem_singleton] at hX; subst hX; simp [cap]
    · intro X hX j hj; rw [List.mem_singleton] at hX; subst hX; simp [job]
    · intro j hj; exact ⟨⟨{0, 1, 2}, 1, 1⟩, by simp, hj⟩
  have hbad : Pow2MachineSpec.cost 0 / (cap 0 : ℝ) < Pow2MachineSpec.cost 1 / (cap 1 : ℝ) := by
    simp only [Pow2MachineSpec.cost_eq_pow, cap]
    norm_num
  obtain ⟨S', hval, hcost, hno⟩ := prop_cost_per_person (cap := cap) (k := 0)
    (fun k ↦ by dsimp [cap]; split_ifs <;> omega) hbad hS
  refine ⟨S', hval, ?_, hno⟩
  rw [hcost, scheduleCost_cons, scheduleCost_nil]
  simp [Pow2MachineSpec.cost_eq_pow]

end Papers.arxiv_2402_11109
