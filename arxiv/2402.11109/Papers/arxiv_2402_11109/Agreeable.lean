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

public import Papers.arxiv_2402_11109.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Warm-Up: Agreeable Deadlines (Section 2)

This module formalizes the DP subroutine `\GSS`, Algorithm 1 (`algo:greedy`), Lemma `two_disjoint`,
and the 2-competitiveness proof of Theorem `thm: agreeable` from Section 2 (`sec: agreeable`) of
*Online Flexible Busy Time Scheduling on Heterogeneous Machines* (`arXiv:2402.11109`). The
`O(n K + n log n)` event-driven `TimeM ℕ` implementation lives in `AgreeableRuntime.lean`.

## Main definitions

- `optCapDP`, `optCapCost`, `optCapType`, `packOptimalBatches`, `getOptimalBatches`: the DP
  subroutine `\GSS`.
- `greedyOnlineAlg`: Algorithm 1 (`algo:greedy`) as a deterministic `OnlineAlgorithm`.
- `greedyJobsAt`, `greedyDispatchTimes`, `greedyIntervalLo`, `greedyIntervalHi`: batch intervals.

## Main results

- `getOptimalBatches_spec`: `\GSS` achieves `optCost` for simultaneous active jobs.
- `greedyOnlineAlg_valid`: Algorithm 1 always produces a valid schedule.
- `greedy_three_times_disjoint`, `greedy_intervals_at_most_two_overlap`: Lemma `two_disjoint`.
- `greedy_two_competitive`: Algorithm 1 is 2-competitive on agreeable deadlines.
-/

public section

namespace Papers.arxiv_2402_11109

/-! ### Optimal Batch Selection Dynamic Program (`\GSS`) -/

section DP

/-- Auxiliary DP search over machine types `0, ..., idx` returning the minimum cost and achieving
machine type for covering `m > 0` jobs given previously computed costs `prev`. -/
private noncomputable def dpBestType (M : MachineSpec) (prev : ℕ → ℝ) (m : ℕ) :
    (idx : ℕ) → idx < M.numTypes → ℝ × Fin M.numTypes
  | 0, h0 =>
    let k : Fin M.numTypes := ⟨0, h0⟩
    (prev (m - M.capacity k) + M.cost k, k)
  | idx + 1, hlt =>
    let (bestC, bestK) := dpBestType M prev m idx (Nat.lt_of_succ_lt hlt)
    let k : Fin M.numTypes := ⟨idx + 1, hlt⟩
    let c := prev (m - M.capacity k) + M.cost k
    if c < bestC then (c, k) else (bestC, bestK)

private theorem dpBestType_spec (M : MachineSpec) (prev : ℕ → ℝ) (m : ℕ) :
    ∀ (idx : ℕ) (hlt : idx < M.numTypes),
      (dpBestType M prev m idx hlt).1 =
        prev (m - M.capacity (dpBestType M prev m idx hlt).2) +
          M.cost (dpBestType M prev m idx hlt).2 ∧
      ∀ (k : Fin M.numTypes), k.val ≤ idx →
        (dpBestType M prev m idx hlt).1 ≤ prev (m - M.capacity k) + M.cost k
  | 0, h0 => by
    refine ⟨rfl, ?_⟩
    intro k hk
    have hk0 : k = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero hk)
    subst hk0
    exact le_rfl
  | idx + 1, hlt => by
    obtain ⟨heq, hle⟩ := dpBestType_spec M prev m idx (Nat.lt_of_succ_lt hlt)
    simp only [dpBestType]
    split_ifs with hltc
    · refine ⟨rfl, ?_⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with hkeq | hklt
      · have : k = ⟨idx + 1, hlt⟩ := Fin.ext hkeq
        subst this
        exact le_rfl
      · exact le_trans (le_of_lt hltc) (hle k (Nat.lt_succ_iff.mp hklt))
    · refine ⟨heq, ?_⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with hkeq | hklt
      · have : k = ⟨idx + 1, hlt⟩ := Fin.ext hkeq
        subst this
        exact le_of_not_gt hltc
      · exact hle k (Nat.lt_succ_iff.mp hklt)

/-- Dynamic-programming optimal cost and first machine type for covering `m` jobs
(`cost(0) = 0`, `cost(m) = min_{k} (cost(m - min(B_k, m)) + c_k)`). -/
noncomputable def optCapDP (M : MachineSpec) : ℕ → ℝ × Fin M.numTypes
  | 0 => (0, M.typeZero)
  | m + 1 =>
    dpBestType M (fun r ↦ if r < m + 1 then (optCapDP M r).1 else 0)
      (m + 1) (M.numTypes - 1) (Nat.sub_lt M.numTypes_pos Nat.one_pos)
termination_by m => m
decreasing_by
  exact ‹_›

/-- Minimum total machine cost to achieve total capacity at least `m`. -/
noncomputable def optCapCost (M : MachineSpec) (m : ℕ) : ℝ :=
  (optCapDP M m).1

/-- Optimal first machine type achieving `optCapCost M m` for `m > 0`. -/
noncomputable def optCapType (M : MachineSpec) (m : ℕ) : Fin M.numTypes :=
  (optCapDP M m).2

@[simp] theorem optCapCost_zero (M : MachineSpec) : optCapCost M 0 = 0 := by
  simp [optCapCost, optCapDP]

/-- Bellman optimality equation for `optCapCost` at `m + 1`. -/
theorem optCapCost_succ_eq (M : MachineSpec) (m : ℕ) :
    optCapCost M (m + 1) =
      optCapCost M (m + 1 - M.capacity (optCapType M (m + 1))) +
        M.cost (optCapType M (m + 1)) := by
  have hspec := dpBestType_spec M
    (fun r ↦ if r < m + 1 then (optCapDP M r).1 else 0)
    (m + 1) (M.numTypes - 1) (Nat.sub_lt M.numTypes_pos Nat.one_pos)
  have hlt : m + 1 - M.capacity (optCapType M (m + 1)) < m + 1 := by
    have hpos := M.capacity_pos (optCapType M (m + 1))
    omega
  change (optCapDP M (m + 1)).1 = _
  rw [optCapDP]
  have heq := hspec.1
  change (dpBestType M (fun r ↦ if r < m + 1 then (optCapDP M r).1 else 0)
      (m + 1) (M.numTypes - 1) _).1 = _ at heq
  rw [heq]
  have htype : (dpBestType M (fun r ↦ if r < m + 1 then (optCapDP M r).1 else 0)
      (m + 1) (M.numTypes - 1) (Nat.sub_lt M.numTypes_pos Nat.one_pos)).2 =
      optCapType M (m + 1) := by
    simp [optCapType, optCapDP]
  rw [htype]
  simp only [hlt, ↓reduceIte]
  rfl

/-- Bellman inequality: `optCapCost M (m + 1) ≤ optCapCost M (m + 1 - B_k) + c_k` for all `k`. -/
theorem optCapCost_succ_le (M : MachineSpec) (m : ℕ) (k : Fin M.numTypes) :
    optCapCost M (m + 1) ≤ optCapCost M (m + 1 - M.capacity k) + M.cost k := by
  have hspec := dpBestType_spec M
    (fun r ↦ if r < m + 1 then (optCapDP M r).1 else 0)
    (m + 1) (M.numTypes - 1) (Nat.sub_lt M.numTypes_pos Nat.one_pos)
  have hlt : m + 1 - M.capacity k < m + 1 := by
    have hpos := M.capacity_pos k
    omega
  have hkle : k.val ≤ M.numTypes - 1 := Nat.le_sub_one_of_lt k.isLt
  have h := hspec.2 k hkle
  simp only [hlt, ↓reduceIte] at h
  simpa [optCapCost, optCapDP] using h

/-- `optCapCost M m` is nonnegative for all `m`. -/
theorem optCapCost_nonneg (M : MachineSpec) : ∀ m, 0 ≤ optCapCost M m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [optCapCost_succ_eq]
      have hpos := M.capacity_pos (optCapType M (m + 1))
      exact add_nonneg (ih _ (by omega)) (M.cost_nonneg _)

/-- `optCapCost M` is monotone in the number of jobs `m`. -/
theorem optCapCost_mono (M : MachineSpec) : Monotone (optCapCost M) := by
  intro m₁ m₂ hle
  induction m₂ using Nat.strong_induction_on generalizing m₁ with
  | ind m₂ ih =>
    cases m₁ with
    | zero => simpa using optCapCost_nonneg M m₂
    | succ a =>
      cases m₂ with
      | zero => omega
      | succ b =>
        rw [optCapCost_succ_eq M b]
        let k := optCapType M (b + 1)
        have hpos := M.capacity_pos k
        calc
          optCapCost M (a + 1) ≤ optCapCost M (a + 1 - M.capacity k) + M.cost k :=
            optCapCost_succ_le M a k
          _ ≤ optCapCost M (b + 1 - M.capacity k) + M.cost k :=
            add_le_add (ih (b + 1 - M.capacity k) (by omega) (by omega)) le_rfl

/-- Any list of machine types with total capacity at least `m` costs at least `optCapCost M m`. -/
theorem optCapCost_le_of_capacity_ge (M : MachineSpec) (L : List (Fin M.numTypes)) :
    ∀ {m : ℕ}, m ≤ (L.map M.capacity).sum → optCapCost M m ≤ (L.map M.cost).sum := by
  induction L with
  | nil =>
    intro m hm
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (by simpa using hm)
    subst hm0
    simp
  | cons k tl ih =>
    intro m hm
    simp only [List.map_cons, List.sum_cons] at hm ⊢
    cases m with
    | zero =>
      rw [optCapCost_zero]
      have htl : 0 ≤ (tl.map M.cost).sum := by
        have := ih (m := 0) (Nat.zero_le _)
        simpa using this
      exact add_nonneg (M.cost_nonneg k) htl
    | succ a =>
      have hrem : a + 1 - M.capacity k ≤ (tl.map M.capacity).sum := by omega
      calc
        optCapCost M (a + 1) ≤ optCapCost M (a + 1 - M.capacity k) + M.cost k :=
          optCapCost_succ_le M a k
        _ ≤ (tl.map M.cost).sum + M.cost k := add_le_add (ih hrem) le_rfl
        _ = M.cost k + (tl.map M.cost).sum := add_comm _ _

/-- Every valid schedule for `W` has cost at least `optCapCost M W.card`. -/
theorem optCapCost_le_scheduleCost {ι : Type*} (M : MachineSpec) {job : ι → Job}
    {W : Finset ι} {S : List (Batch ι (Fin M.numTypes))}
    (hS : IsValidSchedule M.capacity job W S) :
    optCapCost M W.card ≤ scheduleCost M.cost S := by
  have hcap : W.card ≤ ((S.map Batch.machineType).map M.capacity).sum := by
    have hsum_card : ∀ (L : List (Batch ι (Fin M.numTypes))) (U : Finset ι),
        (∀ j ∈ U, ∃ X ∈ L, j ∈ X.jobs) →
        (∀ X ∈ L, X.jobs.card ≤ M.capacity X.machineType) →
        U.card ≤ ((L.map Batch.machineType).map M.capacity).sum := by
      classical
      intro L
      induction L with
      | nil =>
        intro U hcov _
        have hU : U = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          obtain ⟨X, hX, _⟩ := hcov j hj
          simp at hX
        subst hU
        simp
      | cons X tl ih =>
        intro U hcov hcard
        have hrem : ∀ j ∈ U \ X.jobs, ∃ Y ∈ tl, j ∈ Y.jobs := by
          intro j hj
          rw [Finset.mem_sdiff] at hj
          obtain ⟨Y, hY, hjY⟩ := hcov j hj.1
          rcases List.mem_cons.mp hY with rfl | hYtl
          · exact absurd hjY hj.2
          · exact ⟨Y, hYtl, hjY⟩
        have htl := ih (U \ X.jobs) hrem (fun Y hY ↦ hcard Y (List.mem_cons_of_mem X hY))
        have hsplit : U.card ≤ X.jobs.card + (U \ X.jobs).card := by
          calc
            U.card ≤ (X.jobs ∪ (U \ X.jobs)).card :=
              Finset.card_le_card fun j hj ↦ by
                by_cases h : j ∈ X.jobs
                · exact Finset.mem_union_left _ h
                · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, h⟩)
            _ ≤ X.jobs.card + (U \ X.jobs).card := Finset.card_union_le _ _
        have hX := hcard X List.mem_cons_self
        simp only [List.map_cons, List.sum_cons]
        omega
    exact hsum_card S W hS.covers hS.card_le
  have hle := optCapCost_le_of_capacity_ge M (S.map Batch.machineType) hcap
  rw [scheduleCost_eq_sum]
  simpa [List.map_map, Function.comp_def] using hle

/-- Partition a duplicate-free list of jobs into optimal batches executed at time `τ` using
`optCapType` (the `\GSS` subroutine of Algorithm 1). -/
noncomputable def packOptimalBatches {ι : Type*} [DecidableEq ι] (M : MachineSpec) (τ : ℕ) :
    List ι → List (Batch ι (Fin M.numTypes))
  | [] => []
  | a :: rest =>
    ⟨((a :: rest).take (M.capacity (optCapType M (a :: rest).length))).toFinset,
      optCapType M (a :: rest).length, τ⟩ ::
      packOptimalBatches M τ ((a :: rest).drop (M.capacity (optCapType M (a :: rest).length)))
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (optCapType M (rest.length + 1))
  omega

/-- The cost of `packOptimalBatches M τ l` equals `optCapCost M l.length`. -/
theorem scheduleCost_packOptimalBatches {ι : Type*} [DecidableEq ι] (M : MachineSpec) (τ : ℕ) :
    ∀ l : List ι, scheduleCost M.cost (packOptimalBatches M τ l) = optCapCost M l.length
  | [] => by simp [packOptimalBatches]
  | a :: rest => by
    rw [packOptimalBatches, scheduleCost_cons,
      scheduleCost_packOptimalBatches M τ
        ((a :: rest).drop (M.capacity (optCapType M (a :: rest).length)))]
    simp only [List.length_drop, List.length_cons]
    rw [optCapCost_succ_eq M rest.length, add_comm]
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (optCapType M (rest.length + 1))
  omega

/-- `packOptimalBatches` produces a valid schedule for `l.toFinset` whenever `l` has no duplicates
and all jobs in `l` are active at time `τ`. -/
theorem isValidSchedule_packOptimalBatches {ι : Type*} [DecidableEq ι] (M : MachineSpec)
    {job : ι → Job} {τ : ℕ} :
    ∀ {l : List ι}, l.Nodup →
      (∀ j ∈ l, (job j).release ≤ τ ∧ τ ≤ (job j).deadline) →
      IsValidSchedule M.capacity job l.toFinset (packOptimalBatches M τ l)
  | [], _, _ => by
    simpa [packOptimalBatches] using isValidSchedule_empty M.capacity job
  | a :: rest, hnd, hwin => by
    let k := optCapType M (a :: rest).length
    let cap := M.capacity k
    have hpos : 1 ≤ cap := M.capacity_pos k
    have hnd_drop : ((a :: rest).drop cap).Nodup := hnd.sublist (List.drop_sublist cap (a :: rest))
    have hwin_drop : ∀ j ∈ (a :: rest).drop cap, (job j).release ≤ τ ∧ τ ≤ (job j).deadline :=
      fun j hj ↦ hwin j (List.mem_of_mem_drop hj)
    have ih := isValidSchedule_packOptimalBatches M hnd_drop hwin_drop
    have hdisj_td : Disjoint ((a :: rest).take cap).toFinset ((a :: rest).drop cap).toFinset := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [List.mem_toFinset] at hj1 hj2
      have hnd' : ((a :: rest).take cap ++ (a :: rest).drop cap).Nodup := by
        simpa [List.take_append_drop] using hnd
      rw [List.nodup_append] at hnd'
      exact hnd'.2.2 j hj1 j hj2 rfl
    have hhead : IsValidSchedule M.capacity job ((a :: rest).take cap).toFinset
        [⟨((a :: rest).take cap).toFinset, k, τ⟩] := by
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX
        simp only [List.mem_singleton] at hX
        subst hX
        exact Finset.Subset.refl _
      · intro X hX
        simp only [List.mem_singleton] at hX
        subst hX
        exact le_trans (List.toFinset_card_le _) (List.length_take_le cap (a :: rest))
      · intro X hX j hj
        simp only [List.mem_singleton] at hX
        subst hX
        exact hwin j (List.mem_of_mem_take (List.mem_toFinset.mp hj))
      · intro j hj
        exact ⟨_, List.mem_singleton_self _, hj⟩
    have hunion : ((a :: rest).take cap).toFinset ∪ ((a :: rest).drop cap).toFinset =
        (a :: rest).toFinset := by
      rw [← List.toFinset_append, List.take_append_drop]
    rw [packOptimalBatches, ← hunion]
    exact hhead.append ih hdisj_td
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (optCapType M (rest.length + 1))
  omega

/-- Subroutine `\GSS(W)` at time `τ`: produces optimal batches covering `W` at time `τ`. -/
noncomputable def getOptimalBatches (M : MachineSpec) (τ : ℕ) (W : Finset ℕ) :
    List (Batch ℕ (Fin M.numTypes)) :=
  packOptimalBatches M τ (W.sort (· ≤ ·))

/-- `getOptimalBatches` has cost equal to `optCapCost M W.card`. -/
theorem scheduleCost_getOptimalBatches (M : MachineSpec) (τ : ℕ) (W : Finset ℕ) :
    scheduleCost M.cost (getOptimalBatches M τ W) = optCapCost M W.card := by
  rw [getOptimalBatches, scheduleCost_packOptimalBatches, Finset.length_sort]

private theorem time_mem_packOptimalBatches (M : MachineSpec) (τ : ℕ) :
    ∀ (l : List ℕ) (X : Batch ℕ (Fin M.numTypes)),
      X ∈ packOptimalBatches M τ l → X.time = τ
  | [], X, hX => by simp [packOptimalBatches] at hX
  | a :: rest, X, hX => by
    rw [packOptimalBatches, List.mem_cons] at hX
    rcases hX with rfl | hX
    · rfl
    · exact time_mem_packOptimalBatches M τ
        ((a :: rest).drop (M.capacity (optCapType M (a :: rest).length))) X hX
termination_by l => l.length
decreasing_by
  simp only [List.length_drop, List.length_cons]
  have hpos := M.capacity_pos (optCapType M (rest.length + 1))
  omega

/-- Every batch emitted by `getOptimalBatches M τ W` executes at time `τ`. -/
theorem time_mem_getOptimalBatches (M : MachineSpec) (τ : ℕ) (W : Finset ℕ) :
    ∀ X ∈ getOptimalBatches M τ W, X.time = τ :=
  time_mem_packOptimalBatches M τ (W.sort (· ≤ ·))

/-- When all jobs in `W` are active at time `τ`, `getOptimalBatches M τ W` is a valid schedule
for `W` whose cost equals `optCost M.capacity M.cost job W`. -/
theorem getOptimalBatches_spec (M : MachineSpec) {job : ℕ → Job} {τ : ℕ} {W : Finset ℕ}
    (hwin : ∀ j ∈ W, (job j).release ≤ τ ∧ τ ≤ (job j).deadline) :
    IsValidSchedule M.capacity job W (getOptimalBatches M τ W) ∧
      scheduleCost M.cost (getOptimalBatches M τ W) = optCost M.capacity M.cost job W := by
  have hnd : (W.sort (· ≤ ·)).Nodup := Finset.sort_nodup W (· ≤ ·)
  have hto : (W.sort (· ≤ ·)).toFinset = W := by
    ext j
    simp
  have hwin' : ∀ j ∈ W.sort (· ≤ ·), (job j).release ≤ τ ∧ τ ≤ (job j).deadline := by
    intro j hj
    exact hwin j ((Finset.mem_sort (· ≤ ·)).mp hj)
  have hvalid : IsValidSchedule M.capacity job W (getOptimalBatches M τ W) := by
    have hv := isValidSchedule_packOptimalBatches M hnd hwin'
    rw [hto] at hv
    exact hv
  refine ⟨hvalid, ?_⟩
  apply le_antisymm
  · rw [scheduleCost_getOptimalBatches]
    exact le_optCost M.typeZero (M.capacity_pos M.typeZero)
      fun S hS ↦ optCapCost_le_scheduleCost M hS
  · exact optCost_le M.cost_nonneg hvalid

end DP

/-! ### Algorithm 1 (`algo:greedy`) as a Deterministic Online Algorithm -/

section GreedyOnline

/-- Algorithm 1 (`algo:greedy`, Greedy): collects arriving jobs in `W` until some waiting job has
deadline `τ`, then executes `getOptimalBatches M τ W` and clears `W`. -/
@[expose]
noncomputable def greedyOnlineAlg (M : MachineSpec) : OnlineAlgorithm (Fin M.numTypes) where
  State := Finset (ℕ × ℕ)
  init := ∅
  step W τ arrivals :=
    let W' := W ∪ arrivals
    if ∃ p ∈ W', p.2 = τ then
      (∅, getOptimalBatches M τ (W'.image Prod.fst))
    else
      (W', [])
  time_eq W τ arrivals X hX := by
    dsimp only at hX
    split_ifs at hX
    · exact time_mem_getOptimalBatches M τ _ X hX
    · simp at hX

/-- Initial waiting set of `greedyOnlineAlg M` is empty. -/
theorem greedyOnlineAlg_init (M : MachineSpec) :
    (greedyOnlineAlg M).init = (∅ : Finset (ℕ × ℕ)) := by rfl

/-- Single-step transition of `greedyOnlineAlg M` at time `τ`. -/
theorem greedyOnlineAlg_step (M : MachineSpec) (W : Finset (ℕ × ℕ)) (τ : ℕ)
    (arrivals : Finset (ℕ × ℕ)) :
    (greedyOnlineAlg M).step W τ arrivals =
      let W' := W ∪ arrivals
      if ∃ p ∈ W', p.2 = τ then
        (∅, getOptimalBatches M τ (W'.image Prod.fst))
      else
        (W', []) := by rfl

/-- Waiting-job invariant maintained by `greedyOnlineAlg`: after time step `T`,
1. the waiting state `W` consists of `(j, d_j)` for a subset `Wids ⊆ J` with `r_j ≤ T < d_j`,
2. the emitted batches partition `J_done := {j ∈ J | r_j ≤ T} \ Wids` into valid batches,
3. every job `j ∈ J` with `d_j ≤ T` is already scheduled (`j ∉ Wids`),
4. every emitted batch belongs to one of finitely many dispatch times `τ ≤ T` where Greedy
   dispatched a nonempty set `G τ` containing a job with deadline `τ`,
5. for any two dispatch times `τ₁ < τ₂ ≤ T`, every job in `G τ₂` has `τ₁ < r_j`, and
6. every job in `W` has `τ < r_j` for every dispatch time `τ ≤ T`. -/
structure GreedyTraceInv (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (T : ℕ)
    (W : Finset (ℕ × ℕ)) (S : List (Batch ℕ (Fin M.numTypes))) : Prop where
  /-- Waiting pairs come from `J` with true deadlines and `r_j ≤ T < d_j`. -/
  waiting_mem : ∀ p ∈ W, p.1 ∈ J ∧ p.2 = (job p.1).deadline ∧
    (job p.1).release ≤ T ∧ T < (job p.1).deadline
  /-- Distinct jobs in `J` arriving at or before `T` are either waiting or scheduled. -/
  waiting_or_done : ∀ j ∈ J, (job j).release ≤ T →
    (j, (job j).deadline) ∈ W ∨ ∃ X ∈ S, j ∈ X.jobs
  /-- Waiting jobs have not been scheduled yet. -/
  waiting_disjoint_done : ∀ p ∈ W, ∀ X ∈ S, p.1 ∉ X.jobs
  /-- Scheduled batches form a valid schedule for the completed subset of `J`. -/
  valid_done : IsValidSchedule M.capacity job
    (J.filter fun j ↦ (job j).release ≤ T ∧ (j, (job j).deadline) ∉ W) S
  /-- Every batch in `S` was executed at some time `τ ≤ T`. -/
  time_le : ∀ X ∈ S, X.time ≤ T
  /-- At every dispatch time `τ` occurring in `S`, some job scheduled at `τ` has deadline `τ`. -/
  has_deadline_at_time : ∀ τ, (∃ X ∈ S, X.time = τ) →
    ∃ X ∈ S, X.time = τ ∧ ∃ j ∈ X.jobs, (job j).deadline = τ
  /-- At every dispatch time `τ` occurring in `S`, the jobs scheduled at `τ` are nonempty. -/
  nonempty_at_time : ∀ τ, (∃ X ∈ S, X.time = τ) →
    ∃ X ∈ S, X.time = τ ∧ X.jobs.Nonempty
  /-- Jobs scheduled at a later time `τ₂ > τ₁` arrived strictly after `τ₁`. -/
  later_release_gt : ∀ X₁ ∈ S, ∀ X₂ ∈ S, X₁.time < X₂.time →
    ∀ j ∈ X₂.jobs, X₁.time < (job j).release
  /-- Waiting jobs arrived strictly after every dispatch time in `S`. -/
  waiting_release_gt : ∀ X ∈ S, ∀ p ∈ W, X.time < (job p.1).release
  /-- Total cost of `S` equals the sum over dispatch times `τ` of `optCost` of the jobs
  dispatched at `τ`. -/
  cost_eq :
    let times := (S.map Batch.time).toFinset
    scheduleCost M.cost S =
      ∑ τ ∈ times,
        optCost M.capacity M.cost job
          (J.filter fun j ↦ ∃ X ∈ S, X.time = τ ∧ j ∈ X.jobs)

/-- Invariant maintained by `greedyOnlineAlg` after every time step `T`. -/
theorem greedy_step_inv (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    ∀ T, GreedyTraceInv M job J T
      ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).1
      ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) T).2 := by
  intro T
  induction T with
  | zero =>
    simp only [OnlineAlgorithm.runUntilState_zero, greedyOnlineAlg, Finset.empty_union]
    set arr := arrivalsAt job J 0
    have harr : ∀ p ∈ arr, p.1 ∈ J ∧ p.2 = (job p.1).deadline ∧ (job p.1).release = 0 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_arrivalsAt_iff.mp hp
      exact ⟨h1, h3, h2⟩
    by_cases htrig : ∃ p ∈ arr, p.2 = 0
    · simp only [htrig, ↓reduceIte]
      set Wids := arr.image Prod.fst
      have hWids : Wids = J.filter fun j ↦ (job j).release ≤ 0 := by
        ext j
        simp only [Wids, arr, Finset.mem_image, Finset.mem_filter, Nat.le_zero]
        constructor
        · rintro ⟨⟨a, b⟩, hp, rfl⟩
          obtain ⟨h1, h2, _⟩ := mem_arrivalsAt_iff.mp hp
          exact ⟨h1, h2⟩
        · rintro ⟨hjJ, hjr⟩
          exact ⟨(j, (job j).deadline), mem_arrivalsAt_iff.mpr ⟨hjJ, hjr, rfl⟩, rfl⟩
      have hwin : ∀ j ∈ Wids, (job j).release ≤ 0 ∧ 0 ≤ (job j).deadline := by
        intro j hj
        rw [hWids, Finset.mem_filter] at hj
        exact ⟨hj.2, Nat.zero_le _⟩
      obtain ⟨hval, hcost⟩ := getOptimalBatches_spec M hwin
      have hWids_ne : Wids.Nonempty := by
        obtain ⟨p, hp, _⟩ := htrig
        exact ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      have hS_ne : getOptimalBatches M 0 Wids ≠ [] := by
        intro hemp
        obtain ⟨j, hj⟩ := hWids_ne
        obtain ⟨X, hX, _⟩ := hval.covers j hj
        simp [hemp] at hX
      have htimes : ((getOptimalBatches M 0 Wids).map Batch.time).toFinset = {0} := by
        ext t
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_singleton]
        constructor
        · rintro ⟨X, hX, rfl⟩
          exact time_mem_getOptimalBatches M 0 Wids X hX
        · rintro rfl
          rcases List.exists_mem_of_ne_nil _ hS_ne with ⟨X, hX⟩
          exact ⟨X, hX, time_mem_getOptimalBatches M 0 Wids X hX⟩
      refine ⟨by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · intro j hjJ hjr
        right
        exact hval.covers j (by rw [hWids, Finset.mem_filter]; exact ⟨hjJ, hjr⟩)
      · simpa [hWids] using hval
      · intro X hX
        rw [time_mem_getOptimalBatches M 0 Wids X hX]
      · intro τ ⟨X, hX, hXτ⟩
        have hτ0 : τ = 0 := by rw [← hXτ, time_mem_getOptimalBatches M 0 Wids X hX]
        subst hτ0
        obtain ⟨p, hp, hp0⟩ := htrig
        have hp1 : p.1 ∈ Wids := Finset.mem_image.mpr ⟨p, hp, rfl⟩
        obtain ⟨Y, hY, hpY⟩ := hval.covers p.1 hp1
        exact ⟨Y, hY, time_mem_getOptimalBatches M 0 Wids Y hY,
          p.1, hpY, (harr p hp).2.1.symm.trans hp0⟩
      · intro τ ⟨X, hX, hXτ⟩
        have hτ0 : τ = 0 := by rw [← hXτ, time_mem_getOptimalBatches M 0 Wids X hX]
        subst hτ0
        obtain ⟨j, hj⟩ := hWids_ne
        obtain ⟨Y, hY, hjY⟩ := hval.covers j hj
        exact ⟨Y, hY, time_mem_getOptimalBatches M 0 Wids Y hY, ⟨j, hjY⟩⟩
      · intro X₁ hX₁ X₂ hX₂ hlt
        rw [time_mem_getOptimalBatches M 0 Wids X₁ hX₁,
          time_mem_getOptimalBatches M 0 Wids X₂ hX₂] at hlt
        omega
      · dsimp only
        rw [htimes, Finset.sum_singleton]
        have hfilt : (J.filter fun j ↦ ∃ X ∈ getOptimalBatches M 0 Wids,
            X.time = 0 ∧ j ∈ X.jobs) = Wids := by
          ext j
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨_, X, hX, _, hjX⟩
            exact hval.subset X hX hjX
          · intro hj
            obtain ⟨X, hX, hjX⟩ := hval.covers j hj
            have hjJ : j ∈ J := by rw [hWids, Finset.mem_filter] at hj; exact hj.1
            exact ⟨hjJ, X, hX, time_mem_getOptimalBatches M 0 Wids X hX, hjX⟩
        rw [hfilt, hcost]
    · simp only [htrig, ↓reduceIte]
      push Not at htrig
      refine ⟨?_, ?_, by simp, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · intro p hp
        obtain ⟨hjJ, hjd, hjr⟩ := harr p hp
        have hne : p.2 ≠ 0 := htrig p hp
        refine ⟨hjJ, hjd, Nat.le_of_eq hjr, by omega⟩
      · intro j hjJ hjr
        left
        exact mem_arrivalsAt_iff.mpr ⟨hjJ, Nat.eq_zero_of_le_zero hjr, rfl⟩
      · have hemp : (J.filter fun j ↦ (job j).release ≤ 0 ∧ (j, (job j).deadline) ∉ arr) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro j hj
          rw [Finset.mem_filter] at hj
          exact hj.2.2 (mem_arrivalsAt_iff.mpr ⟨hj.1, Nat.eq_zero_of_le_zero hj.2.1, rfl⟩)
        rw [hemp]
        exact isValidSchedule_empty M.capacity job
  | succ T ih =>
    simp only [OnlineAlgorithm.runUntilState_succ]
    set st := (greedyOnlineAlg M).runUntilState (arrivalsAt job J) T
    set W : Finset (ℕ × ℕ) := st.1
    set S := st.2
    set arr := arrivalsAt job J (T + 1)
    set W' := W ∪ arr
    have harr : ∀ p ∈ arr, p.1 ∈ J ∧ p.2 = (job p.1).deadline ∧ (job p.1).release = T + 1 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := mem_arrivalsAt_iff.mp hp
      exact ⟨h1, h3, h2⟩
    have hW'_mem : ∀ p ∈ W', p.1 ∈ J ∧ p.2 = (job p.1).deadline ∧
        (job p.1).release ≤ T + 1 ∧ T + 1 ≤ (job p.1).deadline := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpW | hpA
      · obtain ⟨h1, h2, h3, h4⟩ := ih.waiting_mem p hpW
        exact ⟨h1, h2, Nat.le_succ_of_le h3, h4⟩
      · obtain ⟨h1, h2, h3⟩ := harr p hpA
        have hle := (job p.1).release_le_deadline
        exact ⟨h1, h2, Nat.le_of_eq h3, by omega⟩
    have hW'_disj : ∀ p ∈ W', ∀ X ∈ S, p.1 ∉ X.jobs := by
      intro p hp X hXS hmem
      rcases Finset.mem_union.mp hp with hpW | hpA
      · exact ih.waiting_disjoint_done p hpW X hXS hmem
      · have hwin := ih.valid_done.in_window X hXS p.1 hmem
        have htle := ih.time_le X hXS
        have hr := (harr p hpA).2.2
        omega
    have hW'_rel : ∀ X ∈ S, ∀ p ∈ W', X.time < (job p.1).release := by
      intro X hXS p hp
      rcases Finset.mem_union.mp hp with hpW | hpA
      · exact ih.waiting_release_gt X hXS p hpW
      · have htle := ih.time_le X hXS
        have hr := (harr p hpA).2.2
        omega
    change GreedyTraceInv M job J (T + 1)
      ((greedyOnlineAlg M).step W (T + 1) arr).1
      (S ++ ((greedyOnlineAlg M).step W (T + 1) arr).2)
    dsimp only [greedyOnlineAlg]
    change GreedyTraceInv M job J (T + 1)
      (if ∃ p ∈ W', p.2 = T + 1 then (∅, getOptimalBatches M (T + 1) (W'.image Prod.fst))
        else (W', [])).1
      (S ++ (if ∃ p ∈ W', p.2 = T + 1 then (∅, getOptimalBatches M (T + 1) (W'.image Prod.fst))
        else (W', [])).2)
    by_cases htrig : ∃ p ∈ W', p.2 = T + 1
    · simp only [htrig, ↓reduceIte]
      set Wids := W'.image Prod.fst
      set bs := getOptimalBatches M (T + 1) Wids
      have hwin_bs : ∀ j ∈ Wids, (job j).release ≤ T + 1 ∧ T + 1 ≤ (job j).deadline := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
        exact ⟨(hW'_mem p hp).2.2.1, (hW'_mem p hp).2.2.2⟩
      obtain ⟨hbs_valid, hbs_cost⟩ := getOptimalBatches_spec M hwin_bs
      have hWids_ne : Wids.Nonempty := by
        obtain ⟨p, hp, _⟩ := htrig
        exact ⟨p.1, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      have hbs_ne : bs ≠ [] := by
        intro hemp
        obtain ⟨j, hj⟩ := hWids_ne
        obtain ⟨X, hX, _⟩ := hbs_valid.covers j hj
        change X ∈ bs at hX
        rw [hemp] at hX
        simp at hX
      have hdone_prev_disj : Disjoint
          (J.filter fun j ↦ (job j).release ≤ T ∧ (j, (job j).deadline) ∉ W) Wids := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rcases Finset.mem_image.mp hj2 with ⟨p, hp, rfl⟩
        rw [Finset.mem_filter] at hj1
        rcases Finset.mem_union.mp hp with hpW | hpA
        · have hpd := (ih.waiting_mem p hpW).2.1
          have hpair : (p.1, (job p.1).deadline) = p := Prod.ext rfl hpd.symm
          exact hj1.2.2 (hpair ▸ hpW)
        · have hr := (harr p hpA).2.2
          omega
      have hunion_done :
          (J.filter fun j ↦ (job j).release ≤ T ∧ (j, (job j).deadline) ∉ W) ∪ Wids =
            J.filter fun j ↦ (job j).release ≤ T + 1 ∧
              (j, (job j).deadline) ∉ (∅ : Finset (ℕ × ℕ)) := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, not_false_eq_true,
          and_true, Wids, Finset.mem_image]
        constructor
        · rintro (⟨hjJ, hjr, _⟩ | ⟨p, hp, rfl⟩)
          · exact ⟨hjJ, Nat.le_succ_of_le hjr⟩
          · exact ⟨(hW'_mem p hp).1, (hW'_mem p hp).2.2.1⟩
        · rintro ⟨hjJ, hjr⟩
          rcases Nat.eq_or_lt_of_le hjr with heq | hlt
          · right
            refine ⟨(j, (job j).deadline), Finset.mem_union_right _ ?_, rfl⟩
            exact mem_arrivalsAt_iff.mpr ⟨hjJ, heq, rfl⟩
          · have hjrT : (job j).release ≤ T := Nat.lt_succ_iff.mp hlt
            by_cases hjW : (j, (job j).deadline) ∈ W
            · right
              exact ⟨(j, (job j).deadline), Finset.mem_union_left _ hjW, rfl⟩
            · left
              exact ⟨hjJ, hjrT, hjW⟩
      have hvalid_all : IsValidSchedule M.capacity job
          (J.filter fun j ↦ (job j).release ≤ T + 1 ∧ (j, (job j).deadline) ∉ (∅ : Finset (ℕ × ℕ)))
          (S ++ bs) := by
        rw [← hunion_done]
        exact ih.valid_done.append hbs_valid hdone_prev_disj
      have hbs_time : ∀ X ∈ bs, X.time = T + 1 := time_mem_getOptimalBatches M (T + 1) Wids
      refine ⟨by simp, ?_, by simp, hvalid_all, ?_, ?_, ?_, ?_, by simp, ?_⟩
      · intro j hjJ hjr
        right
        exact hvalid_all.covers j (by simp [hjJ, hjr])
      · intro X hX
        rcases List.mem_append.mp hX with hXS | hXb
        · exact Nat.le_succ_of_le (ih.time_le X hXS)
        · exact Nat.le_of_eq (hbs_time X hXb)
      · intro τ ⟨X, hX, hXτ⟩
        rcases List.mem_append.mp hX with hXS | hXb
        · obtain ⟨Y, hYS, hYτ, j, hjY, hjd⟩ := ih.has_deadline_at_time τ ⟨X, hXS, hXτ⟩
          exact ⟨Y, List.mem_append_left _ hYS, hYτ, j, hjY, hjd⟩
        · have hτeq : τ = T + 1 := by rw [← hXτ, hbs_time X hXb]
          subst hτeq
          obtain ⟨p, hp, hpT⟩ := htrig
          have hp1 : p.1 ∈ Wids := Finset.mem_image.mpr ⟨p, hp, rfl⟩
          obtain ⟨Y, hYb, hpY⟩ := hbs_valid.covers p.1 hp1
          exact ⟨Y, List.mem_append_right _ hYb, hbs_time Y hYb,
            p.1, hpY, (hW'_mem p hp).2.1.symm.trans hpT⟩
      · intro τ ⟨X, hX, hXτ⟩
        rcases List.mem_append.mp hX with hXS | hXb
        · obtain ⟨Y, hYS, hYτ, hne⟩ := ih.nonempty_at_time τ ⟨X, hXS, hXτ⟩
          exact ⟨Y, List.mem_append_left _ hYS, hYτ, hne⟩
        · have hτeq : τ = T + 1 := by rw [← hXτ, hbs_time X hXb]
          subst hτeq
          obtain ⟨j, hj⟩ := hWids_ne
          obtain ⟨Y, hYb, hjY⟩ := hbs_valid.covers j hj
          exact ⟨Y, List.mem_append_right _ hYb, hbs_time Y hYb, ⟨j, hjY⟩⟩
      · intro X₁ hX₁ X₂ hX₂ hlt j hj₂
        rcases List.mem_append.mp hX₁ with h1S | h1b <;>
        rcases List.mem_append.mp hX₂ with h2S | h2b
        · exact ih.later_release_gt X₁ h1S X₂ h2S hlt j hj₂
        · have hjW : j ∈ Wids := hbs_valid.subset X₂ h2b hj₂
          rcases Finset.mem_image.mp hjW with ⟨p, hp, rfl⟩
          exact hW'_rel X₁ h1S p hp
        · have h1t := hbs_time X₁ h1b
          have h2t := ih.time_le X₂ h2S
          omega
        · rw [hbs_time X₁ h1b, hbs_time X₂ h2b] at hlt
          omega
      · dsimp only
        have hnotmem : T + 1 ∉ (S.map Batch.time).toFinset := by
          simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
          intro X hXS hXt
          have hle := ih.time_le X hXS
          omega
        have htimes_eq : ((S ++ bs).map Batch.time).toFinset =
            insert (T + 1) (S.map Batch.time).toFinset := by
          ext t
          simp only [List.mem_toFinset, List.map_append, List.mem_append, List.mem_map,
            Finset.mem_insert]
          constructor
          · rintro (⟨X, hXS, rfl⟩ | ⟨X, hXb, rfl⟩)
            · right; exact ⟨X, hXS, rfl⟩
            · left; exact hbs_time X hXb
          · rintro (rfl | ⟨X, hXS, rfl⟩)
            · rcases List.exists_mem_of_ne_nil _ hbs_ne with ⟨X, hXb⟩
              right; exact ⟨X, hXb, hbs_time X hXb⟩
            · left; exact ⟨X, hXS, rfl⟩
        rw [htimes_eq, Finset.sum_insert hnotmem, scheduleCost_append, ih.cost_eq, hbs_cost,
          add_comm]
        congr 1
        · have hfilt_new :
              (J.filter fun j ↦ ∃ X ∈ S ++ bs, X.time = T + 1 ∧ j ∈ X.jobs) = Wids := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨_, X, hX, hXt, hjX⟩
              rcases List.mem_append.mp hX with hXS | hXb
              · have := ih.time_le X hXS; omega
              · exact hbs_valid.subset X hXb hjX
            · intro hj
              obtain ⟨X, hXb, hjX⟩ := hbs_valid.covers j hj
              rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
              exact ⟨(hW'_mem p hp).1, X, List.mem_append_right _ hXb, hbs_time X hXb, hjX⟩
          rw [hfilt_new]
        · refine Finset.sum_congr rfl fun τ hτ ↦ ?_
          have hτne : τ ≠ T + 1 := fun heq ↦ hnotmem (heq ▸ hτ)
          have hfilt_old : (J.filter fun j ↦ ∃ X ∈ S ++ bs, X.time = τ ∧ j ∈ X.jobs) =
              (J.filter fun j ↦ ∃ X ∈ S, X.time = τ ∧ j ∈ X.jobs) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hjJ, X, hX, hXt, hjX⟩
              rcases List.mem_append.mp hX with hXS | hXb
              · exact ⟨hjJ, X, hXS, hXt, hjX⟩
              · exact absurd (hXt.symm.trans (hbs_time X hXb)) hτne
            · rintro ⟨hjJ, X, hXS, hXt, hjX⟩
              exact ⟨hjJ, X, List.mem_append_left _ hXS, hXt, hjX⟩
          rw [hfilt_old]
    · simp only [htrig, ↓reduceIte, List.append_nil]
      push Not at htrig
      have hdone_eq : (J.filter fun j ↦ (job j).release ≤ T + 1 ∧ (j, (job j).deadline) ∉ W') =
          (J.filter fun j ↦ (job j).release ≤ T ∧ (j, (job j).deadline) ∉ W) := by
        ext j
        simp only [Finset.mem_filter, W', Finset.mem_union, not_or]
        constructor
        · rintro ⟨hjJ, hjr, hjW, hjA⟩
          refine ⟨hjJ, ?_, hjW⟩
          rcases Nat.eq_or_lt_of_le hjr with heq | hlt
          · exact absurd (mem_arrivalsAt_iff.mpr ⟨hjJ, heq, rfl⟩) hjA
          · exact Nat.lt_succ_iff.mp hlt
        · rintro ⟨hjJ, hjr, hjW⟩
          refine ⟨hjJ, Nat.le_succ_of_le hjr, hjW, ?_⟩
          intro hjA
          have hrel : (job j).release = T + 1 := (harr _ hjA).2.2
          omega
      refine ⟨?_, ?_, hW'_disj, ?_, ?_, ih.has_deadline_at_time, ih.nonempty_at_time,
        ih.later_release_gt, hW'_rel, ih.cost_eq⟩
      · intro p hp
        obtain ⟨h1, h2, h3, h4⟩ := hW'_mem p hp
        have hne : p.2 ≠ T + 1 := htrig p hp
        exact ⟨h1, h2, h3, by omega⟩
      · intro j hjJ hjr
        rcases Nat.eq_or_lt_of_le hjr with heq | hlt
        · left
          exact Finset.mem_union_right _ (mem_arrivalsAt_iff.mpr ⟨hjJ, heq, rfl⟩)
        · rcases ih.waiting_or_done j hjJ (Nat.lt_succ_iff.mp hlt) with hW | hS
          · exact Or.inl (Finset.mem_union_left _ hW)
          · exact Or.inr hS
      · rw [hdone_eq]
        exact ih.valid_done
      · intro X hX
        exact Nat.le_succ_of_le (ih.time_le X hX)

/-- At `T = maxDeadline job J`, `greedyOnlineAlg` has cleared all waiting jobs and outputs a
valid schedule for `J`. -/
theorem greedyOnlineAlg_valid (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    IsValidSchedule M.capacity job J ((greedyOnlineAlg M).run job J) := by
  have hinv := greedy_step_inv M job J (maxDeadline job J)
  set W : Finset (ℕ × ℕ) :=
    ((greedyOnlineAlg M).runUntilState (arrivalsAt job J) (maxDeadline job J)).1
  have hWempty : W = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hmem := hinv.waiting_mem p hp
    have hle := deadline_le_maxDeadline (job := job) hmem.1
    omega
  have hfilt : (J.filter fun j ↦ (job j).release ≤ maxDeadline job J ∧
      (j, (job j).deadline) ∉ W) = J := by
    rw [hWempty]
    ext j
    simp only [Finset.mem_filter, Finset.notMem_empty, not_false_eq_true, and_true,
      and_iff_left_iff_imp]
    intro hj
    exact le_trans (job j).release_le_deadline (deadline_le_maxDeadline hj)
  have hvalid := hinv.valid_done
  rw [hfilt, ← OnlineAlgorithm.run_eq_runUntilState_snd] at hvalid
  exact hvalid

/-! ### Lemma `two_disjoint` and Theorem `thm: agreeable` -/

/-- Set of jobs dispatched by Greedy at time `τ`. -/
noncomputable def greedyJobsAt (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ) :
    Finset ℕ :=
  J.filter fun j ↦ ∃ X ∈ (greedyOnlineAlg M).run job J, X.time = τ ∧ j ∈ X.jobs

/-- Set of active dispatch times of Greedy on `(job, J)`. -/
noncomputable def greedyDispatchTimes (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) :
    Finset ℕ :=
  (((greedyOnlineAlg M).run job J).map Batch.time).toFinset

/-- Left endpoint of Greedy's interval `I_τ`: earliest release time of any job in `greedyJobsAt`. -/
noncomputable def greedyIntervalLo (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ) : ℕ :=
  if h : (greedyJobsAt M job J τ).Nonempty then
    (greedyJobsAt M job J τ).inf' h (fun j ↦ (job j).release)
  else 0

/-- Right endpoint of Greedy's interval `I_τ`: latest deadline of any job in `greedyJobsAt`. -/
noncomputable def greedyIntervalHi (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) (τ : ℕ) : ℕ :=
  (greedyJobsAt M job J τ).sup (fun j ↦ (job j).deadline)

/-- Every job dispatched at `τ` has `[r_j, d_j] ⊆ [greedyIntervalLo τ, greedyIntervalHi τ]`. -/
theorem greedy_job_in_interval (M : MachineSpec) (job : ℕ → Job) (J : Finset ℕ) {τ j : ℕ}
    (hj : j ∈ greedyJobsAt M job J τ) :
    greedyIntervalLo M job J τ ≤ (job j).release ∧
      (job j).deadline ≤ greedyIntervalHi M job J τ := by
  have hne : (greedyJobsAt M job J τ).Nonempty := ⟨j, hj⟩
  refine ⟨?_, Finset.le_sup (f := fun x ↦ (job x).deadline) hj⟩
  simp only [greedyIntervalLo, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun x ↦ (job x).release) hj

/-- Key chain of inequalities (Equation `eqn: agreeable` in the proof of Lemma `two_disjoint`):
under agreeable deadlines, for any three dispatch times `τ₁ < τ₂ < τ₃`,
`hi(I_{τ₁}) ≤ τ₂ < lo(I_{τ₃})`, so `I_{τ₁}` and `I_{τ₃}` are strictly disjoint. -/
theorem greedy_three_times_disjoint (M : MachineSpec) {job : ℕ → Job} {J : Finset ℕ}
    (hagree : Agreeable job J) {τ₁ τ₂ τ₃ : ℕ}
    (h₁ : τ₁ ∈ greedyDispatchTimes M job J)
    (h₂ : τ₂ ∈ greedyDispatchTimes M job J)
    (h₃ : τ₃ ∈ greedyDispatchTimes M job J)
    (h12 : τ₁ < τ₂) (h23 : τ₂ < τ₃) :
    greedyIntervalHi M job J τ₁ ≤ τ₂ ∧ τ₂ < greedyIntervalLo M job J τ₃ := by
  have hinv := greedy_step_inv M job J (maxDeadline job J)
  rw [← OnlineAlgorithm.run_eq_runUntilState_snd] at hinv
  have hvalid := greedyOnlineAlg_valid M job J
  have hmem_of_dt : ∀ {τ}, τ ∈ greedyDispatchTimes M job J →
      ∃ X ∈ (greedyOnlineAlg M).run job J, X.time = τ := by
    intro τ hτ
    simpa [greedyDispatchTimes, List.mem_toFinset, List.mem_map] using hτ
  obtain ⟨X₁, hX₁, hX₁t⟩ := hmem_of_dt h₁
  obtain ⟨X₂, hX₂, hX₂t⟩ := hmem_of_dt h₂
  obtain ⟨X₃, hX₃, hX₃t⟩ := hmem_of_dt h₃
  -- Step 1: Pick `j₂ ∈ greedyJobsAt τ₂` minimizing `(r_j, d_j)` lexicographically;
  -- prove `d_{j₂} = τ₂`.
  obtain ⟨Y₂, hY₂, hY₂t, j₂_init, hj₂_init⟩ := hinv.nonempty_at_time τ₂ ⟨X₂, hX₂, hX₂t⟩
  have hne₂ : (greedyJobsAt M job J τ₂).Nonempty :=
    ⟨j₂_init, Finset.mem_filter.mpr ⟨hvalid.subset Y₂ hY₂ hj₂_init, Y₂, hY₂, hY₂t, hj₂_init⟩⟩
  let rmin₂ := (greedyJobsAt M job J τ₂).inf' hne₂ (fun j ↦ (job j).release)
  let cand₂ := (greedyJobsAt M job J τ₂).filter (fun j ↦ (job j).release = rmin₂)
  have hcand₂_ne : cand₂.Nonempty := by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne₂ (fun j ↦ (job j).release)
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩
  obtain ⟨j₂, hj₂_cand, hj₂_dmin⟩ := Finset.exists_mem_eq_inf' hcand₂_ne (fun j ↦ (job j).deadline)
  have hj₂_mem : j₂ ∈ greedyJobsAt M job J τ₂ := (Finset.mem_filter.mp hj₂_cand).1
  have hj₂_rmin : (job j₂).release = rmin₂ := (Finset.mem_filter.mp hj₂_cand).2
  have hj₂_J : j₂ ∈ J := (Finset.mem_filter.mp hj₂_mem).1
  obtain ⟨Z₂, hZ₂, hZ₂t, hj₂Z₂⟩ := (Finset.mem_filter.mp hj₂_mem).2
  have hτ₂_le_d₂ : τ₂ ≤ (job j₂).deadline := by
    have := (hvalid.in_window Z₂ hZ₂ j₂ hj₂Z₂).2
    omega
  have hd₂_eq_τ₂ : (job j₂).deadline = τ₂ := by
    by_contra hne
    have hlt : τ₂ < (job j₂).deadline := lt_of_le_of_ne hτ₂_le_d₂ (Ne.symm hne)
    obtain ⟨W₂, hW₂, hW₂t, jstar, hjstarW₂, hjdstar⟩ :=
      hinv.has_deadline_at_time τ₂ ⟨X₂, hX₂, hX₂t⟩
    have hjstar_J : jstar ∈ J := hvalid.subset W₂ hW₂ hjstarW₂
    have hjstar_mem : jstar ∈ greedyJobsAt M job J τ₂ :=
      Finset.mem_filter.mpr ⟨hjstar_J, W₂, hW₂, hW₂t, hjstarW₂⟩
    have hr_le : (job j₂).release ≤ (job jstar).release := by
      rw [hj₂_rmin]
      exact Finset.inf'_le (fun j ↦ (job j).release) hjstar_mem
    rcases Nat.eq_or_lt_of_le hr_le with hreq | hrlt
    · have hjstar_cand : jstar ∈ cand₂ :=
        Finset.mem_filter.mpr ⟨hjstar_mem, hreq.symm.trans hj₂_rmin⟩
      have hd_le : (job j₂).deadline ≤ (job jstar).deadline := by
        rw [← hj₂_dmin]
        exact Finset.inf'_le (fun j ↦ (job j).deadline) hjstar_cand
      omega
    · have := hagree.deadline_le hj₂_J hjstar_J hrlt
      omega
  -- Step 2: Show `hi(I_{τ₁}) ≤ τ₂`.
  have hhi₁ : greedyIntervalHi M job J τ₁ ≤ τ₂ := by
    unfold greedyIntervalHi
    rw [Finset.sup_le_iff]
    intro j₁ hj₁
    have hj₁_J : j₁ ∈ J := (Finset.mem_filter.mp hj₁).1
    obtain ⟨Z₁, hZ₁, hZ₁t, hj₁Z₁⟩ := (Finset.mem_filter.mp hj₁).2
    have hr₁_le : (job j₁).release ≤ τ₁ := by
      have := (hvalid.in_window Z₁ hZ₁ j₁ hj₁Z₁).1
      omega
    have hτ₁_lt_r₂ : τ₁ < (job j₂).release := by
      have := hinv.later_release_gt Z₁ hZ₁ Z₂ hZ₂ (by omega) j₂ hj₂Z₂
      omega
    have hd₁_le : (job j₁).deadline ≤ (job j₂).deadline :=
      hagree.deadline_le hj₁_J hj₂_J (by omega)
    omega
  -- Step 3: Show `τ₂ < lo(I_{τ₃})`.
  obtain ⟨Y₃, hY₃, hY₃t, j₃_init, hj₃_init⟩ := hinv.nonempty_at_time τ₃ ⟨X₃, hX₃, hX₃t⟩
  have hne₃ : (greedyJobsAt M job J τ₃).Nonempty :=
    ⟨j₃_init, Finset.mem_filter.mpr ⟨hvalid.subset Y₃ hY₃ hj₃_init, Y₃, hY₃, hY₃t, hj₃_init⟩⟩
  have hlo₃ : τ₂ < greedyIntervalLo M job J τ₃ := by
    simp only [greedyIntervalLo, hne₃, ↓reduceDIte]
    rw [Finset.lt_inf'_iff]
    intro j₃ hj₃
    obtain ⟨Z₃, hZ₃, hZ₃t, hj₃Z₃⟩ := (Finset.mem_filter.mp hj₃).2
    have := hinv.later_release_gt X₂ hX₂ Z₃ hZ₃ (by omega) j₃ hj₃Z₃
    omega
  exact ⟨hhi₁, hlo₃⟩

/-- Lemma `two_disjoint`: under agreeable deadlines, at most two Greedy batch intervals `I_τ`
overlap at any point `t : ℝ`. -/
theorem greedy_intervals_at_most_two_overlap (M : MachineSpec) {job : ℕ → Job} {J : Finset ℕ}
    (hagree : Agreeable job J) (t : ℝ) :
    ((greedyDispatchTimes M job J).filter fun τ ↦
      (greedyIntervalLo M job J τ : ℝ) ≤ t ∧ t ≤ (greedyIntervalHi M job J τ : ℝ)).card ≤ 2 := by
  set S := (greedyDispatchTimes M job J).filter fun τ ↦
    (greedyIntervalLo M job J τ : ℝ) ≤ t ∧ t ≤ (greedyIntervalHi M job J τ : ℝ)
  by_contra hgt
  push Not at hgt
  set l := S.sort (· ≤ ·)
  have hlen : 3 ≤ l.length := by
    simp only [l, Finset.length_sort]
    omega
  have hsorted : l.Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort S (· ≤ ·)
    have hnd := Finset.sort_nodup S (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne ((List.pairwise_iff_getElem.mp hle) i j hi hj hij)
        (fun heq ↦ absurd heq ((List.pairwise_iff_getElem.mp hnd) i j hi hj hij))
  let τ₁ := l[0]'(by omega)
  let τ₂ := l[1]'(by omega)
  let τ₃ := l[2]'(by omega)
  have h12 : τ₁ < τ₂ := (List.pairwise_iff_getElem.mp hsorted) 0 1 (by omega) (by omega) (by omega)
  have h23 : τ₂ < τ₃ := (List.pairwise_iff_getElem.mp hsorted) 1 2 (by omega) (by omega) (by omega)
  have hmem : ∀ i (hi : i < l.length), l[i] ∈ S := fun i hi ↦
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hS₁ := Finset.mem_filter.mp (hmem 0 (by omega))
  have hS₂ := Finset.mem_filter.mp (hmem 1 (by omega))
  have hS₃ := Finset.mem_filter.mp (hmem 2 (by omega))
  have hdisj := greedy_three_times_disjoint M hagree hS₁.1 hS₂.1 hS₃.1 h12 h23
  have hlt_real : (greedyIntervalHi M job J τ₁ : ℝ) < (greedyIntervalLo M job J τ₃ : ℝ) := by
    exact_mod_cast lt_of_le_of_lt hdisj.1 hdisj.2
  linarith [hS₁.2.2, hS₃.2.1]

/-- Theorem `thm: agreeable` (competitiveness): `greedyOnlineAlg` is 2-competitive on all
instances with agreeable deadlines. -/
theorem greedy_two_competitive (M : MachineSpec) :
    (greedyOnlineAlg M).IsCompetitiveOn M.capacity M.cost Agreeable 2 := by
  rw [OnlineAlgorithm.isCompetitiveOn_iff]
  intro job J hagree
  have hvalid := greedyOnlineAlg_valid M job J
  refine ⟨hvalid, ?_⟩
  have hinv := greedy_step_inv M job J (maxDeadline job J)
  rw [← OnlineAlgorithm.run_eq_runUntilState_snd] at hinv
  set times := greedyDispatchTimes M job J
  set l := times.sort (· ≤ ·)
  have hnd : l.Nodup := Finset.sort_nodup times (· ≤ ·)
  have hsorted : l.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
      lt_of_le_of_ne
        ((List.pairwise_iff_getElem.mp (Finset.pairwise_sort times (· ≤ ·))) i j hi hj hij)
        (fun heq ↦ absurd heq ((List.pairwise_iff_getElem.mp hnd) i j hi hj hij))
  -- Split sorted dispatch times into even-indexed (`S₁`) and odd-indexed (`S₂`) sets.
  let idxEven : Finset (Fin l.length) := Finset.univ.filter fun i ↦ i.val % 2 = 0
  let idxOdd : Finset (Fin l.length) := Finset.univ.filter fun i ↦ i.val % 2 = 1
  let S₁ : Finset ℕ := idxEven.image fun i ↦ l[i]
  let S₂ : Finset ℕ := idxOdd.image fun i ↦ l[i]
  have hget_inj : Function.Injective (fun i : Fin l.length ↦ l[i]) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact absurd hij
        (ne_of_lt ((List.pairwise_iff_getElem.mp hsorted) i.val j.val i.isLt j.isLt hlt))
    · exact absurd hij.symm
        (ne_of_lt ((List.pairwise_iff_getElem.mp hsorted) j.val i.val j.isLt i.isLt hgt))
  have hS₁_sub : S₁ ⊆ times := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
  have hS₂_sub : S₂ ⊆ times := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨i, _, rfl⟩
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
    have hij := hget_inj heq
    subst hij
    simp only [idxEven, idxOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    omega
  have hunion_S : S₁ ∪ S₂ = times := by
    ext τ
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hS₁_sub h1
      · exact hS₂_sub h2
    · intro hτ
      have hmeml : τ ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmeml
      by_cases heven : i % 2 = 0
      · exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨⟨i, hi⟩, by simp [idxEven, heven], rfl⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨⟨i, hi⟩, by simp [idxOdd]; omega, rfl⟩)
  -- Helper: same-parity indices yield pairwise disjoint intervals.
  have hparity_disj : ∀ (r : ℕ),
      ∀ a ∈ (Finset.univ.filter fun i : Fin l.length ↦ i.val % 2 = r).image (fun i ↦ l[i]),
      ∀ b ∈ (Finset.univ.filter fun i : Fin l.length ↦ i.val % 2 = r).image (fun i ↦ l[i]),
      a ≠ b →
        greedyIntervalHi M job J a < greedyIntervalLo M job J b ∨
          greedyIntervalHi M job J b < greedyIntervalLo M job J a := by
    intro r a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hne_val : i.val ≠ j.val := fun h ↦ hab (congrArg (fun k : Fin l.length ↦ l[k]) (Fin.ext h))
    rcases lt_or_gt_of_ne hne_val with hij | hji
    · have hgap : i.val + 1 < j.val := by omega
      have hmid_lt : i.val + 1 < l.length := by omega
      have h12 : l[i.val] < l[i.val + 1] :=
        (List.pairwise_iff_getElem.mp hsorted) i.val (i.val + 1) i.isLt hmid_lt (by omega)
      have h23 : l[i.val + 1] < l[j.val] :=
        (List.pairwise_iff_getElem.mp hsorted) (i.val + 1) j.val hmid_lt j.isLt hgap
      have hdt : ∀ k (hk : k < l.length), l[k] ∈ times := fun k hk ↦
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
      have h3 := greedy_three_times_disjoint M hagree
        (hdt i.val i.isLt) (hdt (i.val + 1) hmid_lt) (hdt j.val j.isLt) h12 h23
      exact Or.inl (lt_of_le_of_lt h3.1 h3.2)
    · have hgap : j.val + 1 < i.val := by omega
      have hmid_lt : j.val + 1 < l.length := by omega
      have h12 : l[j.val] < l[j.val + 1] :=
        (List.pairwise_iff_getElem.mp hsorted) j.val (j.val + 1) j.isLt hmid_lt (by omega)
      have h23 : l[j.val + 1] < l[i.val] :=
        (List.pairwise_iff_getElem.mp hsorted) (j.val + 1) i.val hmid_lt i.isLt hgap
      have hdt : ∀ k (hk : k < l.length), l[k] ∈ times := fun k hk ↦
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hk)
      have h3 := greedy_three_times_disjoint M hagree
        (hdt j.val j.isLt) (hdt (j.val + 1) hmid_lt) (hdt i.val i.isLt) h12 h23
      exact Or.inr (lt_of_le_of_lt h3.1 h3.2)
  -- Apply `optCost_biUnion_disjoint_intervals` to `S₁` and `S₂`.
  have hS₁_eq : ∑ τ ∈ S₁, optCost M.capacity M.cost job (greedyJobsAt M job J τ) =
      optCost M.capacity M.cost job (S₁.biUnion (greedyJobsAt M job J)) :=
    (optCost_biUnion_disjoint_intervals M.typeZero (M.capacity_pos M.typeZero) M.cost_nonneg
      S₁ (greedyJobsAt M job J) (greedyIntervalLo M job J) (greedyIntervalHi M job J)
      (fun τ _ j hj ↦ greedy_job_in_interval M job J hj) (hparity_disj 0)).symm
  have hS₂_eq : ∑ τ ∈ S₂, optCost M.capacity M.cost job (greedyJobsAt M job J τ) =
      optCost M.capacity M.cost job (S₂.biUnion (greedyJobsAt M job J)) :=
    (optCost_biUnion_disjoint_intervals M.typeZero (M.capacity_pos M.typeZero) M.cost_nonneg
      S₂ (greedyJobsAt M job J) (greedyIntervalLo M job J) (greedyIntervalHi M job J)
      (fun τ _ j hj ↦ greedy_job_in_interval M job J hj) (hparity_disj 1)).symm
  have hS₁_le : optCost M.capacity M.cost job (S₁.biUnion (greedyJobsAt M job J)) ≤
      optCost M.capacity M.cost job J :=
    optCost_mono_subset M.typeZero (M.capacity_pos M.typeZero) M.cost_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hS₂_le : optCost M.capacity M.cost job (S₂.biUnion (greedyJobsAt M job J)) ≤
      optCost M.capacity M.cost job J :=
    optCost_mono_subset M.typeZero (M.capacity_pos M.typeZero) M.cost_nonneg
      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)
  have hcost_eq : scheduleCost M.cost ((greedyOnlineAlg M).run job J) =
      ∑ τ ∈ times, optCost M.capacity M.cost job (greedyJobsAt M job J τ) := hinv.cost_eq
  calc
    scheduleCost M.cost ((greedyOnlineAlg M).run job J)
        = ∑ τ ∈ S₁ ∪ S₂, optCost M.capacity M.cost job (greedyJobsAt M job J τ) := by
          rw [hcost_eq, hunion_S]
    _ = (∑ τ ∈ S₁, optCost M.capacity M.cost job (greedyJobsAt M job J τ)) +
          ∑ τ ∈ S₂, optCost M.capacity M.cost job (greedyJobsAt M job J τ) :=
          Finset.sum_union hdisj_S
    _ = optCost M.capacity M.cost job (S₁.biUnion (greedyJobsAt M job J)) +
          optCost M.capacity M.cost job (S₂.biUnion (greedyJobsAt M job J)) := by
          rw [hS₁_eq, hS₂_eq]
    _ ≤ optCost M.capacity M.cost job J + optCost M.capacity M.cost job J :=
          add_le_add hS₁_le hS₂_le
    _ = 2 * optCost M.capacity M.cost job J := by ring

end GreedyOnline
end Papers.arxiv_2402_11109
