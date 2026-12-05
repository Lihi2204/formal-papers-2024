module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2401_00419.PolyIMS
public import Papers.arxiv_2401_00419.UnlimitedPacking
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing Collection (`th:collection`), `Bot-approx` (`th:main`), and Concrete Witnesses

This module formalizes Section 4.1 (`th:collection` / `th_producing_packing`, `th:main`),
Section 5.4 (`subsec:proof`), and concrete non-degenerate witnesses (including the Section 2.1 /
Figure 1 running example) of Bergé, Chaikovskaia, Gayon, and Quilliot, *Approximation algorithms
for Job Scheduling with reconfigurable resources* (`arXiv:2401.00419`).

## Main definitions

* `buildPackingCollection`: computes the collection
  `Π = {π(∞)} ∪ {π(λ) | 1 ≤ λ ≤ 3P - 1, Multi_Bot_1P[λ, T] feasible}` (`eq:collection`,
  `main.tex:494,759-769`).
* `buildPackingCollectionOps`: exact operation count of `buildPackingCollection` using
  `solveMultiBot1P` and the `O(1)`-transition recurrence `botProgDynFastOps`.
* `botApprox`: the complete 3-step `Bot-approx` algorithm (`main.tex:303-350`), running
  `lptScheduleOfPacking` on every `π ∈ Π` and selecting the schedule minimizing `scheduleMakespan`.
* `lptPackingOps`, `botApproxActualOps`, `botApproxOps`: operation counts for Steps 1–3 of
  `Bot-approx`.
* `section2ExampleInst`, `largeOptHWitnessInst`: concrete non-degenerate `Multi_Bot` instances
  for the `H* < 3P` (Section 2.1 / Figure 1) and `H* ≥ 3P` regimes.

## Main results

* `buildPackingCollection_card_le`, `buildPackingCollection_spec`,
  `buildPackingCollection_cost_isBigO`: **Theorem 1** (`th:collection` / `th_producing_packing`,
  `main.tex:314-322,765-769`), proving `|Π| ≤ 3P`, all three structural properties, and the
  `O(K P³ T³ + K P⁷)` complexity bound (`Cslib.CostIsBigO`).
* `sum_cubes_ge_fourth_power`: arithmetic witness for Formalization Note 3 (`main.tex:766`),
  showing `P⁴ ≤ ∑_{λ=1}^{3P-1} λ³` (so summing the `j`-loop `O(K λ³ T³)` gives `Θ(K P⁴ T³)`,
  while the equivalent `O(1)`-transition recurrence gives `O(K P³ T²) ⊆ O(K P³ T³)`).
* `botApprox_feasible`, `botApprox_four_thirds_approx`, `botApprox_four_thirds_approx_rat`,
  `botApprox_cost_isBigO`: **Theorem 2** (`th:main`, `main.tex:338-350`), establishing that
  `Bot-approx` is a polynomial-time `4/3`-approximation algorithm for `Multi_Bot`.
* `section2Example_witness`, `largeOptH_witness`: non-degenerate joint non-vacuity witnesses
  for both regimes of Theorems 1–4, Lemma 1, and Lemma 2.
-/

public section

namespace Papers.arxiv_2401_00419

open Finset

/-! ### Step 1: Computing the packing collection `Π` (`th:collection`, `subsec:proof`) -/

/-- Step 1 of `Bot-approx` (`eq:collection`, `main.tex:494,765-769`): compute the collection
`Π` consisting of `π(∞) = solveMultiBot1P inst` together with every optimal packing `π(λ)`
returned by `botProgDyn inst λ` for `1 ≤ λ ≤ 3P - 1`. -/
@[expose] def buildPackingCollection (inst : MultiBotInstance) :
    List (Packing inst.P inst.K) :=
  solveMultiBot1P inst ::
    (List.range (3 * inst.P - 1)).filterMap (fun i ↦ botProgDyn inst (i + 1))

/-- **Theorem 1 (`th:collection`, cardinality, `main.tex:315`)**: `Π` contains at most `3P`
packings. -/
theorem buildPackingCollection_card_le (inst : MultiBotInstance) :
    (buildPackingCollection inst).length ≤ 3 * inst.P := by
  unfold buildPackingCollection
  have hfm : ((List.range (3 * inst.P - 1)).filterMap
      (fun i ↦ botProgDyn inst (i + 1))).length ≤ (List.range (3 * inst.P - 1)).length :=
    List.length_filterMap_le _ _
  rw [List.length_cons, List.length_range] at *
  have hP := inst.hP
  omega

/-- **Theorem 1 (`th:collection` / `th_producing_packing`, structural properties,
`main.tex:314-322,765-769`)**: Given any `Multi_Bot` instance and an optimal schedule `x*`:
1. every packing in `Π` satisfies all demands;
2. `Π` contains at least one packing `π` with `vol(π) ≤ vol(π*)`;
3. if `H* < 3P`, `Π` contains at least one packing `π'` with `vol(π') ≤ vol(π*)`,
   `max(π') ≤ H*`, and `scale_{H*}(π') ≤ T`. -/
theorem buildPackingCollection_spec (inst : MultiBotInstance)
    {xStar : Schedule inst.P inst.K inst.T} (hxStar : IsOptSchedule inst xStar) :
    (∀ π ∈ buildPackingCollection inst, PackingSatisfiesDemands inst π) ∧
    (∃ π ∈ buildPackingCollection inst,
      packingVolume π ≤ packingVolume (associatedPacking xStar)) ∧
    (optH inst < 3 * inst.P →
      ∃ π' ∈ buildPackingCollection inst,
        packingVolume π' ≤ packingVolume (associatedPacking xStar) ∧
        packingMax π' ≤ optH inst ∧
        packingScale (optH inst) π' ≤ (inst.T : ℚ)) := by
  have hopt5 := optPackings_properties inst hxStar
  have hInf := solveMultiBot1P_spec inst
  have hInf_mem : solveMultiBot1P inst ∈ buildPackingCollection inst := List.mem_cons_self
  refine ⟨?_, ⟨solveMultiBot1P inst, hInf_mem, hopt5.2.1 _ hInf⟩, ?_⟩
  · intro π hmem
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact hInf.1
    · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp htail
      exact hopt5.1 (i + 1) π ((botProgDyn_spec inst (i + 1)).2 π hi)
  · intro hH
    obtain ⟨hStar_feas, hOpt_prop⟩ := hopt5.2.2 hH
    by_cases hH0 : optH inst = 0
    · -- Edge case `H* = 0` (possible when all demands are `0`): `π(∞)` itself has volume `0`.
      refine ⟨solveMultiBot1P inst, hInf_mem, hopt5.2.1 _ hInf, ?_, ?_⟩
      · have hvolStar : packingVolume (associatedPacking xStar) = 0 := by
          have hle := packingVolume_associatedPacking_le xStar
          rw [hxStar.2, hH0, mul_zero] at hle
          exact Nat.le_zero.mp hle
        have hvolInf : packingVolume (solveMultiBot1P inst) = 0 :=
          Nat.le_zero.mp ((hopt5.2.1 _ hInf).trans (le_of_eq hvolStar))
        have hall0 : ∀ p k, solveMultiBot1P inst p k = 0 := by
          intro p k
          have hk0 : ∑ q : Fin inst.P, (q.val + 1) * solveMultiBot1P inst q k = 0 :=
            (Finset.sum_eq_zero_iff.mp hvolInf) k (Finset.mem_univ k)
          have hp0 : (p.val + 1) * solveMultiBot1P inst p k = 0 :=
            (Finset.sum_eq_zero_iff.mp hk0) p (Finset.mem_univ p)
          rcases Nat.mul_eq_zero.mp hp0 with h | h
          · omega
          · exact h
        rw [hH0, packingMax_le_iff]
        intro p k _
        exact hall0 p k
      · have hvolStar : packingVolume (associatedPacking xStar) = 0 := by
          have hle := packingVolume_associatedPacking_le xStar
          rw [hxStar.2, hH0, mul_zero] at hle
          exact Nat.le_zero.mp hle
        have hvolInf : packingVolume (solveMultiBot1P inst) = 0 :=
          Nat.le_zero.mp ((hopt5.2.1 _ hInf).trans (le_of_eq hvolStar))
        have hall0 : ∀ p k, solveMultiBot1P inst p k = 0 := by
          intro p k
          have hk0 : ∑ q : Fin inst.P, (q.val + 1) * solveMultiBot1P inst q k = 0 :=
            (Finset.sum_eq_zero_iff.mp hvolInf) k (Finset.mem_univ k)
          have hp0 : (p.val + 1) * solveMultiBot1P inst p k = 0 :=
            (Finset.sum_eq_zero_iff.mp hk0) p (Finset.mem_univ p)
          rcases Nat.mul_eq_zero.mp hp0 with h | h
          · omega
          · exact h
        rw [packingScale_le_nat_iff]
        have htw0 : twiceScale (optH inst) (solveMultiBot1P inst) = 0 :=
          twiceScale_eq_zero_of_forall (optH inst) (solveMultiBot1P inst) fun p k ↦ by
            rw [hall0 p k, mul_zero]
        omega
    · have hHpos : 1 ≤ optH inst := Nat.pos_of_ne_zero hH0
      have hsome : (botProgDyn inst (optH inst)).isSome :=
        (botProgDyn_spec inst (optH inst)).1.mp ⟨associatedPacking xStar, hStar_feas⟩
      obtain ⟨π', hπ'⟩ := Option.isSome_iff_exists.mp hsome
      have hmem' : π' ∈ buildPackingCollection inst := by
        refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨optH inst - 1, ?_, ?_⟩)
        · exact List.mem_range.mpr (by omega)
        · have heq : optH inst - 1 + 1 = optH inst := by omega
          simpa [heq] using hπ'
      exact ⟨π', hmem', hOpt_prop π' ((botProgDyn_spec inst (optH inst)).2 π' hπ')⟩

/-! ### Exact operation count and `O(K P³ T³ + K P⁷)` complexity for Theorem 1 -/

/-- Exact operation count for building the packing collection `Π`: `solveMultiBot1POps K P`
plus the `O(1)`-transition DP counts `botProgDynFastOps K P T λ` for `1 ≤ λ ≤ 3P - 1`. -/
@[expose] def buildPackingCollectionOps (K P T : ℕ) : ℕ :=
  solveMultiBot1POps K P + ∑ i ∈ Finset.range (3 * P - 1), botProgDynFastOps K P T (i + 1)

/-- Explicit polynomial upper bound for Theorem 1: for `K, P, T ≥ 1`,
`buildPackingCollectionOps K P T ≤ 540 * (K * P^3 * T^3 + K * P^7)`. -/
theorem buildPackingCollectionOps_le (K P T : ℕ) (hK : 1 ≤ K) (hP : 1 ≤ P) (hT : 1 ≤ T) :
    buildPackingCollectionOps K P T ≤ 540 * (K * P ^ 3 * T ^ 3 + K * P ^ 7) := by
  unfold buildPackingCollectionOps
  have h1 : solveMultiBot1POps K P ≤ 12 * (K * P ^ 7) := solveMultiBot1POps_le K P hP
  have h2 : ∑ i ∈ Finset.range (3 * P - 1), botProgDynFastOps K P T (i + 1) ≤
      540 * (K * P ^ 3 * T ^ 3) := by
    have hterm : ∀ i ∈ Finset.range (3 * P - 1),
        botProgDynFastOps K P T (i + 1) ≤ 180 * (K * P ^ 2 * T ^ 3) := by
      intro i hi
      have hile : i + 1 ≤ 3 * P := by
        have := Finset.mem_range.mp hi
        omega
      have hfast := botProgDynFastOps_le K P T (i + 1) hK hT (Nat.succ_pos i)
      have hT23 : T ^ 2 ≤ T ^ 3 := by
        calc T ^ 2 = T ^ 2 * 1 := by ring
          _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ hT
          _ = T ^ 3 := by ring
      calc botProgDynFastOps K P T (i + 1)
          ≤ 20 * ((i + 1) ^ 2 * T ^ 2 * K) := hfast
        _ ≤ 20 * ((3 * P) ^ 2 * T ^ 3 * K) :=
            Nat.mul_le_mul_left 20
              (Nat.mul_le_mul_right K (Nat.mul_le_mul (Nat.pow_le_pow_left hile 2) hT23))
        _ = 180 * (K * P ^ 2 * T ^ 3) := by ring
    calc ∑ i ∈ Finset.range (3 * P - 1), botProgDynFastOps K P T (i + 1)
        ≤ ∑ _i ∈ Finset.range (3 * P - 1), (180 * (K * P ^ 2 * T ^ 3)) :=
          Finset.sum_le_sum hterm
      _ = (3 * P - 1) * (180 * (K * P ^ 2 * T ^ 3)) := by simp
      _ ≤ (3 * P) * (180 * (K * P ^ 2 * T ^ 3)) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
      _ = 540 * (K * P ^ 3 * T ^ 3) := by ring
  omega

/-- **Theorem 1 (`th:collection`, complexity, `main.tex:315`)**: `buildPackingCollection` runs in
`O(K P³ T³ + K P⁷)` operations (`Cslib.CostIsBigO`). -/
theorem buildPackingCollection_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ ((s.1 * s.2.1 ^ 3 * s.2.2 ^ 3 + s.1 * s.2.1 ^ 7 : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ (inst.K, inst.P, inst.T))
      (fun inst ↦ buildPackingCollectionOps inst.K inst.P inst.T) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ 540 * (s.1 * s.2.1 ^ 3 * s.2.2 ^ 3 + s.1 * s.2.1 ^ 7)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 540
      (Nat.add_le_add
        (Nat.mul_le_mul (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2.1 3))
          (Nat.pow_le_pow_left hab.2.2 3))
        (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2.1 7)))
  · refine Asymptotics.IsBigO.of_bound 540 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro inst
    exact buildPackingCollectionOps_le inst.K inst.P inst.T inst.hK inst.hP inst.hT

/-- **Formalization Note 3 (`subsec:proof`, `main.tex:766`)**: Summing `λ³` over
`1 ≤ λ ≤ 3P - 1` is at least `P⁴`, so naively summing the `j`-loop `O(K λ³ T³)` bound gives
`Θ(K P⁴ T³)` rather than `O(K P³ T³)`. Using the equivalent `O(1)`-transition recurrence
(`dpTable_eq_jLoop`, `botProgDynFastOps`) yields `O(K P³ T²) ⊆ O(K P³ T³)`, confirming
Theorem 1's `O(K P³ T³ + K P⁷)` bound. -/
theorem sum_cubes_ge_fourth_power (P : ℕ) (hP : 1 ≤ P) :
    P ^ 4 ≤ ∑ i ∈ Finset.range (3 * P - 1), (i + 1) ^ 3 := by
  have hsub : Finset.Ico (P - 1) (2 * P - 1) ⊆ Finset.range (3 * P - 1) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_range]
    omega
  have hcard : (Finset.Ico (P - 1) (2 * P - 1)).card = P := by
    rw [Nat.card_Ico]
    omega
  calc P ^ 4 = P * P ^ 3 := by ring
    _ = ∑ _i ∈ Finset.Ico (P - 1) (2 * P - 1), P ^ 3 := by simp [hcard]
    _ ≤ ∑ i ∈ Finset.Ico (P - 1) (2 * P - 1), (i + 1) ^ 3 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        exact Nat.pow_le_pow_left (by omega) 3
    _ ≤ ∑ i ∈ Finset.range (3 * P - 1), (i + 1) ^ 3 :=
        Finset.sum_le_sum_of_subset hsub

/-! ### Steps 2 & 3: The `Bot-approx` algorithm and Theorem 2 (`th:main`) -/

/-- The complete `Bot-approx` approximation algorithm (`main.tex:303-350`):
- **Step 1**: Compute the packing collection `Π = buildPackingCollection inst`.
- **Step 2 & 3**: For each `π ∈ Π`, transform `π` into the polynomial-sized `IMS` instance
  `I(π)` (`polyIMS`), run `LPT-first` (`lptScheduleOfPacking`), and return the schedule
  minimizing `scheduleMakespan`. -/
@[expose] def botApprox (inst : MultiBotInstance) : Schedule inst.P inst.K inst.T :=
  let first := lptScheduleOfPacking inst (solveMultiBot1P inst)
  ((List.range (3 * inst.P - 1)).filterMap (fun i ↦ botProgDyn inst (i + 1))).foldl
    (fun best π ↦
      let cand := lptScheduleOfPacking inst π
      if scheduleMakespan cand < scheduleMakespan best then cand else best)
    first

private theorem foldl_minSchedule_spec (inst : MultiBotInstance)
    (l : List (Packing inst.P inst.K)) (init : Schedule inst.P inst.K inst.T)
    (hinit : ScheduleFeasible inst init) (hl : ∀ π ∈ l, PackingSatisfiesDemands inst π) :
    let res := l.foldl
      (fun best π ↦
        let cand := lptScheduleOfPacking inst π
        if scheduleMakespan cand < scheduleMakespan best then cand else best)
      init
    ScheduleFeasible inst res ∧
    scheduleMakespan res ≤ scheduleMakespan init ∧
    ∀ π ∈ l, scheduleMakespan res ≤ scheduleMakespan (lptScheduleOfPacking inst π) := by
  induction l generalizing init with
  | nil =>
    exact ⟨hinit, le_rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have ha_dem : PackingSatisfiesDemands inst a := hl a (List.mem_cons_self)
    have hl_dem : ∀ π ∈ l, PackingSatisfiesDemands inst π :=
      fun π hπ ↦ hl π (List.mem_cons_of_mem a hπ)
    let cand := lptScheduleOfPacking inst a
    let next := if scheduleMakespan cand < scheduleMakespan init then cand else init
    have hnext_feas : ScheduleFeasible inst next := by
      dsimp only [next]
      split_ifs
      · exact scheduleFeasible_lptScheduleOfPacking inst ha_dem
      · exact hinit
    have hnext_init : scheduleMakespan next ≤ scheduleMakespan init := by
      dsimp only [next]; split_ifs with h <;> omega
    have hnext_cand : scheduleMakespan next ≤ scheduleMakespan cand := by
      dsimp only [next]; split_ifs with h <;> omega
    obtain ⟨hres_feas, hres_next, hres_l⟩ := ih next hnext_feas hl_dem
    refine ⟨hres_feas, hres_next.trans hnext_init, ?_⟩
    rintro π (rfl | hπ)
    · exact hres_next.trans hnext_cand
    · exact hres_l π hπ

/-- `Bot-approx` always returns a feasible schedule for `Multi_Bot`. -/
theorem botApprox_feasible (inst : MultiBotInstance) :
    ScheduleFeasible inst (botApprox inst) := by
  obtain ⟨xStar, hxStar⟩ := exists_optSchedule inst
  have hspec := buildPackingCollection_spec inst hxStar
  have hfirst : ScheduleFeasible inst (lptScheduleOfPacking inst (solveMultiBot1P inst)) :=
    scheduleFeasible_lptScheduleOfPacking inst (solveMultiBot1P_spec inst).1
  have htail : ∀ π ∈ (List.range (3 * inst.P - 1)).filterMap
      (fun i ↦ botProgDyn inst (i + 1)), PackingSatisfiesDemands inst π :=
    fun π hπ ↦ hspec.1 π (List.mem_cons_of_mem _ hπ)
  exact (foldl_minSchedule_spec inst _ _ hfirst htail).1

/-- **Theorem 2 (`th:main`, integer form, `main.tex:338-350`)**: For every `Multi_Bot` instance,
`Bot-approx` produces a feasible schedule with `3 · H ≤ 4 · H*`. -/
theorem botApprox_four_thirds_approx (inst : MultiBotInstance) :
    3 * scheduleMakespan (botApprox inst) ≤ 4 * optH inst := by
  obtain ⟨xStar, hxStar⟩ := exists_optSchedule inst
  have hspec := buildPackingCollection_spec inst hxStar
  have hfirst : ScheduleFeasible inst (lptScheduleOfPacking inst (solveMultiBot1P inst)) :=
    scheduleFeasible_lptScheduleOfPacking inst (solveMultiBot1P_spec inst).1
  have htail : ∀ π ∈ (List.range (3 * inst.P - 1)).filterMap
      (fun i ↦ botProgDyn inst (i + 1)), PackingSatisfiesDemands inst π :=
    fun π hπ ↦ hspec.1 π (List.mem_cons_of_mem _ hπ)
  have hfold := foldl_minSchedule_spec inst _ _ hfirst htail
  have hle_all : ∀ π ∈ buildPackingCollection inst,
      scheduleMakespan (botApprox inst) ≤ scheduleMakespan (lptScheduleOfPacking inst π) := by
    intro π hπ
    rcases List.mem_cons.mp hπ with rfl | hmem
    · exact hfold.2.1
    · exact hfold.2.2 π hmem
  by_cases hH : 3 * inst.P ≤ optH inst
  · obtain ⟨π, hπ_mem, hπ_vol⟩ := hspec.2.1
    have hπ_dem := hspec.1 π hπ_mem
    have hth3 := (lpt_approx_large_optH inst hxStar hπ_dem hπ_vol hH).2
    have hle := hle_all π hπ_mem
    omega
  · have hHlt : optH inst < 3 * inst.P := Nat.lt_of_not_ge hH
    obtain ⟨π', hπ'_mem, hπ'_vol, hπ'_max, hπ'_scale⟩ := hspec.2.2 hHlt
    have hπ'_dem := hspec.1 π' hπ'_mem
    have hth4 := (lpt_approx_small_optH inst hxStar hπ'_dem hπ'_vol hπ'_max hπ'_scale hHlt).2
    have hle := hle_all π' hπ'_mem
    omega

/-- **Theorem 2 (`th:main`, rational form, `main.tex:338-350`)**: `Bot-approx` produces a feasible
schedule whose makespan satisfies `H ≤ (4/3) · H*`. -/
theorem botApprox_four_thirds_approx_rat (inst : MultiBotInstance) :
    ScheduleFeasible inst (botApprox inst) ∧
      (scheduleMakespan (botApprox inst) : ℚ) ≤ (4 / 3 : ℚ) * (optH inst : ℚ) := by
  have hnat := botApprox_four_thirds_approx inst
  have hq : (3 : ℚ) * (scheduleMakespan (botApprox inst) : ℚ) ≤ (4 : ℚ) * (optH inst : ℚ) := by
    exact_mod_cast hnat
  exact ⟨botApprox_feasible inst, by linarith⟩

/-! ### Polynomial-time operation count for `Bot-approx` (`th:main`, Section 3.1) -/

/-- Exact arithmetic/comparison operation count of Steps 2 & 3 on a single packing with `N`
`IMS` items on `T` periods: creating the `N` items from `(P, K)` pairs, sorting `N` items
(`≤ N²` comparisons), greedily assigning each item to the minimum-load period (`N · T`), and
recovering the `Multi_Bot` schedule (`N`). -/
@[expose] def lptPackingOps (K P T N : ℕ) : ℕ :=
  P * K + N + N ^ 2 + N * T + N

/-- Instance-dependent total operation count of `Bot-approx` across Steps 1–3: Step 1
(`buildPackingCollectionOps`) plus Steps 2 & 3 (`lptPackingOps`) summed over every packing
`π ∈ buildPackingCollection inst`, plus comparing the `|Π|` makespans. -/
@[expose] def botApproxActualOps (inst : MultiBotInstance) : ℕ :=
  buildPackingCollectionOps inst.K inst.P inst.T +
    ((buildPackingCollection inst).map
      (fun π ↦ lptPackingOps inst.K inst.P inst.T (polyIMS inst π).n)).sum +
    (buildPackingCollection inst).length

/-- Explicit polynomial upper bound on `botApproxActualOps inst`: for every `Multi_Bot` instance,
`botApproxActualOps inst ≤ 550 * (K² P³ T² + K P³ T³ + K P⁷)`. -/
theorem botApproxActualOps_le (inst : MultiBotInstance) :
    botApproxActualOps inst ≤
      550 * (inst.K ^ 2 * inst.P ^ 3 * inst.T ^ 2 +
        inst.K * inst.P ^ 3 * inst.T ^ 3 + inst.K * inst.P ^ 7) := by
  unfold botApproxActualOps
  set K := inst.K
  set P := inst.P
  set T := inst.T
  have hK : 1 ≤ K := inst.hK
  have hP : 1 ≤ P := inst.hP
  have hT : 1 ≤ T := inst.hT
  have hstep1 : buildPackingCollectionOps K P T ≤ 540 * (K * P ^ 3 * T ^ 3 + K * P ^ 7) :=
    buildPackingCollectionOps_le K P T hK hP hT
  have hlen : (buildPackingCollection inst).length ≤ 3 * P := buildPackingCollection_card_le inst
  have hitem : ∀ π ∈ buildPackingCollection inst,
      lptPackingOps K P T (polyIMS inst π).n ≤
        49 * (K ^ 2 * P ^ 2 * T ^ 2) + 22 * (K * P * T ^ 2) := by
    intro π _
    unfold lptPackingOps
    have hN : (polyIMS inst π).n ≤ 7 * (P * K * T) := by
      calc (polyIMS inst π).n ≤ P * K * (6 * T + 1) := polyIMS_card_le inst π
        _ ≤ P * K * (7 * T) := Nat.mul_le_mul_left _ (by omega)
        _ = 7 * (P * K * T) := by ring
    have hN2 : (polyIMS inst π).n ^ 2 ≤ 49 * (K ^ 2 * P ^ 2 * T ^ 2) := by
      calc (polyIMS inst π).n ^ 2 ≤ (7 * (P * K * T)) ^ 2 := Nat.pow_le_pow_left hN 2
        _ = 49 * (K ^ 2 * P ^ 2 * T ^ 2) := by ring
    have hNT : (polyIMS inst π).n * T ≤ 7 * (K * P * T ^ 2) := by
      calc (polyIMS inst π).n * T ≤ (7 * (P * K * T)) * T := Nat.mul_le_mul_right T hN
        _ = 7 * (K * P * T ^ 2) := by ring
    have hPK : P * K ≤ K * P * T ^ 2 := by
      have h1 : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
      calc P * K = (K * P) * 1 := by ring
        _ ≤ (K * P) * T ^ 2 := Nat.mul_le_mul_left _ h1
        _ = K * P * T ^ 2 := by ring
    have hNle : (polyIMS inst π).n ≤ 7 * (K * P * T ^ 2) := by
      calc (polyIMS inst π).n ≤ 7 * (P * K * T) := hN
        _ = 7 * (K * P * T) * 1 := by ring
        _ ≤ 7 * (K * P * T) * T := Nat.mul_le_mul_left _ hT
        _ = 7 * (K * P * T ^ 2) := by ring
    omega
  have hsum : ((buildPackingCollection inst).map
      (fun π ↦ lptPackingOps K P T (polyIMS inst π).n)).sum ≤
      147 * (K ^ 2 * P ^ 3 * T ^ 2) + 66 * (K * P ^ 2 * T ^ 2) := by
    set B := 49 * (K ^ 2 * P ^ 2 * T ^ 2) + 22 * (K * P * T ^ 2)
    have hmap_le : ∀ x ∈ (buildPackingCollection inst).map
        (fun π ↦ lptPackingOps K P T (polyIMS inst π).n), x ≤ B := by
      intro x hx
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hx
      exact hitem π hπ
    have hlist : ((buildPackingCollection inst).map
        (fun π ↦ lptPackingOps K P T (polyIMS inst π).n)).sum ≤
        (buildPackingCollection inst).length * B := by
      have h := List.sum_le_length_nsmul _ B hmap_le
      simpa [List.length_map, smul_eq_mul] using h
    calc ((buildPackingCollection inst).map
          (fun π ↦ lptPackingOps K P T (polyIMS inst π).n)).sum
        ≤ (buildPackingCollection inst).length * B := hlist
      _ ≤ (3 * P) * B := Nat.mul_le_mul_right B hlen
      _ = 147 * (K ^ 2 * P ^ 3 * T ^ 2) + 66 * (K * P ^ 2 * T ^ 2) := by dsimp only [B]; ring
  have hKP2T2 : K * P ^ 2 * T ^ 2 ≤ K ^ 2 * P ^ 3 * T ^ 2 := by
    have hK2 : K ≤ K ^ 2 := by nlinarith
    have hP3 : P ^ 2 ≤ P ^ 3 := by
      calc P ^ 2 = P ^ 2 * 1 := by ring
        _ ≤ P ^ 2 * P := Nat.mul_le_mul_left _ hP
        _ = P ^ 3 := by ring
    exact Nat.mul_le_mul_right (T ^ 2) (Nat.mul_le_mul hK2 hP3)
  have h3P : 3 * P ≤ 3 * (K ^ 2 * P ^ 3 * T ^ 2) := by
    have h1 : 1 ≤ K ^ 2 := Nat.one_le_pow 2 K hK
    have h2 : 1 ≤ P ^ 2 := Nat.one_le_pow 2 P hP
    have h3 : 1 ≤ T ^ 2 := Nat.one_le_pow 2 T hT
    have hP_le : P ≤ K ^ 2 * P ^ 3 * T ^ 2 := by
      calc P = 1 * (P * 1) * 1 := by ring
        _ ≤ K ^ 2 * (P * P ^ 2) * T ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul_left P h2)) h3
        _ = K ^ 2 * P ^ 3 * T ^ 2 := by ring
    omega
  change buildPackingCollectionOps K P T +
      ((buildPackingCollection inst).map
        (fun π ↦ lptPackingOps K P T (polyIMS inst π).n)).sum +
      (buildPackingCollection inst).length ≤
    550 * (K ^ 2 * P ^ 3 * T ^ 2 + K * P ^ 3 * T ^ 3 + K * P ^ 7)
  omega

/-- **Theorem 2 (`th:main`, polynomial complexity, `main.tex:338-350`)**: The complete
`Bot-approx` algorithm runs in polynomial time `O(K² P³ T² + K P³ T³ + K P⁷)`
(`Cslib.CostIsBigO`). -/
theorem botApprox_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦
        ((s.1 ^ 2 * s.2.1 ^ 3 * s.2.2 ^ 2 + s.1 * s.2.1 ^ 3 * s.2.2 ^ 3 +
          s.1 * s.2.1 ^ 7 : ℕ) : ℝ))
      (fun inst : MultiBotInstance ↦ (inst.K, inst.P, inst.T))
      (fun inst ↦ botApproxActualOps inst) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦
      550 * (s.1 ^ 2 * s.2.1 ^ 3 * s.2.2 ^ 2 + s.1 * s.2.1 ^ 3 * s.2.2 ^ 3 +
        s.1 * s.2.1 ^ 7)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 550
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab.1 2)
              (Nat.pow_le_pow_left hab.2.1 3))
            (Nat.pow_le_pow_left hab.2.2 2))
          (Nat.mul_le_mul (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2.1 3))
            (Nat.pow_le_pow_left hab.2.2 3)))
        (Nat.mul_le_mul hab.1 (Nat.pow_le_pow_left hab.2.1 7)))
  · refine Asymptotics.IsBigO.of_bound 550 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro inst
    exact botApproxActualOps_le inst

/-! ### Concrete non-degenerate joint non-vacuity witnesses (`main.tex:153,180,221`) -/

/-- The running example from Section 2.1 / Figure 1 (`main.tex:153,180,221`):
`K = 2, P = 5, T = 3, d₁ = 13, d₂ = 10`, capacities `c_{1,1} = 1, c_{2,1} = 4` (and `0` for
`p ≥ 3`) and linear capacities `c_{p,2} = p`. -/
@[expose] def section2ExampleInst : MultiBotInstance where
  K := 2
  P := 5
  T := 3
  hK := by decide
  hP := by decide
  hT := by decide
  cap p k :=
    if k.val = 0 then
      match p.val with | 0 => 1 | 1 => 4 | _ => 0
    else
      p.val + 1
  demand k := if k.val = 0 then 13 else 10
  exists_pos_cap k := by
    fin_cases k
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩

/-- The optimal schedule illustrated in Figure 1 (`main.tex:153,180,221`):
- Period 1 (`t = 0`): one `4`-resource (job 2) + one `2`-resource (job 1), load `6`;
- Period 2 (`t = 1`): one `3`-resource (job 2) + one `2`-resource (job 1) + one `1`-resource
  (job 1), load `6`;
- Period 3 (`t = 2`): one `2`-resource (job 1) + three `1`-resources (job 2), load `5`. -/
@[expose] def section2ExampleSchedule :
    Schedule section2ExampleInst.P section2ExampleInst.K section2ExampleInst.T :=
  fun p k t ↦
    match p.val, k.val, t.val with
    | 3, 1, 0 => 1
    | 1, 0, 0 => 1
    | 2, 1, 1 => 1
    | 1, 0, 1 => 1
    | 0, 0, 1 => 1
    | 1, 0, 2 => 1
    | 0, 1, 2 => 3
    | _, _, _ => 0

/-- Joint non-vacuity witness matching every numerical claim of Section 2.1 / Figure 1
(`main.tex:153,180,221`) and jointly inhabiting all hypotheses of Theorem 4 (`H* < 3P`):
`H* = 6 < 15 = 3P`, `vol(π*) = 17`, `max(π*) = 4`, and `scale_5(π*) = 3`. -/
theorem section2Example_witness :
    IsOptSchedule section2ExampleInst section2ExampleSchedule ∧
    optH section2ExampleInst = 6 ∧
    optH section2ExampleInst < 3 * section2ExampleInst.P ∧
    packingVolume (associatedPacking section2ExampleSchedule) = 17 ∧
    packingMax (associatedPacking section2ExampleSchedule) = 4 ∧
    packingScale 5 (associatedPacking section2ExampleSchedule) = 3 := by
  have hfeas : ScheduleFeasible section2ExampleInst section2ExampleSchedule := by
    intro k; fin_cases k <;> decide
  have hmk : scheduleMakespan section2ExampleSchedule = 6 := by decide
  have hlb : ∀ x : Schedule section2ExampleInst.P section2ExampleInst.K section2ExampleInst.T,
      ScheduleFeasible section2ExampleInst x → 6 ≤ scheduleMakespan x := by
    intro x hx
    have hdem := (scheduleFeasible_iff_associatedPacking section2ExampleInst x).mp hx
    let π := associatedPacking x
    have h0 := hdem ⟨0, by decide⟩
    have h1 := hdem ⟨1, by decide⟩
    have hv0 : 13 ≤ 2 * ∑ p : Fin section2ExampleInst.P, (p.val + 1) * π p ⟨0, by decide⟩ := by
      calc 13 = section2ExampleInst.demand ⟨0, by decide⟩ := rfl
        _ ≤ ∑ p : Fin section2ExampleInst.P,
              section2ExampleInst.cap p ⟨0, by decide⟩ * π p ⟨0, by decide⟩ := h0
        _ ≤ ∑ p : Fin section2ExampleInst.P, 2 * ((p.val + 1) * π p ⟨0, by decide⟩) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have hc : section2ExampleInst.cap p ⟨0, by decide⟩ ≤ 2 * (p.val + 1) := by
              fin_cases p <;> decide
            calc section2ExampleInst.cap p ⟨0, by decide⟩ * π p ⟨0, by decide⟩
                ≤ (2 * (p.val + 1)) * π p ⟨0, by decide⟩ := Nat.mul_le_mul_right _ hc
              _ = 2 * ((p.val + 1) * π p ⟨0, by decide⟩) := by ring
        _ = 2 * ∑ p : Fin section2ExampleInst.P, (p.val + 1) * π p ⟨0, by decide⟩ := by
            rw [← Finset.mul_sum]
    have hv1 : 10 ≤ ∑ p : Fin section2ExampleInst.P, (p.val + 1) * π p ⟨1, by decide⟩ := by
      have hcap1 : ∀ p : Fin section2ExampleInst.P,
          section2ExampleInst.cap p ⟨1, by decide⟩ = p.val + 1 := fun p ↦ by
        fin_cases p <;> decide
      change 10 ≤ ∑ p : Fin section2ExampleInst.P,
        section2ExampleInst.cap p ⟨1, by decide⟩ * π p ⟨1, by decide⟩ at h1
      simpa [hcap1] using h1
    have hvol_split : packingVolume π =
        (∑ p : Fin section2ExampleInst.P, (p.val + 1) * π p ⟨0, by decide⟩) +
        (∑ p : Fin section2ExampleInst.P, (p.val + 1) * π p ⟨1, by decide⟩) := by
      change ∑ k : Fin 2, ∑ p : Fin 5, (p.val + 1) * π p k = _
      rw [Fin.sum_univ_two]
      rfl
    have hvol_le : packingVolume π ≤ 3 * scheduleMakespan x :=
      packingVolume_associatedPacking_le x
    omega
  have hoptH : optH section2ExampleInst = 6 := by
    have hle := optH_le section2ExampleInst hfeas
    obtain ⟨x, hx⟩ := exists_optSchedule section2ExampleInst
    have hge := hlb x hx.1
    rw [hx.2] at hge
    omega
  have hscale5 : packingScale 5 (associatedPacking section2ExampleSchedule) = 3 := by
    have htw : twiceScale 5 (associatedPacking section2ExampleSchedule) = 6 := by decide
    rw [packingScale_eq_of_twiceScale htw]
    norm_num
  have hP5 : section2ExampleInst.P = 5 := rfl
  exact ⟨⟨hfeas, hmk.trans hoptH.symm⟩, hoptH, by omega, by decide, by decide, hscale5⟩

/-- Non-degenerate `Multi_Bot` instance in the large-`H*` regime (`H* ≥ 3P`):
`K = 2, P = 2, T = 2`, capacities `c_{1,1} = 1, c_{2,1} = 3`, `c_{1,2} = 1, c_{2,2} = 2`,
demands `d₁ = 18, d₂ = 12`. -/
@[expose] def largeOptHWitnessInst : MultiBotInstance where
  K := 2
  P := 2
  T := 2
  hK := by decide
  hP := by decide
  hT := by decide
  cap p k :=
    if k.val = 0 then
      match p.val with | 0 => 1 | _ => 3
    else
      p.val + 1
  demand k := if k.val = 0 then 18 else 12
  exists_pos_cap k := by
    fin_cases k
    · exact ⟨⟨1, by decide⟩, by decide⟩
    · exact ⟨⟨0, by decide⟩, by decide⟩

/-- Optimal schedule for `largeOptHWitnessInst`: three `2`-resources of job 1 and three
`2`-resources of job 2 in each period (`H* = 12 = 6P ≥ 3P`, `vol(π*) = 24 > 12 = 3PT`). -/
@[expose] def largeOptHWitnessSchedule :
    Schedule largeOptHWitnessInst.P largeOptHWitnessInst.K largeOptHWitnessInst.T :=
  fun p _ _ ↦ if p.val = 1 then 3 else 0

/-- Joint non-vacuity witness inhabiting all hypotheses of Theorem 3 (`H* ≥ 3P`) and
Lemma 2 part 3 (`3PT < vol(π) ≤ vol(π*)`) on a non-degenerate instance (`K = 2, P = 2, T = 2`,
`H* = 12`, `vol(π*) = 24`). -/
theorem largeOptH_witness :
    IsOptSchedule largeOptHWitnessInst largeOptHWitnessSchedule ∧
    optH largeOptHWitnessInst = 12 ∧
    3 * largeOptHWitnessInst.P ≤ optH largeOptHWitnessInst ∧
    3 * largeOptHWitnessInst.P * largeOptHWitnessInst.T <
      packingVolume (associatedPacking largeOptHWitnessSchedule) := by
  have hfeas : ScheduleFeasible largeOptHWitnessInst largeOptHWitnessSchedule := by
    intro k; fin_cases k <;> decide
  have hmk : scheduleMakespan largeOptHWitnessSchedule = 12 := by decide
  have hlb : ∀ x : Schedule largeOptHWitnessInst.P largeOptHWitnessInst.K largeOptHWitnessInst.T,
      ScheduleFeasible largeOptHWitnessInst x → 12 ≤ scheduleMakespan x := by
    intro x hx
    have hdem := (scheduleFeasible_iff_associatedPacking largeOptHWitnessInst x).mp hx
    let π := associatedPacking x
    have h0 := hdem ⟨0, by decide⟩
    have h1 := hdem ⟨1, by decide⟩
    have hv0 : 36 ≤ 3 * ∑ p : Fin largeOptHWitnessInst.P, (p.val + 1) * π p ⟨0, by decide⟩ := by
      have h2 : 2 * 18 ≤ 2 * ∑ p : Fin largeOptHWitnessInst.P,
          largeOptHWitnessInst.cap p ⟨0, by decide⟩ * π p ⟨0, by decide⟩ :=
        Nat.mul_le_mul_left 2 h0
      have h3 : 2 * ∑ p : Fin largeOptHWitnessInst.P,
            largeOptHWitnessInst.cap p ⟨0, by decide⟩ * π p ⟨0, by decide⟩ ≤
          3 * ∑ p : Fin largeOptHWitnessInst.P, (p.val + 1) * π p ⟨0, by decide⟩ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hc : 2 * largeOptHWitnessInst.cap p ⟨0, by decide⟩ ≤ 3 * (p.val + 1) := by
          fin_cases p <;> decide
        calc 2 * (largeOptHWitnessInst.cap p ⟨0, by decide⟩ * π p ⟨0, by decide⟩)
            = (2 * largeOptHWitnessInst.cap p ⟨0, by decide⟩) * π p ⟨0, by decide⟩ := by ring
          _ ≤ (3 * (p.val + 1)) * π p ⟨0, by decide⟩ := Nat.mul_le_mul_right _ hc
          _ = 3 * ((p.val + 1) * π p ⟨0, by decide⟩) := by ring
      omega
    have hv1 : 12 ≤ ∑ p : Fin largeOptHWitnessInst.P, (p.val + 1) * π p ⟨1, by decide⟩ := by
      have hcap1 : ∀ p : Fin largeOptHWitnessInst.P,
          largeOptHWitnessInst.cap p ⟨1, by decide⟩ = p.val + 1 := fun p ↦ by
        fin_cases p <;> decide
      change 12 ≤ ∑ p : Fin largeOptHWitnessInst.P,
        largeOptHWitnessInst.cap p ⟨1, by decide⟩ * π p ⟨1, by decide⟩ at h1
      simpa [hcap1] using h1
    have hvol_split : packingVolume π =
        (∑ p : Fin largeOptHWitnessInst.P, (p.val + 1) * π p ⟨0, by decide⟩) +
        (∑ p : Fin largeOptHWitnessInst.P, (p.val + 1) * π p ⟨1, by decide⟩) := by
      change ∑ k : Fin 2, ∑ p : Fin 2, (p.val + 1) * π p k = _
      rw [Fin.sum_univ_two]
      rfl
    have hvol_le : packingVolume π ≤ 2 * scheduleMakespan x :=
      packingVolume_associatedPacking_le x
    omega
  have hoptH : optH largeOptHWitnessInst = 12 := by
    have hle := optH_le largeOptHWitnessInst hfeas
    obtain ⟨x, hx⟩ := exists_optSchedule largeOptHWitnessInst
    have hge := hlb x hx.1
    rw [hx.2] at hge
    omega
  have hP2 : largeOptHWitnessInst.P = 2 := rfl
  exact ⟨⟨hfeas, hmk.trans hoptH.symm⟩, hoptH, by omega, by decide⟩

end Papers.arxiv_2401_00419
