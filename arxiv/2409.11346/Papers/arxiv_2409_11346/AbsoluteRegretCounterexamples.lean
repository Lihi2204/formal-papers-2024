module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Brandstetter, Markus Sinnl,
   "Mixed-integer linear programming approaches for nested $p$-center problems with absolute and
   relative regret objectives", arXiv:2409.11346 (v1), https://arxiv.org/abs/2409.11346. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11346.AbsoluteRegret

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 2 Joint Multi-Period Witness and Genuine-Carrier Counterexamples

Joint multi-period optimality witness across `(nPCA1)`, `(nPCA2)`, and `(nPCA3)` together with
compiling shared-carrier counterexamples for all Section 2 statement discrepancies in
`arXiv:2409.11346v1` (*Mixed-integer linear programming approaches for nested $p$-center problems
with absolute and relative regret objectives* by Christof Brandstetter and Markus Sinnl).

## Main declarations

- `Papers.arxiv_2409_11346.obs13_joint_npca_optimal_witness`
- `Papers.arxiv_2409_11346.npca1_lift_not_all_feasible_counterexample`
- `Papers.arxiv_2409_11346.npca2_lift_not_all_feasible_counterexample`
- `Papers.arxiv_2409_11346.npca2_lift_printed_subscript_counterexample`
- `Papers.arxiv_2409_11346.npca3_printed_reversed_nesting_infeasible`
- `Papers.arxiv_2409_11346.npca3_prop9_double_count_counterexample`
- `Papers.arxiv_2409_11346.npca3_prop9_interior_constraint_removal_counterexample`
-/

public section

namespace Papers.arxiv_2409_11346

open Optimization Optimization.DiscreteCenter

section Counterexamples

private theorem mono_fin1 (p : Fin 1 → ℕ) : Monotone p :=
  fun a b _ ↦ by rw [Subsingleton.elim a b]

private theorem pos_1 : ∀ h : Fin 1, 0 < (![1] : Fin 1 → ℕ) h := fun h ↦ by
  rw [Subsingleton.elim h 0]
  decide

private theorem hpJ_1 : ∀ h : Fin 1, (![1] : Fin 1 → ℕ) h ≤ Fintype.card (Fin 3) := fun h ↦ by
  rw [Subsingleton.elim h 0]
  decide

private theorem hpJ_1_univ :
    ∀ h : Fin 1, (![1] : Fin 1 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card := fun h ↦ by
  rw [Subsingleton.elim h 0]
  decide

private theorem obs13_one_period_optDistSum :
    npCPAOptDistSum obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1] (mono_fin1 ![1])
      pos_1 hpJ_1_univ = 15 := by
  apply le_antisymm
  · have hS2 : IsNestedPCenterFeasible Finset.univ ![1] (fun _ ↦ ({2} : Finset (Fin 3))) := by
      rw [isNestedPCenterFeasible_fin_one_iff]
      simp [isPCenterFeasible_iff]
    have hLe := npCPAOptDistSum_le obs13Dist Finset.univ_nonempty (mono_fin1 ![1]) pos_1
      hpJ_1_univ hS2
    have hRad := obs13_singleton_serviceRadius 2 (Finset.singleton_nonempty 2)
    rw [sumServiceRadius_def, Fin.sum_univ_one] at hLe
    simp only [↓reduceIte] at hRad
    linarith
  · rw [le_npCPAOptDistSum_iff]
    intro S hS
    obtain ⟨j₀, hj₀Eq⟩ := Finset.card_eq_one.mp (hS.periodFeasible 0).card_eq
    rw [sumServiceRadius_def, Fin.sum_univ_one,
      serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
        (Finset.singleton_nonempty j₀) hj₀Eq, obs13_singleton_serviceRadius]
    split_ifs
    · norm_num
    · norm_num

private theorem obs13_first_eq_20_of_npCPAOptimal {S : Fin 2 → Finset (Fin 3)}
    (hS : IsNestedPCenterFeasible Finset.univ ![1, 2] S)
    (hOptS : IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card S) :
    maxServiceRadius obs13Dist (S 0) ((hS.periodFeasible 0).nonempty (obs13Budgets_pos 0)) =
      20 := by
  rw [maxServiceRadius_def]
  rcases (obs13_isNPCPAOptimal_iff S).mp hOptS with hEq | hEq
  · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.singleton_nonempty 0) (congrFun hEq 0), obs13_singleton_serviceRadius]
    norm_num
  · rw [serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
      (Finset.singleton_nonempty 1) (congrFun hEq 0), obs13_singleton_serviceRadius]
    norm_num

/-- Joint multi-period (`H = 2`, `p = ![1, 2]`) concrete optimality witness on `obs13Dist`: there
exist `(x, y, u, z)` simultaneously optimal for `(nPCA1)`, `(nPCA2)`, and `(nPCA3)` with period
radii `z = ![20, 0]` and optimal total objective `20`. -/
theorem obs13_joint_npca_optimal_witness :
    ∃ (x : Fin 2 → Fin 2 → Fin 3 → ℝ) (y : Fin 2 → Fin 3 → ℝ)
      (u : Fin 2 → Fin (distFinset obs13Dist Finset.univ Finset.univ).card → ℝ)
      (z : Fin 2 → ℝ),
      IsNPCA1Optimal obs13Dist ![1, 2] x y z ∧
      IsNPCA2Optimal obs13Dist ![1, 2] y z ∧
      IsNPCA3Optimal obs13Dist ![1, 2] y u z ∧
      z = ![20, 0] ∧ ∑ h : Fin 2, z h = 20 := by
  let S₀ : Fin 2 → Finset (Fin 3) := ![{0}, {0, 1}]
  have hOptS₀ : IsNPCPAOptimal obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
      obs13Budgets_pos obs13Budgets_le_card S₀ :=
    (obs13_isNPCPAOptimal_iff S₀).mpr (Or.inl rfl)
  obtain ⟨hS₀, hSumS₀⟩ := (isNPCPAOptimal_iff_eq_npCPAOptDistSum obs13Dist
    Finset.univ_nonempty obs13Budgets_mono obs13Budgets_pos obs13Budgets_le_card S₀).mp hOptS₀
  obtain ⟨x, y, z, hFeas1, _, hzEq⟩ :=
    exists_isNPCA1Feasible_of_nested obs13Dist_nonneg obs13Budgets_pos hS₀
  have hFeas2 : IsNPCA2Feasible obs13Dist ![1, 2] y z :=
    (isNPCA2Feasible_iff_exists_x_isNPCA1Feasible obs13Dist obs13Budgets_pos y z).mpr ⟨x, hFeas1⟩
  obtain ⟨u, hFeas3⟩ :=
    (exists_u_isNPCA3Feasible_iff_isNPCA2Feasible obs13Dist_nonneg obs13Budgets_pos y z).mpr
      hFeas2
  have hSumZ : ∑ h : Fin 2, z h =
      npCPAOptDistSum obs13Dist Finset.univ Finset.univ_nonempty Finset.univ ![1, 2]
        obs13Budgets_mono obs13Budgets_pos obs13Budgets_le_card := by
    rw [← hSumS₀, sumServiceRadius_def]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hzEq h, maxServiceRadius_def]
  have hSum20 : ∑ h : Fin 2, z h = 20 := hSumZ.trans obs13_npCPAOptDistSum
  have hz0 : z 0 = 20 := by
    rw [hzEq 0]
    exact obs13_first_eq_20_of_npCPAOptimal hS₀ hOptS₀
  have hz1 : z 1 = 0 := by
    rw [Fin.sum_univ_two, hz0] at hSum20
    linarith
  have hzVec : z = ![20, 0] := by
    funext h
    fin_cases h
    · exact hz0
    · exact hz1
  exact ⟨x, y, u, z,
    (isNPCA1Optimal_iff_sum_eq obs13Dist_nonneg obs13Budgets_mono obs13Budgets_pos
      (by simp) x y z).mpr ⟨hFeas1, hSumZ⟩,
    (isNPCA2Optimal_iff_sum_eq obs13Dist_nonneg obs13Budgets_mono obs13Budgets_pos
      (by simp) y z).mpr ⟨hFeas2, hSumZ⟩,
    (isNPCA3Optimal_iff_sum_eq obs13Dist_nonneg obs13Budgets_mono obs13Budgets_pos
      (by simp) y u z).mpr ⟨hFeas3, hSumZ⟩,
    hzVec, hSum20⟩

/-- Counterexample on `obs13Dist` (`H = 2`, `p = ![1, 2]`, `lb = 20` at `h = 0`): `20` validly
lower-bounds `z' 0` in every optimal solution of `(nPCA1)`, yet a genuine feasible `(nPCA1)`
solution (`S = obs13Incumbent = ![{2}, {2, 0}]`, `z = ![15, 15]`) violates the lifted inequality at
`i = 0`. -/
theorem npca1_lift_not_all_feasible_counterexample :
    (0 : ℝ) ≤ 20 ∧ (∀ x' y' z', IsNPCA1Optimal obs13Dist ![1, 2] x' y' z' → 20 ≤ z' 0) ∧
      ∃ (x : Fin 2 → Fin 2 → Fin 3 → ℝ) (y : Fin 2 → Fin 3 → ℝ) (z : Fin 2 → ℝ),
        IsNPCA1Feasible obs13Dist ![1, 2] x y z ∧
          ¬ (∑ j : Fin 3, max 20 (obs13Dist 0 j) * x 0 0 j ≤ z 0) := by
  refine ⟨by norm_num, fun x' y' z' hOpt' ↦ ?_, ?_⟩
  · obtain ⟨_, hS', hzEq', hOptS'⟩ :=
      hOpt'.sum_eq_npCPAOptDistSum obs13Dist_nonneg obs13Budgets_mono obs13Budgets_pos
        (by simp)
    linarith [hzEq' 0, obs13_first_eq_20_of_npCPAOptimal hS' hOptS']
  · obtain ⟨x, y, z, hFeas, _, hzEq⟩ :=
      exists_isNPCA1Feasible_of_nested obs13Dist_nonneg obs13Budgets_pos obs13Incumbent_feasible
    refine ⟨x, y, z, hFeas, ?_⟩
    have hPer0 := ((isNPCA1Feasible_iff_periodwise obs13Dist ![1, 2] x y z).mp hFeas).1 0
    rcases (isClassicPCenterFeasible_iff obs13Dist 1 (x 0) (y 0) (z 0)).mp hPer0 with
      ⟨_, hAssign, _, _, hxBin, _, _⟩
    obtain ⟨j₀, hj₀, _⟩ := existsUnique_eq_one_of_binary_sum_eq_one (hxBin 0) (hAssign 0)
    rw [sum_mul_eq_of_binary_sum_eq_one (hxBin 0) (hAssign 0) hj₀
      (fun j ↦ max 20 (obs13Dist 0 j)), hzEq 0, maxServiceRadius_def,
      obs13Incumbent_sumServiceRadius.1]
    linarith [le_max_left (20 : ℝ) (obs13Dist 0 j₀)]

/-- Counterexample on `obs13Dist` (`H = 2`, `p = ![1, 2]`, `lb = 20` at `h = 0`): `20` validly
lower-bounds `z' 0` in every optimal solution of `(nPCA2)`, yet a genuine feasible `(nPCA2)`
solution (`S = obs13Incumbent = ![{2}, {2, 0}]`, `z = ![15, 15]`) violates the repaired lifted
projected cut. -/
theorem npca2_lift_not_all_feasible_counterexample :
    (0 : ℝ) ≤ 20 ∧ (∀ y' z', IsNPCA2Optimal obs13Dist ![1, 2] y' z' → 20 ≤ z' 0) ∧
      ∃ (y : Fin 2 → Fin 3 → ℝ) (z : Fin 2 → ℝ),
        IsNPCA2Feasible obs13Dist ![1, 2] y z ∧
          ¬ (max 20 (obs13Dist 0 2) -
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 ↦ obs13Dist 0 j' < obs13Dist 0 2),
                (max 20 (obs13Dist 0 2) - max 20 (obs13Dist 0 j')) * y 0 j' ≤ z 0) := by
  refine ⟨by norm_num, fun y' z' hOpt' ↦ ?_, ?_⟩
  · obtain ⟨_, hS', hzEq', hOptS'⟩ :=
      hOpt'.sum_eq_npCPAOptDistSum obs13Dist_nonneg obs13Budgets_mono obs13Budgets_pos
        (by simp)
    linarith [hzEq' 0, obs13_first_eq_20_of_npCPAOptimal hS' hOptS']
  · obtain ⟨y, z, hFeas, _, hzEq⟩ :=
      exists_isNPCA2Feasible_of_nested obs13Dist_nonneg obs13Budgets_pos obs13Incumbent_feasible
    refine ⟨y, z, hFeas, ?_⟩
    have hZeroSum : ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 ↦ obs13Dist 0 j' < obs13Dist 0 2),
        (max 20 (obs13Dist 0 2) - max 20 (obs13Dist 0 j')) * y 0 j' = 0 :=
      Finset.sum_eq_zero fun j' hj' ↦ by
        have hLt := (Finset.mem_filter.mp hj').2
        fin_cases j'
        · norm_num
        · simp only [Fin.mk_one, obs13Dist_01, obs13Dist_02] at hLt
          norm_num at hLt
        · simp at hLt
    rw [hZeroSum, hzEq 0, maxServiceRadius_def, obs13Incumbent_sumServiceRadius.1]
    norm_num

/-- Counterexample on `obs13Dist` (`H = 1`, `p = ![1]`, `lb = 0`): the unique optimal solution
`(y, z)` of `(nPCA2)` (`S 0 = {2}`, `z 0 = 15`) violates the literal printed projected inequality
carrying subscript `y 0 j` instead of `y 0 j'` at `(i = 0, j = 1)`. -/
theorem npca2_lift_printed_subscript_counterexample :
    (0 : ℝ) ≤ 0 ∧ (∀ y' z', IsNPCA2Optimal obs13Dist ![1] y' z' → 0 ≤ z' 0) ∧
      ∃ (y : Fin 1 → Fin 3 → ℝ) (z : Fin 1 → ℝ),
        IsNPCA2Optimal obs13Dist ![1] y z ∧
          ¬ (max 0 (obs13Dist 0 1) -
              ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 ↦ obs13Dist 0 j' < obs13Dist 0 1),
                (max 0 (obs13Dist 0 1) - max 0 (obs13Dist 0 j')) * y 0 1 ≤ z 0) := by
  have hS2 : IsNestedPCenterFeasible Finset.univ ![1] (fun _ ↦ ({2} : Finset (Fin 3))) := by
    rw [isNestedPCenterFeasible_fin_one_iff]
    simp [isPCenterFeasible_iff]
  obtain ⟨y, z, hFeas, hFilt, hzEq⟩ := exists_isNPCA2Feasible_of_nested obs13Dist_nonneg pos_1 hS2
  have hz0 : z 0 = 15 := by
    rw [hzEq 0, maxServiceRadius_def, obs13_singleton_serviceRadius]
    rfl
  have hOpt : IsNPCA2Optimal obs13Dist ![1] y z :=
    (isNPCA2Optimal_iff _ _ _ _).mpr ⟨hFeas, fun _ _ hFeas' ↦ by
      have hLe := hFeas'.npCPAOptDistSum_le (mono_fin1 ![1]) pos_1 hpJ_1
      rw [Fin.sum_univ_one, hz0]
      simpa [obs13_one_period_optDistSum] using hLe⟩
  have hyBin01 := ((isNPCA2Feasible_iff _ _ _ _).mp hFeas).2.2.2.1 0 1
  have hy01 : y 0 1 = 0 := hyBin01.eq_zero_of_ne_one fun h1 ↦ by
    have hMem : (1 : Fin 3) ∈ ({2} : Finset (Fin 3)) :=
      hFilt 0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ 1, h1⟩
    simp at hMem
  refine ⟨le_rfl, fun _ _ hOpt' ↦
    (((isNPCA2Feasible_iff _ _ _ _).mp ((isNPCA2Optimal_iff _ _ _ _).mp hOpt').1).2.2.2.2 0),
    y, z, hOpt, ?_⟩
  rw [hy01, hz0]
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, obs13Dist_01]
  norm_num

/-- Counterexample to the printed reversed nesting inequality `y (h + 1) j ≤ y h j` in `(5f)`: on
`obs13Dist` (`H = 2`, `p = ![1, 2]`), replacing `y h j ≤ y (h + 1) j` with `y (h + 1) j ≤ y h j`
admits no periodwise `IsElloumiPCenterFeasible` (or even binary budget-feasible) solution, whereas
repaired `IsNPCA3Feasible obs13Dist ![1, 2]` admits an optimal solution. -/
theorem npca3_printed_reversed_nesting_infeasible :
    (¬ ∃ y : Fin 2 → Fin 3 → ℝ,
        (∀ h : Fin 2, ∑ j : Fin 3, y h j = ((![1, 2] : Fin 2 → ℕ) h : ℝ)) ∧
          (∀ h : Fin 2, ∀ j : Fin 3, IsBinary (y h j)) ∧ (∀ j : Fin 3, y 1 j ≤ y 0 j)) ∧
    (¬ ∃ (y : Fin 2 → Fin 3 → ℝ)
        (u : Fin 2 → Fin (distFinset obs13Dist Finset.univ Finset.univ).card → ℝ)
        (z : Fin 2 → ℝ),
        (∀ h : Fin 2, IsElloumiPCenterFeasible obs13Dist ((![1, 2] : Fin 2 → ℕ) h)
          (y h) (u h) (z h)) ∧
          (∀ j : Fin 3, y 1 j ≤ y 0 j)) := by
  have hNoBin : ¬ ∃ y : Fin 2 → Fin 3 → ℝ,
      (∀ h : Fin 2, ∑ j : Fin 3, y h j = ((![1, 2] : Fin 2 → ℕ) h : ℝ)) ∧
        (∀ h : Fin 2, ∀ j : Fin 3, IsBinary (y h j)) ∧ (∀ j : Fin 3, y 1 j ≤ y 0 j) := by
    rintro ⟨y, hCard, _, hRev⟩
    have hSumLe : ∑ j : Fin 3, y 1 j ≤ ∑ j : Fin 3, y 0 j :=
      Finset.sum_le_sum fun j _ ↦ hRev j
    have h0 := hCard 0
    have h1 := hCard 1
    simp only [Matrix.cons_val_zero, Nat.cast_one] at h0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_ofNat] at h1
    linarith
  refine ⟨hNoBin, ?_⟩
  rintro ⟨y, u, z, hPer, hRev⟩
  exact hNoBin ⟨y,
    fun h ↦ ((isElloumiPCenterFeasible_iff _ _ _ _ _).mp (hPer h)).1,
    fun h ↦ ((isElloumiPCenterFeasible_iff _ _ _ _ _).mp (hPer h)).2.2.2.2.1,
    hRev⟩

/-- Counterexample on `obs13Dist` (`H = 1`, `p = ![1]`, `lb = 15`): `15` validly lower-bounds
`z' 0` in every optimal solution of `(nPCA3)`, and `k'` is the smallest distinct-distance index
with `15 ≤ D k'` (`D k' = 15`), yet the printed adapted inequality starting the sum at `k'`
double-counts `(D k' - prevDist k') * u 0 k'` (`30 ≤ 15`) on an optimal `(nPCA3)` solution. -/
theorem npca3_prop9_double_count_counterexample :
    (∀ y' u' z', IsNPCA3Optimal obs13Dist ![1] y' u' z' → 15 ≤ z' 0) ∧
      ∃ (y : Fin 1 → Fin 3 → ℝ)
        (u : Fin 1 → Fin (distFinset obs13Dist Finset.univ Finset.univ).card → ℝ)
        (z : Fin 1 → ℝ) (k' : Fin (distFinset obs13Dist Finset.univ Finset.univ).card),
        IsNPCA3Optimal obs13Dist ![1] y u z ∧
          15 ≤ distOrderEmb obs13Dist Finset.univ Finset.univ k' ∧
          (∀ k, 15 ≤ distOrderEmb obs13Dist Finset.univ Finset.univ k → k' ≤ k) ∧
          ¬ (distOrderEmb obs13Dist Finset.univ Finset.univ k' + ∑ k ∈ Finset.Ici k',
              (distOrderEmb obs13Dist Finset.univ Finset.univ k -
                prevDist obs13Dist Finset.univ Finset.univ k) * u 0 k ≤ z 0) := by
  refine ⟨fun _ _ _ hOpt' ↦ ?_, ?_⟩
  · obtain ⟨hSum', _⟩ := hOpt'.sum_eq_npCPAOptDistSum obs13Dist_nonneg (mono_fin1 ![1]) pos_1 hpJ_1
    rw [Fin.sum_univ_one] at hSum'
    linarith [obs13_one_period_optDistSum]
  · have hDist : distFinset obs13Dist Finset.univ Finset.univ = {0, 15, 20} := by
      ext x
      simp only [mem_distFinset_iff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, rfl⟩
        fin_cases i
        · fin_cases j
          · simp
          · simp
          · simp
        · fin_cases j
          · simp
          · simp
          · simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, 0, obs13Dist_00⟩
        · exact ⟨0, 2, obs13Dist_02⟩
        · exact ⟨0, 1, obs13Dist_01⟩
    have hCard : (distFinset obs13Dist Finset.univ Finset.univ).card = 3 := by
      rw [hDist]
      norm_num
    let D := distOrderEmb obs13Dist Finset.univ Finset.univ
    let k0 : Fin (distFinset obs13Dist Finset.univ Finset.univ).card := ⟨0, by omega⟩
    let k1 : Fin (distFinset obs13Dist Finset.univ Finset.univ).card := ⟨1, by omega⟩
    let k2 : Fin (distFinset obs13Dist Finset.univ Finset.univ).card := ⟨2, by omega⟩
    have hMem : ∀ k, D k = 0 ∨ D k = 15 ∨ D k = 20 := fun k ↦ by
      simpa [hDist] using distOrderEmb_mem obs13Dist Finset.univ Finset.univ k
    have hk01 : D k0 < D k1 :=
      distOrderEmb_strictMono obs13Dist Finset.univ Finset.univ (Fin.mk_lt_mk.mpr (by omega))
    have hk12 : D k1 < D k2 :=
      distOrderEmb_strictMono obs13Dist Finset.univ Finset.univ (Fin.mk_lt_mk.mpr (by omega))
    have hDk0 : D k0 = 0 := by
      obtain ⟨kZ, hkZ⟩ := exists_distOrderEmb_eq
        (mem_distFinset_iff.mpr ⟨0, Finset.mem_univ 0, 0, Finset.mem_univ 0, obs13Dist_00⟩)
      have hLe : D k0 ≤ 0 := hkZ ▸ (distOrderEmb_strictMono obs13Dist Finset.univ
        Finset.univ).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      rcases hMem k0 with h | h | h
      · exact h
      · linarith
      · linarith
    have hDk2 : D k2 = 20 := by
      obtain ⟨kT, hkT⟩ := exists_distOrderEmb_eq
        (mem_distFinset_iff.mpr ⟨0, Finset.mem_univ 0, 1, Finset.mem_univ 1, obs13Dist_01⟩)
      have hkTLe : kT ≤ k2 := Fin.mk_le_mk.mpr (by
        have := kT.isLt
        omega)
      have hGe : 20 ≤ D k2 := hkT ▸ (distOrderEmb_strictMono obs13Dist Finset.univ
        Finset.univ).monotone hkTLe
      rcases hMem k2 with h | h | h
      · linarith
      · linarith
      · exact h
    have hDk1 : D k1 = 15 := by
      rcases hMem k1 with h | h | h
      · linarith
      · exact h
      · linarith
    have hk1Min : ∀ k, 15 ≤ D k → k1 ≤ k := fun k hk ↦ by
      by_cases hkZ : k.1 = 0
      · have hEq : k = k0 := Fin.ext hkZ
        rw [hEq, hDk0] at hk
        norm_num at hk
      · exact Fin.mk_le_mk.mpr (by omega)
    have hS2 : IsNestedPCenterFeasible Finset.univ ![1] (fun _ ↦ ({2} : Finset (Fin 3))) := by
      rw [isNestedPCenterFeasible_fin_one_iff]
      simp [isPCenterFeasible_iff]
    obtain ⟨y, u, z, hFeas, _, hzEq⟩ := exists_isNPCA3Feasible_of_nested obs13Dist pos_1 hS2
    have hz0 : z 0 = 15 := by
      rw [hzEq 0, maxServiceRadius_def, obs13_singleton_serviceRadius]
      rfl
    have hOpt : IsNPCA3Optimal obs13Dist ![1] y u z :=
      (isNPCA3Optimal_iff _ _ _ _ _).mpr ⟨hFeas, fun _ _ _ hFeas' ↦ by
        have hLe := hFeas'.npCPAOptDistSum_le obs13Dist_nonneg (mono_fin1 ![1]) pos_1 hpJ_1
        rw [Fin.sum_univ_one, hz0]
        simpa [obs13_one_period_optDistSum] using hLe⟩
    have hu1 : u 0 k1 = 1 :=
      (npca3_u_eq_one_of_le_lb obs13Dist_nonneg (mono_fin1 ![1]) pos_1 hpJ_1 hOpt 0
        (by linarith)).2 k1 hk1Min
    have huBin := ((isNPCA3Feasible_iff _ _ _ _ _).mp hFeas).2.2.2.2.2.2 0
    have hPrev1 : prevDist obs13Dist Finset.univ Finset.univ k1 = 0 := by
      simpa [prevDist_def, k1, k0] using hDk0
    have hSingle : (15 : ℝ) ≤ ∑ k ∈ Finset.Ici k1,
        (D k - prevDist obs13Dist Finset.univ Finset.univ k) * u 0 k := by
      have hTerm : (D k1 - prevDist obs13Dist Finset.univ Finset.univ k1) * u 0 k1 = 15 := by
        rw [hDk1, hPrev1, hu1]
        norm_num
      rw [← hTerm]
      exact Finset.single_le_sum (fun k _ ↦ mul_nonneg
        (sub_nonneg.mpr (prevDist_le_distOrderEmb (fun i _ j _ ↦ obs13Dist_nonneg i j) k))
        (huBin k).nonneg) (Finset.mem_Ici.mpr le_rfl)
    refine ⟨y, u, z, k1, hOpt, by rw [hDk1], hk1Min, ?_⟩
    rw [hDk1, hz0]
    linarith

/-- Two-customer, three-facility nonnegative distance matrix witnessing unsoundness of dropping
interior covering constraints on `LB^h < D_k < UB^h` in Proposition 9. -/
def prop9IntDist : Fin 2 → Fin 3 → ℝ
  | 0, 0 => 0
  | 0, 1 => 20
  | 0, 2 => 10
  | 1, 0 => 15
  | 1, 1 => 0
  | 1, 2 => 15

@[simp] lemma prop9IntDist_00 : prop9IntDist 0 0 = 0 := by rfl
@[simp] lemma prop9IntDist_01 : prop9IntDist 0 1 = 20 := by rfl
@[simp] lemma prop9IntDist_02 : prop9IntDist 0 2 = 10 := by rfl
@[simp] lemma prop9IntDist_10 : prop9IntDist 1 0 = 15 := by rfl
@[simp] lemma prop9IntDist_11 : prop9IntDist 1 1 = 0 := by rfl
@[simp] lemma prop9IntDist_12 : prop9IntDist 1 2 = 15 := by rfl

/-- Nonnegativity of `prop9IntDist`. -/
theorem prop9IntDist_nonneg (i : Fin 2) (j : Fin 3) : 0 ≤ prop9IntDist i j := by
  fin_cases i
  · fin_cases j
    · simp
    · simp
    · simp
  · fin_cases j
    · simp
    · simp
    · simp

private theorem singleton_rad_eq_of_bounds {d : Fin 2 → Fin 3 → ℝ} (j : Fin 3) {r : ℝ}
    (hLe : ∀ i : Fin 2, d i j ≤ r) (i₀ : Fin 2) (hGe : r ≤ d i₀ j) :
    maxServiceRadius d ({j} : Finset (Fin 3)) (Finset.singleton_nonempty j) = r := by
  apply le_antisymm
  · rw [maxServiceRadius_def, serviceRadius_le_iff]
    exact fun i _ ↦ ⟨j, Finset.mem_singleton_self j, hLe i⟩
  · exact le_trans (by simpa [assignedDist_def] using hGe)
      (assignedDist_le_maxServiceRadius (Finset.singleton_nonempty j) i₀)

/-- Counterexample on `prop9IntDist` (`H = 1`, `p = ![1]`, `lb = 0`, `ub = 20`, true optimal
objective `15`): removing the covering constraints on the strict interior `lb < D k < ub` admits a
binary solution `(y, u, z)` satisfying cardinality, monotonicity of `u` everywhere, variable
fixings outside `(lb, ub)`, remaining covering constraints, and the distance-level objective
inequality, yet claiming `z 0 = 0 < 15`. -/
theorem npca3_prop9_interior_constraint_removal_counterexample :
    ∃ (d : Fin 2 → Fin 3 → ℝ), (∀ i j, 0 ≤ d i j) ∧
      (∀ y' u' z', IsNPCA3Optimal d ![1] y' u' z' → 0 ≤ z' 0 ∧ z' 0 ≤ 20) ∧
      (∃ (hMono : Monotone (![1] : Fin 1 → ℕ)) (hp1 : ∀ h : Fin 1, 0 < (![1] : Fin 1 → ℕ) h)
        (hpJ1 : ∀ h : Fin 1, (![1] : Fin 1 → ℕ) h ≤ (Finset.univ : Finset (Fin 3)).card),
        npCPAOptDistSum d Finset.univ Finset.univ_nonempty Finset.univ ![1] hMono hp1 hpJ1 = 15) ∧
      ∃ (y : Fin 1 → Fin 3 → ℝ)
        (u : Fin 1 → Fin (distFinset d Finset.univ Finset.univ).card → ℝ) (z : Fin 1 → ℝ),
        (∑ j : Fin 3, y 0 j = 1) ∧
        (prevDist d Finset.univ Finset.univ
            ⟨0, (distFinset_nonempty d Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩ +
          ∑ k, (distOrderEmb d Finset.univ Finset.univ k -
            prevDist d Finset.univ Finset.univ k) * u 0 k ≤ z 0) ∧
        (∀ i k, ¬ (0 < distOrderEmb d Finset.univ Finset.univ k ∧
              distOrderEmb d Finset.univ Finset.univ k < 20) →
          1 ≤ u 0 k + ∑ j ∈ Finset.univ.filter
            (fun j ↦ d i j < distOrderEmb d Finset.univ Finset.univ k), y 0 j) ∧
        (∀ k (hNext : k.1 + 1 < (distFinset d Finset.univ Finset.univ).card),
          u 0 ⟨k.1 + 1, hNext⟩ ≤ u 0 k) ∧
        (∀ k, distOrderEmb d Finset.univ Finset.univ k ≤ 0 → u 0 k = 1) ∧
        (∀ k, 20 ≤ distOrderEmb d Finset.univ Finset.univ k → u 0 k = 0) ∧
        (∀ j, IsBinary (y 0 j)) ∧ (∀ k, IsBinary (u 0 k)) ∧ z 0 < 15 := by
  have hSing : ∀ j : Fin 3,
      maxServiceRadius prop9IntDist ({j} : Finset (Fin 3)) (Finset.singleton_nonempty j) =
        if j = 1 then 20 else 15 := fun j ↦ by
    fin_cases j
    · refine singleton_rad_eq_of_bounds 0 ?_ 1 (by norm_num)
      intro i
      fin_cases i
      · norm_num
      · norm_num
    · refine singleton_rad_eq_of_bounds 1 ?_ 0 (by norm_num)
      intro i
      fin_cases i
      · norm_num
      · norm_num
    · refine singleton_rad_eq_of_bounds 2 ?_ 1 (by norm_num)
      intro i
      fin_cases i
      · norm_num
      · norm_num
  have hOpt15 : npCPAOptDistSum prop9IntDist Finset.univ Finset.univ_nonempty Finset.univ ![1]
      (mono_fin1 ![1]) pos_1 hpJ_1_univ = 15 := by
    apply le_antisymm
    · have hS0 : IsNestedPCenterFeasible Finset.univ ![1] (fun _ ↦ ({0} : Finset (Fin 3))) := by
        rw [isNestedPCenterFeasible_fin_one_iff]
        simp [isPCenterFeasible_iff]
      have hLe := npCPAOptDistSum_le prop9IntDist Finset.univ_nonempty (mono_fin1 ![1]) pos_1
        hpJ_1_univ hS0
      have hSing0 : serviceRadius prop9IntDist Finset.univ Finset.univ_nonempty {0}
          (Finset.singleton_nonempty 0) = 15 := by
        rw [← maxServiceRadius_def, hSing 0]
        norm_num
      rw [sumServiceRadius_def, Fin.sum_univ_one] at hLe
      linarith
    · rw [le_npCPAOptDistSum_iff]
      intro S hS
      obtain ⟨j₀, hj₀Eq⟩ := Finset.card_eq_one.mp (hS.periodFeasible 0).card_eq
      rw [sumServiceRadius_def, Fin.sum_univ_one,
        serviceRadius_congr_set Finset.univ_nonempty Finset.univ_nonempty _
          (Finset.singleton_nonempty j₀) hj₀Eq, ← maxServiceRadius_def, hSing]
      split_ifs
      · norm_num
      · norm_num
  refine ⟨prop9IntDist, prop9IntDist_nonneg, fun _ _ z' hOpt' ↦ ?_,
    ⟨mono_fin1 ![1], pos_1, hpJ_1_univ, hOpt15⟩, ?_⟩
  · obtain ⟨hSum', _⟩ :=
      hOpt'.sum_eq_npCPAOptDistSum prop9IntDist_nonneg (mono_fin1 ![1]) pos_1 hpJ_1
    rw [Fin.sum_univ_one] at hSum'
    have hSum15 : z' 0 = 15 := hSum'.trans hOpt15
    exact ⟨by linarith, by linarith⟩
  · let D := distOrderEmb prop9IntDist Finset.univ Finset.univ
    let zeroK : Fin (distFinset prop9IntDist Finset.univ Finset.univ).card :=
      ⟨0, (distFinset_nonempty prop9IntDist Finset.univ_nonempty Finset.univ_nonempty).card_pos⟩
    have hD0 : D zeroK = 0 := by
      have h0Mem : (0 : ℝ) ∈ distFinset prop9IntDist Finset.univ Finset.univ :=
        mem_distFinset_iff.mpr ⟨0, Finset.mem_univ 0, 0, Finset.mem_univ 0, rfl⟩
      obtain ⟨kZ, hkZ⟩ := exists_distOrderEmb_eq h0Mem
      have hLe : D zeroK ≤ D kZ := (distOrderEmb_strictMono prop9IntDist Finset.univ
        Finset.univ).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      obtain ⟨i, _, j, _, hEq⟩ := mem_distFinset_iff.mp
        (distOrderEmb_mem prop9IntDist Finset.univ Finset.univ zeroK)
      linarith [prop9IntDist_nonneg i j]
    let y : Fin 1 → Fin 3 → ℝ := fun _ ↦ ![1, 0, 0]
    let u : Fin 1 → Fin (distFinset prop9IntDist Finset.univ Finset.univ).card → ℝ :=
      fun _ k ↦ if k.1 = 0 then 1 else 0
    let z : Fin 1 → ℝ := ![0]
    have hyBin : ∀ j : Fin 3, IsBinary (y 0 j) := fun j ↦ by
      fin_cases j
      · exact isBinary_one
      · exact isBinary_zero
      · exact isBinary_zero
    have huBin : ∀ k, IsBinary (u 0 k) := fun k ↦ isBinary_ite (k.1 = 0)
    have huLe0 : ∀ k, D k ≤ 0 → u 0 k = 1 := fun k hk ↦ by
      by_cases hk0 : k.1 = 0
      · simp [u, hk0]
      · linarith [distOrderEmb_strictMono prop9IntDist Finset.univ Finset.univ
          (Fin.lt_def.mpr (show zeroK.1 < k.1 from Nat.pos_of_ne_zero hk0))]
    have huGe20 : ∀ k, 20 ≤ D k → u 0 k = 0 := fun k hk ↦ by
      have hk0 : k.1 ≠ 0 := fun h0 ↦ by
        have hEq : k = zeroK := Fin.ext h0
        rw [hEq, hD0] at hk
        norm_num at hk
      simp [u, hk0]
    refine ⟨y, u, z, by simp [y, Fin.sum_univ_three], ?_, ?_, ?_, huLe0, huGe20, hyBin, huBin,
      by simp [z]⟩
    · have hSumZero : ∑ k, (D k - prevDist prop9IntDist Finset.univ Finset.univ k) * u 0 k = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          by_cases hk0 : k.1 = 0
          · have hEq : k = zeroK := Fin.ext hk0
            rw [hEq, hD0, prevDist_zero]
            norm_num
          · simp [u, hk0]
      rw [prevDist_zero, hSumZero]
      simp [z]
    · intro i k hNotInt
      by_cases hkLe : D k ≤ 0
      · rw [huLe0 k hkLe]
        linarith [Finset.sum_nonneg fun j
          (_ : j ∈ Finset.univ.filter (fun j ↦ prop9IntDist i j < D k)) ↦ (hyBin j).nonneg]
      · have hkGe20 : 20 ≤ D k := by
          push Not at hNotInt
          exact hNotInt (lt_of_not_ge hkLe)
        have h0Lt : prop9IntDist i 0 < D k := by
          fin_cases i
          · simp only [Fin.zero_eta, prop9IntDist_00]
            linarith
          · simp only [Fin.mk_one, prop9IntDist_10]
            linarith
        have hSingle : (1 : ℝ) ≤
            ∑ j ∈ Finset.univ.filter (fun j ↦ prop9IntDist i j < D k), y 0 j := by
          have hy00 : y 0 0 = 1 := rfl
          rw [← hy00]
          exact Finset.single_le_sum (fun j _ ↦ (hyBin j).nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0Lt⟩)
        linarith [(huBin k).nonneg]
    · intro k hNext
      have hNe : (⟨k.1 + 1, hNext⟩ :
          Fin (distFinset prop9IntDist Finset.univ Finset.univ).card).1 ≠ 0 := by simp
      simp only [u, hNe, ↓reduceIte]
      exact (huBin k).nonneg

end Counterexamples

end Papers.arxiv_2409_11346
