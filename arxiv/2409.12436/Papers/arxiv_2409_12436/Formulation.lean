module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.SampleAverage
public import Papers.arxiv_2409_12436.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sample Average Approximation MILP Formulation (`[ADPP]`)

Formalization of the Sample Average Approximation mixed-integer linear programming formulation
`[ADPP]` from Section 3.1 of Jiajie Zhang, Yun Hui Lin, and Gerardo Berbeglia, *Approximate
Resolution of Stochastic Choice-based Discrete Planning* (`arXiv:2409.12436`).

## Main declarations

- **Feasibility, objective, and optimal value**: `IsADPPFeasible`, `adppObj`, `adppOptVal`,
  `adppObj_eq_saaIndexedObjective`, `adppObj_choiceIndicator_eq_saaIndexedObjective`.
- **Choice-variable characterization and integrality relaxation**:
  `IsADPPFeasible.y_eq_zero_of_not_max`, `IsADPPFeasible.y_eq_zero_of_not_isUtilityMaximizer`,
  `isADPPFeasible_choiceIndicator`, `isADPPFeasible_unique_y_of_injOn`,
  `adppOptVal_eq_saaMax_of_injOn`, `adppObj_le_max_reward`,
  `exists_binary_adpp_attaining_max_reward`, `exists_adppOptVal_attained`.
- **Non-vacuity sanity check**: `twoOptionAssortment_adpp_check`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 3.1, Eqs. `(11)`–`(15)`: `IsADPPFeasible`, `adppObj`,
  `adppOptVal`, `adppObj_eq_saaIndexedObjective`, `adppObj_choiceIndicator_eq_saaIndexedObjective`,
  `IsADPPFeasible.y_eq_zero_of_not_max`, `isADPPFeasible_choiceIndicator`,
  `isADPPFeasible_unique_y_of_injOn`, `adppOptVal_eq_saaMax_of_injOn`, `adppObj_le_max_reward`,
  `exists_binary_adpp_attaining_max_reward`, `exists_adppOptVal_attained`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

/-! ### Sample Average Approximation `[ADPP]` formulation -/

section ADPPFormulation

variable {𝒥 ℐ : Type*} [Fintype 𝒥]

/-- Feasibility predicate for the SAA MILP `[ADPP]`, matching constraints `(15b)`–`(15f)`:
`x ∈ Ω`, `∑ j, y i j = 1`, `y i j ≤ x j`, `∑_{j : u i j < u i k} y i j + x k ≤ 1`, `0 ≤ y i j`. -/
def IsADPPFeasible (Ω : Set (𝒥 → ℝ)) (u : ℐ → 𝒥 → ℝ) (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) : Prop :=
  x ∈ Ω ∧
    (∀ i : ℐ, ∑ j : 𝒥, y i j = 1) ∧
    (∀ (i : ℐ) (j : 𝒥), y i j ≤ x j) ∧
    (∀ (i : ℐ) (k : 𝒥),
      (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
        y i j) + x k ≤ 1) ∧
    (∀ (i : ℐ) (j : 𝒥), 0 ≤ y i j)

lemma isADPPFeasible_def (Ω : Set (𝒥 → ℝ)) (u : ℐ → 𝒥 → ℝ) (x : 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) :
    IsADPPFeasible Ω u x y =
      (x ∈ Ω ∧
        (∀ i : ℐ, ∑ j : 𝒥, y i j = 1) ∧
        (∀ (i : ℐ) (j : 𝒥), y i j ≤ x j) ∧
        (∀ (i : ℐ) (k : 𝒥),
          (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
            y i j) + x k ≤ 1) ∧
        (∀ (i : ℐ) (j : 𝒥), 0 ≤ y i j)) := by
  simp only [IsADPPFeasible]

@[simp, grind =]
lemma isADPPFeasible_iff {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ} {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} :
    IsADPPFeasible Ω u x y ↔
      x ∈ Ω ∧
      (∀ i : ℐ, ∑ j : 𝒥, y i j = 1) ∧
      (∀ (i : ℐ) (j : 𝒥), y i j ≤ x j) ∧
      (∀ (i : ℐ) (k : 𝒥),
        (∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
          y i j) + x k ≤ 1) ∧
      (∀ (i : ℐ) (j : 𝒥), 0 ≤ y i j) := Iff.rfl

/-- Sample-average objective `(Fintype.card ℐ : ℝ)⁻¹ * ∑ i, ∑ j, r i j * y i j` of `[ADPP]`. -/
noncomputable def adppObj [Fintype ℐ] (r : ℐ → 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) : ℝ :=
  (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, ∑ j : 𝒥, r i j * y i j

lemma adppObj_def [Fintype ℐ] (r : ℐ → 𝒥 → ℝ) :
    adppObj r = fun y ↦ (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, ∑ j : 𝒥, r i j * y i j := by
  ext y
  simp only [adppObj]

@[simp, grind =]
lemma adppObj_apply [Fintype ℐ] (r : ℐ → 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) :
    adppObj r y = (Fintype.card ℐ : ℝ)⁻¹ * ∑ i : ℐ, ∑ j : 𝒥, r i j * y i j := by
  simp only [adppObj]

/-- Bridge from `adppObj` to `ProbabilityTheory.saaIndexedObjective`. -/
theorem adppObj_eq_saaIndexedObjective [Fintype ℐ] (r : ℐ → 𝒥 → ℝ) (y : ℐ → 𝒥 → ℝ) :
    adppObj r y =
      ProbabilityTheory.saaIndexedObjective (fun (_ : Unit) i ↦ ∑ j : 𝒥, r i j * y i j) id () := by
  rw [adppObj_apply, ProbabilityTheory.saaIndexedObjective_apply]
  rfl

/-- Bridge from `adppObj` evaluated at `choiceIndicator` to `ProbabilityTheory.saaIndexedObjective`
applied to `scenarioRevenue`. -/
theorem adppObj_choiceIndicator_eq_saaIndexedObjective [Fintype ℐ] (r u : ℐ → 𝒥 → ℝ)
    (x : 𝒥 → ℝ) :
    adppObj r (fun i j ↦ choiceIndicator (u i) x j) =
      ProbabilityTheory.saaIndexedObjective
        (fun x' i' ↦ scenarioRevenue (fun j s ↦ r s j) (fun j s ↦ u s j) x' i') id x := by
  rw [adppObj_apply, ProbabilityTheory.saaIndexedObjective_apply]
  simp only [scenarioRevenue_apply]
  rfl

/-- Optimal value `v_N` of the `[ADPP]` MILP. -/
noncomputable def adppOptVal [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y}

lemma adppOptVal_def [Fintype ℐ] (Ω : Set (𝒥 → ℝ)) (u r : ℐ → 𝒥 → ℝ) :
    adppOptVal Ω u r = sSup {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y} := by
  simp only [adppOptVal]

/-- In any `[ADPP]`-feasible solution with binary `x`, `y i j = 0` whenever `j ∉ offerSet x` or
some offered option `k ∈ offerSet x` has strictly higher utility `u i j < u i k`. -/
theorem IsADPPFeasible.y_eq_zero_of_not_max {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} (hx_bin : Optimization.IsBinaryVec x)
    (hFeas : IsADPPFeasible Ω u x y) {i : ℐ} {j : 𝒥}
    (hnot : j ∉ offerSet x ∨ ∃ k ∈ offerSet x, u i j < u i k) : y i j = 0 := by
  have hy_nn := hFeas.2.2.2.2 i j
  rcases hnot with hj_out | ⟨k, hk_in, hlt⟩
  · have hx0 : x j = 0 := by
      have hne : x j ≠ 1 := fun h1 ↦ hj_out (mem_offerSet_iff.mpr h1)
      exact (hx_bin j).eq_zero_of_ne_one hne
    linarith [hFeas.2.2.1 i j]
  · have hxk : x k = 1 := mem_offerSet_iff.mp hk_in
    have hcons := hFeas.2.2.2.1 i k
    have hsum_le :
        ∑ j' ∈ @Finset.filter 𝒥 (fun j' ↦ u i j' < u i k) (Classical.decPred _) Finset.univ,
          y i j' ≤ 0 := by linarith
    have hj_mem :
        j ∈ @Finset.filter 𝒥 (fun j' ↦ u i j' < u i k) (Classical.decPred _) Finset.univ := by
      simp [hlt]
    have hterm_le :
        y i j ≤
          ∑ j' ∈ @Finset.filter 𝒥 (fun j' ↦ u i j' < u i k) (Classical.decPred _) Finset.univ,
            y i j' :=
      Finset.single_le_sum (f := y i) (fun j' _ ↦ hFeas.2.2.2.2 i j') hj_mem
    linarith

/-- Corollary of `y_eq_zero_of_not_max`: `y i j = 0` whenever
`¬ IsUtilityMaximizer (u i) (offerSet x) j`. -/
theorem IsADPPFeasible.y_eq_zero_of_not_isUtilityMaximizer {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ}
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} (hx_bin : Optimization.IsBinaryVec x)
    (hFeas : IsADPPFeasible Ω u x y) {i : ℐ} {j : 𝒥}
    (hnot : ¬ IsUtilityMaximizer (u i) (offerSet x) j) : y i j = 0 := by
  refine hFeas.y_eq_zero_of_not_max hx_bin ?_
  by_cases hj : j ∈ offerSet x
  · right
    rw [isUtilityMaximizer_iff] at hnot
    push Not at hnot
    exact hnot hj
  · exact Or.inl hj

/-- For any binary `x ∈ Ω` with `(offerSet x).Nonempty`, `y i j := choiceIndicator (u i) x j` is
`[ADPP]`-feasible (even in the presence of utility ties). -/
theorem isADPPFeasible_choiceIndicator {Ω : Set (𝒥 → ℝ)} (u : ℐ → 𝒥 → ℝ) {x : 𝒥 → ℝ}
    (hx_mem : x ∈ Ω) (hx_bin : Optimization.IsBinaryVec x) (hx_ne : (offerSet x).Nonempty) :
    IsADPPFeasible Ω u x (fun i j ↦ choiceIndicator (u i) x j) := by
  refine ⟨hx_mem, fun i ↦ sum_choiceIndicator_eq_one (u i) hx_ne,
    fun i j ↦ choiceIndicator_le_x hx_bin j, fun i k ↦ ?_,
    fun i j ↦ choiceIndicator_nonneg (u i) x j⟩
  rcases Optimization.isBinary_iff (x k) |>.mp (hx_bin k) with h0 | h1
  · rw [h0, add_zero]
    calc ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
            choiceIndicator (u i) x j
        ≤ ∑ j : 𝒥, choiceIndicator (u i) x j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ choiceIndicator_nonneg (u i) x j
      _ = 1 := sum_choiceIndicator_eq_one (u i) hx_ne
  · have hk : k ∈ offerSet x := mem_offerSet_iff.mpr h1
    obtain ⟨j₀, _, hj₀, hj₀_max⟩ := exists_chosenOption_eq_some (u := u i) hx_ne
    have hsum0 :
        ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
          choiceIndicator (u i) x j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne : j ≠ j₀ := fun heq ↦ by
        have hle : u i k ≤ u i j₀ := (isUtilityMaximizer_iff.mp hj₀_max).2 k hk
        linarith [heq ▸ hj]
      rw [choiceIndicator_apply, hj₀, ite_eq_right]
      intro hsome
      exact absurd (Option.some.inj hsome).symm hne
    rw [hsum0, h1, zero_add]

/-- When utilities in each scenario `i` are injective on `offerSet x`, `[ADPP]` has a unique
feasible `y` at binary `x`, namely `choiceIndicator (u i) x j`, which is automatically binary and
matches the SAA objective of `scenarioRevenue`. -/
theorem isADPPFeasible_unique_y_of_injOn [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ}
    (r : ℐ → 𝒥 → ℝ) {x : 𝒥 → ℝ} (hx_mem : x ∈ Ω) (hx_bin : Optimization.IsBinaryVec x)
    (hx_ne : (offerSet x).Nonempty)
    (hInj : ∀ i : ℐ, ((offerSet x : Finset 𝒥) : Set 𝒥).InjOn (u i)) :
    IsADPPFeasible Ω u x (fun i j ↦ choiceIndicator (u i) x j) ∧
      ∀ y : ℐ → 𝒥 → ℝ, IsADPPFeasible Ω u x y →
        (y = fun i j ↦ choiceIndicator (u i) x j) ∧
        (∀ i j, Optimization.IsBinary (y i j)) ∧
        adppObj r y =
          ProbabilityTheory.saaIndexedObjective
            (fun x' i' ↦ scenarioRevenue (fun j s ↦ r s j) (fun j s ↦ u s j) x' i') id x := by
  classical
  refine ⟨isADPPFeasible_choiceIndicator u hx_mem hx_bin hx_ne, fun y hy ↦ ?_⟩
  have hy_eq : y = fun i j ↦ choiceIndicator (u i) x j := by
    ext i j
    obtain ⟨j₀, _, hj₀, hj₀_max⟩ := exists_chosenOption_eq_some (u := u i) hx_ne
    have huniq := isUniqueUtilityMaximizer_of_injOn (hInj i) hj₀_max
    have huniq' := isUniqueUtilityMaximizer_iff.mp huniq
    have hy_zero : ∀ j' ≠ j₀, y i j' = 0 := fun j' hj' ↦ by
      refine hy.y_eq_zero_of_not_max hx_bin ?_
      by_cases hj'_in : j' ∈ offerSet x
      · exact Or.inr ⟨j₀, huniq'.1, huniq'.2 j' hj'_in hj'⟩
      · exact Or.inl hj'_in
    have hsum1 : y i j₀ = 1 := by
      have hsplit : ∑ j' : 𝒥, y i j' = y i j₀ + ∑ j' ∈ Finset.univ.erase j₀, y i j' :=
        (Finset.add_sum_erase Finset.univ (y i) (Finset.mem_univ j₀)).symm
      have hrest : ∑ j' ∈ Finset.univ.erase j₀, y i j' = 0 :=
        Finset.sum_eq_zero fun j' hj' ↦ hy_zero j' (Finset.ne_of_mem_erase hj')
      linarith [hy.2.1 i]
    rw [choiceIndicator_eq_of_unique huniq j]
    split_ifs with hjj
    · rw [hjj, hsum1]
    · exact hy_zero j hjj
  refine ⟨hy_eq, fun i j ↦ ?_, ?_⟩
  · rw [hy_eq]
    exact isBinary_choiceIndicator (u i) x j
  · rw [hy_eq, adppObj_choiceIndicator_eq_saaIndexedObjective]

/-- Under scenario utility injectivity across `Ω`, `adppOptVal Ω u r` equals the `sSup` over `Ω` of
the SAA empirical objective of `scenarioRevenue`. -/
theorem adppOptVal_eq_saaMax_of_injOn [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} (u r : ℐ → 𝒥 → ℝ)
    (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty)
    (hInj : ∀ (i : ℐ) (x : 𝒥 → ℝ), x ∈ Ω → ((offerSet x : Finset 𝒥) : Set 𝒥).InjOn (u i)) :
    adppOptVal Ω u r =
      sSup ((fun x ↦ ProbabilityTheory.saaIndexedObjective
        (fun x' i' ↦ scenarioRevenue (fun j s ↦ r s j) (fun j s ↦ u s j) x' i') id x) '' Ω) := by
  rw [adppOptVal_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨x, y, hFeas, rfl⟩
    have hx := hΩ x hFeas.1
    have huniq := isADPPFeasible_unique_y_of_injOn r hFeas.1 hx.1 hx.2 (fun i ↦ hInj i x hFeas.1)
    exact ⟨x, hFeas.1, (huniq.2 y hFeas).2.2.symm⟩
  · rintro ⟨x, hxΩ, rfl⟩
    have hx := hΩ x hxΩ
    refine ⟨x, fun i j ↦ choiceIndicator (u i) x j,
      isADPPFeasible_choiceIndicator u hxΩ hx.1 hx.2, ?_⟩
    exact (adppObj_choiceIndicator_eq_saaIndexedObjective r u x).symm

/-- Even when utility ties exist, for any `[ADPP]`-feasible `(x, y)` with binary `x`, the scenario
reward `∑ j, r i j * y i j` is bounded above by the maximum reward over `utilityMaximizers`. -/
theorem adppObj_le_max_reward {Ω : Set (𝒥 → ℝ)} {u : ℐ → 𝒥 → ℝ} (r : ℐ → 𝒥 → ℝ)
    {x : 𝒥 → ℝ} {y : ℐ → 𝒥 → ℝ} (hx_bin : Optimization.IsBinaryVec x)
    (hFeas : IsADPPFeasible Ω u x y) (i : ℐ)
    (hM : (utilityMaximizers (u i) (offerSet x)).Nonempty) :
    ∑ j : 𝒥, r i j * y i j ≤ (utilityMaximizers (u i) (offerSet x)).sup' hM (r i) := by
  let M := utilityMaximizers (u i) (offerSet x)
  have hzero : ∀ j ∉ M, y i j = 0 := fun j hj ↦
    hFeas.y_eq_zero_of_not_isUtilityMaximizer hx_bin fun hmax ↦
      hj (mem_utilityMaximizers_iff.mpr hmax)
  have hsum_y : ∑ j ∈ M, y i j = 1 := by
    have hsub : ∑ j ∈ M, y i j = ∑ j : 𝒥, y i j := by
      refine Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ hzero j hj
    rw [hsub, hFeas.2.1 i]
  have hsum_ry : ∑ j : 𝒥, r i j * y i j = ∑ j ∈ M, r i j * y i j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ M) fun j _ hj ↦ ?_
    rw [hzero j hj, mul_zero]
  rw [hsum_ry]
  calc ∑ j ∈ M, r i j * y i j
      ≤ ∑ j ∈ M, M.sup' hM (r i) * y i j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' (r i) hj) (hFeas.2.2.2.2 i j)
    _ = M.sup' hM (r i) * ∑ j ∈ M, y i j := (Finset.mul_sum M _ _).symm
    _ = M.sup' hM (r i) := by rw [hsum_y, mul_one]

/-- When utility ties exist at binary `x ∈ Ω` with `(offerSet x).Nonempty`, there is a binary
`[ADPP]`-feasible `y*` attaining the maximum reward over `utilityMaximizers` in every scenario. -/
theorem exists_binary_adpp_attaining_max_reward [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} (u r : ℐ → 𝒥 → ℝ)
    {x : 𝒥 → ℝ} (hx_mem : x ∈ Ω) (hx_bin : Optimization.IsBinaryVec x)
    (hx_ne : (offerSet x).Nonempty) :
    ∃ y : ℐ → 𝒥 → ℝ, IsADPPFeasible Ω u x y ∧ (∀ i j, Optimization.IsBinary (y i j)) ∧
      (∀ i : ℐ,
        ∑ j : 𝒥, r i j * y i j =
          (utilityMaximizers (u i) (offerSet x)).sup' (utilityMaximizers_nonempty hx_ne) (r i)) ∧
      (∀ y' : ℐ → 𝒥 → ℝ, IsADPPFeasible Ω u x y' → adppObj r y' ≤ adppObj r y) := by
  classical
  have hchoose : ∀ i : ℐ, ∃ j₀ ∈ utilityMaximizers (u i) (offerSet x),
      (utilityMaximizers (u i) (offerSet x)).sup' (utilityMaximizers_nonempty hx_ne) (r i) =
        r i j₀ :=
    fun i ↦ Finset.exists_mem_eq_sup' (utilityMaximizers_nonempty hx_ne) (r i)
  choose j₀ hj₀_mem hj₀_eq using hchoose
  let y : ℐ → 𝒥 → ℝ := fun i j ↦ if j = j₀ i then 1 else 0
  have hy_bin : ∀ i j, Optimization.IsBinary (y i j) :=
    fun i j ↦ Optimization.isBinary_ite (j = j₀ i)
  have hy_feas : IsADPPFeasible Ω u x y := by
    refine ⟨hx_mem, fun i ↦ ?_, fun i j ↦ ?_, fun i k ↦ ?_, fun i j ↦ (hy_bin i j).nonneg⟩
    · simp [y]
    · dsimp only [y]
      split_ifs with hjj
      · have hj_in : j ∈ offerSet x :=
          utilityMaximizers_subset (u i) (offerSet x) (hjj ▸ hj₀_mem i)
        rw [mem_offerSet_iff.mp hj_in]
      · exact (hx_bin j).nonneg
    · rcases Optimization.isBinary_iff (x k) |>.mp (hx_bin k) with h0 | h1
      · rw [h0, add_zero]
        have hsum1 : ∑ j : 𝒥, y i j = 1 := by simp [y]
        calc ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
                y i j
            ≤ ∑ j : 𝒥, y i j := Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hy_bin i j).nonneg
          _ = 1 := hsum1
      · have hk_in : k ∈ offerSet x := mem_offerSet_iff.mpr h1
        have hj₀_max : IsUtilityMaximizer (u i) (offerSet x) (j₀ i) :=
          mem_utilityMaximizers_iff.mp (hj₀_mem i)
        have hsum0 :
            ∑ j ∈ @Finset.filter 𝒥 (fun j ↦ u i j < u i k) (Classical.decPred _) Finset.univ,
              y i j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hne : j ≠ j₀ i := fun heq ↦ by
            have hle : u i k ≤ u i (j₀ i) := (isUtilityMaximizer_iff.mp hj₀_max).2 k hk_in
            linarith [heq ▸ hj]
          simp [y, hne]
        rw [hsum0, h1, zero_add]
  refine ⟨y, hy_feas, hy_bin, fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · calc ∑ j : 𝒥, r i j * y i j
        = ∑ j : 𝒥, if j = j₀ i then r i j else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [y]
          split_ifs <;> simp
      _ = r i (j₀ i) := by simp
      _ = (utilityMaximizers (u i) (offerSet x)).sup' (utilityMaximizers_nonempty hx_ne) (r i) :=
          (hj₀_eq i).symm
  · rw [adppObj_apply, adppObj_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    have hle := adppObj_le_max_reward r hx_bin hy' i (utilityMaximizers_nonempty hx_ne)
    calc ∑ j : 𝒥, r i j * y' i j
        ≤ (utilityMaximizers (u i) (offerSet x)).sup' (utilityMaximizers_nonempty hx_ne) (r i) :=
          hle
      _ = r i (j₀ i) := hj₀_eq i
      _ = ∑ j : 𝒥, r i j * y i j := by
          symm
          calc ∑ j : 𝒥, r i j * y i j
              = ∑ j : 𝒥, if j = j₀ i then r i j else 0 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [y]
                split_ifs <;> simp
            _ = r i (j₀ i) := by simp

/-- Any nonempty binary decision space `Ω` whose elements all have nonempty offer sets attains
`adppOptVal Ω u r` at a binary-choice feasible pair `(x, y)`. -/
theorem exists_adppOptVal_attained [Fintype ℐ] {Ω : Set (𝒥 → ℝ)} (u r : ℐ → 𝒥 → ℝ)
    (hΩ_ne : Ω.Nonempty)
    (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty) :
    ∃ x y, IsADPPFeasible Ω u x y ∧ (∀ i j, Optimization.IsBinary (y i j)) ∧
      adppObj r y = adppOptVal Ω u r := by
  classical
  let bestVal : (𝒥 → ℝ) → ℝ := fun x ↦
    if h : x ∈ Ω then
      (Fintype.card ℐ : ℝ)⁻¹ *
        ∑ i : ℐ, (utilityMaximizers (u i) (offerSet x)).sup'
          (utilityMaximizers_nonempty (hΩ x h).2) (r i)
    else 0
  have hΩ_fin : Ω.Finite := finite_isBinaryVec.subset fun x hx ↦ (hΩ x hx).1
  have himg_fin : (bestVal '' Ω).Finite := hΩ_fin.image bestVal
  have himg_ne : (bestVal '' Ω).Nonempty := hΩ_ne.image bestVal
  obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := Set.Nonempty.csSup_mem himg_ne himg_fin
  obtain ⟨yStar, hyStar_feas, hyStar_bin, hyStar_sc, _⟩ :=
    exists_binary_adpp_attaining_max_reward u r hxStar_mem
      (hΩ xStar hxStar_mem).1 (hΩ xStar hxStar_mem).2
  have hobjStar : adppObj r yStar = bestVal xStar := by
    rw [adppObj_apply]
    simp only [bestVal, dite_eq_left hxStar_mem]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hyStar_sc i
  have hupper : ∀ v ∈ {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y},
      v ≤ adppObj r yStar := by
    rintro v ⟨x, y, hFeas, rfl⟩
    have hx := hΩ x hFeas.1
    have hle_best : adppObj r y ≤ bestVal x := by
      rw [adppObj_apply]
      simp only [bestVal, dite_eq_left hFeas.1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact adppObj_le_max_reward r hx.1 hFeas i (utilityMaximizers_nonempty hx.2)
    have hbest_le : bestVal x ≤ sSup (bestVal '' Ω) :=
      le_csSup himg_fin.bddAbove ⟨x, hFeas.1, rfl⟩
    linarith [hobjStar, hxStar_eq]
  have hopt : adppObj r yStar = adppOptVal Ω u r := by
    rw [adppOptVal_def]
    exact le_antisymm
      (le_csSup ⟨adppObj r yStar, hupper⟩ ⟨xStar, yStar, hyStar_feas, rfl⟩)
      (csSup_le ⟨adppObj r yStar, xStar, yStar, hyStar_feas, rfl⟩ hupper)
  exact ⟨xStar, yStar, hyStar_feas, hyStar_bin, hopt⟩

end ADPPFormulation

/-! ### Non-vacuity check on a 2-option assortment instance -/

section NonVacuityCheck

/-- Non-vacuity check on `Fin 2`: a nonempty 2-option assortment decision space `Ω` with at least
two distinct decisions, injective scenario utilities across two scenarios, cannibalization when both
options are offered, and exact `[ADPP]` optimal value `3` attained at `(![0, 1], y*)`. -/
theorem twoOptionAssortment_adpp_check :
    let C : Fin 1 → Fin 2 → ℝ := fun _ _ ↦ -1
    let d : Fin 1 → ℝ := fun _ ↦ -1
    let H : Fin 0 → Fin 2 → ℝ := Fin.elim0
    let g : Fin 0 → ℝ := Fin.elim0
    let Ω := polyhedralBinarySet C d H g
    let u : Fin 2 → Fin 2 → ℝ := ![![2, 1], ![1, 2]]
    let r : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 3
    let x0 : Fin 2 → ℝ := ![1, 0]
    let x1 : Fin 2 → ℝ := ![0, 1]
    let x01 : Fin 2 → ℝ := ![1, 1]
    let y1 : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 1 then 1 else 0
    x0 ∈ Ω ∧ x1 ∈ Ω ∧ x01 ∈ Ω ∧ x0 ≠ x1 ∧
      IsADPPFeasible Ω u x1 y1 ∧ adppObj r y1 = 3 ∧ adppOptVal Ω u r = 3 := by
  intro C d H g Ω u r x0 x1 x01 y1
  have hx0_bin : Optimization.IsBinaryVec x0 := fun j ↦ by
    fin_cases j <;> simp [x0, Optimization.isBinary_iff]
  have hx1_bin : Optimization.IsBinaryVec x1 := fun j ↦ by
    fin_cases j <;> simp [x1, Optimization.isBinary_iff]
  have hx01_bin : Optimization.IsBinaryVec x01 := fun j ↦ by
    fin_cases j <;> simp [x01, Optimization.isBinary_iff]
  have hx0 : x0 ∈ Ω := by
    refine mem_polyhedralBinarySet_iff.mpr ⟨hx0_bin, fun _ ↦ ?_, fun k ↦ k.elim0⟩
    simp [C, d, x0, Fin.sum_univ_two]
  have hx1 : x1 ∈ Ω := by
    refine mem_polyhedralBinarySet_iff.mpr ⟨hx1_bin, fun _ ↦ ?_, fun k ↦ k.elim0⟩
    simp [C, d, x1, Fin.sum_univ_two]
  have hx01 : x01 ∈ Ω := by
    refine mem_polyhedralBinarySet_iff.mpr ⟨hx01_bin, fun _ ↦ ?_, fun k ↦ k.elim0⟩
    simp [C, d, x01, Fin.sum_univ_two]
  have hne : x0 ≠ x1 := fun h ↦ by
    have h0 := congrFun h 0
    norm_num [x0, x1] at h0
  have hfeas1 : IsADPPFeasible Ω u x1 y1 := by
    refine ⟨hx1, fun _ ↦ by simp [y1], fun _ j ↦ ?_, fun i k ↦ ?_, fun _ j ↦ ?_⟩
    · fin_cases j <;> norm_num [y1, x1]
    · fin_cases i <;> fin_cases k <;> simp [y1, x1, u]
    · fin_cases j <;> norm_num [y1]
  have hobj1 : adppObj r y1 = 3 := by
    simp [adppObj_apply, r, y1]
  have hle3 : ∀ v ∈ {v : ℝ | ∃ x y, IsADPPFeasible Ω u x y ∧ v = adppObj r y}, v ≤ 3 := by
    rintro v ⟨x, y, hFeas, rfl⟩
    have hr_le : ∀ (i : Fin 2) (j : Fin 2), r i j ≤ 3 := fun i j ↦ by
      fin_cases j <;> norm_num [r]
    have hsum_le : ∀ i : Fin 2, ∑ j : Fin 2, r i j * y i j ≤ 3 := fun i ↦ by
      calc ∑ j : Fin 2, r i j * y i j
          ≤ ∑ j : Fin 2, 3 * y i j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hr_le i j) (hFeas.2.2.2.2 i j)
        _ = 3 * ∑ j : Fin 2, y i j := (Finset.mul_sum Finset.univ _ _).symm
        _ = 3 := by rw [hFeas.2.1 i, mul_one]
    rw [adppObj_apply]
    calc ((Fintype.card (Fin 2) : ℝ)⁻¹) * ∑ i : Fin 2, ∑ j : Fin 2, r i j * y i j
        ≤ (2 : ℝ)⁻¹ * ∑ _i : Fin 2, (3 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsum_le i) (by positivity)
      _ = 3 := by norm_num
  have hopt : adppOptVal Ω u r = 3 := by
    rw [adppOptVal_def]
    exact le_antisymm (csSup_le ⟨3, x1, y1, hfeas1, hobj1.symm⟩ hle3)
      (le_csSup ⟨3, hle3⟩ ⟨x1, y1, hfeas1, hobj1.symm⟩)
  exact ⟨hx0, hx1, hx01, hne, hfeas1, hobj1, hopt⟩

end NonVacuityCheck

end Papers.arxiv_2409_12436
