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

public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2409_12436.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Option
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of Stochastic Choice-based Discrete Planning (`CAOP`, `FLoP`, `MSMFLP`)

Exact modeling, polyhedral decision spaces, reward-utility relations, and `[DPP]` objective
reductions for the three benchmark stochastic discrete planning applications in Jiajie Zhang,
Yun Hui Lin, and Gerardo Berbeglia, *Approximate Resolution of Stochastic Choice-based Discrete
Planning* (`arXiv:2409.12436`).

## Main declarations

- **Constrained Assortment Optimization (`[CAOP]`)**: `caopDecisionSpace`,
  `caopDecisionSpace_eq_polyhedralBinarySet`, `caopDecisionSpace_offerSet_nonempty`,
  `caopRelaxSpace`, `caopRelaxSpace_eq_polyhedralRelaxSet`,
  `caopDecisionSpace_subset_caopRelaxSpace`, `caopIndicatorVec`, `caopIndicatorVec_mem_iff`,
  `offerSet_caopIndicatorVec`, `caopAssortment`, `existsUnique_caopIndicatorVec_of_mem`,
  `caopReward`, `caopScenarioRevenue`, `caopScenarioRevenue_eq_scenarioRevenue`, `caopOptVal`,
  `caopOptVal_eq_dppOptVal`, `exists_caopOptVal_attained`.
- **Discrete Facility Location and Pricing (`[FLoP]`)**: `flopDecisionSpace`,
  `flopDecisionSpace_eq_polyhedralBinarySet`, `flopDecisionSpace_offerSet_nonempty`,
  `flopRelaxSpace`, `flopRelaxSpace_eq_polyhedralRelaxSet`, `flopCost`, `flopUtility`,
  `flopReward`, `IsCostMinimizer`, `flop_isUtilityMaximizer_iff_isCostMinimizer`,
  `flopUtility_lt_iff_charge_lt`, `flopReward_lt_iff_flopUtility_gt`, `flopMatrixSpace`,
  `flopLiftVec`, `flopProjMat`, `flopScenarioRevenue`,
  `flopScenarioRevenue_eq_scenarioRevenue`, `flopOptVal`, `flopOptVal_eq_dppOptVal`.
- **Market Share Maximizing Facility Location (`[MSMFLP]`)**: `msmflpDecisionSpace`,
  `msmflpDecisionSpace_eq_polyhedralBinarySet`, `msmflpDecisionSpace_offerSet_nonempty`,
  `msmflpRelaxSpace`, `msmflpRelaxSpace_eq_polyhedralRelaxSet`, `msmflpIndicatorVec`,
  `huffUtility`, `huffUtility_eq_div_sq`, `huffUtility_pos`, `msmflpReward`,
  `msmflpReward_bounds`, `msmflpReward_mono`, `msmflpReward_lt_iff`, `msmflpReward_le_iff`,
  `msmflp_isUtilityMaximizer_imp_rewardMaximizer`, `msmflpScenarioRevenue_eq_scenarioRevenue`,
  `msmflpOptVal`, `msmflpOptVal_eq_dppOptVal`.
- **Non-vacuity checks**: `caopDecisionSpace_fin2_nontrivial_and_reduction`,
  `flopDecisionSpace_fin2_nontrivial_and_reduction`,
  `msmflpDecisionSpace_fin3_nontrivial_and_reduction`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`):
- Section 2.2, Eq. `(5)`: `caopDecisionSpace`,
  `caopIndicatorVec`, `caopReward`, `caopScenarioRevenue`,
  `caopScenarioRevenue_eq_scenarioRevenue`, `caopOptVal_eq_dppOptVal`.
- Section 2.3, Eqs. `(6)`–`(7)`: `flopDecisionSpace`,
  `flopCost`, `flopUtility`, `flopReward`, `flop_isUtilityMaximizer_iff_isCostMinimizer`,
  `flopMatrixSpace`, `flopLiftVec`, `flopScenarioRevenue_eq_scenarioRevenue`,
  `flopOptVal_eq_dppOptVal`.
- Section 2.4, Eqs. `(8)`–`(10)`, Section 2.5
  (`Table 1`), and Section 6:
  `msmflpDecisionSpace`, `huffUtility`, `msmflpReward`, `msmflpReward_bounds`,
  `flopReward_lt_iff_flopUtility_gt`, `msmflpReward_mono`, `msmflpReward_lt_iff`,
  `msmflpReward_le_iff`, `msmflpScenarioRevenue_eq_scenarioRevenue`,
  `msmflpOptVal_eq_dppOptVal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

open MeasureTheory

/-! ### Constrained Assortment Optimization under Random Utilities (`[CAOP]`) -/

section CAOP

variable {𝒜 Ξ : Type*}

/-- Binary decision space `{x ∈ {0, 1}^{Option 𝒜} : x none = 1 ∧ ∑ j, x j ≤ τ + 1}`
of `[CAOP]`. -/
def caopDecisionSpace [Fintype 𝒜] (τ : ℕ) : Set (Option 𝒜 → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ x none = 1 ∧ ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1}
lemma caopDecisionSpace_def [Fintype 𝒜] (τ : ℕ) :
    caopDecisionSpace (𝒜 := 𝒜) τ =
      {x | Optimization.IsBinaryVec x ∧ x none = 1 ∧ ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1} := by
  rfl
@[simp, grind =] lemma mem_caopDecisionSpace_iff [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ} :
    x ∈ caopDecisionSpace τ ↔
      Optimization.IsBinaryVec x ∧ x none = 1 ∧ ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1 := by rfl

/-- Exact polyhedral representation of `caopDecisionSpace τ` with `m₁ = 1` and `m₂ = 1`. -/
theorem caopDecisionSpace_eq_polyhedralBinarySet [Fintype 𝒜] (τ : ℕ) :
    caopDecisionSpace (𝒜 := 𝒜) τ =
      polyhedralBinarySet (fun (_ : Fin 1) (_ : Option 𝒜) ↦ (1 : ℝ))
        (fun (_ : Fin 1) ↦ (τ : ℝ) + 1)
        (fun (_ : Fin 1) (j : Option 𝒜) ↦ Option.elim j 1 (fun _ ↦ 0))
        (fun (_ : Fin 1) ↦ (1 : ℝ)) := by
  ext x
  simp only [mem_caopDecisionSpace_iff, mem_polyhedralBinarySet_iff, Fin.forall_fin_one,
    one_mul, Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul,
    Finset.sum_const_zero, add_zero]
  tauto

/-- Continuous unit-interval relaxation of `caopDecisionSpace τ`. -/
def caopRelaxSpace [Fintype 𝒜] (τ : ℕ) : Set (Option 𝒜 → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧ ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1}
lemma caopRelaxSpace_def [Fintype 𝒜] (τ : ℕ) :
    caopRelaxSpace (𝒜 := 𝒜) τ =
      {x | Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧
        ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1} := by rfl
@[simp, grind =] lemma mem_caopRelaxSpace_iff [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ} :
    x ∈ caopRelaxSpace τ ↔
      Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧ ∑ j : Option 𝒜, x j ≤ (τ : ℝ) + 1 := by
  rfl

/-- Exact polyhedral representation of `caopRelaxSpace τ`. -/
theorem caopRelaxSpace_eq_polyhedralRelaxSet [Fintype 𝒜] (τ : ℕ) :
    caopRelaxSpace (𝒜 := 𝒜) τ =
      polyhedralRelaxSet (fun (_ : Fin 1) (_ : Option 𝒜) ↦ (1 : ℝ))
        (fun (_ : Fin 1) ↦ (τ : ℝ) + 1)
        (fun (_ : Fin 1) (j : Option 𝒜) ↦ Option.elim j 1 (fun _ ↦ 0))
        (fun (_ : Fin 1) ↦ (1 : ℝ)) := by
  ext x
  simp only [mem_caopRelaxSpace_iff, mem_polyhedralRelaxSet_iff, Fin.forall_fin_one, one_mul,
    Fintype.sum_option, Option.elim_none, Option.elim_some, zero_mul, Finset.sum_const_zero,
    add_zero]
  tauto

/-- Every binary assortment decision lies in the LP relaxation `caopRelaxSpace τ`. -/
theorem caopDecisionSpace_subset_caopRelaxSpace [Fintype 𝒜] (τ : ℕ) :
    caopDecisionSpace (𝒜 := 𝒜) τ ⊆ caopRelaxSpace τ := by
  rw [caopDecisionSpace_eq_polyhedralBinarySet, caopRelaxSpace_eq_polyhedralRelaxSet]
  exact polyhedralBinarySet_subset_polyhedralRelaxSet _ _ _ _

/-- Convexity of the continuous relaxation `caopRelaxSpace τ`. -/
theorem convex_caopRelaxSpace [Fintype 𝒜] (τ : ℕ) :
    Convex ℝ (caopRelaxSpace (𝒜 := 𝒜) τ) := by
  rw [caopRelaxSpace_eq_polyhedralRelaxSet]; exact convex_polyhedralRelaxSet _ _ _ _

/-- Every `x ∈ caopDecisionSpace τ` includes the outside option `none` in `offerSet x`. -/
theorem none_mem_offerSet_of_mem_caopDecisionSpace [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ}
    (hx : x ∈ caopDecisionSpace τ) : none ∈ offerSet x := by
  exact mem_offerSet_iff.mpr hx.2.1

/-- Every feasible `x ∈ caopDecisionSpace τ` induces a nonempty offer set. -/
theorem caopDecisionSpace_offerSet_nonempty [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ}
    (hx : x ∈ caopDecisionSpace τ) : (offerSet x).Nonempty := by
  exact ⟨none, none_mem_offerSet_of_mem_caopDecisionSpace hx⟩

/-- Binary indicator vector on `Option 𝒜` for assortment `S ⊆ 𝒜`, setting `none ↦ 1` and
`some a ↦ 1` iff `a ∈ S`. -/
noncomputable def caopIndicatorVec (S : Finset 𝒜) : Option 𝒜 → ℝ
  | none => 1
  | some a => @ite ℝ (a ∈ S) (Classical.propDecidable _) 1 0
lemma caopIndicatorVec_def (S : Finset 𝒜) :
    caopIndicatorVec S =
      fun j ↦ Option.elim j 1 (fun a ↦ @ite ℝ (a ∈ S) (Classical.propDecidable _) 1 0) := by
  ext (_ | _) <;> rfl
@[simp, grind =] lemma caopIndicatorVec_none (S : Finset 𝒜) : caopIndicatorVec S none = 1 := by
  rfl
@[simp, grind =] lemma caopIndicatorVec_some (S : Finset 𝒜) (a : 𝒜) :
    caopIndicatorVec S (some a) = @ite ℝ (a ∈ S) (Classical.propDecidable _) 1 0 := by rfl

/-- `caopIndicatorVec S` is a binary vector for every assortment `S`. -/
theorem isBinaryVec_caopIndicatorVec (S : Finset 𝒜) :
    Optimization.IsBinaryVec (caopIndicatorVec S) := by
  classical
  rintro (_ | a)
  · exact Optimization.isBinary_one
  · rw [caopIndicatorVec_some]; split_ifs
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero

/-- Total coordinate sum of `caopIndicatorVec S` equals `|S| + 1`. -/
theorem sum_caopIndicatorVec [Fintype 𝒜] (S : Finset 𝒜) :
    ∑ j : Option 𝒜, caopIndicatorVec S j = (S.card : ℝ) + 1 := by
  classical
  rw [Fintype.sum_option, caopIndicatorVec_none]
  have hones : (∑ a ∈ S, caopIndicatorVec S (some a)) = ∑ _a ∈ S, (1 : ℝ) :=
    Finset.sum_congr rfl fun a ha ↦ by rw [caopIndicatorVec_some, ite_eq_left ha]
  have hsub : (∑ a ∈ S, caopIndicatorVec S (some a)) = ∑ a, caopIndicatorVec S (some a) :=
    Finset.sum_subset (Finset.subset_univ S) fun a _ ha ↦ by
      rw [caopIndicatorVec_some, ite_eq_right ha]
  have hcard : (∑ a : 𝒜, caopIndicatorVec S (some a)) = (S.card : ℝ) := by
    rw [← hsub, hones, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- `caopIndicatorVec S` belongs to `caopDecisionSpace τ` if and only if `S.card ≤ τ`. -/
theorem caopIndicatorVec_mem_iff [Fintype 𝒜] {S : Finset 𝒜} {τ : ℕ} :
    caopIndicatorVec S ∈ caopDecisionSpace τ ↔ S.card ≤ τ := by
  rw [mem_caopDecisionSpace_iff, sum_caopIndicatorVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isBinaryVec_caopIndicatorVec S, caopIndicatorVec_none S, ?_⟩⟩
  · exact_mod_cast (by linarith [h.2.2] : (S.card : ℝ) ≤ (τ : ℝ))
  · linarith [show (S.card : ℝ) ≤ (τ : ℝ) from Nat.cast_le.mpr h]

/-- `caopDecisionSpace τ` is nonempty for every capacity `τ` (containing `∅`). -/
theorem caopDecisionSpace_nonempty [Fintype 𝒜] (τ : ℕ) :
    (caopDecisionSpace (𝒜 := 𝒜) τ).Nonempty := by
  exact ⟨caopIndicatorVec ∅, caopIndicatorVec_mem_iff.mpr (Nat.zero_le τ)⟩

/-- Membership characterization of `offerSet (caopIndicatorVec S)`. -/
theorem mem_offerSet_caopIndicatorVec_iff [Fintype 𝒜] {S : Finset 𝒜} {j : Option 𝒜} :
    j ∈ offerSet (caopIndicatorVec S) ↔ j = none ∨ ∃ a ∈ S, j = some a := by
  classical
  rw [mem_offerSet_iff]
  cases j with
  | none => simp
  | some a => rw [caopIndicatorVec_some]; split_ifs with ha <;> simp [ha]

/-- `offerSet (caopIndicatorVec S)` equals `S.insertNone` (`{none} ∪ some '' S`). -/
@[simp] theorem offerSet_caopIndicatorVec [Fintype 𝒜] (S : Finset 𝒜) :
    offerSet (caopIndicatorVec S) = S.insertNone := by
  ext j; rw [mem_offerSet_caopIndicatorVec_iff, Finset.mem_insertNone]; cases j <;> simp

/-- Product assortment `{a ∈ 𝒜 : x (some a) = 1}` extracted from `x : Option 𝒜 → ℝ`. -/
noncomputable def caopAssortment [Fintype 𝒜] (x : Option 𝒜 → ℝ) : Finset 𝒜 :=
  @Finset.filter 𝒜 (fun a ↦ x (some a) = 1) (Classical.decPred _) Finset.univ
lemma caopAssortment_def [Fintype 𝒜] (x : Option 𝒜 → ℝ) :
    caopAssortment x =
      @Finset.filter 𝒜 (fun a ↦ x (some a) = 1) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_caopAssortment_iff [Fintype 𝒜] {x : Option 𝒜 → ℝ} {a : 𝒜} :
    a ∈ caopAssortment x ↔ x (some a) = 1 := by simp [caopAssortment]

/-- `caopAssortment` is a left inverse to `caopIndicatorVec`. -/
@[simp] theorem caopAssortment_caopIndicatorVec [Fintype 𝒜] (S : Finset 𝒜) :
    caopAssortment (caopIndicatorVec S) = S := by
  classical
  ext a; rw [mem_caopAssortment_iff, caopIndicatorVec_some]; split_ifs with ha <;> simp [ha]

/-- `caopIndicatorVec` is injective on `Finset 𝒜`. -/
theorem caopIndicatorVec_injective : Function.Injective (caopIndicatorVec (𝒜 := 𝒜)) := by
  classical
  intro S₁ S₂ h; ext a
  have ha := congrFun h (some a)
  simp only [caopIndicatorVec_some] at ha
  by_cases h1 : a ∈ S₁ <;> by_cases h2 : a ∈ S₂ <;> simp_all

/-- Every `x ∈ caopDecisionSpace τ` equals `caopIndicatorVec (caopAssortment x)` with
`(caopAssortment x).card ≤ τ`. -/
theorem eq_caopIndicatorVec_of_mem_caopDecisionSpace [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ}
    (hx : x ∈ caopDecisionSpace τ) :
    caopIndicatorVec (caopAssortment x) = x ∧ (caopAssortment x).card ≤ τ := by
  classical
  have heq : caopIndicatorVec (caopAssortment x) = x := by
    ext (_ | a)
    · exact hx.2.1.symm
    · rw [caopIndicatorVec_some]
      rcases (Optimization.isBinary_iff (x (some a))).mp (hx.1 (some a)) with h0 | h1
      · have hnot : a ∉ caopAssortment x := by simp [h0]
        simp [hnot, h0]
      · have hmem : a ∈ caopAssortment x := by simp [h1]
        simp [hmem, h1]
  exact ⟨heq, caopIndicatorVec_mem_iff.mp (heq.symm ▸ hx)⟩

/-- Bijection property: every `x ∈ caopDecisionSpace τ` corresponds to a unique assortment
`S : Finset 𝒜` with `S.card ≤ τ`. -/
theorem existsUnique_caopIndicatorVec_of_mem [Fintype 𝒜] {τ : ℕ} {x : Option 𝒜 → ℝ}
    (hx : x ∈ caopDecisionSpace τ) :
    ∃! S : Finset 𝒜, S.card ≤ τ ∧ x = caopIndicatorVec S := by
  obtain ⟨heq, hcard⟩ := eq_caopIndicatorVec_of_mem_caopDecisionSpace hx
  refine ⟨caopAssortment x, ⟨hcard, heq.symm⟩, fun S ⟨_, hS⟩ ↦ ?_⟩
  exact caopIndicatorVec_injective (hS.symm.trans heq.symm)

/-- `caopDecisionSpace τ` is the exact image of `{S : Finset 𝒜 | S.card ≤ τ}` under
`caopIndicatorVec`. -/
theorem image_caopIndicatorVec [Fintype 𝒜] (τ : ℕ) :
    caopIndicatorVec '' {S : Finset 𝒜 | S.card ≤ τ} = caopDecisionSpace τ := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨S, hS, h⟩ ↦ h ▸ caopIndicatorVec_mem_iff.mpr hS, fun hx ↦ ?_⟩
  obtain ⟨heq, hcard⟩ := eq_caopIndicatorVec_of_mem_caopDecisionSpace hx
  exact ⟨caopAssortment x, hcard, heq⟩

/-- Exogenous unit profit margin `R` extended to `Option 𝒜` by assigning `0` to `none`. -/
def caopReward (R : 𝒜 → ℝ) : Option 𝒜 → Ξ → ℝ
  | none, _ => 0
  | some a, _ => R a
lemma caopReward_def (R : 𝒜 → ℝ) :
    caopReward (Ξ := Ξ) R = fun j _ ↦ Option.elim j 0 R := by ext (_ | _) _ <;> rfl
@[simp, grind =] lemma caopReward_none (R : 𝒜 → ℝ) (ξ : Ξ) : caopReward R none ξ = 0 := by rfl
@[simp, grind =] lemma caopReward_some (R : 𝒜 → ℝ) (a : 𝒜) (ξ : Ξ) :
    caopReward R (some a) ξ = R a := by rfl

/-- Assortment scenario revenue `∑ a ∈ S, R_a · I{some a = argmax_{k ∈ S ∪ {0}} U_k(ξ)}`. -/
noncomputable def caopScenarioRevenue [Fintype 𝒜] (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ)
    (S : Finset 𝒜) (ξ : Ξ) : ℝ :=
  ∑ a ∈ S, R a * choiceIndicator (fun k ↦ U k ξ) (caopIndicatorVec S) (some a)
lemma caopScenarioRevenue_def [Fintype 𝒜] (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ) (S : Finset 𝒜) :
    caopScenarioRevenue R U S =
      fun ξ ↦ ∑ a ∈ S, R a * choiceIndicator (fun k ↦ U k ξ) (caopIndicatorVec S) (some a) := by
  rfl
@[simp, grind =] lemma caopScenarioRevenue_apply [Fintype 𝒜] (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ)
    (S : Finset 𝒜) (ξ : Ξ) :
    caopScenarioRevenue R U S ξ =
      ∑ a ∈ S, R a * choiceIndicator (fun k ↦ U k ξ) (caopIndicatorVec S) (some a) := by rfl

/-- Exact agreement between `[CAOP]` assortment scenario revenue and unified `[DPP]`
`scenarioRevenue` evaluated at `caopIndicatorVec S`. -/
theorem caopScenarioRevenue_eq_scenarioRevenue [Fintype 𝒜] (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ)
    (S : Finset 𝒜) (ξ : Ξ) :
    caopScenarioRevenue R U S ξ =
      scenarioRevenue (caopReward R) U (caopIndicatorVec S) ξ := by
  rw [scenarioRevenue_apply, Fintype.sum_option, caopReward_none, zero_mul, zero_add,
    caopScenarioRevenue_apply]
  simp only [caopReward_some]
  refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
  have hnot : some a ∉ offerSet (caopIndicatorVec S) := by
    rw [mem_offerSet_caopIndicatorVec_iff]
    rintro (hnone | ⟨a', ha', heq⟩)
    · cases hnone
    · exact haS (Option.some.inj heq ▸ ha')
  rw [choiceIndicator_eq_zero_of_notMem hnot, mul_zero]

/-- On a finite measure space, measurable utilities ensure integrability of
`caopScenarioRevenue R U S`. -/
theorem integrable_caopScenarioRevenue [Fintype 𝒜] [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsFiniteMeasure ℙ] (R : 𝒜 → ℝ) {U : Option 𝒜 → Ξ → ℝ}
    (hU : ∀ j : Option 𝒜, Measurable (U j)) (S : Finset 𝒜) :
    Integrable (caopScenarioRevenue R U S) ℙ := by
  have heq : caopScenarioRevenue R U S =
      scenarioRevenue (caopReward R) U (caopIndicatorVec S) :=
    funext (caopScenarioRevenue_eq_scenarioRevenue R U S)
  rw [heq]
  let c : Option 𝒜 → ℝ := fun j ↦ Option.elim j 0 R
  have hne : (Finset.univ : Finset (Option 𝒜)).Nonempty := ⟨none, Finset.mem_univ none⟩
  refine integrable_scenarioRevenue
    (R_underbar := Finset.univ.inf' hne c) (R_bar := Finset.univ.sup' hne c)
    (fun j ↦ ?_) hU (fun j ξ ↦ ?_) (caopIndicatorVec S)
  · change Measurable (fun ξ ↦ caopReward R j ξ); cases j <;> simp [measurable_const]
  · have hcj : caopReward R j ξ = c j := by cases j <;> rfl
    rw [hcj]
    exact ⟨Finset.inf'_le c (Finset.mem_univ j), Finset.le_sup' c (Finset.mem_univ j)⟩

/-- Optimal value of `[CAOP]` maximized over assortments `S ⊆ 𝒜` of size at most `τ`. -/
noncomputable def caopOptVal [Fintype 𝒜] [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ) : ℝ :=
  sSup ((fun S : Finset 𝒜 ↦ ∫ ξ, caopScenarioRevenue R U S ξ ∂ℙ) ''
    {S : Finset 𝒜 | S.card ≤ τ})
lemma caopOptVal_def [Fintype 𝒜] [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ) :
    caopOptVal τ ℙ R U =
      sSup ((fun S : Finset 𝒜 ↦ ∫ ξ, caopScenarioRevenue R U S ξ ∂ℙ) ''
        {S : Finset 𝒜 | S.card ≤ τ}) := by rfl

/-- Exact reduction of `[CAOP]` optimal expected revenue to `dppOptVal` over
`caopDecisionSpace τ`. -/
theorem caopOptVal_eq_dppOptVal [Fintype 𝒜] [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ) :
    caopOptVal τ ℙ R U = dppOptVal (caopDecisionSpace τ) ℙ (caopReward R) U := by
  rw [caopOptVal_def, dppOptVal_def, ← image_caopIndicatorVec τ, Set.image_image]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, dppObjective_apply]
  refine ⟨fun ⟨S, hS, hv⟩ ↦ ⟨S, hS, ?_⟩, fun ⟨S, hS, hv⟩ ↦ ⟨S, hS, ?_⟩⟩
  · simpa only [caopScenarioRevenue_eq_scenarioRevenue] using hv
  · simpa only [← caopScenarioRevenue_eq_scenarioRevenue] using hv

/-- Attainment of `caopOptVal` by an assortment `S : Finset 𝒜` with `S.card ≤ τ`. -/
theorem exists_caopOptVal_attained [Fintype 𝒜] [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (R : 𝒜 → ℝ) (U : Option 𝒜 → Ξ → ℝ) :
    ∃ S : Finset 𝒜, S.card ≤ τ ∧
      (∫ ξ, caopScenarioRevenue R U S ξ ∂ℙ) = caopOptVal τ ℙ R U := by
  obtain ⟨x, hx, hval⟩ := exists_dppOptVal_attained ℙ (caopReward R) U
    (caopDecisionSpace_nonempty τ) (fun _ h ↦ h.1)
  obtain ⟨heq, hcard⟩ := eq_caopIndicatorVec_of_mem_caopDecisionSpace hx
  refine ⟨caopAssortment x, hcard, ?_⟩
  rw [caopOptVal_eq_dppOptVal, ← hval, dppObjective_apply]; congr 1; ext ξ
  calc caopScenarioRevenue R U (caopAssortment x) ξ
      = scenarioRevenue (caopReward R) U (caopIndicatorVec (caopAssortment x)) ξ :=
        caopScenarioRevenue_eq_scenarioRevenue R U (caopAssortment x) ξ
    _ = scenarioRevenue (caopReward R) U x ξ := by rw [heq]

end CAOP

/-! ### Discrete Facility Location and Pricing (`[FLoP]`) -/

section FLoP

variable {𝒜 ℒ Ξ : Type*}

/-- Unified binary decision space of `[FLoP]` over `Option (𝒜 × ℒ)`. -/
def flopDecisionSpace [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) : Set (Option (𝒜 × ℒ) → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ x none = 1 ∧
    ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧ ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1}
lemma flopDecisionSpace_def [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopDecisionSpace (𝒜 := 𝒜) (ℒ := ℒ) τ =
      {x | Optimization.IsBinaryVec x ∧ x none = 1 ∧
        ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧
        ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1} := by rfl
@[simp, grind =] lemma mem_flopDecisionSpace_iff [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {x : Option (𝒜 × ℒ) → ℝ} :
    x ∈ flopDecisionSpace τ ↔
      Optimization.IsBinaryVec x ∧ x none = 1 ∧
      ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧ ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1 := by rfl

private lemma sum_flopIneqRow [Fintype 𝒜] [Fintype ℒ] (i : Fin (Fintype.card 𝒜))
    (x : Option (𝒜 × ℒ) → ℝ) :
    (∑ j : Option (𝒜 × ℒ),
        Option.elim j (0 : ℝ) (fun p ↦
          @ite ℝ (p.1 = (Fintype.equivFin 𝒜).symm i) (Classical.propDecidable _) 1 0) * x j) =
      ∑ l : ℒ, x (some ((Fintype.equivFin 𝒜).symm i, l)) := by
  classical
  rw [Fintype.sum_option, Option.elim_none, zero_mul, zero_add, Fintype.sum_prod_type]
  have hrow : ∀ a : 𝒜,
      (∑ l : ℒ,
          @ite ℝ (a = (Fintype.equivFin 𝒜).symm i) (Classical.propDecidable _) 1 0 *
            x (some (a, l))) =
        if a = (Fintype.equivFin 𝒜).symm i then ∑ l : ℒ, x (some (a, l)) else 0 :=
    fun a ↦ by by_cases ha : a = (Fintype.equivFin 𝒜).symm i <;> simp [ha]
  simp only [Option.elim_some]; simp_rw [hrow]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Exact polyhedral representation of `flopDecisionSpace τ` with `m₁ = |𝒜|` and `m₂ = 2`. -/
theorem flopDecisionSpace_eq_polyhedralBinarySet [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopDecisionSpace (𝒜 := 𝒜) (ℒ := ℒ) τ =
      polyhedralBinarySet
        (fun (i : Fin (Fintype.card 𝒜)) (j : Option (𝒜 × ℒ)) ↦
          Option.elim j 0 (fun p ↦
            @ite ℝ (p.1 = (Fintype.equivFin 𝒜).symm i) (Classical.propDecidable _) 1 0))
        (fun (_ : Fin (Fintype.card 𝒜)) ↦ (1 : ℝ))
        ![fun j ↦ Option.elim j 1 (fun _ ↦ 0), fun _ ↦ 1]
        ![1, (τ : ℝ) + 1] := by
  ext x; rw [mem_flopDecisionSpace_iff, mem_polyhedralBinarySet_iff]; simp_rw [sum_flopIneqRow]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_option,
    Option.elim_none, one_mul, Option.elim_some, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨fun ⟨hb, h0, hsum, hle⟩ ↦ ⟨hb, fun i ↦ hle _, h0, hsum⟩,
    fun ⟨hb, hle, h0, hsum⟩ ↦ ⟨hb, h0, hsum, fun a ↦ ?_⟩⟩
  simpa only [Equiv.symm_apply_apply] using hle (Fintype.equivFin 𝒜 a)

/-- Continuous unit-interval relaxation of `flopDecisionSpace τ`. -/
def flopRelaxSpace [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) : Set (Option (𝒜 × ℒ) → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧
    ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧ ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1}
lemma flopRelaxSpace_def [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopRelaxSpace (𝒜 := 𝒜) (ℒ := ℒ) τ =
      {x | Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧
        ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧
        ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1} := by rfl
@[simp, grind =] lemma mem_flopRelaxSpace_iff [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {x : Option (𝒜 × ℒ) → ℝ} :
    x ∈ flopRelaxSpace τ ↔
      Optimization.IsUnitIntervalVec x ∧ x none = 1 ∧
      ∑ j : Option (𝒜 × ℒ), x j = (τ : ℝ) + 1 ∧ ∀ a : 𝒜, ∑ l : ℒ, x (some (a, l)) ≤ 1 := by rfl

/-- Exact polyhedral representation of `flopRelaxSpace τ`. -/
theorem flopRelaxSpace_eq_polyhedralRelaxSet [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopRelaxSpace (𝒜 := 𝒜) (ℒ := ℒ) τ =
      polyhedralRelaxSet
        (fun (i : Fin (Fintype.card 𝒜)) (j : Option (𝒜 × ℒ)) ↦
          Option.elim j 0 (fun p ↦
            @ite ℝ (p.1 = (Fintype.equivFin 𝒜).symm i) (Classical.propDecidable _) 1 0))
        (fun (_ : Fin (Fintype.card 𝒜)) ↦ (1 : ℝ))
        ![fun j ↦ Option.elim j 1 (fun _ ↦ 0), fun _ ↦ 1]
        ![1, (τ : ℝ) + 1] := by
  ext x; rw [mem_flopRelaxSpace_iff, mem_polyhedralRelaxSet_iff]; simp_rw [sum_flopIneqRow]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_option,
    Option.elim_none, one_mul, Option.elim_some, zero_mul, Finset.sum_const_zero, add_zero]
  refine ⟨fun ⟨hu, h0, hsum, hle⟩ ↦ ⟨hu, fun i ↦ hle _, h0, hsum⟩,
    fun ⟨hu, hle, h0, hsum⟩ ↦ ⟨hu, h0, hsum, fun a ↦ ?_⟩⟩
  simpa only [Equiv.symm_apply_apply] using hle (Fintype.equivFin 𝒜 a)

/-- Every binary location-pricing vector lies in the LP relaxation `flopRelaxSpace τ`. -/
theorem flopDecisionSpace_subset_flopRelaxSpace [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopDecisionSpace (𝒜 := 𝒜) (ℒ := ℒ) τ ⊆ flopRelaxSpace τ := by
  rw [flopDecisionSpace_eq_polyhedralBinarySet, flopRelaxSpace_eq_polyhedralRelaxSet]
  exact polyhedralBinarySet_subset_polyhedralRelaxSet _ _ _ _

/-- Convexity of `flopRelaxSpace τ`. -/
theorem convex_flopRelaxSpace [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    Convex ℝ (flopRelaxSpace (𝒜 := 𝒜) (ℒ := ℒ) τ) := by
  rw [flopRelaxSpace_eq_polyhedralRelaxSet]; exact convex_polyhedralRelaxSet _ _ _ _

/-- Every `x ∈ flopDecisionSpace τ` contains the outside option `none` in `offerSet x`. -/
theorem none_mem_offerSet_of_mem_flopDecisionSpace [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {x : Option (𝒜 × ℒ) → ℝ} (hx : x ∈ flopDecisionSpace τ) : none ∈ offerSet x := by
  exact mem_offerSet_iff.mpr hx.2.1

/-- Every feasible `x ∈ flopDecisionSpace τ` induces a nonempty offer set. -/
theorem flopDecisionSpace_offerSet_nonempty [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {x : Option (𝒜 × ℒ) → ℝ} (hx : x ∈ flopDecisionSpace τ) : (offerSet x).Nonempty := by
  exact ⟨none, none_mem_offerSet_of_mem_flopDecisionSpace hx⟩

/-- Customer perceived service cost `G` in `[FLoP]`, equal to reservation budget `B` on the
outside option `none` and `α * dist a ξ + charge l` on facility-price pair `some (a, l)`. -/
def flopCost (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) : Option (𝒜 × ℒ) → Ξ → ℝ
  | none, _ => B
  | some p, ξ => α * dist p.1 ξ + charge p.2
lemma flopCost_def (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) :
    flopCost α dist charge B =
      fun j ξ ↦ Option.elim j B (fun p ↦ α * dist p.1 ξ + charge p.2) := by
  ext (_ | _) _ <;> rfl
@[simp, grind =] lemma flopCost_none (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (ξ : Ξ) : flopCost α dist charge B none ξ = B := by rfl
@[simp, grind =] lemma flopCost_some (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (p : 𝒜 × ℒ) (ξ : Ξ) : flopCost α dist charge B (some p) ξ = α * dist p.1 ξ + charge p.2 := by
  rfl

/-- Customer utility `U = -G` in `[FLoP]`. -/
def flopUtility (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (j : Option (𝒜 × ℒ)) (ξ : Ξ) : ℝ :=
  -flopCost α dist charge B j ξ
lemma flopUtility_def (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) :
    flopUtility α dist charge B = fun j ξ ↦ -flopCost α dist charge B j ξ := by rfl
@[simp, grind =] lemma flopUtility_apply (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (j : Option (𝒜 × ℒ)) (ξ : Ξ) :
    flopUtility α dist charge B j ξ = -flopCost α dist charge B j ξ := by rfl

/-- Company service-charge reward `r` in `[FLoP]`, equal to `0` on `none` and `charge l` on
`some (a, l)`. -/
def flopReward (charge : ℒ → ℝ) : Option (𝒜 × ℒ) → Ξ → ℝ
  | none, _ => 0
  | some p, _ => charge p.2
lemma flopReward_def (charge : ℒ → ℝ) :
    flopReward (𝒜 := 𝒜) (Ξ := Ξ) charge =
      fun j _ ↦ Option.elim j 0 (fun p ↦ charge p.2) := by ext (_ | _) _ <;> rfl
@[simp, grind =] lemma flopReward_none (charge : ℒ → ℝ) (ξ : Ξ) :
    flopReward (𝒜 := 𝒜) charge none ξ = 0 := by rfl
@[simp, grind =] lemma flopReward_some (charge : ℒ → ℝ) (p : 𝒜 × ℒ) (ξ : Ξ) :
    flopReward charge (some p) ξ = charge p.2 := by rfl

/-- Option `j` minimizes cost `c` over finite offer set `S`. -/
def IsCostMinimizer {𝒥 : Type*} (c : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, c j ≤ c k
lemma isCostMinimizer_def {𝒥 : Type*} (c : 𝒥 → ℝ) (S : Finset 𝒥) (j : 𝒥) :
    IsCostMinimizer c S j = (j ∈ S ∧ ∀ k ∈ S, c j ≤ c k) := by rfl
@[simp, grind =] lemma isCostMinimizer_iff {𝒥 : Type*} {c : 𝒥 → ℝ} {S : Finset 𝒥} {j : 𝒥} :
    IsCostMinimizer c S j ↔ j ∈ S ∧ ∀ k ∈ S, c j ≤ c k := by rfl

/-- Maximizing `flopUtility` over `S` is equivalent to minimizing `flopCost` over `S`. -/
theorem flop_isUtilityMaximizer_iff_isCostMinimizer (α : ℝ) (dist : 𝒜 → Ξ → ℝ)
    (charge : ℒ → ℝ) (B : ℝ) (S : Finset (Option (𝒜 × ℒ))) (j : Option (𝒜 × ℒ)) (ξ : Ξ) :
    IsUtilityMaximizer (fun k ↦ flopUtility α dist charge B k ξ) S j ↔
      IsCostMinimizer (fun k ↦ flopCost α dist charge B k ξ) S j := by
  simp only [isUtilityMaximizer_iff, isCostMinimizer_iff, flopUtility_apply, neg_le_neg_iff]

/-- Negative price-utility relation at fixed facility `a`: increasing the service charge from
`charge l₁` to `charge l₂` strictly reduces customer utility. -/
theorem flopUtility_lt_iff_charge_lt (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (a : 𝒜) (l₁ l₂ : ℒ) (ξ : Ξ) :
    charge l₁ < charge l₂ ↔
      flopUtility α dist charge B (some (a, l₂)) ξ <
        flopUtility α dist charge B (some (a, l₁)) ξ := by
  simp only [flopUtility_apply, flopCost_some]; constructor <;> intro h <;> linarith

/-- Negative reward-utility relation in `[FLoP]`: at any fixed facility `a`, higher company
reward strictly corresponds to lower customer utility. -/
theorem flopReward_lt_iff_flopUtility_gt (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (a : 𝒜) (l₁ l₂ : ℒ) (ξ : Ξ) :
    flopReward charge (some (a, l₁)) ξ < flopReward charge (some (a, l₂)) ξ ↔
      flopUtility α dist charge B (some (a, l₂)) ξ <
        flopUtility α dist charge B (some (a, l₁)) ξ := by
  rw [flopReward_some, flopReward_some]
  exact flopUtility_lt_iff_charge_lt α dist charge B a l₁ l₂ ξ

/-- Non-strict negative reward-utility relation at a fixed facility `a` in `[FLoP]`. -/
theorem flopReward_le_iff_flopUtility_ge (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ)
    (a : 𝒜) (l₁ l₂ : ℒ) (ξ : Ξ) :
    flopReward charge (some (a, l₁)) ξ ≤ flopReward charge (some (a, l₂)) ξ ↔
      flopUtility α dist charge B (some (a, l₂)) ξ ≤
        flopUtility α dist charge B (some (a, l₁)) ξ := by
  simp only [flopReward_some, flopUtility_apply, flopCost_some]
  constructor <;> intro h <;> linarith

/-- Original binary location-pricing matrix decision space
`{X ∈ {0, 1}^{𝒜 × ℒ} : (∀ a, ∑ l, X a l ≤ 1) ∧ ∑ a, ∑ l, X a l = τ}` of `[FLoP]`. -/
def flopMatrixSpace [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) : Set (𝒜 → ℒ → ℝ) :=
  {X | (∀ (a : 𝒜) (l : ℒ), Optimization.IsBinary (X a l)) ∧
    (∀ a : 𝒜, ∑ l : ℒ, X a l ≤ 1) ∧ ∑ a : 𝒜, ∑ l : ℒ, X a l = (τ : ℝ)}
lemma flopMatrixSpace_def [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopMatrixSpace (𝒜 := 𝒜) (ℒ := ℒ) τ =
      {X | (∀ (a : 𝒜) (l : ℒ), Optimization.IsBinary (X a l)) ∧
        (∀ a : 𝒜, ∑ l : ℒ, X a l ≤ 1) ∧ ∑ a : 𝒜, ∑ l : ℒ, X a l = (τ : ℝ)} := by rfl
@[simp, grind =] lemma mem_flopMatrixSpace_iff [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {X : 𝒜 → ℒ → ℝ} :
    X ∈ flopMatrixSpace τ ↔
      (∀ (a : 𝒜) (l : ℒ), Optimization.IsBinary (X a l)) ∧
      (∀ a : 𝒜, ∑ l : ℒ, X a l ≤ 1) ∧ ∑ a : 𝒜, ∑ l : ℒ, X a l = (τ : ℝ) := by rfl

/-- Lift of a location-pricing matrix `X : 𝒜 → ℒ → ℝ` to `Option (𝒜 × ℒ)` setting `none ↦ 1`
and `some (a, l) ↦ X a l`. -/
def flopLiftVec (X : 𝒜 → ℒ → ℝ) : Option (𝒜 × ℒ) → ℝ
  | none => 1
  | some p => X p.1 p.2
lemma flopLiftVec_def (X : 𝒜 → ℒ → ℝ) :
    flopLiftVec X = fun j ↦ Option.elim j 1 (fun p ↦ X p.1 p.2) := by ext (_ | _) <;> rfl
@[simp, grind =] lemma flopLiftVec_none (X : 𝒜 → ℒ → ℝ) : flopLiftVec X none = 1 := by rfl
@[simp, grind =] lemma flopLiftVec_some (X : 𝒜 → ℒ → ℝ) (p : 𝒜 × ℒ) :
    flopLiftVec X (some p) = X p.1 p.2 := by rfl

/-- Projection from a unified vector `x : Option (𝒜 × ℒ) → ℝ` back to `𝒜 → ℒ → ℝ`. -/
def flopProjMat (x : Option (𝒜 × ℒ) → ℝ) (a : 𝒜) (l : ℒ) : ℝ := x (some (a, l))
lemma flopProjMat_def (x : Option (𝒜 × ℒ) → ℝ) :
    flopProjMat x = fun a l ↦ x (some (a, l)) := by rfl
@[simp, grind =] lemma flopProjMat_apply (x : Option (𝒜 × ℒ) → ℝ) (a : 𝒜) (l : ℒ) :
    flopProjMat x a l = x (some (a, l)) := by rfl

/-- `flopProjMat` is a left inverse to `flopLiftVec`. -/
@[simp]
theorem flopProjMat_flopLiftVec (X : 𝒜 → ℒ → ℝ) : flopProjMat (flopLiftVec X) = X := by rfl

/-- `flopLiftVec` is injective. -/
theorem flopLiftVec_injective : Function.Injective (flopLiftVec (𝒜 := 𝒜) (ℒ := ℒ)) := by
  intro X₁ X₂ h; ext a l; exact congrFun h (some (a, l))

/-- `flopLiftVec X` lies in `flopDecisionSpace τ` if and only if `X ∈ flopMatrixSpace τ`. -/
theorem flopLiftVec_mem_iff [Fintype 𝒜] [Fintype ℒ] {X : 𝒜 → ℒ → ℝ} {τ : ℕ} :
    flopLiftVec X ∈ flopDecisionSpace τ ↔ X ∈ flopMatrixSpace τ := by
  rw [mem_flopDecisionSpace_iff, mem_flopMatrixSpace_iff, Fintype.sum_option,
    Fintype.sum_prod_type]
  simp only [flopLiftVec_none, flopLiftVec_some]
  refine ⟨fun ⟨hb, _, hsum, hle⟩ ↦ ⟨fun a l ↦ hb (some (a, l)), hle, by linarith⟩,
    fun ⟨hb, hle, hsum⟩ ↦ ⟨?_, trivial, by linarith, hle⟩⟩
  rintro (_ | ⟨a, l⟩)
  · exact Optimization.isBinary_one
  · exact hb a l

/-- Every `x ∈ flopDecisionSpace τ` is the lift of `flopProjMat x ∈ flopMatrixSpace τ`. -/
theorem eq_flopLiftVec_of_mem_flopDecisionSpace [Fintype 𝒜] [Fintype ℒ] {τ : ℕ}
    {x : Option (𝒜 × ℒ) → ℝ} (hx : x ∈ flopDecisionSpace τ) :
    flopLiftVec (flopProjMat x) = x ∧ flopProjMat x ∈ flopMatrixSpace τ := by
  have heq : flopLiftVec (flopProjMat x) = x := by
    ext (_ | ⟨a, l⟩)
    · exact hx.2.1.symm
    · rfl
  exact ⟨heq, flopLiftVec_mem_iff.mp (heq.symm ▸ hx)⟩

/-- `flopDecisionSpace τ` is the exact image of `flopMatrixSpace τ` under `flopLiftVec`. -/
theorem image_flopLiftVec [Fintype 𝒜] [Fintype ℒ] (τ : ℕ) :
    flopLiftVec '' flopMatrixSpace (𝒜 := 𝒜) (ℒ := ℒ) τ = flopDecisionSpace τ := by
  ext x; simp only [Set.mem_image]
  refine ⟨fun ⟨X, hX, h⟩ ↦ h ▸ flopLiftVec_mem_iff.mpr hX, fun hx ↦ ?_⟩
  obtain ⟨heq, hmem⟩ := eq_flopLiftVec_of_mem_flopDecisionSpace hx
  exact ⟨flopProjMat x, hmem, heq⟩

/-- Offer set characterization for `flopLiftVec X`: `{none} ∪ {some (a, l) : X a l = 1}`. -/
theorem mem_offerSet_flopLiftVec_iff [Fintype 𝒜] [Fintype ℒ] {X : 𝒜 → ℒ → ℝ}
    {j : Option (𝒜 × ℒ)} :
    j ∈ offerSet (flopLiftVec X) ↔ j = none ∨ ∃ a l, X a l = 1 ∧ j = some (a, l) := by
  rw [mem_offerSet_iff]
  cases j with
  | none => simp
  | some p =>
    rcases p with ⟨a, l⟩
    simp only [flopLiftVec_some, reduceCtorEq, Option.some.injEq, false_or]
    refine ⟨fun h ↦ ⟨a, l, h, rfl⟩, fun ⟨_, _, h, heq⟩ ↦ ?_⟩
    cases heq; exact h

/-- When `τ ≤ Fintype.card 𝒜` and `ℒ` is nonempty, `flopMatrixSpace τ` is nonempty. -/
theorem flopMatrixSpace_nonempty [Fintype 𝒜] [Fintype ℒ] [Nonempty ℒ] {τ : ℕ}
    (hτ : τ ≤ Fintype.card 𝒜) : (flopMatrixSpace (𝒜 := 𝒜) (ℒ := ℒ) τ).Nonempty := by
  classical
  have hcard : τ ≤ (Finset.univ : Finset 𝒜).card := by simpa using hτ
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard
  let l₀ : ℒ := Classical.arbitrary ℒ
  let X : 𝒜 → ℒ → ℝ := fun a l ↦ if a ∈ S ∧ l = l₀ then 1 else 0
  have hrow : ∀ a : 𝒜, (∑ l : ℒ, X a l) = if a ∈ S then (1 : ℝ) else 0 :=
    fun a ↦ by by_cases ha : a ∈ S <;> simp [X, ha]
  refine ⟨X, fun a l ↦ ?_, fun a ↦ ?_, ?_⟩
  · dsimp only [X]; split_ifs
    · exact Optimization.isBinary_one
    · exact Optimization.isBinary_zero
  · rw [hrow a]; split_ifs <;> norm_num
  · simp_rw [hrow]; rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]

/-- When `τ ≤ Fintype.card 𝒜` and `ℒ` is nonempty, `flopDecisionSpace τ` is nonempty. -/
theorem flopDecisionSpace_nonempty [Fintype 𝒜] [Fintype ℒ] [Nonempty ℒ] {τ : ℕ}
    (hτ : τ ≤ Fintype.card 𝒜) : (flopDecisionSpace (𝒜 := 𝒜) (ℒ := ℒ) τ).Nonempty := by
  obtain ⟨X, hX⟩ := flopMatrixSpace_nonempty (ℒ := ℒ) hτ
  exact ⟨flopLiftVec X, flopLiftVec_mem_iff.mpr hX⟩

/-- Scenario revenue of `[FLoP]` for a location-pricing matrix `X : 𝒜 → ℒ → ℝ`. -/
noncomputable def flopScenarioRevenue [Fintype 𝒜] [Fintype ℒ] (α : ℝ) (dist : 𝒜 → Ξ → ℝ)
    (charge : ℒ → ℝ) (B : ℝ) (X : 𝒜 → ℒ → ℝ) (ξ : Ξ) : ℝ :=
  ∑ a : 𝒜, ∑ l : ℒ,
    charge l * choiceIndicator (fun k ↦ flopUtility α dist charge B k ξ)
      (flopLiftVec X) (some (a, l))
lemma flopScenarioRevenue_def [Fintype 𝒜] [Fintype ℒ] (α : ℝ) (dist : 𝒜 → Ξ → ℝ)
    (charge : ℒ → ℝ) (B : ℝ) (X : 𝒜 → ℒ → ℝ) :
    flopScenarioRevenue α dist charge B X = fun ξ ↦
      ∑ a : 𝒜, ∑ l : ℒ,
        charge l * choiceIndicator (fun k ↦ flopUtility α dist charge B k ξ)
          (flopLiftVec X) (some (a, l)) := by rfl
@[simp, grind =] lemma flopScenarioRevenue_apply [Fintype 𝒜] [Fintype ℒ] (α : ℝ)
    (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) (X : 𝒜 → ℒ → ℝ) (ξ : Ξ) :
    flopScenarioRevenue α dist charge B X ξ =
      ∑ a : 𝒜, ∑ l : ℒ,
        charge l * choiceIndicator (fun k ↦ flopUtility α dist charge B k ξ)
          (flopLiftVec X) (some (a, l)) := by rfl

/-- Exact agreement between `[FLoP]` matrix scenario revenue and unified `[DPP]`
`scenarioRevenue` evaluated at `flopLiftVec X`. -/
theorem flopScenarioRevenue_eq_scenarioRevenue [Fintype 𝒜] [Fintype ℒ] (α : ℝ)
    (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) (X : 𝒜 → ℒ → ℝ) (ξ : Ξ) :
    flopScenarioRevenue α dist charge B X ξ =
      scenarioRevenue (flopReward charge) (flopUtility α dist charge B) (flopLiftVec X) ξ := by
  rw [scenarioRevenue_apply, Fintype.sum_option, flopReward_none, zero_mul, zero_add,
    Fintype.sum_prod_type, flopScenarioRevenue_apply]; rfl

/-- Measurable facility distances imply Bochner integrability of `flopScenarioRevenue` on any
finite measure space. -/
theorem integrable_flopScenarioRevenue [Fintype 𝒜] [Fintype ℒ] [MeasurableSpace Ξ]
    {ℙ : Measure Ξ} [IsFiniteMeasure ℙ] (α : ℝ) {dist : 𝒜 → Ξ → ℝ}
    (hdist : ∀ a : 𝒜, Measurable (dist a)) (charge : ℒ → ℝ) (B : ℝ) (X : 𝒜 → ℒ → ℝ) :
    Integrable (flopScenarioRevenue α dist charge B X) ℙ := by
  rw [funext (flopScenarioRevenue_eq_scenarioRevenue α dist charge B X)]
  let c : Option (𝒜 × ℒ) → ℝ := fun j ↦ Option.elim j 0 (fun p ↦ charge p.2)
  have hne : (Finset.univ : Finset (Option (𝒜 × ℒ))).Nonempty := ⟨none, Finset.mem_univ none⟩
  refine integrable_scenarioRevenue
    (R_underbar := Finset.univ.inf' hne c) (R_bar := Finset.univ.sup' hne c)
    (fun j ↦ ?_) (fun j ↦ ?_) (fun j ξ ↦ ?_) (flopLiftVec X)
  · change Measurable (fun ξ ↦ flopReward charge j ξ); cases j <;> simp [measurable_const]
  · change Measurable (fun ξ ↦ flopUtility α dist charge B j ξ)
    simp only [flopUtility_apply]
    cases j with
    | none => simp only [flopCost_none]; exact measurable_const
    | some p =>
      simp only [flopCost_some]
      exact (((hdist p.1).const_mul α).add measurable_const).neg
  · have hcj : flopReward charge j ξ = c j := by cases j <;> rfl
    rw [hcj]; exact ⟨Finset.inf'_le c (Finset.mem_univ j), Finset.le_sup' c (Finset.mem_univ j)⟩

/-- Optimal value of `[FLoP]` maximized over `X ∈ flopMatrixSpace τ`. -/
noncomputable def flopOptVal [Fintype 𝒜] [Fintype ℒ] [MeasurableSpace Ξ] (τ : ℕ)
    (ℙ : Measure Ξ) (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) : ℝ :=
  sSup ((fun X : 𝒜 → ℒ → ℝ ↦ ∫ ξ, flopScenarioRevenue α dist charge B X ξ ∂ℙ) ''
    flopMatrixSpace τ)
lemma flopOptVal_def [Fintype 𝒜] [Fintype ℒ] [MeasurableSpace Ξ] (τ : ℕ)
    (ℙ : Measure Ξ) (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) :
    flopOptVal τ ℙ α dist charge B =
      sSup ((fun X : 𝒜 → ℒ → ℝ ↦ ∫ ξ, flopScenarioRevenue α dist charge B X ξ ∂ℙ) ''
        flopMatrixSpace τ) := by rfl

/-- Exact reduction of `[FLoP]` optimal expected revenue to `dppOptVal` over
`flopDecisionSpace τ`. -/
theorem flopOptVal_eq_dppOptVal [Fintype 𝒜] [Fintype ℒ] [MeasurableSpace Ξ] (τ : ℕ)
    (ℙ : Measure Ξ) (α : ℝ) (dist : 𝒜 → Ξ → ℝ) (charge : ℒ → ℝ) (B : ℝ) :
    flopOptVal τ ℙ α dist charge B =
      dppOptVal (flopDecisionSpace τ) ℙ (flopReward charge) (flopUtility α dist charge B) := by
  rw [flopOptVal_def, dppOptVal_def, ← image_flopLiftVec τ, Set.image_image]
  congr 1; ext v; simp only [Set.mem_image, dppObjective_apply]
  refine ⟨fun ⟨X, hX, hv⟩ ↦ ⟨X, hX, ?_⟩, fun ⟨X, hX, hv⟩ ↦ ⟨X, hX, ?_⟩⟩
  · simpa only [flopScenarioRevenue_eq_scenarioRevenue] using hv
  · simpa only [← flopScenarioRevenue_eq_scenarioRevenue] using hv

/-- Attainment of `flopOptVal` when `τ ≤ Fintype.card 𝒜` and `ℒ` is nonempty. -/
theorem exists_flopOptVal_attained [Fintype 𝒜] [Fintype ℒ] [Nonempty ℒ] [MeasurableSpace Ξ]
    {τ : ℕ} (hτ : τ ≤ Fintype.card 𝒜) (ℙ : Measure Ξ) (α : ℝ) (dist : 𝒜 → Ξ → ℝ)
    (charge : ℒ → ℝ) (B : ℝ) :
    ∃ X ∈ flopMatrixSpace τ,
      (∫ ξ, flopScenarioRevenue α dist charge B X ξ ∂ℙ) =
        flopOptVal τ ℙ α dist charge B := by
  obtain ⟨x, hx, hval⟩ := exists_dppOptVal_attained ℙ (flopReward charge)
    (flopUtility α dist charge B) (flopDecisionSpace_nonempty (ℒ := ℒ) hτ) (fun _ h ↦ h.1)
  obtain ⟨heq, hmem⟩ := eq_flopLiftVec_of_mem_flopDecisionSpace hx
  refine ⟨flopProjMat x, hmem, ?_⟩
  rw [flopOptVal_eq_dppOptVal, ← hval, ← heq, dppObjective_apply]; congr 1; ext ξ
  exact flopScenarioRevenue_eq_scenarioRevenue α dist charge B (flopProjMat x) ξ

end FLoP

/-! ### Market Share Maximizing Facility Location (`[MSMFLP]`) -/

section MSMFLP

variable {𝒥 Ξ : Type*}

/-- Binary decision space `{x ∈ {0, 1}^𝒥 : ∑ j, x j = τ}` of `[MSMFLP]`. -/
def msmflpDecisionSpace [Fintype 𝒥] (τ : ℕ) : Set (𝒥 → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ)}
lemma msmflpDecisionSpace_def [Fintype 𝒥] (τ : ℕ) :
    msmflpDecisionSpace (𝒥 := 𝒥) τ =
      {x | Optimization.IsBinaryVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ)} := by rfl
@[simp, grind =] lemma mem_msmflpDecisionSpace_iff [Fintype 𝒥] {τ : ℕ} {x : 𝒥 → ℝ} :
    x ∈ msmflpDecisionSpace τ ↔ Optimization.IsBinaryVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ) := by rfl

/-- Exact polyhedral representation of `msmflpDecisionSpace τ` with `m₁ = 0` and `m₂ = 1`. -/
theorem msmflpDecisionSpace_eq_polyhedralBinarySet [Fintype 𝒥] (τ : ℕ) :
    msmflpDecisionSpace (𝒥 := 𝒥) τ =
      polyhedralBinarySet Fin.elim0 Fin.elim0
        (fun (_ : Fin 1) (_ : 𝒥) ↦ (1 : ℝ)) (fun (_ : Fin 1) ↦ (τ : ℝ)) := by
  ext x
  simp only [mem_msmflpDecisionSpace_iff, mem_polyhedralBinarySet_iff, IsEmpty.forall_iff,
    true_and, Fin.forall_fin_one, one_mul]

/-- When `1 ≤ τ`, every feasible `x ∈ msmflpDecisionSpace τ` induces a nonempty offer set. -/
theorem msmflpDecisionSpace_offerSet_nonempty [Fintype 𝒥] {τ : ℕ} (hτ : 1 ≤ τ) {x : 𝒥 → ℝ}
    (hx : x ∈ msmflpDecisionSpace τ) : (offerSet x).Nonempty := by
  refine offerSet_nonempty_of_sum_pos hx.1 ?_
  rw [hx.2]; exact Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hτ)

/-- Continuous unit-interval relaxation of `msmflpDecisionSpace τ`. -/
def msmflpRelaxSpace [Fintype 𝒥] (τ : ℕ) : Set (𝒥 → ℝ) :=
  {x | Optimization.IsUnitIntervalVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ)}
lemma msmflpRelaxSpace_def [Fintype 𝒥] (τ : ℕ) :
    msmflpRelaxSpace (𝒥 := 𝒥) τ =
      {x | Optimization.IsUnitIntervalVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ)} := by rfl
@[simp, grind =] lemma mem_msmflpRelaxSpace_iff [Fintype 𝒥] {τ : ℕ} {x : 𝒥 → ℝ} :
    x ∈ msmflpRelaxSpace τ ↔ Optimization.IsUnitIntervalVec x ∧ ∑ j : 𝒥, x j = (τ : ℝ) := by rfl

/-- Exact polyhedral representation of `msmflpRelaxSpace τ`. -/
theorem msmflpRelaxSpace_eq_polyhedralRelaxSet [Fintype 𝒥] (τ : ℕ) :
    msmflpRelaxSpace (𝒥 := 𝒥) τ =
      polyhedralRelaxSet Fin.elim0 Fin.elim0
        (fun (_ : Fin 1) (_ : 𝒥) ↦ (1 : ℝ)) (fun (_ : Fin 1) ↦ (τ : ℝ)) := by
  ext x
  simp only [mem_msmflpRelaxSpace_iff, mem_polyhedralRelaxSet_iff, IsEmpty.forall_iff,
    true_and, Fin.forall_fin_one, one_mul]

/-- Every binary facility-selection vector lies in `msmflpRelaxSpace τ`. -/
theorem msmflpDecisionSpace_subset_msmflpRelaxSpace [Fintype 𝒥] (τ : ℕ) :
    msmflpDecisionSpace (𝒥 := 𝒥) τ ⊆ msmflpRelaxSpace τ := by
  rw [msmflpDecisionSpace_eq_polyhedralBinarySet, msmflpRelaxSpace_eq_polyhedralRelaxSet]
  exact polyhedralBinarySet_subset_polyhedralRelaxSet _ _ _ _

/-- Convexity of `msmflpRelaxSpace τ`. -/
theorem convex_msmflpRelaxSpace [Fintype 𝒥] (τ : ℕ) :
    Convex ℝ (msmflpRelaxSpace (𝒥 := 𝒥) τ) := by
  rw [msmflpRelaxSpace_eq_polyhedralRelaxSet]; exact convex_polyhedralRelaxSet _ _ _ _

/-- Binary indicator vector on `𝒥` for facility subset `S : Finset 𝒥`. -/
noncomputable def msmflpIndicatorVec (S : Finset 𝒥) (j : 𝒥) : ℝ :=
  @ite ℝ (j ∈ S) (Classical.propDecidable _) 1 0
lemma msmflpIndicatorVec_def (S : Finset 𝒥) :
    msmflpIndicatorVec S = fun j ↦ @ite ℝ (j ∈ S) (Classical.propDecidable _) 1 0 := by rfl
@[simp, grind =] lemma msmflpIndicatorVec_apply (S : Finset 𝒥) (j : 𝒥) :
    msmflpIndicatorVec S j = @ite ℝ (j ∈ S) (Classical.propDecidable _) 1 0 := by rfl

/-- `msmflpIndicatorVec S` is binary for every `S : Finset 𝒥`. -/
theorem isBinaryVec_msmflpIndicatorVec (S : Finset 𝒥) :
    Optimization.IsBinaryVec (msmflpIndicatorVec S) := by
  classical
  intro j; rw [msmflpIndicatorVec_apply]; split_ifs
  · exact Optimization.isBinary_one
  · exact Optimization.isBinary_zero

/-- `offerSet (msmflpIndicatorVec S)` recovers `S`. -/
@[simp] theorem offerSet_msmflpIndicatorVec [Fintype 𝒥] (S : Finset 𝒥) :
    offerSet (msmflpIndicatorVec S) = S := by
  classical
  ext j; rw [mem_offerSet_iff, msmflpIndicatorVec_apply]; split_ifs with hj <;> simp [hj]

/-- Coordinate sum of `msmflpIndicatorVec S` equals `S.card`. -/
theorem sum_msmflpIndicatorVec [Fintype 𝒥] (S : Finset 𝒥) :
    ∑ j : 𝒥, msmflpIndicatorVec S j = (S.card : ℝ) := by
  rw [← card_offerSet_eq_sum (isBinaryVec_msmflpIndicatorVec S), offerSet_msmflpIndicatorVec]

/-- `msmflpIndicatorVec S` lies in `msmflpDecisionSpace τ` if and only if `S.card = τ`. -/
theorem msmflpIndicatorVec_mem_iff [Fintype 𝒥] {S : Finset 𝒥} {τ : ℕ} :
    msmflpIndicatorVec S ∈ msmflpDecisionSpace τ ↔ S.card = τ := by
  rw [mem_msmflpDecisionSpace_iff, sum_msmflpIndicatorVec]
  exact ⟨fun h ↦ Nat.cast_injective h.2, fun h ↦ ⟨isBinaryVec_msmflpIndicatorVec S, by rw [h]⟩⟩

/-- Every `x ∈ msmflpDecisionSpace τ` equals `msmflpIndicatorVec (offerSet x)` with
`(offerSet x).card = τ`. -/
theorem eq_msmflpIndicatorVec_of_mem [Fintype 𝒥] {τ : ℕ} {x : 𝒥 → ℝ}
    (hx : x ∈ msmflpDecisionSpace τ) :
    msmflpIndicatorVec (offerSet x) = x ∧ (offerSet x).card = τ := by
  classical
  have heq : msmflpIndicatorVec (offerSet x) = x := by
    ext j; rw [msmflpIndicatorVec_apply]
    rcases (Optimization.isBinary_iff (x j)).mp (hx.1 j) with h0 | h1
    · have hnot : j ∉ offerSet x := by simp [h0]
      simp [hnot, h0]
    · have hmem : j ∈ offerSet x := by simp [h1]
      simp [hmem, h1]
  exact ⟨heq, msmflpIndicatorVec_mem_iff.mp (heq.symm ▸ hx)⟩

/-- `msmflpDecisionSpace τ` is the exact image of `{S : Finset 𝒥 | S.card = τ}` under
`msmflpIndicatorVec`. -/
theorem image_msmflpIndicatorVec [Fintype 𝒥] (τ : ℕ) :
    msmflpIndicatorVec '' {S : Finset 𝒥 | S.card = τ} = msmflpDecisionSpace τ := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨S, hS, h⟩ ↦ h ▸ msmflpIndicatorVec_mem_iff.mpr hS, fun hx ↦ ?_⟩
  obtain ⟨heq, hcard⟩ := eq_msmflpIndicatorVec_of_mem hx
  exact ⟨offerSet x, hcard, heq⟩

/-- When `τ ≤ Fintype.card 𝒥`, `msmflpDecisionSpace τ` is nonempty. -/
theorem msmflpDecisionSpace_nonempty [Fintype 𝒥] {τ : ℕ} (hτ : τ ≤ Fintype.card 𝒥) :
    (msmflpDecisionSpace (𝒥 := 𝒥) τ).Nonempty := by
  have hcard : τ ≤ (Finset.univ : Finset 𝒥).card := by simpa using hτ
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨msmflpIndicatorVec S, msmflpIndicatorVec_mem_iff.mpr hScard⟩

/-- Gravity-based Huff facility utility `U_j(ξ) = q_j * d_j(ξ)^(-2)`. -/
noncomputable def huffUtility (q : 𝒥 → ℝ) (dist : 𝒥 → Ξ → ℝ) (j : 𝒥) (ξ : Ξ) : ℝ :=
  q j * (dist j ξ) ^ (-2 : ℤ)
lemma huffUtility_def (q : 𝒥 → ℝ) (dist : 𝒥 → Ξ → ℝ) :
    huffUtility q dist = fun j ξ ↦ q j * (dist j ξ) ^ (-2 : ℤ) := by rfl
@[simp, grind =] lemma huffUtility_apply (q : 𝒥 → ℝ) (dist : 𝒥 → Ξ → ℝ) (j : 𝒥) (ξ : Ξ) :
    huffUtility q dist j ξ = q j * (dist j ξ) ^ (-2 : ℤ) := by rfl

/-- Equivalent quotient form `q j / (dist j ξ)^2` of `huffUtility`. -/
theorem huffUtility_eq_div_sq (q : 𝒥 → ℝ) (dist : 𝒥 → Ξ → ℝ) (j : 𝒥) (ξ : Ξ) :
    huffUtility q dist j ξ = q j / (dist j ξ) ^ 2 := by
  rw [huffUtility_apply, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast,
    div_eq_mul_inv]

/-- Strict positivity of `huffUtility` for positive quality `0 < q j` and positive distance
`0 < dist j ξ`. -/
theorem huffUtility_pos {q : 𝒥 → ℝ} {dist : 𝒥 → Ξ → ℝ} {j : 𝒥} {ξ : Ξ}
    (hq : 0 < q j) (hd : 0 < dist j ξ) : 0 < huffUtility q dist j ξ := by
  rw [huffUtility_eq_div_sq]; exact div_pos hq (sq_pos_of_pos hd)

/-- Partially binary market-share reward `R_j(ξ) = U_j(ξ) / (U_j(ξ) + O)` in `[MSMFLP]`. -/
noncomputable def msmflpReward (U : 𝒥 → Ξ → ℝ) (O : ℝ) (j : 𝒥) (ξ : Ξ) : ℝ :=
  U j ξ / (U j ξ + O)
lemma msmflpReward_def (U : 𝒥 → Ξ → ℝ) (O : ℝ) :
    msmflpReward U O = fun j ξ ↦ U j ξ / (U j ξ + O) := by rfl
@[simp, grind =] lemma msmflpReward_apply (U : 𝒥 → Ξ → ℝ) (O : ℝ) (j : 𝒥) (ξ : Ξ) :
    msmflpReward U O j ξ = U j ξ / (U j ξ + O) := by rfl

/-- When `0 < U j ξ` and `0 ≤ O`, the `[MSMFLP]` reward satisfies `0 < R_j(ξ) ≤ 1`. -/
theorem msmflpReward_bounds {U : 𝒥 → Ξ → ℝ} {O : ℝ} {j : 𝒥} {ξ : Ξ}
    (hU : 0 < U j ξ) (hO : 0 ≤ O) :
    0 < msmflpReward U O j ξ ∧ msmflpReward U O j ξ ≤ 1 := by
  rw [msmflpReward_apply]
  have hden : 0 < U j ξ + O := add_pos_of_pos_of_nonneg hU hO
  exact ⟨div_pos hU hden, (div_le_one hden).mpr (le_add_of_nonneg_right hO)⟩

/-- Strong positive reward-utility monotonicity: for `0 < u₁`, `0 < u₂`, and `0 ≤ O`,
`u₁ ≤ u₂` implies `u₁ / (u₁ + O) ≤ u₂ / (u₂ + O)`. -/
theorem msmflpReward_mono {u₁ u₂ O : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hO : 0 ≤ O)
    (hle : u₁ ≤ u₂) : u₁ / (u₁ + O) ≤ u₂ / (u₂ + O) := by
  have hd₁ : 0 < u₁ + O := add_pos_of_pos_of_nonneg hu₁ hO
  have hd₂ : 0 < u₂ + O := add_pos_of_pos_of_nonneg hu₂ hO
  rw [div_le_div_iff₀ hd₁ hd₂]
  linarith [mul_nonneg (sub_nonneg.mpr hle) hO]

/-- Strict order equivalence between positive utilities and `[MSMFLP]` rewards when `0 < O`. -/
theorem msmflpReward_lt_iff {u₁ u₂ O : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hO : 0 < O) :
    u₁ / (u₁ + O) < u₂ / (u₂ + O) ↔ u₁ < u₂ := by
  rw [div_lt_div_iff₀ (add_pos hu₁ hO) (add_pos hu₂ hO)]
  refine ⟨fun h ↦ lt_of_mul_lt_mul_right (by linarith : u₁ * O < u₂ * O) hO.le,
    fun h ↦ by linarith [mul_lt_mul_of_pos_right h hO]⟩

/-- Non-strict order equivalence between positive utilities and `[MSMFLP]` rewards when
`0 < O`. -/
theorem msmflpReward_le_iff {u₁ u₂ O : ℝ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (hO : 0 < O) :
    u₁ / (u₁ + O) ≤ u₂ / (u₂ + O) ↔ u₁ ≤ u₂ := by
  rw [div_le_div_iff₀ (add_pos hu₁ hO) (add_pos hu₂ hO)]
  refine ⟨fun h ↦ le_of_mul_le_mul_right (by linarith : u₁ * O ≤ u₂ * O) hO,
    fun h ↦ by linarith [mul_le_mul_of_nonneg_right h hO.le]⟩

/-- Cooperative alignment of `[MSMFLP]`: whenever `0 < U k ξ` on `S` and `0 ≤ O`, every
utility maximizer in `S` simultaneously maximizes the planner's reward `msmflpReward U O`. -/
theorem msmflp_isUtilityMaximizer_imp_rewardMaximizer {U : 𝒥 → Ξ → ℝ} {O : ℝ} {S : Finset 𝒥}
    {j : 𝒥} {ξ : Ξ} (hU : ∀ k ∈ S, 0 < U k ξ) (hO : 0 ≤ O)
    (hmax : IsUtilityMaximizer (fun k ↦ U k ξ) S j) :
    IsUtilityMaximizer (fun k ↦ msmflpReward U O k ξ) S j := by
  rw [isUtilityMaximizer_iff] at hmax ⊢
  refine ⟨hmax.1, fun k hk ↦ ?_⟩
  simp only [msmflpReward_apply]
  exact msmflpReward_mono (hU k hk) (hU j hmax.1) hO (hmax.2 k hk)

/-- When `0 < O` and utilities are positive on `S`, maximizing utility over `S` is equivalent
to maximizing `msmflpReward U O` over `S`. -/
theorem msmflp_isUtilityMaximizer_iff_rewardMaximizer {U : 𝒥 → Ξ → ℝ} {O : ℝ} {S : Finset 𝒥}
    {j : 𝒥} {ξ : Ξ} (hU : ∀ k ∈ S, 0 < U k ξ) (hO : 0 < O) :
    IsUtilityMaximizer (fun k ↦ U k ξ) S j ↔
      IsUtilityMaximizer (fun k ↦ msmflpReward U O k ξ) S j := by
  refine ⟨msmflp_isUtilityMaximizer_imp_rewardMaximizer hU hO.le, fun hmax ↦ ?_⟩
  rw [isUtilityMaximizer_iff] at hmax ⊢
  refine ⟨hmax.1, fun k hk ↦ ?_⟩
  have hkle := hmax.2 k hk; simp only [msmflpReward_apply] at hkle
  exact (msmflpReward_le_iff (hU k hk) (hU j hmax.1) hO).mp hkle

/-- Maximum reward over a nonempty facility set `S` equals `(max_{j ∈ S} U_j(ξ)) /
(max_{j ∈ S} U_j(ξ) + O)` whenever `∀ j ∈ S, 0 < U j ξ` and `0 ≤ O`. -/
theorem msmflpMaxReward_eq_div_sup' {U : 𝒥 → Ξ → ℝ} {O : ℝ} {S : Finset 𝒥}
    (hS : S.Nonempty) {ξ : Ξ} (hU : ∀ j ∈ S, 0 < U j ξ) (hO : 0 ≤ O) :
    S.sup' hS (fun j ↦ msmflpReward U O j ξ) =
      (S.sup' hS (fun j ↦ U j ξ)) / (S.sup' hS (fun j ↦ U j ξ) + O) := by
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image S (fun j ↦ U j ξ) hS
  have hsupU : S.sup' hS (fun j ↦ U j ξ) = U j₀ ξ :=
    le_antisymm (Finset.sup'_le hS _ hmax) (Finset.le_sup' (fun j ↦ U j ξ) hj₀)
  rw [hsupU]; refine le_antisymm (Finset.sup'_le hS _ fun j hj ↦ ?_) ?_
  · rw [msmflpReward_apply]; exact msmflpReward_mono (hU j hj) (hU j₀ hj₀) hO (hmax j hj)
  · have hle := Finset.le_sup' (fun j ↦ msmflpReward U O j ξ) hj₀
    rwa [msmflpReward_apply] at hle

/-- Under `∀ j ∈ S, 0 < U j ξ` and `0 ≤ O` (even in the presence of utility ties), the `[DPP]`
`scenarioRevenue` of `msmflpIndicatorVec S` equals the maximum reward over `S`. -/
theorem scenarioRevenue_msmflpIndicatorVec_eq_maxReward [Fintype 𝒥] {U : 𝒥 → Ξ → ℝ} {O : ℝ}
    {S : Finset 𝒥} (hS : S.Nonempty) {ξ : Ξ} (hU : ∀ j ∈ S, 0 < U j ξ) (hO : 0 ≤ O) :
    scenarioRevenue (msmflpReward U O) U (msmflpIndicatorVec S) ξ =
      S.sup' hS (fun j ↦ msmflpReward U O j ξ) := by
  have hoffer : offerSet (msmflpIndicatorVec S) = S := offerSet_msmflpIndicatorVec S
  have hne : (offerSet (msmflpIndicatorVec S)).Nonempty := by rwa [hoffer]
  obtain ⟨j₀, hj₀_mem, hj₀_ch, hj₀_max⟩ := exists_chosenOption_eq_some (u := fun k ↦ U k ξ) hne
  rw [scenarioRevenue_eq_of_chosenOption hj₀_ch]; rw [hoffer] at hj₀_mem hj₀_max
  have hrmax := isUtilityMaximizer_iff.mp
    (msmflp_isUtilityMaximizer_imp_rewardMaximizer hU hO hj₀_max)
  exact (le_antisymm (Finset.sup'_le hS _ hrmax.2)
    (Finset.le_sup' (fun j ↦ msmflpReward U O j ξ) hj₀_mem)).symm

/-- Exact scenario-level reduction of `[MSMFLP]` to `[DPP]`: for any nonempty `S : Finset 𝒥`,
even under utility ties, `scenarioRevenue (msmflpReward U O) U (msmflpIndicatorVec S) ξ` equals
the partially binary market share `(max_{j ∈ S} U_j(ξ)) / (max_{j ∈ S} U_j(ξ) + O)`. -/
theorem msmflpScenarioRevenue_eq_scenarioRevenue [Fintype 𝒥] {U : 𝒥 → Ξ → ℝ} {O : ℝ}
    {S : Finset 𝒥} (hS : S.Nonempty) {ξ : Ξ} (hU : ∀ j ∈ S, 0 < U j ξ) (hO : 0 ≤ O) :
    scenarioRevenue (msmflpReward U O) U (msmflpIndicatorVec S) ξ =
      (S.sup' hS (fun j ↦ U j ξ)) / (S.sup' hS (fun j ↦ U j ξ) + O) := by
  exact (scenarioRevenue_msmflpIndicatorVec_eq_maxReward hS hU hO).trans
    (msmflpMaxReward_eq_div_sup' hS hU hO)

/-- Maximum facility utility `sup_{j ∈ S} U_j(ξ)` on a finite subset `S : Finset 𝒥`. -/
noncomputable def msmflpMaxUtility (U : 𝒥 → Ξ → ℝ) (S : Finset 𝒥) (ξ : Ξ) : ℝ :=
  sSup ((fun j ↦ U j ξ) '' (S : Set 𝒥))
lemma msmflpMaxUtility_def (U : 𝒥 → Ξ → ℝ) (S : Finset 𝒥) :
    msmflpMaxUtility U S = fun ξ ↦ sSup ((fun j ↦ U j ξ) '' (S : Set 𝒥)) := by rfl
@[simp, grind =] lemma msmflpMaxUtility_apply (U : 𝒥 → Ξ → ℝ) (S : Finset 𝒥) (ξ : Ξ) :
    msmflpMaxUtility U S ξ = sSup ((fun j ↦ U j ξ) '' (S : Set 𝒥)) := by rfl

/-- On any nonempty `S : Finset 𝒥`, `msmflpMaxUtility U S ξ = S.sup' hS (fun j ↦ U j ξ)`. -/
theorem msmflpMaxUtility_eq_sup' (U : 𝒥 → Ξ → ℝ) {S : Finset 𝒥} (hS : S.Nonempty) (ξ : Ξ) :
    msmflpMaxUtility U S ξ = S.sup' hS (fun j ↦ U j ξ) := by
  rw [msmflpMaxUtility_apply]
  have hfin : ((fun j ↦ U j ξ) '' (S : Set 𝒥)).Finite := S.finite_toSet.image _
  have hne : ((fun j ↦ U j ξ) '' (S : Set 𝒥)).Nonempty :=
    (Finset.coe_nonempty.mpr hS).image _
  refine le_antisymm (csSup_le hne ?_) (Finset.sup'_le hS _ fun j hj ↦ ?_)
  · rintro _ ⟨j, hj, rfl⟩; exact Finset.le_sup' (fun k ↦ U k ξ) (Finset.mem_coe.mp hj)
  · exact le_csSup hfin.bddAbove ⟨j, Finset.mem_coe.mpr hj, rfl⟩

/-- Measurable positive utilities and `0 ≤ O` ensure Bochner integrability of `[MSMFLP]`
`scenarioRevenue` on any finite measure space. -/
theorem integrable_msmflpScenarioRevenue [Fintype 𝒥] [MeasurableSpace Ξ] {ℙ : Measure Ξ}
    [IsFiniteMeasure ℙ] {U : 𝒥 → Ξ → ℝ} (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hU_pos : ∀ (j : 𝒥) (ξ : Ξ), 0 < U j ξ) {O : ℝ} (hO : 0 ≤ O) (x : 𝒥 → ℝ) :
    Integrable (scenarioRevenue (msmflpReward U O) U x) ℙ := by
  refine integrable_scenarioRevenue (R_underbar := 0) (R_bar := 1)
    (fun j ↦ ?_) hU_meas (fun j ξ ↦ ?_) x
  · change Measurable (fun ξ ↦ msmflpReward U O j ξ)
    simp only [msmflpReward_apply]; exact (hU_meas j).div ((hU_meas j).add measurable_const)
  · have hb := msmflpReward_bounds (hU_pos j ξ) hO; exact ⟨hb.1.le, hb.2⟩

/-- Optimal value of `[MSMFLP]` maximized over facility subsets `S ⊆ 𝒥` with `S.card = τ`. -/
noncomputable def msmflpOptVal [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (U : 𝒥 → Ξ → ℝ) (O : ℝ) : ℝ :=
  sSup ((fun S : Finset 𝒥 ↦
      ∫ ξ, msmflpMaxUtility U S ξ / (msmflpMaxUtility U S ξ + O) ∂ℙ) ''
    {S : Finset 𝒥 | S.card = τ})
lemma msmflpOptVal_def [MeasurableSpace Ξ] (τ : ℕ) (ℙ : Measure Ξ)
    (U : 𝒥 → Ξ → ℝ) (O : ℝ) :
    msmflpOptVal τ ℙ U O =
      sSup ((fun S : Finset 𝒥 ↦
          ∫ ξ, msmflpMaxUtility U S ξ / (msmflpMaxUtility U S ξ + O) ∂ℙ) ''
        {S : Finset 𝒥 | S.card = τ}) := by rfl

/-- Exact reduction of `[MSMFLP]` optimal market share to `dppOptVal` over
`msmflpDecisionSpace τ` when `1 ≤ τ`, `∀ j ξ, 0 < U j ξ`, and `0 ≤ O`. -/
theorem msmflpOptVal_eq_dppOptVal [Fintype 𝒥] [MeasurableSpace Ξ] {τ : ℕ} (hτ : 1 ≤ τ)
    (ℙ : Measure Ξ) {U : 𝒥 → Ξ → ℝ} (hU : ∀ (j : 𝒥) (ξ : Ξ), 0 < U j ξ) {O : ℝ}
    (hO : 0 ≤ O) :
    msmflpOptVal τ ℙ U O =
      dppOptVal (msmflpDecisionSpace τ) ℙ (msmflpReward U O) U := by
  rw [msmflpOptVal_def, dppOptVal_def, ← image_msmflpIndicatorVec τ, Set.image_image]
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq, dppObjective_apply]
  have heq : ∀ {S : Finset 𝒥}, S.card = τ →
      (∫ ξ, msmflpMaxUtility U S ξ / (msmflpMaxUtility U S ξ + O) ∂ℙ) =
        ∫ ξ, scenarioRevenue (msmflpReward U O) U (msmflpIndicatorVec S) ξ ∂ℙ := by
    intro S hScard
    have hS : S.Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hτ.trans_eq hScard.symm))
    congr 1; ext ξ
    rw [msmflpMaxUtility_eq_sup' U hS ξ,
      ← msmflpScenarioRevenue_eq_scenarioRevenue hS (fun j _ ↦ hU j ξ) hO]
  exact ⟨fun ⟨S, hS, hv⟩ ↦ ⟨S, hS, (heq hS).symm.trans hv⟩,
    fun ⟨S, hS, hv⟩ ↦ ⟨S, hS, (heq hS).trans hv⟩⟩

/-- Attainment of `msmflpOptVal` when `1 ≤ τ ≤ Fintype.card 𝒥`, `∀ j ξ, 0 < U j ξ`, and
`0 ≤ O`. -/
theorem exists_msmflpOptVal_attained [Fintype 𝒥] [MeasurableSpace Ξ] {τ : ℕ} (hτ₁ : 1 ≤ τ)
    (hτ₂ : τ ≤ Fintype.card 𝒥) (ℙ : Measure Ξ) {U : 𝒥 → Ξ → ℝ}
    (hU : ∀ (j : 𝒥) (ξ : Ξ), 0 < U j ξ) {O : ℝ} (hO : 0 ≤ O) :
    ∃ (S : Finset 𝒥) (hS : S.Nonempty), S.card = τ ∧
      (∫ ξ, (S.sup' hS (fun j ↦ U j ξ)) / (S.sup' hS (fun j ↦ U j ξ) + O) ∂ℙ) =
        msmflpOptVal τ ℙ U O := by
  obtain ⟨x, hx, hval⟩ := exists_dppOptVal_attained ℙ (msmflpReward U O) U
    (msmflpDecisionSpace_nonempty hτ₂) (fun _ h ↦ h.1)
  obtain ⟨heq, hcard⟩ := eq_msmflpIndicatorVec_of_mem hx
  have hS : (offerSet x).Nonempty :=
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hτ₁.trans_eq hcard.symm))
  refine ⟨offerSet x, hS, hcard, ?_⟩
  rw [msmflpOptVal_eq_dppOptVal hτ₁ ℙ hU hO, ← hval, dppObjective_apply]; congr 1; ext ξ
  calc ((offerSet x).sup' hS fun j ↦ U j ξ) / (((offerSet x).sup' hS fun j ↦ U j ξ) + O)
      = scenarioRevenue (msmflpReward U O) U (msmflpIndicatorVec (offerSet x)) ξ :=
        (msmflpScenarioRevenue_eq_scenarioRevenue hS (fun j _ ↦ hU j ξ) hO).symm
    _ = scenarioRevenue (msmflpReward U O) U x ξ := by rw [heq]

end MSMFLP

/-! ### Non-vacuity and nontriviality sanity checks (`|Ω| ≥ 2`) -/

section NonVacuity

/-- Concrete non-vacuity check for `[CAOP]` on `𝒜 = Fin 2` with capacity `τ = 1`:
`caopDecisionSpace 1` has at least two distinct feasible assortments and satisfies the `[DPP]`
reduction identity. -/
theorem caopDecisionSpace_fin2_nontrivial_and_reduction {Ξ : Type*} [MeasurableSpace Ξ]
    (ℙ : Measure Ξ) (R : Fin 2 → ℝ) (U : Option (Fin 2) → Ξ → ℝ) :
    (caopDecisionSpace (𝒜 := Fin 2) 1).Nontrivial ∧
      caopOptVal 1 ℙ R U = dppOptVal (caopDecisionSpace 1) ℙ (caopReward R) U := by
  refine ⟨⟨caopIndicatorVec ∅, caopIndicatorVec_mem_iff.mpr (by decide),
    caopIndicatorVec {0}, caopIndicatorVec_mem_iff.mpr (by decide), fun heq ↦ ?_⟩,
    caopOptVal_eq_dppOptVal 1 ℙ R U⟩
  have h0 := caopIndicatorVec_injective heq
  exact Finset.notMem_empty (0 : Fin 2) (h0 ▸ Finset.mem_singleton_self 0)

/-- Concrete non-vacuity check for `[FLoP]` on `𝒜 = Fin 2`, `ℒ = Fin 2`, `τ = 1`:
`flopDecisionSpace 1` has at least two distinct feasible location-pricing vectors and satisfies
the `[DPP]` reduction identity. -/
theorem flopDecisionSpace_fin2_nontrivial_and_reduction {Ξ : Type*} [MeasurableSpace Ξ]
    (ℙ : Measure Ξ) (α : ℝ) (dist : Fin 2 → Ξ → ℝ) (charge : Fin 2 → ℝ) (B : ℝ) :
    (flopDecisionSpace (𝒜 := Fin 2) (ℒ := Fin 2) 1).Nontrivial ∧
      flopOptVal 1 ℙ α dist charge B =
        dppOptVal (flopDecisionSpace 1) ℙ (flopReward charge)
          (flopUtility α dist charge B) := by
  let X₁ : Fin 2 → Fin 2 → ℝ := fun a l ↦ if a = 0 ∧ l = 0 then 1 else 0
  let X₂ : Fin 2 → Fin 2 → ℝ := fun a l ↦ if a = 1 ∧ l = 1 then 1 else 0
  have hbin : ∀ (X : Fin 2 → Fin 2 → ℝ),
      (∀ a l, X a l = 0 ∨ X a l = 1) → ∀ a l, Optimization.IsBinary (X a l) :=
    fun X h a l ↦ (Optimization.isBinary_iff (X a l)).mpr (h a l)
  have hX₁ : X₁ ∈ flopMatrixSpace 1 := by
    rw [mem_flopMatrixSpace_iff]
    refine ⟨hbin X₁ fun a l ↦ by dsimp [X₁]; split_ifs <;> simp,
      fun a ↦ by fin_cases a <;> · rw [Fin.sum_univ_two]; norm_num [X₁], ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [X₁]
  have hX₂ : X₂ ∈ flopMatrixSpace 1 := by
    rw [mem_flopMatrixSpace_iff]
    refine ⟨hbin X₂ fun a l ↦ by dsimp [X₂]; split_ifs <;> simp,
      fun a ↦ by fin_cases a <;> · rw [Fin.sum_univ_two]; norm_num [X₂], ?_⟩
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [X₂]
  refine ⟨⟨flopLiftVec X₁, flopLiftVec_mem_iff.mpr hX₁,
    flopLiftVec X₂, flopLiftVec_mem_iff.mpr hX₂, fun heq ↦ ?_⟩,
    flopOptVal_eq_dppOptVal 1 ℙ α dist charge B⟩
  have hval : X₁ 0 0 = X₂ 0 0 := congrFun (congrFun (flopLiftVec_injective heq) 0) 0
  norm_num [X₁, X₂] at hval

/-- Concrete non-vacuity check for `[MSMFLP]` on `𝒥 = Fin 3`, `τ = 2` with positive Huff
gravity utility `q = 1`, `dist j ξ = |ξ - j| + 1`, and competitor utility `O = 1`:
`msmflpDecisionSpace 2` is nontrivial, Huff utilities and rewards lie in `(0, 1]`, and the
exact `[DPP]` reduction holds. -/
theorem msmflpDecisionSpace_fin3_nontrivial_and_reduction (ℙ : Measure ℝ) :
    let q : Fin 3 → ℝ := fun _ ↦ 1
    let dist : Fin 3 → ℝ → ℝ := fun j ξ ↦ |ξ - (j : ℝ)| + 1
    let U : Fin 3 → ℝ → ℝ := huffUtility q dist
    (msmflpDecisionSpace (𝒥 := Fin 3) 2).Nontrivial ∧
      (∀ (j : Fin 3) (ξ : ℝ), 0 < msmflpReward U 1 j ξ ∧ msmflpReward U 1 j ξ ≤ 1) ∧
      msmflpOptVal 2 ℙ U 1 =
        dppOptVal (msmflpDecisionSpace 2) ℙ (msmflpReward U 1) U := by
  intro q dist U
  have hU_pos : ∀ (j : Fin 3) (ξ : ℝ), 0 < U j ξ := fun j ξ ↦
    huffUtility_pos zero_lt_one (by positivity)
  have hS₁ : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hS₂ : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  refine ⟨⟨msmflpIndicatorVec {0, 1}, msmflpIndicatorVec_mem_iff.mpr hS₁,
    msmflpIndicatorVec {0, 2}, msmflpIndicatorVec_mem_iff.mpr hS₂, fun heq ↦ ?_⟩,
    fun j ξ ↦ msmflpReward_bounds (hU_pos j ξ) zero_le_one,
    msmflpOptVal_eq_dppOptVal (by decide) ℙ hU_pos zero_le_one⟩
  have h1 := congrFun heq 1
  simp [msmflpIndicatorVec_apply] at h1

end NonVacuity

end Papers.arxiv_2409_12436
