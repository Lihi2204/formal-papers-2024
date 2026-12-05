module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. Wadhawan, M. M. Rizvi, "Optimizing
   Inventory Management through Multiobjective Reverse Logistics with Environmental Impact",
   arXiv:2406.13226, https://arxiv.org/abs/2406.13226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.EpsilonConstraint
public import PaperLib.Optimization.Multiobjective.WeightedConstraint

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Feasible-Value-Constraint Scalarization

This module formalizes in Lean with standard Lean axioms the feasible-value-constraint (FVC)
multiobjective scalarization method ($P_{\hat{x}}^k$) and Algorithm 1 Pareto front generation
procedure from `arXiv:2406.13226`:

- **Weight equalization**: `HasEqualWeightedValues` at a reference point `xHat`, existence and
  uniqueness of equalizing weights in `Multiobjective.posSimplexSet ι` via
  `Multiobjective.reciprocalSimplexWeight`, and the equal-weighted-value ray feasible set
  `rayFeasibleSet` and subproblem `IsRayOptimal`.
- **Feasible-value-constraint subproblems**: subproblem feasibility `fvcFeasibleSet` and optimality
  `IsFvcOptimal`, exact equivalence with `Multiobjective.epsilonConstraintSet`, unconditional weak
  Pareto efficiency, strict Pareto efficiency of common solutions and under objective uniqueness or
  additive tie-breaking, and non-convex completeness over `Multiobjective.posSimplexSet ι`.
- **Pairwise non-dominance filtering and sharpness benchmarks**: `IsPairNonDominated`,
  `alg1RetainsLeft`, `alg1RetainsRight`, weak Pareto efficiency of retained candidates, and
  sharpness witnesses separating ray optimality from weak efficiency and weak efficiency from
  strict Pareto efficiency under non-unique subproblem minimizers.

## Main declarations

- `HasEqualWeightedValues`, `reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues`,
  `eq_reciprocalSimplexWeight_of_hasEqualWeightedValues`,
  `existsUnique_posSimplexSet_hasEqualWeightedValues`.
- `rayFeasibleSet`, `rayFeasibleSet_eq_iInter_weightedConstraintSet`, `IsRayOptimal`,
  `IsRayOptimal.mem_fvcFeasibleSet_self`, `isRayOptimal_congr_index`,
  `exists_isRayOptimal_not_isWeaklyEfficient`.
- `fvcFeasibleSet`, `IsFvcOptimal`, `fvcFeasibleSet_eq_epsilonConstraintSet`,
  `isFvcOptimal_iff_epsilonConstraint`, `IsFvcOptimal.isWeaklyEfficient`,
  `isEfficient_of_forall_isFvcOptimal`, `isEfficient_of_fvcOptimal_fin_two`,
  `isEfficient_of_isFvcOptimal_unique_obj`, `isEfficient_of_isFvcOptimal_and_sum_le`,
  `isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal`,
  `isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal_shiftedObj`.
- `IsPairNonDominated`, `alg1RetainsLeft`, `alg1RetainsRight`, `isWeaklyEfficient_of_alg1Retained`,
  `alg1RetainsLeft_sharpness_three_points`, `alg1RetainsLeft_sharpness_mem_feasible`,
  `isRayOptimal_sharpness_mem_feasible`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2406.13226`):

- Section 4.2, Eq. (6): `HasEqualWeightedValues`,
  `hasEqualWeightedValues_iff_forall_ne`, `hasEqualWeightedValues_fin_two`,
  `reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues`,
  `eq_reciprocalSimplexWeight_of_hasEqualWeightedValues`,
  `existsUnique_posSimplexSet_hasEqualWeightedValues`.
- Section 4.2, Eq. (7) (`\label{nchep}`, $P_{\hat{x}}^k$): `fvcFeasibleSet`,
  `IsFvcOptimal`, `mem_fvcFeasibleSet_self`, `fvcFeasibleSet_eq_epsilonConstraintSet`,
  `isFvcOptimal_iff_epsilonConstraint`, `IsFvcOptimal.isWeaklyEfficient`,
  `isEfficient_of_forall_isFvcOptimal`, `isEfficient_of_isFvcOptimal_unique_obj`,
  `isEfficient_of_isFvcOptimal_and_sum_le`,
  `isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal`,
  `isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal_shiftedObj`,
  `isWeaklyEfficient_of_exists_posSimplexSet_isFvcOptimal`,
  `exists_isWeaklyEfficient_not_isFvcOptimal`.
- Section 7.2, Algorithm 1 Step 4 (equal-weighted-value ray subproblem):
  `rayFeasibleSet`, `rayFeasibleSet_eq_iInter_weightedConstraintSet`, `IsRayOptimal`,
  `IsRayOptimal.mem_fvcFeasibleSet_self`, `isRayOptimal_congr_index`,
  `exists_isRayOptimal_not_isWeaklyEfficient`.
- Section 7.2, Algorithm 1 Step 5–Step 6 (subproblem solution, common-solution
  branch, and pairwise non-dominance filtering): `isEfficient_of_fvcOptimal_fin_two`,
  `isEfficient_of_fvcOptimal_fin_two_obj_eq`, `IsPairNonDominated`, `alg1RetainsLeft`,
  `alg1RetainsRight`, `alg1RetainsLeft_or_alg1RetainsRight`, `isWeaklyEfficient_of_alg1Retained`,
  `alg1RetainsLeft_sharpness_three_points`, `alg1RetainsLeft_sharpness_mem_feasible`,
  `isRayOptimal_sharpness_mem_feasible`.

## Formalization Notes

In `arXiv:2406.13226` Section 7.2, Algorithm 1 Step 5(b)(ii)–Step 6 states that
all recorded solutions are Pareto points, while Step 5(b) determines weakly efficient solutions.
When scalar subproblem minimizers are non-unique, pairwise comparison of $(\bar{x}_1, \bar{x}_2)$ in
Algorithm 1 Step 5(b)(ii) (`alg1RetainsLeft_sharpness_three_points` and
`alg1RetainsLeft_sharpness_mem_feasible`) guarantees weak Pareto efficiency
(`Multiobjective.IsWeaklyEfficient`) rather than strict Pareto efficiency
(`Multiobjective.IsEfficient`). Strict Pareto efficiency holds unconditionally in the common
solution branch $\bar{x}_1 = \bar{x}_2$ of Algorithm 1 Step 5(b)(i)
(`isEfficient_of_fvcOptimal_fin_two`), and under objective uniqueness or additive tie-breaking.
-/

@[expose] public section

namespace Papers.arxiv_2406_13226

open PaperLib.Optimization

/-! ### Feasible-value-constraint weight equalization -/

section WeightEqualization

/-- Equalized weighted objective values at `xHat`: `∀ i k, w i * J xHat i = w k * J xHat k`. -/
def HasEqualWeightedValues {U ι : Type*} (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) : Prop :=
  ∀ i k, w i * J xHat i = w k * J xHat k

variable {U ι : Type*}

theorem hasEqualWeightedValues_def (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) :
    HasEqualWeightedValues J w xHat = (∀ i k, w i * J xHat i = w k * J xHat k) := rfl

@[simp, grind =]
theorem hasEqualWeightedValues_iff {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} :
    HasEqualWeightedValues J w xHat ↔ ∀ i k, w i * J xHat i = w k * J xHat k := Iff.rfl

/-- Off-diagonal characterization of `HasEqualWeightedValues` relative to a fixed index `k : ι`. -/
theorem hasEqualWeightedValues_iff_forall_ne {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} (k : ι) :
    HasEqualWeightedValues J w xHat ↔ ∀ i, i ≠ k → w k * J xHat k = w i * J xHat i := by
  refine ⟨fun h i _ ↦ h k i, fun h i j ↦ ?_⟩
  classical
  have hik : w k * J xHat k = w i * J xHat i := if hi : i = k then hi ▸ rfl else h i hi
  have hjk : w k * J xHat k = w j * J xHat j := if hj : j = k then hj ▸ rfl else h j hj
  exact hik.symm.trans hjk

/-- Two-criterion characterization of `HasEqualWeightedValues` on `Fin 2`. -/
theorem hasEqualWeightedValues_fin_two {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ} {xHat : U} :
    HasEqualWeightedValues J w xHat ↔ w 0 * J xHat 0 = w 1 * J xHat 1 := by
  refine ⟨fun h ↦ h 0 1, fun h i k ↦ ?_⟩
  fin_cases i <;> fin_cases k <;> first | rfl | exact h | exact h.symm

/-- Positive scalar rescaling (`0 < c`) of `w` preserves `HasEqualWeightedValues`. -/
theorem hasEqualWeightedValues_smul_pos_iff {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {c : ℝ}
    (hc : 0 < c) : HasEqualWeightedValues J (c • w) xHat ↔ HasEqualWeightedValues J w xHat := by
  simp only [hasEqualWeightedValues_iff, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_eq_mul_left_iff, hc.ne', or_false]

/-- Under `∀ i, 0 < J xHat i`, `Multiobjective.reciprocalSimplexWeight (J xHat)` equalizes
weighted objective values at `xHat`. -/
theorem hasEqualWeightedValues_reciprocalSimplexWeight [Fintype ι] {J : U → ι → ℝ} {xHat : U}
    (hpos : ∀ i, 0 < J xHat i) :
    HasEqualWeightedValues J (Multiobjective.reciprocalSimplexWeight (J xHat)) xHat :=
  fun i k ↦ Multiobjective.reciprocalSimplexWeight_mul_eq_mul hpos i k

/-- On `[Fintype ι] [Nonempty ι]` with `∀ i, 0 < J xHat i`,
`Multiobjective.reciprocalSimplexWeight (J xHat)` belongs to `Multiobjective.posSimplexSet ι` and
satisfies `HasEqualWeightedValues J _ xHat`. -/
theorem reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues [Fintype ι]
    [Nonempty ι] {J : U → ι → ℝ} {xHat : U} (hpos : ∀ i, 0 < J xHat i) :
    Multiobjective.reciprocalSimplexWeight (J xHat) ∈ Multiobjective.posSimplexSet ι ∧
      HasEqualWeightedValues J (Multiobjective.reciprocalSimplexWeight (J xHat)) xHat :=
  ⟨Multiobjective.reciprocalSimplexWeight_mem_posSimplexSet hpos,
    hasEqualWeightedValues_reciprocalSimplexWeight hpos⟩

/-- **Uniqueness of equalizing simplex weights**: if `∀ i, 0 < J xHat i`, any
`w ∈ Multiobjective.posSimplexSet ι` satisfying `HasEqualWeightedValues J w xHat` equals
`Multiobjective.reciprocalSimplexWeight (J xHat)`. -/
theorem eq_reciprocalSimplexWeight_of_hasEqualWeightedValues [Fintype ι] {J : U → ι → ℝ}
    {w : ι → ℝ} {xHat : U} (hw : w ∈ Multiobjective.posSimplexSet ι)
    (heq : HasEqualWeightedValues J w xHat) (hpos : ∀ i, 0 < J xHat i) :
    w = Multiobjective.reciprocalSimplexWeight (J xHat) := by
  obtain ⟨_, hw_sum⟩ := Multiobjective.mem_posSimplexSet_iff.mp hw
  ext i
  rw [Multiobjective.reciprocalSimplexWeight_apply]
  have hmul : ∀ j, w j = w i * J xHat i * (J xHat j)⁻¹ := fun j ↦ by
    rw [← heq j i, mul_assoc, mul_inv_cancel₀ (hpos j).ne', mul_one]
  have hsum_inv : w i * J xHat i * ∑ j, (J xHat j)⁻¹ = 1 := by
    rw [Finset.mul_sum, ← hw_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (hmul j).symm
  have hinv_pos : 0 < ∑ j, (J xHat j)⁻¹ :=
    Finset.sum_pos (fun j _ ↦ inv_pos.mpr (hpos j)) ⟨i, Finset.mem_univ i⟩
  rw [hmul i, (eq_div_iff hinv_pos.ne').mpr hsum_inv, one_div_mul_eq_div]

/-- Existence and uniqueness of `w ∈ Multiobjective.posSimplexSet ι` equalizing `w i * J xHat i`
when `[Fintype ι] [Nonempty ι]` and `∀ i, 0 < J xHat i`. -/
theorem existsUnique_posSimplexSet_hasEqualWeightedValues [Fintype ι] [Nonempty ι] {J : U → ι → ℝ}
    {xHat : U} (hpos : ∀ i, 0 < J xHat i) :
    ∃! w, w ∈ Multiobjective.posSimplexSet ι ∧ HasEqualWeightedValues J w xHat :=
  ⟨Multiobjective.reciprocalSimplexWeight (J xHat),
    reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues hpos,
    fun _ ⟨hw, heq⟩ ↦ eq_reciprocalSimplexWeight_of_hasEqualWeightedValues hw heq hpos⟩

/-- Equal-weighted-value ray feasible set `{x ∈ S | HasEqualWeightedValues J w x}` for locating
an anchor point `xHat` with equalized weighted objective values. -/
def rayFeasibleSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) : Set U :=
  {x ∈ S | HasEqualWeightedValues J w x}

theorem rayFeasibleSet_def (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) :
    rayFeasibleSet S J w = {x ∈ S | HasEqualWeightedValues J w x} := rfl

@[simp, grind =]
theorem mem_rayFeasibleSet_iff {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {x : U} :
    x ∈ rayFeasibleSet S J w ↔ x ∈ S ∧ HasEqualWeightedValues J w x := Iff.rfl

/-- Inclusion of `rayFeasibleSet S J w` into `S`. -/
theorem rayFeasibleSet_subset (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) :
    rayFeasibleSet S J w ⊆ S := fun _ hx ↦ hx.1

/-- Positive scalar rescaling (`0 < c`) of `w` leaves `rayFeasibleSet` invariant. -/
theorem rayFeasibleSet_smul_pos {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {c : ℝ} (hc : 0 < c) :
    rayFeasibleSet S J (c • w) = rayFeasibleSet S J w := by
  ext x
  simp only [mem_rayFeasibleSet_iff, hasEqualWeightedValues_smul_pos_iff hc]

/-- Two-criterion characterization of `rayFeasibleSet` on `Fin 2`. -/
theorem rayFeasibleSet_fin_two (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    rayFeasibleSet S J w = {x ∈ S | w 0 * J x 0 = w 1 * J x 1} := by
  ext x
  simp only [mem_rayFeasibleSet_iff, hasEqualWeightedValues_fin_two, Set.mem_ofPred_eq]

/-- On `[Nonempty ι]`, `rayFeasibleSet S J w` coincides with the intersection of all
weighted-constraint feasible sets `Multiobjective.weightedConstraintSet S J w k`. -/
theorem rayFeasibleSet_eq_iInter_weightedConstraintSet [Nonempty ι] (S : Set U) (J : U → ι → ℝ)
    (w : ι → ℝ) :
    rayFeasibleSet S J w = ⋂ k, Multiobjective.weightedConstraintSet S J w k := by
  ext x
  simp only [mem_rayFeasibleSet_iff, Set.mem_iInter, Multiobjective.mem_weightedConstraintSet_iff]
  refine ⟨fun ⟨hx, heq⟩ k ↦ ⟨hx, fun j ↦ (heq j k).le⟩, fun h ↦ ?_⟩
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact ⟨(h k₀).1, fun i j ↦ le_antisymm ((h j).2 i) ((h i).2 j)⟩

end WeightEqualization

/-! ### Feasible-value-constraint subproblems and epsilon-constraint equivalence -/

section FvcSubproblem

/-- Feasible set `{x ∈ S | ∀ i, i ≠ k → w i * J x i ≤ w k * J xHat k}` of the `k`-th
feasible-value-constraint scalarization subproblem anchored at `xHat` with weights `w`. -/
def fvcFeasibleSet {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) (k : ι) :
    Set U :=
  {x ∈ S | ∀ i, i ≠ k → w i * J x i ≤ w k * J xHat k}

/-- Optimality predicate for the `k`-th feasible-value-constraint subproblem: `xBar` belongs to
`fvcFeasibleSet S J w xHat k` and minimizes `x ↦ w k * J x k` over that set. -/
def IsFvcOptimal {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) (k : ι)
    (xBar : U) : Prop :=
  xBar ∈ fvcFeasibleSet S J w xHat k ∧
    IsMinOn (fun x ↦ w k * J x k) (fvcFeasibleSet S J w xHat k) xBar

variable {U ι : Type*}

theorem fvcFeasibleSet_def (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) (k : ι) :
    fvcFeasibleSet S J w xHat k = {x ∈ S | ∀ i, i ≠ k → w i * J x i ≤ w k * J xHat k} := rfl

@[simp, grind =]
theorem mem_fvcFeasibleSet_iff {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {x : U} :
    x ∈ fvcFeasibleSet S J w xHat k ↔ x ∈ S ∧ ∀ i, i ≠ k → w i * J x i ≤ w k * J xHat k := Iff.rfl

/-- Inclusion of `fvcFeasibleSet S J w xHat k` into `S`. -/
theorem fvcFeasibleSet_subset (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) (k : ι) :
    fvcFeasibleSet S J w xHat k ⊆ S := fun _ hx ↦ hx.1

/-- Self-feasibility `xHat ∈ fvcFeasibleSet S J w xHat k` under `xHat ∈ S` and equalized weights. -/
theorem mem_fvcFeasibleSet_self {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U}
    (hxHat : xHat ∈ S) (heq : HasEqualWeightedValues J w xHat) (k : ι) :
    xHat ∈ fvcFeasibleSet S J w xHat k := ⟨hxHat, fun i _ ↦ (heq i k).le⟩

/-- Downward heredity of `fvcFeasibleSet` under nonnegative weights and `J x ≤ J xBar`. -/
theorem mem_fvcFeasibleSet_of_le {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {x xBar : U} (hxBar : xBar ∈ fvcFeasibleSet S J w xHat k) (hx : x ∈ S) (hw : ∀ i, 0 ≤ w i)
    (hle : J x ≤ J xBar) : x ∈ fvcFeasibleSet S J w xHat k :=
  ⟨hx, fun i hi ↦ (mul_le_mul_of_nonneg_left (hle i) (hw i)).trans (hxBar.2 i hi)⟩

/-- Positive scalar rescaling (`0 < c`) of `w` leaves `fvcFeasibleSet` invariant. -/
theorem fvcFeasibleSet_smul_pos {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {c : ℝ} (hc : 0 < c) : fvcFeasibleSet S J (c • w) xHat k = fvcFeasibleSet S J w xHat k := by
  ext x
  simp only [mem_fvcFeasibleSet_iff, Pi.smul_apply, smul_eq_mul, mul_assoc,
    mul_le_mul_iff_right₀ hc]

/-- Bi-objective coordinate characterization of `fvcFeasibleSet` at `k = 0` on `Fin 2`. -/
theorem fvcFeasibleSet_fin_two_zero (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ) (xHat : U) :
    fvcFeasibleSet S J w xHat 0 = {x ∈ S | w 1 * J x 1 ≤ w 0 * J xHat 0} := by
  ext x
  simp only [mem_fvcFeasibleSet_iff, Fin.forall_fin_two, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.2 (by decide), fun h ↦ ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ h⟩⟩

@[simp high, grind =]
theorem mem_fvcFeasibleSet_fin_two_zero_iff {S : Set U} {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {xHat x : U} :
    x ∈ fvcFeasibleSet S J w xHat 0 ↔ x ∈ S ∧ w 1 * J x 1 ≤ w 0 * J xHat 0 := by
  rw [fvcFeasibleSet_fin_two_zero, Set.mem_ofPred_eq]

/-- Bi-objective coordinate characterization of `fvcFeasibleSet` at `k = 1` on `Fin 2`. -/
theorem fvcFeasibleSet_fin_two_one (S : Set U) (J : U → Fin 2 → ℝ) (w : Fin 2 → ℝ) (xHat : U) :
    fvcFeasibleSet S J w xHat 1 = {x ∈ S | w 0 * J x 0 ≤ w 1 * J xHat 1} := by
  ext x
  simp only [mem_fvcFeasibleSet_iff, Fin.forall_fin_two, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ h.1 (by decide), fun h ↦ ⟨fun _ ↦ h, fun h1 ↦ (h1 rfl).elim⟩⟩

@[simp high, grind =]
theorem mem_fvcFeasibleSet_fin_two_one_iff {S : Set U} {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {xHat x : U} :
    x ∈ fvcFeasibleSet S J w xHat 1 ↔ x ∈ S ∧ w 0 * J x 0 ≤ w 1 * J xHat 1 := by
  rw [fvcFeasibleSet_fin_two_one, Set.mem_ofPred_eq]

theorem isFvcOptimal_def (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (xHat : U) (k : ι) (xBar : U) :
    IsFvcOptimal S J w xHat k xBar =
      (xBar ∈ fvcFeasibleSet S J w xHat k ∧
        IsMinOn (fun x ↦ w k * J x k) (fvcFeasibleSet S J w xHat k) xBar) := rfl

@[simp, grind =]
theorem isFvcOptimal_iff {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι} {xBar : U} :
    IsFvcOptimal S J w xHat k xBar ↔
      xBar ∈ fvcFeasibleSet S J w xHat k ∧
        IsMinOn (fun x ↦ w k * J x k) (fvcFeasibleSet S J w xHat k) xBar := Iff.rfl

theorem IsFvcOptimal.mem_fvcFeasibleSet {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U}
    {k : ι} {xBar : U} (h : IsFvcOptimal S J w xHat k xBar) :
    xBar ∈ fvcFeasibleSet S J w xHat k := h.1

theorem IsFvcOptimal.mem {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι} {xBar : U}
    (h : IsFvcOptimal S J w xHat k xBar) : xBar ∈ S := h.1.1

theorem IsFvcOptimal.isMinOn {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {xBar : U} (h : IsFvcOptimal S J w xHat k xBar) :
    IsMinOn (fun x ↦ w k * J x k) (fvcFeasibleSet S J w xHat k) xBar := h.2

/-- Optimality predicate for the equal-weighted-value ray subproblem: `xHat` belongs to
`rayFeasibleSet S J w` and minimizes `x ↦ w k * J x k` over that set. -/
def IsRayOptimal {U ι : Type*} (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (k : ι) (xHat : U) :
    Prop :=
  xHat ∈ rayFeasibleSet S J w ∧ IsMinOn (fun x ↦ w k * J x k) (rayFeasibleSet S J w) xHat

theorem isRayOptimal_def (S : Set U) (J : U → ι → ℝ) (w : ι → ℝ) (k : ι) (xHat : U) :
    IsRayOptimal S J w k xHat =
      (xHat ∈ rayFeasibleSet S J w ∧ IsMinOn (fun x ↦ w k * J x k) (rayFeasibleSet S J w) xHat) :=
  rfl

@[simp, grind =]
theorem isRayOptimal_iff {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {k : ι} {xHat : U} :
    IsRayOptimal S J w k xHat ↔
      xHat ∈ rayFeasibleSet S J w ∧ IsMinOn (fun x ↦ w k * J x k) (rayFeasibleSet S J w) xHat :=
  Iff.rfl

theorem IsRayOptimal.mem {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {k : ι} {xHat : U}
    (h : IsRayOptimal S J w k xHat) : xHat ∈ S := h.1.1

theorem IsRayOptimal.hasEqualWeightedValues {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {k : ι}
    {xHat : U} (h : IsRayOptimal S J w k xHat) : HasEqualWeightedValues J w xHat := h.1.2

theorem IsRayOptimal.mem_fvcFeasibleSet_self {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {k : ι}
    {xHat : U} (h : IsRayOptimal S J w k xHat) (j : ι) :
    xHat ∈ fvcFeasibleSet S J w xHat j :=
  Papers.arxiv_2406_13226.mem_fvcFeasibleSet_self h.mem h.hasEqualWeightedValues j

/-- Independence of `IsRayOptimal` from the reference criterion index `k : ι`. -/
theorem isRayOptimal_congr_index {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} (k j : ι) :
    IsRayOptimal S J w k xHat ↔ IsRayOptimal S J w j xHat := by
  simp only [isRayOptimal_iff, isMinOn_iff]
  refine and_congr_right fun hray ↦ forall₂_congr fun x hx ↦ ?_
  rw [hray.2 k j, hx.2 k j]

/-- Under `0 < w k`, `IsFvcOptimal` reduces to minimizing `x ↦ J x k` on `fvcFeasibleSet`. -/
theorem isFvcOptimal_iff_isMinOn_coord {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {xBar : U} (hwk : 0 < w k) :
    IsFvcOptimal S J w xHat k xBar ↔
      xBar ∈ fvcFeasibleSet S J w xHat k ∧
        IsMinOn (fun x ↦ J x k) (fvcFeasibleSet S J w xHat k) xBar := by
  simp only [isFvcOptimal_iff, isMinOn_iff, mul_le_mul_iff_right₀ hwk]

/-- Positive scalar rescaling (`0 < c`) of `w` preserves `IsFvcOptimal`. -/
theorem isFvcOptimal_smul_pos_iff {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {xBar : U} {c : ℝ} (hc : 0 < c) :
    IsFvcOptimal S J (c • w) xHat k xBar ↔ IsFvcOptimal S J w xHat k xBar := by
  simp only [isFvcOptimal_iff, fvcFeasibleSet_smul_pos hc, isMinOn_iff, Pi.smul_apply,
    smul_eq_mul, mul_assoc, mul_le_mul_iff_right₀ hc]

/-- **Exact $\varepsilon$-constraint feasible-set identity** under `∀ i, 0 < w i` and
`HasEqualWeightedValues J w xHat`. -/
theorem fvcFeasibleSet_eq_epsilonConstraintSet {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U}
    (hw : ∀ i, 0 < w i) (heq : HasEqualWeightedValues J w xHat) (k : ι) :
    fvcFeasibleSet S J w xHat k = Multiobjective.epsilonConstraintSet S J k (J xHat) := by
  ext x
  simp only [mem_fvcFeasibleSet_iff, Multiobjective.mem_epsilonConstraintSet_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ by
    rw [← heq i k, mul_le_mul_iff_right₀ (hw i)]

/-- **Exact $\varepsilon$-constraint optimality equivalence** under `∀ i, 0 < w i` and
`HasEqualWeightedValues J w xHat`. -/
theorem isFvcOptimal_iff_epsilonConstraint {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U}
    (hw : ∀ i, 0 < w i) (heq : HasEqualWeightedValues J w xHat) {k : ι} {xBar : U} :
    IsFvcOptimal S J w xHat k xBar ↔
      xBar ∈ Multiobjective.epsilonConstraintSet S J k (J xHat) ∧
        IsMinOn (fun x ↦ J x k) (Multiobjective.epsilonConstraintSet S J k (J xHat)) xBar := by
  rw [isFvcOptimal_iff_isMinOn_coord (hw k), fvcFeasibleSet_eq_epsilonConstraintSet hw heq k]

end FvcSubproblem

/-! ### Pareto efficiency, tie-breaking, and completeness for FVC -/

section FvcEfficiencyAndCompleteness

variable {U ι : Type*}

/-- **Unconditional weak Pareto efficiency**: for any `∀ i, 0 < w i`, every optimal solution of
the `k`-th feasible-value-constraint subproblem is weakly Pareto efficient on `S`. -/
theorem IsFvcOptimal.isWeaklyEfficient {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U} {k : ι}
    {xBar : U} (h : IsFvcOptimal S J w xHat k xBar) (hw : ∀ i, 0 < w i) :
    Multiobjective.IsWeaklyEfficient S J xBar := by
  refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨h.mem, fun x hx hdom ↦ ?_⟩
  have hlt := Multiobjective.stronglyDominates_iff.mp hdom
  have hx_feas :=
    mem_fvcFeasibleSet_of_le h.mem_fvcFeasibleSet hx (fun i ↦ (hw i).le) fun i ↦ (hlt i).le
  exact not_lt_of_ge (h.isMinOn hx_feas) (mul_lt_mul_of_pos_left (hlt k) (hw k))

/-- **Common-solution strict Pareto efficiency**: on `[Nonempty ι]`, if `∀ i, 0 < w i` and `xBar`
solves `IsFvcOptimal S J w xHat k xBar` for every `k : ι`, then `xBar` is strictly Pareto efficient
on `S` without convexity or subproblem uniqueness. -/
theorem isEfficient_of_forall_isFvcOptimal [Nonempty ι] {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ}
    {xHat xBar : U} (hw : ∀ i, 0 < w i) (hOpt : ∀ k, IsFvcOptimal S J w xHat k xBar) :
    Multiobjective.IsEfficient S J xBar := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  refine Multiobjective.isEfficient_iff.mpr ⟨(hOpt k₀).mem, fun x hx hlt ↦ ?_⟩
  obtain ⟨hle, k, hxk⟩ := Pi.lt_def.mp hlt
  have hx_feas := mem_fvcFeasibleSet_of_le (hOpt k).mem_fvcFeasibleSet hx (fun i ↦ (hw i).le) hle
  exact not_lt_of_ge ((hOpt k).isMinOn hx_feas) (mul_lt_mul_of_pos_left hxk (hw k))

/-- Under `xHat ∈ S`, `∀ i, 0 < w i`, and `HasEqualWeightedValues J w xHat`, any common solution
`xBar` of all FVC subproblems satisfies `J xBar ≤ J xHat`. -/
theorem le_of_forall_isFvcOptimal {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat xBar : U}
    (hxHat : xHat ∈ S) (hw : ∀ i, 0 < w i) (heq : HasEqualWeightedValues J w xHat)
    (hOpt : ∀ k, IsFvcOptimal S J w xHat k xBar) : J xBar ≤ J xHat := fun k ↦
  le_of_mul_le_mul_left ((hOpt k).isMinOn (mem_fvcFeasibleSet_self hxHat heq k)) (hw k)

/-- Bi-objective strict Pareto efficiency when subproblem solutions share equal objective values
`J xBar₁ = J xBar₂`. -/
theorem isEfficient_of_fvcOptimal_fin_two_obj_eq {S : Set U} {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {xHat xBar₁ xBar₂ : U} (hw : ∀ i, 0 < w i) (hOpt₀ : IsFvcOptimal S J w xHat 0 xBar₁)
    (hOpt₁ : IsFvcOptimal S J w xHat 1 xBar₂) (hJ : J xBar₁ = J xBar₂) :
    Multiobjective.IsEfficient S J xBar₁ ∧ Multiobjective.IsEfficient S J xBar₂ := by
  have hOpt₁_left : IsFvcOptimal S J w xHat 1 xBar₁ :=
    ⟨⟨hOpt₀.mem, fun i hi ↦ hJ ▸ hOpt₁.mem_fvcFeasibleSet.2 i hi⟩,
      isMinOn_iff.mpr fun _ hx ↦ hJ ▸ hOpt₁.isMinOn hx⟩
  have hOpt₀_right : IsFvcOptimal S J w xHat 0 xBar₂ :=
    ⟨⟨hOpt₁.mem, fun i hi ↦ hJ.symm ▸ hOpt₀.mem_fvcFeasibleSet.2 i hi⟩,
      isMinOn_iff.mpr fun _ hx ↦ hJ.symm ▸ hOpt₀.isMinOn hx⟩
  refine ⟨isEfficient_of_forall_isFvcOptimal (xHat := xHat) hw fun k ↦ ?_,
    isEfficient_of_forall_isFvcOptimal (xHat := xHat) hw fun k ↦ ?_⟩
  · fin_cases k
    · exact hOpt₀
    · exact hOpt₁_left
  · fin_cases k
    · exact hOpt₀_right
    · exact hOpt₁

/-- Bi-objective common-solution strict Pareto efficiency when `xBar₁ = xBar₂` solves both
subproblems `k = 0` and `k = 1` with `∀ i, 0 < w i`. -/
theorem isEfficient_of_fvcOptimal_fin_two {S : Set U} {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {xHat xBar₁ xBar₂ : U} (hw : ∀ i, 0 < w i) (hOpt₀ : IsFvcOptimal S J w xHat 0 xBar₁)
    (hOpt₁ : IsFvcOptimal S J w xHat 1 xBar₂) (heq : xBar₁ = xBar₂) :
    Multiobjective.IsEfficient S J xBar₁ :=
  (isEfficient_of_fvcOptimal_fin_two_obj_eq hw hOpt₀ hOpt₁ (congrArg J heq)).1

/-- **Objective-uniqueness strict Pareto efficiency** for `IsFvcOptimal`. -/
theorem isEfficient_of_isFvcOptimal_unique_obj {S : Set U} {J : U → ι → ℝ} {w : ι → ℝ} {xHat : U}
    {k : ι} {xBar : U} (hw : ∀ i, 0 < w i) (hOpt : IsFvcOptimal S J w xHat k xBar)
    (hUniq : ∀ x ∈ fvcFeasibleSet S J w xHat k, w k * J x k = w k * J xBar k → J x = J xBar) :
    Multiobjective.IsEfficient S J xBar := by
  refine Multiobjective.isEfficient_iff.mpr ⟨hOpt.mem, fun x hx hlt ↦ ?_⟩
  have hx_feas := mem_fvcFeasibleSet_of_le hOpt.mem_fvcFeasibleSet hx (fun i ↦ (hw i).le) hlt.le
  have hval := le_antisymm (mul_le_mul_of_nonneg_left (hlt.le k) (hw k).le) (hOpt.isMinOn hx_feas)
  exact lt_irrefl (J xBar) (hUniq x hx_feas hval ▸ hlt)

/-- **Additive tie-breaking strict Pareto efficiency** for `IsFvcOptimal` on `[Fintype ι]`. -/
theorem isEfficient_of_isFvcOptimal_and_sum_le [Fintype ι] {S : Set U} {J : U → ι → ℝ}
    {w : ι → ℝ} {xHat : U} {k : ι} {xBar : U} (hw : ∀ i, 0 < w i)
    (hOpt : IsFvcOptimal S J w xHat k xBar)
    (hsum : ∀ x ∈ fvcFeasibleSet S J w xHat k,
      w k * J x k = w k * J xBar k → ∑ i, J xBar i ≤ ∑ i, J x i) :
    Multiobjective.IsEfficient S J xBar := by
  refine Multiobjective.isEfficient_iff.mpr ⟨hOpt.mem, fun x hx hlt ↦ ?_⟩
  have hx_feas := mem_fvcFeasibleSet_of_le hOpt.mem_fvcFeasibleSet hx (fun i ↦ (hw i).le) hlt.le
  obtain ⟨hle, i₀, hi₀⟩ := Pi.lt_def.mp hlt
  have hval := le_antisymm (mul_le_mul_of_nonneg_left (hle k) (hw k).le) (hOpt.isMinOn hx_feas)
  exact not_lt_of_ge (hsum x hx_feas hval)
    (Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)

/-- Weak Pareto efficiency of any point solving at least one FVC subproblem over `posSimplexSet`. -/
theorem isWeaklyEfficient_of_exists_posSimplexSet_isFvcOptimal [Fintype ι] {S : Set U}
    {J : U → ι → ℝ} {xStar : U}
    (h : ∃ xHat, ∃ w ∈ Multiobjective.posSimplexSet ι, ∃ k, IsFvcOptimal S J w xHat k xStar) :
    Multiobjective.IsWeaklyEfficient S J xStar := by
  obtain ⟨_, w, hw, _, hOpt⟩ := h
  exact hOpt.isWeaklyEfficient (Multiobjective.mem_posSimplexSet_iff.mp hw).1

/-- **Non-convex completeness of FVC scalarization**: on `[Fintype ι] [Nonempty ι]` when
`∀ i, 0 < J xStar i`, `xStar` is strictly Pareto efficient on `S` iff `xStar ∈ S` and there exist
`xHat ∈ S` and `w ∈ Multiobjective.posSimplexSet ι` equalizing `J` at `xHat` such that `xStar`
solves every subproblem `k : ι`. -/
theorem isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal [Fintype ι] [Nonempty ι]
    {S : Set U} {J : U → ι → ℝ} {xStar : U} (hpos : ∀ i, 0 < J xStar i) :
    Multiobjective.IsEfficient S J xStar ↔
      xStar ∈ S ∧ ∃ xHat ∈ S, ∃ w ∈ Multiobjective.posSimplexSet ι,
        HasEqualWeightedValues J w xHat ∧ ∀ k, IsFvcOptimal S J w xHat k xStar := by
  refine ⟨fun hEff ↦ ?_, fun ⟨_, _, _, w, hw, _, hOpt⟩ ↦
    isEfficient_of_forall_isFvcOptimal (Multiobjective.mem_posSimplexSet_iff.mp hw).1 hOpt⟩
  obtain ⟨hw_mem, heq⟩ :=
    reciprocalSimplexWeight_mem_posSimplexSet_and_hasEqualWeightedValues hpos
  have hw_pos := (Multiobjective.mem_posSimplexSet_iff.mp hw_mem).1
  refine ⟨hEff.mem, xStar, hEff.mem, Multiobjective.reciprocalSimplexWeight (J xStar), hw_mem,
    heq, fun k ↦ (isFvcOptimal_iff_epsilonConstraint hw_pos heq).mpr
      ⟨Multiobjective.mem_epsilonConstraintSet_self J k hEff.mem,
        Multiobjective.isMinOn_epsilonConstraintSet_self_of_isEfficient hEff k⟩⟩

/-- **Utopia-shifted non-convex completeness of FVC scalarization** under `∀ i, z₀ i < J xStar i`.
-/
theorem isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal_shiftedObj [Fintype ι]
    [Nonempty ι] {S : Set U} {z₀ : ι → ℝ} {J : U → ι → ℝ} {xStar : U}
    (hz₀ : ∀ i, z₀ i < J xStar i) :
    Multiobjective.IsEfficient S J xStar ↔
      xStar ∈ S ∧ ∃ xHat ∈ S, ∃ w ∈ Multiobjective.posSimplexSet ι,
        HasEqualWeightedValues (Multiobjective.shiftedObj z₀ J) w xHat ∧
        ∀ k, IsFvcOptimal S (Multiobjective.shiftedObj z₀ J) w xHat k xStar := by
  rw [← Multiobjective.isEfficient_shiftedObj_iff (z₀ := z₀)]
  exact isEfficient_iff_exists_posSimplexSet_forall_isFvcOptimal fun i ↦ sub_pos.mpr (hz₀ i)

/-- **Sharpness of strict vs weak completeness for FVC**: on `{![2, 2], ![1, 2], ![2, 1]}`,
`![2, 2]` is strictly positive and weakly Pareto efficient, yet solves no FVC subproblem for any
`w > 0`, `xHat`, and `k : Fin 2`. -/
theorem exists_isWeaklyEfficient_not_isFvcOptimal :
    ∃ (S : Set (Fin 2 → ℝ)) (xStar : Fin 2 → ℝ),
      (∀ i, 0 < xStar i) ∧ Multiobjective.IsWeaklyEfficient S id xStar ∧
      ∀ (w xHat : Fin 2 → ℝ), (∀ i, 0 < w i) → ∀ k : Fin 2, ¬ IsFvcOptimal S id w xHat k xStar := by
  let S : Set (Fin 2 → ℝ) := {![2, 2], ![1, 2], ![2, 1]}
  refine ⟨S, ![2, 2], fun i ↦ by fin_cases i <;> norm_num, ?_, fun w xHat hw k hOpt ↦ ?_⟩
  · refine Multiobjective.isWeaklyEfficient_iff.mpr ⟨by simp [S], fun x hx hdom ↦ ?_⟩
    have hlt := Multiobjective.stronglyDominates_iff.mp hdom
    rcases hx with rfl | rfl | rfl
    · exact lt_irrefl _ (hlt 0)
    · exact lt_irrefl _ (hlt 1)
    · exact lt_irrefl _ (hlt 0)
  · fin_cases k
    · change IsFvcOptimal S id w xHat 0 ![2, 2] at hOpt
      have hfeas : (![1, 2] : Fin 2 → ℝ) ∈ fvcFeasibleSet S id w xHat 0 :=
        mem_fvcFeasibleSet_fin_two_zero_iff.mpr
          ⟨by simp [S], (mem_fvcFeasibleSet_fin_two_zero_iff.mp hOpt.mem_fvcFeasibleSet).2⟩
      have hmin : w 0 * 2 ≤ w 0 * 1 := by simpa using isMinOn_iff.mp hOpt.isMinOn _ hfeas
      linarith [hw 0]
    · change IsFvcOptimal S id w xHat 1 ![2, 2] at hOpt
      have hfeas : (![2, 1] : Fin 2 → ℝ) ∈ fvcFeasibleSet S id w xHat 1 :=
        mem_fvcFeasibleSet_fin_two_one_iff.mpr
          ⟨by simp [S], (mem_fvcFeasibleSet_fin_two_one_iff.mp hOpt.mem_fvcFeasibleSet).2⟩
      have hmin : w 1 * 2 ≤ w 1 * 1 := by simpa using isMinOn_iff.mp hOpt.isMinOn _ hfeas
      linarith [hw 1]

/-- **Sharpness of ray optimality vs weak Pareto efficiency**: on
`S = {![2, 2], ![1, 0]} ⊆ Fin 2 → ℝ` with `w = ![1 / 2, 1 / 2]`, `![2, 2]` solves the
equal-weighted-value ray subproblem `IsRayOptimal S id w k ![2, 2]`, yet is strictly dominated by
`![1, 0]` and therefore not weakly Pareto efficient on `S`. -/
theorem exists_isRayOptimal_not_isWeaklyEfficient :
    let S : Set (Fin 2 → ℝ) := {![2, 2], ![1, 0]}
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    w ∈ Multiobjective.posSimplexSet (Fin 2) ∧
      (∀ k : Fin 2, IsRayOptimal S id w k ![2, 2]) ∧
      ¬ Multiobjective.IsWeaklyEfficient S id ![2, 2] := by
  dsimp only
  have hray22 : (![2, 2] : Fin 2 → ℝ) ∈ rayFeasibleSet ({![2, 2], ![1, 0]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] :=
    ⟨by simp, by rw [hasEqualWeightedValues_fin_two]; norm_num⟩
  have hOpt0 : IsRayOptimal ({![2, 2], ![1, 0]} : Set (Fin 2 → ℝ)) id ![1 / 2, 1 / 2] 0
      ![2, 2] := by
    refine ⟨hray22, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    rcases hx.1 with rfl | rfl
    · exact le_rfl
    · have heq := hx.2 0 1
      norm_num at heq
  refine ⟨Multiobjective.half_half_mem_posSimplexSet,
    fun k ↦ (isRayOptimal_congr_index 0 k).mp hOpt0, fun hW ↦ ?_⟩
  refine (Multiobjective.isWeaklyEfficient_iff.mp hW).2 (![1, 0]) (by simp) ?_
  exact Multiobjective.stronglyDominates_iff.mpr fun i ↦ by fin_cases i <;> norm_num

end FvcEfficiencyAndCompleteness

/-! ### Pairwise non-dominance filter and sharpness benchmarks -/

section PairwiseFilter

/-- Pairwise Pareto non-dominance: `y` does not strictly Pareto-dominate `x` under `J`. -/
def IsPairNonDominated {U ι : Type*} (J : U → ι → ℝ) (x y : U) : Prop :=
  ¬ (J y ≤ J x ∧ J y ≠ J x)

/-- Left retention predicate for pairwise filtering of distinct candidates `(x₁, x₂)`. -/
def alg1RetainsLeft {U ι : Type*} (J : U → ι → ℝ) (x₁ x₂ : U) : Prop :=
  x₁ ≠ x₂ ∧ IsPairNonDominated J x₁ x₂

/-- Right retention predicate for pairwise filtering of distinct candidates `(x₁, x₂)`. -/
def alg1RetainsRight {U ι : Type*} (J : U → ι → ℝ) (x₁ x₂ : U) : Prop :=
  x₁ ≠ x₂ ∧ IsPairNonDominated J x₂ x₁

variable {U ι : Type*}

theorem isPairNonDominated_def (J : U → ι → ℝ) (x y : U) :
    IsPairNonDominated J x y = ¬ (J y ≤ J x ∧ J y ≠ J x) := rfl

@[simp, grind =]
theorem isPairNonDominated_iff {J : U → ι → ℝ} {x y : U} :
    IsPairNonDominated J x y ↔ ¬ (J y ≤ J x ∧ J y ≠ J x) := Iff.rfl

theorem isPairNonDominated_iff_not_lt {J : U → ι → ℝ} {x y : U} :
    IsPairNonDominated J x y ↔ ¬ J y < J x := by
  rw [isPairNonDominated_iff, lt_iff_le_and_ne]

theorem isPairNonDominated_self (J : U → ι → ℝ) (x : U) : IsPairNonDominated J x x := by
  simp only [isPairNonDominated_iff, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

theorem isEfficient_iff_forall_isPairNonDominated {S : Set U} {J : U → ι → ℝ} {x : U} :
    Multiobjective.IsEfficient S J x ↔ x ∈ S ∧ ∀ y ∈ S, IsPairNonDominated J x y := by
  simp only [Multiobjective.isEfficient_iff, isPairNonDominated_iff_not_lt]

theorem alg1RetainsLeft_def (J : U → ι → ℝ) (x₁ x₂ : U) :
    alg1RetainsLeft J x₁ x₂ = (x₁ ≠ x₂ ∧ IsPairNonDominated J x₁ x₂) := rfl

@[simp, grind =]
theorem alg1RetainsLeft_iff {J : U → ι → ℝ} {x₁ x₂ : U} :
    alg1RetainsLeft J x₁ x₂ ↔ x₁ ≠ x₂ ∧ IsPairNonDominated J x₁ x₂ := Iff.rfl

theorem alg1RetainsRight_def (J : U → ι → ℝ) (x₁ x₂ : U) :
    alg1RetainsRight J x₁ x₂ = (x₁ ≠ x₂ ∧ IsPairNonDominated J x₂ x₁) := rfl

@[simp, grind =]
theorem alg1RetainsRight_iff {J : U → ι → ℝ} {x₁ x₂ : U} :
    alg1RetainsRight J x₁ x₂ ↔ x₁ ≠ x₂ ∧ IsPairNonDominated J x₂ x₁ := Iff.rfl

/-- Whenever `x₁ ≠ x₂`, pairwise non-dominance filtering retains at least one of `x₁` and `x₂`. -/
theorem alg1RetainsLeft_or_alg1RetainsRight (J : U → ι → ℝ) {x₁ x₂ : U} (hne : x₁ ≠ x₂) :
    alg1RetainsLeft J x₁ x₂ ∨ alg1RetainsRight J x₁ x₂ := by
  by_cases hleft : IsPairNonDominated J x₁ x₂
  · exact Or.inl ⟨hne, hleft⟩
  · rw [isPairNonDominated_iff_not_lt, not_not] at hleft
    exact Or.inr ⟨hne, isPairNonDominated_iff_not_lt.mpr (lt_asymm hleft)⟩

/-- **Weak Pareto efficiency of retained FVC candidates**: if `x₁` solves subproblem `0` and `x₂`
solves subproblem `1` with `∀ i, 0 < w i`, every retained point is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_alg1Retained {S : Set U} {J : U → Fin 2 → ℝ} {w : Fin 2 → ℝ}
    {xHat x₁ x₂ z : U} (hw : ∀ i, 0 < w i) (hOpt₀ : IsFvcOptimal S J w xHat 0 x₁)
    (hOpt₁ : IsFvcOptimal S J w xHat 1 x₂)
    (hret : (z = x₁ ∧ alg1RetainsLeft J x₁ x₂) ∨ (z = x₂ ∧ alg1RetainsRight J x₁ x₂)) :
    Multiobjective.IsWeaklyEfficient S J z := by
  rcases hret with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hOpt₀.isWeaklyEfficient hw
  · exact hOpt₁.isWeaklyEfficient hw

/-- **Three-point sharpness benchmark for pairwise FVC filtering**: on
`S = {![1, 3], ![2, 1], ![1, 2]} ⊆ Fin 2 → ℝ` with `xHat = ![3, 3]` and `w = ![1 / 2, 1 / 2]`,
`![1, 3]` and `![2, 1]` solve subproblems `0` and `1` with `alg1RetainsLeft` and
`alg1RetainsRight`, yet `![1, 3]` is strictly dominated in `S` by `![1, 2]`. -/
theorem alg1RetainsLeft_sharpness_three_points :
    let S : Set (Fin 2 → ℝ) := {![1, 3], ![2, 1], ![1, 2]}
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    w ∈ Multiobjective.posSimplexSet (Fin 2) ∧ HasEqualWeightedValues id w ![3, 3] ∧
      IsFvcOptimal S id w ![3, 3] 0 ![1, 3] ∧ IsFvcOptimal S id w ![3, 3] 1 ![2, 1] ∧
      alg1RetainsLeft id (![1, 3] : Fin 2 → ℝ) ![2, 1] ∧
      alg1RetainsRight id (![1, 3] : Fin 2 → ℝ) ![2, 1] ∧
      Multiobjective.IsWeaklyEfficient S id ![1, 3] ∧
      ¬ Multiobjective.IsEfficient S id ![1, 3] := by
  dsimp only
  have hw := Multiobjective.half_half_mem_posSimplexSet
  have heq : HasEqualWeightedValues id (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![3, 3] := by
    rw [hasEqualWeightedValues_fin_two]; norm_num
  have hOpt₀ : IsFvcOptimal ({![1, 3], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] ![3, 3] 0 ![1, 3] :=
    ⟨by rw [mem_fvcFeasibleSet_fin_two_zero_iff]; exact ⟨by simp, by norm_num⟩,
      isMinOn_iff.mpr fun x hx ↦ by rcases hx.1 with rfl | rfl | rfl <;> norm_num⟩
  have hOpt₁ : IsFvcOptimal ({![1, 3], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] ![3, 3] 1 ![2, 1] :=
    ⟨by rw [mem_fvcFeasibleSet_fin_two_one_iff]; exact ⟨by simp, by norm_num⟩,
      isMinOn_iff.mpr fun x hx ↦ by rcases hx.1 with rfl | rfl | rfl <;> norm_num⟩
  have hne : (![1, 3] : Fin 2 → ℝ) ≠ ![2, 1] := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  refine ⟨hw, heq, hOpt₀, hOpt₁,
    ⟨hne, isPairNonDominated_iff.mpr fun ⟨hle, _⟩ ↦ by have h0 := hle 0; norm_num at h0⟩,
    ⟨hne, isPairNonDominated_iff.mpr fun ⟨hle, _⟩ ↦ by have h1 := hle 1; norm_num at h1⟩,
    hOpt₀.isWeaklyEfficient (Multiobjective.mem_posSimplexSet_iff.mp hw).1, fun hEff ↦ ?_⟩
  refine hEff.not_lt (u := ![1, 2]) (by simp) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, by norm_num⟩)
  fin_cases i <;> norm_num

/-- **Feasible-anchor sharpness benchmark (`xHat ∈ S`)**: on
`S = {![3, 3], ![1, 3], ![2, 1], ![1, 2]} ⊆ Fin 2 → ℝ`, `![3, 3] ∈ S` is the unique point of `S`
on the equal-weighted-value ray at `![1 / 2, 1 / 2]`, yet retained solution `![1, 3]` is strictly
dominated by `![1, 2] ∈ S`. -/
theorem alg1RetainsLeft_sharpness_mem_feasible :
    let S : Set (Fin 2 → ℝ) := {![3, 3], ![1, 3], ![2, 1], ![1, 2]}
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (![3, 3] : Fin 2 → ℝ) ∈ S ∧ (∀ x ∈ S, ∀ i, 0 < x i) ∧
      w ∈ Multiobjective.posSimplexSet (Fin 2) ∧ HasEqualWeightedValues id w ![3, 3] ∧
      (∀ x ∈ S, HasEqualWeightedValues id w x → x = ![3, 3]) ∧
      IsFvcOptimal S id w ![3, 3] 0 ![1, 3] ∧ IsFvcOptimal S id w ![3, 3] 1 ![2, 1] ∧
      alg1RetainsLeft id (![1, 3] : Fin 2 → ℝ) ![2, 1] ∧
      ¬ Multiobjective.IsEfficient S id ![1, 3] := by
  dsimp only
  have hposS : ∀ x ∈ ({![3, 3], ![1, 3], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)), ∀ i, 0 < x i := by
    rintro x (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> norm_num
  have hray_uniq : ∀ x ∈ ({![3, 3], ![1, 3], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)),
      HasEqualWeightedValues id (![1 / 2, 1 / 2] : Fin 2 → ℝ) x → x = ![3, 3] := by
    rintro x (rfl | rfl | rfl | rfl) hx
    · rfl
    · rw [hasEqualWeightedValues_fin_two] at hx; norm_num at hx
    · rw [hasEqualWeightedValues_fin_two] at hx; norm_num at hx
    · rw [hasEqualWeightedValues_fin_two] at hx; norm_num at hx
  have h3 := alg1RetainsLeft_sharpness_three_points
  refine ⟨by simp, hposS, h3.1, h3.2.1, hray_uniq,
    ⟨by rw [mem_fvcFeasibleSet_fin_two_zero_iff]; exact ⟨by simp, by norm_num⟩,
      isMinOn_iff.mpr fun x hx ↦ by rcases hx.1 with rfl | rfl | rfl | rfl <;> norm_num⟩,
    ⟨by rw [mem_fvcFeasibleSet_fin_two_one_iff]; exact ⟨by simp, by norm_num⟩,
      isMinOn_iff.mpr fun x hx ↦ by rcases hx.1 with rfl | rfl | rfl | rfl <;> norm_num⟩,
    h3.2.2.2.2.1, fun hEff ↦ ?_⟩
  refine hEff.not_lt (u := ![1, 2]) (by simp) (Pi.lt_def.mpr ⟨fun i ↦ ?_, 1, by norm_num⟩)
  fin_cases i <;> norm_num

/-- **Equal-weighted-value ray optimality on the feasible-anchor benchmark**: on
`S = {![3, 3], ![1, 3], ![2, 1], ![1, 2]} ⊆ Fin 2 → ℝ` with `w = ![1 / 2, 1 / 2]`, the
equal-weighted ray feasible set is `{![3, 3]}` and `![3, 3]` solves `IsRayOptimal S id w k` for
every `k : Fin 2`. -/
theorem isRayOptimal_sharpness_mem_feasible :
    let S : Set (Fin 2 → ℝ) := {![3, 3], ![1, 3], ![2, 1], ![1, 2]}
    let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    rayFeasibleSet S id w = {![3, 3]} ∧ ∀ k : Fin 2, IsRayOptimal S id w k ![3, 3] := by
  dsimp only
  have h3 := alg1RetainsLeft_sharpness_mem_feasible
  have hset : rayFeasibleSet ({![3, 3], ![1, 3], ![2, 1], ![1, 2]} : Set (Fin 2 → ℝ)) id
      ![1 / 2, 1 / 2] = {![3, 3]} := by
    ext x
    simp only [mem_rayFeasibleSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hxS, hxeq⟩ ↦ h3.2.2.2.2.1 x hxS hxeq, by rintro rfl; exact ⟨h3.1, h3.2.2.2.1⟩⟩
  refine ⟨hset, fun k ↦ ⟨hset ▸ Set.mem_singleton _, isMinOn_iff.mpr fun x hx ↦ ?_⟩⟩
  rw [hset, Set.mem_singleton_iff] at hx
  subst hx
  exact le_rfl

end PairwiseFilter

end Papers.arxiv_2406_13226
