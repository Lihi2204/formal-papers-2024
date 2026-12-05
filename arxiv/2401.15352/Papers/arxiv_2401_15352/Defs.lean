module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swagato Sanyal, "Randomized query
   composition and product distributions", arXiv:2401.15352, https://arxiv.org/abs/2401.15352.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Computability.DecisionTree.Leaves
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Computability.QueryComplexity.Yao
public import CslibFrontier.Computability.QueryComplexity.YaoExpected
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Agreement
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Randomized Query Composition and Product Distributions

This module defines the core mathematical objects of Swagato Sanyal, *Randomized query composition
and product distributions* (`arXiv:2401.15352`, Section 2):

* Product distributions on Boolean cubes (`ProductDist`) and conditioning on subcubes.
* Subcubes (`IsSubcube`, `def:subcube`) and leaf subcubes of decision trees.
* Sensitivity, product-distribution variance, and product-distribution influence
  (Section 2.2, Equation `eq:inf_avg_s`).
* Product distributional query complexity `D^prod_ε(g)` and zero-error expected product
  distributional complexity, together with Yao's minimax theorem (`minimax_theorem`,
  `exists_hardest_distribution`, `fact:minimax`).
* Randomized query complexity for product distributions `R^prod_ε(g)` (Section 2.3).
* Bounded-error and expected sabotage complexity `RS_ε(g)` and `RS_E(g)` (Section 2.4 & Section 5).
* Relation query complexity and function/relation block composition `f ∘ g^n`.
-/

public section

open scoped NNReal BigOperators
open Cslib Convexity Finset

namespace Papers.arxiv_2401_15352

/-! ### Product distributions on Boolean cubes -/

/-- A product distribution over `ι → Bool`, where coordinate `i` independently takes value `true`
with probability `prob i ∈ [0, 1]` and `false` with probability `1 - prob i`. -/
@[ext]
structure ProductDist (ι : Type*) where
  /-- Marginal probability that coordinate `i` equals `true`. -/
  prob : ι → ℝ
  /-- Marginal probabilities are nonnegative. -/
  prob_nonneg : ∀ i, 0 ≤ prob i
  /-- Marginal probabilities are at most `1`. -/
  prob_le_one : ∀ i, prob i ≤ 1

namespace ProductDist

variable {ι : Type*}

/-- The uniform product distribution on `ι → Bool` with marginal `1 / 2` on every coordinate. -/
@[expose] noncomputable def uniform (ι : Type*) : ProductDist ι where
  prob := fun _ ↦ 1 / 2
  prob_nonneg := fun _ ↦ by norm_num
  prob_le_one := fun _ ↦ by norm_num

noncomputable instance : Inhabited (ProductDist ι) := ⟨uniform ι⟩

/-- The probability factor contributed by a single coordinate `i` with bit value `b`. -/
@[expose] def coordWeight (p : ProductDist ι) (i : ι) (b : Bool) : ℝ :=
  if b then p.prob i else 1 - p.prob i

/-- Coordinate weight at `true` equals the marginal probability `p.prob i`. -/
theorem coordWeight_true (p : ProductDist ι) (i : ι) : p.coordWeight i true = p.prob i := rfl

/-- Coordinate weight at `false` equals `1 - p.prob i`. -/
theorem coordWeight_false (p : ProductDist ι) (i : ι) : p.coordWeight i false = 1 - p.prob i := rfl

/-- Every coordinate weight of `ProductDist.uniform ι` equals `1 / 2`. -/
theorem coordWeight_uniform (i : ι) (b : Bool) : (uniform ι).coordWeight i b = 1 / 2 := by
  cases b <;> norm_num [coordWeight, uniform]

theorem coordWeight_nonneg (p : ProductDist ι) (i : ι) (b : Bool) : 0 ≤ p.coordWeight i b := by
  cases b
  · simp [coordWeight, sub_nonneg.mpr (p.prob_le_one i)]
  · simp [coordWeight, p.prob_nonneg i]

theorem coordWeight_le_one (p : ProductDist ι) (i : ι) (b : Bool) : p.coordWeight i b ≤ 1 := by
  cases b
  · simp only [coordWeight, Bool.false_eq_true, ↓reduceIte]
    linarith [p.prob_nonneg i]
  · simp [coordWeight, p.prob_le_one i]

theorem coordWeight_false_add_true (p : ProductDist ι) (i : ι) :
    p.coordWeight i false + p.coordWeight i true = 1 := by
  simp [coordWeight]

/-- The probability mass `∏ i, (x i * p i + (1 - x i) * (1 - p i))` of an input `x` under `p`. -/
@[expose] def weight [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : ℝ :=
  ∏ i, p.coordWeight i (x i)

/-- Product formula for `ProductDist.weight`. -/
theorem weight_eq_prod [Fintype ι] (p : ProductDist ι) (x : ι → Bool) :
    p.weight x = ∏ i, p.coordWeight i (x i) := rfl

/-- Every input has weight `(1 / 2) ^ Fintype.card ι` under `ProductDist.uniform ι`. -/
theorem weight_uniform [Fintype ι] (x : ι → Bool) :
    (uniform ι).weight x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  simp [weight, coordWeight_uniform]

theorem weight_nonneg [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : 0 ≤ p.weight x :=
  Finset.prod_nonneg fun i _ ↦ p.coordWeight_nonneg i (x i)

private theorem prod_le_one_of_mem_Icc {α : Type*} (s : Finset α) (f : α → ℝ)
    (h0 : ∀ a ∈ s, 0 ≤ f a) (h1 : ∀ a ∈ s, f a ≤ 1) : ∏ a ∈ s, f a ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ b ∈ s, f b :=
      Finset.prod_nonneg fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb)
    have hs1 : ∏ b ∈ s, f b ≤ 1 :=
      ih (fun b hb ↦ h0 b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ h1 b (Finset.mem_insert_of_mem hb))
    nlinarith

theorem weight_le_one [Fintype ι] (p : ProductDist ι) (x : ι → Bool) : p.weight x ≤ 1 :=
  prod_le_one_of_mem_Icc Finset.univ _
    (fun i _ ↦ p.coordWeight_nonneg i (x i))
    (fun i _ ↦ p.coordWeight_le_one i (x i))

/-- The product distribution weights sum to `1` over all inputs. -/
theorem sum_weight [Fintype ι] [DecidableEq ι] (p : ProductDist ι) :
    ∑ x : ι → Bool, p.weight x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i b ↦ p.coordWeight i b)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, add_comm]
  exact p.coordWeight_false_add_true i

/-- View a product distribution as a point of `Convexity.StdSimplex ℝ (ι → Bool)`. -/
@[expose] noncomputable def toStdSimplex [Fintype ι] [DecidableEq ι] (p : ProductDist ι) :
    StdSimplex ℝ (ι → Bool) where
  weights := Finsupp.equivFunOnFinite.symm p.weight
  nonneg x := p.weight_nonneg x
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact p.sum_weight

@[simp] theorem weights_toStdSimplex [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (x : ι → Bool) :
    p.toStdSimplex.weights x = p.weight x :=
  rfl

/-- Expectation of a real-valued function under the product distribution `p`. -/
@[expose] def expect [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, p.weight x * f x

/-- Finite-sum expansion of `ProductDist.expect`. -/
theorem expect_eq_sum [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    p.expect f = ∑ x, p.weight x * f x := rfl

/-- Probability of a decidable event under the product distribution `p`. -/
@[expose] def probEvent [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : ℝ :=
  ∑ x, if P x then p.weight x else 0

/-- Finite-sum expansion of `ProductDist.probEvent`. -/
theorem probEvent_eq_sum [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    p.probEvent P = ∑ x, if P x then p.weight x else 0 := rfl

theorem expect_const [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (c : ℝ) :
    p.expect (fun _ ↦ c) = c := by
  rw [expect, ← Finset.sum_mul, p.sum_weight, one_mul]

theorem expect_add [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f g : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ f x + g x) = p.expect f + p.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f g : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ f x - g x) = p.expect f - p.expect g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (c : ℝ)
    (f : (ι → Bool) → ℝ) :
    p.expect (fun x ↦ c * f x) = c * p.expect f := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

theorem expect_mono [Fintype ι] [DecidableEq ι] (p : ProductDist ι) {f g : (ι → Bool) → ℝ}
    (h : ∀ x, f x ≤ g x) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.weight_nonneg x)

theorem expect_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι) {f : (ι → Bool) → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ p.expect f := by
  simpa only [expect_const] using p.expect_mono h

theorem expect_sum [Fintype ι] [DecidableEq ι] {α : Type*} (p : ProductDist ι) (s : Finset α)
    (f : α → (ι → Bool) → ℝ) :
    p.expect (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, p.expect (f a) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem probEvent_eq_expect [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] :
    p.probEvent P = p.expect (fun x ↦ if P x then 1 else 0) := by
  simp [probEvent, expect]

theorem probEvent_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : 0 ≤ p.probEvent P :=
  Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact p.weight_nonneg x; exact le_rfl]

theorem probEvent_le_one [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (P : (ι → Bool) → Prop) [DecidablePred P] : p.probEvent P ≤ 1 := by
  calc p.probEvent P ≤ ∑ x, p.weight x :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact p.weight_nonneg x]
    _ = 1 := p.sum_weight

theorem probEvent_mono [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    {P Q : (ι → Bool) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P x → Q x) : p.probEvent P ≤ p.probEvent Q := by
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hP : P x
  · simp [hP, h x hP]
  · simp only [hP, ↓reduceIte]
    split_ifs <;> [exact p.weight_nonneg x; exact le_rfl]

theorem probEvent_bool_add [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    p.probEvent (fun x ↦ g x = false) + p.probEvent (fun x ↦ g x = true) = 1 := by
  rw [probEvent, probEvent, ← Finset.sum_add_distrib, ← p.sum_weight]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases g x <;> simp

/-- Reindexing coordinates along an equivalence preserves product distributions. -/
@[expose] def reindex {κ : Type*} (e : ι ≃ κ) (p : ProductDist κ) : ProductDist ι where
  prob := fun i ↦ p.prob (e i)
  prob_nonneg := fun i ↦ p.prob_nonneg (e i)
  prob_le_one := fun i ↦ p.prob_le_one (e i)

theorem weight_reindex {κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (p : ProductDist κ) (x : κ → Bool) :
    (p.reindex e).weight (fun i ↦ x (e i)) = p.weight x :=
  e.prod_comp fun k ↦ p.coordWeight k (x k)

theorem expect_reindex {κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (p : ProductDist κ) (f : (κ → Bool) → ℝ) :
    (p.reindex e).expect (fun y ↦ f (fun k ↦ y (e.symm k))) = p.expect f := by
  let E : (ι → Bool) ≃ (κ → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  unfold expect
  rw [← E.sum_comp (fun x ↦ p.weight x * f x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hwt : p.weight (E y) = (p.reindex e).weight y := by
    rw [← weight_reindex e p (E y)]
    congr 1 with i
    simp [E]
  rw [hwt]
  rfl

/-- Conditioning a product distribution `p` on a partial assignment `ρ`: fixed coordinates become
deterministic (`0` or `1`) while free coordinates retain their marginals from `p`. -/
@[expose] def restrict (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι) :
    ProductDist ι where
  prob := fun i ↦ match ρ i with
    | some true => 1
    | some false => 0
    | none => p.prob i
  prob_nonneg := fun i ↦ by
    cases h : ρ i with
    | none => exact p.prob_nonneg i
    | some b => cases b <;> norm_num
  prob_le_one := fun i ↦ by
    cases h : ρ i with
    | none => exact p.prob_le_one i
    | some b => cases b <;> norm_num

theorem coordWeight_restrict_of_some (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι)
    {i : ι} {b : Bool} (h : ρ i = some b) (c : Bool) :
    (p.restrict ρ).coordWeight i c = if c = b then 1 else 0 := by
  cases b <;> cases c <;> simp [coordWeight, restrict, h]

theorem coordWeight_restrict_of_none (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι)
    {i : ι} (h : ρ i = none) (c : Bool) :
    (p.restrict ρ).coordWeight i c = p.coordWeight i c := by
  simp [coordWeight, restrict, h]

/-- Inputs disagreeing with `ρ` have zero weight under `p.restrict ρ`. -/
theorem weight_restrict_of_not_agrees [Fintype ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) {x : ι → Bool} (hx : ¬ ρ.Agrees x) :
    (p.restrict ρ).weight x = 0 := by
  simp only [Cslib.BitString.PartialAssignment.Agrees, not_forall] at hx
  obtain ⟨i, b, hi, hne⟩ := hx
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [coordWeight_restrict_of_some p ρ hi, ite_eq_right hne]

/-- The probability of the subcube cut out by `ρ` is the product of the fixed coordinate weights. -/
theorem probEvent_agrees [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    p.probEvent ρ.Agrees =
      ∏ i, match ρ i with | some b => p.coordWeight i b | none => 1 := by
  have hsplit (x : ι → Bool) :
      (if ρ.Agrees x then p.weight x else 0) =
        ∏ i, match ρ i with
          | some b => if x i = b then p.coordWeight i b else 0
          | none => p.coordWeight i (x i) := by
    by_cases hx : ρ.Agrees x
    · rw [ite_eq_left hx, weight]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hi : ρ i with
      | none => rfl
      | some b => simp [hx i b hi]
    · rw [ite_eq_right hx]
      simp only [Cslib.BitString.PartialAssignment.Agrees, not_forall] at hx
      obtain ⟨i, b, hi, hne⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi, hne])).symm
  rw [probEvent]
  simp_rw [hsplit]
  refine (Fintype.prod_sum fun i c ↦
    match ρ i with
    | some b => if c = b then p.coordWeight i b else 0
    | none => p.coordWeight i c).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases hi : ρ i with
  | none =>
    rw [Fintype.sum_bool, add_comm]
    exact p.coordWeight_false_add_true i
  | some b =>
    cases b <;> simp

/-- Factoring `p.weight x` on the subcube `ρ.Agrees` into the subcube probability times the
restricted product weight. -/
theorem probEvent_agrees_mul_weight_restrict [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) (x : ι → Bool) :
    p.probEvent ρ.Agrees * (p.restrict ρ).weight x = if ρ.Agrees x then p.weight x else 0 := by
  by_cases hx : ρ.Agrees x
  · rw [ite_eq_left hx, probEvent_agrees, weight, weight, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases hi : ρ i with
    | none => simp [coordWeight_restrict_of_none p ρ hi]
    | some b =>
      have hxb : x i = b := hx i b hi
      simp [coordWeight_restrict_of_some p ρ hi, hxb]
  · rw [ite_eq_right hx, weight_restrict_of_not_agrees p ρ hx, mul_zero]

/-- Conditional expectation on a subcube `ρ` multiplied by the subcube mass equals the unnormalized
expectation restricted to `ρ`. -/
theorem probEvent_agrees_mul_expect_restrict [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) (f : (ι → Bool) → ℝ) :
    p.probEvent ρ.Agrees * (p.restrict ρ).expect f =
      ∑ x, if ρ.Agrees x then p.weight x * f x else 0 := by
  rw [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_assoc, probEvent_agrees_mul_weight_restrict]
  split_ifs <;> ring

/-- Conditional event probability on a subcube `ρ` multiplied by the subcube mass equals the
joint event probability. -/
theorem probEvent_agrees_mul_probEvent_restrict [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (ρ : Cslib.BitString.PartialAssignment ι) (P : (ι → Bool) → Prop) [DecidablePred P] :
    p.probEvent ρ.Agrees * (p.restrict ρ).probEvent P =
      p.probEvent (fun x ↦ ρ.Agrees x ∧ P x) := by
  rw [(p.restrict ρ).probEvent_eq_expect, probEvent_agrees_mul_expect_restrict, probEvent]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : ρ.Agrees x <;> by_cases h2 : P x <;> simp [h1, h2]

/-- The product distribution putting mass `1 / 2` on `x` and `1 / 2` on `x` with bit `i` flipped. -/
@[expose] noncomputable def pointFlip [DecidableEq ι] (x : ι → Bool) (i : ι) : ProductDist ι where
  prob := fun j ↦ if j = i then 1 / 2 else if x j then 1 else 0
  prob_nonneg := fun j ↦ by split_ifs <;> norm_num
  prob_le_one := fun j ↦ by split_ifs <;> norm_num

theorem weight_pointFlip [Fintype ι] [DecidableEq ι] (x : ι → Bool) (i : ι) (y : ι → Bool) :
    (pointFlip x i).weight y =
      if y = x ∨ y = Function.update x i (!x i) then 1 / 2 else 0 := by
  have hcoord (j : ι) :
      (pointFlip x i).coordWeight j (y j) =
        if j = i then 1 / 2 else if y j = x j then 1 else 0 := by
    by_cases hji : j = i
    · cases y j
      · simp only [coordWeight, pointFlip, hji, ↓reduceIte, Bool.false_eq_true]; norm_num
      · simp only [coordWeight, pointFlip, hji, ↓reduceIte]
    · cases hx : x j <;> cases y j <;> simp [coordWeight, pointFlip, hji, hx]
  by_cases hy : y = x ∨ y = Function.update x i (!x i)
  · rw [ite_eq_left hy, weight]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hi : (pointFlip x i).coordWeight i (y i) = 1 / 2 := by rw [hcoord i]; simp
    have hrest : ∏ j ∈ Finset.univ.erase i, (pointFlip x i).coordWeight j (y j) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [hcoord j, ite_eq_right hne]
      rcases hy with rfl | rfl
      · simp
      · simp [Function.update_of_ne hne]
    rw [hi, hrest, mul_one]
  · rw [ite_eq_right hy, weight]
    have hex : ∃ j, j ≠ i ∧ y j ≠ x j := by
      by_contra hall
      push Not at hall
      apply hy
      by_cases hyi : y i = x i
      · left; funext j; by_cases hji : j = i <;> [exact hji ▸ hyi; exact hall j hji]
      · right
        funext j
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self]
          cases h1 : y j <;> cases h2 : x j <;> simp_all
        · rw [Function.update_of_ne hji]
          exact hall j hji
    obtain ⟨j, hji, hne⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [hcoord j, ite_eq_right hji, ite_eq_right hne]

/-! ### Variance and influence under product distributions -/

/-- The variance `𝔼[(f(x) - 𝔼[f])²]` of a real-valued function under a product distribution `p`. -/
@[expose] def variance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (f : (ι → Bool) → ℝ) : ℝ :=
  p.expect fun x ↦ (f x - p.expect f) ^ 2

/-- Expectation formula for `ProductDist.variance`. -/
theorem variance_eq_expect [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    p.variance f = p.expect (fun x ↦ (f x - p.expect f) ^ 2) := rfl

theorem variance_nonneg [Fintype ι] [DecidableEq ι] (p : ProductDist ι) (f : (ι → Bool) → ℝ) :
    0 ≤ p.variance f :=
  p.expect_nonneg fun _ ↦ sq_nonneg _

/-- The variance of a `{0, 1}`-valued Boolean function under `p`. -/
@[expose] def boolVariance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) : ℝ :=
  p.variance fun x ↦ if g x then 1 else 0

/-- Relation between `ProductDist.boolVariance` and `ProductDist.variance`. -/
theorem boolVariance_eq_variance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    p.boolVariance g = p.variance (fun x ↦ if g x then 1 else 0) := rfl

/-- For a `{0, 1}`-valued Boolean function `g`, `Var(g) = Pr[g = 0] · Pr[g = 1]`. -/
theorem boolVariance_eq_mul [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    p.boolVariance g =
      p.probEvent (fun x ↦ g x = false) * p.probEvent (fun x ↦ g x = true) := by
  set q := p.probEvent (fun x ↦ g x = true)
  set r := p.probEvent (fun x ↦ g x = false)
  have hqr : r + q = 1 := p.probEvent_bool_add g
  have hexp : p.expect (fun x ↦ if g x then (1 : ℝ) else 0) = q := by
    simp [q, probEvent_eq_expect]
  have hsq : p.expect (fun x ↦ ((if g x then (1 : ℝ) else 0) - q) ^ 2) =
      q * (1 - q) ^ 2 + r * q ^ 2 := by
    have hpt (x : ι → Bool) :
        p.weight x * ((if g x then (1 : ℝ) else 0) - q) ^ 2 =
          (if g x = true then p.weight x else 0) * (1 - q) ^ 2 +
            (if g x = false then p.weight x else 0) * q ^ 2 := by
      cases g x <;> simp
    unfold expect
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    rfl
  rw [boolVariance, variance, hexp, hsq]
  have h1q : 1 - q = r := by linarith
  rw [h1q]
  linear_combination r * q * hqr

/-- For a `{0, 1}`-valued Boolean function, `min(Pr[g = 0], Pr[g = 1]) ≤ 2 Var(g)`. -/
theorem min_probEvent_le_two_mul_boolVariance [Fintype ι] [DecidableEq ι] (p : ProductDist ι)
    (g : (ι → Bool) → Bool) :
    min (p.probEvent (fun x ↦ g x = false)) (p.probEvent (fun x ↦ g x = true)) ≤
      2 * p.boolVariance g := by
  rw [boolVariance_eq_mul]
  have h0 := p.probEvent_nonneg (fun x ↦ g x = false)
  have h1 := p.probEvent_nonneg (fun x ↦ g x = true)
  have hsum := p.probEvent_bool_add g
  rcases le_total (p.probEvent (fun x ↦ g x = false)) (p.probEvent (fun x ↦ g x = true)) with
    h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

end ProductDist

/-! ### Subcubes (Definition `def:subcube`) -/

/-- Definition `def:subcube`: A subset `C` of `ι → Bool` is a *subcube* if it is determined by
fixing the values of a finite set `S` of coordinates. -/
@[expose] def IsSubcube {ι : Type*} (C : Set (ι → Bool)) : Prop :=
  ∃ (S : Finset ι) (b : ι → Bool), C = {x | ∀ i ∈ S, x i = b i}

/-- The codimension of a subcube specified by a fixed coordinate set `S` is `|S|`. -/
@[expose] def subcubeCodim {ι : Type*} (S : Finset ι) : ℕ := S.card

/-- The subcube of inputs agreeing with a partial assignment `ρ`. -/
@[expose] def subcubeOfPartial {ι : Type*} (ρ : Cslib.BitString.PartialAssignment ι) :
    Set (ι → Bool) :=
  {x | ρ.Agrees x}

/-- Every partial assignment on finitely many coordinates cuts out a subcube. -/
theorem isSubcube_subcubeOfPartial {ι : Type*} [Finite ι]
    (ρ : Cslib.BitString.PartialAssignment ι) : IsSubcube (subcubeOfPartial ρ) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.filter fun i ↦ (ρ i).isSome, fun i ↦ (ρ i).getD false, ?_⟩
  ext x
  simp only [subcubeOfPartial, Set.mem_ofPred_eq, Cslib.BitString.PartialAssignment.Agrees,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i hi
    cases hρ : ρ i with
    | none => simp [hρ] at hi
    | some b => simpa [hρ] using h i b hρ
  · intro h i b hρ
    have := h i (by simp [hρ])
    simpa [hρ] using this

/-- The leaf subcube of a decision tree `t` containing input `x`: all inputs following the same
root-to-leaf path as `x`. -/
@[expose] def leafSubcube {ι β : Type*} (t : DecisionTree ι β) (x : ι → Bool) : Set (ι → Bool) :=
  {y | t.path y = t.path x}

/-- Inputs following the same path as `x` in `t` are precisely those agreeing with `x` on the
variables queried by `t` on `x`. -/
theorem path_eq_iff_forall_mem_queries {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) :
    t.path y = t.path x ↔ ∀ i ∈ t.queries x, y i = x i := by
  induction t with
  | leaf b => simp [DecisionTree.path, DecisionTree.queries]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.path, DecisionTree.queries, List.cons.injEq, Finset.mem_insert,
      forall_eq_or_imp]
    constructor
    · rintro ⟨hyi, hrest⟩
      refine ⟨hyi, ?_⟩
      cases hxi : x i
      · simp only [hyi, hxi, Bool.cond_false] at hrest ⊢
        exact ih₀.mp hrest
      · simp only [hyi, hxi, Bool.cond_true] at hrest ⊢
        exact ih₁.mp hrest
    · rintro ⟨hyi, hrest⟩
      refine ⟨hyi, ?_⟩
      cases hxi : x i
      · simp only [hyi, hxi, Bool.cond_false] at hrest ⊢
        exact ih₀.mpr hrest
      · simp only [hyi, hxi, Bool.cond_true] at hrest ⊢
        exact ih₁.mpr hrest

/-- Every leaf of a decision tree determines a subcube of codimension at most the depth. -/
theorem isSubcube_leafSubcube {ι β : Type*} (t : DecisionTree ι β)
    (x : ι → Bool) : IsSubcube (leafSubcube t x) := by
  classical
  refine ⟨t.queries x, x, ?_⟩
  ext y
  exact path_eq_iff_forall_mem_queries t x y

/-! ### Sensitivity and Influence (Section 2.2) -/

/-- Coordinate `i` is sensitive for `g` at input `x` if flipping `x i` changes `g x`. -/
@[expose] def IsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) (i : ι) : Prop :=
  g (Function.update x i (!x i)) ≠ g x

/-- Characterization of `IsSensitive`. -/
theorem isSensitive_iff {ι : Type*} [DecidableEq ι] {g : (ι → Bool) → Bool}
    {x : ι → Bool} {i : ι} :
    IsSensitive g x i ↔ g (Function.update x i (!x i)) ≠ g x := Iff.rfl

instance instDecidableIsSensitive {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : DecidablePred (IsSensitive g x) :=
  fun i ↦ inferInstanceAs (Decidable (g (Function.update x i (!x i)) ≠ g x))

/-- The set of coordinates sensitive for `g` at `x`. -/
@[expose] def sensitiveCoords {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : Finset ι :=
  Finset.univ.filter (IsSensitive g x)

@[simp] theorem mem_sensitiveCoords {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} {x : ι → Bool} {i : ι} :
    i ∈ sensitiveCoords g x ↔ IsSensitive g x i := by
  simp [sensitiveCoords]

/-- The pointwise sensitivity `s(g, x)`: number of sensitive coordinates of `x` for `g`. -/
@[expose] def sensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : ℕ :=
  (sensitiveCoords g x).card

/-- Pointwise sensitivity equals the cardinality of `sensitiveCoords g x`. -/
theorem sensitivityAt_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool)
    (x : ι → Bool) : sensitivityAt g x = (sensitiveCoords g x).card := rfl

/-- The sensitivity `s(g) = max_x s(g, x)` of a total Boolean function `g`. -/
@[expose] def sensitivity {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt g)

theorem sensitivityAt_le_sensitivity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) (x : ι → Bool) : sensitivityAt g x ≤ sensitivity g :=
  Finset.le_sup (Finset.mem_univ x)

theorem sensitivityAt_eq_cslib {n : ℕ} (g : Cslib.BooleanFunction n) (x : Cslib.BitString n) :
    sensitivityAt g x = Cslib.BitString.sensitivityAt g x :=
  rfl

theorem sensitivity_eq_cslib {n : ℕ} (g : Cslib.BooleanFunction n) :
    sensitivity g = Cslib.BitString.sensitivity g :=
  rfl

/-- A Boolean function on a finite cube has sensitivity `0` iff it is constant. -/
theorem sensitivity_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) : sensitivity g = 0 ↔ Function.IsConst g := by
  constructor
  · intro h x y
    have hstep : ∀ (S : Finset ι) (u : ι → Bool),
        g (fun i ↦ if i ∈ S then !u i else u i) = g u := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro u; simp
      | @insert a s ha ih =>
        intro u
        have hupd : (fun i ↦ if i ∈ insert a s then !u i else u i) =
            Function.update (fun i ↦ if i ∈ s then !u i else u i) a
              (!(fun i ↦ if i ∈ s then !u i else u i) a) := by
          funext i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · simp [hia]
        rw [hupd]
        have hs0 : sensitivityAt g (fun i ↦ if i ∈ s then !u i else u i) = 0 :=
          Nat.le_zero.mp ((sensitivityAt_le_sensitivity g _).trans_eq h)
        have hnot : ¬ IsSensitive g (fun i ↦ if i ∈ s then !u i else u i) a := by
          intro hsens
          have hpos : 0 < sensitivityAt g (fun i ↦ if i ∈ s then !u i else u i) :=
            Finset.card_pos.mpr ⟨a, mem_sensitiveCoords.mpr hsens⟩
          omega
        exact (not_ne_iff.mp hnot).trans (ih u)
    have hxy : y = (fun i ↦ if i ∈ Finset.univ.filter (fun j ↦ y j ≠ x j) then !x i else x i) := by
      funext i
      by_cases hix : y i = x i
      · simp [hix]
      · have hmem : i ∈ Finset.univ.filter (fun j ↦ y j ≠ x j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hix⟩
        rw [ite_eq_left hmem]
        cases hyi : y i <;> cases hxi : x i <;> simp_all
    rw [hxy, hstep]
  · intro h
    refine Nat.le_zero.mp (Finset.sup_le fun x _ ↦ ?_)
    have : sensitiveCoords g x = ∅ := by
      ext i
      simp [IsSensitive, h (Function.update x i (!x i)) x]
    simp [sensitivityAt, this]

/-- The influence `Inf_i(g) = 4 p_i (1 - p_i) Pr_{x ~ μ}[g(x) ≠ g(x^{⊕ i})]` of coordinate `i`
on `g` under product distribution `p`. -/
@[expose] def ProductDist.influenceAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (i : ι) (g : (ι → Bool) → Bool) : ℝ :=
  4 * p.prob i * (1 - p.prob i) * p.probEvent (fun x ↦ IsSensitive g x i)

/-- Explicit formula for `ProductDist.influenceAt`. -/
theorem ProductDist.influenceAt_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (i : ι) (g : (ι → Bool) → Bool) :
    p.influenceAt i g =
      4 * p.prob i * (1 - p.prob i) * p.probEvent (fun x ↦ IsSensitive g x i) := rfl

/-- The total influence `Inf(g) = ∑_i Inf_i(g)` of `g` under product distribution `p`. -/
@[expose] def ProductDist.totalInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) : ℝ :=
  ∑ i, p.influenceAt i g

theorem ProductDist.four_mul_prob_mul_one_sub_le_one {ι : Type*} (p : ProductDist ι) (i : ι) :
    4 * p.prob i * (1 - p.prob i) ≤ 1 := by
  nlinarith [sq_nonneg (2 * p.prob i - 1)]

/-- Equation `eq:inf_avg_s`: under any product distribution `p`, `Inf(g) ≤ E_{x ~ p}[s(g, x)]`. -/
theorem ProductDist.totalInfluence_le_expect_sensitivityAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    p.totalInfluence g ≤ p.expect (fun x ↦ (sensitivityAt g x : ℝ)) := by
  have h1 : p.totalInfluence g ≤ ∑ i, p.probEvent (fun x ↦ IsSensitive g x i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc p.influenceAt i g
        = (4 * p.prob i * (1 - p.prob i)) * p.probEvent (fun x ↦ IsSensitive g x i) := rfl
      _ ≤ 1 * p.probEvent (fun x ↦ IsSensitive g x i) :=
          mul_le_mul_of_nonneg_right (p.four_mul_prob_mul_one_sub_le_one i)
            (p.probEvent_nonneg _)
      _ = p.probEvent (fun x ↦ IsSensitive g x i) := one_mul _
  refine h1.trans_eq ?_
  simp only [probEvent_eq_expect, ← p.expect_sum]
  congr 1 with x
  simp only [sensitivityAt, sensitiveCoords, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]

/-- On a restricted product distribution `p.restrict ρ`, coordinates fixed by `ρ` have zero
influence, so `Inf^{p|_ρ}(g)` is bounded by the expected number of free sensitive coordinates. -/
theorem ProductDist.totalInfluence_restrict_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (ρ : Cslib.BitString.PartialAssignment ι) (g : (ι → Bool) → Bool) :
    (p.restrict ρ).totalInfluence g ≤
      (p.restrict ρ).expect fun x ↦
        ((sensitiveCoords g x).filter (fun i ↦ ρ i = none)).card := by
  have hterm (i : ι) :
      (p.restrict ρ).influenceAt i g ≤
        (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ ρ i = none then 1 else 0 := by
    cases hρ : ρ i with
    | some b =>
      have h0 : 4 * (p.restrict ρ).prob i * (1 - (p.restrict ρ).prob i) = 0 := by
        cases b <;> simp [restrict, hρ]
      have hinf : (p.restrict ρ).influenceAt i g = 0 := by simp [influenceAt, h0]
      rw [hinf]
      exact (p.restrict ρ).expect_nonneg fun x ↦ by split_ifs <;> norm_num
    | none =>
      calc (p.restrict ρ).influenceAt i g
          ≤ 1 * (p.restrict ρ).probEvent (fun x ↦ IsSensitive g x i) :=
            mul_le_mul_of_nonneg_right ((p.restrict ρ).four_mul_prob_mul_one_sub_le_one i)
              ((p.restrict ρ).probEvent_nonneg _)
        _ = (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ none = none then 1 else 0 := by
            rw [one_mul, probEvent_eq_expect]
            simp only [and_true]
  calc (p.restrict ρ).totalInfluence g
      ≤ ∑ i, (p.restrict ρ).expect fun x ↦ if IsSensitive g x i ∧ ρ i = none then 1 else 0 :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (p.restrict ρ).expect fun x ↦
          ∑ i, if IsSensitive g x i ∧ ρ i = none then (1 : ℝ) else 0 :=
        ((p.restrict ρ).expect_sum Finset.univ _).symm
    _ = _ := by
        congr 1 with x
        rw [Finset.card_filter, sensitiveCoords, Finset.sum_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : IsSensitive g x i <;> by_cases h2 : ρ i = none <;> simp [h1, h2]

/-! ### Yao's Minimax Theorem (`fact:minimax`) and Product Distributional Complexity -/

/-- Fact `fact:minimax` (Minimax theorem): `R_ε(g) = max_μ D^μ_ε(g)`. -/
theorem minimax_theorem {ι β : Type*} [Finite ι] (ε : ℝ≥0) (g : (ι → Bool) → β) :
    Cslib.QueryComplexity.randomizedComplexity ε g =
      ⨆ ν : StdSimplex ℝ (ι → Bool), Cslib.QueryComplexity.distributionalComplexity ε ν g :=
  Cslib.QueryComplexity.randomizedComplexity_eq_iSup_distributionalComplexity ε g

/-- Fact `fact:minimax` (attainment): some input distribution attains `D^μ_ε(g) = R_ε(g)`. -/
theorem exists_hardest_distribution {ι β : Type*} [Finite ι] (ε : ℝ≥0) (g : (ι → Bool) → β) :
    ∃ ν : StdSimplex ℝ (ι → Bool),
      Cslib.QueryComplexity.distributionalComplexity ε ν g =
        Cslib.QueryComplexity.randomizedComplexity ε g :=
  Cslib.QueryComplexity.exists_distributionalComplexity_eq_randomizedComplexity ε g

/-- Product distributional query complexity `D^prod_ε(g) = max_{μ ∈ PROD} D^μ_ε(g)`. -/
@[expose] noncomputable def prodDistributionalComplexity {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (ε : ℝ≥0) (g : (ι → Bool) → β) : ℕ :=
  ⨆ p : ProductDist ι, Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g

/-- Bounded-error product distributional query complexity `D^prod(g) := D^prod_{1/3}(g)`. -/
@[expose] noncomputable def prodDistributionalComplexityDefault {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → β) : ℕ :=
  prodDistributionalComplexity (1 / 3) g

/-- Expansion of `prodDistributionalComplexityDefault` at error `1 / 3`. -/
theorem prodDistributionalComplexityDefault_eq {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → β) :
    prodDistributionalComplexityDefault g = prodDistributionalComplexity (1 / 3) g := rfl

/-- Zero-error expected product distributional complexity
`D̄^prod_0(g) = sup_{μ ∈ PROD} D̄^μ_0(g)`. -/
@[expose] noncomputable def prodDistributionalExpectedComplexity {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (g : (ι → Bool) → β) : ℝ :=
  ⨆ p : ProductDist ι, Cslib.QueryComplexity.distributionalExpectedComplexity p.toStdSimplex g

theorem distributionalComplexity_le_card {ι β : Type*} [Fintype ι]
    (ε : ℝ≥0) (ν : StdSimplex ℝ (ι → Bool)) (g : (ι → Bool) → β) :
    Cslib.QueryComplexity.distributionalComplexity ε ν g ≤ Fintype.card ι :=
  (Cslib.QueryComplexity.distributionalComplexity_le_randomizedComplexity ε ν g).trans
    (DecisionTree.randomizedComplexity_le_card g)

theorem bddAbove_distributionalComplexity_prod {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → β) :
    BddAbove (Set.range fun p : ProductDist ι ↦
      Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g) :=
  ⟨Fintype.card ι, by rintro _ ⟨p, rfl⟩; exact distributionalComplexity_le_card ε _ g⟩

theorem distributionalComplexity_le_prodDistributionalComplexity {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (ε : ℝ≥0) (p : ProductDist ι) (g : (ι → Bool) → β) :
    Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g ≤
      prodDistributionalComplexity ε g :=
  le_ciSup (bddAbove_distributionalComplexity_prod ε g) p

theorem prodDistributionalComplexity_le_iff {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → β} {d : ℕ} :
    prodDistributionalComplexity ε g ≤ d ↔
      ∀ p : ProductDist ι,
        Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g ≤ d :=
  ciSup_le_iff (bddAbove_distributionalComplexity_prod ε g)

/-- The supremum defining `D^prod_ε(g)` is attained by some product distribution. -/
theorem exists_prodDist_attaining_prodDistributionalComplexity {ι β : Type*} [Fintype ι]
    [DecidableEq ι] (ε : ℝ≥0) (g : (ι → Bool) → β) :
    ∃ p : ProductDist ι,
      Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g =
        prodDistributionalComplexity ε g := by
  have hmem : prodDistributionalComplexity ε g ∈
      Set.range (fun p : ProductDist ι ↦
        Cslib.QueryComplexity.distributionalComplexity ε p.toStdSimplex g) :=
    Nat.sSup_mem (Set.range_nonempty _) (bddAbove_distributionalComplexity_prod ε g)
  exact hmem

theorem distributionalExpectedComplexity_le_card {ι β : Type*} [Fintype ι]
    (ν : StdSimplex ℝ (ι → Bool)) (g : (ι → Bool) → β) :
    Cslib.QueryComplexity.distributionalExpectedComplexity ν g ≤ (Fintype.card ι : ℝ) := by
  obtain ⟨t, ht, hd⟩ := DecisionTree.exists_computes g
  refine Cslib.QueryComplexity.distributionalExpectedComplexity_le ht ?_
  rw [DecisionTree.distributionalCost_eq_sum]
  exact StdSimplex.sum_mul_le_of_forall_le fun x _ ↦ by
    exact_mod_cast (t.cost_le_depth x).trans hd

theorem prodDistributionalExpectedComplexity_le {ι β : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → β} {c : ℝ}
    (h : ∀ p : ProductDist ι,
      Cslib.QueryComplexity.distributionalExpectedComplexity p.toStdSimplex g ≤ c) :
    prodDistributionalExpectedComplexity g ≤ c :=
  ciSup_le h

theorem distributionalExpectedComplexity_le_prod {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → β) :
    Cslib.QueryComplexity.distributionalExpectedComplexity p.toStdSimplex g ≤
      prodDistributionalExpectedComplexity g :=
  le_ciSup (f := fun q : ProductDist ι ↦
      Cslib.QueryComplexity.distributionalExpectedComplexity q.toStdSimplex g)
    ⟨(Fintype.card ι : ℝ), by
      rintro _ ⟨q, rfl⟩
      exact distributionalExpectedComplexity_le_card q.toStdSimplex g⟩ p

/-! ### Randomized query complexity for product distributions `R^prod_ε(g)` (Section 2.3) -/

/-- Recursive computation of the average leaf bias error
`E_{ℓ ~ p^μ}[min(Pr_{μ|_ℓ}[g = 0], Pr_{μ|_ℓ}[g = 1])]` of a decision tree `t` starting under
partial assignment `ρ`, using `p^μ_ℓ · min(w₀/p^μ_ℓ, w₁/p^μ_ℓ) = min(w₀, w₁)` (and `0` when
`p^μ_ℓ = 0`). -/
@[expose] def leafBiasErrorAux {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    DecisionTree ι β → Cslib.BitString.PartialAssignment ι → ℝ
  | .leaf _, ρ =>
      min (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false))
          (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true))
  | .node i t₀ t₁, ρ =>
      match ρ i with
      | some false => leafBiasErrorAux p g t₀ ρ
      | some true => leafBiasErrorAux p g t₁ ρ
      | none =>
          leafBiasErrorAux p g t₀ (Function.update ρ i (some false)) +
          leafBiasErrorAux p g t₁ (Function.update ρ i (some true))

/-- Leaf-case formula for `leafBiasErrorAux`. -/
theorem leafBiasErrorAux_leaf {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (b : β)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    leafBiasErrorAux p g (.leaf b) ρ =
      min (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false))
          (p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true)) := rfl

/-- Node-case formula for `leafBiasErrorAux` when `ρ i = some false`. -/
theorem leafBiasErrorAux_node_some_false {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) {i : ι} (t₀ t₁ : DecisionTree ι β)
    {ρ : Cslib.BitString.PartialAssignment ι} (hρ : ρ i = some false) :
    leafBiasErrorAux p g (.node i t₀ t₁) ρ = leafBiasErrorAux p g t₀ ρ := by
  simp [leafBiasErrorAux, hρ]

/-- Node-case formula for `leafBiasErrorAux` when `ρ i = some true`. -/
theorem leafBiasErrorAux_node_some_true {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) {i : ι} (t₀ t₁ : DecisionTree ι β)
    {ρ : Cslib.BitString.PartialAssignment ι} (hρ : ρ i = some true) :
    leafBiasErrorAux p g (.node i t₀ t₁) ρ = leafBiasErrorAux p g t₁ ρ := by
  simp [leafBiasErrorAux, hρ]

/-- Node-case formula for `leafBiasErrorAux` when `ρ i = none`. -/
theorem leafBiasErrorAux_node_none {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) {i : ι} (t₀ t₁ : DecisionTree ι β)
    {ρ : Cslib.BitString.PartialAssignment ι} (hρ : ρ i = none) :
    leafBiasErrorAux p g (.node i t₀ t₁) ρ =
      leafBiasErrorAux p g t₀ (Function.update ρ i (some false)) +
        leafBiasErrorAux p g t₁ (Function.update ρ i (some true)) := by
  simp [leafBiasErrorAux, hρ]

/-- The average leaf bias error `E_{ℓ ~ p^μ}[min(Pr_{μ|_ℓ}[g = 0], Pr_{μ|_ℓ}[g = 1])]` of an
unlabelled (or arbitrarily labelled) deterministic decision tree `t` on `g` under product
distribution `p`. -/
@[expose] def leafBiasError {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β) : ℝ :=
  leafBiasErrorAux p g t Cslib.BitString.PartialAssignment.empty

/-- Express `leafBiasError` via `leafBiasErrorAux` at the empty partial assignment. -/
theorem leafBiasError_eq_aux {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β) :
    leafBiasError p g t = leafBiasErrorAux p g t Cslib.BitString.PartialAssignment.empty := rfl

/-- At each leaf subcube `ρ`, the unnormalized minimum equals the conditional-probability formula
from Section 2.3 (taking value `0` when the leaf probability is `0`). -/
theorem leafBiasErrorAux_leaf_eq_cond {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (b : β)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    leafBiasErrorAux p g (DecisionTree.leaf b) ρ =
      if p.probEvent ρ.Agrees = 0 then 0
      else p.probEvent ρ.Agrees *
        min ((p.restrict ρ).probEvent (fun x ↦ g x = false))
            ((p.restrict ρ).probEvent (fun x ↦ g x = true)) := by
  simp only [leafBiasErrorAux, ← p.probEvent_agrees_mul_probEvent_restrict ρ]
  by_cases h0 : p.probEvent ρ.Agrees = 0
  · simp [h0]
  · rw [ite_eq_right h0, mul_min_of_nonneg _ _ (p.probEvent_nonneg _)]

theorem leafBiasErrorAux_nonneg {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β)
    (ρ : Cslib.BitString.PartialAssignment ι) : 0 ≤ leafBiasErrorAux p g t ρ := by
  induction t generalizing ρ with
  | leaf b =>
    exact le_min (p.probEvent_nonneg _) (p.probEvent_nonneg _)
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [leafBiasErrorAux]
    cases ρ i with
    | none => exact add_nonneg (ih₀ _) (ih₁ _)
    | some b => cases b <;> [exact ih₀ _; exact ih₁ _]

theorem leafBiasError_nonneg {ι β : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (t : DecisionTree ι β) :
    0 ≤ leafBiasError p g t :=
  leafBiasErrorAux_nonneg p g t _

/-- Relabelling the leaves of `t` does not change `leafBiasError`. -/
theorem leafBiasErrorAux_map {ι β γ : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) (g : (ι → Bool) → Bool) (f : β → γ) (t : DecisionTree ι β)
    (ρ : Cslib.BitString.PartialAssignment ι) :
    leafBiasErrorAux p g (t.map f) ρ = leafBiasErrorAux p g t ρ := by
  induction t generalizing ρ with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, leafBiasErrorAux]
    cases ρ i with
    | none =>
      dsimp only
      rw [ih₀, ih₁]
    | some b =>
      cases b with
      | false => exact ih₀ ρ
      | true => exact ih₁ ρ

/-- Average leaf bias error of a randomized decision tree with unlabelled leaves (`Unit`) under
product distribution `p`. -/
@[expose] noncomputable def prodError {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (p : ProductDist ι) (g : (ι → Bool) → Bool) : ℝ :=
  μ.weights.sum fun t w ↦ w * leafBiasError p g t

/-- Weighted-sum expansion of `prodError`. -/
theorem prodError_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    prodError μ p g = μ.weights.sum fun t w ↦ w * leafBiasError p g t := rfl

theorem prodError_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (p : ProductDist ι) (g : (ι → Bool) → Bool) :
    0 ≤ prodError μ p g :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (μ.weights_nonneg t) (leafBiasError_nonneg p g t)

/-- A randomized decision tree `μ` (with unlabelled leaves) computes `g` with error `ε` for product
distributions when its expected leaf bias error is at most `ε` under every product distribution. -/
@[expose] def ComputesProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : RandomizedDecisionTree ι Unit) (ε : ℝ) (g : (ι → Bool) → Bool) : Prop :=
  ∀ p : ProductDist ι, prodError μ p g ≤ ε

theorem ComputesProd.mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : RandomizedDecisionTree ι Unit} {ε ε' : ℝ} {g : (ι → Bool) → Bool}
    (h : ComputesProd μ ε g) (hε : ε ≤ ε') : ComputesProd μ ε' g :=
  fun p ↦ (h p).trans hε

/-- A deterministic decision tree computing `g` on `ρ` has zero leaf bias error under every product
distribution. -/
theorem leafBiasErrorAux_eq_zero_of_computes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ProductDist ι) {g : (ι → Bool) → Bool} {t : DecisionTree ι Bool}
    {ρ : Cslib.BitString.PartialAssignment ι}
    (ht : ∀ x, ρ.Agrees x → t.eval x = g x) :
    leafBiasErrorAux p g t ρ = 0 := by
  induction t generalizing ρ with
  | leaf b =>
    simp only [leafBiasErrorAux]
    cases b with
    | false =>
      have h1 : p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = true) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx
        · exfalso; have := ht x hx.1; simp [hx.2] at this
        · rfl
      rw [h1, min_eq_right (p.probEvent_nonneg _)]
    | true =>
      have h0 : p.probEvent (fun x ↦ ρ.Agrees x ∧ g x = false) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        split_ifs with hx
        · exfalso; have := ht x hx.1; simp [hx.2] at this
        · rfl
      rw [h0, min_eq_left (p.probEvent_nonneg _)]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [leafBiasErrorAux]
    cases hρ : ρ i with
    | none =>
      dsimp only
      rw [ih₀, ih₁, add_zero]
      · intro x hx
        have ⟨hxa, hxi⟩ :=
          (Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ true x).mp hx
        simpa [hxi] using ht x hxa
      · intro x hx
        have ⟨hxa, hxi⟩ :=
          (Cslib.BitString.PartialAssignment.agrees_update_iff_of_eq_none hρ false x).mp hx
        simpa [hxi] using ht x hxa
    | some b =>
      cases b with
      | false =>
        refine ih₀ fun x hx ↦ ?_
        simpa [hx i false hρ] using ht x hx
      | true =>
        refine ih₁ fun x hx ↦ ?_
        simpa [hx i true hρ] using ht x hx

/-- Randomized query complexity for product distributions `R^prod_ε(g)` (Section 2.3). -/
@[expose] noncomputable def prodRandomizedComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ μ : RandomizedDecisionTree ι Unit, ComputesProd μ ε g ∧ μ.depth ≤ d}

/-- Bounded-error product randomized query complexity `R^prod(g) := R^prod_{1/3}(g)`. -/
@[expose] noncomputable def prodRandomizedComplexityDefault {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) : ℕ :=
  prodRandomizedComplexity (1 / 3) g

/-- Expansion of `prodRandomizedComplexityDefault` at error `1 / 3`. -/
theorem prodRandomizedComplexityDefault_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → Bool) :
    prodRandomizedComplexityDefault g = prodRandomizedComplexity (1 / 3) g := rfl

theorem prodRandomizedComplexity_le_depth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → Bool} {μ : RandomizedDecisionTree ι Unit}
    (h : ComputesProd μ ε g) : prodRandomizedComplexity ε g ≤ μ.depth :=
  Nat.sInf_le ⟨μ, h, le_rfl⟩

/-- `R^prod_ε(g)` is attained by some randomized decision tree with unlabelled leaves. -/
theorem exists_computesProd_depth_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    ∃ μ : RandomizedDecisionTree ι Unit,
      ComputesProd μ ε g ∧ μ.depth = prodRandomizedComplexity ε g := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes g
  have hex : ∃ μ : RandomizedDecisionTree ι Unit, ComputesProd μ ε g := by
    refine ⟨StdSimplex.single (t.map fun _ ↦ ()), fun p ↦ ?_⟩
    rw [prodError, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
      one_mul, leafBiasError, leafBiasErrorAux_map,
      leafBiasErrorAux_eq_zero_of_computes p (fun x _ ↦ ht x)]
    exact ε.coe_nonneg
  exact Nat.exists_eq_sInf_of_exists RandomizedDecisionTree.depth hex

theorem prodRandomizedComplexity_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε ε' : ℝ≥0} (hε : ε ≤ ε') (g : (ι → Bool) → Bool) :
    prodRandomizedComplexity ε' g ≤ prodRandomizedComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ := exists_computesProd_depth_eq ε g
  exact (prodRandomizedComplexity_le_depth (hμ.mono (by exact_mod_cast hε))).trans_eq hd

theorem prodRandomizedComplexity_eq_zero_of_isConst {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ≥0) {g : (ι → Bool) → Bool} (hg : Function.IsConst g) :
    prodRandomizedComplexity ε g = 0 := by
  refine Nat.le_zero.mp ((prodRandomizedComplexity_le_depth
    (μ := StdSimplex.single (DecisionTree.leaf ())) ?_).trans_eq (by simp))
  intro p
  rw [prodError, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
    one_mul, leafBiasError]
  have hleaf : leafBiasErrorAux p g (DecisionTree.leaf (g fun _ ↦ false))
      Cslib.BitString.PartialAssignment.empty = 0 :=
    leafBiasErrorAux_eq_zero_of_computes p fun x _ ↦ hg _ x
  have hmap := leafBiasErrorAux_map p g (fun _ ↦ ()) (DecisionTree.leaf (g fun _ ↦ false))
    Cslib.BitString.PartialAssignment.empty
  simp only [DecisionTree.map] at hmap
  rw [hmap, hleaf]
  exact ε.coe_nonneg

/-! ### Sabotage Complexity `RS_ε(g)` and Expected Sabotage Complexity `RS_E(g)` -/

/-- Relabelling leaves preserves the set of queried coordinates. -/
theorem queries_map {ι β γ : Type*} [DecidableEq ι] (f : β → γ) (t : DecisionTree ι β)
    (x : ι → Bool) : (t.map f).queries x = t.queries x := by
  induction t with
  | leaf => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.map, DecisionTree.queries_node]
    cases x j <;> simp [ih₀, ih₁]

/-- A deterministic decision tree `t` distinguishes inputs `x` and `y` if, when run on `x`, it
queries some coordinate `i` where `x i ≠ y i`. -/
@[expose] def Distinguishes {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) : Prop :=
  ∃ i ∈ t.queries x, x i ≠ y i

/-- Characterization of `Distinguishes`. -/
theorem distinguishes_iff {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) :
    Distinguishes t x y ↔ ∃ i ∈ t.queries x, x i ≠ y i := Iff.rfl

/-- A leaf tree never distinguishes two inputs. -/
theorem not_distinguishes_leaf {ι β : Type*} [DecidableEq ι] (b : β) (x y : ι → Bool) :
    ¬ Distinguishes (.leaf b) x y := by
  simp [Distinguishes, DecisionTree.queries]

/-- Leaf-case equivalence for `Distinguishes`. -/
theorem distinguishes_leaf_iff {ι β : Type*} [DecidableEq ι] (b : β) (x y : ι → Bool) :
    Distinguishes (.leaf b) x y ↔ False :=
  iff_false_intro (not_distinguishes_leaf b x y)

/-- Node-case equivalence for `Distinguishes`. -/
theorem distinguishes_node_iff {ι β : Type*} [DecidableEq ι] (i : ι)
    (t₀ t₁ : DecisionTree ι β) (x y : ι → Bool) :
    Distinguishes (.node i t₀ t₁) x y ↔ x i ≠ y i ∨ Distinguishes (cond (x i) t₁ t₀) x y := by
  cases hx : x i <;> simp [Distinguishes, DecisionTree.queries_node, hx]

/-- Relabelling leaves preserves `Distinguishes`. -/
theorem distinguishes_map_iff {ι β γ : Type*} [DecidableEq ι] (f : β → γ)
    (t : DecisionTree ι β) (x y : ι → Bool) :
    Distinguishes (t.map f) x y ↔ Distinguishes t x y := by
  simp [Distinguishes, queries_map]

instance instDecidableDistinguishes {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) : Decidable (Distinguishes t x y) :=
  inferInstanceAs (Decidable (∃ i ∈ t.queries x, x i ≠ y i))

/-- Footnote 4 of Section 2.4: `t` distinguishes `(x, y)` when run on `x` iff it does so when run
on `y`. -/
theorem distinguishes_comm {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) (x y : ι → Bool) :
    Distinguishes t x y ↔ Distinguishes t y x := by
  have hdir (a b : ι → Bool) : Distinguishes t a b → Distinguishes t b a := by
    intro h
    by_contra hnot
    simp only [Distinguishes, not_exists, not_and, not_not] at hnot
    have hq : t.queries a = t.queries b :=
      t.queries_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
    obtain ⟨i, hi, hne⟩ := h
    exact hne (hnot i (hq ▸ hi)).symm
  exact ⟨hdir x y, hdir y x⟩

/-- Probability that a tree drawn from `μ` fails to distinguish `x` and `y`. -/
@[expose] noncomputable def sabotageFailProb {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : ℝ :=
  StdSimplex.errorProb (fun t : DecisionTree ι β ↦ Distinguishes t x y) μ

theorem sabotageFailProb_eq_sum {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    sabotageFailProb μ x y =
      μ.weights.sum fun t w ↦ w * if Distinguishes t x y then 0 else 1 :=
  StdSimplex.errorProb_eq_sum _ μ

theorem sabotageFailProb_comm {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    sabotageFailProb μ x y = sabotageFailProb μ y x := by
  simp only [sabotageFailProb_eq_sum, distinguishes_comm]

/-- A randomized decision tree `μ` solves the sabotage problem for `g` with error `ε` if every pair
`(x, y) ∈ g⁻¹(0) × g⁻¹(1)` is distinguished with probability at least `1 - ε`. -/
@[expose] def SabotageComputes {ι β : Type*} [DecidableEq ι]
    (μ : RandomizedDecisionTree ι β) (ε : ℝ) (g : (ι → Bool) → Bool) : Prop :=
  ∀ x y, g x = false → g y = true → sabotageFailProb μ x y ≤ ε

theorem SabotageComputes.mono {ι β : Type*} [DecidableEq ι]
    {μ : RandomizedDecisionTree ι β} {ε ε' : ℝ} {g : (ι → Bool) → Bool}
    (h : SabotageComputes μ ε g) (hε : ε ≤ ε') : SabotageComputes μ ε' g :=
  fun x y hx hy ↦ (h x y hx hy).trans hε

/-- Bounded-error sabotage complexity `RS_ε(g)` (Section 2.4). -/
@[expose] noncomputable def sabotageComplexity {ι : Type*} [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g ∧ μ.depth ≤ d}

/-- Default sabotage complexity `RS(g) := RS_{1/3}(g)`. -/
@[expose] noncomputable def sabotageComplexityDefault {ι : Type*} [DecidableEq ι]
    (g : (ι → Bool) → Bool) : ℕ :=
  sabotageComplexity (1 / 3) g

/-- Expansion of `sabotageComplexityDefault` at error `1 / 3`. -/
theorem sabotageComplexityDefault_eq {ι : Type*} [DecidableEq ι] (g : (ι → Bool) → Bool) :
    sabotageComplexityDefault g = sabotageComplexity (1 / 3) g := rfl

theorem sabotageComplexity_le_depth {ι : Type*} [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → Bool} {μ : RandomizedDecisionTree ι Unit}
    (h : SabotageComputes μ ε g) : sabotageComplexity ε g ≤ μ.depth :=
  Nat.sInf_le ⟨μ, h, le_rfl⟩

/-- `RS_ε(g)` is attained by some randomized decision tree. -/
theorem exists_sabotageComputes_depth_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (ε : ℝ≥0) (g : (ι → Bool) → Bool) :
    ∃ μ : RandomizedDecisionTree ι Unit,
      SabotageComputes μ ε g ∧ μ.depth = sabotageComplexity ε g := by
  let _ := Fintype.ofFinite ι
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes g
  have hex : ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g := by
    refine ⟨StdSimplex.single (t.map fun _ ↦ ()), fun x y hx hy ↦ ?_⟩
    have hdist : Distinguishes (t.map fun _ ↦ ()) x y := by
      by_contra hnot
      simp only [Distinguishes, queries_map, not_exists, not_and, not_not] at hnot
      have hev := t.eval_eq_of_forall_mem_queries fun i hi ↦ (hnot i hi).symm
      rw [ht y, ht x, hx, hy] at hev
      exact Bool.noConfusion hev
    rw [sabotageFailProb,
      StdSimplex.errorProb_single_of_pos (Acc := fun s : DecisionTree ι Unit ↦ Distinguishes s x y)
        hdist]
    exact ε.coe_nonneg
  exact Nat.exists_eq_sInf_of_exists RandomizedDecisionTree.depth hex

theorem sabotageComplexity_le_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε : ℝ≥0} {g : (ι → Bool) → Bool} {r : ℕ} :
    sabotageComplexity ε g ≤ r ↔
      ∃ μ : RandomizedDecisionTree ι Unit, SabotageComputes μ ε g ∧ μ.depth ≤ r :=
  Nat.sInf_le_iff_of_exists (exists_sabotageComputes_depth_eq ε g)

theorem sabotageComplexity_antitone {ι : Type*} [Finite ι] [DecidableEq ι]
    {ε ε' : ℝ≥0} (hε : ε ≤ ε') (g : (ι → Bool) → Bool) :
    sabotageComplexity ε' g ≤ sabotageComplexity ε g := by
  obtain ⟨μ, hμ, hd⟩ := exists_sabotageComputes_depth_eq ε g
  exact (sabotageComplexity_le_depth (hμ.mono (by exact_mod_cast hε))).trans_eq hd

theorem sabotageComplexity_eq_zero_of_isConst {ι : Type*} [DecidableEq ι]
    (ε : ℝ≥0) {g : (ι → Bool) → Bool} (hg : Function.IsConst g) :
    sabotageComplexity ε g = 0 := by
  refine Nat.le_zero.mp ((sabotageComplexity_le_depth
    (μ := StdSimplex.single (DecisionTree.leaf ())) ?_).trans_eq (by simp))
  intro x y hx hy
  have := hg x y
  rw [hx, hy] at this
  exact Bool.noConfusion this

/-- Number of queries a deterministic tree `t` makes when run on `x` until (and including) it
queries a coordinate where `x` and `y` differ, or `t.cost x` if no such coordinate is queried. -/
@[expose] def sabotageCost {ι β : Type*} :
    DecisionTree ι β → (ι → Bool) → (ι → Bool) → ℕ
  | .leaf _, _, _ => 0
  | .node i t₀ t₁, x, y =>
      if x i ≠ y i then 1
      else cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y) + 1

/-- Leaf-case formula for `sabotageCost`. -/
theorem sabotageCost_leaf {ι β : Type*} (b : β) (x y : ι → Bool) :
    sabotageCost (.leaf b) x y = 0 := rfl

/-- Node-case formula for `sabotageCost`. -/
theorem sabotageCost_node {ι β : Type*} (i : ι) (t₀ t₁ : DecisionTree ι β) (x y : ι → Bool) :
    sabotageCost (.node i t₀ t₁) x y =
      if x i ≠ y i then 1
      else cond (x i) (sabotageCost t₁ x y) (sabotageCost t₀ x y) + 1 := rfl

theorem sabotageCost_comm {ι β : Type*} (t : DecisionTree ι β) (x y : ι → Bool) :
    sabotageCost t x y = sabotageCost t y x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sabotageCost]
    by_cases h : x i = y i
    · have h1 : ¬ x i ≠ y i := not_not.mpr h
      have h2 : ¬ y i ≠ x i := not_not.mpr h.symm
      rw [ite_eq_right h1, ite_eq_right h2, h, ih₀, ih₁]
    · rw [ite_eq_left h, ite_eq_left (Ne.symm h)]

theorem sabotageCost_le_cost {ι β : Type*} (t : DecisionTree ι β) (x y : ι → Bool) :
    sabotageCost t x y ≤ t.cost x := by
  induction t with
  | leaf => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [sabotageCost, DecisionTree.cost_node]
    split_ifs
    · omega
    · cases x i <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

theorem sabotageCost_eq_cost_of_not_distinguishes {ι β : Type*} [DecidableEq ι]
    (t : DecisionTree ι β) {x y : ι → Bool} (h : ¬ Distinguishes t x y) :
    sabotageCost t x y = t.cost x := by
  induction t with
  | leaf => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [Distinguishes, DecisionTree.queries_node, Finset.mem_insert, exists_eq_or_imp,
      not_or, not_ne_iff] at h
    obtain ⟨hxi, hrest⟩ := h
    have hneq : ¬ x i ≠ y i := not_not.mpr hxi
    simp only [sabotageCost, ite_eq_right hneq, DecisionTree.cost_node]
    cases hx : x i
    · simp only [hx, Bool.cond_false] at hrest ⊢
      rw [ih₀ hrest]
    · simp only [hx, Bool.cond_true] at hrest ⊢
      rw [ih₁ hrest]

/-- Expected sabotage complexity `RS_E(R, x, y)` of a randomized decision tree `μ` on pair
`(x, y)` (Section 5). -/
@[expose] noncomputable def expectedSabotageCost {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : ℝ :=
  μ.weights.sum fun t w ↦ w * (sabotageCost t x y : ℝ)

/-- Weighted-sum expansion of `expectedSabotageCost`. -/
theorem expectedSabotageCost_eq_sum {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    expectedSabotageCost μ x y = μ.weights.sum fun t w ↦ w * (sabotageCost t x y : ℝ) := rfl

theorem expectedSabotageCost_nonneg {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) : 0 ≤ expectedSabotageCost μ x y :=
  Finset.sum_nonneg fun t _ ↦ mul_nonneg (μ.weights_nonneg t) (Nat.cast_nonneg _)

theorem expectedSabotageCost_comm {ι β : Type*}
    (μ : RandomizedDecisionTree ι β) (x y : ι → Bool) :
    expectedSabotageCost μ x y = expectedSabotageCost μ y x := by
  simp only [expectedSabotageCost, sabotageCost_comm]

/-- Expected sabotage complexity `RS_E(g)` (Section 5): minimum nonnegative bound over zero-error
randomized decision trees `μ` for `g` of `max_{x ∈ g⁻¹(0), y ∈ g⁻¹(1)} RS_E(μ, x, y)`. -/
@[expose] noncomputable def expectedSabotageComplexity {ι : Type*}
    (g : (ι → Bool) → Bool) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι Bool,
    μ.Computes 0 g ∧ ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c}

private theorem expectedSabotageComplexity_nonempty {ι : Type*} [Finite ι]
    (g : (ι → Bool) → Bool) :
    {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι Bool,
      μ.Computes 0 g ∧
        ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c}.Nonempty := by
  obtain ⟨t, ht, -⟩ := DecisionTree.exists_computes_depth_eq_complexity g
  refine ⟨t.depth, Nat.cast_nonneg _, StdSimplex.single t,
    RandomizedDecisionTree.computes_single ht le_rfl, ?_⟩
  intro x y _ _
  rw [expectedSabotageCost, StdSimplex.weights_single, Finsupp.sum_single_index (zero_mul _),
    one_mul]
  exact_mod_cast (sabotageCost_le_cost t x y).trans (t.cost_le_depth x)

private theorem expectedSabotageComplexity_bddBelow {ι : Type*}
    (g : (ι → Bool) → Bool) :
    BddBelow {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι Bool,
      μ.Computes 0 g ∧
        ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c} :=
  ⟨0, fun _ h ↦ h.1⟩

theorem expectedSabotageComplexity_nonneg {ι : Type*} [Finite ι] (g : (ι → Bool) → Bool) :
    0 ≤ expectedSabotageComplexity g :=
  le_csInf (expectedSabotageComplexity_nonempty g) fun _ h ↦ h.1

theorem expectedSabotageComplexity_le {ι : Type*} {g : (ι → Bool) → Bool}
    {μ : RandomizedDecisionTree ι Bool} {c : ℝ} (hc0 : 0 ≤ c) (hμ : μ.Computes 0 g)
    (hc : ∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ c) :
    expectedSabotageComplexity g ≤ c :=
  csInf_le (expectedSabotageComplexity_bddBelow g) ⟨hc0, μ, hμ, hc⟩

theorem le_expectedSabotageComplexity {ι : Type*} [Finite ι] {g : (ι → Bool) → Bool} {c : ℝ}
    (h : ∀ (μ : RandomizedDecisionTree ι Bool) (d : ℝ), 0 ≤ d → μ.Computes 0 g →
      (∀ x y, g x = false → g y = true → expectedSabotageCost μ x y ≤ d) → c ≤ d) :
    c ≤ expectedSabotageComplexity g :=
  le_csInf (expectedSabotageComplexity_nonempty g) fun _ ⟨hd0, μ, hμ, hd⟩ ↦ h μ _ hd0 hμ hd

theorem expectedSabotageComplexity_eq_zero_of_isConst {ι : Type*} [Finite ι]
    {g : (ι → Bool) → Bool} (hg : Function.IsConst g) :
    expectedSabotageComplexity g = 0 := by
  refine le_antisymm ?_ (expectedSabotageComplexity_nonneg g)
  refine expectedSabotageComplexity_le le_rfl
    (μ := StdSimplex.single (DecisionTree.leaf (g fun _ ↦ false)))
    (RandomizedDecisionTree.computes_single (fun x ↦ hg _ x) le_rfl) ?_
  intro x y hx hy
  have := hg x y
  rw [hx, hy] at this
  exact Bool.noConfusion this

/-! ### Relation Query Complexity and Block Composition `f ∘ g^n` -/

/-- Randomized query complexity `R_ε(f)` of a relation `f : (ι → Bool) → S → Prop`, defined via
`Cslib.RandomizedCost.simplexComplexity`. -/
@[expose] noncomputable def relRandomizedComplexity {ι S : Type*}
    (ε : ℝ≥0) (f : (ι → Bool) → S → Prop) : ℕ :=
  (DecisionTree.randomizedCost ι S).simplexComplexity ε f

/-- Expansion of `relRandomizedComplexity` as `simplexComplexity`. -/
theorem relRandomizedComplexity_eq {ι S : Type*}
    (ε : ℝ≥0) (f : (ι → Bool) → S → Prop) :
    relRandomizedComplexity ε f = (DecisionTree.randomizedCost ι S).simplexComplexity ε f := rfl

/-- Expected randomized query complexity `R̄_ε(f)` of a relation `f : (ι → Bool) → S → Prop`. -/
@[expose] noncomputable def relExpectedRandomizedComplexity {ι S : Type*}
    (ε : ℝ≥0) (f : (ι → Bool) → S → Prop) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∃ μ : RandomizedDecisionTree ι S,
    (∀ x, StdSimplex.errorProb (fun t : DecisionTree ι S ↦ f x (t.eval x)) μ ≤ ε) ∧
      ∀ x, μ.expectedCost x ≤ c}

/-- Composition `f ∘ g^n` of an outer relation `f : (ι → Bool) → S → Prop` with an inner Boolean
function `g : (κ → Bool) → Bool`. -/
@[expose] def composeRel {ι κ S : Type*} (f : (ι → Bool) → S → Prop) (g : (κ → Bool) → Bool) :
    (ι × κ → Bool) → S → Prop :=
  fun x s ↦ f (fun i ↦ g fun j ↦ x (i, j)) s

/-- Pointwise characterization of `composeRel`. -/
theorem composeRel_iff {ι κ S : Type*} (f : (ι → Bool) → S → Prop) (g : (κ → Bool) → Bool)
    (x : ι × κ → Bool) (s : S) :
    composeRel f g x s ↔ f (fun i ↦ g fun j ↦ x (i, j)) s := Iff.rfl

/-- Composition `f ∘ g^n` of an outer function `f : (ι → Bool) → S` with an inner Boolean function
`g : (κ → Bool) → Bool`. -/
@[expose] def composeFun {ι κ S : Type*} (f : (ι → Bool) → S) (g : (κ → Bool) → Bool) :
    (ι × κ → Bool) → S :=
  fun x ↦ f fun i ↦ g fun j ↦ x (i, j)

end Papers.arxiv_2401_15352
