module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2401_12604.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pseudoexpectations, Pseudodistributions, and Collision-Freedom

This module formalizes the proof-complexity machinery of Section 4 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604):

## Main definitions

* `Conjunction`: Boolean conjunctions `C_{S,T} = ∏_{i ∈ S} x_i ∏_{j ∈ T} (1 - x_j)` with
  disjoint `S, T`, their multilinear polynomial evaluation `Conjunction.toPoly`, and
  associated partial restriction `Conjunction.toPartialAssignment`.
* `PseudoExpectation`: degree-`d` pseudoexpectation operators on `Cslib.BitString.lowDegree ℝ ι d`
  (Definition `def:pseudoexpectation`), plus `IsNonwitnessing` and `IsEpsNonwitnessing`.
* `PseudoDistribution`: locally consistent degree-`d` pseudodistributions (Section 4).
* `IsTWitnessing`, `IsCollisionFree`: `t`-witnessing families (Definition `def:witnessing-family`)
  and `(d, t, ε)`-collision-free pseudoexpectations (Definition `def:collision-free`).

## Main results

* `PseudoDistribution.toPseudoExpectation`: every degree-`d` pseudodistribution induces a
  degree-`d` pseudoexpectation operator (Lemma of Fleming–Kothari–Pitassi 2019).
* `no_pigeon_reduction_of_collisionFree`: a `(d, t, ε)`-collision-free pseudoexpectation with
  `ε < M / N` rules out depth-`d` reductions to `t-Pigeon^M_N` (Theorem `thm:psExp`).
* `sum_evalConj_le_of_tInconsistent`: any family of degree-`≤ d` conjunctions with no `t`
  jointly consistent members satisfies `∑_{C ∈ F} E[C] ≤ t - 1` under any degree-`D`
  pseudoexpectation with `D ≥ (t - 1) * d ^ 2` (Lemma `lem:decision-tree-bound`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### Conjunctions and their multilinear polynomials -/

/-- A Boolean conjunction `C_{S,T}` asserting `x_i = 1` for `i ∈ pos` and `x_j = 0` for
`j ∈ neg`, with `pos` and `neg` disjoint. -/
@[ext]
structure Conjunction (ι : Type*) where
  /-- Positively asserted variables (`x_i = true`). -/
  pos : Finset ι
  /-- Negatively asserted variables (`x_j = false`). -/
  neg : Finset ι
  /-- Positive and negative variable sets are disjoint. -/
  disj : Disjoint pos neg

instance Conjunction.instDecidableEq {ι : Type*} [DecidableEq ι] :
    DecidableEq (Conjunction ι) := fun C₁ C₂ =>
  if h : C₁.pos = C₂.pos ∧ C₁.neg = C₂.neg then
    isTrue (Conjunction.ext h.1 h.2)
  else
    isFalse fun heq => h ⟨congrArg Conjunction.pos heq, congrArg Conjunction.neg heq⟩

namespace Conjunction

variable {ι : Type*}

/-- The empty conjunction `1`. -/
@[expose] def one : Conjunction ι where
  pos := ∅
  neg := ∅
  disj := Finset.disjoint_empty_left ∅

theorem pos_one : (one : Conjunction ι).pos = ∅ := rfl
theorem neg_one : (one : Conjunction ι).neg = ∅ := rfl

/-- Variables occurring in `C`. -/
@[expose] def vars [DecidableEq ι] (C : Conjunction ι) : Finset ι :=
  C.pos ∪ C.neg

theorem vars_eq_union [DecidableEq ι] (C : Conjunction ι) : C.vars = C.pos ∪ C.neg := rfl

theorem mem_vars_iff [DecidableEq ι] (C : Conjunction ι) (i : ι) :
    i ∈ C.vars ↔ i ∈ C.pos ∨ i ∈ C.neg := Finset.mem_union

theorem vars_one [DecidableEq ι] : (one : Conjunction ι).vars = ∅ := by
  simp [vars, one]

/-- Degree (width) of a conjunction: `|pos| + |neg|`. -/
@[expose] def deg (C : Conjunction ι) : ℕ :=
  C.pos.card + C.neg.card

theorem deg_eq_add (C : Conjunction ι) : C.deg = C.pos.card + C.neg.card := rfl

theorem deg_one : (one : Conjunction ι).deg = 0 := by simp [deg, one]

theorem card_vars [DecidableEq ι] (C : Conjunction ι) : C.vars.card = C.deg := by
  unfold vars deg
  exact Finset.card_union_of_disjoint C.disj

/-- Multilinear polynomial indicator `∏_{i ∈ pos} x_i * ∏_{j ∈ neg} (1 - x_j)` over `ℝ`. -/
@[expose] def toPoly (C : Conjunction ι) : (ι → Bool) → ℝ :=
  (∏ i ∈ C.pos, fun x : ι → Bool => bitVal ℝ (x i)) *
    (∏ j ∈ C.neg, (1 - fun x : ι → Bool => bitVal ℝ (x j)))

theorem toPoly_apply (C : Conjunction ι) (x : ι → Bool) :
    C.toPoly x =
      (∏ i ∈ C.pos, bitVal ℝ (x i)) * (∏ j ∈ C.neg, (1 - bitVal ℝ (x j))) := by
  simp [toPoly]

/-- Partial assignment `ρ(C)` corresponding to `C`. -/
@[expose] def toPartialAssignment [DecidableEq ι] (C : Conjunction ι) : PartialAssignment ι :=
  fun i => if i ∈ C.pos then some true else if i ∈ C.neg then some false else none

theorem toPartialAssignment_apply [DecidableEq ι] (C : Conjunction ι) (i : ι) :
    C.toPartialAssignment i =
      if i ∈ C.pos then some true else if i ∈ C.neg then some false else none := rfl

/-- Truth predicate: `x` satisfies conjunction `C`. -/
@[expose] def Satisfies (C : Conjunction ι) (x : ι → Bool) : Prop :=
  (∀ i ∈ C.pos, x i = true) ∧ (∀ j ∈ C.neg, x j = false)

theorem satisfies_iff (C : Conjunction ι) (x : ι → Bool) :
    C.Satisfies x ↔ (∀ i ∈ C.pos, x i = true) ∧ (∀ j ∈ C.neg, x j = false) := Iff.rfl

theorem satisfies_iff_agrees [DecidableEq ι] (C : Conjunction ι) (x : ι → Bool) :
    C.Satisfies x ↔ C.toPartialAssignment.Agrees x := by
  unfold Satisfies PartialAssignment.Agrees toPartialAssignment
  constructor
  · rintro ⟨hpos, hneg⟩ i b hi
    by_cases hp : i ∈ C.pos
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hi
      rw [← hi, hpos i hp]
    · simp only [hp, ↓reduceIte] at hi
      by_cases hn : i ∈ C.neg
      · simp only [hn, ↓reduceIte, Option.some.injEq] at hi
        rw [← hi, hneg i hn]
      · simp [hn] at hi
  · intro h
    refine ⟨fun i hi => h i true (by simp [hi]), fun j hj => ?_⟩
    have hnot : j ∉ C.pos := Finset.disjoint_right.mp C.disj hj
    exact h j false (by simp [hnot, hj])

instance instDecidableSatisfies (C : Conjunction ι) (x : ι → Bool) : Decidable (C.Satisfies x) :=
  inferInstanceAs (Decidable ((∀ i ∈ C.pos, x i = true) ∧ (∀ j ∈ C.neg, x j = false)))

theorem toPoly_eq_ite (C : Conjunction ι) (x : ι → Bool) :
    C.toPoly x = if C.Satisfies x then (1 : ℝ) else 0 := by
  rw [toPoly_apply]
  by_cases hs : C.Satisfies x
  · simp only [hs, ↓reduceIte]
    have h1 : ∏ i ∈ C.pos, bitVal ℝ (x i) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [bitVal, hs.1 i hi]
    have h2 : ∏ j ∈ C.neg, (1 - bitVal ℝ (x j)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [bitVal, hs.2 j hj]
    rw [h1, h2, mul_one]
  · simp only [hs, ↓reduceIte]
    unfold Satisfies at hs
    push Not at hs
    by_cases hpos : ∀ i ∈ C.pos, x i = true
    · obtain ⟨j, hj, hxj⟩ := hs hpos
      have hxj' : x j = true := by cases h : x j <;> simp_all
      have h2 : ∏ k ∈ C.neg, (1 - bitVal ℝ (x k)) = 0 :=
        Finset.prod_eq_zero hj (by simp [bitVal, hxj'])
      rw [h2, mul_zero]
    · push Not at hpos
      obtain ⟨i, hi, hxi⟩ := hpos
      have hxi' : x i = false := by cases h : x i <;> simp_all
      have h1 : ∏ k ∈ C.pos, bitVal ℝ (x k) = 0 :=
        Finset.prod_eq_zero hi (by simp [bitVal, hxi'])
      rw [h1, zero_mul]

theorem toPoly_mem_lowDegree (C : Conjunction ι) :
    C.toPoly ∈ lowDegree ℝ ι C.deg := by
  unfold toPoly deg
  have h1 : (∏ i ∈ C.pos, fun x : ι → Bool => bitVal ℝ (x i)) ∈ lowDegree ℝ ι C.pos.card := by
    simpa only [mul_one] using
      prod_mem_lowDegree (R := ℝ) C.pos (a := 1) (fun i _ => bitVal_mem_lowDegree (R := ℝ) i)
  have h2 : (∏ j ∈ C.neg, (1 - fun x : ι → Bool => bitVal ℝ (x j))) ∈
      lowDegree ℝ ι C.neg.card := by
    simpa only [mul_one] using
      prod_mem_lowDegree (R := ℝ) C.neg (a := 1)
        (fun j _ => one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j))
  exact mul_mem_lowDegree h1 h2

theorem toPoly_one : (one : Conjunction ι).toPoly = 1 := by
  funext x; simp [one, toPoly_apply]

/-- Two conjunctions are consistent if neither sets a variable oppositely to the other. -/
@[expose] def Consistent (C₁ C₂ : Conjunction ι) : Prop :=
  Disjoint C₁.pos C₂.neg ∧ Disjoint C₁.neg C₂.pos

theorem consistent_iff (C₁ C₂ : Conjunction ι) :
    C₁.Consistent C₂ ↔ Disjoint C₁.pos C₂.neg ∧ Disjoint C₁.neg C₂.pos := Iff.rfl

theorem consistent_one_left (C : Conjunction ι) : one.Consistent C :=
  ⟨Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

theorem consistent_symm {C₁ C₂ : Conjunction ι} (h : C₁.Consistent C₂) : C₂.Consistent C₁ :=
  ⟨h.2.symm, h.1.symm⟩

theorem consistent_self (C : Conjunction ι) : C.Consistent C :=
  ⟨C.disj, C.disj.symm⟩

/-- Product (merge) of two consistent conjunctions. -/
@[expose] def merge [DecidableEq ι] (C₁ C₂ : Conjunction ι) (h : C₁.Consistent C₂) :
    Conjunction ι where
  pos := C₁.pos ∪ C₂.pos
  neg := C₁.neg ∪ C₂.neg
  disj := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_union_right]; exact ⟨C₁.disj, h.1⟩
    · rw [Finset.disjoint_union_right]; exact ⟨h.2.symm, C₂.disj⟩

theorem pos_merge [DecidableEq ι] (C₁ C₂ : Conjunction ι) (h : C₁.Consistent C₂) :
    (C₁.merge C₂ h).pos = C₁.pos ∪ C₂.pos := rfl

theorem neg_merge [DecidableEq ι] (C₁ C₂ : Conjunction ι) (h : C₁.Consistent C₂) :
    (C₁.merge C₂ h).neg = C₁.neg ∪ C₂.neg := rfl

theorem merge_one_left [DecidableEq ι] (C : Conjunction ι) (h : one.Consistent C) :
    one.merge C h = C := by
  ext v <;> simp [merge, one]

theorem toPoly_merge [DecidableEq ι] (C₁ C₂ : Conjunction ι) (h : C₁.Consistent C₂) :
    (C₁.merge C₂ h).toPoly = C₁.toPoly * C₂.toPoly := by
  funext x
  simp only [Pi.mul_apply, toPoly_eq_ite]
  by_cases h1 : C₁.Satisfies x <;> by_cases h2 : C₂.Satisfies x
  · have hm : (C₁.merge C₂ h).Satisfies x := by
      refine ⟨fun i hi => ?_, fun j hj => ?_⟩
      · rcases Finset.mem_union.mp hi with hi | hi
        · exact h1.1 i hi
        · exact h2.1 i hi
      · rcases Finset.mem_union.mp hj with hj | hj
        · exact h1.2 j hj
        · exact h2.2 j hj
    simp [h1, h2, hm]
  · have hm : ¬ (C₁.merge C₂ h).Satisfies x := fun hm =>
      h2 ⟨fun i hi => hm.1 i (Finset.mem_union_right _ hi),
          fun j hj => hm.2 j (Finset.mem_union_right _ hj)⟩
    simp [h1, h2, hm]
  · have hm : ¬ (C₁.merge C₂ h).Satisfies x := fun hm =>
      h1 ⟨fun i hi => hm.1 i (Finset.mem_union_left _ hi),
          fun j hj => hm.2 j (Finset.mem_union_left _ hj)⟩
    simp [h1, h2, hm]
  · have hm : ¬ (C₁.merge C₂ h).Satisfies x := fun hm =>
      h1 ⟨fun i hi => hm.1 i (Finset.mem_union_left _ hi),
          fun j hj => hm.2 j (Finset.mem_union_left _ hj)⟩
    simp [h1, h2, hm]

theorem toPoly_mul_eq_zero_of_not_consistent {C₁ C₂ : Conjunction ι}
    (h : ¬ C₁.Consistent C₂) :
    C₁.toPoly * C₂.toPoly = 0 := by
  funext x
  simp only [Pi.mul_apply, Pi.zero_apply, toPoly_eq_ite]
  by_cases h1 : C₁.Satisfies x
  · by_cases h2 : C₂.Satisfies x
    · exfalso; apply h
      refine ⟨Finset.disjoint_left.mpr fun i hi1 hi2 => ?_,
              Finset.disjoint_left.mpr fun i hi1 hi2 => ?_⟩
      · have := (h1.1 i hi1).symm.trans (h2.2 i hi2); cases this
      · have := (h1.2 i hi1).symm.trans (h2.1 i hi2); cases this
    · simp [h1, h2]
  · simp [h1]

theorem deg_merge_le [DecidableEq ι] (C₁ C₂ : Conjunction ι) (h : C₁.Consistent C₂) :
    (C₁.merge C₂ h).deg ≤ C₁.deg + (C₂.vars \ C₁.vars).card := by
  rw [← card_vars, ← card_vars]
  have hunion : (C₁.merge C₂ h).vars = C₁.vars ∪ (C₂.vars \ C₁.vars) := by
    ext i
    simp [vars, merge]
    tauto
  rw [hunion]
  exact Finset.card_union_le _ _

/-- Extend a conjunction `C` with literal `(i, b)` when `i ∉ C.vars`. -/
@[expose] def extend [DecidableEq ι] (C : Conjunction ι) (i : ι) (b : Bool)
    (hi : i ∉ C.vars) : Conjunction ι where
  pos := if b then insert i C.pos else C.pos
  neg := if b then C.neg else insert i C.neg
  disj := by
    have hnp : i ∉ C.pos := fun h => hi (Finset.mem_union_left _ h)
    have hnn : i ∉ C.neg := fun h => hi (Finset.mem_union_right _ h)
    cases b
    · simpa [Finset.disjoint_insert_right] using ⟨hnp, C.disj⟩
    · simpa [Finset.disjoint_insert_left] using ⟨hnn, C.disj⟩

theorem deg_extend [DecidableEq ι] (C : Conjunction ι) (i : ι) (b : Bool) (hi : i ∉ C.vars) :
    (C.extend i b hi).deg = C.deg + 1 := by
  have hnp : i ∉ C.pos := fun h => hi (Finset.mem_union_left _ h)
  have hnn : i ∉ C.neg := fun h => hi (Finset.mem_union_right _ h)
  cases b <;> simp [extend, deg, Finset.card_insert_of_notMem hnp,
    Finset.card_insert_of_notMem hnn] <;> omega

theorem vars_extend [DecidableEq ι] (C : Conjunction ι) (i : ι) (b : Bool) (hi : i ∉ C.vars) :
    (C.extend i b hi).vars = insert i C.vars := by
  cases b <;> ext j <;> simp [extend, vars]

theorem pos_extend_true [DecidableEq ι] (C : Conjunction ι) (i : ι) (hi : i ∉ C.vars) :
    (C.extend i true hi).pos = insert i C.pos := rfl

theorem neg_extend_true [DecidableEq ι] (C : Conjunction ι) (i : ι) (hi : i ∉ C.vars) :
    (C.extend i true hi).neg = C.neg := rfl

theorem pos_extend_false [DecidableEq ι] (C : Conjunction ι) (i : ι) (hi : i ∉ C.vars) :
    (C.extend i false hi).pos = C.pos := rfl

theorem neg_extend_false [DecidableEq ι] (C : Conjunction ι) (i : ι) (hi : i ∉ C.vars) :
    (C.extend i false hi).neg = insert i C.neg := rfl

theorem toPoly_extend_add [DecidableEq ι] (C : Conjunction ι) (i : ι) (hi : i ∉ C.vars) :
    (C.extend i false hi).toPoly + (C.extend i true hi).toPoly = C.toPoly := by
  funext x
  simp only [Pi.add_apply, toPoly_eq_ite]
  by_cases hs : C.Satisfies x
  · cases hxi : x i
    · have h0 : (C.extend i false hi).Satisfies x := by
        refine ⟨hs.1, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hxi
        · exact hs.2 j hj
      have h1 : ¬ (C.extend i true hi).Satisfies x := fun h => by
        have := h.1 i (Finset.mem_insert_self i C.pos); rw [hxi] at this; cases this
      simp [hs, h0, h1]
    · have h1 : (C.extend i true hi).Satisfies x := by
        refine ⟨fun j hj => ?_, hs.2⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hxi
        · exact hs.1 j hj
      have h0 : ¬ (C.extend i false hi).Satisfies x := fun h => by
        have := h.2 i (Finset.mem_insert_self i C.neg); rw [hxi] at this; cases this
      simp [hs, h0, h1]
  · have h0 : ¬ (C.extend i false hi).Satisfies x := fun h =>
      hs ⟨h.1, fun j hj => h.2 j (Finset.mem_insert_of_mem hj)⟩
    have h1 : ¬ (C.extend i true hi).Satisfies x := fun h =>
      hs ⟨fun j hj => h.1 j (Finset.mem_insert_of_mem hj), h.2⟩
    simp [hs, h0, h1]

/-- Joint consistency of a finite set of conjunctions. -/
@[expose] def JointlyConsistent (S : Finset (Conjunction ι)) : Prop :=
  ∀ C₁ ∈ S, ∀ C₂ ∈ S, C₁.Consistent C₂

/-- Merge a jointly consistent finite set of conjunctions into one conjunction. -/
@[expose] def mergeFinset [DecidableEq ι] (S : Finset (Conjunction ι))
    (hS : JointlyConsistent S) : Conjunction ι where
  pos := S.biUnion Conjunction.pos
  neg := S.biUnion Conjunction.neg
  disj := by
    rw [Finset.disjoint_biUnion_left]
    intro C₁ hC₁
    rw [Finset.disjoint_biUnion_right]
    intro C₂ hC₂
    exact (hS C₁ hC₁ C₂ hC₂).1

theorem pos_mergeFinset [DecidableEq ι] (S : Finset (Conjunction ι)) (hS : JointlyConsistent S) :
    (mergeFinset S hS).pos = S.biUnion Conjunction.pos := rfl

theorem neg_mergeFinset [DecidableEq ι] (S : Finset (Conjunction ι)) (hS : JointlyConsistent S) :
    (mergeFinset S hS).neg = S.biUnion Conjunction.neg := rfl

theorem satisfies_mergeFinset_iff [DecidableEq ι] (S : Finset (Conjunction ι))
    (hS : JointlyConsistent S) (x : ι → Bool) :
    (mergeFinset S hS).Satisfies x ↔ ∀ C ∈ S, C.Satisfies x := by
  simp only [Satisfies, mergeFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨hp, hn⟩ C hC
    exact ⟨fun i hi => hp i ⟨C, hC, hi⟩, fun j hj => hn j ⟨C, hC, hj⟩⟩
  · intro h
    exact ⟨fun i ⟨C, hC, hi⟩ => (h C hC).1 i hi, fun j ⟨C, hC, hj⟩ => (h C hC).2 j hj⟩

/-- A conjunction `C` witnesses a solution of `R` if some fixed output `o` is valid on every
assignment satisfying `C`. -/
@[expose] def Witnesses {O : Type*} (R : QueryRel ι O) (C : Conjunction ι) : Prop :=
  ∃ o : O, ∀ x : ι → Bool, C.Satisfies x → R x o

end Conjunction

/-! ### Degree-`d` Pseudoexpectations (Definition `def:pseudoexpectation`) -/

/-- A degree-`d` pseudoexpectation operator on `Cslib.BitString.lowDegree ℝ ι d`
(Definition `def:pseudoexpectation`). -/
structure PseudoExpectation (ι : Type*) (d : ℕ) where
  /-- Linear functional on multilinear polynomials of degree at most `d`. -/
  toLinearMap : lowDegree ℝ ι d →ₗ[ℝ] ℝ
  /-- Normalization: `E[1] = 1`. -/
  normalized : toLinearMap ⟨1, one_mem_lowDegree d⟩ = 1
  /-- Nonnegativity on every conjunction of degree at most `d`. -/
  nonneg : ∀ (C : Conjunction ι) (hC : C.deg ≤ d),
    0 ≤ toLinearMap ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩

namespace PseudoExpectation

variable {ι O : Type*} {d : ℕ}

/-- Evaluate a pseudoexpectation on a conjunction `C` of degree `≤ d`. -/
@[expose] def evalConj (E : PseudoExpectation ι d) (C : Conjunction ι) (hC : C.deg ≤ d) : ℝ :=
  E.toLinearMap ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩

theorem evalConj_eq (E : PseudoExpectation ι d) (C : Conjunction ι) (hC : C.deg ≤ d) :
    E.evalConj C hC = E.toLinearMap ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩ := rfl

theorem evalConj_nonneg (E : PseudoExpectation ι d) (C : Conjunction ι) (hC : C.deg ≤ d) :
    0 ≤ E.evalConj C hC :=
  E.nonneg C hC

theorem evalConj_one (E : PseudoExpectation ι d) :
    E.evalConj Conjunction.one (by simp [Conjunction.one, Conjunction.deg]) = 1 := by
  unfold evalConj
  have heq : (⟨Conjunction.one.toPoly,
      lowDegree_mono (by simp [Conjunction.one, Conjunction.deg])
        Conjunction.one.toPoly_mem_lowDegree⟩ : lowDegree ℝ ι d) =
      ⟨1, one_mem_lowDegree d⟩ := by
    ext x; simp [Conjunction.toPoly_one]
  rw [heq, E.normalized]

theorem evalConj_extend_add [DecidableEq ι] (E : PseudoExpectation ι d) (C : Conjunction ι)
    (i : ι) (hi : i ∉ C.vars) (hC : C.deg + 1 ≤ d) :
    E.evalConj (C.extend i false hi) (by rw [C.deg_extend]; exact hC) +
      E.evalConj (C.extend i true hi) (by rw [C.deg_extend]; exact hC) =
      E.evalConj C (by omega) := by
  unfold evalConj
  rw [← map_add]
  congr 1
  ext x
  exact congrFun (C.toPoly_extend_add i hi) x

theorem evalConj_congr (E : PseudoExpectation ι d) {C₁ C₂ : Conjunction ι}
    (h : C₁ = C₂) (h₁ : C₁.deg ≤ d) (h₂ : C₂.deg ≤ d) :
    E.evalConj C₁ h₁ = E.evalConj C₂ h₂ := by
  subst h; rfl

/-- Evaluating a pseudoexpectation on `C₁ * C₂` equals `0` if `C₁, C₂` are inconsistent,
and equals `E[C₁.merge C₂]` if consistent. -/
@[expose] noncomputable def evalProd [DecidableEq ι] (E : PseudoExpectation ι d)
    (C₁ C₂ : Conjunction ι)
    (hdeg : ∀ h : C₁.Consistent C₂, (C₁.merge C₂ h).deg ≤ d) : ℝ :=
  by
    classical
    exact if h : C₁.Consistent C₂ then E.evalConj (C₁.merge C₂ h) (hdeg h) else 0

theorem evalProd_of_consistent [DecidableEq ι] (E : PseudoExpectation ι d)
    (C₁ C₂ : Conjunction ι) (hdeg : ∀ h : C₁.Consistent C₂, (C₁.merge C₂ h).deg ≤ d)
    (h : C₁.Consistent C₂) :
    E.evalProd C₁ C₂ hdeg = E.evalConj (C₁.merge C₂ h) (hdeg h) := by
  classical
  unfold evalProd; simp only [h, ↓reduceDIte]

theorem evalProd_of_not_consistent [DecidableEq ι] (E : PseudoExpectation ι d)
    (C₁ C₂ : Conjunction ι) (hdeg : ∀ h : C₁.Consistent C₂, (C₁.merge C₂ h).deg ≤ d)
    (h : ¬ C₁.Consistent C₂) :
    E.evalProd C₁ C₂ hdeg = 0 := by
  classical
  unfold evalProd; simp only [h, ↓reduceDIte]

theorem evalProd_extend_add [DecidableEq ι] (E : PseudoExpectation ι d)
    (C_u C : Conjunction ι) (i : ι) (hi : i ∉ C_u.vars)
    (h0 : ∀ h : (C_u.extend i false hi).Consistent C, ((C_u.extend i false hi).merge C h).deg ≤ d)
    (h1 : ∀ h : (C_u.extend i true hi).Consistent C, ((C_u.extend i true hi).merge C h).deg ≤ d)
    (hu : ∀ h : C_u.Consistent C, (C_u.merge C h).deg ≤ d) :
    E.evalProd (C_u.extend i false hi) C h0 + E.evalProd (C_u.extend i true hi) C h1 =
      E.evalProd C_u C hu := by
  classical
  unfold evalProd
  by_cases hCu : C_u.Consistent C
  · simp only [hCu, ↓reduceDIte]
    by_cases hiC : i ∈ C.vars
    · rcases Finset.mem_union.mp hiC with hip | hin
      · have hnot0 : ¬ (C_u.extend i false hi).Consistent C := fun hc =>
          Finset.disjoint_left.mp hc.2 (by simp [Conjunction.extend]) hip
        have hok1 : (C_u.extend i true hi).Consistent C := by
          refine ⟨?_, hCu.2⟩
          rw [Conjunction.extend]; simp only [↓reduceIte, Finset.disjoint_insert_left]
          exact ⟨Finset.disjoint_left.mp C.disj hip, hCu.1⟩
        simp only [hnot0, hok1, ↓reduceDIte, zero_add]
        have hmeq : (C_u.extend i true hi).merge C hok1 = C_u.merge C hCu := by
          ext j
          · simp only [Conjunction.merge, Conjunction.extend, ↓reduceIte,
              Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ((rfl | h) | h)
              · exact Or.inr hip
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
          · simp only [Conjunction.merge, Conjunction.extend, ↓reduceIte]
        exact E.evalConj_congr hmeq _ _
      · have hnot1 : ¬ (C_u.extend i true hi).Consistent C := fun hc =>
          Finset.disjoint_left.mp hc.1 (by simp [Conjunction.extend]) hin
        have hok0 : (C_u.extend i false hi).Consistent C := by
          refine ⟨hCu.1, ?_⟩
          rw [Conjunction.extend]; simp only [Bool.false_eq_true, ↓reduceIte,
            Finset.disjoint_insert_left]
          exact ⟨Finset.disjoint_right.mp C.disj hin, hCu.2⟩
        simp only [hok0, hnot1, ↓reduceDIte, add_zero]
        have hmeq : (C_u.extend i false hi).merge C hok0 = C_u.merge C hCu := by
          ext j
          · simp only [Conjunction.merge, Conjunction.extend, Bool.false_eq_true, ↓reduceIte]
          · simp only [Conjunction.merge, Conjunction.extend, Bool.false_eq_true, ↓reduceIte,
              Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ((rfl | h) | h)
              · exact Or.inr hin
              · exact Or.inl h
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
        exact E.evalConj_congr hmeq _ _
    · have hni : i ∉ (C_u.merge C hCu).vars := by
        simp only [Conjunction.vars, Conjunction.merge, Finset.mem_union]
        intro hmem
        rcases hmem with (h | h) | (h | h)
        · exact hi (Finset.mem_union_left _ h)
        · exact hiC (Finset.mem_union_left _ h)
        · exact hi (Finset.mem_union_right _ h)
        · exact hiC (Finset.mem_union_right _ h)
      have hok0 : (C_u.extend i false hi).Consistent C := by
        refine ⟨hCu.1, ?_⟩
        rw [Conjunction.extend]; simp only [Bool.false_eq_true, ↓reduceIte,
          Finset.disjoint_insert_left]
        exact ⟨fun hp => hiC (Finset.mem_union_left _ hp), hCu.2⟩
      have hok1 : (C_u.extend i true hi).Consistent C := by
        refine ⟨?_, hCu.2⟩
        rw [Conjunction.extend]; simp only [↓reduceIte, Finset.disjoint_insert_left]
        exact ⟨fun hn => hiC (Finset.mem_union_right _ hn), hCu.1⟩
      simp only [hok0, hok1, ↓reduceDIte]
      have hm0 : (C_u.extend i false hi).merge C hok0 = (C_u.merge C hCu).extend i false hni := by
        ext j <;> simp [Conjunction.merge, Conjunction.extend]
      have hm1 : (C_u.extend i true hi).merge C hok1 = (C_u.merge C hCu).extend i true hni := by
        ext j <;> simp [Conjunction.merge, Conjunction.extend]
      have hdeg1 : (C_u.merge C hCu).deg + 1 ≤ d := by
        have := h0 hok0
        rw [hm0, Conjunction.deg_extend] at this
        exact this
      have hadd := E.evalConj_extend_add (C_u.merge C hCu) i hni hdeg1
      rw [E.evalConj_congr hm0 _ _, E.evalConj_congr hm1 _ _]
      exact hadd
  · have hnot0 : ¬ (C_u.extend i false hi).Consistent C := fun hc => hCu
      ⟨hc.1, Finset.disjoint_of_subset_left (by simp [Conjunction.extend]) hc.2⟩
    have hnot1 : ¬ (C_u.extend i true hi).Consistent C := fun hc => hCu
      ⟨Finset.disjoint_of_subset_left (by simp [Conjunction.extend]) hc.1, hc.2⟩
    simp only [hnot0, hnot1, hCu, ↓reduceDIte, add_zero]

/-- `E` is `R`-nonwitnessing if `E[C] = 0` for every degree-`≤ d` conjunction witnessing `R`. -/
@[expose] def IsNonwitnessing (R : QueryRel ι O) (E : PseudoExpectation ι d) : Prop :=
  ∀ (C : Conjunction ι) (hC : C.deg ≤ d), C.Witnesses R → E.evalConj C hC = 0

/-- `E` is `ε`-nonwitnessing for `R` if `E[C] ≤ ε` for every degree-`≤ d` conjunction
witnessing `R` (Section 6.1). -/
@[expose] def IsEpsNonwitnessing (R : QueryRel ι O) (ε : ℝ) (E : PseudoExpectation ι d) : Prop :=
  ∀ (C : Conjunction ι) (hC : C.deg ≤ d), C.Witnesses R → E.evalConj C hC ≤ ε

end PseudoExpectation

/-! ### Degree-`d` Pseudodistributions and the Fleming–Kothari–Pitassi Lemma -/

/-- A degree-`d` pseudodistribution over Boolean variables `ι` (Section 4): a family of
probability distributions `dist S hS` on `{i : ι // i ∈ S} → Bool` for all `|S| ≤ d`, consistent
under marginalization. -/
structure PseudoDistribution (ι : Type*) [DecidableEq ι] (d : ℕ) where
  /-- Local distribution on assignments to `S` for each `|S| ≤ d`. -/
  dist : ∀ (S : Finset ι), S.card ≤ d → ({i : ι // i ∈ S} → Bool) → ℝ
  /-- Every probability is nonnegative. -/
  nonneg : ∀ S hS a, 0 ≤ dist S hS a
  /-- Probabilities sum to 1 on each `S`. -/
  sum_one : ∀ S hS, ∑ a : {i : ι // i ∈ S} → Bool, dist S hS a = 1
  /-- Marginalization consistency for `T ⊆ S`. -/
  marginal : ∀ (S : Finset ι) (hS : S.card ≤ d) (T : Finset ι) (hTS : T ⊆ S)
    (b : {i : ι // i ∈ T} → Bool),
    ∑ a ∈ Finset.univ.filter (fun a : {i : ι // i ∈ S} → Bool =>
      ∀ t : {i : ι // i ∈ T}, a ⟨t.1, hTS t.2⟩ = b t),
      dist S hS a = dist T ((Finset.card_le_card hTS).trans hS) b

/-- Monomials of degree `≤ d` are linearly independent in `(ι → Bool) → ℝ`. -/
theorem linearIndependent_monomial {ι : Type*} (d : ℕ) :
    LinearIndependent ℝ (fun S : {S : Finset ι // S.card ≤ d} => monomial ℝ S.1) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum
  have hstrong : ∀ k, ∀ S ∈ s, S.1.card = k → g S = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro S hSs hScard
      let xS : ι → Bool := fun i => decide (i ∈ S.1)
      have heval := congrFun hsum xS
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
      have hterm : ∀ T ∈ s, g T * monomial ℝ T.1 xS = if T = S then g S else 0 := by
        intro T hTs
        by_cases hTS : T = S
        · subst hTS
          have hm : monomial ℝ T.1 xS = 1 := by
            rw [monomial_apply]
            simp [xS]
          simp [hm]
        · simp only [hTS, ↓reduceIte]
          by_cases hsub : T.1 ⊆ S.1
          · have hlt : T.1.card < k := by
              rw [← hScard]
              exact Finset.card_lt_card (lt_of_le_of_ne hsub (fun heq => hTS (Subtype.ext heq)))
            rw [ih T.1.card hlt T hTs rfl, zero_mul]
          · have hm : monomial ℝ T.1 xS = 0 := by
              rw [monomial_apply]
              obtain ⟨i, hiT, hiS⟩ := Finset.not_subset.mp hsub
              have hnot : ¬ ∀ j ∈ T.1, xS j = true := fun h => by
                have := h i hiT; simp [xS, hiS] at this
              simp only [hnot, ↓reduceIte]
            rw [hm, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s S] at heval
      simpa [hSs] using heval
  intro S hSs
  exact hstrong S.1.card S hSs rfl

/-- The monomials `{monomial ℝ S | S.card ≤ d}` form a basis of `lowDegree ℝ ι d`. -/
noncomputable def lowDegreeBasis {ι : Type*} (d : ℕ) :
    Module.Basis {S : Finset ι // S.card ≤ d} ℝ (lowDegree ℝ ι d) :=
  Module.Basis.mk
    (v := fun S : {S : Finset ι // S.card ≤ d} =>
      ⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩)
    (by
      have hli := linearIndependent_monomial (ι := ι) d
      exact LinearIndependent.of_comp (lowDegree ℝ ι d).subtype hli)
    (by
      intro ⟨f, hf⟩ _
      have hspan : Submodule.span ℝ (Set.range fun S : {S : Finset ι // S.card ≤ d} =>
          (⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩ : lowDegree ℝ ι d)) = ⊤ := by
        rw [eq_top_iff]
        intro ⟨p, hp⟩ _
        unfold lowDegree at hp
        refine Submodule.span_induction (p := fun q hq =>
          (⟨q, hq⟩ : lowDegree ℝ ι d) ∈ Submodule.span ℝ (Set.range fun S :
            {S : Finset ι // S.card ≤ d} =>
            (⟨monomial ℝ S.1, monomial_mem_lowDegree S.2⟩ : lowDegree ℝ ι d))) ?_ ?_ ?_ ?_ hp
        · rintro q ⟨S, hSd, rfl⟩
          exact Submodule.subset_span ⟨⟨S, hSd⟩, rfl⟩
        · exact Submodule.zero_mem _
        · intro x y hx hy ihx ihy
          exact Submodule.add_mem _ ihx ihy
        · intro a x hx ihx
          exact Submodule.smul_mem _ a ihx
      rw [hspan]; trivial)

/-- Helper evaluating the linear map constructed from a pseudodistribution `D` on any conjunction
`C` of degree `≤ d`. -/
private theorem PseudoDistribution.constr_conj_eq {ι : Type*} [DecidableEq ι] {d : ℕ}
    (D : PseudoDistribution ι d) (C : Conjunction ι) (hC : C.deg ≤ d) :
    (lowDegreeBasis d).constr ℝ (fun S => D.dist S.1 S.2 (fun _ => true))
        ⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩ =
      D.dist C.vars (by rw [C.card_vars]; exact hC) (fun i => decide (i.1 ∈ C.pos)) := by
  let V := C.vars
  have hVd : V.card ≤ d := by rw [C.card_vars]; exact hC
  have hdeg_sub : ∀ A ∈ C.neg.powerset, (C.pos ∪ A).card ≤ d := by
    intro A hA
    have hsub : A ⊆ C.neg := Finset.mem_powerset.mp hA
    calc (C.pos ∪ A).card ≤ C.pos.card + A.card := Finset.card_union_le _ _
      _ ≤ C.pos.card + C.neg.card := Nat.add_le_add_left (Finset.card_le_card hsub) _
      _ ≤ d := hC
  have hexpand : (⟨C.toPoly, lowDegree_mono hC C.toPoly_mem_lowDegree⟩ : lowDegree ℝ ι d) =
      ∑ A ∈ C.neg.powerset.attach,
        ((-1 : ℝ) ^ A.1.card) •
          lowDegreeBasis d ⟨C.pos ∪ A.1, hdeg_sub A.1 A.2⟩ := by
    ext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, lowDegreeBasis, Module.Basis.mk_apply]
    rw [Conjunction.toPoly_apply]
    have hneg : ∏ j ∈ C.neg, (1 - bitVal ℝ (x j)) =
        ∑ A ∈ C.neg.powerset, (-1 : ℝ) ^ A.card * ∏ j ∈ A, bitVal ℝ (x j) := by
      have h1 := Finset.prod_one_add (f := fun j => - bitVal ℝ (x j)) C.neg
      have h2 : (∏ j ∈ C.neg, (1 - bitVal ℝ (x j))) =
          ∏ j ∈ C.neg, (1 + (- bitVal ℝ (x j))) :=
        Finset.prod_congr rfl fun j _ => sub_eq_add_neg _ _
      rw [h2, h1]
      refine Finset.sum_congr rfl fun A _ => by rw [Finset.prod_neg]
    rw [hneg, Finset.mul_sum, ← Finset.sum_attach C.neg.powerset]
    refine Finset.sum_congr rfl fun ⟨A, hA⟩ _ => ?_
    have hsub : A ⊆ C.neg := Finset.mem_powerset.mp hA
    have hdisj : Disjoint C.pos A := Disjoint.mono_right hsub C.disj
    have hmon : monomial ℝ (C.pos ∪ A) x =
        (∏ i ∈ C.pos, bitVal ℝ (x i)) * (∏ j ∈ A, bitVal ℝ (x j)) := by
      rw [monomial_apply, ← Finset.prod_union hdisj]
      split_ifs with hall
      · symm
        exact Finset.prod_eq_one fun i hi => by simp [bitVal, hall i hi]
      · push Not at hall
        obtain ⟨i, hi, hxi⟩ := hall
        have hxi' : x i = false := by cases h : x i <;> simp_all
        symm
        exact Finset.prod_eq_zero hi (by simp [bitVal, hxi'])
    rw [hmon]; ring
  rw [hexpand, map_sum]
  simp only [map_smul, Module.Basis.constr_basis, smul_eq_mul]
  have hmarg : ∀ A : {A // A ∈ C.neg.powerset},
      D.dist (C.pos ∪ A.1) (hdeg_sub A.1 A.2) (fun _ => true) =
        ∑ a : {i : ι // i ∈ V} → Bool,
          if (∀ i (hi : i ∈ C.pos ∪ A.1), a ⟨i, Finset.union_subset_union_right
            (Finset.mem_powerset.mp A.2) hi⟩ = true)
          then D.dist V hVd a else 0 := by
    intro ⟨A, hA⟩
    have hsub : C.pos ∪ A ⊆ V :=
      Finset.union_subset_union_right (Finset.mem_powerset.mp hA)
    have hm := D.marginal V hVd (C.pos ∪ A) hsub (fun _ => true)
    rw [← hm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hiff : (∀ t : {i : ι // i ∈ C.pos ∪ A}, a ⟨t.1, hsub t.2⟩ = true) ↔
        (∀ i (hi : i ∈ C.pos ∪ A), a ⟨i, hsub hi⟩ = true) :=
      ⟨fun h i hi => h ⟨i, hi⟩, fun h ⟨i, hi⟩ => h i hi⟩
    exact if_congr hiff rfl rfl
  have hsum_eq :
      ∑ A ∈ C.neg.powerset.attach,
        (-1 : ℝ) ^ A.1.card * D.dist (C.pos ∪ A.1) (hdeg_sub A.1 A.2) (fun _ => true) =
      ∑ a : {i : ι // i ∈ V} → Bool,
        if a = (fun i : {i : ι // i ∈ V} => decide (i.1 ∈ C.pos)) then D.dist V hVd a else 0 := by
    calc ∑ A ∈ C.neg.powerset.attach,
            (-1 : ℝ) ^ A.1.card * D.dist (C.pos ∪ A.1) (hdeg_sub A.1 A.2) (fun _ => true)
        = ∑ A ∈ C.neg.powerset.attach, ∑ a : {i : ι // i ∈ V} → Bool,
            (-1 : ℝ) ^ A.1.card *
              (if (∀ i (hi : i ∈ C.pos ∪ A.1),
                a ⟨i, Finset.union_subset_union_right (Finset.mem_powerset.mp A.2)
                  hi⟩ = true) then D.dist V hVd a else 0) := by
          refine Finset.sum_congr rfl fun A _ => by rw [hmarg A, Finset.mul_sum]
      _ = ∑ a : {i : ι // i ∈ V} → Bool, ∑ A ∈ C.neg.powerset.attach,
            (-1 : ℝ) ^ A.1.card *
              (if (∀ i (hi : i ∈ C.pos ∪ A.1),
                a ⟨i, Finset.union_subset_union_right (Finset.mem_powerset.mp A.2)
                  hi⟩ = true) then D.dist V hVd a else 0) :=
          Finset.sum_comm
      _ = ∑ a : {i : ι // i ∈ V} → Bool,
            if a = (fun i : {i : ι // i ∈ V} => decide (i.1 ∈ C.pos))
            then D.dist V hVd a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          let x_a : ι → Bool := fun i => if h : i ∈ V then a ⟨i, h⟩ else false
          have hinner :
              ∑ A ∈ C.neg.powerset.attach,
                (-1 : ℝ) ^ A.1.card *
                  (if (∀ i (hi : i ∈ C.pos ∪ A.1),
                    a ⟨i, Finset.union_subset_union_right (Finset.mem_powerset.mp A.2)
                      hi⟩ = true) then D.dist V hVd a else 0) =
                C.toPoly x_a * D.dist V hVd a := by
            rw [Conjunction.toPoly_apply]
            have hneg : ∏ j ∈ C.neg, (1 - bitVal ℝ (x_a j)) =
                ∑ A ∈ C.neg.powerset, (-1 : ℝ) ^ A.card * ∏ j ∈ A, bitVal ℝ (x_a j) := by
              have h1 := Finset.prod_one_add (f := fun j => - bitVal ℝ (x_a j)) C.neg
              have h2 : (∏ j ∈ C.neg, (1 - bitVal ℝ (x_a j))) =
                  ∏ j ∈ C.neg, (1 + (- bitVal ℝ (x_a j))) :=
                Finset.prod_congr rfl fun j _ => sub_eq_add_neg _ _
              rw [h2, h1]
              refine Finset.sum_congr rfl fun A _ => by rw [Finset.prod_neg]
            rw [hneg, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_attach C.neg.powerset]
            refine Finset.sum_congr rfl fun ⟨A, hA⟩ _ => ?_
            have hsub : A ⊆ C.neg := Finset.mem_powerset.mp hA
            have hsubV : C.pos ∪ A ⊆ V := Finset.union_subset_union_right hsub
            have hdisj : Disjoint C.pos A := Disjoint.mono_right hsub C.disj
            have hprod : (∏ i ∈ C.pos, bitVal ℝ (x_a i)) * (∏ j ∈ A, bitVal ℝ (x_a j)) =
                if (∀ i (hi : i ∈ C.pos ∪ A), a ⟨i, hsubV hi⟩ = true) then 1 else 0 := by
              rw [← Finset.prod_union hdisj]
              split_ifs with hall
              · exact Finset.prod_eq_one fun i hi => by
                  have hiV : i ∈ V := hsubV hi; simp [x_a, hiV, bitVal, hall i hi]
              · push Not at hall
                obtain ⟨i, hi, hne⟩ := hall
                have hiV : i ∈ V := hsubV hi
                have hfalse : a ⟨i, hiV⟩ = false := by cases h : a ⟨i, hiV⟩ <;> simp_all
                exact Finset.prod_eq_zero hi (by simp [x_a, hiV, bitVal, hfalse])
            have hprod' :
                (∏ i ∈ C.pos, bitVal ℝ (x_a i)) *
                  ((-1 : ℝ) ^ A.card * ∏ j ∈ A, bitVal ℝ (x_a j)) * D.dist V hVd a =
                (-1 : ℝ) ^ A.card *
                  ((∏ i ∈ C.pos, bitVal ℝ (x_a i)) * (∏ j ∈ A, bitVal ℝ (x_a j))) *
                  D.dist V hVd a := by ring
            rw [hprod', hprod]
            split_ifs <;> ring
          rw [hinner, Conjunction.toPoly_eq_ite]
          have hsat : C.Satisfies x_a ↔
              a = (fun i : {i : ι // i ∈ V} => decide (i.1 ∈ C.pos)) := by
            rw [funext_iff]
            constructor
            · rintro ⟨hp, hn⟩ ⟨i, hiV⟩
              rcases Finset.mem_union.mp hiV with hip | hin
              · simpa [x_a, hiV, hip] using hp i hip
              · have hnp : i ∉ C.pos := Finset.disjoint_right.mp C.disj hin
                simpa [x_a, hiV, hnp] using hn i hin
            · intro ha
              refine ⟨fun i hi => ?_, fun j hj => ?_⟩
              · have hiV : i ∈ V := Finset.mem_union_left _ hi
                simpa [x_a, hiV, hi] using ha ⟨i, hiV⟩
              · have hjV : j ∈ V := Finset.mem_union_right _ hj
                have hnp : j ∉ C.pos := Finset.disjoint_right.mp C.disj hj
                simpa [x_a, hjV, hnp] using ha ⟨j, hjV⟩
          by_cases h : a = fun i : {i : ι // i ∈ V} => decide (i.1 ∈ C.pos)
          · simp [hsat.mpr h, h]
          · simp [mt hsat.mp h, h]
  rw [hsum_eq, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

/-- **Fleming–Kothari–Pitassi Lemma** (Section 4, `main.tex:972`): every degree-`d`
pseudodistribution induces a degree-`d` pseudoexpectation operator satisfying
`E[C] = Pr_{y ~ D_{C.vars}}[y agrees with C]` for every conjunction `C` of degree `≤ d`. -/
noncomputable def PseudoDistribution.toPseudoExpectation {ι : Type*} [DecidableEq ι] {d : ℕ}
    (D : PseudoDistribution ι d) : PseudoExpectation ι d where
  toLinearMap :=
    (lowDegreeBasis d).constr ℝ (fun S => D.dist S.1 S.2 (fun _ => true))
  normalized := by
    have h1 : (⟨1, one_mem_lowDegree d⟩ : lowDegree ℝ ι d) =
        lowDegreeBasis d ⟨∅, Nat.zero_le d⟩ := by
      ext x
      simp [lowDegreeBasis, monomial_empty]
    rw [h1, Module.Basis.constr_basis]
    have hsum := D.sum_one ∅ (Nat.zero_le d)
    have huniv : (Finset.univ : Finset ({i : ι // i ∈ (∅ : Finset ι)} → Bool)) =
        {fun _ => true} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext ⟨_, hx⟩; exact False.elim (Finset.notMem_empty _ hx)
    rw [huniv, Finset.sum_singleton] at hsum
    exact hsum
  nonneg := fun C hC => by
    rw [D.constr_conj_eq C hC]
    exact D.nonneg _ _ _

theorem PseudoDistribution.evalConj_toPseudoExpectation {ι : Type*} [DecidableEq ι] {d : ℕ}
    (D : PseudoDistribution ι d) (C : Conjunction ι) (hC : C.deg ≤ d) :
    D.toPseudoExpectation.evalConj C hC =
      D.dist C.vars (by rw [C.card_vars]; exact hC) (fun i => decide (i.1 ∈ C.pos)) :=
  D.constr_conj_eq C hC

/-! ### Decision-tree leaf conjunctions and partition of unity -/

/-- Collect all consistent root-to-leaf path conjunctions of a decision tree `T` starting from
an accumulated conjunction `C`. Each returned pair `(C_ℓ, b)` has `C_ℓ.deg ≤ C.deg + T.depth`
and satisfies `C_ℓ.Satisfies x → T.eval x = b`. -/
@[expose] def treeLeavesAux {ι : Type*} [DecidableEq ι] {β : Type*} :
    Conjunction ι → DecisionTree ι β → List (Conjunction ι × β)
  | C, .leaf b => [(C, b)]
  | C, .node i t₀ t₁ =>
    if hip : i ∈ C.pos then
      treeLeavesAux C t₁
    else if hin : i ∈ C.neg then
      treeLeavesAux C t₀
    else
      have hi : i ∉ C.vars := fun h => by
        rcases Finset.mem_union.mp h with h | h
        · exact hip h
        · exact hin h
      treeLeavesAux (C.extend i false hi) t₀ ++ treeLeavesAux (C.extend i true hi) t₁

/-- Root-to-leaf path conjunctions of a decision tree `T`. -/
@[expose] def treeLeaves {ι : Type*} [DecidableEq ι] {β : Type*} (T : DecisionTree ι β) :
    List (Conjunction ι × β) :=
  treeLeavesAux Conjunction.one T

theorem treeLeavesAux_leaf {ι : Type*} [DecidableEq ι] {β : Type*} (C : Conjunction ι) (b : β) :
    treeLeavesAux C (.leaf b) = [(C, b)] := rfl

theorem treeLeavesAux_node {ι : Type*} [DecidableEq ι] {β : Type*} (C : Conjunction ι) (i : ι)
    (t₀ t₁ : DecisionTree ι β) :
    treeLeavesAux C (.node i t₀ t₁) =
      if hip : i ∈ C.pos then treeLeavesAux C t₁
      else if hin : i ∈ C.neg then treeLeavesAux C t₀
      else
        have hi : i ∉ C.vars := fun h => by
          rcases Finset.mem_union.mp h with h | h
          · exact hip h
          · exact hin h
        treeLeavesAux (C.extend i false hi) t₀ ++ treeLeavesAux (C.extend i true hi) t₁ := rfl

theorem treeLeaves_eq_aux {ι : Type*} [DecidableEq ι] {β : Type*} (T : DecisionTree ι β) :
    treeLeaves T = treeLeavesAux Conjunction.one T := rfl

theorem treeLeavesAux_deg_le {ι : Type*} [DecidableEq ι] {β : Type*} (C : Conjunction ι)
    (T : DecisionTree ι β) :
    ∀ p ∈ treeLeavesAux C T, p.1.deg ≤ C.deg + T.depth := by
  induction T generalizing C with
  | leaf b =>
    intro p hp
    simp only [treeLeavesAux, List.mem_singleton] at hp
    subst hp; simp
  | node i t₀ t₁ ih₀ ih₁ =>
    intro p hp
    unfold treeLeavesAux at hp
    split_ifs at hp with hip hin
    · exact (ih₁ C p hp).trans (by simp [DecisionTree.depth_node]; omega)
    · exact (ih₀ C p hp).trans (by simp [DecisionTree.depth_node]; omega)
    · rcases List.mem_append.mp hp with hp0 | hp1
      · have h := ih₀ _ p hp0
        rw [Conjunction.deg_extend] at h
        exact h.trans (by simp [DecisionTree.depth_node]; omega)
      · have h := ih₁ _ p hp1
        rw [Conjunction.deg_extend] at h
        exact h.trans (by simp [DecisionTree.depth_node]; omega)

theorem treeLeaves_deg_le {ι : Type*} [DecidableEq ι] {β : Type*} (T : DecisionTree ι β) :
    ∀ p ∈ treeLeaves T, p.1.deg ≤ T.depth := by
  intro p hp
  have h := treeLeavesAux_deg_le Conjunction.one T p hp
  simpa [Conjunction.one, Conjunction.deg] using h

theorem treeLeavesAux_eval {ι : Type*} [DecidableEq ι] {β : Type*} (C : Conjunction ι)
    (T : DecisionTree ι β) :
    ∀ p ∈ treeLeavesAux C T, ∀ x : ι → Bool, p.1.Satisfies x → C.Satisfies x ∧ T.eval x = p.2 := by
  induction T generalizing C with
  | leaf b =>
    intro p hp x hx
    simp only [treeLeavesAux, List.mem_singleton] at hp
    subst hp; exact ⟨hx, rfl⟩
  | node i t₀ t₁ ih₀ ih₁ =>
    intro p hp x hx
    unfold treeLeavesAux at hp
    split_ifs at hp with hip hin
    · obtain ⟨hC, hev⟩ := ih₁ C p hp x hx
      refine ⟨hC, ?_⟩
      simp [DecisionTree.eval_node, hC.1 i hip, hev]
    · obtain ⟨hC, hev⟩ := ih₀ C p hp x hx
      refine ⟨hC, ?_⟩
      simp [DecisionTree.eval_node, hC.2 i hin, hev]
    · rcases List.mem_append.mp hp with hp0 | hp1
      · obtain ⟨hC0, hev⟩ := ih₀ _ p hp0 x hx
        have hxi : x i = false := hC0.2 i (by simp [Conjunction.extend])
        have hC : C.Satisfies x := ⟨hC0.1, fun j hj => hC0.2 j (by simp [Conjunction.extend, hj])⟩
        exact ⟨hC, by simp [DecisionTree.eval_node, hxi, hev]⟩
      · obtain ⟨hC1, hev⟩ := ih₁ _ p hp1 x hx
        have hxi : x i = true := hC1.1 i (by simp [Conjunction.extend])
        have hC : C.Satisfies x := ⟨fun j hj => hC1.1 j (by simp [Conjunction.extend, hj]), hC1.2⟩
        exact ⟨hC, by simp [DecisionTree.eval_node, hxi, hev]⟩

theorem treeLeaves_eval {ι : Type*} [DecidableEq ι] {β : Type*} (T : DecisionTree ι β) :
    ∀ p ∈ treeLeaves T, ∀ x : ι → Bool, p.1.Satisfies x → T.eval x = p.2 :=
  fun p hp x hx => (treeLeavesAux_eval Conjunction.one T p hp x hx).2

/-- Evaluate `E` on a list of conjunctions whose degrees are all at most `D`. -/
@[expose] def PseudoExpectation.evalList {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (L : List (Conjunction ι)) (hL : ∀ C ∈ L, C.deg ≤ D) : ℝ :=
  (L.attach.map (fun ⟨C, hC⟩ => E.evalConj C (hL C hC))).sum

theorem PseudoExpectation.evalList_nil {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D) :
    E.evalList [] (fun _ h => nomatch h) = 0 := rfl

theorem PseudoExpectation.evalList_cons {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (C : Conjunction ι) (L : List (Conjunction ι)) (h : ∀ C' ∈ C :: L, C'.deg ≤ D) :
    E.evalList (C :: L) h =
      E.evalConj C (h C List.mem_cons_self) +
        E.evalList L (fun C' hC' => h C' (List.mem_cons_of_mem C hC')) := by
  simp only [evalList, List.attach_cons, List.map_cons, List.map_map, List.sum_cons]
  rfl

theorem PseudoExpectation.evalList_singleton {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (C : Conjunction ι) (h : ∀ C' ∈ [C], C'.deg ≤ D) :
    E.evalList [C] h = E.evalConj C (h C List.mem_cons_self) := by
  rw [evalList_cons, evalList_nil, add_zero]

theorem PseudoExpectation.evalList_congr {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    {L₁ L₂ : List (Conjunction ι)} (hL : L₁ = L₂)
    (h₁ : ∀ C ∈ L₁, C.deg ≤ D) (h₂ : ∀ C ∈ L₂, C.deg ≤ D) :
    E.evalList L₁ h₁ = E.evalList L₂ h₂ := by
  subst hL; rfl

theorem PseudoExpectation.evalList_append {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (L₁ L₂ : List (Conjunction ι)) (h : ∀ C ∈ L₁ ++ L₂, C.deg ≤ D) :
    E.evalList (L₁ ++ L₂) h =
      E.evalList L₁ (fun C hC => h C (List.mem_append_left L₂ hC)) +
      E.evalList L₂ (fun C hC => h C (List.mem_append_right L₁ hC)) := by
  induction L₁ with
  | nil => simp [evalList]
  | cons C L₁ ih =>
    rw [E.evalList_congr (List.cons_append (a := C)) h (fun C' hC' => h C' hC'),
      evalList_cons, evalList_cons, ih]
    ring

theorem PseudoExpectation.evalList_eq_sum_fin {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (L : List (Conjunction ι)) (hL : ∀ C ∈ L, C.deg ≤ D) :
    E.evalList L hL = ∑ i : Fin L.length, E.evalConj (L.get i) (hL _ (List.get_mem L i)) := by
  induction L with
  | nil => simp [evalList]
  | cons C L ih =>
    rw [evalList_cons, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    rfl

theorem PseudoExpectation.evalList_filter_add {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (L : List (Conjunction ι)) (p : Conjunction ι → Bool) (hL : ∀ C ∈ L, C.deg ≤ D) :
    E.evalList (L.filter p) (fun C hC => hL C (List.mem_of_mem_filter hC)) +
      E.evalList (L.filter (fun C => !p C)) (fun C hC => hL C (List.mem_of_mem_filter hC)) =
      E.evalList L hL := by
  induction L with
  | nil => simp [evalList]
  | cons C L ih =>
    cases hp : p C
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        evalList_cons]
      have := ih (fun C' hC' => hL C' (List.mem_cons_of_mem C hC'))
      linarith
    · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
        evalList_cons]
      have := ih (fun C' hC' => hL C' (List.mem_cons_of_mem C hC'))
      linarith

theorem PseudoExpectation.evalList_nonneg {ι : Type*} {D : ℕ} (E : PseudoExpectation ι D)
    (L : List (Conjunction ι)) (hL : ∀ C ∈ L, C.deg ≤ D) :
    0 ≤ E.evalList L hL := by
  rw [evalList_eq_sum_fin]
  exact Finset.sum_nonneg fun i _ => E.evalConj_nonneg _ _

/-- Partition of unity for decision-tree leaves under any degree-`D` pseudoexpectation
(`D ≥ C.deg + T.depth`). -/
theorem sum_treeLeavesAux_evalConj {ι : Type*} [DecidableEq ι] {β : Type*} {D : ℕ}
    (E : PseudoExpectation ι D) (C : Conjunction ι) (T : DecisionTree ι β)
    (hD : C.deg + T.depth ≤ D) :
    E.evalList ((treeLeavesAux C T).map Prod.fst)
      (fun C' hC' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC'
        exact (treeLeavesAux_deg_le C T p hp).trans hD) =
      E.evalConj C (by omega) := by
  induction T generalizing C with
  | leaf b =>
    have heq : (treeLeavesAux C (.leaf b)).map Prod.fst = [C] := rfl
    rw [E.evalList_congr heq _ (fun C' hC' => by
      simp only [List.mem_singleton] at hC'; subst hC'; omega)]
    exact E.evalList_singleton C _
  | node i t₀ t₁ ih₀ ih₁ =>
    by_cases hip : i ∈ C.pos
    · have heq : (treeLeavesAux C (.node i t₀ t₁)).map Prod.fst =
          (treeLeavesAux C t₁).map Prod.fst := by simp [treeLeavesAux, hip]
      rw [E.evalList_congr heq _ (fun C' hC' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC'
        exact (treeLeavesAux_deg_le C t₁ p hp).trans
          (by simp [DecisionTree.depth_node] at hD; omega))]
      exact ih₁ C (by simp [DecisionTree.depth_node] at hD; omega)
    · by_cases hin : i ∈ C.neg
      · have heq : (treeLeavesAux C (.node i t₀ t₁)).map Prod.fst =
            (treeLeavesAux C t₀).map Prod.fst := by simp [treeLeavesAux, hip, hin]
        rw [E.evalList_congr heq _ (fun C' hC' => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC'
          exact (treeLeavesAux_deg_le C t₀ p hp).trans
            (by simp [DecisionTree.depth_node] at hD; omega))]
        exact ih₀ C (by simp [DecisionTree.depth_node] at hD; omega)
      · have hi : i ∉ C.vars := fun h => by
          rcases Finset.mem_union.mp h with h | h
          · exact hip h
          · exact hin h
        have hD0 : (C.extend i false hi).deg + t₀.depth ≤ D := by
          rw [C.deg_extend]; simp [DecisionTree.depth_node] at hD; omega
        have hD1 : (C.extend i true hi).deg + t₁.depth ≤ D := by
          rw [C.deg_extend]; simp [DecisionTree.depth_node] at hD; omega
        have heq : (treeLeavesAux C (.node i t₀ t₁)).map Prod.fst =
            (treeLeavesAux (C.extend i false hi) t₀).map Prod.fst ++
              (treeLeavesAux (C.extend i true hi) t₁).map Prod.fst := by
          simp [treeLeavesAux, hip, hin, List.map_append]
        rw [E.evalList_congr heq _ (fun C' hC' => by
          rcases List.mem_append.mp hC' with h0 | h1
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h0
            exact (treeLeavesAux_deg_le _ t₀ p hp).trans hD0
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
            exact (treeLeavesAux_deg_le _ t₁ p hp).trans hD1)]
        rw [PseudoExpectation.evalList_append, ih₀ (C.extend i false hi) hD0,
          ih₁ (C.extend i true hi) hD1]
        exact E.evalConj_extend_add C i hi (by simp [DecisionTree.depth_node] at hD; omega)

theorem sum_treeLeaves_evalConj {ι : Type*} [DecidableEq ι] {β : Type*} {D : ℕ}
    (E : PseudoExpectation ι D) (T : DecisionTree ι β) (hD : T.depth ≤ D) :
    E.evalList ((treeLeaves T).map Prod.fst)
      (fun C' hC' => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hC'
        exact (treeLeaves_deg_le T p hp).trans hD) = 1 := by
  unfold treeLeaves
  have h := sum_treeLeavesAux_evalConj E Conjunction.one T
    (by simpa [Conjunction.one, Conjunction.deg] using hD)
  rwa [E.evalConj_one] at h

/-! ### `t`-Witnessing Families, Collision-Freedom, and Theorem `thm:psExp` -/

/-- Definition `def:witnessing-family`: a list `F` of degree-`≤ d` conjunctions is
`(d, t)`-witnessing for `R` if for every `t`-element set of indices `idx ⊆ Fin F.length`, either
some two conjunctions indexed by `idx` are inconsistent, or the restricted problem
`R ↾ ρ(idx)` has decision-tree query complexity at most `d`. -/
@[expose] def IsTWitnessing {ι : Type*} [DecidableEq ι] {O : Type*} (R : QueryRel ι O) (d t : ℕ)
    (F : List (Conjunction ι)) : Prop :=
  (∀ C ∈ F, C.deg ≤ d) ∧
  ∀ (idx : Finset (Fin F.length)), idx.card = t →
    (∃ i ∈ idx, ∃ j ∈ idx, ¬ (F.get i).Consistent (F.get j)) ∨
    ∀ (hcons : Conjunction.JointlyConsistent (idx.image (fun i => F.get i))),
      QueryComplexityLe (restrictRel R
        (Conjunction.mergeFinset (idx.image (fun i => F.get i)) hcons).toPartialAssignment) d

/-- Definition `def:collision-free`: a degree-`D` pseudoexpectation `E` is
`(d, t, ε)`-collision-free for `R` if `d ≤ D` and every `(d, t)`-witnessing family `F` has
`∑_{C ∈ F} E[C] ≤ ε`. -/
@[expose] def IsCollisionFree {ι : Type*} [DecidableEq ι] {O : Type*} {D : ℕ}
    (R : QueryRel ι O) (d t : ℕ) (ε : ℝ) (E : PseudoExpectation ι D) : Prop :=
  d ≤ D ∧
  ∀ (F : List (Conjunction ι)) (_hF : IsTWitnessing R d t F) (hD : ∀ C ∈ F, C.deg ≤ D),
    E.evalList F hD ≤ ε

/-- Hole-valued decision-tree reduction from `R` to `t-Pigeon^M_N` (matching Section 4, where each
pigeon `p ∈ Fin M` is mapped to a hole in `Fin N` by a depth-`≤ d` decision tree `T_p`). -/
structure HolePigeonReduction {ι O : Type*} (R : QueryRel ι O) (t M N : ℕ) (d : ℕ) where
  /-- For each pigeon `p : Fin M`, a depth-`≤ d` tree returning its hole in `Fin N`. -/
  pigeonTree : Fin M → DecisionTree ι (Fin N)
  /-- For each `t`-collision `S ⊆ Fin M`, a depth-`≤ d` tree returning a solution of `R`. -/
  decodeTree : Finset (Fin M) → DecisionTree ι O
  depth_pigeon : ∀ p, (pigeonTree p).depth ≤ d
  depth_decode : ∀ S, (decodeTree S).depth ≤ d
  correct : ∀ (x : ι → Bool) (S : Finset (Fin M)),
    IsTCollision t (fun p => (pigeonTree p).eval x) S → R x ((decodeTree S).eval x)

/-- Any binary `DTReduction R (pigeonRel t M N hN)` of depth `d` yields a `HolePigeonReduction`
of depth `d * bitWidth N`. -/
def DTReduction.toHolePigeonReduction {ι O : Type*} {R : QueryRel ι O} {t M N d : ℕ}
    {hN : 0 < N} (red : DTReduction R (pigeonRel t M N hN)) (hd : red.IsDepthBounded d) :
    HolePigeonReduction R t M N (d * bitWidth N) where
  pigeonTree p := dtBind red.f (queryPigeonTree hN p)
  decodeTree S := red.g S
  depth_pigeon p := by
    have h1 := depth_dtBind_le red.f hd.1 (queryPigeonTree hN p)
    rwa [depth_queryPigeonTree] at h1
  depth_decode S := (hd.2 S).trans (Nat.le_mul_of_pos_right d (one_le_bitWidth N))
  correct x S hS := by
    apply red.correct x S
    rw [pigeonRel_iff]
    have heq : decodeMap hN (fun j => (red.f j).eval x) =
        fun p => (dtBind red.f (queryPigeonTree hN p)).eval x := by
      funext p
      rw [eval_dtBind, eval_queryPigeonTree]
    rwa [heq]

/-- **Theorem `thm:psExp`** (`main.tex:1026`): if `R` admits a `(d, t, ε)`-collision-free
degree-`D` pseudoexpectation with `ε < M / N` (i.e., `ε * N < M`), then there is no depth-`d`
decision-tree reduction from `R` to `t-Pigeon^M_N`. -/
theorem no_holePigeonReduction_of_collisionFree {ι : Type*} [DecidableEq ι] {O : Type*} {D : ℕ}
    {R : QueryRel ι O} {d t M N : ℕ} {ε : ℝ} {E : PseudoExpectation ι D}
    (hcf : IsCollisionFree R d t ε E) (hε : ε * (N : ℝ) < (M : ℝ)) :
    IsEmpty (HolePigeonReduction R t M N d) := by
  classical
  refine ⟨fun red => ?_⟩
  -- For each pigeon `p`, list its leaf pairs `(C_ℓ, h_ℓ)` tagged with `p`.
  let taggedLeaves : List (Fin M × Conjunction ι × Fin N) :=
    (List.finRange M).flatMap fun p =>
      (treeLeaves (red.pigeonTree p)).map fun pair => (p, pair)
  -- For each hole `h : Fin N`, collect all leaf conjunctions mapping to `h`.
  let Fh (h : Fin N) : List (Conjunction ι) :=
    (taggedLeaves.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1
  -- Show each `Fh h` is `(d, t)`-witnessing for `R`.
  have hFh_wit : ∀ h : Fin N, IsTWitnessing R d t (Fh h) := by
    intro h
    let items_h := taggedLeaves.filter fun item => decide (item.2.2 = h)
    have hlen : (Fh h).length = items_h.length := List.length_map _
    refine ⟨?_, ?_⟩
    · intro C hC
      obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
      have hmem : item ∈ taggedLeaves := List.mem_of_mem_filter hitem
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hmem
      obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
      have hCeq : item.2.1 = pair.1 := by rw [← heq]
      rw [hCeq]
      exact (treeLeaves_deg_le (red.pigeonTree p) pair hpair).trans (red.depth_pigeon p)
    · intro idx hcard
      by_cases hcons_all : ∀ i ∈ idx, ∀ j ∈ idx, ((Fh h).get i).Consistent ((Fh h).get j)
      · right
        intro hcons
        -- Map each index `i ∈ idx` to its pigeon `p_i`.
        let getItem (i : Fin (Fh h).length) : Fin M × Conjunction ι × Fin N :=
          items_h.get (i.cast hlen)
        have hgetC : ∀ i, (Fh h).get i = (getItem i).2.1 := fun i => by
          simp [Fh, items_h, getItem]
        have hgetH : ∀ i, (getItem i).2.2 = h := fun i => by
          have hm : items_h.get (i.cast hlen) ∈ items_h := List.get_mem _ _
          exact of_decide_eq_true (List.mem_filter.mp hm).2
        have hgetLeaf : ∀ i,
            (getItem i).2 ∈ treeLeaves (red.pigeonTree (getItem i).1) := fun i => by
          have hm : getItem i ∈ taggedLeaves :=
            List.mem_of_mem_filter (List.get_mem items_h (i.cast hlen))
          obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hm
          obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
          have hp1 : (getItem i).1 = p := by rw [← heq]
          have hp2 : (getItem i).2 = pair := by rw [← heq]
          rw [hp1, hp2]; exact hpair
        -- First check if all `i ∈ idx` have DISTINCT pigeons!
        -- Wait: two distinct leaves of the SAME pigeon tree `red.pigeonTree p` are INCONSISTENT!
        have hpig_inj : Set.InjOn (fun i => (getItem i).1) (idx : Set (Fin (Fh h).length)) := by
          -- Show: if `i ≠ j` in `idx`, they can't come from the same pigeon `p` because
          -- distinct leaves in `treeLeaves T` are inconsistent!
          -- Wait: prove a general lemma `treeLeaves_pairwise_inconsistent`!
          -- Even simpler: let `x` be ANY input satisfying `mergeFinset`; if two indices had the
          -- same pigeon, we can prove directly that `treeLeavesAux` produces pairwise
          -- inconsistent conjunctions!
          have hpair_incons : ∀ {β : Type} (C₀ : Conjunction ι) (T : DecisionTree ι β),
              (treeLeavesAux C₀ T).Pairwise (fun a b => ¬ a.1.Consistent b.1) := by
            intro β C₀ T
            induction T generalizing C₀ with
            | leaf b => simp [treeLeavesAux]
            | node q t₀ t₁ ih₀ ih₁ =>
              unfold treeLeavesAux
              split_ifs with hip hin
              · exact ih₁ C₀
              · exact ih₀ C₀
              · rw [List.pairwise_append]
                refine ⟨ih₀ _, ih₁ _, fun a ha b hb hc => ?_⟩
                -- `a` extends `(q, false)`, `b` extends `(q, true)`,
                -- so `q ∈ a.1.neg` and `q ∈ b.1.pos`!
                have hsub_neg : ∀ (C' : Conjunction ι) (T' : DecisionTree ι β)
                    (p : Conjunction ι × β),
                    p ∈ treeLeavesAux C' T' → C'.pos ⊆ p.1.pos ∧ C'.neg ⊆ p.1.neg := by
                  intro C' T'
                  induction T' generalizing C' with
                  | leaf _ =>
                    intro p hp; simp only [treeLeavesAux, List.mem_singleton] at hp
                    subst hp; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
                  | node r s₀ s₁ hs₀ hs₁ =>
                    intro p hp; unfold treeLeavesAux at hp
                    split_ifs at hp with hrp hrn
                    · exact hs₁ C' p hp
                    · exact hs₀ C' p hp
                    · rcases List.mem_append.mp hp with hp0 | hp1
                      · obtain ⟨h1, h2⟩ := hs₀ _ p hp0
                        exact ⟨h1, Finset.Subset.trans (by simp [Conjunction.extend]) h2⟩
                      · obtain ⟨h1, h2⟩ := hs₁ _ p hp1
                        exact ⟨Finset.Subset.trans (by simp [Conjunction.extend]) h1, h2⟩
                have hqa : q ∈ a.1.neg :=
                  (hsub_neg _ _ a ha).2 (by simp [Conjunction.extend])
                have hqb : q ∈ b.1.pos :=
                  (hsub_neg _ _ b hb).1 (by simp [Conjunction.extend])
                exact Finset.disjoint_left.mp hc.2 hqa hqb
          -- Now `items_h` is a sublist of `taggedLeaves`, and in `taggedLeaves`, any two distinct
          -- positions with the same pigeon `p` come from distinct leaves of `pigeonTree p`!
          have hpw : taggedLeaves.Pairwise (fun a b => a.1 = b.1 → ¬ a.2.1.Consistent b.2.1) := by
            unfold taggedLeaves
            rw [List.pairwise_flatMap]
            refine ⟨fun p _ => ?_, ?_⟩
            · rw [List.pairwise_map]
              exact (hpair_incons Conjunction.one (red.pigeonTree p)).imp
                (fun {a b} h (_ : (p, a).1 = (p, b).1) => h)
            · have hnd := List.nodup_finRange M
              rw [List.Nodup, List.pairwise_iff_getElem] at hnd
              rw [List.pairwise_iff_getElem]
              intro a b ha hb hab x hx y hy heq
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
              exact False.elim (hnd a b ha hb hab heq)
          have hpw_filt : items_h.Pairwise (fun a b => a.1 = b.1 → ¬ a.2.1.Consistent b.2.1) :=
            hpw.filter _
          intro i hi j hj hpig_eq
          by_contra hne
          have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
          rcases hlt_or with hlt | hlt
          · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) i.val j.val
              (by omega) (by omega) hlt hpig_eq
            have hc := hcons_all i hi j hj
            rw [hgetC i, hgetC j] at hc
            exact hinc hc
          · have hinc := (List.pairwise_iff_getElem.mp hpw_filt) j.val i.val
              (by omega) (by omega) hlt hpig_eq.symm
            have hc := hcons_all j hj i hi
            rw [hgetC j, hgetC i] at hc
            exact hinc hc
        -- Therefore `S := idx.image (fun i => (getItem i).1)` has cardinality `t`!
        let S : Finset (Fin M) := idx.image (fun i => (getItem i).1)
        have hScard : S.card = t := by
          rw [Finset.card_image_of_injOn hpig_inj, hcard]
        let Cmerge := Conjunction.mergeFinset (idx.image (fun i => (Fh h).get i)) hcons
        refine ⟨(red.decodeTree S).restrict Cmerge.toPartialAssignment,
          (DecisionTree.depth_restrict_le _ _).trans (red.depth_decode S), fun x => ?_⟩
        rw [restrictRel_iff, DecisionTree.eval_restrict]
        apply red.correct (Cmerge.toPartialAssignment.fill x) S
        refine ⟨hScard, h, fun p hp => ?_⟩
        obtain ⟨i, hiIdx, rfl⟩ := Finset.mem_image.mp hp
        have hsat_merge : Cmerge.Satisfies (Cmerge.toPartialAssignment.fill x) :=
          (Cmerge.satisfies_iff_agrees _).mpr (PartialAssignment.agrees_fill _ x)
        have hsat_i : ((Fh h).get i).Satisfies (Cmerge.toPartialAssignment.fill x) :=
          (Conjunction.satisfies_mergeFinset_iff _ hcons _).mp hsat_merge _
            (Finset.mem_image_of_mem _ hiIdx)
        rw [hgetC i] at hsat_i
        have hev := treeLeaves_eval (red.pigeonTree (getItem i).1) (getItem i).2 (hgetLeaf i)
          (Cmerge.toPartialAssignment.fill x) hsat_i
        dsimp only
        rw [hev, hgetH i]
      · left
        push Not at hcons_all
        exact hcons_all
  -- Bound each `E[Fh h] ≤ ε`, sum over all `h : Fin N`, and compare with `M`!
  have hsum_holes :
      ∑ h : Fin N, E.evalList (Fh h)
        (fun C hC => ((hFh_wit h).1 C hC).trans hcf.1) ≤ ε * (N : ℝ) := by
    calc ∑ h : Fin N, E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans hcf.1)
        ≤ ∑ _h : Fin N, ε := Finset.sum_le_sum fun h _ => hcf.2 (Fh h) (hFh_wit h) _
      _ = (N : ℝ) * ε := by simp
      _ = ε * (N : ℝ) := by ring
  -- Partition `taggedLeaves` by `item.2.2 : Fin N`: sum over `h` equals sum over `taggedLeaves`!
  have hdeg_tagged : ∀ item ∈ taggedLeaves, item.2.1.deg ≤ D := by
    intro item hitem
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hitem
    obtain ⟨pair, hpair, heq⟩ := List.mem_map.mp hp
    have hCeq : item.2.1 = pair.1 := by rw [← heq]
    rw [hCeq]
    exact ((treeLeaves_deg_le (red.pigeonTree p) pair hpair).trans (red.depth_pigeon p)).trans hcf.1
  have hsum_part :
      ∑ h : Fin N, E.evalList (Fh h) (fun C hC => ((hFh_wit h).1 C hC).trans hcf.1) =
        E.evalList (taggedLeaves.map fun item => item.2.1)
          (fun C hC => by
            obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
            exact hdeg_tagged item hitem) := by
    -- Prove by induction on an arbitrary list `L : List (Fin M × Conjunction ι × Fin N)`.
    suffices hgen : ∀ (L : List (Fin M × Conjunction ι × Fin N))
        (hL : ∀ item ∈ L, item.2.1.deg ≤ D),
        ∑ h : Fin N,
          E.evalList ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_of_mem_filter hitem)) =
          E.evalList (L.map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item hitem) from
      hgen taggedLeaves hdeg_tagged
    intro L
    induction L with
    | nil =>
      intro _
      simp only [List.filter_nil, List.map_nil, PseudoExpectation.evalList_nil,
        Finset.sum_const_zero]
    | cons a L ih =>
      intro hL
      rw [E.evalList_congr (List.map_cons (f := fun item : Fin M × Conjunction ι × Fin N =>
            item.2.1)) _
          (fun C hC => by
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hL a List.mem_cons_self
            · obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a hitem)),
        PseudoExpectation.evalList_cons,
        ← ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
      have hterm : ∀ h : Fin N,
          E.evalList (((a :: L).filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_of_mem_filter hitem)) =
          (if a.2.2 = h then E.evalConj a.2.1 (hL a List.mem_cons_self) else 0) +
          E.evalList ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1)
            (fun C hC => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem))) := by
        intro h
        by_cases hah : a.2.2 = h
        · have hlist : (((a :: L).filter fun item => decide (item.2.2 = h)).map
              fun item => item.2.1) =
              a.2.1 :: ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1) := by
            simp [hah]
          rw [E.evalList_congr hlist _ (fun C hC => by
            rcases List.mem_cons.mp hC with rfl | hC
            · exact hL a List.mem_cons_self
            · obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
              exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem))),
            PseudoExpectation.evalList_cons]
          simp [hah]
        · have hlist : (((a :: L).filter fun item => decide (item.2.2 = h)).map
              fun item => item.2.1) =
              ((L.filter fun item => decide (item.2.2 = h)).map fun item => item.2.1) := by
            simp [hah]
          rw [E.evalList_congr hlist _ (fun C hC => by
            obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
            exact hL item (List.mem_cons_of_mem a (List.mem_of_mem_filter hitem)))]
          simp [hah]
      rw [Finset.sum_congr rfl fun h _ => hterm h, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq Finset.univ a.2.2]
      simp
  -- Sum over `taggedLeaves` equals `∑ p : Fin M, 1 = M`!
  have hsum_pigeons :
      E.evalList (taggedLeaves.map fun item => item.2.1)
        (fun C hC => by
          obtain ⟨item, hitem, rfl⟩ := List.mem_map.mp hC
          exact hdeg_tagged item hitem) = (M : ℝ) := by
    have hmap : taggedLeaves.map (fun item => item.2.1) =
        (List.finRange M).flatMap fun p => (treeLeaves (red.pigeonTree p)).map Prod.fst := by
      unfold taggedLeaves
      rw [List.map_flatMap]
      congr 1; funext p
      rw [List.map_map]; rfl
    -- Prove for any list `ps : List (Fin M)` by induction!
    have hflat : ∀ (ps : List (Fin M)),
        E.evalList (ps.flatMap fun p => (treeLeaves (red.pigeonTree p)).map Prod.fst)
          (fun C hC => by
            obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hC
            obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hp
            exact ((treeLeaves_deg_le _ pair hpair).trans (red.depth_pigeon p)).trans hcf.1) =
          (ps.length : ℝ) := by
      intro ps
      induction ps with
      | nil =>
        simp only [List.flatMap_nil, PseudoExpectation.evalList_nil, List.length_nil, Nat.cast_zero]
      | cons p ps ih =>
        rw [E.evalList_congr (List.flatMap_cons (f := fun p =>
              (treeLeaves (red.pigeonTree p)).map Prod.fst)) _
            (fun C hC => by
              rcases List.mem_append.mp hC with h0 | h1
              · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp h0
                exact ((treeLeaves_deg_le _ pair hpair).trans (red.depth_pigeon p)).trans hcf.1
              · obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp h1
                obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hq
                exact ((treeLeaves_deg_le _ pair hpair).trans (red.depth_pigeon q)).trans hcf.1),
          PseudoExpectation.evalList_append,
          sum_treeLeaves_evalConj E (red.pigeonTree p) ((red.depth_pigeon p).trans hcf.1), ih]
        simp [add_comm]
    have hfin := hflat (List.finRange M)
    rw [List.length_finRange] at hfin
    exact (E.evalList_congr hmap _ _).trans hfin
  linarith

end Papers.arxiv_2401_12604
