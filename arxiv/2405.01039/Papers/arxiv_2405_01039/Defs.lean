module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.Analysis.Convex.Polyhedron.Extreme

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Bisubmodular Polyhedra, Signed Posets, and Capacities

This module defines the fundamental mathematical objects of Yasuko Matsui, Takeshi Naitoh, and
Ping Zhan, *"A first efficient algorithm for enumerating all the extreme points of a bisubmodular
polyhedron"* (`arXiv:2405.01039`, Sections 2.1–2.2):

## Main definitions

* `SignedSubset`: elements `(X, Y) ∈ 3^N` (disjoint pairs of finite subsets of `N`), equipped
  with characteristic vector `charVec`, reduced union `reducedUnion` (`⊔`), reduced intersection
  `reducedInter` (`⊓`), conformal composition `conformalUnion`, and partial order `≤` (`⊑`).
* `IsBisubmodular`, `IsStrictBisubmodular`, `IsBisubmodularSystem`: bisubmodular and strictly
  bisubmodular functions on `3^N`.
* `evalSigned`, `bisubmodularPolyhedron`, `IsOrthant`, `basePolyhedron`: linear evaluation
  `x(X, Y)`, the bisubmodular polyhedron `P_*(f)`, orthants, and base polyhedra `B_{(S,T)}(f)`.
* `IsBidirectedBoundary`, `arcDiff`, `arcPos`, `arcNeg`, `BidirectedGraph`, `IsSignedPoset`,
  `ideals`, `transitiveClosure`, `hasseDiagram`: bidirected graphs, signed posets, ideals,
  transitive closure, and Hasse diagrams.
* `tightFamily`, `satPos`, `satNeg`, `depPos`, `depNeg`, `vertexGraphRaw`, `vertexSignedPoset`,
  `augmentGraph`, `dirCapacity`, `capacityPosPos`, `capacityPosNeg`, `capacityNegNeg`:
  tight signed subsets `ℱ(x)`, saturation, dependence, associated signed poset `G(x)`,
  augmented graph `G'(x, a)`, and capacity functions `c(x, ±i, ±j)`.
-/

public section

namespace Papers.arxiv_2405_01039

open Finset Set

/-! ### Signed subsets `3^N` and their algebraic/order structure -/

section SignedSubset

variable {N : Type*}

/-- A signed subset `(X, Y) ∈ 3^N` of a ground set `N`: an ordered pair of disjoint finite
subsets of `N`. -/
@[ext]
structure SignedSubset (N : Type*) where
  /-- The positive part `X ⊆ N`. -/
  pos : Finset N
  /-- The negative part `Y ⊆ N`. -/
  neg : Finset N
  /-- Disjointness `X ∩ Y = ∅`. -/
  disjoint : Disjoint pos neg

instance [DecidableEq N] : DecidableEq (SignedSubset N) :=
  fun a b =>
    if h1 : a.pos = b.pos then
      if h2 : a.neg = b.neg then
        isTrue (SignedSubset.ext h1 h2)
      else
        isFalse (fun h => h2 (congrArg SignedSubset.neg h))
    else
      isFalse (fun h => h1 (congrArg SignedSubset.pos h))

/-- The empty signed subset `(∅, ∅) ∈ 3^N`. -/
def SignedSubset.empty : SignedSubset N :=
  ⟨∅, ∅, disjoint_empty_left _⟩

instance : EmptyCollection (SignedSubset N) := ⟨SignedSubset.empty⟩
instance : Inhabited (SignedSubset N) := ⟨SignedSubset.empty⟩

@[simp] theorem SignedSubset.pos_empty : (∅ : SignedSubset N).pos = ∅ := by rfl
@[simp] theorem SignedSubset.neg_empty : (∅ : SignedSubset N).neg = ∅ := by rfl

/-- The support `X ∪ Y` of a signed subset `(X, Y)`. -/
def SignedSubset.support [DecidableEq N] (A : SignedSubset N) : Finset N :=
  A.pos ∪ A.neg

@[simp]
theorem SignedSubset.mem_support [DecidableEq N] {A : SignedSubset N} {i : N} :
    i ∈ A.support ↔ i ∈ A.pos ∨ i ∈ A.neg :=
  Finset.mem_union

@[simp]
theorem SignedSubset.support_empty [DecidableEq N] :
    (∅ : SignedSubset N).support = ∅ := by
  simp [SignedSubset.support]

theorem SignedSubset.card_support [DecidableEq N] (A : SignedSubset N) :
    A.support.card = A.pos.card + A.neg.card :=
  Finset.card_union_of_disjoint A.disjoint

/-- Negation (sign flip) of a signed subset: `-(X, Y) = (Y, X)`. -/
def SignedSubset.flip (A : SignedSubset N) : SignedSubset N :=
  ⟨A.neg, A.pos, A.disjoint.symm⟩

@[simp] theorem SignedSubset.pos_flip (A : SignedSubset N) : A.flip.pos = A.neg := by rfl
@[simp] theorem SignedSubset.neg_flip (A : SignedSubset N) : A.flip.neg = A.pos := by rfl
@[simp] theorem SignedSubset.flip_flip (A : SignedSubset N) : A.flip.flip = A := by rfl
@[simp] theorem SignedSubset.flip_empty : (∅ : SignedSubset N).flip = ∅ := by rfl

/-- Singleton positive signed subset `({i}, ∅)`. -/
def SignedSubset.singlePos (i : N) : SignedSubset N :=
  ⟨{i}, ∅, disjoint_empty_right _⟩

/-- Singleton negative signed subset `(∅, {i})`. -/
def SignedSubset.singleNeg (i : N) : SignedSubset N :=
  ⟨∅, {i}, disjoint_empty_left _⟩

@[simp] theorem SignedSubset.pos_singlePos (i : N) : (SignedSubset.singlePos i).pos = {i} := by rfl
@[simp] theorem SignedSubset.neg_singlePos (i : N) : (SignedSubset.singlePos i).neg = ∅ := by rfl
@[simp] theorem SignedSubset.pos_singleNeg (i : N) : (SignedSubset.singleNeg i).pos = ∅ := by rfl
@[simp] theorem SignedSubset.neg_singleNeg (i : N) : (SignedSubset.singleNeg i).neg = {i} := by rfl

/-- Partial order `⊑` on `3^N`: `(X₁, Y₁) ⊑ (X₂, Y₂) ↔ X₁ ⊆ X₂ ∧ Y₁ ⊆ Y₂`
(eq. `eq:sq_def_c`). -/
instance : PartialOrder (SignedSubset N) where
  le A B := A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg
  le_refl A := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 :=
    SignedSubset.ext (Finset.Subset.antisymm h1.1 h2.1) (Finset.Subset.antisymm h1.2 h2.2)

theorem SignedSubset.le_iff {A B : SignedSubset N} :
    A ≤ B ↔ A.pos ⊆ B.pos ∧ A.neg ⊆ B.neg := Iff.rfl

theorem SignedSubset.empty_le (A : SignedSubset N) : (∅ : SignedSubset N) ≤ A :=
  ⟨Finset.empty_subset _, Finset.empty_subset _⟩

theorem SignedSubset.support_mono [DecidableEq N] {A B : SignedSubset N} (h : A ≤ B) :
    A.support ⊆ B.support :=
  Finset.union_subset_union h.1 h.2

theorem SignedSubset.lt_iff_le_and_support_ssubset [DecidableEq N] {A B : SignedSubset N} :
    A < B ↔ A ≤ B ∧ A.support ⊂ B.support := by
  constructor
  · rintro ⟨hAB, hne⟩
    refine ⟨hAB, Finset.ssubset_iff_subset_ne.2 ⟨SignedSubset.support_mono hAB, fun heq => hne ?_⟩⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have hi' : i ∈ A.support := heq ▸ SignedSubset.mem_support.2 (Or.inl hi)
      rcases SignedSubset.mem_support.1 hi' with hp | hn
      · exact hp
      · exact absurd (hAB.2 hn) (Finset.disjoint_left.1 B.disjoint hi)
    · have hi' : i ∈ A.support := heq ▸ SignedSubset.mem_support.2 (Or.inr hi)
      rcases SignedSubset.mem_support.1 hi' with hp | hn
      · exact absurd (hAB.1 hp) (Finset.disjoint_right.1 B.disjoint hi)
      · exact hn
  · rintro ⟨hAB, hss⟩
    exact lt_of_le_of_ne hAB fun h => hss.ne (congrArg SignedSubset.support h)

/-- Characteristic vector `χ_{(X,Y)} ∈ {-1, 0, 1}^N` of a signed subset `(X, Y)`. -/
def SignedSubset.charVec [DecidableEq N] (A : SignedSubset N) (i : N) : ℤ :=
  if i ∈ A.pos then 1 else if i ∈ A.neg then -1 else 0

theorem SignedSubset.charVec_of_mem_pos [DecidableEq N] {A : SignedSubset N} {i : N}
    (hi : i ∈ A.pos) : A.charVec i = 1 := by
  simp [SignedSubset.charVec, hi]

theorem SignedSubset.charVec_of_mem_neg [DecidableEq N] {A : SignedSubset N} {i : N}
    (hi : i ∈ A.neg) : A.charVec i = -1 := by
  have hnp : i ∉ A.pos := Finset.disjoint_right.1 A.disjoint hi
  simp [SignedSubset.charVec, hnp, hi]

theorem SignedSubset.charVec_of_notMem_support [DecidableEq N] {A : SignedSubset N} {i : N}
    (hi : i ∉ A.support) : A.charVec i = 0 := by
  rw [SignedSubset.mem_support, not_or] at hi
  simp [SignedSubset.charVec, hi.1, hi.2]

@[simp]
theorem SignedSubset.charVec_empty [DecidableEq N] (i : N) :
    (∅ : SignedSubset N).charVec i = 0 := by
  simp [SignedSubset.charVec]

theorem SignedSubset.charVec_eq_one_iff [DecidableEq N] {A : SignedSubset N} {i : N} :
    A.charVec i = 1 ↔ i ∈ A.pos := by
  unfold SignedSubset.charVec
  split_ifs with h1 h2 <;> simp_all

theorem SignedSubset.charVec_eq_neg_one_iff [DecidableEq N] {A : SignedSubset N} {i : N} :
    A.charVec i = -1 ↔ i ∈ A.neg := by
  unfold SignedSubset.charVec
  split_ifs with h1 h2
  · exact ⟨by simp, fun hn => absurd h1 (Finset.disjoint_right.1 A.disjoint hn)⟩
  · exact ⟨fun _ => h2, fun _ => rfl⟩
  · exact ⟨by simp, fun hn => absurd hn h2⟩

theorem SignedSubset.charVec_eq_zero_iff [DecidableEq N] {A : SignedSubset N} {i : N} :
    A.charVec i = 0 ↔ i ∉ A.pos ∧ i ∉ A.neg := by
  unfold SignedSubset.charVec
  split_ifs with h1 h2 <;> simp_all

theorem SignedSubset.charVec_range [DecidableEq N] (A : SignedSubset N) (i : N) :
    A.charVec i = 1 ∨ A.charVec i = -1 ∨ A.charVec i = 0 := by
  unfold SignedSubset.charVec
  split_ifs <;> simp

theorem SignedSubset.charVec_injective [DecidableEq N] :
    Function.Injective (SignedSubset.charVec (N := N)) := by
  intro A B h
  ext i
  · rw [← SignedSubset.charVec_eq_one_iff, ← SignedSubset.charVec_eq_one_iff, h]
  · rw [← SignedSubset.charVec_eq_neg_one_iff, ← SignedSubset.charVec_eq_neg_one_iff, h]

theorem SignedSubset.charVec_flip [DecidableEq N] (A : SignedSubset N) (i : N) :
    A.flip.charVec i = -A.charVec i := by
  by_cases hp : i ∈ A.pos
  · have hn : i ∉ A.neg := Finset.disjoint_left.1 A.disjoint hp
    simp [SignedSubset.charVec, hp, hn]
  · by_cases hn : i ∈ A.neg
    · simp [SignedSubset.charVec, hp, hn]
    · simp [SignedSubset.charVec, hp, hn]

/-- Reduced union `(X₁, Y₁) ⊔ (X₂, Y₂) = ((X₁ ∪ X₂) \ (Y₁ ∪ Y₂), (Y₁ ∪ Y₂) \ (X₁ ∪ X₂))`
(eq. `eq:sqcup`). -/
def SignedSubset.reducedUnion [DecidableEq N] (A B : SignedSubset N) : SignedSubset N where
  pos := (A.pos ∪ B.pos) \ (A.neg ∪ B.neg)
  neg := (A.neg ∪ B.neg) \ (A.pos ∪ B.pos)
  disjoint := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_sdiff.1 hi2).2 (Finset.mem_sdiff.1 hi1).1

/-- Reduced intersection `(X₁, Y₁) ⊓ (X₂, Y₂) = (X₁ ∩ X₂, Y₁ ∩ Y₂)` (eq. `eq:sqcap`). -/
def SignedSubset.reducedInter [DecidableEq N] (A B : SignedSubset N) : SignedSubset N where
  pos := A.pos ∩ B.pos
  neg := A.neg ∩ B.neg
  disjoint := A.disjoint.mono Finset.inter_subset_left Finset.inter_subset_left

/-- Conformal composition `A ⊔ (A ⊔ B)`, which agrees with `A` on `A.support` and with `B`
on `B.support \ A.support`. -/
def SignedSubset.conformalUnion [DecidableEq N] (A B : SignedSubset N) : SignedSubset N :=
  A.reducedUnion (A.reducedUnion B)

theorem SignedSubset.conformalUnion_eq [DecidableEq N] (A B : SignedSubset N) :
    A.conformalUnion B = A.reducedUnion (A.reducedUnion B) := by rfl

theorem SignedSubset.mem_reducedUnion_pos [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.reducedUnion B).pos ↔ (i ∈ A.pos ∨ i ∈ B.pos) ∧ i ∉ A.neg ∧ i ∉ B.neg := by
  simp [SignedSubset.reducedUnion, not_or]

theorem SignedSubset.mem_reducedUnion_neg [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.reducedUnion B).neg ↔ (i ∈ A.neg ∨ i ∈ B.neg) ∧ i ∉ A.pos ∧ i ∉ B.pos := by
  simp [SignedSubset.reducedUnion, not_or]

theorem SignedSubset.mem_reducedInter_pos [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.reducedInter B).pos ↔ i ∈ A.pos ∧ i ∈ B.pos :=
  Finset.mem_inter

theorem SignedSubset.mem_reducedInter_neg [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.reducedInter B).neg ↔ i ∈ A.neg ∧ i ∈ B.neg :=
  Finset.mem_inter

theorem SignedSubset.reducedUnion_comm [DecidableEq N] (A B : SignedSubset N) :
    A.reducedUnion B = B.reducedUnion A := by
  ext i <;> simp [SignedSubset.reducedUnion, Finset.union_comm]

theorem SignedSubset.reducedInter_comm [DecidableEq N] (A B : SignedSubset N) :
    A.reducedInter B = B.reducedInter A := by
  ext i <;> simp [SignedSubset.reducedInter, Finset.inter_comm]

theorem SignedSubset.reducedUnion_eq_right_of_le [DecidableEq N] {A B : SignedSubset N}
    (h : A ≤ B) : A.reducedUnion B = B := by
  ext i
  · simp only [SignedSubset.mem_reducedUnion_pos]
    constructor
    · rintro ⟨h1 | h2, _, _⟩
      · exact h.1 h1
      · exact h2
    · intro hi
      exact ⟨Or.inr hi, fun ha => Finset.disjoint_left.1 B.disjoint hi (h.2 ha),
        Finset.disjoint_left.1 B.disjoint hi⟩
  · simp only [SignedSubset.mem_reducedUnion_neg]
    constructor
    · rintro ⟨h1 | h2, _, _⟩
      · exact h.2 h1
      · exact h2
    · intro hi
      exact ⟨Or.inr hi, fun ha => Finset.disjoint_right.1 B.disjoint hi (h.1 ha),
        Finset.disjoint_right.1 B.disjoint hi⟩

theorem SignedSubset.reducedInter_eq_left_of_le [DecidableEq N] {A B : SignedSubset N}
    (h : A ≤ B) : A.reducedInter B = A := by
  ext i
  · simp only [SignedSubset.mem_reducedInter_pos, and_iff_left_iff_imp]
    exact fun hi => h.1 hi
  · simp only [SignedSubset.mem_reducedInter_neg, and_iff_left_iff_imp]
    exact fun hi => h.2 hi

theorem SignedSubset.reducedInter_le_left [DecidableEq N] (A B : SignedSubset N) :
    A.reducedInter B ≤ A :=
  ⟨Finset.inter_subset_left, Finset.inter_subset_left⟩

theorem SignedSubset.reducedInter_le_right [DecidableEq N] (A B : SignedSubset N) :
    A.reducedInter B ≤ B :=
  ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩

theorem SignedSubset.le_reducedInter [DecidableEq N] {C A B : SignedSubset N}
    (hA : C ≤ A) (hB : C ≤ B) : C ≤ A.reducedInter B :=
  ⟨Finset.subset_inter hA.1 hB.1, Finset.subset_inter hA.2 hB.2⟩

theorem SignedSubset.reducedUnion_empty [DecidableEq N] (A : SignedSubset N) :
    A.reducedUnion ∅ = A := by
  rw [SignedSubset.reducedUnion_comm]
  exact SignedSubset.reducedUnion_eq_right_of_le (SignedSubset.empty_le A)

theorem SignedSubset.empty_reducedUnion [DecidableEq N] (A : SignedSubset N) :
    (∅ : SignedSubset N).reducedUnion A = A :=
  SignedSubset.reducedUnion_eq_right_of_le (SignedSubset.empty_le A)

theorem SignedSubset.flip_reducedUnion [DecidableEq N] (A B : SignedSubset N) :
    (A.reducedUnion B).flip = A.flip.reducedUnion B.flip := by rfl

theorem SignedSubset.flip_reducedInter [DecidableEq N] (A B : SignedSubset N) :
    (A.reducedInter B).flip = A.flip.reducedInter B.flip := by rfl

/-- Fundamental additive identity for characteristic vectors of reduced union and intersection:
`χ_{A ⊔ B}(i) + χ_{A ⊓ B}(i) = χ_A(i) + χ_B(i)`. -/
theorem SignedSubset.charVec_reducedUnion_add_reducedInter [DecidableEq N]
    (A B : SignedSubset N) (i : N) :
    (A.reducedUnion B).charVec i + (A.reducedInter B).charVec i =
      A.charVec i + B.charVec i := by
  have hA : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
  have hB : i ∈ B.pos → i ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
  by_cases hAp : i ∈ A.pos <;> by_cases hAn : i ∈ A.neg <;>
    by_cases hBp : i ∈ B.pos <;> by_cases hBn : i ∈ B.neg
  all_goals first
    | exact absurd hAn (hA hAp)
    | exact absurd hBn (hB hBp)
    | simp [SignedSubset.charVec, SignedSubset.reducedUnion, SignedSubset.reducedInter,
        hAp, hAn, hBp, hBn]

theorem SignedSubset.mem_conformalUnion_pos [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.conformalUnion B).pos ↔ i ∈ A.pos ∨ (i ∉ A.neg ∧ i ∈ B.pos) := by
  simp only [SignedSubset.conformalUnion, SignedSubset.mem_reducedUnion_pos,
    SignedSubset.mem_reducedUnion_neg]
  have hA : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
  have hB : i ∈ B.pos → i ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
  tauto

theorem SignedSubset.mem_conformalUnion_neg [DecidableEq N] {A B : SignedSubset N} {i : N} :
    i ∈ (A.conformalUnion B).neg ↔ i ∈ A.neg ∨ (i ∉ A.pos ∧ i ∈ B.neg) := by
  simp only [SignedSubset.conformalUnion, SignedSubset.mem_reducedUnion_neg,
    SignedSubset.mem_reducedUnion_pos]
  have hA : i ∈ A.pos → i ∉ A.neg := fun h => Finset.disjoint_left.1 A.disjoint h
  have hB : i ∈ B.pos → i ∉ B.neg := fun h => Finset.disjoint_left.1 B.disjoint h
  tauto

theorem SignedSubset.le_conformalUnion [DecidableEq N] (A B : SignedSubset N) :
    A ≤ A.conformalUnion B := by
  refine ⟨fun i hi => SignedSubset.mem_conformalUnion_pos.2 (Or.inl hi),
    fun i hi => SignedSubset.mem_conformalUnion_neg.2 (Or.inl hi)⟩

theorem SignedSubset.support_conformalUnion [DecidableEq N] (A B : SignedSubset N) :
    (A.conformalUnion B).support = A.support ∪ B.support := by
  ext i
  simp only [SignedSubset.mem_support, Finset.mem_union,
    SignedSubset.mem_conformalUnion_pos, SignedSubset.mem_conformalUnion_neg]
  tauto

/-- Remove a single element `i` from a signed subset `(X, Y)`. -/
def SignedSubset.erase [DecidableEq N] (A : SignedSubset N) (i : N) : SignedSubset N where
  pos := A.pos.erase i
  neg := A.neg.erase i
  disjoint := A.disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)

@[simp]
theorem SignedSubset.pos_erase [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.erase i).pos = A.pos.erase i := by rfl

@[simp]
theorem SignedSubset.neg_erase [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.erase i).neg = A.neg.erase i := by rfl

theorem SignedSubset.erase_le [DecidableEq N] (A : SignedSubset N) (i : N) :
    A.erase i ≤ A :=
  ⟨Finset.erase_subset _ _, Finset.erase_subset _ _⟩

theorem SignedSubset.charVec_erase [DecidableEq N] (A : SignedSubset N) (i j : N) :
    (A.erase i).charVec j = if j = i then 0 else A.charVec j := by
  by_cases hji : j = i
  · subst hji; simp [SignedSubset.charVec]
  · simp [SignedSubset.charVec, hji]

/-- Insert an element `i` into the positive part (removing it from `neg` if present). -/
def SignedSubset.insertPos [DecidableEq N] (A : SignedSubset N) (i : N) : SignedSubset N where
  pos := insert i A.pos
  neg := A.neg.erase i
  disjoint := by
    rw [Finset.disjoint_left]
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact Finset.notMem_erase _ _
    · exact fun h => Finset.disjoint_left.1 A.disjoint hj' (Finset.mem_of_mem_erase h)

@[simp]
theorem SignedSubset.pos_insertPos [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertPos i).pos = insert i A.pos := by rfl

@[simp]
theorem SignedSubset.neg_insertPos [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertPos i).neg = A.neg.erase i := by rfl

/-- Insert an element `i` into the negative part (removing it from `pos` if present). -/
def SignedSubset.insertNeg [DecidableEq N] (A : SignedSubset N) (i : N) : SignedSubset N where
  pos := A.pos.erase i
  neg := insert i A.neg
  disjoint := by
    rw [Finset.disjoint_right]
    intro j hj
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact Finset.notMem_erase _ _
    · exact fun h => Finset.disjoint_right.1 A.disjoint hj' (Finset.mem_of_mem_erase h)

@[simp]
theorem SignedSubset.pos_insertNeg [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertNeg i).pos = A.pos.erase i := by rfl

@[simp]
theorem SignedSubset.neg_insertNeg [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertNeg i).neg = insert i A.neg := by rfl

theorem SignedSubset.support_insertPos [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertPos i).support = insert i A.support := by
  ext j
  simp only [SignedSubset.mem_support, SignedSubset.pos_insertPos, SignedSubset.neg_insertPos,
    Finset.mem_insert, Finset.mem_erase]
  by_cases h : j = i <;> simp [h]

theorem SignedSubset.support_insertNeg [DecidableEq N] (A : SignedSubset N) (i : N) :
    (A.insertNeg i).support = insert i A.support := by
  ext j
  simp only [SignedSubset.mem_support, SignedSubset.pos_insertNeg, SignedSubset.neg_insertNeg,
    Finset.mem_insert, Finset.mem_erase]
  by_cases h : j = i <;> simp [h]

/-- Construct a signed subset from a `{0, 1, 2}`-valued sign function on a finite ground set. -/
def SignedSubset.ofSign [Fintype N] (s : N → Fin 3) : SignedSubset N where
  pos := Finset.univ.filter (fun i => s i = 1)
  neg := Finset.univ.filter (fun i => s i = 2)
  disjoint := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have e1 : s i = 1 := (Finset.mem_filter.1 h1).2
    have e2 : s i = 2 := (Finset.mem_filter.1 h2).2
    exact absurd (e1.symm.trans e2) (by decide)

/-- Map a signed subset to its `{0, 1, 2}`-valued indicator function (`1` = pos, `2` = neg,
`0` = neither). -/
def SignedSubset.toSign [DecidableEq N] (A : SignedSubset N) (i : N) : Fin 3 :=
  if i ∈ A.pos then 1 else if i ∈ A.neg then 2 else 0

/-- Equivalence `3^N ≃ (N → Fin 3)` for finite `N`. -/
def SignedSubset.equivFunFin3 [Fintype N] [DecidableEq N] :
    SignedSubset N ≃ (N → Fin 3) where
  toFun := SignedSubset.toSign
  invFun := SignedSubset.ofSign
  left_inv A := by
    ext i
    · dsimp only [SignedSubset.ofSign]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, SignedSubset.toSign]
      by_cases h1 : i ∈ A.pos
      · simp [h1]
      · by_cases h2 : i ∈ A.neg <;> simp [h1, h2]
    · dsimp only [SignedSubset.ofSign]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, SignedSubset.toSign]
      by_cases h1 : i ∈ A.pos
      · have hn : i ∉ A.neg := Finset.disjoint_left.1 A.disjoint h1
        simp [h1, hn]
      · by_cases h2 : i ∈ A.neg <;> simp [h1, h2]
  right_inv s := by
    funext i
    simp only [SignedSubset.ofSign, SignedSubset.toSign, Finset.mem_filter, Finset.mem_univ,
      true_and]
    generalize hs : s i = v
    fin_cases v <;> simp

noncomputable instance [Fintype N] [DecidableEq N] : Fintype (SignedSubset N) :=
  Fintype.ofEquiv (N → Fin 3) SignedSubset.equivFunFin3.symm

theorem SignedSubset.card_eq [Fintype N] [DecidableEq N] :
    Fintype.card (SignedSubset N) = 3 ^ Fintype.card N := by
  rw [Fintype.card_congr SignedSubset.equivFunFin3, Fintype.card_fun, Fintype.card_fin]

/-- A signed subset `(S, T) ∈ 3^N` is an *orthant* if `S ∪ T = N`. -/
def IsOrthant [Fintype N] [DecidableEq N] (A : SignedSubset N) : Prop :=
  A.support = Finset.univ

theorem IsOrthant.support_eq [Fintype N] [DecidableEq N] {A : SignedSubset N} (h : IsOrthant A) :
    A.support = Finset.univ := h

theorem isOrthant_iff [Fintype N] [DecidableEq N] {A : SignedSubset N} :
    IsOrthant A ↔ ∀ i : N, i ∈ A.pos ∨ i ∈ A.neg := by
  simp [IsOrthant, Finset.ext_iff, SignedSubset.mem_support]

/-- Build the orthant `(S, N \ S)` from a subset `S : Finset N`. -/
def orthantOfFinset [Fintype N] [DecidableEq N] (S : Finset N) : SignedSubset N where
  pos := S
  neg := Finset.univ \ S
  disjoint := Finset.disjoint_sdiff

@[simp]
theorem pos_orthantOfFinset [Fintype N] [DecidableEq N] (S : Finset N) :
    (orthantOfFinset S).pos = S := by rfl

@[simp]
theorem neg_orthantOfFinset [Fintype N] [DecidableEq N] (S : Finset N) :
    (orthantOfFinset S).neg = Finset.univ \ S := by rfl

theorem isOrthant_orthantOfFinset [Fintype N] [DecidableEq N] (S : Finset N) :
    IsOrthant (orthantOfFinset S) := by
  rw [isOrthant_iff]
  intro i
  by_cases hi : i ∈ S
  · exact Or.inl hi
  · exact Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)

theorem eq_orthantOfFinset_of_isOrthant [Fintype N] [DecidableEq N] {A : SignedSubset N}
    (h : IsOrthant A) : A = orthantOfFinset A.pos := by
  ext i
  · rfl
  · simp only [neg_orthantOfFinset, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun hn hp => Finset.disjoint_left.1 A.disjoint hp hn,
      fun hp => (isOrthant_iff.1 h i).resolve_left hp⟩

end SignedSubset

/-! ### Bisubmodular functions, polyhedra, and base polyhedra -/

section Bisubmodular

variable {N : Type*}

/-- Linear evaluation `x(X, Y) = ∑_{i ∈ X} x i - ∑_{i ∈ Y} x i` of `x : N → ℝ` on a signed
subset `(X, Y)`. -/
def evalSigned (x : N → ℝ) (A : SignedSubset N) : ℝ :=
  (∑ i ∈ A.pos, x i) - ∑ i ∈ A.neg, x i

theorem evalSigned_eq_sum_sub (x : N → ℝ) (A : SignedSubset N) :
    evalSigned x A = (∑ i ∈ A.pos, x i) - ∑ i ∈ A.neg, x i := by rfl

@[simp]
theorem evalSigned_empty (x : N → ℝ) : evalSigned x ∅ = 0 := by
  simp [evalSigned]

theorem evalSigned_zero (A : SignedSubset N) : evalSigned (0 : N → ℝ) A = 0 := by
  simp [evalSigned]

theorem evalSigned_add (x y : N → ℝ) (A : SignedSubset N) :
    evalSigned (x + y) A = evalSigned x A + evalSigned y A := by
  simp only [evalSigned, Pi.add_apply, Finset.sum_add_distrib]
  ring

theorem evalSigned_sub (x y : N → ℝ) (A : SignedSubset N) :
    evalSigned (x - y) A = evalSigned x A - evalSigned y A := by
  simp only [evalSigned, Pi.sub_apply, Finset.sum_sub_distrib]
  ring

theorem evalSigned_smul (c : ℝ) (x : N → ℝ) (A : SignedSubset N) :
    evalSigned (c • x) A = c * evalSigned x A := by
  simp only [evalSigned, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem evalSigned_flip (x : N → ℝ) (A : SignedSubset N) :
    evalSigned x A.flip = -evalSigned x A := by
  simp [evalSigned, SignedSubset.flip]

@[simp]
theorem evalSigned_singlePos (x : N → ℝ) (i : N) :
    evalSigned x (SignedSubset.singlePos i) = x i := by
  simp [evalSigned, SignedSubset.singlePos]

@[simp]
theorem evalSigned_singleNeg (x : N → ℝ) (i : N) :
    evalSigned x (SignedSubset.singleNeg i) = -x i := by
  simp [evalSigned, SignedSubset.singleNeg]

theorem evalSigned_erase_of_mem_pos [DecidableEq N] (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∈ A.pos) : evalSigned x (A.erase i) = evalSigned x A - x i := by
  have hni : i ∉ A.neg := Finset.disjoint_left.1 A.disjoint hi
  simp only [evalSigned, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.erase_eq_of_notMem hni, Finset.sum_erase_eq_sub hi]
  ring

theorem evalSigned_erase_of_mem_neg [DecidableEq N] (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∈ A.neg) : evalSigned x (A.erase i) = evalSigned x A + x i := by
  have hni : i ∉ A.pos := Finset.disjoint_right.1 A.disjoint hi
  simp only [evalSigned, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.erase_eq_of_notMem hni, Finset.sum_erase_eq_sub hi]
  ring

theorem evalSigned_insertPos_of_notMem [DecidableEq N] (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∉ A.support) : evalSigned x (A.insertPos i) = evalSigned x A + x i := by
  rw [SignedSubset.mem_support, not_or] at hi
  simp only [evalSigned, SignedSubset.pos_insertPos, SignedSubset.neg_insertPos,
    Finset.sum_insert hi.1, Finset.erase_eq_of_notMem hi.2]
  ring

theorem evalSigned_insertNeg_of_notMem [DecidableEq N] (x : N → ℝ) {A : SignedSubset N} {i : N}
    (hi : i ∉ A.support) : evalSigned x (A.insertNeg i) = evalSigned x A - x i := by
  rw [SignedSubset.mem_support, not_or] at hi
  simp only [evalSigned, SignedSubset.pos_insertNeg, SignedSubset.neg_insertNeg,
    Finset.sum_insert hi.2, Finset.erase_eq_of_notMem hi.1]
  ring

theorem evalSigned_eq_sum_charVec [Fintype N] [DecidableEq N] (x : N → ℝ) (A : SignedSubset N) :
    evalSigned x A = ∑ i : N, (A.charVec i : ℝ) * x i := by
  have h1 : ∀ i : N, (A.charVec i : ℝ) * x i =
      (if i ∈ A.pos then x i else 0) - (if i ∈ A.neg then x i else 0) := by
    intro i
    by_cases hp : i ∈ A.pos
    · have hn : i ∉ A.neg := Finset.disjoint_left.1 A.disjoint hp
      simp [SignedSubset.charVec_of_mem_pos hp, hp, hn]
    · by_cases hn : i ∈ A.neg
      · simp [SignedSubset.charVec_of_mem_neg hn, hp, hn]
      · have hs : i ∉ A.support := by simp [SignedSubset.mem_support, hp, hn]
        simp [SignedSubset.charVec_of_notMem_support hs, hp, hn]
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, evalSigned]

/-- Modularity of `evalSigned` across reduced union and reduced intersection:
`x(A ⊔ B) + x(A ⊓ B) = x(A) + x(B)`. -/
theorem evalSigned_reducedUnion_add_reducedInter [Finite N] [DecidableEq N] (x : N → ℝ)
    (A B : SignedSubset N) :
    evalSigned x (A.reducedUnion B) + evalSigned x (A.reducedInter B) =
      evalSigned x A + evalSigned x B := by
  have := Fintype.ofFinite N
  simp only [evalSigned_eq_sum_charVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := SignedSubset.charVec_reducedUnion_add_reducedInter A B i
  have hR : ((A.reducedUnion B).charVec i : ℝ) + ((A.reducedInter B).charVec i : ℝ) =
      (A.charVec i : ℝ) + (B.charVec i : ℝ) := by exact_mod_cast h
  rw [← add_mul, hR, add_mul]

/-- Linear functional `x ↦ -x(X, Y)` on `N → ℝ` for interfacing with `TauCeti.polyhedron`. -/
def negEvalSignedDual (A : SignedSubset N) : Module.Dual ℝ (N → ℝ) where
  toFun x := -evalSigned x A
  map_add' x y := by rw [evalSigned_add]; ring
  map_smul' c x := by simp [evalSigned_smul]

@[simp]
theorem negEvalSignedDual_apply (A : SignedSubset N) (x : N → ℝ) :
    negEvalSignedDual A x = -evalSigned x A := by rfl

/-- A function `f : 3^N → ℝ` is *bisubmodular* if
`f(A ⊔ B) + f(A ⊓ B) ≤ f(A) + f(B)` for all `A, B ∈ 3^N` (eq. `eqn:bisub_in`). -/
def IsBisubmodular [DecidableEq N] (f : SignedSubset N → ℝ) : Prop :=
  ∀ A B : SignedSubset N, f (A.reducedUnion B) + f (A.reducedInter B) ≤ f A + f B

theorem isBisubmodular_iff [DecidableEq N] {f : SignedSubset N → ℝ} :
    IsBisubmodular f ↔
      ∀ A B : SignedSubset N, f (A.reducedUnion B) + f (A.reducedInter B) ≤ f A + f B :=
  Iff.rfl

theorem IsBisubmodular.le [DecidableEq N] {f : SignedSubset N → ℝ} (hf : IsBisubmodular f)
    (A B : SignedSubset N) : f (A.reducedUnion B) + f (A.reducedInter B) ≤ f A + f B :=
  hf A B

/-- A function `f : 3^N → ℝ` is *strictly bisubmodular* if the bisubmodular inequality holds
strictly for all incomparable `A, B ∈ 3^N`, i.e., `¬(A ≤ B)` and `¬(B ≤ A)`
(eq. `eqn:bisub_strict`). -/
def IsStrictBisubmodular [DecidableEq N] (f : SignedSubset N → ℝ) : Prop :=
  IsBisubmodular f ∧
    ∀ A B : SignedSubset N, ¬(A ≤ B) → ¬(B ≤ A) →
      f (A.reducedUnion B) + f (A.reducedInter B) < f A + f B

theorem isStrictBisubmodular_iff [DecidableEq N] {f : SignedSubset N → ℝ} :
    IsStrictBisubmodular f ↔
      IsBisubmodular f ∧
        ∀ A B : SignedSubset N, ¬(A ≤ B) → ¬(B ≤ A) →
          f (A.reducedUnion B) + f (A.reducedInter B) < f A + f B :=
  Iff.rfl

theorem IsStrictBisubmodular.isBisubmodular [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsStrictBisubmodular f) : IsBisubmodular f := hf.1

theorem IsStrictBisubmodular.lt [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsStrictBisubmodular f) {A B : SignedSubset N} (h1 : ¬(A ≤ B)) (h2 : ¬(B ≤ A)) :
    f (A.reducedUnion B) + f (A.reducedInter B) < f A + f B := hf.2 A B h1 h2

/-- A *bisubmodular system* `(3^N, f)` consists of a bisubmodular function `f : 3^N → ℝ` with
`f(∅, ∅) = 0`. -/
def IsBisubmodularSystem [DecidableEq N] (f : SignedSubset N → ℝ) : Prop :=
  IsBisubmodular f ∧ f ∅ = 0

theorem isBisubmodularSystem_iff [DecidableEq N] {f : SignedSubset N → ℝ} :
    IsBisubmodularSystem f ↔ IsBisubmodular f ∧ f ∅ = 0 := Iff.rfl

theorem IsBisubmodularSystem.isBisubmodular [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) : IsBisubmodular f := hf.1

theorem IsBisubmodularSystem.map_empty [DecidableEq N] {f : SignedSubset N → ℝ}
    (hf : IsBisubmodularSystem f) : f ∅ = 0 := hf.2

/-- The bisubmodular polyhedron `P_*(f) = {x : N → ℝ | ∀ A ∈ 3^N, x(A) ≤ f(A)}`
(eq. `eqn:p_bi`). -/
def bisubmodularPolyhedron (f : SignedSubset N → ℝ) : Set (N → ℝ) :=
  {x | ∀ A : SignedSubset N, evalSigned x A ≤ f A}

theorem mem_bisubmodularPolyhedron_iff {f : SignedSubset N → ℝ} {x : N → ℝ} :
    x ∈ bisubmodularPolyhedron f ↔ ∀ A : SignedSubset N, evalSigned x A ≤ f A := Iff.rfl

/-- `P_*(f)` coincides with `TauCeti.polyhedron` for the half-space family
`-f A ≤ -evalSigned x A`. -/
theorem bisubmodularPolyhedron_eq_tauCeti_polyhedron (f : SignedSubset N → ℝ) :
    bisubmodularPolyhedron f = TauCeti.polyhedron negEvalSignedDual (fun A => -f A) := by
  ext x
  simp only [mem_bisubmodularPolyhedron_iff, TauCeti.mem_polyhedron, negEvalSignedDual_apply,
    neg_le_neg_iff]

/-- The base polyhedron `B_{(S, T)}(f) = {x ∈ P_*(f) | x(S, T) = f(S, T)}` associated with a
signed subset (typically an orthant) `(S, T)`. -/
def basePolyhedron (f : SignedSubset N → ℝ) (A : SignedSubset N) : Set (N → ℝ) :=
  {x ∈ bisubmodularPolyhedron f | evalSigned x A = f A}

theorem mem_basePolyhedron_iff {f : SignedSubset N → ℝ} {A : SignedSubset N} {x : N → ℝ} :
    x ∈ basePolyhedron f A ↔ x ∈ bisubmodularPolyhedron f ∧ evalSigned x A = f A := Iff.rfl

end Bisubmodular

/-! ### Bidirected graphs, signed posets, ideals, transitive closure, and Hasse diagrams -/

section BidirectedGraph

variable {N : Type*}

/-- Inner product `⟨v, w⟩ = ∑_{i ∈ N} v i * w i` on `ℤ^N`. -/
def dotInt [Fintype N] (v w : N → ℤ) : ℤ :=
  ∑ i : N, v i * w i

theorem dotInt_eq_sum [Fintype N] (v w : N → ℤ) :
    dotInt v w = ∑ i : N, v i * w i := by rfl

theorem dotInt_add_left [Fintype N] (v₁ v₂ w : N → ℤ) :
    dotInt (v₁ + v₂) w = dotInt v₁ w + dotInt v₂ w := by
  simp only [dotInt, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dotInt_neg_left [Fintype N] (v w : N → ℤ) :
    dotInt (-v) w = -dotInt v w := by
  simp only [dotInt, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dotInt_smul_left [Fintype N] (c : ℕ) (v w : N → ℤ) :
    dotInt (c • v) w = (c : ℤ) * dotInt v w := by
  simp only [dotInt, Pi.smul_apply, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]

theorem evalSigned_castInt_eq_dotInt [Fintype N] [DecidableEq N] (v : N → ℤ)
    (A : SignedSubset N) :
    evalSigned (fun i => (v i : ℝ)) A = (dotInt v A.charVec : ℝ) := by
  rw [evalSigned_eq_sum_charVec, dotInt]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [DecidableEq N]

/-- Arc boundary vector `e_i - e_j` (tail at `i`, head at `j`). -/
def arcDiff (i j : N) : N → ℤ :=
  Pi.single i 1 - Pi.single j 1

/-- Arc boundary vector `e_i + e_j` (two tails, at `i` and `j`; selfloop `2 e_i` if `i = j`). -/
def arcPos (i j : N) : N → ℤ :=
  Pi.single i 1 + Pi.single j 1

/-- Arc boundary vector `-e_i - e_j` (two heads, at `i` and `j`; selfloop `-2 e_i` if `i = j`). -/
def arcNeg (i j : N) : N → ℤ :=
  -(Pi.single i 1 + Pi.single j 1)

@[simp]
theorem neg_arcDiff (i j : N) : -arcDiff i j = arcDiff j i := by
  simp [arcDiff]

@[simp]
theorem neg_arcPos (i j : N) : -arcPos i j = arcNeg i j := by rfl

@[simp]
theorem neg_arcNeg (i j : N) : -arcNeg i j = arcPos i j := by
  simp [arcPos, arcNeg]

theorem arcPos_comm (i j : N) : arcPos i j = arcPos j i := add_comm _ _

theorem arcNeg_comm (i j : N) : arcNeg i j = arcNeg j i := by
  simp [arcNeg, add_comm]

theorem arcDiff_apply (i j k : N) :
    arcDiff i j k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  simp [arcDiff, Pi.single_apply]

theorem arcPos_apply (i j k : N) :
    arcPos i j k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
  simp [arcPos, Pi.single_apply]

theorem arcNeg_apply (i j k : N) :
    arcNeg i j k = -((if k = i then 1 else 0) + (if k = j then 1 else 0)) := by
  simp [arcNeg, Pi.single_apply]

theorem dotInt_arcDiff [Fintype N] (i j : N) (w : N → ℤ) :
    dotInt (arcDiff i j) w = w i - w j := by
  simp [dotInt, arcDiff_apply, sub_mul]

theorem dotInt_arcPos [Fintype N] (i j : N) (w : N → ℤ) :
    dotInt (arcPos i j) w = w i + w j := by
  simp [dotInt, arcPos_apply, add_mul, Finset.sum_add_distrib]

theorem dotInt_arcNeg [Fintype N] (i j : N) (w : N → ℤ) :
    dotInt (arcNeg i j) w = -(w i + w j) := by
  simp [dotInt, arcNeg_apply, add_mul, Finset.sum_add_distrib]

/-- A vector `v : N → ℤ` is a valid bidirected arc boundary if it equals `e_i - e_j` (`i ≠ j`),
`e_i + e_j`, or `-e_i - e_j` (prohibiting redundant selfloops `e_i - e_i = 0`). -/
def IsBidirectedBoundary (v : N → ℤ) : Prop :=
  (∃ i j : N, i ≠ j ∧ v = arcDiff i j) ∨
  (∃ i j : N, v = arcPos i j) ∨
  (∃ i j : N, v = arcNeg i j)

theorem isBidirectedBoundary_arcDiff {i j : N} (hij : i ≠ j) :
    IsBidirectedBoundary (arcDiff i j) :=
  Or.inl ⟨i, j, hij, rfl⟩

theorem isBidirectedBoundary_arcPos (i j : N) :
    IsBidirectedBoundary (arcPos i j) :=
  Or.inr (Or.inl ⟨i, j, rfl⟩)

theorem isBidirectedBoundary_arcNeg (i j : N) :
    IsBidirectedBoundary (arcNeg i j) :=
  Or.inr (Or.inr ⟨i, j, rfl⟩)

theorem IsBidirectedBoundary.ne_zero {v : N → ℤ} (hv : IsBidirectedBoundary v) : v ≠ 0 := by
  intro h0
  rcases hv with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · have := congrFun h0 i
    simp [arcDiff_apply, hij] at this
  · have := congrFun h0 i
    by_cases hij : i = j <;> simp [arcPos_apply, hij] at this
  · have := congrFun h0 i
    by_cases hij : i = j <;> simp [arcNeg_apply, hij] at this

theorem IsBidirectedBoundary.neg {v : N → ℤ} (hv : IsBidirectedBoundary v) :
    IsBidirectedBoundary (-v) := by
  rcases hv with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
  · exact Or.inl ⟨j, i, hij.symm, neg_arcDiff i j⟩
  · exact Or.inr (Or.inr ⟨i, j, neg_arcPos i j⟩)
  · exact Or.inr (Or.inl ⟨i, j, neg_arcNeg i j⟩)

/-- A valid boundary vector `v` is a selfloop if `v = 2 e_i` or `v = -2 e_i` for some `i`. -/
def IsSelfloop (v : N → ℤ) : Prop :=
  ∃ i : N, v = arcPos i i ∨ v = arcNeg i i

/-- Two boundary vectors `v, w` are oppositely incident at a common vertex `k` if
`v k * w k < 0`. -/
def OppositelyIncident (v w : N → ℤ) : Prop :=
  ∃ k : N, v k * w k < 0

/-- Two boundary vectors `v, w` are selfloops incident to distinct vertices `i ≠ j`. -/
def DiffVertexSelfloops (v w : N → ℤ) : Prop :=
  ∃ i j : N, i ≠ j ∧ (v = arcPos i i ∨ v = arcNeg i i) ∧ (w = arcPos j j ∨ w = arcNeg j j)

theorem isBidirectedBoundary_iff {v : N → ℤ} :
    IsBidirectedBoundary v ↔
      (∃ i j : N, i ≠ j ∧ v = arcDiff i j) ∨
      (∃ i j : N, v = arcPos i j) ∨
      (∃ i j : N, v = arcNeg i j) := Iff.rfl

theorem isSelfloop_iff {v : N → ℤ} :
    IsSelfloop v ↔ ∃ i : N, v = arcPos i i ∨ v = arcNeg i i := Iff.rfl

omit [DecidableEq N] in
theorem oppositelyIncident_iff {v w : N → ℤ} :
    OppositelyIncident v w ↔ ∃ k : N, v k * w k < 0 := Iff.rfl

theorem diffVertexSelfloops_iff {v w : N → ℤ} :
    DiffVertexSelfloops v w ↔
      ∃ i j : N, i ≠ j ∧ (v = arcPos i i ∨ v = arcNeg i i) ∧
        (w = arcPos j j ∨ w = arcNeg j j) := Iff.rfl

theorem IsBidirectedBoundary.add_of_oppositelyIncident {v w : N → ℤ}
    (hv : IsBidirectedBoundary v) (hw : IsBidirectedBoundary w)
    (hns : ¬ (IsSelfloop v ∧ IsSelfloop w)) (hopp : OppositelyIncident v w)
    (hne : v + w ≠ 0) : IsBidirectedBoundary (v + w) := by
  obtain ⟨k, hk⟩ := hopp
  have hpos_of : ∀ u : N → ℤ, IsBidirectedBoundary u → 0 < u k →
      u = arcPos k k ∨ (∃ a : N, a ≠ k ∧ u = arcPos k a) ∨
        (∃ a : N, a ≠ k ∧ u = arcDiff k a) := by
    intro u hu huk
    rcases hu with ⟨i, j, hij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    · rw [arcDiff_apply] at huk
      have hki : k = i := by by_contra h; split_ifs at huk <;> omega
      subst hki; exact Or.inr (Or.inr ⟨j, hij.symm, rfl⟩)
    · rw [arcPos_apply] at huk
      by_cases hki : k = i
      · subst hki
        by_cases hkj : k = j
        · subst hkj; exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨j, Ne.symm hkj, rfl⟩)
      · have hkj : k = j := by by_contra h; simp [hki, h] at huk
        subst hkj
        exact Or.inr (Or.inl ⟨i, Ne.symm hki, arcPos_comm i k⟩)
    · rw [arcNeg_apply] at huk
      split_ifs at huk <;> omega
  have hneg_of : ∀ u : N → ℤ, IsBidirectedBoundary u → u k < 0 →
      u = arcNeg k k ∨ (∃ b : N, b ≠ k ∧ u = arcNeg k b) ∨
        (∃ b : N, b ≠ k ∧ u = arcDiff b k) := by
    intro u hu huk
    have hneg := hpos_of (-u) hu.neg (by simp [huk])
    rcases hneg with h | ⟨b, hbk, h⟩ | ⟨b, hbk, h⟩
    · left; exact neg_eq_iff_eq_neg.1 h
    · right; left; exact ⟨b, hbk, neg_eq_iff_eq_neg.1 h⟩
    · right; right
      refine ⟨b, hbk, ?_⟩
      have := neg_eq_iff_eq_neg.1 h
      simpa [neg_arcDiff] using this
  have hmain : ∀ u₁ u₂ : N → ℤ, IsBidirectedBoundary u₁ → IsBidirectedBoundary u₂ →
      ¬ (IsSelfloop u₁ ∧ IsSelfloop u₂) → 0 < u₁ k → u₂ k < 0 → u₁ + u₂ ≠ 0 →
      IsBidirectedBoundary (u₁ + u₂) := by
    intro u₁ u₂ hu₁ hu₂ hns' h1 h2 hne'
    rcases hpos_of u₁ hu₁ h1 with rfl | ⟨a, hak, rfl⟩ | ⟨a, hak, rfl⟩ <;>
      rcases hneg_of u₂ hu₂ h2 with rfl | ⟨b, hbk, rfl⟩ | ⟨b, hbk, rfl⟩
    · exact absurd ⟨⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩⟩ hns'
    · refine Or.inl ⟨k, b, hbk.symm, ?_⟩
      funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
    · refine Or.inr (Or.inl ⟨k, b, ?_⟩)
      funext x; simp [arcPos_apply, arcDiff_apply]
    · refine Or.inl ⟨a, k, hak, ?_⟩
      funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
    · by_cases hab : a = b
      · subst hab
        exfalso; apply hne'; funext x; simp [arcPos_apply, arcNeg_apply]
      · refine Or.inl ⟨a, b, hab, ?_⟩
        funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
    · refine Or.inr (Or.inl ⟨a, b, ?_⟩)
      funext x; simp [arcPos_apply, arcDiff_apply]; ring
    · refine Or.inr (Or.inr ⟨k, a, ?_⟩)
      funext x; simp [arcNeg_apply, arcDiff_apply]; ring
    · refine Or.inr (Or.inr ⟨a, b, ?_⟩)
      funext x; simp [arcNeg_apply, arcDiff_apply]; ring
    · by_cases hab : b = a
      · subst hab
        exfalso; apply hne'; funext x; simp [arcDiff_apply]
      · refine Or.inl ⟨b, a, hab, ?_⟩
        funext x; simp [arcDiff_apply]
  rcases mul_neg_iff.1 hk with ⟨hv', hw'⟩ | ⟨hv', hw'⟩
  · exact hmain v w hv hw hns hv' hw' hne
  · rw [add_comm] at hne ⊢
    exact hmain w v hw hv (fun h => hns ⟨h.2, h.1⟩) hw' hv' hne

theorem isBidirectedBoundary_of_two_smul_eq_selfloops {v w u : N → ℤ}
    (hd : DiffVertexSelfloops v w) (h2 : 2 • u = v + w) : IsBidirectedBoundary u := by
  obtain ⟨i, j, hij, hv, hw⟩ := hd
  have hhalf : ∀ target : N → ℤ, v + w = 2 • target → u = target := by
    intro target ht
    funext x
    have hx := congrFun (h2.trans ht) x
    simp only [Pi.smul_apply, nsmul_eq_mul] at hx
    omega
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · refine Or.inr (Or.inl ⟨i, j, hhalf (arcPos i j) ?_⟩)
    funext x; simp [arcPos_apply]; ring
  · refine Or.inl ⟨i, j, hij, hhalf (arcDiff i j) ?_⟩
    funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
  · refine Or.inl ⟨j, i, hij.symm, hhalf (arcDiff j i) ?_⟩
    funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring
  · refine Or.inr (Or.inr ⟨i, j, hhalf (arcNeg i j) ?_⟩)
    funext x; simp [arcNeg_apply]; ring

end BidirectedGraph

section BidirectedGraphStruct

/-- A (simple) bidirected graph `G = (N, A; ∂)` represented by its set of valid arc boundary
vectors in `ℤ^N`. -/
@[ext]
structure BidirectedGraph (N : Type*) [DecidableEq N] where
  /-- The set of arc boundary vectors. -/
  arcs : Set (N → ℤ)
  /-- Every arc has a valid bidirected boundary (`e_i - e_j` with `i ≠ j`, `e_i + e_j`, or
  `-e_i - e_j`). -/
  valid : ∀ v ∈ arcs, IsBidirectedBoundary v

end BidirectedGraphStruct

section BidirectedGraph

variable {N : Type*} [DecidableEq N]

/-- Property (i) of a signed poset: no two arcs `v, v'` have `v' = -v`. -/
def BidirectedGraph.NoOpposingArcs (G : BidirectedGraph N) : Prop :=
  ∀ v ∈ G.arcs, -v ∉ G.arcs

theorem BidirectedGraph.noOpposingArcs_iff {G : BidirectedGraph N} :
    G.NoOpposingArcs ↔ ∀ v ∈ G.arcs, -v ∉ G.arcs := Iff.rfl

/-- Properties (ii) and (iii) of a signed poset (transitivity). -/
def BidirectedGraph.IsTransitive (G : BidirectedGraph N) : Prop :=
  (∀ v ∈ G.arcs, ∀ w ∈ G.arcs, ¬ (IsSelfloop v ∧ IsSelfloop w) →
    OppositelyIncident v w → v + w ≠ 0 → v + w ∈ G.arcs) ∧
  (∀ v ∈ G.arcs, ∀ w ∈ G.arcs, DiffVertexSelfloops v w →
    ∃ u ∈ G.arcs, 2 • u = v + w)

theorem BidirectedGraph.isTransitive_iff {G : BidirectedGraph N} :
    G.IsTransitive ↔
      (∀ v ∈ G.arcs, ∀ w ∈ G.arcs, ¬ (IsSelfloop v ∧ IsSelfloop w) →
        OppositelyIncident v w → v + w ≠ 0 → v + w ∈ G.arcs) ∧
      (∀ v ∈ G.arcs, ∀ w ∈ G.arcs, DiffVertexSelfloops v w →
        ∃ u ∈ G.arcs, 2 • u = v + w) := Iff.rfl

/-- A bidirected graph is a *signed poset* if it satisfies (i) no opposing arcs and
(ii)–(iii) transitivity (Section 2.2). -/
def BidirectedGraph.IsSignedPoset (G : BidirectedGraph N) : Prop :=
  G.NoOpposingArcs ∧ G.IsTransitive

theorem BidirectedGraph.isSignedPoset_iff {G : BidirectedGraph N} :
    G.IsSignedPoset ↔ G.NoOpposingArcs ∧ G.IsTransitive := Iff.rfl

theorem BidirectedGraph.IsSignedPoset.noOpposingArcs {G : BidirectedGraph N}
    (h : G.IsSignedPoset) : G.NoOpposingArcs := h.1

theorem BidirectedGraph.IsSignedPoset.isTransitive {G : BidirectedGraph N}
    (h : G.IsSignedPoset) : G.IsTransitive := h.2

/-- Inductive membership relation for the transitive closure `G̃` of a set of boundary vectors. -/
inductive TransitiveClosureMem (A : Set (N → ℤ)) : (N → ℤ) → Prop
  | base {v : N → ℤ} : v ∈ A → TransitiveClosureMem A v
  | add {v w : N → ℤ} : TransitiveClosureMem A v → TransitiveClosureMem A w →
      ¬ (IsSelfloop v ∧ IsSelfloop w) → OppositelyIncident v w → v + w ≠ 0 →
      TransitiveClosureMem A (v + w)
  | half_selfloops {v w u : N → ℤ} : TransitiveClosureMem A v → TransitiveClosureMem A w →
      DiffVertexSelfloops v w → 2 • u = v + w → TransitiveClosureMem A u

/-- The transitive closure `G̃` of a bidirected graph `G` (smallest transitive bidirected graph
containing `G`). -/
def BidirectedGraph.transitiveClosure (G : BidirectedGraph N) : BidirectedGraph N where
  arcs := {v | TransitiveClosureMem G.arcs v}
  valid := by
    intro v hv
    induction hv with
    | base h => exact G.valid _ h
    | add _ _ hns hopp hne ihv ihw =>
      exact IsBidirectedBoundary.add_of_oppositelyIncident ihv ihw hns hopp hne
    | half_selfloops _ _ hd h2 _ _ =>
      exact isBidirectedBoundary_of_two_smul_eq_selfloops hd h2

theorem BidirectedGraph.mem_transitiveClosure_iff {G : BidirectedGraph N} {v : N → ℤ} :
    v ∈ G.transitiveClosure.arcs ↔ TransitiveClosureMem G.arcs v := Iff.rfl

theorem BidirectedGraph.subset_transitiveClosure (G : BidirectedGraph N) :
    G.arcs ⊆ G.transitiveClosure.arcs :=
  fun _ hv => TransitiveClosureMem.base hv

theorem BidirectedGraph.isTransitive_transitiveClosure (G : BidirectedGraph N) :
    G.transitiveClosure.IsTransitive := by
  refine ⟨fun v hv w hw hns hopp hne => TransitiveClosureMem.add hv hw hns hopp hne,
    fun v hv w hw hd => ?_⟩
  obtain ⟨i, j, hij, hv', hw'⟩ := hd
  rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
  · refine ⟨arcPos i j,
      TransitiveClosureMem.half_selfloops hv hw ⟨i, j, hij, Or.inl rfl, Or.inl rfl⟩ ?_, ?_⟩ <;>
      (funext x; simp [arcPos_apply]; ring)
  · refine ⟨arcDiff i j,
      TransitiveClosureMem.half_selfloops hv hw ⟨i, j, hij, Or.inl rfl, Or.inr rfl⟩ ?_, ?_⟩ <;>
      (funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring)
  · refine ⟨arcDiff j i,
      TransitiveClosureMem.half_selfloops hv hw ⟨i, j, hij, Or.inr rfl, Or.inl rfl⟩ ?_, ?_⟩ <;>
      (funext x; simp [arcPos_apply, arcNeg_apply, arcDiff_apply]; ring)
  · refine ⟨arcNeg i j,
      TransitiveClosureMem.half_selfloops hv hw ⟨i, j, hij, Or.inr rfl, Or.inr rfl⟩ ?_, ?_⟩ <;>
      (funext x; simp [arcNeg_apply]; ring)

theorem BidirectedGraph.transitiveClosure_subset {G H : BidirectedGraph N}
    (hsub : G.arcs ⊆ H.arcs) (hH : H.IsTransitive) :
    G.transitiveClosure.arcs ⊆ H.arcs := by
  intro v hv
  induction hv with
  | base h => exact hsub h
  | add _ _ hns hopp hne ihv ihw => exact hH.1 _ ihv _ ihw hns hopp hne
  | @half_selfloops v₁ v₂ u _ _ hd h2 ihv ihw =>
    obtain ⟨u', hu', h2'⟩ := hH.2 _ ihv _ ihw hd
    have heq : u' = u := by
      funext x
      have hx := congrFun (h2'.trans h2.symm) x
      simp only [Pi.smul_apply, nsmul_eq_mul] at hx
      omega
    exact heq ▸ hu'

theorem BidirectedGraph.transitiveClosure_eq_self {G : BidirectedGraph N} (hG : G.IsTransitive) :
    G.transitiveClosure = G :=
  BidirectedGraph.ext (Subset.antisymm (G.transitiveClosure_subset Subset.rfl hG)
    G.subset_transitiveClosure)

theorem BidirectedGraph.transitiveClosure_mono {G H : BidirectedGraph N}
    (hsub : G.arcs ⊆ H.arcs) : G.transitiveClosure.arcs ⊆ H.transitiveClosure.arcs :=
  G.transitiveClosure_subset (hsub.trans H.subset_transitiveClosure)
    H.isTransitive_transitiveClosure

/-- A bidirected graph is *acyclic* if its transitive closure has no opposing arcs (i.e. is a
signed poset). -/
def BidirectedGraph.IsAcyclic (G : BidirectedGraph N) : Prop :=
  G.transitiveClosure.NoOpposingArcs

theorem BidirectedGraph.isAcyclic_iff {G : BidirectedGraph N} :
    G.IsAcyclic ↔ G.transitiveClosure.NoOpposingArcs := Iff.rfl

/-- The collection `ℐ(G)` of ideals of a bidirected graph `G`: all `(X, Y) ∈ 3^N` such that
`⟨v, χ_{(X, Y)}⟩ ≤ 0` for all `v ∈ G.arcs` (eq. `eqn:ideal`). -/
def BidirectedGraph.ideals [Fintype N] (G : BidirectedGraph N) : Set (SignedSubset N) :=
  {A | ∀ v ∈ G.arcs, dotInt v A.charVec ≤ 0}

theorem BidirectedGraph.mem_ideals_iff [Fintype N] {G : BidirectedGraph N} {A : SignedSubset N} :
    A ∈ G.ideals ↔ ∀ v ∈ G.arcs, dotInt v A.charVec ≤ 0 := Iff.rfl

/-- An arc `v ∈ G.arcs` is *one-step reducible* in `G` if it can be obtained by transitivity
rule (ii) or (iii) from arcs in `G`. -/
def BidirectedGraph.IsReducibleArc (G : BidirectedGraph N) (v : N → ℤ) : Prop :=
  (∃ w₁ ∈ G.arcs, ∃ w₂ ∈ G.arcs, ¬ (IsSelfloop w₁ ∧ IsSelfloop w₂) ∧
      OppositelyIncident w₁ w₂ ∧ v = w₁ + w₂) ∨
  (∃ w₁ ∈ G.arcs, ∃ w₂ ∈ G.arcs, DiffVertexSelfloops w₁ w₂ ∧ 2 • v = w₁ + w₂)

theorem BidirectedGraph.isReducibleArc_iff {G : BidirectedGraph N} {v : N → ℤ} :
    G.IsReducibleArc v ↔
      (∃ w₁ ∈ G.arcs, ∃ w₂ ∈ G.arcs, ¬ (IsSelfloop w₁ ∧ IsSelfloop w₂) ∧
        OppositelyIncident w₁ w₂ ∧ v = w₁ + w₂) ∨
      (∃ w₁ ∈ G.arcs, ∃ w₂ ∈ G.arcs, DiffVertexSelfloops w₁ w₂ ∧ 2 • v = w₁ + w₂) := Iff.rfl

/-- The Hasse diagram `ℋ(G)` of an acyclic bidirected graph `G`: the irreducible arcs of its
transitive closure `G̃`. -/
def BidirectedGraph.hasseDiagram (G : BidirectedGraph N) : BidirectedGraph N where
  arcs := {v ∈ G.transitiveClosure.arcs | ¬ G.transitiveClosure.IsReducibleArc v}
  valid := fun v hv => G.transitiveClosure.valid v hv.1

theorem BidirectedGraph.mem_hasseDiagram_iff {G : BidirectedGraph N} {v : N → ℤ} :
    v ∈ G.hasseDiagram.arcs ↔
      v ∈ G.transitiveClosure.arcs ∧ ¬ G.transitiveClosure.IsReducibleArc v := Iff.rfl

theorem BidirectedGraph.hasseDiagram_arcs_subset (G : BidirectedGraph N) :
    G.hasseDiagram.arcs ⊆ G.transitiveClosure.arcs :=
  fun _ hv => hv.1

/-- `H` is the minimum generating subgraph of `G̃` (the defining characterization of a Hasse
diagram, Section 2.2). -/
def BidirectedGraph.IsHasseDiagramOf (H G : BidirectedGraph N) : Prop :=
  H.transitiveClosure = G.transitiveClosure ∧
    ∀ K : BidirectedGraph N, K.transitiveClosure = G.transitiveClosure → H.arcs ⊆ K.arcs

theorem BidirectedGraph.isHasseDiagramOf_iff {H G : BidirectedGraph N} :
    H.IsHasseDiagramOf G ↔
      H.transitiveClosure = G.transitiveClosure ∧
        ∀ K : BidirectedGraph N, K.transitiveClosure = G.transitiveClosure → H.arcs ⊆ K.arcs :=
  Iff.rfl

/-- The augmented bidirected graph `G'(G, a)` obtained by adding `-a` to `G`
(Section 2.2, Theorem `th:adjac`). -/
def BidirectedGraph.addNegArc (G : BidirectedGraph N) (a : N → ℤ)
    (ha : IsBidirectedBoundary a) : BidirectedGraph N where
  arcs := insert (-a) G.arcs
  valid := by
    intro v hv
    rcases Set.mem_insert_iff.1 hv with rfl | hv'
    · exact ha.neg
    · exact G.valid v hv'

theorem BidirectedGraph.mem_addNegArc_iff {G : BidirectedGraph N} {a v : N → ℤ}
    (ha : IsBidirectedBoundary a) :
    v ∈ (G.addNegArc a ha).arcs ↔ v = -a ∨ v ∈ G.arcs := Iff.rfl

end BidirectedGraph

/-! ### Tight family `ℱ(x)`, saturation, dependence, `G(x)`, and capacity functions -/

section VertexObjects

variable {N : Type*}

/-- The tight family `ℱ(x) = {(X, Y) ∈ 3^N | x(X, Y) = f(X, Y)}` for `x ∈ P_*(f)`
(eq. `eq:f_x`). -/
def tightFamily (f : SignedSubset N → ℝ) (x : N → ℝ) : Set (SignedSubset N) :=
  {A | evalSigned x A = f A}

theorem mem_tightFamily_iff {f : SignedSubset N → ℝ} {x : N → ℝ} {A : SignedSubset N} :
    A ∈ tightFamily f x ↔ evalSigned x A = f A := Iff.rfl

/-- Positive saturation set `sat^{(+)}(x) = {i ∈ N | ∀ α > 0, x + α χ_i ∉ P_*(f)}`. -/
def satPos [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) : Set N :=
  {i | ∀ α : ℝ, 0 < α → x + α • Pi.single i (1 : ℝ) ∉ bisubmodularPolyhedron f}

/-- Negative saturation set `sat^{(-)}(x) = {i ∈ N | ∀ α > 0, x - α χ_i ∉ P_*(f)}`. -/
def satNeg [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) : Set N :=
  {i | ∀ α : ℝ, 0 < α → x - α • Pi.single i (1 : ℝ) ∉ bisubmodularPolyhedron f}

theorem mem_satPos_iff [DecidableEq N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i : N} :
    i ∈ satPos f x ↔ ∀ α : ℝ, 0 < α → x + α • Pi.single i (1 : ℝ) ∉ bisubmodularPolyhedron f :=
  Iff.rfl

theorem mem_satNeg_iff [DecidableEq N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i : N} :
    i ∈ satNeg f x ↔ ∀ α : ℝ, 0 < α → x - α • Pi.single i (1 : ℝ) ∉ bisubmodularPolyhedron f :=
  Iff.rfl

/-- The positive signed dependence `dep(x, +i) = ⊓ {(X, Y) ∈ ℱ(x) | i ∈ X}` for
`i ∈ sat^{(+)}(x)`, totalized to `∅` when `{A ∈ ℱ(x) | i ∈ A.pos}` is empty (eq. `eq:dep_i`). -/
noncomputable def depPos [Fintype N] (f : SignedSubset N → ℝ) (x : N → ℝ) (i : N) :
    SignedSubset N := by
  classical
  exact if h : ∃ A ∈ tightFamily f x, i ∈ A.pos then
    { pos := Finset.univ.filter fun j => ∀ A ∈ tightFamily f x, i ∈ A.pos → j ∈ A.pos
      neg := Finset.univ.filter fun j => ∀ A ∈ tightFamily f x, i ∈ A.pos → j ∈ A.neg
      disjoint := by
        obtain ⟨A₀, hA₀, hi₀⟩ := h
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact Finset.disjoint_left.1 A₀.disjoint
          ((Finset.mem_filter.1 hj1).2 A₀ hA₀ hi₀)
          ((Finset.mem_filter.1 hj2).2 A₀ hA₀ hi₀) }
  else ∅

/-- The negative signed dependence `dep(x, -i) = ⊓ {(X, Y) ∈ ℱ(x) | i ∈ Y}` for
`i ∈ sat^{(-)}(x)`, totalized to `∅` when `{A ∈ ℱ(x) | i ∈ A.neg}` is empty
(eq. `eq:dep_-i`). -/
noncomputable def depNeg [Fintype N] (f : SignedSubset N → ℝ) (x : N → ℝ) (i : N) :
    SignedSubset N := by
  classical
  exact if h : ∃ A ∈ tightFamily f x, i ∈ A.neg then
    { pos := Finset.univ.filter fun j => ∀ A ∈ tightFamily f x, i ∈ A.neg → j ∈ A.pos
      neg := Finset.univ.filter fun j => ∀ A ∈ tightFamily f x, i ∈ A.neg → j ∈ A.neg
      disjoint := by
        obtain ⟨A₀, hA₀, hi₀⟩ := h
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact Finset.disjoint_left.1 A₀.disjoint
          ((Finset.mem_filter.1 hj1).2 A₀ hA₀ hi₀)
          ((Finset.mem_filter.1 hj2).2 A₀ hA₀ hi₀) }
  else ∅

theorem mem_depPos_pos_iff [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i j : N}
    (h : ∃ A ∈ tightFamily f x, i ∈ A.pos) :
    j ∈ (depPos f x i).pos ↔ ∀ A ∈ tightFamily f x, i ∈ A.pos → j ∈ A.pos := by
  classical
  simp [depPos, h]

theorem mem_depPos_neg_iff [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i j : N}
    (h : ∃ A ∈ tightFamily f x, i ∈ A.pos) :
    j ∈ (depPos f x i).neg ↔ ∀ A ∈ tightFamily f x, i ∈ A.pos → j ∈ A.neg := by
  classical
  simp [depPos, h]

theorem mem_depNeg_pos_iff [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i j : N}
    (h : ∃ A ∈ tightFamily f x, i ∈ A.neg) :
    j ∈ (depNeg f x i).pos ↔ ∀ A ∈ tightFamily f x, i ∈ A.neg → j ∈ A.pos := by
  classical
  simp [depNeg, h]

theorem mem_depNeg_neg_iff [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i j : N}
    (h : ∃ A ∈ tightFamily f x, i ∈ A.neg) :
    j ∈ (depNeg f x i).neg ↔ ∀ A ∈ tightFamily f x, i ∈ A.neg → j ∈ A.neg := by
  classical
  simp [depNeg, h]

theorem depPos_eq_empty_of_not_exists [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i : N}
    (h : ¬ ∃ A ∈ tightFamily f x, i ∈ A.pos) : depPos f x i = ∅ := by
  classical
  simp [depPos, h]

theorem depNeg_eq_empty_of_not_exists [Fintype N] {f : SignedSubset N → ℝ} {x : N → ℝ} {i : N}
    (h : ¬ ∃ A ∈ tightFamily f x, i ∈ A.neg) : depNeg f x i = ∅ := by
  classical
  simp [depNeg, h]

/-- The raw bidirected graph `G(ℱ(x))` defined by conditions (1a)–(1b) and (2a)–(2c) of
Section 2.2. -/
noncomputable def vertexGraphRaw [Fintype N] [DecidableEq N] (f : SignedSubset N → ℝ)
    (x : N → ℝ) : BidirectedGraph N where
  arcs :=
    {v | (∃ i : N, i ∉ satPos f x ∧ v = arcPos i i) ∨
         (∃ i : N, i ∉ satNeg f x ∧ v = arcNeg i i) ∨
         (∃ i j : N, i ≠ j ∧
            ((i ∈ satPos f x ∧ j ∈ (depPos f x i).pos) ∨
             (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).neg)) ∧ v = arcDiff i j) ∨
         (∃ i j : N, i ≠ j ∧
            ((i ∈ satPos f x ∧ j ∈ (depPos f x i).neg) ∨
             (j ∈ satPos f x ∧ i ∈ (depPos f x j).neg)) ∧ v = arcPos i j) ∨
         (∃ i j : N, i ≠ j ∧
            ((i ∈ satNeg f x ∧ j ∈ (depNeg f x i).pos) ∨
             (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).pos)) ∧ v = arcNeg i j)}
  valid := by
    intro v hv
    rcases hv with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩ | ⟨i, j, hij, _, rfl⟩ |
        ⟨i, j, _, _, rfl⟩ | ⟨i, j, _, _, rfl⟩
    · exact Or.inr (Or.inl ⟨i, i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, i, rfl⟩)
    · exact Or.inl ⟨i, j, hij, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, j, rfl⟩)

/-- The canonical transitive bidirected graph associated with any family `ℱ ⊆ 3^N`: all valid
boundary vectors `v` with `⟨v, χ_A⟩ ≤ 0` for every `A ∈ ℱ`. -/
def familyBidirectedGraph [Fintype N] [DecidableEq N] (F : Set (SignedSubset N)) :
    BidirectedGraph N where
  arcs := {v | IsBidirectedBoundary v ∧ ∀ A ∈ F, dotInt v A.charVec ≤ 0}
  valid := fun _ hv => hv.1

theorem mem_familyBidirectedGraph_iff [Fintype N] [DecidableEq N] {F : Set (SignedSubset N)}
    {v : N → ℤ} :
    v ∈ (familyBidirectedGraph F).arcs ↔
      IsBidirectedBoundary v ∧ ∀ A ∈ F, dotInt v A.charVec ≤ 0 := Iff.rfl

/-- The signed poset `G(x)` (transitive closure of `G(ℱ(x))`, equal to
`familyBidirectedGraph (tightFamily f x)`) associated with `x ∈ P_*(f)`. -/
def vertexSignedPoset [Fintype N] [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) :
    BidirectedGraph N :=
  familyBidirectedGraph (tightFamily f x)

theorem vertexSignedPoset_eq_familyBidirectedGraph [Fintype N] [DecidableEq N]
    (f : SignedSubset N → ℝ) (x : N → ℝ) :
    vertexSignedPoset f x = familyBidirectedGraph (tightFamily f x) := by rfl

theorem mem_vertexSignedPoset_iff [Fintype N] [DecidableEq N] {f : SignedSubset N → ℝ}
    {x : N → ℝ} {v : N → ℤ} :
    v ∈ (vertexSignedPoset f x).arcs ↔
      IsBidirectedBoundary v ∧ ∀ A ∈ tightFamily f x, dotInt v A.charVec ≤ 0 := Iff.rfl

/-- The Hasse diagram `ℋ(x)` of the signed poset associated with `x ∈ P_*(f)`. -/
def vertexHasse [Fintype N] [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) :
    BidirectedGraph N :=
  (vertexSignedPoset f x).hasseDiagram

theorem vertexHasse_eq_hasseDiagram [Fintype N] [DecidableEq N]
    (f : SignedSubset N → ℝ) (x : N → ℝ) :
    vertexHasse f x = (vertexSignedPoset f x).hasseDiagram := by rfl

/-- The augmented graph `G'(x, a)` obtained by adding `-a` to `G(x)`. -/
def augmentGraph [Fintype N] [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) (a : N → ℤ)
    (ha : IsBidirectedBoundary a) : BidirectedGraph N :=
  (vertexSignedPoset f x).addNegArc a ha

theorem augmentGraph_eq_addNegArc [Fintype N] [DecidableEq N] (f : SignedSubset N → ℝ)
    (x : N → ℝ) (a : N → ℤ) (ha : IsBidirectedBoundary a) :
    augmentGraph f x a ha = (vertexSignedPoset f x).addNegArc a ha := by rfl

theorem mem_vertexGraphRaw_iff [Fintype N] [DecidableEq N] {f : SignedSubset N → ℝ}
    {x : N → ℝ} {v : N → ℤ} :
    v ∈ (vertexGraphRaw f x).arcs ↔
      (∃ i : N, i ∉ satPos f x ∧ v = arcPos i i) ∨
      (∃ i : N, i ∉ satNeg f x ∧ v = arcNeg i i) ∨
      (∃ i j : N, i ≠ j ∧
        ((i ∈ satPos f x ∧ j ∈ (depPos f x i).pos) ∨
         (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).neg)) ∧ v = arcDiff i j) ∨
      (∃ i j : N, i ≠ j ∧
        ((i ∈ satPos f x ∧ j ∈ (depPos f x i).neg) ∨
         (j ∈ satPos f x ∧ i ∈ (depPos f x j).neg)) ∧ v = arcPos i j) ∨
      (∃ i j : N, i ≠ j ∧
        ((i ∈ satNeg f x ∧ j ∈ (depNeg f x i).pos) ∨
         (j ∈ satNeg f x ∧ i ∈ (depNeg f x j).pos)) ∧ v = arcNeg i j) := Iff.rfl

/-- Directional capacity `sup {α ≥ 0 | x + α • v ∈ P_*(f)}` along direction `v : N → ℝ`. -/
noncomputable def dirCapacity (f : SignedSubset N → ℝ) (x v : N → ℝ) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ x + α • v ∈ bisubmodularPolyhedron f}

theorem dirCapacity_eq_sSup (f : SignedSubset N → ℝ) (x v : N → ℝ) :
    dirCapacity f x v = sSup {α : ℝ | 0 ≤ α ∧ x + α • v ∈ bisubmodularPolyhedron f} := by rfl

/-- Directional capacity along an integer boundary vector `a : N → ℤ`. -/
noncomputable def arcCapacity (f : SignedSubset N → ℝ) (x : N → ℝ) (a : N → ℤ) : ℝ :=
  dirCapacity f x (fun k => (a k : ℝ))

theorem arcCapacity_eq_dirCapacity (f : SignedSubset N → ℝ) (x : N → ℝ) (a : N → ℤ) :
    arcCapacity f x a = dirCapacity f x (fun k => (a k : ℝ)) := by rfl

/-- Capacity function `c(x, i, j) = max {α ≥ 0 | x + α(χ_i + χ_j) ∈ P_*(f)}` (eq. `eq:cap1`). -/
noncomputable def capacityPosPos [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : ℝ :=
  arcCapacity f x (arcPos i j)

theorem capacityPosPos_eq_arcCapacity [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : capacityPosPos f x i j = arcCapacity f x (arcPos i j) := by rfl

/-- Capacity function `c(x, i, -j) = max {α ≥ 0 | x + α(χ_i - χ_j) ∈ P_*(f)}` (eq. `eq:cap2`). -/
noncomputable def capacityPosNeg [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : ℝ :=
  arcCapacity f x (arcDiff i j)

theorem capacityPosNeg_eq_arcCapacity [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : capacityPosNeg f x i j = arcCapacity f x (arcDiff i j) := by rfl

/-- Capacity function `c(x, -i, -j) = max {α ≥ 0 | x + α(-χ_i - χ_j) ∈ P_*(f)}`. -/
noncomputable def capacityNegNeg [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : ℝ :=
  arcCapacity f x (arcNeg i j)

theorem capacityNegNeg_eq_arcCapacity [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ)
    (i j : N) : capacityNegNeg f x i j = arcCapacity f x (arcNeg i j) := by rfl

theorem capacityPosPos_comm [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) (i j : N) :
    capacityPosPos f x i j = capacityPosPos f x j i := by
  simp [capacityPosPos, arcPos_comm]

theorem capacityNegNeg_comm [DecidableEq N] (f : SignedSubset N → ℝ) (x : N → ℝ) (i j : N) :
    capacityNegNeg f x i j = capacityNegNeg f x j i := by
  simp [capacityNegNeg, arcNeg_comm]

/-- Two vertices `x, x'` of `P_*(f)` are *adjacent* if they are distinct extreme points whose
connecting closed segment `segment ℝ x x'` is a face (extreme subset) of `P_*(f)`. -/
def AdjacentVertices (f : SignedSubset N → ℝ) (x x' : N → ℝ) : Prop :=
  x ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
  x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
  x ≠ x' ∧
  IsExtreme ℝ (bisubmodularPolyhedron f) (segment ℝ x x')

theorem adjacentVertices_iff_parts {f : SignedSubset N → ℝ} {x x' : N → ℝ} :
    AdjacentVertices f x x' ↔
      x ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
      x' ∈ extremePoints ℝ (bisubmodularPolyhedron f) ∧
      x ≠ x' ∧
      IsExtreme ℝ (bisubmodularPolyhedron f) (segment ℝ x x') := Iff.rfl

end VertexObjects

end Papers.arxiv_2405_01039
