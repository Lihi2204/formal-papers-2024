module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Tuple Meet, Intersecting Sequence Families, and $P$-Completeness

This module formalizes the foundational definitions and basic structural properties from the
Introduction and Section 1 (*A correlation inequality for integer sequences*) of Peter Frankl and
Andrey Kupavskii (*Intersection Problems and a Correlation Inequality for Integer Sequences*,
`arXiv:2408.08221`, CC BY 4.0). All results are proved under standard Lean axioms.

- **Tuple meet and coordinate agreement sets (`wordMeet`, `coordMatchSet`, `coordLetterSet`)**:
  pointwise meet on arbitrary dependent finite products `∀ i : ι, Y i` and word spaces `ι → α`,
  together with letter-wise intersection partitioning `sum_card_coordLetterSet_inter`.
- **$t$-intersecting and $\vec{t}$-intersecting families (`IsTupleTIntersecting`,
  `IsTupleIntersecting`, `IsWordTIntersecting`)**: pairwise agreement bounds, bridges to
  $n$-partite intersections on `Σ i : ι, Y i` (`isTupleTIntersecting_iff_sigma`) and pairwise
  disjoint coordinate sets (`isTupleTIntersecting_iff_pairwiseDisjoint_image`), and the size and
  intersection-sum remarks (`IsWordTIntersecting.sum_le_card`,
  `IsWordTIntersecting.isTupleTIntersecting_sum`).
- **$P$-partial-change preorder and $P$-complete families (`WordLtP`, `IsPComplete`)**: preorder
  properties and closure under intersection, union, and shrinking `P`.

## Main declarations

- `Papers.arxiv_2408_08221.wordMeet`, `Papers.arxiv_2408_08221.coordMatchSet`,
  `Papers.arxiv_2408_08221.coordLetterSet`: pointwise meet and coordinate agreement sets.
- `Papers.arxiv_2408_08221.IsTupleTIntersecting`,
  `Papers.arxiv_2408_08221.isTupleTIntersecting_iff_sigma`,
  `Papers.arxiv_2408_08221.isTupleTIntersecting_iff_pairwiseDisjoint_image`,
  `Papers.arxiv_2408_08221.IsTupleIntersecting`: $t$-intersecting and intersecting tuple
  families.
- `Papers.arxiv_2408_08221.IsWordTIntersecting`,
  `Papers.arxiv_2408_08221.IsWordTIntersecting.sum_le_card`,
  `Papers.arxiv_2408_08221.IsWordTIntersecting.isTupleTIntersecting_sum`:
  $\vec{t}$-intersecting word families and basic remarks.
- `Papers.arxiv_2408_08221.WordLtP`, `Papers.arxiv_2408_08221.IsPComplete`: the partial-change
  preorder $<_P$ and $P$-completeness.

## Source correspondence

From `main.tex`:

- Lines 76–84 (`wordMeet`, $n$-partite intersection equivalence, `IsTupleTIntersecting`,
  `IsTupleIntersecting`): `wordMeet`, `isTupleTIntersecting_iff_pairwiseDisjoint_image`,
  `isTupleTIntersecting_iff_sigma`, `IsTupleTIntersecting`, `IsTupleIntersecting`.
- Lines 109–113 (`IsWordTIntersecting` and remark): `IsWordTIntersecting`,
  `IsWordTIntersecting.sum_le_card`, `IsWordTIntersecting.isTupleTIntersecting_sum`.
- Lines 126–130 (`<_P` and `P`-complete): `WordLtP`, `IsPComplete`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Tuple meet and coordinate agreement sets -/

section Meet
variable {ι : Type*} {Y : ι → Type*}

/-- Pointwise meet (intersection) of two tuples `y, z : ∀ i, Y i`, returning `some (y i)` where
`y i = z i` and `none` (`0`) where `y i ≠ z i`. -/
noncomputable def wordMeet (y z : ∀ i, Y i) : ∀ i, Option (Y i) :=
  by classical exact fun i ↦ if y i = z i then some (y i) else none

/-- Definitional unfolding of `wordMeet`. -/
theorem wordMeet_def (y z : ∀ i, Y i) :
    wordMeet y z = by classical exact fun i ↦ if y i = z i then some (y i) else none := rfl

/-- Evaluation of `wordMeet` at a coordinate `i`. -/
@[simp, grind =] theorem wordMeet_apply (y z : ∀ i, Y i) (i : ι) [Decidable (y i = z i)] :
    wordMeet y z i = if y i = z i then some (y i) else none := by
  classical
  simp only [wordMeet_def]
  split_ifs with h <;> rfl

/-- Characterization of `wordMeet y z i = some a`. -/
@[simp] theorem wordMeet_eq_some_iff (y z : ∀ i, Y i) (i : ι) (a : Y i) :
    wordMeet y z i = some a ↔ y i = a ∧ z i = a := by
  classical
  rw [wordMeet_apply]
  split_ifs with h
  · constructor
    · intro hsome
      have ha : y i = a := Option.some.inj hsome
      exact ⟨ha, h.symm.trans ha⟩
    · rintro ⟨rfl, _⟩; rfl
  · constructor
    · intro hnone; cases hnone
    · rintro ⟨rfl, hz⟩; exact (h hz.symm).elim

/-- Characterization of `(wordMeet y z i).isSome`. -/
@[simp] theorem isSome_wordMeet_iff (y z : ∀ i, Y i) (i : ι) :
    (wordMeet y z i).isSome ↔ y i = z i := by
  classical
  rw [wordMeet_apply]
  split_ifs with h <;> simp [h]

/-- Symmetry of `(wordMeet y z i).isSome`. -/
theorem isSome_wordMeet_comm (y z : ∀ i, Y i) (i : ι) :
    (wordMeet y z i).isSome ↔ (wordMeet z y i).isSome := by
  simp only [isSome_wordMeet_iff]
  exact eq_comm

/-- Self-meet satisfies `(wordMeet y y i).isSome` at every coordinate. -/
@[simp] theorem wordMeet_self_isSome (y : ∀ i, Y i) (i : ι) :
    (wordMeet y y i).isSome := by
  simp

end Meet

section CoordSets
variable {ι : Type*} [Fintype ι] {Y : ι → Type*}

/-- The finset of coordinates `i : ι` where two tuples `y, z : ∀ i, Y i` agree. -/
noncomputable def coordMatchSet (y z : ∀ i, Y i) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ y i = z i

/-- Definitional unfolding of `coordMatchSet`. -/
theorem coordMatchSet_def (y z : ∀ i, Y i) :
    coordMatchSet y z = by classical exact Finset.univ.filter fun i ↦ y i = z i := rfl

/-- Membership characterization for `coordMatchSet`. -/
@[simp, grind =] theorem mem_coordMatchSet {y z : ∀ i, Y i} {i : ι} :
    i ∈ coordMatchSet y z ↔ y i = z i := by
  classical simp [coordMatchSet_def]

/-- Commutativity of `coordMatchSet`. -/
theorem coordMatchSet_comm (y z : ∀ i, Y i) :
    coordMatchSet y z = coordMatchSet z y := by
  ext i; simp only [mem_coordMatchSet, eq_comm]

/-- Self-match set equals `Finset.univ`. -/
@[simp] theorem coordMatchSet_self (y : ∀ i, Y i) :
    coordMatchSet y y = Finset.univ := by
  ext i; simp

/-- `coordMatchSet` equals the non-`none` support of `wordMeet`. -/
theorem coordMatchSet_eq_filter_wordMeet (y z : ∀ i, Y i)
    [DecidablePred fun i ↦ (wordMeet y z i).isSome] :
    coordMatchSet y z = Finset.univ.filter fun i ↦ (wordMeet y z i).isSome := by
  ext i; simp

/-- The finset of coordinates `i : ι` where a word `y : ι → α` takes letter `a : α`. -/
noncomputable def coordLetterSet {α : Type*} (y : ι → α) (a : α) : Finset ι :=
  by classical exact Finset.univ.filter fun i ↦ y i = a

/-- Definitional unfolding of `coordLetterSet`. -/
theorem coordLetterSet_def {α : Type*} (y : ι → α) (a : α) :
    coordLetterSet y a = by classical exact Finset.univ.filter fun i ↦ y i = a := rfl

/-- Membership characterization for `coordLetterSet`. -/
@[simp, grind =] theorem mem_coordLetterSet {α : Type*} {y : ι → α} {a : α} {i : ι} :
    i ∈ coordLetterSet y a ↔ y i = a := by
  classical simp [coordLetterSet_def]

/-- Common occurrences of letter `a` in `y` and `z` match coordinates where
`wordMeet y z i = some a`. -/
theorem coordLetterSet_inter_eq_filter_wordMeet {α : Type*} [DecidableEq ι]
    (y z : ι → α) (a : α) [DecidablePred fun i ↦ wordMeet y z i = some a] :
    coordLetterSet y a ∩ coordLetterSet z a =
      Finset.univ.filter fun i ↦ wordMeet y z i = some a := by
  ext i; simp

/-- Coordinate letter sets for distinct letters are disjoint. -/
theorem pairwiseDisjoint_coordLetterSet {α : Type*} (y : ι → α) :
    Set.PairwiseDisjoint (Set.univ : Set α) (coordLetterSet y) := by
  intro a _ b _ hab
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i ha hb
  rw [mem_coordLetterSet] at ha hb
  exact hab (ha.symm.trans hb)

/-- The agreement set `coordMatchSet y z` partitions into the letter-wise common occurrences
`coordLetterSet y a ∩ coordLetterSet z a` over a finite alphabet `α`. -/
theorem sum_card_coordLetterSet_inter {α : Type*} [Fintype α] [DecidableEq ι] (y z : ι → α) :
    ∑ a : α, #(coordLetterSet y a ∩ coordLetterSet z a) = #(coordMatchSet y z) := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset α)
      fun a ↦ coordLetterSet y a ∩ coordLetterSet z a := by
    intro a _ b _ hab
    exact (pairwiseDisjoint_coordLetterSet y trivial trivial hab).mono
      Finset.inter_subset_left Finset.inter_subset_left
  have hbi :
      (Finset.univ : Finset α).biUnion (fun a ↦ coordLetterSet y a ∩ coordLetterSet z a) =
        coordMatchSet y z := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, mem_coordLetterSet,
      mem_coordMatchSet, true_and]
    exact ⟨fun ⟨a, hya, hza⟩ ↦ hya.trans hza.symm, fun hyz ↦ ⟨y i, rfl, hyz.symm⟩⟩
  rw [← hbi, Finset.card_biUnion hdisj]

end CoordSets

/-! ### 2. Intersecting, $t$-intersecting, and $\vec{t}$-intersecting families -/

section TupleIntersection
variable {ι : Type*} [Fintype ι] {Y : ι → Type*}

/-- A family `ℱ` of dependent tuples `∀ i : ι, Y i` is `t`-intersecting if for all
`y, z ∈ ℱ`, `wordMeet y z` has at least `t` `isSome` coordinates. -/
def IsTupleTIntersecting (t : ℕ) (ℱ : Set (∀ i, Y i)) : Prop :=
  by classical exact ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
    t ≤ #(Finset.univ.filter fun i ↦ (wordMeet y z i).isSome)

/-- Definitional unfolding of `IsTupleTIntersecting`. -/
theorem isTupleTIntersecting_def (t : ℕ) (ℱ : Set (∀ i, Y i)) :
    IsTupleTIntersecting t ℱ =
      by classical exact ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
        t ≤ #(Finset.univ.filter fun i ↦ (wordMeet y z i).isSome) := rfl

/-- Coordinate-agreement characterization of `IsTupleTIntersecting`. -/
@[simp, grind =] theorem isTupleTIntersecting_iff {t : ℕ} {ℱ : Set (∀ i, Y i)} :
    IsTupleTIntersecting t ℱ ↔ ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t ≤ #(coordMatchSet y z) := by
  classical
  simp only [isTupleTIntersecting_def, coordMatchSet_eq_filter_wordMeet]

/-- Every tuple family is `0`-intersecting. -/
theorem isTupleTIntersecting_zero (ℱ : Set (∀ i, Y i)) :
    IsTupleTIntersecting 0 ℱ := by
  simp

/-- The empty tuple family is vacuously `t`-intersecting for every `t`. -/
theorem isTupleTIntersecting_empty (t : ℕ) :
    IsTupleTIntersecting t (∅ : Set (∀ i, Y i)) := by
  simp

/-- Antitonicity of `IsTupleTIntersecting` in `t`. -/
theorem IsTupleTIntersecting.anti_left {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) {ℱ : Set (∀ i, Y i)}
    (hℱ : IsTupleTIntersecting t₂ ℱ) : IsTupleTIntersecting t₁ ℱ :=
  fun _ hy _ hz ↦ ht.trans (hℱ hy hz)

/-- Downward monotonicity of `IsTupleTIntersecting` in the family. -/
theorem IsTupleTIntersecting.mono_right {t : ℕ} {ℱ 𝒢 : Set (∀ i, Y i)} (hsub : 𝒢 ⊆ ℱ)
    (hℱ : IsTupleTIntersecting t ℱ) : IsTupleTIntersecting t 𝒢 :=
  fun _ hy _ hz ↦ hℱ (hsub hy) (hsub hz)

/-- In the $n$-partite setting `Σ i : ι, Y i`, `IsTupleTIntersecting t ℱ` is equivalent to
requiring that the $n$-partite element sets `{(i, y i) | i : ι}` intersect in at least `t`
elements. -/
theorem isTupleTIntersecting_iff_sigma [DecidableEq ι] [∀ i, DecidableEq (Y i)]
    {t : ℕ} {ℱ : Set (∀ i, Y i)} :
    IsTupleTIntersecting t ℱ ↔ ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t ≤ #((Finset.univ.image fun i ↦ (⟨i, y i⟩ : Σ i, Y i)) ∩
        (Finset.univ.image fun i ↦ (⟨i, z i⟩ : Σ i, Y i))) := by
  rw [isTupleTIntersecting_iff]
  refine forall₂_congr fun y _ ↦ forall₂_congr fun z _ ↦ ?_
  have heq :
      (Finset.univ.image fun i ↦ (⟨i, y i⟩ : Σ i, Y i)) ∩
        (Finset.univ.image fun i ↦ (⟨i, z i⟩ : Σ i, Y i)) =
      (coordMatchSet y z).image fun i ↦ (⟨i, y i⟩ : Σ i, Y i) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_coordMatchSet]
    constructor
    · rintro ⟨⟨j, rfl⟩, ⟨k, hk⟩⟩
      have hjk : j = k := (Sigma.mk.inj_iff.mp hk).1.symm
      subst hjk
      have hyz : y j = z j := eq_of_heq (Sigma.mk.inj_iff.mp hk).2.symm
      exact ⟨j, hyz, rfl⟩
    · rintro ⟨j, hyz, rfl⟩
      exact ⟨⟨j, rfl⟩, ⟨j, by simp [hyz]⟩⟩
  have hinj : Function.Injective (fun i : ι ↦ (⟨i, y i⟩ : Σ i, Y i)) :=
    fun i j h ↦ (Sigma.mk.inj_iff.mp h).1
  rw [heq, Finset.card_image_of_injective _ hinj]

/-- For pairwise disjoint finite sets `Y : ι → Finset α` and tuples `y, z : ι → α` with
`∀ i, y i ∈ Y i` and `∀ i, z i ∈ Y i`, the intersection of their coordinate images has the same
cardinality as `coordMatchSet y z`. -/
theorem card_image_inter_image_of_pairwiseDisjoint
    {α : Type*} [DecidableEq α] {Y : ι → Finset α}
    (hY : Set.PairwiseDisjoint (Set.univ : Set ι) Y)
    {y z : ι → α} (hy : ∀ i : ι, y i ∈ Y i) (hz : ∀ i : ι, z i ∈ Y i) :
    #((Finset.univ.image y) ∩ (Finset.univ.image z)) = #(coordMatchSet y z) := by
  have heq :
      (Finset.univ.image y) ∩ (Finset.univ.image z) = (coordMatchSet y z).image y := by
    ext a
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, mem_coordMatchSet]
    constructor
    · rintro ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
      have hij : i = j := by
        by_contra hne
        have hdisj := hY (Set.mem_univ i) (Set.mem_univ j) hne
        exact Finset.disjoint_left.mp hdisj (hy i) (by rw [← hj]; exact hz j)
      subst hij
      exact ⟨i, hj.symm, rfl⟩
    · rintro ⟨i, hyz, rfl⟩
      exact ⟨⟨i, rfl⟩, ⟨i, hyz.symm⟩⟩
  have hinj : Function.Injective y := by
    intro i j hij
    by_contra hne
    have hdisj := hY (Set.mem_univ i) (Set.mem_univ j) hne
    exact Finset.disjoint_left.mp hdisj (hy i) (by rw [hij]; exact hy j)
  rw [heq, Finset.card_image_of_injective _ hinj]

/-- In the $n$-partite setting with pairwise disjoint finite sets `Y : ι → Finset α`, a family
`ℱ` of tuples `y : ι → α` satisfying `∀ i, y i ∈ Y i` is `t`-intersecting iff for all
`y, z ∈ ℱ`, `#((Finset.univ.image y) ∩ (Finset.univ.image z)) ≥ t`. -/
theorem isTupleTIntersecting_iff_pairwiseDisjoint_image
    {α : Type*} [DecidableEq α] {Y : ι → Finset α}
    (hY : Set.PairwiseDisjoint (Set.univ : Set ι) Y)
    {t : ℕ} {ℱ : Set (ι → α)} (hℱ : ∀ ⦃y⦄, y ∈ ℱ → ∀ i : ι, y i ∈ Y i) :
    IsTupleTIntersecting t ℱ ↔ ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ →
      t ≤ #((Finset.univ.image y) ∩ (Finset.univ.image z)) := by
  rw [isTupleTIntersecting_iff]
  refine forall₂_congr fun y hy ↦ forall₂_congr fun z hz ↦ ?_
  rw [card_image_inter_image_of_pairwiseDisjoint hY (hℱ hy) (hℱ hz)]

/-- A family `ℱ` of dependent tuples `∀ i : ι, Y i` is intersecting (`1`-intersecting) if any
two tuples in `ℱ` agree on at least one coordinate. -/
def IsTupleIntersecting (ℱ : Set (∀ i, Y i)) : Prop :=
  IsTupleTIntersecting 1 ℱ

/-- Definitional unfolding of `IsTupleIntersecting`. -/
theorem isTupleIntersecting_def (ℱ : Set (∀ i, Y i)) :
    IsTupleIntersecting ℱ = IsTupleTIntersecting 1 ℱ := rfl

/-- Coordinate-existence characterization of `IsTupleIntersecting`. -/
@[simp, grind =] theorem isTupleIntersecting_iff {ℱ : Set (∀ i, Y i)} :
    IsTupleIntersecting ℱ ↔ ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ → ∃ i : ι, y i = z i := by
  simp only [isTupleIntersecting_def, isTupleTIntersecting_iff, Finset.one_le_card,
    Finset.Nonempty, mem_coordMatchSet]

/-- Equivalence between `IsTupleIntersecting ℱ` and `IsTupleTIntersecting 1 ℱ`. -/
theorem isTupleIntersecting_iff_isTupleTIntersecting_one {ℱ : Set (∀ i, Y i)} :
    IsTupleIntersecting ℱ ↔ IsTupleTIntersecting 1 ℱ := Iff.rfl

/-- Every `t`-intersecting family with `1 ≤ t` is intersecting. -/
theorem IsTupleTIntersecting.isTupleIntersecting {t : ℕ} (ht : 1 ≤ t) {ℱ : Set (∀ i, Y i)}
    (hℱ : IsTupleTIntersecting t ℱ) : IsTupleIntersecting ℱ :=
  hℱ.anti_left ht

/-- Downward monotonicity of `IsTupleIntersecting`. -/
theorem IsTupleIntersecting.mono {ℱ 𝒢 : Set (∀ i, Y i)} (hsub : 𝒢 ⊆ ℱ)
    (hℱ : IsTupleIntersecting ℱ) : IsTupleIntersecting 𝒢 :=
  IsTupleTIntersecting.mono_right hsub hℱ

end TupleIntersection

section WordIntersection
variable {ι α : Type*} [Fintype ι]

/-- A family `ℱ` of words `ι → α` is `t`-intersecting (`t : α → ℕ`) if for all `y, z ∈ ℱ` and
every letter `a : α`, `wordMeet y z` has at least `t a` coordinates equal to `some a`. -/
def IsWordTIntersecting (t : α → ℕ) (ℱ : Set (ι → α)) : Prop := by
  classical
  exact ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ → ∀ a : α,
    t a ≤ #(Finset.univ.filter fun i ↦ wordMeet y z i = some a)

/-- Definitional unfolding of `IsWordTIntersecting`. -/
theorem isWordTIntersecting_def (t : α → ℕ) (ℱ : Set (ι → α)) :
    IsWordTIntersecting t ℱ =
      (by
        classical
        exact ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ → ∀ a : α,
          t a ≤ #(Finset.univ.filter fun i ↦ wordMeet y z i = some a)) := rfl

/-- Coordinate-letter-set characterization of `IsWordTIntersecting`. -/
@[simp, grind =] theorem isWordTIntersecting_iff [DecidableEq ι]
    {t : α → ℕ} {ℱ : Set (ι → α)} :
    IsWordTIntersecting t ℱ ↔ ∀ ⦃y⦄, y ∈ ℱ → ∀ ⦃z⦄, z ∈ ℱ → ∀ a : α,
      t a ≤ #(coordLetterSet y a ∩ coordLetterSet z a) := by
  classical
  simp only [isWordTIntersecting_def, coordLetterSet_inter_eq_filter_wordMeet]

/-- Every word family is `0`-intersecting. -/
@[simp] theorem isWordTIntersecting_zero (ℱ : Set (ι → α)) :
    IsWordTIntersecting (0 : α → ℕ) ℱ := by
  classical simp

/-- The empty word family is vacuously `t`-intersecting. -/
@[simp] theorem isWordTIntersecting_empty (t : α → ℕ) :
    IsWordTIntersecting t (∅ : Set (ι → α)) := by
  classical simp

/-- Antitonicity of `IsWordTIntersecting` in `t`. -/
theorem IsWordTIntersecting.anti_left {t₁ t₂ : α → ℕ} (ht : t₁ ≤ t₂) {ℱ : Set (ι → α)}
    (hℱ : IsWordTIntersecting t₂ ℱ) : IsWordTIntersecting t₁ ℱ :=
  fun _ hy _ hz a ↦ (ht a).trans (hℱ hy hz a)

/-- Downward monotonicity of `IsWordTIntersecting` in the family. -/
theorem IsWordTIntersecting.mono_right {t : α → ℕ} {ℱ 𝒢 : Set (ι → α)} (hsub : 𝒢 ⊆ ℱ)
    (hℱ : IsWordTIntersecting t ℱ) : IsWordTIntersecting t 𝒢 :=
  fun _ hy _ hz a ↦ hℱ (hsub hy) (hsub hz) a

/-- If a `t`-intersecting word family is nonempty, then `∑ a, t a ≤ Fintype.card ι`. -/
theorem IsWordTIntersecting.sum_le_card [Fintype α] {t : α → ℕ} {ℱ : Set (ι → α)}
    (hℱ : IsWordTIntersecting t ℱ) (hne : ℱ.Nonempty) :
    ∑ a : α, t a ≤ Fintype.card ι := by
  classical
  obtain ⟨y, hy⟩ := hne
  have hsum :
      ∑ a : α, t a ≤ ∑ a : α, #(coordLetterSet y a ∩ coordLetterSet y a) :=
    Finset.sum_le_sum fun a _ ↦ isWordTIntersecting_iff.mp hℱ hy hy a
  rw [sum_card_coordLetterSet_inter, coordMatchSet_self, Finset.card_univ] at hsum
  exact hsum

/-- Any `t`-intersecting word family is `(∑ a, t a)`-intersecting. -/
theorem IsWordTIntersecting.isTupleTIntersecting_sum [Fintype α] {t : α → ℕ}
    {ℱ : Set (ι → α)} (hℱ : IsWordTIntersecting t ℱ) :
    IsTupleTIntersecting (∑ a : α, t a) ℱ := by
  classical
  rw [isTupleTIntersecting_iff]
  intro y hy z hz
  have hsum :
      ∑ a : α, t a ≤ ∑ a : α, #(coordLetterSet y a ∩ coordLetterSet z a) :=
    Finset.sum_le_sum fun a _ ↦ isWordTIntersecting_iff.mp hℱ hy hz a
  rwa [sum_card_coordLetterSet_inter] at hsum

end WordIntersection

/-! ### 3. The $<_P$ partial-change order and $P$-complete word families -/

section WordLtP
variable {ι α : Type*}

/-- The partial-change preorder `x <_P y` (`WordLtP P x y`): for every coordinate `i`, either
`x i = y i` or `x i ∉ P`. -/
def WordLtP (P : Set α) (x y : ι → α) : Prop :=
  ∀ i : ι, x i = y i ∨ x i ∉ P

/-- Definitional unfolding of `WordLtP`. -/
theorem wordLtP_def (P : Set α) (x y : ι → α) :
    WordLtP P x y = (∀ i : ι, x i = y i ∨ x i ∉ P) := rfl

/-- Coordinatewise characterization of `WordLtP`. -/
@[simp, grind =] theorem wordLtP_iff {P : Set α} {x y : ι → α} :
    WordLtP P x y ↔ ∀ i : ι, x i = y i ∨ x i ∉ P := Iff.rfl

/-- Reflexivity of `WordLtP`. -/
theorem wordLtP_refl (P : Set α) (x : ι → α) : WordLtP P x x :=
  fun _ ↦ Or.inl rfl

/-- Transitivity of `WordLtP`. -/
theorem wordLtP_trans {P : Set α} {x y z : ι → α}
    (hxy : WordLtP P x y) (hyz : WordLtP P y z) : WordLtP P x z := by
  intro i
  rcases hxy i with hxyi | hxP
  · rcases hyz i with hyzi | hyP
    · exact Or.inl (hxyi.trans hyzi)
    · exact Or.inr (hxyi ▸ hyP)
  · exact Or.inr hxP

/-- Antitonicity of `WordLtP` in `P`. -/
theorem wordLtP_anti {P₁ P₂ : Set α} (hP : P₁ ⊆ P₂) {x y : ι → α}
    (h : WordLtP P₂ x y) : WordLtP P₁ x y :=
  fun i ↦ (h i).elim Or.inl fun hnot ↦ Or.inr fun hx ↦ hnot (hP hx)

/-- Empty `P` makes every pair related by `WordLtP`. -/
theorem wordLtP_empty (x y : ι → α) : WordLtP (∅ : Set α) x y :=
  fun _ ↦ Or.inr id

/-- Full `Set.univ` makes `WordLtP` coincide with equality. -/
theorem wordLtP_univ {x y : ι → α} : WordLtP (Set.univ : Set α) x y ↔ x = y := by
  simp [wordLtP_iff, funext_iff]

end WordLtP

section PComplete
variable {ι α : Type*}

/-- A family `ℱ : Set (ι → α)` is `P`-complete if `WordLtP P x y` and `x ∈ ℱ` always
imply `y ∈ ℱ`. -/
def IsPComplete (P : Set α) (ℱ : Set (ι → α)) : Prop :=
  ∀ ⦃x y : ι → α⦄, WordLtP P x y → x ∈ ℱ → y ∈ ℱ

/-- Definitional unfolding of `IsPComplete`. -/
theorem isPComplete_def (P : Set α) (ℱ : Set (ι → α)) :
    IsPComplete P ℱ = (∀ ⦃x y : ι → α⦄, WordLtP P x y → x ∈ ℱ → y ∈ ℱ) := rfl

/-- Characterization of `IsPComplete`. -/
@[simp, grind =] theorem isPComplete_iff {P : Set α} {ℱ : Set (ι → α)} :
    IsPComplete P ℱ ↔ ∀ ⦃x y : ι → α⦄, WordLtP P x y → x ∈ ℱ → y ∈ ℱ := Iff.rfl

/-- The empty family is `P`-complete. -/
theorem isPComplete_empty (P : Set α) : IsPComplete P (∅ : Set (ι → α)) := by
  simp

/-- The full family `Set.univ` is `P`-complete. -/
theorem isPComplete_univ (P : Set α) : IsPComplete P (Set.univ : Set (ι → α)) := by
  simp

/-- Intersection preserves `P`-completeness. -/
theorem IsPComplete.inter {P : Set α} {ℱ 𝒢 : Set (ι → α)}
    (hℱ : IsPComplete P ℱ) (h𝒢 : IsPComplete P 𝒢) : IsPComplete P (ℱ ∩ 𝒢) :=
  fun _ _ hxy ⟨hxℱ, hx𝒢⟩ ↦ ⟨hℱ hxy hxℱ, h𝒢 hxy hx𝒢⟩

/-- Union preserves `P`-completeness. -/
theorem IsPComplete.union {P : Set α} {ℱ 𝒢 : Set (ι → α)}
    (hℱ : IsPComplete P ℱ) (h𝒢 : IsPComplete P 𝒢) : IsPComplete P (ℱ ∪ 𝒢) :=
  fun _ _ hxy ↦ Or.imp (hℱ hxy) (h𝒢 hxy)

/-- Antitonicity of `IsPComplete` in `P`. -/
theorem IsPComplete.mono_left {P₁ P₂ : Set α} (hP : P₁ ⊆ P₂) {ℱ : Set (ι → α)}
    (hℱ : IsPComplete P₁ ℱ) : IsPComplete P₂ ℱ :=
  fun _ _ hxy hx ↦ hℱ (wordLtP_anti hP hxy) hx

end PComplete

end Papers.arxiv_2408_08221
