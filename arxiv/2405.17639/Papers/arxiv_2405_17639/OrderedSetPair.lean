module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfei Yue, "Some new Bollob\'as-type
   inequalities", arXiv:2405.17639 (v2), https://arxiv.org/abs/2405.17639v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SetPair
public import PaperLib.Combinatorics.SetFamily.SkewTwoFamilies
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.MeanInequalities

/-!
# Ordered Cross-Disjoint Set-Pair Families and Strengthened Skew Inequalities

This module develops Wave 1 of the Lean 4 formalization of Erfei Yue, *Some new Bollobás-type
inequalities* (*Discrete Mathematics*, 2026; `arXiv:2405.17639`), covering the foundational
ordered set-pair predicates, classical baselines, sentinel permutation separation on `Option X`,
the strengthened nonuniform skew set-pairs inequality, its deduction of the Hegedűs–Frankl
inequality, and shared partition and AM-GM infrastructure:

1. **Ordered cross-disjoint set-pair families and classical baselines**: equivalence of
   `Finset.IsCrossDisjointPairs` with `∀ i j, Disjoint (A i) (B j) ↔ i = j`, the preordered
   upper-triangular predicate `Finset.IsOrderedCrossDisjointPairs` with its monotonicity,
   embedding-image invariance, and linear-order bridge to `Finset.IsSkewCrossDisjointPairs`, and
   specializations of Bollobás's inequality and uniform bound to `Fin m` and `Fin n`.
2. **Sentinel separation on `Option X`**: the predicate `Numbering.SentinelSeparates` modeling
   `f (some x) < f none < f (some y)` with sentinel `none`, its `Finset` locus
   `Numbering.sentinelSeparatingFinset`, pairwise disjointness across skew cross-disjoint families,
   and the exact factorial enumeration identity
   `#(sentinelSeparatingFinset A B) * ((1 + #A + #B) * (#A + #B).choose #A) =
     (Fintype.card (Option X))!`.
3. **Strengthened skew inequality and Hegedűs–Frankl inequality**: universe-polymorphic,
   linearly-ordered, and `Fin m` / `Fin n` forms of
   `∑ i, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1`, deduction of
   `∑ i, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 + (Fintype.card X : 𝕜)` and its `Fin n`
   specialization, plus a nontrivial 4-pair witness on `Fin 2` attaining simultaneous equality in
   both skew bounds while refuting symmetric cross-disjointness.
4. **Shared partition and AM-GM infrastructure**: cardinality summation and subtype-restriction
   lemmas for pairwise-disjoint set partitions together with the arithmetic–geometric mean bound
   `∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r`.

## Main declarations

- `Finset.isCrossDisjointPairs_iff_disjoint_iff`, `Finset.IsOrderedCrossDisjointPairs`,
  `Finset.isOrderedCrossDisjointPairs_def`, `Finset.isOrderedCrossDisjointPairs_iff`,
  `Finset.IsOrderedCrossDisjointPairs.disjoint`,
  `Finset.IsOrderedCrossDisjointPairs.not_disjoint_of_lt`,
  `Finset.IsCrossDisjointPairs.isOrderedCrossDisjointPairs`,
  `Finset.IsOrderedCrossDisjointPairs.comp_strictMono`,
  `Finset.IsOrderedCrossDisjointPairs.map_embedding`,
  `Finset.isOrderedCrossDisjointPairs_of_isEmpty`,
  `Finset.isOrderedCrossDisjointPairs_of_subsingleton`,
  `Finset.IsOrderedCrossDisjointPairs.isSkewCrossDisjointPairs`: ordered cross-disjoint set-pair
  families and API.
- `Finset.sum_inv_choose_add_le_one_fin`,
  `Finset.le_choose_add_of_isCrossDisjointPairs_fin`: `Fin m` / `Fin n` specializations of
  Bollobás's set-pairs inequality and uniform two-families bound.
- `Numbering.SentinelSeparates`, `Numbering.sentinelSeparates_def`,
  `Numbering.sentinelSeparates_iff`, `Numbering.instDecidableSentinelSeparates`,
  `Numbering.SentinelSeparates.disjoint`, `Numbering.SentinelSeparates.disjoint_cross`,
  `Numbering.sentinelSeparatingFinset`, `Numbering.sentinelSeparatingFinset_def`,
  `Numbering.mem_sentinelSeparatingFinset`, `Numbering.disjoint_sentinelSeparatingFinset`,
  `Numbering.pairwiseDisjoint_sentinelSeparatingFinset`,
  `Numbering.card_sentinelSeparatingFinset_mul_choose`: sentinel separation on `Option X` and exact
  enumeration.
- `Finset.sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`,
  `Finset.sum_inv_one_add_mul_choose_le_one_of_isOrderedCrossDisjointPairs`,
  `Finset.sum_inv_one_add_mul_choose_le_one_fin`,
  `Finset.sum_inv_choose_add_le_one_add_card_of_isSkewCrossDisjointPairs`,
  `Finset.sum_inv_choose_add_le_one_add_fin`,
  `Finset.exists_isOrderedCrossDisjointPairs_sharp_fin_two`: strengthened nonuniform skew
  inequality, Hegedűs–Frankl deduction, and simultaneous sharpness witness.
- `Finset.sum_card_of_pairwise_disjoint_biUnion_eq_univ`, `Finset.card_subtype_inter_eq`,
  `Finset.disjoint_subtype_inter_iff`, `Finset.forall_disjoint_inter_iff_of_subset_biUnion`,
  `Finset.card_inter_add_card_inter_le`, `Finset.prod_one_add_card_le_one_add_div_pow`: partition
  and AM-GM lemmas for downstream partite set-pair bounds.

## Source correspondence

- `main.tex`:
  - Definition 1.1 (`dingyi`, lines 93–103) and Section 2 permutation pushforward (line 229):
    `Finset.isCrossDisjointPairs_iff_disjoint_iff`, `Finset.IsOrderedCrossDisjointPairs`,
    `Finset.isOrderedCrossDisjointPairs_def`, `Finset.isOrderedCrossDisjointPairs_iff`,
    `Finset.IsOrderedCrossDisjointPairs.disjoint`,
    `Finset.IsOrderedCrossDisjointPairs.not_disjoint_of_lt`,
    `Finset.IsCrossDisjointPairs.isOrderedCrossDisjointPairs`,
    `Finset.IsOrderedCrossDisjointPairs.comp_strictMono`,
    `Finset.IsOrderedCrossDisjointPairs.map_embedding`,
    `Finset.IsOrderedCrossDisjointPairs.isSkewCrossDisjointPairs`.
  - Theorem 1.2 (`\label{Th:Bollobas}`, lines 108–113):
    `Finset.sum_inv_choose_add_le_one_fin`.
  - Corollary 1.3 (`\label{Th:uniform}`, lines 118–121):
    `Finset.le_choose_add_of_isCrossDisjointPairs_fin`.
  - Theorem 1.4 (`\label{Th:Hegedus}`, lines 132–137):
    `Finset.sum_inv_choose_add_le_one_add_card_of_isSkewCrossDisjointPairs`,
    `Finset.sum_inv_choose_add_le_one_add_fin`.
  - Theorem 1.5 (`\label{Th:1}`, lines 141–146) and proof via sentinel permutations in Section 2
    (lines 226–270): `Numbering.SentinelSeparates`, `Numbering.sentinelSeparatingFinset`,
    `Numbering.disjoint_sentinelSeparatingFinset`,
    `Numbering.pairwiseDisjoint_sentinelSeparatingFinset`,
    `Numbering.card_sentinelSeparatingFinset_mul_choose`,
    `Finset.sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`,
    `Finset.sum_inv_one_add_mul_choose_le_one_of_isOrderedCrossDisjointPairs`,
    `Finset.sum_inv_one_add_mul_choose_le_one_fin`.
  - Partition and AM-GM lemmas supporting Theorem 1.7, Theorem 1.8, and Theorem 1.9:
    `Finset.sum_card_of_pairwise_disjoint_biUnion_eq_univ`, `Finset.card_subtype_inter_eq`,
    `Finset.disjoint_subtype_inter_iff`, `Finset.forall_disjoint_inter_iff_of_subset_biUnion`,
    `Finset.card_inter_add_card_inter_le`, `Finset.prod_one_add_card_le_one_add_div_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open Fintype Finset Nat PaperLib.Finset PaperLib.Numbering

private lemma card_subtype_eq_of_forall_mem {α : Type*} {p : α → Prop} [DecidablePred p]
    {s : Finset α} (h : ∀ x ∈ s, p x) : #(s.subtype p) = #s := by
  rw [Finset.card_subtype, Finset.filter_true_of_mem h]

namespace Finset

section OrderedCrossDisjoint

/-- An indexed family `(A, B)` of pairs of finite subsets of `α` is cross-disjoint if and only if
`Disjoint (A i) (B j)` holds precisely on the diagonal `i = j`. -/
theorem isCrossDisjointPairs_iff_disjoint_iff {α ι : Type*} {A B : ι → Finset α} :
    IsCrossDisjointPairs A B ↔ ∀ i j, Disjoint (A i) (B j) ↔ i = j := by
  rw [isCrossDisjointPairs_iff]
  constructor
  · rintro ⟨hdiag, hoff⟩ i j
    refine ⟨fun hdisj ↦ ?_, fun hij ↦ hij ▸ hdiag i⟩
    by_contra hij
    exact hoff hij hdisj
  · intro h
    exact ⟨fun i ↦ (h i i).2 rfl, fun i j hij hdisj ↦ hij ((h i j).1 hdisj)⟩

section Preorder

variable {α ι : Type*} [Preorder ι]

/-- An indexed family `(A i, B i)` of pairs of finite subsets of `α` over a preordered index type
`ι` is *ordered cross-disjoint* if `Disjoint (A i) (B i)` for every `i` and `¬ Disjoint (A i) (B j)`
whenever `i < j`. -/
def IsOrderedCrossDisjointPairs (A B : ι → Finset α) : Prop :=
  (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)

/-- Definitional unfolding of `Finset.IsOrderedCrossDisjointPairs`. -/
lemma isOrderedCrossDisjointPairs_def (A B : ι → Finset α) :
    IsOrderedCrossDisjointPairs A B =
      ((∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j)) :=
  rfl

/-- Characterization of `Finset.IsOrderedCrossDisjointPairs` by diagonal disjointness and strict
upper-triangular non-disjointness. -/
@[simp, grind =]
lemma isOrderedCrossDisjointPairs_iff {A B : ι → Finset α} :
    IsOrderedCrossDisjointPairs A B ↔
      (∀ i, Disjoint (A i) (B i)) ∧ ∀ ⦃i j : ι⦄, i < j → ¬ Disjoint (A i) (B j) :=
  Iff.rfl

/-- In an ordered cross-disjoint pair family `(A, B)`, each diagonal pair `(A i, B i)` is
disjoint. -/
lemma IsOrderedCrossDisjointPairs.disjoint {A B : ι → Finset α}
    (h : IsOrderedCrossDisjointPairs A B) (i : ι) : Disjoint (A i) (B i) :=
  h.1 i

/-- In an ordered cross-disjoint pair family `(A, B)`, indices satisfying `i < j` obey
`¬ Disjoint (A i) (B j)`. -/
lemma IsOrderedCrossDisjointPairs.not_disjoint_of_lt {A B : ι → Finset α}
    (h : IsOrderedCrossDisjointPairs A B) {i j : ι} (hij : i < j) :
    ¬ Disjoint (A i) (B j) :=
  h.2 hij

/-- Every cross-disjoint pair family over a preordered index type is ordered cross-disjoint. -/
lemma IsCrossDisjointPairs.isOrderedCrossDisjointPairs {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) : IsOrderedCrossDisjointPairs A B :=
  ⟨h.disjoint, fun _ _ hij ↦ h.not_disjoint hij.ne⟩

/-- Pulling back an ordered cross-disjoint pair family along a strictly monotone map of preordered
index types preserves `Finset.IsOrderedCrossDisjointPairs`. -/
lemma IsOrderedCrossDisjointPairs.comp_strictMono {ι' : Type*} [Preorder ι'] {A B : ι → Finset α}
    (h : IsOrderedCrossDisjointPairs A B) {e : ι' → ι} (he : StrictMono e) :
    IsOrderedCrossDisjointPairs (A ∘ e) (B ∘ e) :=
  ⟨fun i ↦ h.1 (e i), fun _ _ hij ↦ h.2 (he hij)⟩

/-- Mapping every set in an ordered cross-disjoint pair family along an embedding `e : α ↪ β`
preserves `Finset.IsOrderedCrossDisjointPairs`. -/
lemma IsOrderedCrossDisjointPairs.map_embedding {β : Type*} {A B : ι → Finset α}
    (h : IsOrderedCrossDisjointPairs A B) (e : α ↪ β) :
    IsOrderedCrossDisjointPairs (fun i ↦ (A i).map e) (fun i ↦ (B i).map e) :=
  ⟨fun i ↦ (Finset.disjoint_map e).2 (h.1 i),
   fun _ _ hij hdisj ↦ h.2 hij ((Finset.disjoint_map e).1 hdisj)⟩

/-- Any pair family indexed by an empty preordered type is vacuously ordered cross-disjoint. -/
lemma isOrderedCrossDisjointPairs_of_isEmpty [IsEmpty ι] (A B : ι → Finset α) :
    IsOrderedCrossDisjointPairs A B :=
  ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩

/-- Any pair family indexed by a subsingleton preordered type is ordered cross-disjoint whenever
each diagonal pair is disjoint. -/
lemma isOrderedCrossDisjointPairs_of_subsingleton [Subsingleton ι] {A B : ι → Finset α}
    (h : ∀ i, Disjoint (A i) (B i)) : IsOrderedCrossDisjointPairs A B :=
  ⟨h, fun i j hij ↦ False.elim (hij.ne (Subsingleton.elim i j))⟩

end Preorder

section LinearOrder

variable {α ι : Type*} [LinearOrder ι]

/-- Over a linearly ordered index type, every ordered cross-disjoint pair family is skew
cross-disjoint. -/
lemma IsOrderedCrossDisjointPairs.isSkewCrossDisjointPairs {A B : ι → Finset α}
    (h : IsOrderedCrossDisjointPairs A B) : IsSkewCrossDisjointPairs A B := by
  rw [isSkewCrossDisjointPairs_iff]
  refine ⟨h.disjoint, fun i j hij ↦ ?_⟩
  rcases hij.lt_or_gt with hlt | hgt
  · exact Or.inl (h.not_disjoint_of_lt hlt)
  · exact Or.inr (h.not_disjoint_of_lt hgt)

end LinearOrder

/-- For any cross-disjoint family `(A i, B i)` indexed by `Fin m` of subsets of `Fin n`,
`∑ i : Fin m, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1`. -/
theorem sum_inv_choose_add_le_one_fin {m n : ℕ} {A B : Fin m → Finset (Fin n)}
    (h : IsCrossDisjointPairs A B) :
    ∑ i : Fin m, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1 :=
  sum_inv_choose_add_le_one_of_isCrossDisjointPairs h

/-- If `(A i, B i)` is a cross-disjoint family indexed by `Fin m` of subsets of `Fin n` with
uniform sizes `#(A i) = a` and `#(B i) = b` for all `i`, then `m ≤ (a + b).choose a`. -/
theorem le_choose_add_of_isCrossDisjointPairs_fin {m n a b : ℕ} {A B : Fin m → Finset (Fin n)}
    (h : IsCrossDisjointPairs A B) (hA : ∀ i, #(A i) = a) (hB : ∀ i, #(B i) = b) :
    m ≤ (a + b).choose a := by
  simpa only [Fintype.card_fin] using
    card_le_choose_add_of_isCrossDisjointPairs h (fun i ↦ (hA i).le) (fun i ↦ (hB i).le)

end OrderedCrossDisjoint

end Finset

namespace Numbering

section SentinelSeparates

variable {X : Type*} [Fintype X]

/-- A bijection `f : Numbering (Option X)` *sentinel-separates* the pair `(A, B)` of subsets of `X`
if every element of `A` (embedded via `some`) precedes the sentinel `none` under `f`, and `none`
precedes every element of `B` under `f`. -/
def SentinelSeparates (f : Numbering (Option X)) (A B : Finset X) : Prop :=
  (∀ ⦃x⦄, x ∈ A → f (some x) < f none) ∧ ∀ ⦃y⦄, y ∈ B → f none < f (some y)

/-- Definitional unfolding of `Numbering.SentinelSeparates`. -/
lemma sentinelSeparates_def (f : Numbering (Option X)) (A B : Finset X) :
    f.SentinelSeparates A B =
      ((∀ ⦃x⦄, x ∈ A → f (some x) < f none) ∧ ∀ ⦃y⦄, y ∈ B → f none < f (some y)) :=
  rfl

/-- Elementwise characterization of `Numbering.SentinelSeparates` around the sentinel `none`. -/
@[simp, grind =]
lemma sentinelSeparates_iff {f : Numbering (Option X)} {A B : Finset X} :
    f.SentinelSeparates A B ↔
      (∀ ⦃x⦄, x ∈ A → f (some x) < f none) ∧ ∀ ⦃y⦄, y ∈ B → f none < f (some y) :=
  Iff.rfl

/-- Decidability of `Numbering.SentinelSeparates` on finite subsets of `X`. -/
instance instDecidableSentinelSeparates (f : Numbering (Option X)) (A B : Finset X) :
    Decidable (f.SentinelSeparates A B) :=
  inferInstanceAs <| Decidable ((∀ x ∈ A, f (some x) < f none) ∧ ∀ y ∈ B, f none < f (some y))

/-- Any pair `(A, B)` sentinel-separated by some `f : Numbering (Option X)` is disjoint. -/
lemma SentinelSeparates.disjoint {f : Numbering (Option X)} {A B : Finset X}
    (hf : f.SentinelSeparates A B) : Disjoint A B :=
  Finset.disjoint_left.2 fun _ hxA hxB ↦ ((hf.1 hxA).trans (hf.2 hxB)).false

/-- If `f : Numbering (Option X)` sentinel-separates both `(A₁, B₁)` and `(A₂, B₂)`, then both
cross-pairs `(A₁, B₂)` and `(A₂, B₁)` are disjoint. -/
lemma SentinelSeparates.disjoint_cross {f : Numbering (Option X)} {A₁ B₁ A₂ B₂ : Finset X}
    (hf₁ : f.SentinelSeparates A₁ B₁) (hf₂ : f.SentinelSeparates A₂ B₂) :
    Disjoint A₁ B₂ ∧ Disjoint A₂ B₁ :=
  ⟨Finset.disjoint_left.2 fun _ hxA₁ hxB₂ ↦ ((hf₁.1 hxA₁).trans (hf₂.2 hxB₂)).false,
   Finset.disjoint_left.2 fun _ hxA₂ hxB₁ ↦ ((hf₂.1 hxA₂).trans (hf₁.2 hxB₁)).false⟩

end SentinelSeparates

section SentinelSeparatingFinset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The finite set of all bijections `f : Numbering (Option X)` that sentinel-separate `(A, B)`. -/
def sentinelSeparatingFinset (A B : Finset X) : Finset (Numbering (Option X)) :=
  {f | f.SentinelSeparates A B}

/-- Definitional unfolding of `Numbering.sentinelSeparatingFinset`. -/
lemma sentinelSeparatingFinset_def (A B : Finset X) :
    sentinelSeparatingFinset A B =
      ({f | f.SentinelSeparates A B} : Finset (Numbering (Option X))) :=
  rfl

/-- Membership in `Numbering.sentinelSeparatingFinset`: `f` belongs to the locus iff `f`
sentinel-separates `(A, B)`. -/
@[simp, grind =]
lemma mem_sentinelSeparatingFinset {f : Numbering (Option X)} {A B : Finset X} :
    f ∈ sentinelSeparatingFinset A B ↔ f.SentinelSeparates A B := by
  simp [sentinelSeparatingFinset]

/-- If at least one of `(A₁, B₂)` or `(A₂, B₁)` is not disjoint, then
`sentinelSeparatingFinset A₁ B₁` and `sentinelSeparatingFinset A₂ B₂` are disjoint. -/
lemma disjoint_sentinelSeparatingFinset {A₁ B₁ A₂ B₂ : Finset X}
    (h : ¬ Disjoint A₁ B₂ ∨ ¬ Disjoint A₂ B₁) :
    Disjoint (sentinelSeparatingFinset A₁ B₁) (sentinelSeparatingFinset A₂ B₂) := by
  rw [Finset.disjoint_left]
  intro f hf₁ hf₂
  have hcross := (mem_sentinelSeparatingFinset.1 hf₁).disjoint_cross
    (mem_sentinelSeparatingFinset.1 hf₂)
  rcases h with h₁₂ | h₂₁
  · exact h₁₂ hcross.1
  · exact h₂₁ hcross.2

/-- Across any skew cross-disjoint set-pair family `(A, B)` on `X`, the sentinel-separating loci
`sentinelSeparatingFinset (A i) (B i)` are pairwise disjoint. -/
lemma pairwiseDisjoint_sentinelSeparatingFinset {ι : Type*} {A B : ι → Finset X}
    (h : Finset.IsSkewCrossDisjointPairs A B) :
    Pairwise fun i j ↦
      Disjoint (sentinelSeparatingFinset (A i) (B i)) (sentinelSeparatingFinset (A j) (B j)) :=
  fun _ _ hij ↦ disjoint_sentinelSeparatingFinset (h.not_disjoint_or hij)

/-- For any disjoint subsets `A, B ⊆ X` of a finite type `X`, the number of bijections
`f : Numbering (Option X)` sentinel-separating `(A, B)` satisfies the exact factorial identity
`#(sentinelSeparatingFinset A B) * ((1 + #A + #B) * (#A + #B).choose #A) =
  (Fintype.card (Option X))!`. -/
theorem card_sentinelSeparatingFinset_mul_choose
    {A B : Finset X} (hdisj : Disjoint A B) :
    #(sentinelSeparatingFinset A B) * ((1 + #A + #B) * (#A + #B).choose #A) =
      (Fintype.card (Option X))! := by
  let Aplus : Finset (Option X) := A.map Function.Embedding.some
  let Bplus : Finset (Option X) := B.map Function.Embedding.some
  let S : Finset (Option X) := insert none Aplus
  have hnoneA : none ∉ Aplus := by simp [Aplus]
  have hnoneB : none ∉ Bplus := by simp [Bplus]
  have hcardA : #Aplus = #A := Finset.card_map _
  have hcardB : #Bplus = #B := Finset.card_map _
  have hcardS : #S = 1 + #A := by
    rw [Finset.card_insert_of_notMem hnoneA, hcardA, Nat.add_comm]
  have hdisjSB : Disjoint S Bplus :=
    Finset.disjoint_insert_left.2 ⟨hnoneB, (Finset.disjoint_map _).2 hdisj⟩
  have hE1_choose :
      #(separatingFinset S Bplus) * (1 + #A + #B).choose (1 + #A) =
        (Fintype.card (Option X))! := by
    simpa only [hcardS, hcardB] using card_separatingFinset_mul_choose hdisjSB
  let E₁ : Finset (Numbering (Option X)) := separatingFinset S Bplus
  let T : Option X → Finset (Numbering (Option X)) :=
    fun u ↦ {f ∈ E₁ | ∀ w ∈ S, f w ≤ f u}
  have hT_none : sentinelSeparatingFinset A B = T none := by
    ext f
    simp only [T, E₁, mem_sentinelSeparatingFinset, sentinelSeparates_iff, Finset.mem_filter,
      mem_separatingFinset, separatesPair_iff]
    constructor
    · rintro ⟨hfA, hfB⟩
      have hle : ∀ w ∈ S, f w ≤ f none := by
        intro w hw
        rcases Finset.mem_insert.1 hw with rfl | hwA
        · exact le_rfl
        · rcases Finset.mem_map.1 hwA with ⟨x, hxA, rfl⟩
          exact (hfA hxA).le
      refine ⟨fun w hw z hz ↦ ?_, hle⟩
      rcases Finset.mem_map.1 hz with ⟨y, hyB, rfl⟩
      exact (hle w hw).trans_lt (hfB hyB)
    · rintro ⟨hfSB, hle⟩
      refine ⟨fun x hxA ↦ ?_, fun y hyB ↦ ?_⟩
      · have hxS : some x ∈ S := Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hxA)
        exact lt_of_le_of_ne (hle (some x) hxS) fun heq ↦
          Option.some_ne_none x (f.injective heq)
      · exact hfSB (Finset.mem_insert_self none Aplus) (Finset.mem_map_of_mem _ hyB)
  have hE1_union : E₁ = S.biUnion T := by
    apply Finset.Subset.antisymm
    · intro f hf
      have hSne : S.Nonempty := ⟨none, Finset.mem_insert_self none Aplus⟩
      let m := (S.image f).max' (hSne.image f)
      rcases Finset.mem_image.1 (Finset.max'_mem (S.image f) (hSne.image f)) with ⟨u, huS, hfu⟩
      refine Finset.mem_biUnion.2 ⟨u, huS, Finset.mem_filter.2 ⟨hf, fun w hwS ↦ ?_⟩⟩
      rw [hfu]
      exact Finset.le_max' (S.image f) (f w) (Finset.mem_image_of_mem f hwS)
    · exact Finset.biUnion_subset.2 fun u _ ↦ Finset.filter_subset _ E₁
  have hT_disj : (S : Set (Option X)).PairwiseDisjoint T := by
    intro u huS v hvS huv
    rw [Function.onFun, Finset.disjoint_left]
    intro f hfu hfv
    exact huv (f.injective (le_antisymm ((Finset.mem_filter.1 hfv).2 u huS)
      ((Finset.mem_filter.1 hfu).2 v hvS)))
  have hT_card : ∀ u ∈ S, #(T u) = #(T none) := by
    intro u huS
    let τ : Equiv.Perm (Option X) := Equiv.swap u none
    have hτS : ∀ w ∈ S, τ w ∈ S := by
      intro w hwS
      by_cases hwu : w = u
      · rw [hwu]
        simpa only [τ, Equiv.swap_apply_left] using Finset.mem_insert_self none Aplus
      · by_cases hwn : w = none
        · rw [hwn]
          simpa only [τ, Equiv.swap_apply_right] using huS
        · simpa only [τ, Equiv.swap_apply_of_ne_of_ne hwu hwn] using hwS
    have hτB : ∀ z ∈ Bplus, τ z = z := by
      intro z hzB
      have hzu : z ≠ u := fun h ↦ Finset.disjoint_left.1 hdisjSB (h ▸ huS) hzB
      have hzn : z ≠ none := fun h ↦ hnoneB (h ▸ hzB)
      exact Equiv.swap_apply_of_ne_of_ne hzu hzn
    have hmapE1 : ∀ f ∈ E₁, τ.trans f ∈ E₁ := by
      intro f hf
      rw [mem_separatingFinset, separatesPair_iff] at hf ⊢
      intro w hwS z hzB
      simpa only [Equiv.trans_apply, hτB z hzB] using hf (hτS w hwS) hzB
    refine Finset.card_bij (fun f _ ↦ τ.trans f) ?_ ?_ ?_
    · intro f hf
      rcases Finset.mem_filter.1 hf with ⟨hfE1, hfle⟩
      refine Finset.mem_filter.2 ⟨hmapE1 f hfE1, fun w hwS ↦ ?_⟩
      simpa only [τ, Equiv.trans_apply, Equiv.swap_apply_right] using hfle (τ w) (hτS w hwS)
    · intro f₁ _ f₂ _ heq
      ext x : 1
      have hx := DFunLike.congr_fun heq (τ x)
      simpa only [τ, Equiv.trans_apply, Equiv.swap_apply_self] using hx
    · intro g hg
      rcases Finset.mem_filter.1 hg with ⟨hgE1, hgle⟩
      refine ⟨τ.trans g, Finset.mem_filter.2 ⟨hmapE1 g hgE1, fun w hwS ↦ ?_⟩, ?_⟩
      · simpa only [τ, Equiv.trans_apply, Equiv.swap_apply_left] using hgle (τ w) (hτS w hwS)
      · ext x : 1
        simp [τ]
  have hE1_card : #E₁ = #(sentinelSeparatingFinset A B) * (1 + #A) := by
    rw [hE1_union, Finset.card_biUnion hT_disj, Finset.sum_congr rfl hT_card,
      Finset.sum_const, smul_eq_mul, hcardS, hT_none, Nat.mul_comm]
  have hchoose_id :
      (1 + #A) * (1 + #A + #B).choose (1 + #A) = (1 + #A + #B) * (#A + #B).choose #A := by
    have hid := Nat.add_one_mul_choose_eq (#A + #B) #A
    have h1 : #A + #B + 1 = 1 + #A + #B := by omega
    have h2 : #A + 1 = 1 + #A := by omega
    rw [h1, h2, Nat.mul_comm _ (1 + #A)] at hid
    exact hid.symm
  calc
    #(sentinelSeparatingFinset A B) * ((1 + #A + #B) * (#A + #B).choose #A)
        = #(sentinelSeparatingFinset A B) * ((1 + #A) * (1 + #A + #B).choose (1 + #A)) := by
          rw [hchoose_id]
    _ = (#(sentinelSeparatingFinset A B) * (1 + #A)) * (1 + #A + #B).choose (1 + #A) :=
          (Nat.mul_assoc _ _ _).symm
    _ = #E₁ * (1 + #A + #B).choose (1 + #A) := by rw [← hE1_card]
    _ = (Fintype.card (Option X))! := hE1_choose

end SentinelSeparatingFinset

end Numbering

namespace Finset

section StrengthenedSkew

/-- **Strengthened Skew Set-Pairs Inequality**: for any finite index type `ι`, any arbitrary
(possibly infinite) ground type `α`, any skew cross-disjoint family `(A i, B i)` of finite subsets
of `α`, and any strictly ordered semifield `𝕜`,
`∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1`. -/
theorem sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs
    {α ι 𝕜 : Type*} [Fintype ι] [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (h : IsSkewCrossDisjointPairs A B) :
    ∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 := by
  classical
  let U : Finset α := Finset.univ.biUnion fun i ↦ A i ∪ B i
  let A' : ι → Finset ↥U := fun i ↦ (A i).subtype (· ∈ U)
  let B' : ι → Finset ↥U := fun i ↦ (B i).subtype (· ∈ U)
  have hsubA : ∀ i, A i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩
  have hsubB : ∀ i, B i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hx⟩
  have hcardA : ∀ i, #(A' i) = #(A i) := fun i ↦
    card_subtype_eq_of_forall_mem fun _ hx ↦ hsubA i hx
  have hcardB : ∀ i, #(B' i) = #(B i) := fun i ↦
    card_subtype_eq_of_forall_mem fun _ hx ↦ hsubB i hx
  have hskew' : IsSkewCrossDisjointPairs A' B' := by
    rw [isSkewCrossDisjointPairs_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro u huA huB
      exact Finset.disjoint_left.1 (h.disjoint i)
        (Finset.mem_subtype.1 huA) (Finset.mem_subtype.1 huB)
    · rcases h.not_disjoint_or hij with h₁₂ | h₂₁
      · refine Or.inl fun hdisj ↦ h₁₂ (Finset.disjoint_left.2 fun x hxA hxB ↦ ?_)
        let u : ↥U := ⟨x, hsubA i hxA⟩
        exact Finset.disjoint_left.1 hdisj (Finset.mem_subtype.2 hxA : u ∈ A' i)
          (Finset.mem_subtype.2 hxB : u ∈ B' j)
      · refine Or.inr fun hdisj ↦ h₂₁ (Finset.disjoint_left.2 fun x hxA hxB ↦ ?_)
        let u : ↥U := ⟨x, hsubA j hxA⟩
        exact Finset.disjoint_left.1 hdisj (Finset.mem_subtype.2 hxA : u ∈ A' j)
          (Finset.mem_subtype.2 hxB : u ∈ B' i)
  have hsum_sep :
      ∑ i : ι, #(Numbering.sentinelSeparatingFinset (A' i) (B' i)) ≤
        (Fintype.card (Option ↥U))! := by
    calc
      ∑ i : ι, #(Numbering.sentinelSeparatingFinset (A' i) (B' i))
          = #(Finset.univ.biUnion fun i ↦
              Numbering.sentinelSeparatingFinset (A' i) (B' i)) := by
            rw [Finset.card_biUnion]
            intro i _ j _ hij
            exact Numbering.pairwiseDisjoint_sentinelSeparatingFinset hskew' hij
      _ ≤ #(Finset.univ : Finset (Numbering (Option ↥U))) :=
            Finset.card_le_card (Finset.subset_univ _)
      _ = (Fintype.card (Option ↥U))! := by rw [Finset.card_univ, Fintype.card_numbering]
  have hfac_pos : (0 : 𝕜) < ((Fintype.card (Option ↥U))! : 𝕜) :=
    Nat.cast_pos.2 (Nat.factorial_pos _)
  have hterm : ∀ i : ι,
      (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) =
        (#(Numbering.sentinelSeparatingFinset (A' i) (B' i)) : 𝕜) /
          ((Fintype.card (Option ↥U))! : 𝕜) := by
    intro i
    let d : ℕ := (1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i)
    have hd_pos : 0 < d :=
      Nat.mul_pos (by omega) (PaperLib.Nat.choose_add_pos #(A i) #(B i))
    have hd_ne : (d : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
    have hd_cast : (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)) = (d : 𝕜) := by
      push_cast [d]
      rfl
    have hid :
        (#(Numbering.sentinelSeparatingFinset (A' i) (B' i)) : 𝕜) * (d : 𝕜) =
          ((Fintype.card (Option ↥U))! : 𝕜) := by
      have hnat := Numbering.card_sentinelSeparatingFinset_mul_choose (hskew'.disjoint i)
      rw [hcardA i, hcardB i] at hnat
      exact_mod_cast hnat
    rw [hd_cast]
    apply mul_left_cancel₀ hd_ne
    rw [mul_inv_cancel₀ hd_ne, mul_div_assoc', mul_comm, hid, div_self hfac_pos.ne']
  calc
    ∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹)
        = ∑ i : ι,
            (#(Numbering.sentinelSeparatingFinset (A' i) (B' i)) : 𝕜) /
              ((Fintype.card (Option ↥U))! : 𝕜) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : ι, (#(Numbering.sentinelSeparatingFinset (A' i) (B' i)) : 𝕜)) /
          ((Fintype.card (Option ↥U))! : 𝕜) := (Finset.sum_div _ _ _).symm
    _ ≤ ((Fintype.card (Option ↥U))! : 𝕜) / ((Fintype.card (Option ↥U))! : 𝕜) := by
          refine div_le_div_of_nonneg_right ?_ hfac_pos.le
          rw [← Nat.cast_sum]
          exact Nat.cast_le.2 hsum_sep
    _ = 1 := div_self hfac_pos.ne'

/-- For any finite linearly ordered index type `ι`, any ground type `α`, any ordered
cross-disjoint family `(A i, B i)` of finite subsets of `α`, and any strictly ordered semifield `𝕜`,
`∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1`. -/
theorem sum_inv_one_add_mul_choose_le_one_of_isOrderedCrossDisjointPairs
    {α ι 𝕜 : Type*} [Fintype ι] [LinearOrder ι]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 :=
  sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs h.isSkewCrossDisjointPairs

/-- For any ordered cross-disjoint family `(A i, B i)` indexed by `Fin m` of subsets of `Fin n`,
`∑ i : Fin m, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1`. -/
theorem sum_inv_one_add_mul_choose_le_one_fin
    {m n : ℕ} {A B : Fin m → Finset (Fin n)} (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1 :=
  sum_inv_one_add_mul_choose_le_one_of_isOrderedCrossDisjointPairs h

/-- **Hegedűs–Frankl Skew Set-Pairs Inequality**: for any finite ground type `X`, any finite index
type `ι`, any skew cross-disjoint family `(A i, B i)` of subsets of `X`, and any strictly ordered
semifield `𝕜`,
`∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 + (Fintype.card X : 𝕜)`. -/
theorem sum_inv_choose_add_le_one_add_card_of_isSkewCrossDisjointPairs
    {X ι 𝕜 : Type*} [Fintype X] [Fintype ι]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset X} (h : IsSkewCrossDisjointPairs A B) :
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤ 1 + (Fintype.card X : 𝕜) := by
  classical
  have hterm : ∀ i : ι,
      (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) ≤
        (1 + (Fintype.card X : 𝕜)) *
          (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) := by
    intro i
    have hcard_le : #(A i) + #(B i) ≤ Fintype.card X := by
      rw [← Finset.card_union_of_disjoint (h.disjoint i)]
      exact Finset.card_le_univ (A i ∪ B i)
    let s : 𝕜 := 1 + (#(A i) : 𝕜) + (#(B i) : 𝕜)
    let c : 𝕜 := ((#(A i) + #(B i)).choose #(A i) : 𝕜)
    have hs_pos : (0 : 𝕜) < s := by
      have hs_nat : 0 < 1 + #(A i) + #(B i) := by omega
      simpa only [s, Nat.cast_add, Nat.cast_one] using (Nat.cast_pos.2 hs_nat : (0 : 𝕜) < _)
    have hc_pos : (0 : 𝕜) < c := Nat.cast_pos.2 (PaperLib.Nat.choose_add_pos #(A i) #(B i))
    have hs_le : s ≤ 1 + (Fintype.card X : 𝕜) := by
      have hle_nat : 1 + #(A i) + #(B i) ≤ 1 + Fintype.card X := by omega
      simpa only [s, Nat.cast_add, Nat.cast_one] using (Nat.cast_le.2 hle_nat : (_ : 𝕜) ≤ _)
    have hsc_inv_nonneg : 0 ≤ (s * c)⁻¹ := inv_nonneg.2 (mul_pos hs_pos hc_pos).le
    have heq : c⁻¹ = s * (s * c)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    change c⁻¹ ≤ (1 + (Fintype.card X : 𝕜)) * (s * c)⁻¹
    rw [heq]
    exact mul_le_mul_of_nonneg_right hs_le hsc_inv_nonneg
  calc
    ∑ i : ι, (((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹)
        ≤ ∑ i : ι, (1 + (Fintype.card X : 𝕜)) *
            (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (1 + (Fintype.card X : 𝕜)) *
          ∑ i : ι, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (1 + (Fintype.card X : 𝕜)) * 1 := by
          refine mul_le_mul_of_nonneg_left
            (sum_inv_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs h) ?_
          exact add_nonneg zero_le_one (Nat.cast_nonneg _)
    _ = 1 + (Fintype.card X : 𝕜) := mul_one _

/-- For any ordered cross-disjoint family `(A i, B i)` indexed by `Fin m` of subsets of `Fin n`,
`∑ i : Fin m, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1 + (n : ℝ)`. -/
theorem sum_inv_choose_add_le_one_add_fin
    {m n : ℕ} {A B : Fin m → Finset (Fin n)} (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) ≤ 1 + (n : ℝ) := by
  simpa only [Fintype.card_fin] using
    sum_inv_choose_add_le_one_add_card_of_isSkewCrossDisjointPairs (𝕜 := ℝ)
      h.isSkewCrossDisjointPairs

/-- Nontrivial 4-pair witness on `Fin 2`: ordering the complementary pairs `(S, Sᶜ)` by decreasing
size yields an ordered cross-disjoint family that is not symmetrically cross-disjoint and
simultaneously attains equality in both the strengthened skew bound (`1`) and the Hegedűs–Frankl
bound (`1 + 2 = 3`). -/
theorem exists_isOrderedCrossDisjointPairs_sharp_fin_two :
    Nontrivial (Fin 2) ∧
      ∃ A B : Fin 4 → Finset (Fin 2),
        IsOrderedCrossDisjointPairs A B ∧
        ¬ IsCrossDisjointPairs A B ∧
        ∑ i : Fin 4, (((1 + #(A i) + #(B i)) * (#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) = 1 ∧
        ∑ i : Fin 4, (((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹) = 1 + (2 : ℝ) := by
  let A : Fin 4 → Finset (Fin 2) := ![{0, 1}, {0}, {1}, ∅]
  let B : Fin 4 → Finset (Fin 2) := ![∅, {1}, {0}, {0, 1}]
  refine ⟨inferInstance, A, B, ?_, ?_, ?_, ?_⟩
  · rw [isOrderedCrossDisjointPairs_iff]
    refine ⟨by decide, fun i j hij ↦ ?_⟩
    revert i j hij
    decide
  · intro hcross
    have h10 : ¬ Disjoint (A 1) (B 0) := hcross.not_disjoint (by decide : (1 : Fin 4) ≠ 0)
    revert h10
    decide
  · rw [Fin.sum_univ_four]
    norm_num [A, B]
  · rw [Fin.sum_univ_four]
    norm_num [A, B]

end StrengthenedSkew

section PartitionAndAMGM

/-- If `(X k)` is a pairwise-disjoint family of subsets of a finite type `α` whose union is
`Finset.univ`, then `∑ k : κ, #(X k) = Fintype.card α`. -/
theorem sum_card_of_pairwise_disjoint_biUnion_eq_univ
    {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] {X : κ → Finset α}
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ) :
    ∑ k : κ, #(X k) = Fintype.card α := by
  rw [← Finset.card_biUnion (fun k₁ _ k₂ _ hk ↦ hdisj hk), hunion, Finset.card_univ]

/-- Restricting `A ∩ S` to the subtype `↥S` preserves its cardinality `#(A ∩ S)`. -/
theorem card_subtype_inter_eq {α : Type*} [DecidableEq α] (A S : Finset α) :
    #((A ∩ S).subtype (· ∈ S)) = #(A ∩ S) :=
  card_subtype_eq_of_forall_mem fun _ hx ↦ (Finset.mem_inter.1 hx).2

/-- Restricting `A ∩ S` and `B ∩ S` to the subtype `↥S` preserves disjointness: the subtype sets
are disjoint if and only if `A ∩ S` and `B ∩ S` are disjoint. -/
theorem disjoint_subtype_inter_iff {α : Type*} [DecidableEq α] (A B S : Finset α) :
    Disjoint ((A ∩ S).subtype (· ∈ S)) ((B ∩ S).subtype (· ∈ S)) ↔ Disjoint (A ∩ S) (B ∩ S) := by
  simp only [Finset.disjoint_left, Finset.mem_subtype]
  exact ⟨fun h x hxA hxB ↦ @h ⟨x, (Finset.mem_inter.1 hxA).2⟩ hxA hxB,
    fun h u huA huB ↦ h huA huB⟩

/-- When `A` is contained in `Finset.univ.biUnion X`, the trace pairs `(A ∩ X k, B ∩ X k)` are
disjoint for every `k : κ` if and only if `A` and `B` are disjoint. -/
theorem forall_disjoint_inter_iff_of_subset_biUnion
    {α κ : Type*} [DecidableEq α] [Fintype κ] {X : κ → Finset α} {A B : Finset α}
    (hA : A ⊆ Finset.univ.biUnion X) :
    (∀ k : κ, Disjoint (A ∩ X k) (B ∩ X k)) ↔ Disjoint A B := by
  refine ⟨fun h ↦ Finset.disjoint_left.2 fun x hxA hxB ↦ ?_,
    fun hAB k ↦ hAB.mono Finset.inter_subset_left Finset.inter_subset_left⟩
  rcases Finset.mem_biUnion.1 (hA hxA) with ⟨k, -, hxX⟩
  exact Finset.disjoint_left.1 (h k)
    (Finset.mem_inter.2 ⟨hxA, hxX⟩) (Finset.mem_inter.2 ⟨hxB, hxX⟩)

/-- For any disjoint sets `A` and `B` and any finite set `S`, `#(A ∩ S) + #(B ∩ S) ≤ #S`. -/
theorem card_inter_add_card_inter_le {α : Type*} [DecidableEq α] {A B S : Finset α}
    (hAB : Disjoint A B) : #(A ∩ S) + #(B ∩ S) ≤ #S := by
  have hdisj : Disjoint (A ∩ S) (B ∩ S) :=
    hAB.mono Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card
    (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)

/-- For any partition of `Fin n` into `r ≥ 1` pairwise-disjoint blocks `X : Fin r → Finset (Fin n)`
with `Finset.univ.biUnion X = Finset.univ`,
`∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r`. -/
theorem prod_one_add_card_le_one_add_div_pow
    {n r : ℕ} {X : Fin r → Finset (Fin n)} (hr : 1 ≤ r)
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ) :
    ∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r := by
  let z : Fin r → ℝ := fun k ↦ 1 + (#(X k) : ℝ)
  let w : Fin r → ℝ := fun _ ↦ 1
  have hr_ne : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
  have hw_sum : ∑ k : Fin r, w k = (r : ℝ) := by simp [w]
  have hz_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin r)), 0 ≤ z k := fun k _ ↦ by
    dsimp [z]
    positivity
  have hprod_nonneg : 0 ≤ ∏ k : Fin r, z k := Finset.prod_nonneg hz_nonneg
  have hgm := Real.geom_mean_le_arith_mean Finset.univ w z (fun _ _ ↦ zero_le_one)
    (hw_sum.symm ▸ hr_pos) hz_nonneg
  have hprod_eq : (∏ k : Fin r, z k ^ w k) = ∏ k : Fin r, z k :=
    Finset.prod_congr rfl fun k _ ↦ Real.rpow_one (z k)
  have hsum_card : ∑ k : Fin r, #(X k) = n := by
    simpa only [Fintype.card_fin] using
      sum_card_of_pairwise_disjoint_biUnion_eq_univ hdisj hunion
  have harith_eq : (∑ k : Fin r, w k * z k) / (∑ k : Fin r, w k) = 1 + (n : ℝ) / r := by
    have hnum : ∑ k : Fin r, w k * z k = (r : ℝ) + (n : ℝ) := by
      simp only [w, z, one_mul]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_one, ← Nat.cast_sum, hsum_card]
    rw [hnum, hw_sum, add_div, div_self hr_pos.ne']
  rw [hprod_eq, harith_eq, hw_sum] at hgm
  calc
    ∏ k : Fin r, (1 + (#(X k) : ℝ))
        = ((∏ k : Fin r, z k) ^ ((r : ℝ)⁻¹)) ^ r :=
          (Real.rpow_inv_natCast_pow hprod_nonneg hr_ne).symm
    _ ≤ (1 + (n : ℝ) / r) ^ r :=
          pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hgm r

end PartitionAndAMGM

end Finset
