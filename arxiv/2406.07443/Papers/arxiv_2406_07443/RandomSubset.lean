module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "Constructions of Turán
   systems that are tight up to a multiplicative constant", arXiv:2406.07443,
   https://arxiv.org/abs/2406.07443, DOI: https://doi.org/10.1016/j.aim.2025.110148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-!
# Bernoulli Subsets and Binomial Random Uniform Hypergraphs

Finite Bernoulli subset weights `bernoulliWeight` (`PaperLib.Combinatorics.Hypergraph.Uniform`),
expectation calculus and first-moment bounds on `Finset α`, and binomial random `l`-uniform
hypergraphs on a finite vertex type `U` via `toUniformHypergraphOfSubsets`.

## Main declarations

1. **Complement involution and disjointness marginals**:
   - `Papers.arxiv_2406_07443.bernoulliWeight_compl`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_disjoint`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mem`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_notMem`
2. **Expectation calculus and first-moment probabilistic method**:
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mul_ite`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mul_sum`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mul_card_eq_sum`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mul_le_of_le`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mul_card_union_le`
   - `Papers.arxiv_2406_07443.exists_le_sum_bernoulliWeight_mul`
   - `Papers.arxiv_2406_07443.exists_card_union_le_of_sum_bernoulliWeight_le`
3. **Binomial random `l`-uniform hypergraphs**:
   - `Papers.arxiv_2406_07443.toUniformHypergraphOfSubsets`
   - `Papers.arxiv_2406_07443.toUniformHypergraphOfSubsets_def`
   - `Papers.arxiv_2406_07443.edges_toUniformHypergraphOfSubsets`
   - `Papers.arxiv_2406_07443.mem_edges_toUniformHypergraphOfSubsets_iff`
   - `Papers.arxiv_2406_07443.mem_edges_toUniformHypergraphOfSubsets_of_card_iff`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_mem_toUniformHypergraphOfSubsets`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_forall_powersetCard_notMem`
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_forall_powersetCard_notMem_of_card`
   - `Papers.arxiv_2406_07443.exists_uniformHypergraph_le_expectation`
4. **Non-vacuity witnesses**:
   - `Papers.arxiv_2406_07443.sum_bernoulliWeight_disjoint_finThree_witness`
   - `Papers.arxiv_2406_07443.toUniformHypergraphOfSubsets_finThree_witnesses`

## Source correspondence

- `main.tex`:
  - `\label{lm:main}` (lines 253–280): finite Bernoulli `(k - 1)`-graph `S`, first-moment
    expectation splitting on `|S^* ∪ T^*|`, singleton marginal `c / k`, and avoidance marginal
    `(1 - c / k)^k`.
  - `\label{lm:General}` (lines 332–363): finite Bernoulli `(k - R)`-graph `S`, first-moment
    selection of `H_n^r = S^* ∪ T^*`, singleton marginal `c / \binom{k}{R}`, and avoidance
    marginal `(1 - c / \binom{k}{R})^{\binom{k}{R}}`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2406_07443

/-! ### 1. Complement involution and disjointness marginals -/

section ComplementAndMarginals

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Complementing a finite subset `Q` swaps the Bernoulli retention parameter `q` with `1 - q`. -/
theorem bernoulliWeight_compl (q : ℝ) (Q : Finset α) :
    bernoulliWeight q (univ \ Q) = bernoulliWeight (1 - q) Q := by
  rw [bernoulliWeight_def, bernoulliWeight_def, Finset.sdiff_sdiff_eq_self (subset_univ Q),
    sub_sub_cancel, mul_comm]

/-- **Disjointness marginal identity**: for any `A : Finset α` and `q : ℝ`, summing
`bernoulliWeight q Q` over all `Q : Finset α` disjoint from `A` equals `(1 - q) ^ #A`. -/
theorem sum_bernoulliWeight_disjoint (A : Finset α) (q : ℝ) :
    (∑ Q : Finset α with Disjoint Q A, bernoulliWeight q Q) = (1 - q) ^ #A := by
  have hsum : (∑ Q : Finset α with Disjoint Q A, bernoulliWeight q Q) =
      ∑ R : Finset α with A ⊆ R, bernoulliWeight (1 - q) R := by
    refine sum_bij (fun Q _ ↦ univ \ Q)
      (fun Q hQ ↦ mem_filter.mpr ⟨mem_univ _, fun a ha ↦
        mem_sdiff.mpr ⟨mem_univ a, disjoint_right.mp (mem_filter.mp hQ).2 ha⟩⟩)
      ?_ ?_ fun Q _ ↦ by
        have h := (bernoulliWeight_compl (1 - q) Q).symm
        rwa [sub_sub_cancel] at h
    · intro Q₁ _ Q₂ _ hEq
      rw [← Finset.sdiff_sdiff_eq_self (subset_univ Q₁),
        ← Finset.sdiff_sdiff_eq_self (subset_univ Q₂), hEq]
    · intro R hR
      refine ⟨univ \ R, mem_filter.mpr ⟨mem_univ _, ?_⟩,
        Finset.sdiff_sdiff_eq_self (subset_univ R)⟩
      exact disjoint_left.mpr fun a ha haR ↦
        (mem_sdiff.mp ha).2 ((mem_filter.mp hR).2 haR)
  rw [hsum, sum_bernoulliWeight_superset A (1 - q)]

/-- **Singleton inclusion marginal**: summing `bernoulliWeight q Q` over all `Q` containing `x`
equals `q`. -/
theorem sum_bernoulliWeight_mem {x : α} (q : ℝ) :
    (∑ Q : Finset α with x ∈ Q, bernoulliWeight q Q) = q := by
  have hfilter : (univ.filter fun Q : Finset α ↦ x ∈ Q) =
      univ.filter fun Q : Finset α ↦ ({x} : Finset α) ⊆ Q := by
    ext Q; simp [singleton_subset_iff]
  rw [hfilter, sum_bernoulliWeight_superset {x} q, card_singleton, pow_one]

/-- **Singleton exclusion marginal**: summing `bernoulliWeight q Q` over all `Q` avoiding `x`
equals `1 - q`. -/
theorem sum_bernoulliWeight_notMem {x : α} (q : ℝ) :
    (∑ Q : Finset α with x ∉ Q, bernoulliWeight q Q) = 1 - q := by
  have hfilter : (univ.filter fun Q : Finset α ↦ x ∉ Q) =
      univ.filter fun Q : Finset α ↦ Disjoint Q {x} := by
    ext Q; simp [disjoint_singleton_right]
  rw [hfilter, sum_bernoulliWeight_disjoint {x} q, card_singleton, pow_one]

end ComplementAndMarginals

/-! ### 2. Expectation calculus and first-moment probabilistic method -/

section FirstMoment

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Weighted sum of a scaled indicator function `if P Q then c else 0` under `bernoulliWeight`. -/
theorem sum_bernoulliWeight_mul_ite {P : Finset α → Prop} [DecidablePred P] (q c : ℝ) :
    (∑ Q : Finset α, bernoulliWeight q Q * (if P Q then c else 0)) =
      c * ∑ Q : Finset α with P Q, bernoulliWeight q Q := by
  simp_rw [mul_ite, mul_zero, ← sum_filter, mul_sum, mul_comm _ c]

/-- Linearity of `bernoulliWeight`-expectation with respect to finite sums. -/
theorem sum_bernoulliWeight_mul_sum {ι : Type*} (I : Finset ι) (q : ℝ) (g : ι → Finset α → ℝ) :
    (∑ Q : Finset α, bernoulliWeight q Q * ∑ i ∈ I, g i Q) =
      ∑ i ∈ I, ∑ Q : Finset α, bernoulliWeight q Q * g i Q := by
  simp_rw [mul_sum]; exact sum_comm

/-- **Linearity of expectation for filtered counts**: the `bernoulliWeight`-expectation of
`#(U.filter fun b ↦ P b Q)` equals the sum over `b ∈ U` of the `bernoulliWeight`-marginal of
`P b Q`. -/
theorem sum_bernoulliWeight_mul_card_eq_sum {β : Type*} (U : Finset β)
    (P : β → Finset α → Prop) [∀ b, DecidablePred (P b)] (q : ℝ) :
    (∑ Q : Finset α, bernoulliWeight q Q * (#(U.filter fun b ↦ P b Q) : ℝ)) =
      ∑ b ∈ U, ∑ Q : Finset α with P b Q, bernoulliWeight q Q := by
  have hcard (Q : Finset α) :
      (#(U.filter fun b ↦ P b Q) : ℝ) = ∑ b ∈ U, if P b Q then (1 : ℝ) else 0 := by
    rw [card_eq_sum_ones, sum_filter, Nat.cast_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hcard, sum_bernoulliWeight_mul_sum, mul_ite, mul_one, mul_zero, ← sum_filter]

/-- Monotonicity of `bernoulliWeight`-expectation when `0 ≤ q ≤ 1`. -/
theorem sum_bernoulliWeight_mul_le_of_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f g : Finset α → ℝ} (hfg : ∀ Q, f Q ≤ g Q) :
    (∑ Q : Finset α, bernoulliWeight q Q * f Q) ≤
      ∑ Q : Finset α, bernoulliWeight q Q * g Q :=
  sum_le_sum fun Q _ ↦ mul_le_mul_of_nonneg_left (hfg Q) (bernoulliWeight_nonneg hq0 hq1 Q)

/-- Union bound on expected cardinality under `bernoulliWeight` when `0 ≤ q ≤ 1`. -/
theorem sum_bernoulliWeight_mul_card_union_le {β : Type*} [DecidableEq β] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A B : Finset α → Finset β) :
    (∑ Q : Finset α, bernoulliWeight q Q * (#(A Q ∪ B Q) : ℝ)) ≤
      (∑ Q : Finset α, bernoulliWeight q Q * (#(A Q) : ℝ)) +
        ∑ Q : Finset α, bernoulliWeight q Q * (#(B Q) : ℝ) := by
  calc
    (∑ Q : Finset α, bernoulliWeight q Q * (#(A Q ∪ B Q) : ℝ))
        ≤ ∑ Q : Finset α, bernoulliWeight q Q * ((#(A Q) : ℝ) + (#(B Q) : ℝ)) := by
          refine sum_bernoulliWeight_mul_le_of_le hq0 hq1 fun Q ↦ ?_
          exact_mod_cast card_union_le (A Q) (B Q)
    _ = (∑ Q : Finset α, bernoulliWeight q Q * (#(A Q) : ℝ)) +
          ∑ Q : Finset α, bernoulliWeight q Q * (#(B Q) : ℝ) := by
          simp_rw [mul_add, sum_add_distrib]

/-- **First-moment existence (lower tail)**: for `0 ≤ q ≤ 1`, there exists `Q : Finset α` whose
value `f Q` is at most its `bernoulliWeight q`-expectation. -/
theorem exists_le_sum_bernoulliWeight_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (f : Finset α → ℝ) :
    ∃ Q : Finset α, f Q ≤ ∑ Q' : Finset α, bernoulliWeight q Q' * f Q' := by
  by_contra! hlt
  have hex_pos : ∃ Q ∈ (univ : Finset (Finset α)), 0 < bernoulliWeight q Q := by
    by_contra! hnonpos
    have h1 : (∑ Q : Finset α, bernoulliWeight q Q) = 0 :=
      sum_eq_zero fun Q _ ↦ le_antisymm (hnonpos Q (mem_univ Q)) (bernoulliWeight_nonneg hq0 hq1 Q)
    rw [sum_bernoulliWeight_eq_one] at h1
    exact one_ne_zero h1
  rcases hex_pos with ⟨Q₁, hQ₁, hpos⟩
  have hstrict :
      (∑ Q' : Finset α, bernoulliWeight q Q' * (∑ Q : Finset α, bernoulliWeight q Q * f Q)) <
        ∑ Q' : Finset α, bernoulliWeight q Q' * f Q' :=
    sum_lt_sum (fun Q _ ↦ mul_le_mul_of_nonneg_left (hlt Q).le (bernoulliWeight_nonneg hq0 hq1 Q))
      ⟨Q₁, hQ₁, mul_lt_mul_of_pos_left (hlt Q₁) hpos⟩
  rw [← sum_mul, sum_bernoulliWeight_eq_one, one_mul] at hstrict
  exact hstrict.false

/-- **First-moment union existence**: if `A Q` and `B Q` have `bernoulliWeight q`-expected
cardinalities bounded by `B₁` and `B₂` with `0 ≤ q ≤ 1`, then some `Q` satisfies
`#(A Q ∪ B Q) ≤ B₁ + B₂`. -/
theorem exists_card_union_le_of_sum_bernoulliWeight_le {β : Type*} [DecidableEq β]
    {q B₁ B₂ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A B : Finset α → Finset β)
    (hA : (∑ Q : Finset α, bernoulliWeight q Q * (#(A Q) : ℝ)) ≤ B₁)
    (hB : (∑ Q : Finset α, bernoulliWeight q Q * (#(B Q) : ℝ)) ≤ B₂) :
    ∃ Q : Finset α, (#(A Q ∪ B Q) : ℝ) ≤ B₁ + B₂ := by
  obtain ⟨Q, hQ⟩ := exists_le_sum_bernoulliWeight_mul hq0 hq1 fun Q ↦ (#(A Q ∪ B Q) : ℝ)
  exact ⟨Q, hQ.trans ((sum_bernoulliWeight_mul_card_union_le hq0 hq1 A B).trans (add_le_add hA hB))⟩

end FirstMoment

/-! ### 3. Binomial random `l`-uniform hypergraphs -/

section BinomialHypergraph

/-- The `l`-uniform hypergraph on `U` formed by a subset `Q` of `l`-element subsets of `U`. -/
def toUniformHypergraphOfSubsets {U : Type*} [Fintype U] {l : ℕ}
    (Q : Finset ((univ : Finset U).powersetCard l)) : UniformHypergraph l U where
  edges := Q.map ⟨Subtype.val, Subtype.val_injective⟩
  edge_card e he := by
    rcases mem_map.mp he with ⟨⟨f, hf⟩, _, rfl⟩
    exact (mem_powersetCard.mp hf).2

/-- Definitional unfolding of `toUniformHypergraphOfSubsets`. -/
lemma toUniformHypergraphOfSubsets_def {U : Type*} [Fintype U] {l : ℕ}
    (Q : Finset ((univ : Finset U).powersetCard l)) :
    toUniformHypergraphOfSubsets Q =
      ⟨Q.map ⟨Subtype.val, Subtype.val_injective⟩, fun e he ↦ by
        rcases mem_map.mp he with ⟨⟨f, hf⟩, _, rfl⟩
        exact (mem_powersetCard.mp hf).2⟩ := by
  rfl

/-- The hyperedge finset of `toUniformHypergraphOfSubsets Q`. -/
@[simp, grind =] lemma edges_toUniformHypergraphOfSubsets {U : Type*} [Fintype U] {l : ℕ}
    (Q : Finset ((univ : Finset U).powersetCard l)) :
    (toUniformHypergraphOfSubsets Q).edges = Q.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  rfl

/-- Membership characterization for hyperedges of `toUniformHypergraphOfSubsets Q`. -/
@[grind =] lemma mem_edges_toUniformHypergraphOfSubsets_iff {U : Type*} [Fintype U]
    {l : ℕ} {Q : Finset ((univ : Finset U).powersetCard l)} {e : Finset U} :
    e ∈ (toUniformHypergraphOfSubsets Q).edges ↔
      ∃ he : e ∈ (univ : Finset U).powersetCard l, ⟨e, he⟩ ∈ Q := by
  rw [edges_toUniformHypergraphOfSubsets, mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨f, hf⟩, hfQ, rfl⟩; exact ⟨hf, hfQ⟩
  · rintro ⟨he, heQ⟩; exact ⟨⟨e, he⟩, heQ, rfl⟩

/-- Membership criteria for an `l`-element subset `e` in `toUniformHypergraphOfSubsets Q`. -/
lemma mem_edges_toUniformHypergraphOfSubsets_of_card_iff {U : Type*} [Fintype U] {l : ℕ}
    {e : Finset U} (he : #e = l) (Q : Finset ((univ : Finset U).powersetCard l)) :
    e ∈ (toUniformHypergraphOfSubsets Q).edges ↔
      ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩⟩ ∈ Q := by
  rw [mem_edges_toUniformHypergraphOfSubsets_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨mem_powersetCard.mpr ⟨subset_univ e, he⟩, h⟩⟩

/-- **Single-edge marginal** for a binomial random `l`-uniform hypergraph: any fixed `l`-subset `e`
appears in `toUniformHypergraphOfSubsets Q` with `bernoulliWeight p`-probability `p`. -/
theorem sum_bernoulliWeight_mem_toUniformHypergraphOfSubsets {U : Type*} [Fintype U]
    [DecidableEq U] {l : ℕ} {e : Finset U} (he : #e = l) (p : ℝ) :
    (∑ Q : Finset ((univ : Finset U).powersetCard l) with
        e ∈ (toUniformHypergraphOfSubsets Q).edges, bernoulliWeight p Q) = p := by
  have hfilter :
      (univ.filter fun Q : Finset ((univ : Finset U).powersetCard l) ↦
        e ∈ (toUniformHypergraphOfSubsets Q).edges) =
      univ.filter fun Q : Finset ((univ : Finset U).powersetCard l) ↦
        ⟨e, mem_powersetCard.mpr ⟨subset_univ e, he⟩⟩ ∈ Q := by
    ext Q
    simp only [mem_filter, mem_univ, true_and]
    exact mem_edges_toUniformHypergraphOfSubsets_of_card_iff he Q
  rw [hfilter, sum_bernoulliWeight_mem]

private noncomputable def powersetCardLift {U : Type*} [Fintype U] (l : ℕ) (Y : Finset U) :
    Finset ((univ : Finset U).powersetCard l) :=
  (Y.powersetCard l).attach.map
    ⟨fun e ↦ ⟨e.1, mem_powersetCard.mpr ⟨subset_univ e.1, (mem_powersetCard.mp e.2).2⟩⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; exact Subtype.ext h⟩

private lemma card_powersetCardLift {U : Type*} [Fintype U] (l : ℕ) (Y : Finset U) :
    #(powersetCardLift l Y) = (#Y).choose l := by
  rw [powersetCardLift, card_map, card_attach, card_powersetCard]

private lemma mem_powersetCardLift_iff {U : Type*} [Fintype U] {l : ℕ} {Y : Finset U}
    {x : (univ : Finset U).powersetCard l} :
    x ∈ powersetCardLift l Y ↔ x.1 ∈ Y.powersetCard l := by
  rw [powersetCardLift, mem_map]
  refine ⟨?_, fun hx ↦ ⟨⟨x.1, hx⟩, mem_attach _ _, Subtype.ext rfl⟩⟩
  rintro ⟨⟨e, he⟩, _, hEq⟩
  have hval : e = x.1 := congrArg Subtype.val hEq
  rwa [← hval]

/-- **Subset-avoidance marginal** for a binomial random `l`-uniform hypergraph: the
`bernoulliWeight p`-probability that no `l`-subset of `Y` is an edge of
`toUniformHypergraphOfSubsets Q` equals `(1 - p) ^ (#Y).choose l`. -/
theorem sum_bernoulliWeight_forall_powersetCard_notMem {U : Type*} [Fintype U] [DecidableEq U]
    (Y : Finset U) (l : ℕ) (p : ℝ) :
    (∑ Q : Finset ((univ : Finset U).powersetCard l) with
        ∀ e ∈ Y.powersetCard l, e ∉ (toUniformHypergraphOfSubsets Q).edges,
        bernoulliWeight p Q) =
      (1 - p) ^ (#Y).choose l := by
  have hfilter :
      (univ.filter fun Q : Finset ((univ : Finset U).powersetCard l) ↦
        ∀ e ∈ Y.powersetCard l, e ∉ (toUniformHypergraphOfSubsets Q).edges) =
      univ.filter fun Q : Finset ((univ : Finset U).powersetCard l) ↦
        Disjoint Q (powersetCardLift l Y) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, disjoint_right, mem_powersetCardLift_iff]
    refine ⟨fun h x hx hQ ↦ ?_, fun h e he hmem ↦ ?_⟩
    · refine h x.1 hx ?_
      rw [mem_edges_toUniformHypergraphOfSubsets_iff]
      exact ⟨x.2, hQ⟩
    · have hcard : #e = l := (mem_powersetCard.mp he).2
      rw [mem_edges_toUniformHypergraphOfSubsets_of_card_iff hcard] at hmem
      exact h he hmem
  rw [hfilter, sum_bernoulliWeight_disjoint (powersetCardLift l Y) p, card_powersetCardLift]

/-- **Subset-avoidance marginal** specialized to `#Y = k` and `l = k - R` for `R ≤ k`: the
`bernoulliWeight p`-probability that no `(k - R)`-subset of `Y` is an edge equals
`(1 - p) ^ (k.choose R)`. -/
theorem sum_bernoulliWeight_forall_powersetCard_notMem_of_card {U : Type*} [Fintype U]
    [DecidableEq U] {Y : Finset U} {k R : ℕ} (hY : #Y = k) (hRk : R ≤ k) (p : ℝ) :
    (∑ Q : Finset ((univ : Finset U).powersetCard (k - R)) with
        ∀ e ∈ Y.powersetCard (k - R), e ∉ (toUniformHypergraphOfSubsets Q).edges,
        bernoulliWeight p Q) =
      (1 - p) ^ (k.choose R) := by
  rw [sum_bernoulliWeight_forall_powersetCard_notMem, hY, Nat.choose_symm hRk]

/-- **Direct first-moment existence** for binomial random `l`-uniform hypergraphs: for `0 ≤ p ≤ 1`
and any objective `f : UniformHypergraph l U → ℝ`, there exists an `l`-uniform hypergraph `S` on
`U` with `f S` at most the `bernoulliWeight p`-expectation of `f ∘ toUniformHypergraphOfSubsets`. -/
theorem exists_uniformHypergraph_le_expectation {U : Type*} [Fintype U] [DecidableEq U]
    {l : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : UniformHypergraph l U → ℝ) :
    ∃ S : UniformHypergraph l U, f S ≤
      ∑ Q : Finset ((univ : Finset U).powersetCard l),
        bernoulliWeight p Q * f (toUniformHypergraphOfSubsets Q) := by
  obtain ⟨Q, hQ⟩ :=
    exists_le_sum_bernoulliWeight_mul hp0 hp1 fun Q ↦ f (toUniformHypergraphOfSubsets Q)
  exact ⟨toUniformHypergraphOfSubsets Q, hQ⟩

end BinomialHypergraph

/-! ### 4. Non-vacuity witnesses on `Fin 3` -/

section Witnesses

/-- Concrete `Fin 3` witness verifying `sum_bernoulliWeight_disjoint` at `q = 1 / 2`. -/
theorem sum_bernoulliWeight_disjoint_finThree_witness :
    (∑ Q : Finset (Fin 3) with Disjoint Q ({0, 1} : Finset (Fin 3)),
      bernoulliWeight (1 / 2 : ℝ) Q) = (1 / 4 : ℝ) := by
  rw [sum_bernoulliWeight_disjoint]
  have hcard : #({0, 1} : Finset (Fin 3)) = 2 := by decide
  rw [hcard]
  norm_num

/-- Concrete non-degenerate `2`-uniform hypergraph outcomes of `toUniformHypergraphOfSubsets` on
`Fin 3`, exhibiting both the empty outcome and a nonempty edge outcome. -/
theorem toUniformHypergraphOfSubsets_finThree_witnesses :
    (toUniformHypergraphOfSubsets
      (∅ : Finset ((univ : Finset (Fin 3)).powersetCard 2))).edges = ∅ ∧
      let e01 : ((univ : Finset (Fin 3)).powersetCard 2) :=
        ⟨{0, 1}, mem_powersetCard.mpr ⟨subset_univ _, by decide⟩⟩
      ({0, 1} : Finset (Fin 3)) ∈ (toUniformHypergraphOfSubsets ({e01})).edges ∧
        #(toUniformHypergraphOfSubsets ({e01})).edges = 1 := by
  refine ⟨by simp, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [mem_edges_toUniformHypergraphOfSubsets_of_card_iff (by decide)]
    exact mem_singleton_self _
  · rw [edges_toUniformHypergraphOfSubsets, card_map, card_singleton]

end Witnesses

end Papers.arxiv_2406_07443
