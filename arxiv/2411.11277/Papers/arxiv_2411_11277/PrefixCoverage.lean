module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thai Bui, Hoa T. Vu, "Massively Parallel
   Maximum Coverage Revisited", arXiv:2411.11277, https://arxiv.org/abs/2411.11277. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11277.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parallel Prefix Coverage and Collection Pruning (Algorithm 1, Lemmas 2 and 3)

Formalizes the recursive parallel prefix coverage algorithm (Algorithm 1, `alg:prefix-coverage`),
its `O(log k)`-round MPC analysis (Lemma 2, `lem:prefix-coverage`), and the combinatorial
collection-pruning theorem and MPC protocol (Lemma 3, `lemma:fraction-of-a-collection`) from
Section 2.1 of *Massively Parallel Maximum Coverage Revisited* (`arXiv:2411.11277`).

## Main definitions

- `prefixUnion`, `strictPrefixUnion`, `marginalCover`: Prefix unions `S_0 ∪ ... ∪ S_j` and
  marginal coverages `φ_j = |S_j \ ⋃_{l < j} S_l|`.
- `topKIndices`, `bottomKIndices`: Exact selection of the `k` largest (or smallest) indices
  according to an arbitrary key function on `Fin r`.
- `liftDetRound`, `prefixUnionSteps`, `prefixCoverageProtocol`: Constructive Ladner–Fischer
  parallel prefix MPC protocol (`alg:prefix-coverage`, `main.tex:229-253`).
- `pruneCollectionProtocol`: `O(log r)`-round MPC protocol implementing Lemma 3
  (`lemma:fraction-of-a-collection`, `main.tex:271-286`).

## Main results

- `lem_prefix_coverage`: Algorithm 1 computes `φ_0, ..., φ_{k-1}` in at most
  `2 * Nat.log 2 k + 1` rounds under strict symmetric bandwidth `max n (Nat.clog 2 (n + 1) + 1)`
  bits (`main.tex:257-267`).
- `lemma_fraction_of_a_collection_combinatorial`: Any `r = (1 + γ) k` sets covering `L` elements
  contain `k` sets covering at least `(k / r) L ≥ (1 - γ) L` elements (`main.tex:271-286`).
- `lemma_fraction_of_a_collection_mpc`: Constructive `O(log r)`-round MPC protocol finding those
  `k` sets under strict symmetric bandwidth (`main.tex:271-286`).
- `optCoverage_mul_le`, `optCoverage_ge_div_mul_active`: Monotone subadditivity corollaries for
  `optCoverage` used in randomized rounding and subsampling.
-/

public section

namespace Papers.arxiv_2411_11277

open scoped BigOperators
open Cslib.Probability.PMF

/-! ### Prefix Unions and Marginal Coverages -/

/-- The prefix union `S_0 ∪ ... ∪ S_j` of the first `j + 1` sets. -/
@[expose] def prefixUnion {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) : Finset (Fin n) :=
  (Finset.univ.filter (fun l : Fin k ↦ l ≤ j)).biUnion S

/-- The strict prefix union `⋃_{l < j} S_l`. -/
@[expose] def strictPrefixUnion {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    Finset (Fin n) :=
  (Finset.univ.filter (fun l : Fin k ↦ l < j)).biUnion S

/-- The marginal coverage `φ_j = |S_j \ ⋃_{l < j} S_l|` (`main.tex:277-282`). -/
@[expose] def marginalCover {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) : ℕ :=
  (S j \ strictPrefixUnion S j).card

/-- `prefixUnion S j` equals `strictPrefixUnion S j ∪ S j`. -/
theorem prefixUnion_eq_strictPrefixUnion_union {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    prefixUnion S j = strictPrefixUnion S j ∪ S j := by
  ext x
  simp only [prefixUnion, strictPrefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_union]
  constructor
  · rintro ⟨l, hlj, hxl⟩
    rcases lt_or_eq_of_le hlj with hlt | rfl
    · exact Or.inl ⟨l, hlt, hxl⟩
    · exact Or.inr hxl
  · rintro (⟨l, hlt, hxl⟩ | hxj)
    · exact ⟨l, le_of_lt hlt, hxl⟩
    · exact ⟨j, le_rfl, hxj⟩

/-- `strictPrefixUnion S j` is a subset of `prefixUnion S j`. -/
theorem strictPrefixUnion_subset_prefixUnion {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    strictPrefixUnion S j ⊆ prefixUnion S j := by
  rw [prefixUnion_eq_strictPrefixUnion_union]
  exact Finset.subset_union_left

/-- `marginalCover S j` equals `|prefixUnion S j| - |strictPrefixUnion S j|`. -/
theorem marginalCover_eq_sub {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    marginalCover S j = (prefixUnion S j).card - (strictPrefixUnion S j).card := by
  have hsub := strictPrefixUnion_subset_prefixUnion S j
  have hdiff : prefixUnion S j \ strictPrefixUnion S j = S j \ strictPrefixUnion S j := by
    rw [prefixUnion_eq_strictPrefixUnion_union]
    ext x
    simp
  rw [marginalCover, ← hdiff, Finset.card_sdiff_of_subset hsub]

/-- At index `0`, `strictPrefixUnion S 0 = ∅` and `marginalCover S 0 = |S 0|`. -/
theorem marginalCover_zero {n k : ℕ} (S : Fin k → Finset (Fin n)) (hk : 0 < k) :
    marginalCover S ⟨0, hk⟩ = (S ⟨0, hk⟩).card := by
  have hempty : strictPrefixUnion S ⟨0, hk⟩ = ∅ := by
    ext x
    simp [strictPrefixUnion, Fin.lt_def]
  simp [marginalCover, hempty]

/-- At index `j + 1`, `strictPrefixUnion S (j + 1) = prefixUnion S j`. -/
theorem strictPrefixUnion_succ {n k : ℕ} (S : Fin k → Finset (Fin n)) {j : ℕ} (hj : j + 1 < k) :
    strictPrefixUnion S ⟨j + 1, hj⟩ = prefixUnion S ⟨j, by omega⟩ := by
  ext x
  simp only [strictPrefixUnion, prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.lt_def, Fin.le_def]
  constructor
  · rintro ⟨l, hl, hx⟩; exact ⟨l, by omega, hx⟩
  · rintro ⟨l, hl, hx⟩; exact ⟨l, by omega, hx⟩

/-- At index `j + 1`, `marginalCover S (j + 1) = |prefixUnion S (j + 1)| - |prefixUnion S j|`. -/
theorem marginalCover_succ {n k : ℕ} (S : Fin k → Finset (Fin n)) {j : ℕ} (hj : j + 1 < k) :
    marginalCover S ⟨j + 1, hj⟩ =
      (prefixUnion S ⟨j + 1, hj⟩).card - (prefixUnion S ⟨j, by omega⟩).card := by
  rw [marginalCover_eq_sub, strictPrefixUnion_succ]

/-- The marginal sets `S_j \ ⋃_{l < j} S_l` are pairwise disjoint across `j : Fin k`. -/
theorem pairwiseDisjoint_marginalSet {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint (fun j ↦ S j \ strictPrefixUnion S j) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (S j₁ \ strictPrefixUnion S j₁) (S j₂ \ strictPrefixUnion S j₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Finset.mem_sdiff] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hx₂.2 (Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hx₁.1⟩)
  · exact hx₁.2 (Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hx₂.1⟩)

/-- The disjoint union of all marginal sets `S_j \ ⋃_{l < j} S_l` equals `covered S univ`. -/
theorem biUnion_marginalSet_univ {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    Finset.univ.biUnion (fun j : Fin k ↦ S j \ strictPrefixUnion S j) = covered S Finset.univ := by
  ext x
  simp only [mem_covered_iff, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨j, hxj, _⟩
    exact ⟨j, hxj⟩
  · rintro ⟨j₀, hxj₀⟩
    let P : ℕ → Prop := fun m ↦ ∃ hm : m < k, x ∈ S ⟨m, hm⟩
    have hex : ∃ m, P m := ⟨j₀.val, j₀.isLt, hxj₀⟩
    classical
    let m₀ := Nat.find hex
    obtain ⟨hm₀, hxm₀⟩ := Nat.find_spec hex
    refine ⟨⟨m₀, hm₀⟩, hxm₀, ?_⟩
    simp only [strictPrefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists, not_and]
    intro l hlt hxl
    exact Nat.find_min hex hlt ⟨l.isLt, hxl⟩

/-- Sum of marginal coverages equals total coverage: `∑ j, φ_j = |⋃ j, S_j|` (`main.tex:283`). -/
theorem sum_marginalCover {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    ∑ j : Fin k, marginalCover S j = coverage S Finset.univ := by
  unfold marginalCover
  rw [coverage_eq_card_covered]
  rw [← biUnion_marginalSet_univ S]
  rw [Finset.card_biUnion]
  intro j₁ _ j₂ _ hne
  exact pairwiseDisjoint_marginalSet S (Set.mem_univ j₁) (Set.mem_univ j₂) hne

/-- For any subcollection `A`, `∑ j ∈ A, φ_j ≤ coverage S A` (`main.tex:283`). -/
theorem sum_marginalCover_le_coverage {n k : ℕ} (S : Fin k → Finset (Fin n))
    (A : Finset (Fin k)) :
    ∑ j ∈ A, marginalCover S j ≤ coverage S A := by
  unfold marginalCover
  rw [coverage_eq_card_covered, covered_eq_biUnion]
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card ?_
    intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    obtain ⟨j, hjA, hxj⟩ := hx
    exact ⟨j, hjA, (Finset.mem_sdiff.mp hxj).1⟩
  · intro j₁ _ j₂ _ hne
    exact pairwiseDisjoint_marginalSet S (Set.mem_univ j₁) (Set.mem_univ j₂) hne

/-! ### Top-`k` and Bottom-`k` Index Selection -/

/-- Select the `k` indices in `Fin r` with the largest values of `score` (breaking ties by
index order). -/
@[expose] def topKIndices {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ) :
    Finset (Fin r) :=
  (((List.finRange r).mergeSort (fun a b ↦ decide (score b ≤ score a))).take k).toFinset

/-- Select the `k` indices in `Fin r` with the smallest values of `score`. -/
@[expose] def bottomKIndices {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ) :
    Finset (Fin r) :=
  (((List.finRange r).mergeSort (fun a b ↦ decide (score a ≤ score b))).take k).toFinset

private theorem nodup_mergeSort_finRange {r : ℕ} (le : Fin r → Fin r → Bool) :
    ((List.finRange r).mergeSort le).Nodup :=
  (List.mergeSort_perm (List.finRange r) le).nodup_iff.mpr (List.nodup_finRange r)

private theorem mem_mergeSort_finRange {r : ℕ} (le : Fin r → Fin r → Bool) (x : Fin r) :
    x ∈ (List.finRange r).mergeSort le :=
  (List.mergeSort_perm (List.finRange r) le).mem_iff.mpr (List.mem_finRange x)

/-- `topKIndices score k` has cardinality `min k r` (hence `k` when `k ≤ r`). -/
theorem card_topKIndices {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ) :
    (topKIndices score k).card = min k r := by
  unfold topKIndices
  let le : Fin r → Fin r → Bool := fun a b ↦ decide (score b ≤ score a)
  have hnodup : (((List.finRange r).mergeSort le).take k).Nodup :=
    (nodup_mergeSort_finRange le).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, List.length_mergeSort,
    List.length_finRange]

/-- `bottomKIndices score k` has cardinality `min k r`. -/
theorem card_bottomKIndices {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ) :
    (bottomKIndices score k).card = min k r := by
  unfold bottomKIndices
  let le : Fin r → Fin r → Bool := fun a b ↦ decide (score a ≤ score b)
  have hnodup : (((List.finRange r).mergeSort le).take k).Nodup :=
    (nodup_mergeSort_finRange le).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, List.length_mergeSort,
    List.length_finRange]

private theorem pairwise_take_drop_rel {β : Type*} {R : β → β → Prop} {l : List β}
    (hpw : l.Pairwise R) (k : ℕ) {a b : β} (ha : a ∈ l.take k) (hb : b ∈ l.drop k) :
    R a b := by
  have hsplit : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
  rw [hsplit, List.pairwise_append] at hpw
  exact hpw.2.2 a ha b hb

/-- Every index in `topKIndices score k` has score at least every index outside it. -/
theorem topKIndices_ge_outside {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ)
    {a b : Fin r} (ha : a ∈ topKIndices score k) (hb : b ∉ topKIndices score k) :
    score b ≤ score a := by
  let le : Fin r → Fin r → Bool := fun x y ↦ decide (score y ≤ score x)
  let l := (List.finRange r).mergeSort le
  have hpw : l.Pairwise (fun x y ↦ le x y = true) := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simp only [le, decide_eq_true_eq] at hxy hyz ⊢
      exact le_trans hyz hxy
    · intro x y
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (score y) (score x)
  have ha' : a ∈ l.take k := List.mem_toFinset.mp ha
  have hb_in : b ∈ l := mem_mergeSort_finRange le b
  have hb_not : b ∉ l.take k := fun h ↦ hb (List.mem_toFinset.mpr h)
  have hb' : b ∈ l.drop k := by
    have hmem : b ∈ l.take k ++ l.drop k := by rwa [List.take_append_drop]
    exact (List.mem_append.mp hmem).resolve_left hb_not
  have hrel := pairwise_take_drop_rel hpw k ha' hb'
  simpa [le] using hrel

/-- Every index in `bottomKIndices score k` has score at most every index outside it. -/
theorem bottomKIndices_le_outside {r : ℕ} {α : Type*} [LinearOrder α] (score : Fin r → α) (k : ℕ)
    {a b : Fin r} (ha : a ∈ bottomKIndices score k) (hb : b ∉ bottomKIndices score k) :
    score a ≤ score b := by
  let le : Fin r → Fin r → Bool := fun x y ↦ decide (score x ≤ score y)
  let l := (List.finRange r).mergeSort le
  have hpw : l.Pairwise (fun x y ↦ le x y = true) := by
    apply List.pairwise_mergeSort
    · intro x y z hxy hyz
      simp only [le, decide_eq_true_eq] at hxy hyz ⊢
      exact le_trans hxy hyz
    · intro x y
      simp only [le, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (score x) (score y)
  have ha' : a ∈ l.take k := List.mem_toFinset.mp ha
  have hb_in : b ∈ l := mem_mergeSort_finRange le b
  have hb_not : b ∉ l.take k := fun h ↦ hb (List.mem_toFinset.mpr h)
  have hb' : b ∈ l.drop k := by
    have hmem : b ∈ l.take k ++ l.drop k := by rwa [List.take_append_drop]
    exact (List.mem_append.mp hmem).resolve_left hb_not
  have hrel := pairwise_take_drop_rel hpw k ha' hb'
  simpa [le] using hrel

/-- The `k` largest entries among `r` nonnegative values have sum at least `(k / r)` of the
total sum (`k * ∑ j, score j ≤ r * ∑ j ∈ topKIndices score k, score j`). -/
theorem mul_sum_le_card_mul_sum_topKIndices {r : ℕ} (score : Fin r → ℕ) {k : ℕ} (hk : k ≤ r) :
    k * ∑ j : Fin r, score j ≤ r * ∑ j ∈ topKIndices score k, score j := by
  let A := topKIndices score k
  let B := Finset.univ \ A
  have hAcard : A.card = k := by rw [card_topKIndices, Nat.min_eq_left hk]
  have hBcard : B.card = r - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hAcard]
  have hsplit : ∑ j : Fin r, score j = ∑ j ∈ A, score j + ∑ j ∈ B, score j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have hunion : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
    rw [hunion]
  have hcross : A.card * ∑ b ∈ B, score b ≤ B.card * ∑ a ∈ A, score a := by
    calc
      A.card * ∑ b ∈ B, score b
          = ∑ _a ∈ A, ∑ b ∈ B, score b := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ a ∈ A, ∑ b ∈ B, score b := rfl
      _ ≤ ∑ a ∈ A, ∑ _b ∈ B, score a := by
            refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦ ?_
            exact topKIndices_ge_outside score k ha (Finset.mem_sdiff.mp hb).2
      _ = ∑ a ∈ A, B.card * score a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
      _ = B.card * ∑ a ∈ A, score a := (Finset.mul_sum A score B.card).symm
  rw [hAcard, hBcard] at hcross
  rw [hsplit, Nat.mul_add]
  have hr : r = k + (r - k) := by omega
  calc
    k * ∑ j ∈ A, score j + k * ∑ j ∈ B, score j
        ≤ k * ∑ j ∈ A, score j + (r - k) * ∑ j ∈ A, score j := Nat.add_le_add_left hcross _
    _ = (k + (r - k)) * ∑ j ∈ A, score j := (Nat.add_mul ..).symm
    _ = r * ∑ j ∈ A, score j := by rw [← hr]

/-! ### Combinatorial Lemma 3 (`lemma:fraction-of-a-collection`) and Corollaries -/

/-- Combinatorial core of Lemma 3 (`lemma:fraction-of-a-collection`, `main.tex:271-286`):
given `r` sets whose union has `L` elements and any `k ≤ r`, keeping the `k` sets with the
largest marginal coverages covers at least `(k / r) * L` elements. -/
theorem coverage_topKIndices_marginalCover {n r : ℕ} (S : Fin r → Finset (Fin n)) {k : ℕ}
    (hk : k ≤ r) :
    (topKIndices (marginalCover S) k).card = k ∧
    k * coverage S Finset.univ ≤ r * coverage S (topKIndices (marginalCover S) k) := by
  refine ⟨by rw [card_topKIndices, Nat.min_eq_left hk], ?_⟩
  rw [← sum_marginalCover S]
  calc
    k * ∑ j : Fin r, marginalCover S j
        ≤ r * ∑ j ∈ topKIndices (marginalCover S) k, marginalCover S j :=
          mul_sum_le_card_mul_sum_topKIndices (marginalCover S) hk
    _ ≤ r * coverage S (topKIndices (marginalCover S) k) :=
          Nat.mul_le_mul_left r (sum_marginalCover_le_coverage S _)

/-- Lemma 3 (`lemma:fraction-of-a-collection`, `main.tex:271-273`, combinatorial statement):
if `r ≤ (1 + γ) k` sets cover `L` elements (`γ ≥ 0`), then there exist `k` sets among them
whose union contains at least `(1 - γ) L` elements. -/
theorem lemma_fraction_of_a_collection_combinatorial {n r k : ℕ}
    (S : Fin r → Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hk : k ≤ r) (hr : (r : ℝ) ≤ (1 + γ) * (k : ℝ)) :
    let A := topKIndices (marginalCover S) k
    A.card = k ∧
    (1 - γ) * (coverage S Finset.univ : ℝ) ≤ (coverage S A : ℝ) := by
  intro A
  obtain ⟨hcard, hmul⟩ := coverage_topKIndices_marginalCover S hk
  refine ⟨hcard, ?_⟩
  by_cases hr0 : r = 0
  · subst hr0
    simp [coverage_eq_card_covered, covered_eq_biUnion]
  · have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
    have hmulR : (k : ℝ) * (coverage S Finset.univ : ℝ) ≤ (r : ℝ) * (coverage S A : ℝ) := by
      exact_mod_cast hmul
    have h1 : (1 - γ) * (r : ℝ) ≤ (k : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have h1g : (1 - γ) * (1 + γ) ≤ 1 := by nlinarith
      by_cases h1le : 0 ≤ 1 - γ
      · calc
          (1 - γ) * (r : ℝ) ≤ (1 - γ) * ((1 + γ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hr h1le
          _ = ((1 - γ) * (1 + γ)) * (k : ℝ) := by ring
          _ ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right h1g hk_nn
          _ = (k : ℝ) := one_mul _
      · have hneg : (1 - γ) * (r : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1le) hrpos.le
        exact hneg.trans hk_nn
    have hcov_nn : (0 : ℝ) ≤ (coverage S Finset.univ : ℝ) := Nat.cast_nonneg _
    have hstep :
        (r : ℝ) * ((1 - γ) * (coverage S Finset.univ : ℝ)) ≤ (r : ℝ) * (coverage S A : ℝ) := by
      calc
        (r : ℝ) * ((1 - γ) * (coverage S Finset.univ : ℝ))
            = ((1 - γ) * (r : ℝ)) * (coverage S Finset.univ : ℝ) := by ring
        _ ≤ (k : ℝ) * (coverage S Finset.univ : ℝ) := mul_le_mul_of_nonneg_right h1 hcov_nn
        _ ≤ (r : ℝ) * (coverage S A : ℝ) := hmulR
    exact le_of_mul_le_mul_left hstep hrpos

/-- Monotone subadditivity of `optCoverage`: for any `k ≤ r`,
`k * optCoverage S r ≤ r * optCoverage S k`. -/
theorem optCoverage_mul_le {n m : ℕ} (S : Fin m → Finset (Fin n)) {k r : ℕ} (hkr : k ≤ r) :
    k * optCoverage S r ≤ r * optCoverage S k := by
  obtain ⟨I, hIcard, hIcov⟩ := exists_optCoverage S r
  by_cases hIk : I.card ≤ k
  · rw [← hIcov]
    have hle : coverage S I ≤ optCoverage S k := coverage_le_optCoverage S hIk
    calc
      k * coverage S I ≤ r * coverage S I := Nat.mul_le_mul_right _ hkr
      _ ≤ r * optCoverage S k := Nat.mul_le_mul_left _ hle
  · have hkle : k ≤ I.card := by omega
    let e := I.orderEmbOfFin rfl
    let T : Fin I.card → Finset (Fin n) := fun j ↦ S (e j)
    have hTuniv : coverage T Finset.univ = coverage S I := by
      rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
        covered_eq_biUnion]
      unfold T
      congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hxj⟩
        exact ⟨e j, Finset.orderEmbOfFin_mem I rfl j, hxj⟩
      · rintro ⟨u, huI, hxu⟩
        have hmem : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact huI
        obtain ⟨j, rfl⟩ := hmem
        exact ⟨j, hxu⟩
    obtain ⟨hAcard, hAmul⟩ := coverage_topKIndices_marginalCover T hkle
    let A := topKIndices (marginalCover T) k
    let J : Finset (Fin m) := A.image e
    have hJcard : J.card ≤ k := by
      exact (Finset.card_image_le).trans (by rw [hAcard])
    have hJcov : coverage T A = coverage S J := by
      rw [coverage_eq_card_covered, coverage_eq_card_covered, covered_eq_biUnion,
        covered_eq_biUnion]
      unfold T J
      congr 1
      ext x
      simp [Finset.mem_biUnion]
    have hJle : coverage S J ≤ optCoverage S k := coverage_le_optCoverage S hJcard
    calc
      k * optCoverage S r = k * coverage T Finset.univ := by rw [hTuniv, hIcov]
      _ ≤ I.card * coverage T A := hAmul
      _ = I.card * coverage S J := by rw [hJcov]
      _ ≤ r * optCoverage S k := Nat.mul_le_mul hIcard hJle

/-- When `k ≤ m`, `OPT_k ≥ (k / m) * |activeUniverse S|` (`main.tex:294`). -/
theorem optCoverage_ge_div_mul_active {n m : ℕ} (S : Fin m → Finset (Fin n)) {k : ℕ}
    (hk : k ≤ m) :
    k * (activeUniverse S).card ≤ m * optCoverage S k := by
  obtain ⟨hcard, hmul⟩ := coverage_topKIndices_marginalCover S hk
  have hle : coverage S (topKIndices (marginalCover S) k) ≤ optCoverage S k :=
    coverage_le_optCoverage S (by rw [hcard])
  have hact : (activeUniverse S).card = coverage S Finset.univ := rfl
  rw [hact]
  exact hmul.trans (Nat.mul_le_mul_left m hle)

/-! ### Lifting MPC Rounds to Subsets of Machines -/

/-- Lift an MPC round on `m` machines along an injective embedding `emb : Fin m ↪ Fin k`
into `k` machines; machines outside `Set.range emb` remain idle and send `[]`. -/
noncomputable def liftDetRound {m k : ℕ} (emb : Fin m ↪ Fin k)
    (send : (u : Fin m) → List Bool → Fin m → List Bool)
    (update : (v : Fin m) → List Bool → (Fin m → List Bool) → List Bool) : MPCRound k :=
  MPCRound.det
    (fun u mem v ↦
      if hu : ∃ a : Fin m, emb a = u then
        if hv : ∃ b : Fin m, emb b = v then
          send (Classical.choose hu) mem (Classical.choose hv)
        else []
      else [])
    (fun v mem inbox ↦
      if hv : ∃ b : Fin m, emb b = v then
        update (Classical.choose hv) mem (fun a ↦ inbox (emb a))
      else mem)

private theorem liftDetRound_send {m k : ℕ} (emb : Fin m ↪ Fin k)
    (send : (u : Fin m) → List Bool → Fin m → List Bool)
    (update : (v : Fin m) → List Bool → (Fin m → List Bool) → List Bool)
    (u : Fin k) (mem : List Bool) (c : (liftDetRound emb send update).Coin u) (v : Fin k) :
    (liftDetRound emb send update).send u mem c v =
      if hu : ∃ a : Fin m, emb a = u then
        if hv : ∃ b : Fin m, emb b = v then
          send (Classical.choose hu) mem (Classical.choose hv)
        else []
      else [] :=
  MPCRound.det_send_eq rfl u mem c v

private theorem liftDetRound_nextMem {m k : ℕ} (emb : Fin m ↪ Fin k)
    (send : (u : Fin m) → List Bool → Fin m → List Bool)
    (update : (v : Fin m) → List Bool → (Fin m → List Bool) → List Bool)
    (mem : Fin k → List Bool) (c : (u : Fin k) → (liftDetRound emb send update).Coin u) :
    (liftDetRound emb send update).nextMem mem c =
      fun v ↦
        if hv : ∃ b : Fin m, emb b = v then
          update (Classical.choose hv) (mem v) (fun a ↦
            if hu : ∃ a' : Fin m, emb a' = emb a then
              if hv' : ∃ b : Fin m, emb b = v then
                send (Classical.choose hu) (mem (emb a)) (Classical.choose hv')
              else []
            else [])
        else mem v :=
  MPCRound.det_nextMem_eq rfl mem c

/-- Lift a deterministic round (already given via `MPCRound.det`) and characterize its
single-step transition cleanly. -/
theorem liftDetRound_step {m k : ℕ} (emb : Fin m ↪ Fin k)
    (send : (u : Fin m) → List Bool → Fin m → List Bool)
    (update : (v : Fin m) → List Bool → (Fin m → List Bool) → List Bool)
    (mem : Fin k → List Bool) :
    (liftDetRound emb send update).step mem =
      PMF.pure (fun v ↦
        if hv : ∃ b : Fin m, emb b = v then
          update (Classical.choose hv) (mem v)
            (fun a ↦ send a (mem (emb a)) (Classical.choose hv))
        else mem v) := by
  unfold liftDetRound
  rw [MPCRound.step_det]
  congr 1
  funext v
  by_cases hv : ∃ b : Fin m, emb b = v
  · simp only [hv, ↓reduceDIte]
    congr 1
    funext a
    have ha : ∃ a' : Fin m, emb a' = emb a := ⟨a, rfl⟩
    simp only [ha, ↓reduceDIte]
    have hca : Classical.choose ha = a := emb.injective (Classical.choose_spec ha)
    rw [hca]
  · simp only [hv, ↓reduceDIte]

/-- Strict bandwidth preservation for a single `liftDetRound`. -/
theorem liftDetRound_withinStrictBandwidth {m k B : ℕ} (emb : Fin m ↪ Fin k)
    (send : (u : Fin m) → List Bool → Fin m → List Bool)
    (update : (v : Fin m) → List Bool → (Fin m → List Bool) → List Bool)
    (mem : Fin k → List Bool)
    (hmem_len : ∀ v : Fin k, (mem v).length ≤ B)
    (hsub : WithinStrictBandwidth B [MPCRound.det send update] (fun a ↦ mem (emb a))) :
    WithinStrictBandwidth B [liftDetRound emb send update] mem := by
  have hunit : ∀ a : Fin m, (() : (MPCRound.det send update).Coin a) ∈
      ((MPCRound.det send update).coinDist a).support := fun _ ↦ by
    change () ∈ (PMF.pure ()).support
    rw [PMF.support_pure]
    exact Set.mem_singleton ()
  obtain ⟨hsent, hrecv, hnext⟩ := hsub.2 (fun _ ↦ ()) hunit
  refine ⟨hmem_len, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
  · intro u
    by_cases hu : ∃ a : Fin m, emb a = u
    · let a := Classical.choose hu
      have hau : emb a = u := Classical.choose_spec hu
      have hsum : ∑ v : Fin k, ((liftDetRound emb send update).send u (mem u) (c u) v).length =
          ∑ b : Fin m, (send a (mem (emb a)) b).length := by
        calc
          ∑ v : Fin k, ((liftDetRound emb send update).send u (mem u) (c u) v).length
              = ∑ v ∈ Finset.univ.image emb,
                  ((liftDetRound emb send update).send u (mem u) (c u) v).length := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
                have hnot : ¬ ∃ b : Fin m, emb b = v := by
                  rintro ⟨b, rfl⟩
                  exact hv (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩)
                simp [liftDetRound_send, hu, hnot]
          _ = ∑ b : Fin m,
                ((liftDetRound emb send update).send u (mem u) (c u) (emb b)).length := by
                rw [Finset.sum_image (fun x _ y _ hxy ↦ emb.injective hxy)]
          _ = ∑ b : Fin m, (send a (mem (emb a)) b).length := by
                refine Finset.sum_congr rfl fun b _ ↦ ?_
                have hb : ∃ b' : Fin m, emb b' = emb b := ⟨b, rfl⟩
                have hcb : Classical.choose hb = b := emb.injective (Classical.choose_spec hb)
                simp only [liftDetRound_send, hu, hb, ↓reduceDIte, hcb, hau]
                rfl
      rw [hsum]
      exact hsent a
    · have hzero : ∀ v : Fin k,
          ((liftDetRound emb send update).send u (mem u) (c u) v).length = 0 := by
        intro v
        simp [liftDetRound_send, hu]
      simp [hzero]
  · intro v
    by_cases hv : ∃ b : Fin m, emb b = v
    · let b := Classical.choose hv
      have hsum : ∑ u : Fin k, ((liftDetRound emb send update).send u (mem u) (c u) v).length =
          ∑ a : Fin m, (send a (mem (emb a)) b).length := by
        calc
          ∑ u : Fin k, ((liftDetRound emb send update).send u (mem u) (c u) v).length
              = ∑ u ∈ Finset.univ.image emb,
                  ((liftDetRound emb send update).send u (mem u) (c u) v).length := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
                have hnot : ¬ ∃ a : Fin m, emb a = u := by
                  rintro ⟨a, rfl⟩
                  exact hu (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
                simp [liftDetRound_send, hnot]
          _ = ∑ a : Fin m,
                ((liftDetRound emb send update).send (emb a)
                  (mem (emb a)) (c (emb a)) v).length := by
                rw [Finset.sum_image (fun x _ y _ hxy ↦ emb.injective hxy)]
          _ = ∑ a : Fin m, (send a (mem (emb a)) b).length := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                have ha : ∃ a' : Fin m, emb a' = emb a := ⟨a, rfl⟩
                have hca : Classical.choose ha = a := emb.injective (Classical.choose_spec ha)
                simp only [liftDetRound_send, ha, hv, ↓reduceDIte, hca]
                rfl
      rw [hsum]
      exact hrecv b
    · have hzero : ∀ u : Fin k,
          ((liftDetRound emb send update).send u (mem u) (c u) v).length = 0 := by
        intro u
        simp [liftDetRound_send, hv]
      simp [hzero]
  · intro v
    by_cases hv : ∃ b : Fin m, emb b = v
    · let b := Classical.choose hv
      have hbv : emb b = v := Classical.choose_spec hv
      have hupd : (liftDetRound emb send update).nextMem mem c v =
          update b (mem (emb b)) (fun a ↦ send a (mem (emb a)) b) := by
        rw [liftDetRound_nextMem]; simp only [hv, ↓reduceDIte, hbv]
        congr 1
        funext a
        have ha : ∃ a' : Fin m, emb a' = emb a := ⟨a, rfl⟩
        have hca : Classical.choose ha = a := emb.injective (Classical.choose_spec ha)
        simp only [ha, ↓reduceDIte, hca]
        rfl
      rw [hupd]
      exact hnext b
    · have hupd : (liftDetRound emb send update).nextMem mem c v = mem v := by
        rw [liftDetRound_nextMem]; simp [hv]
      rw [hupd]
      exact hmem_len v

/-! ### Algorithm 1 (`alg:prefix-coverage`) and Lemma 2 (`lem:prefix-coverage`) -/

/-- Embedding of `Fin (k / 2)` onto the odd machine indices `2 * j + 1` in `Fin k`. -/
@[expose] def oddEmb (k : ℕ) : Fin (k / 2) ↪ Fin k where
  toFun j := ⟨2 * j.val + 1, by omega⟩
  inj' a b h := Fin.ext (by simp only [Fin.mk.injEq] at h; omega)

/-- Coordinate value of `oddEmb k j`. -/
@[simp] theorem oddEmb_val (k : ℕ) (j : Fin (k / 2)) : (oddEmb k j).val = 2 * j.val + 1 := rfl

/-- Up-sweep round of Algorithm 1: even machine `2*j` sends its set to odd machine `2*j + 1`,
which replaces its set by `S_{2j} ∪ S_{2j+1}` (`main.tex:241`). -/
noncomputable def prefixUpSweepRound (k n : ℕ) : MPCRound k :=
  MPCRound.det
    (fun u mem v ↦
      if u.val % 2 = 0 ∧ v.val = u.val + 1 then mem else [])
    (fun v mem inbox ↦
      if h : v.val % 2 = 1 then
        encodeFinset (decodeFinset n (inbox ⟨v.val - 1, by omega⟩) ∪ decodeFinset n mem)
      else
        mem)

private theorem prefixUpSweepRound_send (k n : ℕ) (u : Fin k) (mem : List Bool)
    (c : (prefixUpSweepRound k n).Coin u) (v : Fin k) :
    (prefixUpSweepRound k n).send u mem c v =
      if u.val % 2 = 0 ∧ v.val = u.val + 1 then mem else [] :=
  MPCRound.det_send_eq rfl u mem c v

/-- Down-sweep round of Algorithm 1: odd machine `2*j - 1` sends its prefix union to even
machine `2*j` (`j ≥ 1`), which computes `P_{2j} = P_{2j-1} ∪ S_{2j}` (`main.tex:244-246`). -/
noncomputable def prefixDownSweepRound (k n : ℕ) : MPCRound k :=
  MPCRound.det
    (fun u mem v ↦
      if u.val % 2 = 1 ∧ v.val = u.val + 1 then mem else [])
    (fun v mem inbox ↦
      if h : v.val % 2 = 0 ∧ 0 < v.val then
        encodeFinset (decodeFinset n (inbox ⟨v.val - 1, by omega⟩) ∪ decodeFinset n mem)
      else
        mem)

private theorem prefixDownSweepRound_send (k n : ℕ) (u : Fin k) (mem : List Bool)
    (c : (prefixDownSweepRound k n).Coin u) (v : Fin k) :
    (prefixDownSweepRound k n).send u mem c v =
      if u.val % 2 = 1 ∧ v.val = u.val + 1 then mem else [] :=
  MPCRound.det_send_eq rfl u mem c v

/-- Recursive Ladner–Fischer parallel prefix union step sequence (`main.tex:235-251`).
We track the deterministic step list as pairs `(send, update)` so lifting across recursive
levels is completely clean and preserves determinism. -/
noncomputable def prefixUnionDetSteps (n : ℕ) : (k : ℕ) →
    List (((u : Fin k) → List Bool → Fin k → List Bool) ×
          ((v : Fin k) → List Bool → (Fin k → List Bool) → List Bool))
  | 0 => []
  | 1 => []
  | k + 2 =>
    let m := k + 2
    let up :=
      (fun (u : Fin m) (mem : List Bool) (v : Fin m) ↦
        if u.val % 2 = 0 ∧ v.val = u.val + 1 then mem else [],
       fun (v : Fin m) (mem : List Bool) (inbox : Fin m → List Bool) ↦
        if _ : v.val % 2 = 1 then
          encodeFinset (decodeFinset n (inbox ⟨v.val - 1, by omega⟩) ∪ decodeFinset n mem)
        else mem)
    let emb := oddEmb m
    let recSteps := (prefixUnionDetSteps n (m / 2)).map fun ⟨s, u⟩ ↦
      (fun (x : Fin m) (mem : List Bool) (y : Fin m) ↦
        if hx : ∃ a : Fin (m / 2), emb a = x then
          if hy : ∃ b : Fin (m / 2), emb b = y then
            s (Classical.choose hx) mem (Classical.choose hy)
          else []
        else [],
       fun (y : Fin m) (mem : List Bool) (inbox : Fin m → List Bool) ↦
        if hy : ∃ b : Fin (m / 2), emb b = y then
          u (Classical.choose hy) mem (fun a ↦ inbox (emb a))
        else mem)
    let down :=
      (fun (u : Fin m) (mem : List Bool) (v : Fin m) ↦
        if u.val % 2 = 1 ∧ v.val = u.val + 1 then mem else [],
       fun (v : Fin m) (mem : List Bool) (inbox : Fin m → List Bool) ↦
        if _ : v.val % 2 = 0 ∧ 0 < v.val then
          encodeFinset (decodeFinset n (inbox ⟨v.val - 1, by omega⟩) ∪ decodeFinset n mem)
        else mem)
    [up] ++ recSteps ++ [down]
termination_by k => k
decreasing_by omega

/-- Convert deterministic `(send, update)` pairs into `MPCRound`s. -/
noncomputable def toMPCRounds {k : ℕ}
    (ds : List (((u : Fin k) → List Bool → Fin k → List Bool) ×
                ((v : Fin k) → List Bool → (Fin k → List Bool) → List Bool))) :
    List (MPCRound k) :=
  ds.map fun ⟨s, u⟩ ↦ MPCRound.det s u

/-- Round-count bound for Ladner–Fischer parallel prefix union: `≤ 2 * Nat.log 2 k`. -/
theorem length_prefixUnionDetSteps_le (n k : ℕ) :
    (prefixUnionDetSteps n k).length ≤ 2 * Nat.log 2 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [prefixUnionDetSteps]
    | 1 => simp [prefixUnionDetSteps]
    | k + 2 =>
      have hm_lt : (k + 2) / 2 < k + 2 := by omega
      have hrec := ih ((k + 2) / 2) hm_lt
      have hlog : Nat.log 2 (k + 2) = Nat.log 2 ((k + 2) / 2) + 1 := by
        rw [Nat.log_eq_iff (Or.inl (Nat.succ_ne_zero _))]
        refine ⟨?_, ?_⟩
        · have hpos : 0 < (k + 2) / 2 := by omega
          have h1 := Nat.pow_log_le_self 2 (ne_of_gt hpos)
          rw [pow_succ]
          omega
        · have h2 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((k + 2) / 2)
          rw [pow_succ, pow_succ]
          rw [pow_succ] at h2
          omega
      simp only [prefixUnionDetSteps, List.length_append, List.length_cons, List.length_nil,
        List.length_map]
      omega

/-- Lifting a list of deterministic rounds along an embedding `emb : Fin m ↪ Fin k`
runs the sub-protocol on `Set.range emb` while keeping all other machines unchanged,
preserving strict symmetric bandwidth `B`. -/
private theorem liftDetSteps_spec {m k B : ℕ} (emb : Fin m ↪ Fin k)
    (ds : List (((u : Fin m) → List Bool → Fin m → List Bool) ×
                ((v : Fin m) → List Bool → (Fin m → List Bool) → List Bool)))
    (mem₀ : Fin k → List Bool) (subOut : Fin m → List Bool)
    (hmem_len : ∀ v : Fin k, (mem₀ v).length ≤ B)
    (hsub_run : runSteps (toMPCRounds ds) (fun a ↦ mem₀ (emb a)) = PMF.pure subOut)
    (hsub_bw : WithinStrictBandwidth B (toMPCRounds ds) (fun a ↦ mem₀ (emb a))) :
    let lifted : List (MPCRound k) := ds.map fun ⟨s, u⟩ ↦ liftDetRound emb s u
    let memOut : Fin k → List Bool := fun v ↦
      if hv : ∃ b : Fin m, emb b = v then subOut (Classical.choose hv) else mem₀ v
    runSteps lifted mem₀ = PMF.pure memOut ∧
    WithinStrictBandwidth B lifted mem₀ := by
  induction ds generalizing mem₀ with
  | nil =>
    simp only [toMPCRounds, List.map_nil, runSteps_nil] at hsub_run ⊢
    have hsub_eq : subOut = fun a ↦ mem₀ (emb a) := by
      have := pmf_pure_inj hsub_run
      exact this.symm
    refine ⟨?_, hmem_len⟩
    congr 1
    funext v
    by_cases hv : ∃ b : Fin m, emb b = v
    · simp only [hv, ↓reduceDIte, hsub_eq, Classical.choose_spec hv]
    · simp only [hv, ↓reduceDIte]
  | cons d ds ih =>
    rcases d with ⟨s, u⟩
    simp only [toMPCRounds, List.map_cons, runSteps_cons] at hsub_run hsub_bw
    have hstep0 : (MPCRound.det s u).step (fun a ↦ mem₀ (emb a)) =
        PMF.pure (fun b ↦ u b (mem₀ (emb b)) (fun a ↦ s a (mem₀ (emb a)) b)) :=
      MPCRound.step_det s u (fun a ↦ mem₀ (emb a))
    rw [hstep0, PMF.pure_bind] at hsub_run
    let mem₁ : Fin k → List Bool := fun v ↦
      if hv : ∃ b : Fin m, emb b = v then
        u (Classical.choose hv) (mem₀ v) (fun a ↦ s a (mem₀ (emb a)) (Classical.choose hv))
      else mem₀ v
    have hmem₁_emb : (fun a ↦ mem₁ (emb a)) =
        fun b ↦ u b (mem₀ (emb b)) (fun a ↦ s a (mem₀ (emb a)) b) := by
      funext b
      have hb : ∃ b' : Fin m, emb b' = emb b := ⟨b, rfl⟩
      have hcb : Classical.choose hb = b := emb.injective (Classical.choose_spec hb)
      simp only [mem₁, hb, ↓reduceDIte, hcb]
    have hunit : ∀ a : Fin m, (() : (MPCRound.det s u).Coin a) ∈
        ((MPCRound.det s u).coinDist a).support := fun _ ↦ by
      change () ∈ (PMF.pure ()).support
      rw [PMF.support_pure]
      exact Set.mem_singleton ()
    obtain ⟨hsent, hrecv, hrest⟩ := hsub_bw.2 (fun _ ↦ ()) hunit
    have hrest' : WithinStrictBandwidth B (toMPCRounds ds) (fun a ↦ mem₁ (emb a)) := by
      rw [hmem₁_emb]
      exact hrest
    have hstep_bw : WithinStrictBandwidth B [MPCRound.det s u] (fun a ↦ mem₀ (emb a)) := by
      refine ⟨hsub_bw.1, fun c _ ↦ ?_⟩
      have hc : c = fun _ ↦ () := funext fun _ ↦ rfl
      subst hc
      refine ⟨hsent, hrecv, ?_⟩
      intro b
      cases ds with
      | nil => exact hrest b
      | cons _ _ => exact hrest.1 b
    have hlift_one : WithinStrictBandwidth B [liftDetRound emb s u] mem₀ :=
      liftDetRound_withinStrictBandwidth emb s u mem₀ hmem_len hstep_bw
    have hmem₁_len : ∀ v : Fin k, (mem₁ v).length ≤ B := by
      have hsupp : mem₁ ∈ (runSteps [liftDetRound emb s u] mem₀).support := by
        simp [liftDetRound_step, mem₁]
      exact final_length_le_of_withinStrictBandwidth hlift_one hsupp
    have hsub_run' : runSteps (toMPCRounds ds) (fun a ↦ mem₁ (emb a)) = PMF.pure subOut := by
      rw [hmem₁_emb]
      exact hsub_run
    obtain ⟨hih_run, hih_bw⟩ := ih mem₁ hmem₁_len hsub_run' hrest'
    have hmemOut_eq :
        (fun v ↦ if hv : ∃ b : Fin m, emb b = v then subOut (Classical.choose hv) else mem₁ v) =
        (fun v ↦ if hv : ∃ b : Fin m, emb b = v then subOut (Classical.choose hv) else mem₀ v) := by
      funext v
      by_cases hv : ∃ b : Fin m, emb b = v
      · simp only [hv, ↓reduceDIte]
      · simp only [hv, ↓reduceDIte, mem₁]
    refine ⟨?_, ?_⟩
    · simp only [List.map_cons, runSteps_cons, liftDetRound_step, PMF.pure_bind]
      change runSteps (ds.map fun x ↦ liftDetRound emb x.1 x.2) mem₁ = _
      rw [hih_run, hmemOut_eq]
    · simp only [List.map_cons]
      have hcons : liftDetRound emb s u :: (ds.map fun x ↦ liftDetRound emb x.1 x.2) =
          [liftDetRound emb s u] ++ (ds.map fun x ↦ liftDetRound emb x.1 x.2) := rfl
      rw [hcons]
      refine withinStrictBandwidth_append hlift_one ?_
      intro m' hm'
      have hsupp_eq : runSteps [liftDetRound emb s u] mem₀ = PMF.pure mem₁ := by
        simp [liftDetRound_step, mem₁]
      rw [hsupp_eq, PMF.mem_support_iff, PMF.pure_apply] at hm'
      have hm'eq : m' = mem₁ := by by_contra hne; simp [hne] at hm'
      subst hm'eq
      exact hih_bw

/-- Exact correctness and strict bandwidth `n` bits for recursive Ladner–Fischer parallel
prefix union (`main.tex:235-251`). -/
theorem prefixUnionDetSteps_spec {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    runSteps (toMPCRounds (prefixUnionDetSteps n k)) (fun j ↦ encodeFinset (S j)) =
      PMF.pure (fun j ↦ encodeFinset (prefixUnion S j)) ∧
    WithinStrictBandwidth n (toMPCRounds (prefixUnionDetSteps n k))
      (fun j ↦ encodeFinset (S j)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      refine ⟨?_, ?_⟩
      · simp only [prefixUnionDetSteps, toMPCRounds, List.map_nil, runSteps_nil]
        congr 1; funext j; exact j.elim0
      · simp only [prefixUnionDetSteps, toMPCRounds, List.map_nil, withinStrictBandwidth_nil_iff]
        exact fun j ↦ j.elim0
    | 1 =>
      refine ⟨?_, ?_⟩
      · simp only [prefixUnionDetSteps, toMPCRounds, List.map_nil, runSteps_nil]
        congr 1
        funext j
        congr 1
        ext x
        have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hj
        simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx; exact ⟨⟨0, by omega⟩, le_rfl, hx⟩
        · rintro ⟨l, _, hx⟩
          have hl : l = ⟨0, by omega⟩ := Fin.ext (by omega)
          rwa [← hl]
      · simp only [prefixUnionDetSteps, toMPCRounds, List.map_nil, withinStrictBandwidth_nil_iff]
        exact fun _ ↦ by simp
    | k + 2 =>
      let m := k + 2
      let emb := oddEmb m
      let mem₀ : Fin m → List Bool := fun j ↦ encodeFinset (S j)
      -- Paired sets Q_j = S_{2j} ∪ S_{2j+1} for j : Fin (m / 2).
      let Q : Fin (m / 2) → Finset (Fin n) := fun j ↦
        S ⟨2 * j.val, by omega⟩ ∪ S ⟨2 * j.val + 1, by omega⟩
      let mem₁ : Fin m → List Bool := fun v ↦
        if h : v.val % 2 = 1 then
          encodeFinset (S ⟨v.val - 1, by omega⟩ ∪ S v)
        else
          encodeFinset (S v)
      -- Step 1: Up-sweep round.
      have hup_step : (prefixUpSweepRound m n).step mem₀ = PMF.pure mem₁ := by
        unfold prefixUpSweepRound
        rw [MPCRound.step_det]
        congr 1
        funext v
        dsimp only [mem₀, mem₁]
        split_ifs with h1 h2
        · simp only [decodeFinset_encodeFinset]
        · exfalso; omega
        · rfl
      have hup_bw : WithinStrictBandwidth n [prefixUpSweepRound m n] mem₀ := by
        refine ⟨fun u ↦ by simp [mem₀], fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
        · intro u
          by_cases hu : u.val % 2 = 0 ∧ u.val + 1 < m
          · let tgt : Fin m := ⟨u.val + 1, hu.2⟩
            have hsum :
                ∑ v : Fin m, ((prefixUpSweepRound m n).send u (mem₀ u) (c u) v).length = n := by
              rw [Finset.sum_eq_single tgt]
              · simp [prefixUpSweepRound_send, hu.1, tgt, mem₀]
              · intro v _ hne
                have hv : v.val ≠ u.val + 1 := fun h ↦ hne (Fin.ext h)
                simp [prefixUpSweepRound_send, hv]
              · intro h; exact absurd (Finset.mem_univ tgt) h
            rw [hsum]
          · have hzero : ∀ v : Fin m,
                ((prefixUpSweepRound m n).send u (mem₀ u) (c u) v).length = 0 := by
              intro v
              have hnot : ¬ (u.val % 2 = 0 ∧ v.val = u.val + 1) := by
                rintro ⟨h1, h2⟩
                exact hu ⟨h1, h2 ▸ v.isLt⟩
              simp [prefixUpSweepRound_send, hnot]
            simp [hzero]
        · intro v
          by_cases hv : v.val % 2 = 1
          · let src : Fin m := ⟨v.val - 1, by omega⟩
            have hsrc0 : src.val % 2 = 0 := by simp [src]; omega
            have hsrc1 : v.val = src.val + 1 := by simp [src]; omega
            have hsum :
                ∑ u : Fin m, ((prefixUpSweepRound m n).send u (mem₀ u) (c u) v).length = n := by
              rw [Finset.sum_eq_single src]
              · simp [prefixUpSweepRound_send, hsrc0, hsrc1, mem₀]
              · intro u _ hne
                have hu : ¬ (u.val % 2 = 0 ∧ v.val = u.val + 1) := by
                  rintro ⟨_, h2⟩
                  exact hne (Fin.ext (by simp [src]; omega))
                simp [prefixUpSweepRound_send, hu]
              · intro h; exact absurd (Finset.mem_univ src) h
            rw [hsum]
          · have hzero : ∀ u : Fin m,
                ((prefixUpSweepRound m n).send u (mem₀ u) (c u) v).length = 0 := by
              intro u
              have hnot : ¬ (u.val % 2 = 0 ∧ v.val = u.val + 1) := by
                rintro ⟨h1, h2⟩; omega
              simp [prefixUpSweepRound_send, hnot]
            simp [hzero]
        · intro v
          have hstep' : PMF.pure ((prefixUpSweepRound m n).nextMem mem₀ c) = PMF.pure mem₁ := by
            rw [← hup_step]
            unfold prefixUpSweepRound
            rw [MPCRound.step_det]
            rfl
          rw [congrFun (pmf_pure_inj hstep') v]
          by_cases hv : v.val % 2 = 1 <;> simp [mem₁, hv]
      -- Step 2: Recursive call on `Q` lifted along `oddEmb m`.
      have hmem₁_emb : (fun a : Fin (m / 2) ↦ mem₁ (emb a)) = fun a ↦ encodeFinset (Q a) := by
        funext a
        have hodd : (emb a).val % 2 = 1 := by simp [emb]
        dsimp only [mem₁, Q]
        split_ifs
        rfl
      obtain ⟨hrec_run, hrec_bw⟩ := ih (m / 2) (by omega) Q
      rw [← hmem₁_emb] at hrec_run hrec_bw
      have hmem₁_len : ∀ v : Fin m, (mem₁ v).length ≤ n := fun v ↦ by
        by_cases hv : v.val % 2 = 1 <;> simp [mem₁, hv]
      obtain ⟨hlift_run, hlift_bw⟩ := liftDetSteps_spec emb (prefixUnionDetSteps n (m / 2))
        mem₁ (fun a ↦ encodeFinset (prefixUnion Q a)) hmem₁_len hrec_run hrec_bw
      -- Key identity: `prefixUnion Q a = prefixUnion S (emb a)`.
      have hQ_pref : ∀ a : Fin (m / 2), prefixUnion Q a = prefixUnion S (emb a) := by
        intro a
        ext x
        simp only [prefixUnion, Q, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_union, Fin.le_def, emb, oddEmb_val]
        constructor
        · rintro ⟨l, hla, hxl | hxl⟩
          · exact ⟨⟨2 * l.val, by omega⟩, by simp; omega, hxl⟩
          · exact ⟨⟨2 * l.val + 1, by omega⟩, by simp; omega, hxl⟩
        · rintro ⟨l, hle, hxl⟩
          refine ⟨⟨l.val / 2, by omega⟩, by simp; omega, ?_⟩
          rcases Nat.mod_two_eq_zero_or_one l.val with h0 | h1
          · left
            have hl : (⟨2 * (l.val / 2), by omega⟩ : Fin m) = l := Fin.ext (by simp; omega)
            rwa [hl]
          · right
            have hl : (⟨2 * (l.val / 2) + 1, by omega⟩ : Fin m) = l := Fin.ext (by simp; omega)
            rwa [hl]
      let mem₂ : Fin m → List Bool := fun v ↦
        if hv : ∃ b : Fin (m / 2), emb b = v then
          encodeFinset (prefixUnion Q (Classical.choose hv))
        else mem₁ v
      have hmem₂_odd : ∀ v : Fin m, v.val % 2 = 1 → mem₂ v = encodeFinset (prefixUnion S v) := by
        intro v hv
        have hex : ∃ b : Fin (m / 2), emb b = v :=
          ⟨⟨v.val / 2, by omega⟩, Fin.ext (by simp [emb]; omega)⟩
        simp only [mem₂, hex, ↓reduceDIte, hQ_pref, Classical.choose_spec hex]
      have hmem₂_even : ∀ v : Fin m, v.val % 2 = 0 → mem₂ v = encodeFinset (S v) := by
        intro v hv
        have hnot : ¬ ∃ b : Fin (m / 2), emb b = v := by
          rintro ⟨b, rfl⟩
          have : (emb b).val % 2 = 1 := by simp [emb]
          omega
        have hnot1 : ¬ v.val % 2 = 1 := by omega
        simp only [mem₂, hnot, ↓reduceDIte, mem₁, hnot1]
      -- Step 3: Down-sweep round.
      have hdown_step : (prefixDownSweepRound m n).step mem₂ =
          PMF.pure (fun v ↦ encodeFinset (prefixUnion S v)) := by
        unfold prefixDownSweepRound
        rw [MPCRound.step_det]
        congr 1
        funext v
        dsimp only
        split_ifs with h1 h2
        · have hodd_prev : (⟨v.val - 1, by omega⟩ : Fin m).val % 2 = 1 := by simp; omega
          rw [hmem₂_odd _ hodd_prev, hmem₂_even v h1.1, decodeFinset_encodeFinset,
            decodeFinset_encodeFinset]
          congr 1
          have hsucc : strictPrefixUnion S v = prefixUnion S ⟨v.val - 1, by omega⟩ := by
            have hv_eq : v = ⟨(v.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
            conv_lhs => rw [hv_eq]
            exact strictPrefixUnion_succ S (by omega)
          rw [← hsucc, prefixUnion_eq_strictPrefixUnion_union]
        · exfalso; omega
        · by_cases hv0 : v.val = 0
          · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
            rw [hmem₂_even v (by omega)]
            congr 1
            rw [hv_eq]
            ext x
            simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.le_def]
            constructor
            · intro hx; exact ⟨⟨0, by omega⟩, by simp, hx⟩
            · rintro ⟨l, hl, hx⟩
              have hl0 : l = ⟨0, by omega⟩ := Fin.ext (by simp at hl; simp; omega)
              rwa [← hl0]
          · exact hmem₂_odd v (by omega)
      have hmem₂_len : ∀ v : Fin m, (mem₂ v).length ≤ n := fun v ↦ by
        rcases Nat.mod_two_eq_zero_or_one v.val with h0 | h1
        · rw [hmem₂_even v h0]; simp
        · rw [hmem₂_odd v h1]; simp
      have hdown_bw : WithinStrictBandwidth n [prefixDownSweepRound m n] mem₂ := by
        refine ⟨hmem₂_len, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
        · intro u
          by_cases hu : u.val % 2 = 1 ∧ u.val + 1 < m
          · let tgt : Fin m := ⟨u.val + 1, hu.2⟩
            have hsum :
                ∑ v : Fin m, ((prefixDownSweepRound m n).send u (mem₂ u) (c u) v).length =
                  (mem₂ u).length := by
              rw [Finset.sum_eq_single tgt]
              · simp [prefixDownSweepRound_send, hu.1, tgt]
              · intro v _ hne
                have hv : v.val ≠ u.val + 1 := fun h ↦ hne (Fin.ext h)
                simp [prefixDownSweepRound_send, hv]
              · intro h; exact absurd (Finset.mem_univ tgt) h
            rw [hsum]
            exact hmem₂_len u
          · have hzero : ∀ v : Fin m,
                ((prefixDownSweepRound m n).send u (mem₂ u) (c u) v).length = 0 := by
              intro v
              have hnot : ¬ (u.val % 2 = 1 ∧ v.val = u.val + 1) := by
                rintro ⟨h1, h2⟩
                exact hu ⟨h1, h2 ▸ v.isLt⟩
              simp [prefixDownSweepRound_send, hnot]
            simp [hzero]
        · intro v
          by_cases hv : v.val % 2 = 0 ∧ 0 < v.val
          · let src : Fin m := ⟨v.val - 1, by omega⟩
            have hsrc1 : src.val % 2 = 1 := by simp [src]; omega
            have hsrc2 : v.val = src.val + 1 := by simp [src]; omega
            have hsum :
                ∑ u : Fin m, ((prefixDownSweepRound m n).send u (mem₂ u) (c u) v).length =
                  (mem₂ src).length := by
              rw [Finset.sum_eq_single src]
              · simp [prefixDownSweepRound_send, hsrc1, hsrc2]
              · intro u _ hne
                have hu : ¬ (u.val % 2 = 1 ∧ v.val = u.val + 1) := by
                  rintro ⟨_, h2⟩
                  exact hne (Fin.ext (by simp [src]; omega))
                simp [prefixDownSweepRound_send, hu]
              · intro h; exact absurd (Finset.mem_univ src) h
            rw [hsum]
            exact hmem₂_len src
          · have hzero : ∀ u : Fin m,
                ((prefixDownSweepRound m n).send u (mem₂ u) (c u) v).length = 0 := by
              intro u
              have hnot : ¬ (u.val % 2 = 1 ∧ v.val = u.val + 1) := by
                rintro ⟨h1, h2⟩; omega
              simp [prefixDownSweepRound_send, hnot]
            simp [hzero]
        · intro v
          have hstep' : PMF.pure ((prefixDownSweepRound m n).nextMem mem₂ c) =
              PMF.pure (fun v ↦ encodeFinset (prefixUnion S v)) := by
            rw [← hdown_step]
            unfold prefixDownSweepRound
            rw [MPCRound.step_det]
            rfl
          rw [congrFun (pmf_pure_inj hstep') v]
          simp
      -- Combine the three stages: up-sweep ++ lifted recursion ++ down-sweep.
      have hlist_eq : toMPCRounds (prefixUnionDetSteps n m) =
          [prefixUpSweepRound m n] ++
          ((prefixUnionDetSteps n (m / 2)).map fun ⟨s, u⟩ ↦ liftDetRound emb s u) ++
          [prefixDownSweepRound m n] := by
        simp [prefixUnionDetSteps, toMPCRounds, prefixUpSweepRound, prefixDownSweepRound,
          liftDetRound, emb, m]
      rw [hlist_eq]
      refine ⟨?_, ?_⟩
      · rw [runSteps_append, runSteps_append]
        have hrun1 : runSteps [prefixUpSweepRound m n] mem₀ = PMF.pure mem₁ := by
          simp [hup_step]
        rw [hrun1, PMF.pure_bind, hlift_run, PMF.pure_bind]
        change runSteps [prefixDownSweepRound m n] mem₂ = _
        simp only [runSteps_cons, runSteps_nil, hdown_step, PMF.pure_bind]
      · refine withinStrictBandwidth_append (withinStrictBandwidth_append hup_bw ?_) ?_
        · intro m' hm'
          have hrun1 : runSteps [prefixUpSweepRound m n] mem₀ = PMF.pure mem₁ := by
            simp [hup_step]
          rw [hrun1, PMF.mem_support_iff, PMF.pure_apply] at hm'
          have hm'eq : m' = mem₁ := by by_contra hne; simp [hne] at hm'
          subst hm'eq
          exact hlift_bw
        · intro m' hm'
          have hrun12 :
              runSteps ([prefixUpSweepRound m n] ++
                ((prefixUnionDetSteps n (m / 2)).map fun ⟨s, u⟩ ↦ liftDetRound emb s u)) mem₀ =
              PMF.pure mem₂ := by
            rw [runSteps_append]
            have hrun1 : runSteps [prefixUpSweepRound m n] mem₀ = PMF.pure mem₁ := by
              simp [hup_step]
            rw [hrun1, PMF.pure_bind]
            exact hlift_run
          rw [hrun12, PMF.mem_support_iff, PMF.pure_apply] at hm'
          have hm'eq : m' = mem₂ := by by_contra hne; simp [hne] at hm'
          subst hm'eq
          exact hdown_bw

/-- Final difference round of Algorithm 1 (`main.tex:248`): machine `j` sends `|P_j|` to
machine `j + 1`, which computes `|P_{j+1}| - |P_j| = φ_{j+1}`. -/
noncomputable def prefixDiffRound (k n : ℕ) : MPCRound k :=
  let w := Nat.clog 2 (n + 1) + 1
  MPCRound.det
    (fun u mem v ↦
      if v.val = u.val + 1 then encodeNat w (decodeFinset n mem).card else [])
    (fun v mem inbox ↦
      if h : 0 < v.val then
        encodeNat w ((decodeFinset n mem).card - decodeNat (inbox ⟨v.val - 1, by omega⟩))
      else
        encodeNat w (decodeFinset n mem).card)

private theorem prefixDiffRound_send (k n : ℕ) (u : Fin k) (mem : List Bool)
    (c : (prefixDiffRound k n).Coin u) (v : Fin k) :
    (prefixDiffRound k n).send u mem c v =
      if v.val = u.val + 1 then encodeNat (Nat.clog 2 (n + 1) + 1) (decodeFinset n mem).card
      else [] :=
  MPCRound.det_send_eq rfl u mem c v

/-- Algorithm 1 (`alg:prefix-coverage`, `main.tex:229-253`): MPC protocol on `k` machines
computing `|S_0|, |S_1 \ S_0|, ..., |S_{k-1} \ (S_0 ∪ ... ∪ S_{k-2})|`. -/
noncomputable def prefixCoverageProtocol (n k : ℕ) :
    MPCProtocol k (fun _ ↦ Finset (Fin n)) (fun _ ↦ ℕ) :=
  { init := fun _ s ↦ encodeFinset s
    steps := toMPCRounds (prefixUnionDetSteps n k) ++ [prefixDiffRound k n]
    output := fun _ bs ↦ decodeNat bs }

private theorem prefixDiffRound_step_spec {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    (prefixDiffRound k n).step (fun j ↦ encodeFinset (prefixUnion S j)) =
      PMF.pure (fun j ↦ encodeNat (Nat.clog 2 (n + 1) + 1) (marginalCover S j)) := by
  let w := Nat.clog 2 (n + 1) + 1
  have hn_lt : n < 2 ^ w := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  unfold prefixDiffRound
  rw [MPCRound.step_det]
  congr 1
  funext j
  by_cases hj : 0 < j.val
  · have hcard_lt : (prefixUnion S ⟨j.val - 1, by omega⟩).card < 2 ^ w :=
      lt_of_le_of_lt (by simpa using Finset.card_le_univ (prefixUnion S ⟨j.val - 1, by omega⟩))
        hn_lt
    dsimp only
    split_ifs with h2
    · rw [decodeFinset_encodeFinset, decodeFinset_encodeFinset, decodeNat_encodeNat hcard_lt]
      congr 1
      have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by simp; omega)
      conv_rhs => rw [hj_eq]
      rw [marginalCover_succ S (by omega), ← hj_eq]
    · exfalso; omega
  · have hk0 : 0 < k := by omega
    have hj0 : j = ⟨0, hk0⟩ := Fin.ext (by simp; omega)
    dsimp only
    split_ifs
    rw [decodeFinset_encodeFinset]
    congr 1
    rw [hj0, marginalCover_zero]
    congr 1
    ext x
    simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_def]
    constructor
    · rintro ⟨l, hl, hx⟩
      have hl0 : l = ⟨0, hk0⟩ := Fin.ext (by simp at hl; simp; omega)
      rwa [← hl0]
    · intro hx; exact ⟨⟨0, hk0⟩, le_rfl, hx⟩

/-- Lemma 2 (`lem:prefix-coverage`, `main.tex:257-267`): Algorithm 1 computes all marginal
coverages `φ_j = |S_j \ ⋃_{l < j} S_l|` in at most `2 * Nat.log 2 k + 1` rounds (`O(log k)`)
under strict symmetric bandwidth `max n (Nat.clog 2 (n + 1) + 1)` bits. -/
theorem lem_prefix_coverage {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    (prefixCoverageProtocol n k).rounds ≤ 2 * Nat.log 2 k + 1 ∧
    (prefixCoverageProtocol n k).run S = PMF.pure (marginalCover S) ∧
    (prefixCoverageProtocol n k).WithinStrictBandwidth (max n (Nat.clog 2 (n + 1) + 1)) S := by
  let w := Nat.clog 2 (n + 1) + 1
  let B := max n w
  have hn_lt : n < 2 ^ w := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  obtain ⟨hpref_run, hpref_bw⟩ := prefixUnionDetSteps_spec S
  let memP : Fin k → List Bool := fun j ↦ encodeFinset (prefixUnion S j)
  have hdiff_step : (prefixDiffRound k n).step memP =
      PMF.pure (fun j ↦ encodeNat w (marginalCover S j)) :=
    prefixDiffRound_step_spec S
  have hdiff_bw : WithinStrictBandwidth B [prefixDiffRound k n] memP := by
    refine ⟨fun u ↦ by simp [memP, B], fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro u
      by_cases hu : u.val + 1 < k
      · let tgt : Fin k := ⟨u.val + 1, hu⟩
        have hsum :
            ∑ v : Fin k, ((prefixDiffRound k n).send u (memP u) (c u) v).length = w := by
          rw [Finset.sum_eq_single tgt]
          · simp [prefixDiffRound_send, tgt, w]
          · intro v _ hne
            have hv : v.val ≠ u.val + 1 := fun h ↦ hne (Fin.ext h)
            simp [prefixDiffRound_send, hv]
          · intro h; exact absurd (Finset.mem_univ tgt) h
        rw [hsum]
        exact le_max_right n w
      · have hzero : ∀ v : Fin k,
            ((prefixDiffRound k n).send u (memP u) (c u) v).length = 0 := by
          intro v
          have hv : v.val ≠ u.val + 1 := by omega
          simp [prefixDiffRound_send, hv]
        simp [hzero]
    · intro v
      by_cases hv : 0 < v.val
      · let src : Fin k := ⟨v.val - 1, by omega⟩
        have hsum :
            ∑ u : Fin k, ((prefixDiffRound k n).send u (memP u) (c u) v).length = w := by
          rw [Finset.sum_eq_single src]
          · rw [prefixDiffRound_send]
            have hveq : v.val = src.val + 1 := by simp [src]; omega
            split_ifs
            exact length_encodeNat _ _
          · intro u _ hne
            have hu : v.val ≠ u.val + 1 := fun h ↦ hne (Fin.ext (by simp [src]; omega))
            simp [prefixDiffRound_send, hu]
          · intro h; exact absurd (Finset.mem_univ src) h
        rw [hsum]
        exact le_max_right n w
      · have hzero : ∀ u : Fin k,
            ((prefixDiffRound k n).send u (memP u) (c u) v).length = 0 := by
          intro u
          have hu : v.val ≠ u.val + 1 := by omega
          simp [prefixDiffRound_send, hu]
        simp [hzero]
    · intro v
      have hstep' : PMF.pure ((prefixDiffRound k n).nextMem memP c) =
          PMF.pure (fun j ↦ encodeNat w (marginalCover S j)) := by
        rw [← hdiff_step]
        unfold prefixDiffRound
        rw [MPCRound.step_det]
        rfl
      rw [congrFun (pmf_pure_inj hstep') v, length_encodeNat]
      exact le_max_right n w
  refine ⟨?_, ?_, ?_⟩
  · rw [MPCProtocol.rounds_eq_length]; dsimp only [prefixCoverageProtocol]
    simp only [List.length_append, toMPCRounds, List.length_map, List.length_cons, List.length_nil]
    have := length_prefixUnionDetSteps_le n k
    omega
  · rw [MPCProtocol.run_eq_map]; dsimp only [prefixCoverageProtocol]
    simp only [runSteps_append, hpref_run, PMF.pure_bind]
    have hrun2 : runSteps [prefixDiffRound k n] memP =
        PMF.pure (fun j ↦ encodeNat w (marginalCover S j)) := by
      simp [hdiff_step]
    rw [hrun2]
    simp only [PMF.map, PMF.pure_bind, Function.comp_apply]
    congr 1
    funext j
    have hmj_lt : marginalCover S j < 2 ^ w :=
      lt_of_le_of_lt
        (by simpa [marginalCover] using Finset.card_le_univ (S j \ strictPrefixUnion S j))
        hn_lt
    exact decodeNat_encodeNat hmj_lt
  · rw [MPCProtocol.withinStrictBandwidth_iff]; dsimp only [prefixCoverageProtocol]
    refine withinStrictBandwidth_append (withinStrictBandwidth_mono (le_max_left n w) hpref_bw) ?_
    intro m' hm'
    rw [hpref_run, PMF.support_pure, Set.mem_singleton_iff] at hm'
    subst hm'
    exact hdiff_bw

/-! ### MPC Protocol for Lemma 3 (`lemma:fraction-of-a-collection`) -/

/-- Gather round sending each machine `j`'s `w`-bit scalar `φ_j` to machine `0`, which
stores all `r` values and selects the `k` indices with largest `φ_j` (`main.tex:285`). -/
noncomputable def gatherAndPruneRound (r k : ℕ) : MPCRound r :=
  MPCRound.det
    (fun _ mem v ↦ if v.val = 0 then mem else [])
    (fun v _ inbox ↦
      if v.val = 0 then
        encodeFinset (topKIndices (fun j : Fin r ↦ decodeNat (inbox j)) k)
      else
        [])

private theorem gatherAndPruneRound_send (r k : ℕ) (u : Fin r) (mem : List Bool)
    (c : (gatherAndPruneRound r k).Coin u) (v : Fin r) :
    (gatherAndPruneRound r k).send u mem c v = if v.val = 0 then mem else [] :=
  MPCRound.det_send_eq rfl u mem c v

/-- Constructive MPC protocol implementing Lemma 3 (`lemma:fraction-of-a-collection`,
`main.tex:271-286`): given `r` sets distributed across `r` machines, machine `0` outputs
`k` indices whose union covers at least `(k / r) * L ≥ (1 - γ) * L` elements. -/
noncomputable def pruneCollectionProtocol (n r k : ℕ) :
    MPCProtocol r (fun _ ↦ Finset (Fin n)) (fun _ ↦ Finset (Fin r)) where
  init := fun _ s ↦ encodeFinset s
  steps := (prefixCoverageProtocol n r).steps ++ [gatherAndPruneRound r k]
  output := fun _ bs ↦ decodeFinset r bs

/-- Lemma 3 (`lemma:fraction-of-a-collection`, `main.tex:271-286`, MPC theorem):
in at most `2 * Nat.log 2 r + 2` rounds (`O(log r)`) under strict symmetric bandwidth
`max (max n r) (r * (Nat.clog 2 (n + 1) + 1))` bits (`O(n log n)` when `r ≤ n`),
machine `0` outputs a subcollection `A` of `k` sets covering at least `(1 - γ) L` elements. -/
theorem lemma_fraction_of_a_collection_mpc {n r k : ℕ} (hr0 : 0 < r)
    (S : Fin r → Finset (Fin n)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hk : k ≤ r) (hr : (r : ℝ) ≤ (1 + γ) * (k : ℝ)) :
    let B := max (max n r) (r * (Nat.clog 2 (n + 1) + 1))
    (pruneCollectionProtocol n r k).rounds ≤ 2 * Nat.log 2 r + 2 ∧
    (pruneCollectionProtocol n r k).WithinStrictBandwidth B S ∧
    ∃ A : Finset (Fin r),
      ((pruneCollectionProtocol n r k).run S).map (fun o ↦ o ⟨0, hr0⟩) = PMF.pure A ∧
      A.card = k ∧
      (1 - γ) * (coverage S Finset.univ : ℝ) ≤ (coverage S A : ℝ) := by
  let w := Nat.clog 2 (n + 1) + 1
  let B := max (max n r) (r * w)
  have hB_n : n ≤ B := le_trans (le_max_left n r) (le_max_left _ _)
  have hB_r : r ≤ B := le_trans (le_max_right n r) (le_max_left _ _)
  have hB_rw : r * w ≤ B := le_max_right _ _
  have hB_w : w ≤ B := by
    have : 1 * w ≤ r * w := Nat.mul_le_mul_right w hr0
    omega
  have hB_pref : max n w ≤ B := max_le hB_n hB_w
  have hn_lt : n < 2 ^ w := by
    have h1 : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide) (n + 1)
    have h2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    omega
  obtain ⟨hrounds, _, hpref_bw⟩ := lem_prefix_coverage S
  -- Run `prefixCoverageProtocol.steps` to get `fun j ↦ encodeNat w (marginalCover S j)`.
  let memM : Fin r → List Bool := fun j ↦ encodeNat w (marginalCover S j)
  have hrun_pref :
      runSteps (prefixCoverageProtocol n r).steps (fun j ↦ encodeFinset (S j)) =
        PMF.pure memM := by
    obtain ⟨hpref_run, _⟩ := prefixUnionDetSteps_spec S
    unfold prefixCoverageProtocol
    simp only [runSteps_append, hpref_run, PMF.pure_bind]
    have hdiff : (prefixDiffRound r n).step (fun j ↦ encodeFinset (prefixUnion S j)) =
        PMF.pure memM := prefixDiffRound_step_spec S
    simp [hdiff]
  let A := topKIndices (marginalCover S) k
  have hgather_step : (gatherAndPruneRound r k).step memM =
      PMF.pure (fun v : Fin r ↦ if v.val = 0 then encodeFinset A else []) := by
    unfold gatherAndPruneRound
    rw [MPCRound.step_det]
    congr 1
    funext v
    by_cases hv : v.val = 0
    · simp only [hv, ↓reduceIte]
      congr 1
      have hdec : (fun j : Fin r ↦ decodeNat (memM j)) = marginalCover S := by
        funext j
        have hlt : marginalCover S j < 2 ^ w :=
          lt_of_le_of_lt
            (by simpa [marginalCover] using Finset.card_le_univ (S j \ strictPrefixUnion S j))
            hn_lt
        exact decodeNat_encodeNat hlt
      simp [A, hdec]
    · simp only [hv, ↓reduceIte]
  have hgather_bw : WithinStrictBandwidth B [gatherAndPruneRound r k] memM := by
    refine ⟨fun u ↦ by simp only [memM, length_encodeNat]; exact hB_w, fun c _ ↦ ⟨?_, ?_, ?_⟩⟩
    · intro u
      let z : Fin r := ⟨0, hr0⟩
      have hsum : ∑ v : Fin r, ((gatherAndPruneRound r k).send u (memM u) (c u) v).length = w := by
        rw [Finset.sum_eq_single z]
        · simp [gatherAndPruneRound_send, z, memM]
        · intro v _ hne
          have hv : v.val ≠ 0 := fun h ↦ hne (Fin.ext h)
          simp [gatherAndPruneRound_send, hv]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hsum]
      exact hB_w
    · intro v
      by_cases hv : v.val = 0
      · have hsum :
            ∑ u : Fin r, ((gatherAndPruneRound r k).send u (memM u) (c u) v).length = r * w := by
          calc
            ∑ u : Fin r, ((gatherAndPruneRound r k).send u (memM u) (c u) v).length
                = ∑ _u : Fin r, w := by
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  simp [gatherAndPruneRound_send, hv, memM]
            _ = r * w := by simp
        rw [hsum]
        exact hB_rw
      · have hzero : ∀ u : Fin r,
            ((gatherAndPruneRound r k).send u (memM u) (c u) v).length = 0 := by
          intro u
          simp [gatherAndPruneRound_send, hv]
        simp [hzero]
    · intro v
      have hstep' : PMF.pure ((gatherAndPruneRound r k).nextMem memM c) =
          PMF.pure (fun v : Fin r ↦ if v.val = 0 then encodeFinset A else []) := by
        rw [← hgather_step]
        unfold gatherAndPruneRound
        rw [MPCRound.step_det]
        rfl
      rw [congrFun (pmf_pure_inj hstep') v]
      split_ifs
      · simp [hB_r]
      · simp
  obtain ⟨hAcard, hAcov⟩ := lemma_fraction_of_a_collection_combinatorial S hγ hk hr
  refine ⟨?_, ?_, A, ?_, hAcard, hAcov⟩
  · rw [MPCProtocol.rounds_eq_length]; dsimp only [pruneCollectionProtocol]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [MPCProtocol.rounds_eq_length] at hrounds
    omega
  · rw [MPCProtocol.withinStrictBandwidth_iff]; dsimp only [pruneCollectionProtocol]
    refine withinStrictBandwidth_append (withinStrictBandwidth_mono hB_pref hpref_bw) ?_
    intro m' hm'
    rw [hrun_pref, PMF.mem_support_iff, PMF.pure_apply] at hm'
    have hm'eq : m' = memM := by by_contra hne; simp [hne] at hm'
    subst hm'eq
    exact hgather_bw
  · rw [MPCProtocol.run_eq_map]; dsimp only [pruneCollectionProtocol]
    simp only [runSteps_append, hrun_pref, PMF.pure_bind]
    have hrun2 : runSteps [gatherAndPruneRound r k] memM =
        PMF.pure (fun v : Fin r ↦ if v.val = 0 then encodeFinset A else []) := by
      simp [hgather_step]
    rw [hrun2]
    simp [PMF.map, PMF.pure_bind, Function.comp_apply]

/-- Raw bitstring execution and strict bandwidth specification for `prefixCoverageProtocol.steps`,
reused when pruning a masked sub-collection inside Theorem 1. -/
theorem prefixCoverageProtocol_runSteps {n k : ℕ} (S : Fin k → Finset (Fin n)) :
    runSteps (prefixCoverageProtocol n k).steps (fun j ↦ encodeFinset (S j)) =
      PMF.pure (fun j ↦ encodeNat (Nat.clog 2 (n + 1) + 1) (marginalCover S j)) ∧
    WithinStrictBandwidth (max n (Nat.clog 2 (n + 1) + 1))
      (prefixCoverageProtocol n k).steps (fun j ↦ encodeFinset (S j)) := by
  obtain ⟨_, _, hbw⟩ := lem_prefix_coverage S
  obtain ⟨hpref_run, _⟩ := prefixUnionDetSteps_spec S
  refine ⟨?_, hbw⟩
  unfold prefixCoverageProtocol
  simp only [runSteps_append, hpref_run, PMF.pure_bind]
  have hdiff := prefixDiffRound_step_spec S
  simp [hdiff]


/-! ### Semantic API Lemmas for Prefix Coverage and `bottomKIndices` -/

/-- Union form of `strictPrefixUnion`. -/
theorem strictPrefixUnion_eq_biUnion {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    strictPrefixUnion S j = (Finset.univ.filter fun t : Fin k ↦ t.val < j.val).biUnion S := rfl

/-- Cardinality form of `marginalCover`. -/
theorem marginalCover_eq_card_sdiff {n k : ℕ} (S : Fin k → Finset (Fin n)) (j : Fin k) :
    marginalCover S j = (S j \ strictPrefixUnion S j).card := rfl

/-- `bottomKIndices` depends only on the induced comparison preorder on `Fin r`. -/
theorem bottomKIndices_congr_le {r : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : Fin r → α} {g : Fin r → β} (h : ∀ x y, f x ≤ f y ↔ g x ≤ g y) (k : ℕ) :
    bottomKIndices f k = bottomKIndices g k := by
  unfold bottomKIndices
  have hdec : (fun x y : Fin r ↦ decide (f x ≤ f y)) = (fun x y : Fin r ↦ decide (g x ≤ g y)) := by
    funext x y
    simp [h x y]
  rw [hdec]

end Papers.arxiv_2411_11277

end
