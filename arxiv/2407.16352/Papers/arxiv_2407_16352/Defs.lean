module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, "Hardness and
   Approximability of Dimension Reduction on the Probability Simplex", arXiv:2407.16352 (v1),
   https://arxiv.org/abs/2407.16352v1, DOI: https://doi.org/10.3390/a17070296. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Entropy.LogicalEntropy.Entropy
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Probability Simplex Dimension Reduction: Core Carriers and Lower Bound

Formalizes Section 2 of Roberto Bruno, *"Hardness and Approximability of Dimension Reduction on
the Probability Simplex"* (`arXiv:2407.16352v1`), on canonical `PaperLib` carriers
(`ProbabilityTheory.IsProbDist`, `InformationTheory.discreteKLDiv`,
`InformationTheory.shannonEntropyBase2`, `InformationTheory.pmfEntropyBase`) under standard Lean
axioms.

## Main declarations

- **Sorted positive simplex & aggregation**: `IsSortedPosSimplex`, `sortedPosSimplexSet`,
  `IsFinsetPartition`, `IsAggregationOf`, `isAggregationOf_iff_exists_fun`,
  `weakAggregationSet`, `aggregationSet`, `exists_mem_aggregationSet`.
- **Base-2 divergence, entropy, lower bound & optimal divergence**: `klDivBase2`,
  `klDivBase2_eq_cross_sub_entropy`, `shannonEntropyBase2_eq_logb_iff`, `lowerBoundDist`,
  `klDivBase2_lowerBoundDist`, `lemma1_lowerBound`, `optDiv`, `optDiv_attained`.

## Source correspondence

In `arXiv:2407.16352v1` (`ArXiv.tex`, Section 2):
- Eq. (1) & aggregation partitions: `IsSortedPosSimplex`, `sortedPosSimplexSet`,
  `IsFinsetPartition`, `IsAggregationOf`, `isAggregationOf_iff_exists_fun`,
  `weakAggregationSet`, `aggregationSet`, `exists_mem_aggregationSet`, `finite_aggregationSet`.
- Problem 1 (`\label{prob}`, Eq. (2)): `klDivBase2`, `optDiv`, `optDiv_attained`.
- Lemma 1 (`\label{lemma-lb}`, Eq.): `lowerBoundDist`,
  `lowerBoundDist_mem_sortedPosSimplexSet`, `klDivBase2_lowerBoundDist`, `lemma1_lowerBound`,
  `lowerBoundDist_le_optDiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_16352

open ProbabilityTheory InformationTheory

/-! ### Section 1: Sorted Positive Simplex and Aggregation Partitions -/

/-- The sorted strictly positive probability simplex condition defining $\mathcal{P}_n$:
`p` is a probability distribution on `Fin n` with `p 0 ≥ ... ≥ p (n - 1) > 0`. -/
def IsSortedPosSimplex {n : ℕ} (p : Fin n → ℝ) : Prop :=
  IsProbDist p ∧ Antitone p ∧ ∀ i : Fin n, 0 < p i

/-- Definitional unfolding of `IsSortedPosSimplex`. -/
lemma isSortedPosSimplex_def {n : ℕ} (p : Fin n → ℝ) :
    IsSortedPosSimplex p = (IsProbDist p ∧ Antitone p ∧ ∀ i : Fin n, 0 < p i) := by
  unfold IsSortedPosSimplex; rfl

/-- Equivalence characterization of `IsSortedPosSimplex`. -/
@[simp, grind =]
lemma isSortedPosSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    IsSortedPosSimplex p ↔ IsProbDist p ∧ Antitone p ∧ ∀ i : Fin n, 0 < p i := by
  unfold IsSortedPosSimplex; rfl

/-- Canonical carrier set $\mathcal{P}_n$ of non-increasing positive probability vectors. -/
def sortedPosSimplexSet (n : ℕ) : Set (Fin n → ℝ) := {p | IsSortedPosSimplex p}

/-- Definitional unfolding of `sortedPosSimplexSet`. -/
lemma sortedPosSimplexSet_def (n : ℕ) :
    sortedPosSimplexSet n = {p : Fin n → ℝ | IsSortedPosSimplex p} := by
  unfold sortedPosSimplexSet; rfl

/-- Membership characterization of `sortedPosSimplexSet`. -/
@[simp, grind =]
lemma mem_sortedPosSimplexSet_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ sortedPosSimplexSet n ↔ IsSortedPosSimplex p := by
  unfold sortedPosSimplexSet; rfl

namespace IsSortedPosSimplex

lemma isProbDist {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) : IsProbDist p :=
  (isSortedPosSimplex_iff.mp hp).1
lemma antitone {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) : Antitone p :=
  (isSortedPosSimplex_iff.mp hp).2.1
lemma pos {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) (i : Fin n) : 0 < p i :=
  (isSortedPosSimplex_iff.mp hp).2.2 i
lemma nonneg {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) (i : Fin n) : 0 ≤ p i :=
  (hp.pos i).le
lemma sum_eq_one {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) : ∑ i : Fin n, p i = 1 :=
  hp.isProbDist.sum_eq_one
lemma le_one {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) (i : Fin n) : p i ≤ 1 :=
  hp.isProbDist.le_one i

/-- Any `p ∈ \mathcal{P}_n` lives on a positive dimension `0 < n`. -/
lemma dim_pos {n : ℕ} {p : Fin n → ℝ} (hp : IsSortedPosSimplex p) : 0 < n :=
  Fin.pos_iff_nonempty.mpr hp.isProbDist.nonempty

/-- When `0 < m` and `m ≤ n`, the prefix sum `∑ i : Fin m, p (i.castLE hm)` is strictly
positive. -/
lemma prefixSum_pos {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : IsSortedPosSimplex p) : 0 < ∑ i : Fin m, p (Fin.castLE hm i) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm₀⟩⟩
  exact Finset.sum_pos (fun i _ ↦ hp.pos _) Finset.univ_nonempty

/-- When `m ≤ n`, the prefix sum `∑ i : Fin m, p (i.castLE hm)` is at most `1`. -/
lemma prefixSum_le_one {m n : ℕ} (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : IsSortedPosSimplex p) : ∑ i : Fin m, p (Fin.castLE hm i) ≤ 1 := by
  rw [← hp.sum_eq_one]
  calc ∑ i : Fin m, p (Fin.castLE hm i)
      = ∑ j ∈ Finset.univ.map (Fin.castLEEmb hm), p j := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ j : Fin n, p j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ hp.nonneg j

/-- When `m < n`, the prefix sum `∑ i : Fin m, p (i.castLE hm.le)` is strictly less than `1`. -/
lemma prefixSum_lt_one {m n : ℕ} (hm : m < n) {p : Fin n → ℝ}
    (hp : IsSortedPosSimplex p) : ∑ i : Fin m, p (Fin.castLE hm.le i) < 1 := by
  have hcast : ∑ i : Fin m, p (Fin.castLE hm.le i) =
      ∑ j ∈ Finset.univ.map (Fin.castLEEmb hm.le), p j := by rw [Finset.sum_map]; rfl
  have hcompl := Finset.sum_sdiff (s₁ := Finset.univ.map (Fin.castLEEmb hm.le))
    (s₂ := (Finset.univ : Finset (Fin n))) (f := p) (Finset.subset_univ _)
  have hlast_mem :
      (⟨m, hm⟩ : Fin n) ∈ Finset.univ \ Finset.univ.map (Fin.castLEEmb hm.le) := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, Fin.castLEEmb_apply,
      Fin.ext_iff, Fin.val_castLE, true_and, not_exists]
    intro i hval; omega
  have hpos_tail : 0 < ∑ j ∈ Finset.univ \ Finset.univ.map (Fin.castLEEmb hm.le), p j :=
    lt_of_lt_of_le (hp.pos ⟨m, hm⟩)
      (Finset.single_le_sum (fun j _ ↦ hp.nonneg j) hlast_mem)
  linarith [hp.sum_eq_one]

end IsSortedPosSimplex

/-- An indexed family `part : Fin m → Finset (Fin n)` is a partition of `Fin n` into `m` parts
if distinct parts are disjoint and their union covers `Finset.univ`. -/
def IsFinsetPartition {n m : ℕ} (part : Fin m → Finset (Fin n)) : Prop :=
  (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) ∧
    Finset.univ.biUnion part = Finset.univ

/-- Definitional unfolding of `IsFinsetPartition`. -/
lemma isFinsetPartition_def {n m : ℕ} (part : Fin m → Finset (Fin n)) :
    IsFinsetPartition part =
      ((∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) ∧
        Finset.univ.biUnion part = Finset.univ) := by
  unfold IsFinsetPartition; rfl

/-- Equivalence characterization of `IsFinsetPartition`. -/
@[simp, grind =]
lemma isFinsetPartition_iff {n m : ℕ} {part : Fin m → Finset (Fin n)} :
    IsFinsetPartition part ↔
      (∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → Disjoint (part i₁) (part i₂)) ∧
        Finset.univ.biUnion part = Finset.univ := by
  unfold IsFinsetPartition; rfl

/-- Summing a function over the parts of a `Finset` partition recovers the total sum over
`Fin n`. -/
lemma IsFinsetPartition.sum_parts {n m : ℕ} {part : Fin m → Finset (Fin n)}
    (hpart : IsFinsetPartition part) (f : Fin n → ℝ) :
    ∑ i : Fin m, ∑ j ∈ part i, f j = ∑ j : Fin n, f j := by
  rw [← Finset.sum_biUnion (fun i₁ _ i₂ _ hne ↦ hpart.1 i₁ i₂ hne), hpart.2]

/-- Vector `q : Fin m → ℝ` is an aggregation of `p : Fin n → ℝ` if there is a partition `part`
of `Fin n` into `m` subsets such that `q i = ∑ j ∈ part i, p j` for all `i`. -/
def IsAggregationOf {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) : Prop :=
  ∃ part : Fin m → Finset (Fin n), IsFinsetPartition part ∧ ∀ i : Fin m, q i = ∑ j ∈ part i, p j

/-- Definitional unfolding of `IsAggregationOf`. -/
lemma isAggregationOf_def {n m : ℕ} (p : Fin n → ℝ) (q : Fin m → ℝ) :
    IsAggregationOf p q =
      (∃ part : Fin m → Finset (Fin n),
        IsFinsetPartition part ∧ ∀ i : Fin m, q i = ∑ j ∈ part i, p j) := by
  unfold IsAggregationOf; rfl

/-- Equivalence characterization of `IsAggregationOf`. -/
@[simp, grind =]
lemma isAggregationOf_iff {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} :
    IsAggregationOf p q ↔
      ∃ part : Fin m → Finset (Fin n),
        IsFinsetPartition part ∧ ∀ i : Fin m, q i = ∑ j ∈ part i, p j := by
  unfold IsAggregationOf; rfl

/-- Partition aggregation coincides with pushforward of weights along a deterministic map
`f : Fin n → Fin m`. -/
theorem isAggregationOf_iff_exists_fun {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ} :
    IsAggregationOf p q ↔ ∃ f : Fin n → Fin m, ∀ i : Fin m, q i = ∑ j with f j = i, p j := by
  constructor
  · rintro ⟨part, ⟨hdisj, hunion⟩, hq⟩
    classical
    have hex : ∀ j : Fin n, ∃ i : Fin m, j ∈ part i := fun j ↦ by
      have hj : j ∈ Finset.univ.biUnion part := hunion ▸ Finset.mem_univ j
      exact let ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj; ⟨i, hi⟩
    refine ⟨fun j ↦ Classical.choose (hex j), fun i ↦ ?_⟩
    rw [hq i]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ?_, fun h ↦ h ▸ Classical.choose_spec (hex j)⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ _ hne) (Classical.choose_spec (hex j)) hj
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ Finset.univ.filter (fun j ↦ f j = i), ⟨fun i₁ i₂ hne ↦ ?_, ?_⟩, hf⟩
    · refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
      rw [Finset.mem_filter] at hj₁ hj₂
      exact hj₁.2.symm.trans hj₂.2
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨f j, rfl⟩

/-- Any aggregation of a probability distribution is again a probability distribution. -/
lemma IsAggregationOf.isProbDist {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hp : IsProbDist p) (hagg : IsAggregationOf p q) : IsProbDist q := by
  rcases hagg with ⟨part, hpart, hq⟩
  refine isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [hq i]
    exact Finset.sum_nonneg fun j _ ↦ hp.nonneg j
  · simp_rw [hq]
    rw [hpart.sum_parts, hp.sum_eq_one]

/-- When `q ∈ \mathcal{P}_m` is an aggregation of `p`, every part `part i` is nonempty. -/
lemma IsFinsetPartition.nonempty_of_isSortedPosSimplex {n m : ℕ} {p : Fin n → ℝ} {q : Fin m → ℝ}
    (hq : IsSortedPosSimplex q) {part : Fin m → Finset (Fin n)}
    (hagg : ∀ i : Fin m, q i = ∑ j ∈ part i, p j) (i : Fin m) : (part i).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have h0 : q i = 0 := by rw [hagg i, hemp, Finset.sum_empty]
  linarith [hq.pos i]

/-- Weak aggregation set (allowing unordered or zero-mass components while still forming a valid
`IsProbDist` aggregated from `p`). -/
def weakAggregationSet {n : ℕ} (p : Fin n → ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {q | IsProbDist q ∧ IsAggregationOf p q}

/-- Definitional unfolding of `weakAggregationSet`. -/
lemma weakAggregationSet_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) :
    weakAggregationSet p m = {q : Fin m → ℝ | IsProbDist q ∧ IsAggregationOf p q} := by
  unfold weakAggregationSet; rfl

/-- Membership characterization of `weakAggregationSet`. -/
@[simp, grind =]
lemma mem_weakAggregationSet_iff {n : ℕ} {p : Fin n → ℝ} {m : ℕ} {q : Fin m → ℝ} :
    q ∈ weakAggregationSet p m ↔ IsProbDist q ∧ IsAggregationOf p q := by
  unfold weakAggregationSet; rfl

/-- Canonical aggregation set $\mathcal{A}_m(p)$ of all $q \in \mathcal{P}_m$ that are
aggregations of $p$. -/
def aggregationSet {n : ℕ} (p : Fin n → ℝ) (m : ℕ) : Set (Fin m → ℝ) :=
  {q | IsSortedPosSimplex q ∧ IsAggregationOf p q}

/-- Definitional unfolding of `aggregationSet`. -/
lemma aggregationSet_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) :
    aggregationSet p m = {q : Fin m → ℝ | IsSortedPosSimplex q ∧ IsAggregationOf p q} := by
  unfold aggregationSet; rfl

/-- Membership characterization of `aggregationSet`. -/
@[simp, grind =]
lemma mem_aggregationSet_iff {n : ℕ} {p : Fin n → ℝ} {m : ℕ} {q : Fin m → ℝ} :
    q ∈ aggregationSet p m ↔ IsSortedPosSimplex q ∧ IsAggregationOf p q := by
  unfold aggregationSet; rfl

/-- Every element of `aggregationSet p m` lies in `weakAggregationSet p m`. -/
lemma aggregationSet_subset_weakAggregationSet {n : ℕ} (p : Fin n → ℝ) (m : ℕ) :
    aggregationSet p m ⊆ weakAggregationSet p m := fun _ hq ↦ ⟨hq.1.isProbDist, hq.2⟩

/-- Sorting a positive `weakAggregationSet` element decreasingly yields an element of
`aggregationSet`. -/
theorem exists_perm_mem_aggregationSet_of_pos {n m : ℕ} {p : Fin n → ℝ}
    {q : Fin m → ℝ} (hq_prob : IsProbDist q) (hq_pos : ∀ i : Fin m, 0 < q i)
    (hq_agg : IsAggregationOf p q) :
    ∃ σ : Equiv.Perm (Fin m), (q ∘ σ) ∈ aggregationSet p m := by
  let σ : Equiv.Perm (Fin m) := Tuple.sort (OrderDual.toDual ∘ q)
  have hanti : Antitone (q ∘ σ) := by
    intro i j hij
    exact Tuple.monotone_sort (OrderDual.toDual ∘ q) hij
  have hprob : IsProbDist (q ∘ σ) := hq_prob.comp_equiv σ
  have hpos' : ∀ i : Fin m, 0 < (q ∘ σ) i := fun i ↦ hq_pos (σ i)
  rcases hq_agg with ⟨part, ⟨hdisj, hunion⟩, hq_sum⟩
  refine ⟨σ, ⟨hprob, hanti, hpos'⟩, fun i ↦ part (σ i), ⟨fun i₁ i₂ hne ↦ ?_, ?_⟩,
    fun i ↦ hq_sum _⟩
  · exact hdisj (σ i₁) (σ i₂) fun heq ↦ hne (σ.injective heq)
  · ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hj : j ∈ Finset.univ.biUnion part := hunion ▸ Finset.mem_univ j
    rcases Finset.mem_biUnion.mp hj with ⟨i, _, hi⟩
    exact ⟨σ.symm i, by simpa using hi⟩

/-- For every `p ∈ \mathcal{P}_n` and `0 < m ≤ n`, `aggregationSet p m` is nonempty. -/
theorem exists_mem_aggregationSet {n m : ℕ} (hm₀ : 0 < m) (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : IsSortedPosSimplex p) : (aggregationSet p m).Nonempty := by
  let f : Fin n → Fin m := fun j ↦
    if h : j.1 < m then ⟨j.1, h⟩ else ⟨m - 1, Nat.sub_lt hm₀ zero_lt_one⟩
  let q : Fin m → ℝ := fun i ↦ ∑ j with f j = i, p j
  have hagg : IsAggregationOf p q := isAggregationOf_iff_exists_fun.mpr ⟨f, fun _ ↦ rfl⟩
  have hprob : IsProbDist q := hagg.isProbDist hp.isProbDist
  have hpos : ∀ i : Fin m, 0 < q i := by
    intro i
    have hmem :
        (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin n) ∈ Finset.univ.filter (fun j ↦ f j = i) := by
      simp [f, i.2]
    exact lt_of_lt_of_le (hp.pos _)
      (Finset.single_le_sum (fun j _ ↦ hp.nonneg j) hmem)
  obtain ⟨σ, hmem⟩ := exists_perm_mem_aggregationSet_of_pos hprob hpos hagg
  exact ⟨q ∘ σ, hmem⟩

/-- `aggregationSet p m` is finite because it is parametrized by partitions of `Fin n`. -/
theorem finite_aggregationSet {n : ℕ} (p : Fin n → ℝ) (m : ℕ) : (aggregationSet p m).Finite := by
  let Φ : (Fin m → Finset (Fin n)) → (Fin m → ℝ) := fun part i ↦ ∑ j ∈ part i, p j
  have hsub : aggregationSet p m ⊆ Set.range Φ := by
    rintro q ⟨_, part, _, hq⟩
    exact ⟨part, (funext hq).symm⟩
  exact (Set.finite_range Φ).subset hsub

/-! ### Section 2: Base-2 Relative Entropy, Shannon Entropy, Lower Bound, and $OPT$ -/

/-- Base-2 Kullback–Leibler divergence $D(q \Vert p) = \sum_{i=1}^m q_i \log_2 (q_i / p_i)$ for
`q : Fin m → ℝ` and `p : Fin n → ℝ` (`m ≤ n`), built on `InformationTheory.discreteKLDiv`. -/
noncomputable def klDivBase2 {m n : ℕ} (hm : m ≤ n) (q : Fin m → ℝ) (p : Fin n → ℝ) : ℝ :=
  discreteKLDiv q (fun i ↦ p (Fin.castLE hm i)) / Real.log 2

/-- Definitional unfolding of `klDivBase2`. -/
lemma klDivBase2_def {m n : ℕ} (hm : m ≤ n) (q : Fin m → ℝ) (p : Fin n → ℝ) :
    klDivBase2 hm q p = discreteKLDiv q (fun i ↦ p (Fin.castLE hm i)) / Real.log 2 := by
  unfold klDivBase2; rfl

/-- Sum formula for `klDivBase2` in terms of `Real.logb 2`. -/
lemma klDivBase2_eq_sum {m n : ℕ} (hm : m ≤ n) (q : Fin m → ℝ) (p : Fin n → ℝ) :
    klDivBase2 hm q p = ∑ i : Fin m, q i * Real.logb 2 (q i / p (Fin.castLE hm i)) := by
  rw [klDivBase2_def, discreteKLDiv_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.logb, mul_div_assoc]

/-- Nonnegativity of `klDivBase2` on probability distributions with matched support. -/
lemma klDivBase2_nonneg {m n : ℕ} (hm : m ≤ n) {q : Fin m → ℝ} {p : Fin n → ℝ}
    (hq : IsProbDist q) (hp₀ : ∀ i : Fin m, 0 ≤ p (Fin.castLE hm i))
    (hp₁ : ∑ i : Fin m, p (Fin.castLE hm i) ≤ 1)
    (hsupp : ∀ i : Fin m, p (Fin.castLE hm i) = 0 → q i = 0) :
    0 ≤ klDivBase2 hm q p := by
  rw [klDivBase2_def]
  have hkl := discreteKLDiv_nonneg_of_sum_le hq.nonneg hp₀ (hp₁.trans_eq hq.sum_eq_one.symm) hsupp
  exact div_nonneg hkl (Real.log_pos one_lt_two).le

/-- Specializing `klDivBase2` to matching dimension `m = n`. -/
@[simp]
lemma klDivBase2_self_dim {m : ℕ} (q p : Fin m → ℝ) :
    klDivBase2 le_rfl q p = discreteKLDiv q p / Real.log 2 := by
  rw [klDivBase2_def]
  rfl

/-- Base-2 Shannon entropy $H_2(p) = \sum_{x} p(x) \log_2(1 / p(x))$. -/
noncomputable def shannonEntropyBase2 {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x : X, p x * Real.logb 2 (1 / p x)

/-- Definitional unfolding of `shannonEntropyBase2`. -/
lemma shannonEntropyBase2_def {X : Type*} [Fintype X] (p : X → ℝ) :
    shannonEntropyBase2 p = ∑ x : X, p x * Real.logb 2 (1 / p x) := by
  unfold shannonEntropyBase2; rfl

private lemma shannonEntropyBase2_eq_pmfEntropyBase {m : ℕ} {q : Fin m → ℝ}
    (hq : IsProbDist q) : shannonEntropyBase2 q = pmfEntropyBase 2 hq.toPMF := by
  rw [shannonEntropyBase2_def, pmfEntropyBase_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hq.toReal_toPMF_apply, Nat.cast_ofNat, Real.negMulLog, Real.logb, one_div, Real.log_inv]
  ring

/-- Base-2 cross-entropy decomposition
`D(q \Vert p) = \sum q_i \log_2(1/p_i) - shannonEntropyBase2 q`. -/
lemma klDivBase2_eq_cross_sub_entropy {m n : ℕ} (hm : m ≤ n) {q : Fin m → ℝ} {p : Fin n → ℝ}
    (hq : ∀ i : Fin m, 0 ≤ q i) (hp : ∀ i : Fin m, 0 < p (Fin.castLE hm i)) :
    klDivBase2 hm q p =
      (∑ i : Fin m, q i * Real.logb 2 (1 / p (Fin.castLE hm i))) - shannonEntropyBase2 q := by
  rw [klDivBase2_eq_sum, shannonEntropyBase2_def, sub_eq_add_neg, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (hq i).eq_or_lt with hq0 | hq_pos
  · simp [← hq0]
  · have hpi := hp i
    rw [Real.logb_div hq_pos.ne' hpi.ne', Real.logb_div one_ne_zero hpi.ne', Real.logb_one,
      zero_sub, Real.logb_div one_ne_zero hq_pos.ne', Real.logb_one, zero_sub]
    ring

/-- Uniqueness of uniform maximum entropy in base 2:
`shannonEntropyBase2 q = \log_2 m` iff `q_i = 1 / m` for all `i`. -/
theorem shannonEntropyBase2_eq_logb_iff {m : ℕ} (hm : 0 < m) {q : Fin m → ℝ} (hq : IsProbDist q) :
    shannonEntropyBase2 q = Real.logb 2 m ↔ ∀ i : Fin m, q i = 1 / (m : ℝ) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [shannonEntropyBase2_eq_pmfEntropyBase hq, pmfEntropyBase_def, Real.logb,
    Nat.cast_ofNat, div_left_inj₀ hlog2.ne']
  have hiff := pmfShannonEntropyReal_eq_log_card_iff hq.toPMF
  simp only [Fintype.card_fin, PMF.ext_iff] at hiff
  rw [← pmfShannonEntropyReal_def, hiff]
  constructor
  · intro h i
    have hi := congrArg ENNReal.toReal (h i)
    rw [hq.toReal_toPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast] at hi
    simpa [one_div] using hi
  · intro h i
    have h1 : (hq.toPMF i).toReal = (PMF.uniformFintype (Fin m) i).toReal := by
      rw [hq.toReal_toPMF_apply, PMF.uniformFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
      exact h i
    exact (ENNReal.toReal_eq_toReal_iff' (hq.toPMF.apply_ne_top i)
      ((PMF.uniformFintype (Fin m)).apply_ne_top i)).mp h1

/-- Normalized prefix distribution $lb(p) \in \mathcal{P}_m$ with
$lb(p)_i = p_i / \sum_{j=1}^m p_j$. -/
noncomputable def lowerBoundDist {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : Fin m → ℝ :=
  fun i ↦ p (Fin.castLE hm i) / (∑ j : Fin m, p (Fin.castLE hm j))

/-- Definitional unfolding of `lowerBoundDist`. -/
lemma lowerBoundDist_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    lowerBoundDist p m hm =
      fun i ↦ p (Fin.castLE hm i) / (∑ j : Fin m, p (Fin.castLE hm j)) := by
  unfold lowerBoundDist; rfl

/-- Pointwise evaluation of `lowerBoundDist`. -/
@[simp, grind =]
lemma lowerBoundDist_apply {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    lowerBoundDist p m hm i = p (Fin.castLE hm i) / (∑ j : Fin m, p (Fin.castLE hm j)) := by
  unfold lowerBoundDist; rfl

/-- For `p ∈ \mathcal{P}_n` and `0 < m ≤ n`, `lowerBoundDist p m hm` lies in `\mathcal{P}_m`. -/
theorem lowerBoundDist_mem_sortedPosSimplexSet {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) :
    lowerBoundDist p m hm ∈ sortedPosSimplexSet m := by
  have hS : 0 < ∑ j : Fin m, p (Fin.castLE hm j) := hp.prefixSum_pos hm₀ hm
  refine ⟨isProbDist_iff.mpr ⟨fun i ↦ div_nonneg (hp.nonneg _) hS.le, ?_⟩, fun i j hij ↦ ?_,
    fun i ↦ div_pos (hp.pos _) hS⟩
  · simp only [lowerBoundDist_apply, ← Finset.sum_div, div_self hS.ne']
  · exact div_le_div_of_nonneg_right (hp.antitone hij) hS.le

/-- Exact divergence identity $D(lb(p) \Vert p) = -\log_2\bigl(\sum_{i=1}^m p_i\bigr)$. -/
theorem klDivBase2_lowerBoundDist {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) :
    klDivBase2 hm (lowerBoundDist p m hm) p = -Real.logb 2 (∑ i : Fin m, p (Fin.castLE hm i)) := by
  set S := ∑ i : Fin m, p (Fin.castLE hm i)
  have hS : 0 < S := hp.prefixSum_pos hm₀ hm
  have hsum_lb : ∑ i : Fin m, lowerBoundDist p m hm i = 1 :=
    (lowerBoundDist_mem_sortedPosSimplexSet hm₀ hm hp).sum_eq_one
  rw [klDivBase2_eq_sum]
  have hterm : ∀ i : Fin m,
      lowerBoundDist p m hm i * Real.logb 2 (lowerBoundDist p m hm i / p (Fin.castLE hm i)) =
        lowerBoundDist p m hm i * (-Real.logb 2 S) := fun i ↦ by
    have hpi : p (Fin.castLE hm i) ≠ 0 := (hp.pos _).ne'
    rw [lowerBoundDist_apply, div_div_cancel_left₀ hpi, Real.logb_inv]
  simp_rw [hterm, ← Finset.sum_mul, hsum_lb, one_mul]

/-- **Lemma 1**: for any `p ∈ \mathcal{P}_n`, `m < n`, and
`q ∈ \mathcal{P}_m` (or any probability distribution `q` on `Fin m`),
`D(q \Vert p) ≥ D(lb(p) \Vert p) = -\log_2(\sum_{i=1}^m p_i)`. -/
theorem lemma1_lowerBound {m n : ℕ} (hm : m < n) {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n)
    {q : Fin m → ℝ} (hq : IsProbDist q) :
    klDivBase2 hm.le (lowerBoundDist p m hm.le) p ≤ klDivBase2 hm.le q p ∧
      klDivBase2 hm.le (lowerBoundDist p m hm.le) p =
        -Real.logb 2 (∑ i : Fin m, p (Fin.castLE hm.le i)) := by
  have hm₀ : 0 < m := Fin.pos_iff_nonempty.mpr hq.nonempty
  have hid := klDivBase2_lowerBoundDist hm₀ hm.le hp
  refine ⟨?_, hid⟩
  rw [hid, klDivBase2_def, Real.logb, ← neg_div]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos one_lt_two).le
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr hq.nonempty
  have hls := sum_mul_log_div_le huniv (fun i _ ↦ hq.nonneg i) (fun i _ ↦ hp.pos (i.castLE hm.le))
  rw [hq.sum_eq_one, one_mul, one_div, Real.log_inv] at hls
  rwa [discreteKLDiv_eq_sum]

/-- Optimal achievable divergence $OPT = \inf_{q \in \mathcal{A}_m(p)} D(q \Vert p)$. -/
noncomputable def optDiv {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) : ℝ :=
  sInf ((fun q ↦ klDivBase2 hm q p) '' aggregationSet p m)

/-- Definitional unfolding of `optDiv`. -/
lemma optDiv_def {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (hm : m ≤ n) :
    optDiv p m hm = sInf ((fun q ↦ klDivBase2 hm q p) '' aggregationSet p m) := by
  unfold optDiv; rfl

private lemma bddBelow_aggDivImage {m n : ℕ} (hm : m ≤ n) {p : Fin n → ℝ}
    (hp : p ∈ sortedPosSimplexSet n) :
    BddBelow ((fun q ↦ klDivBase2 hm q p) '' aggregationSet p m) :=
  ⟨0, by
    rintro _ ⟨q, hq, rfl⟩
    exact klDivBase2_nonneg hm hq.1.isProbDist (fun i ↦ hp.nonneg _)
      (hp.prefixSum_le_one hm) (fun i h0 ↦ absurd h0 (hp.pos _).ne')⟩

/-- Upper bound on `optDiv`: every `q ∈ \mathcal{A}_m(p)` satisfies `OPT ≤ D(q \Vert p)`. -/
lemma optDiv_le_of_mem {m n : ℕ} (hm : m ≤ n) {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n)
    {q : Fin m → ℝ} (hq : q ∈ aggregationSet p m) :
    optDiv p m hm ≤ klDivBase2 hm q p :=
  csInf_le (bddBelow_aggDivImage hm hp) ⟨q, hq, rfl⟩

/-- Lower bound on `optDiv` from Lemma 1: for `p ∈ \mathcal{P}_n` and `0 < m < n`,
`D(lb(p) \Vert p) ≤ OPT`. -/
theorem lowerBoundDist_le_optDiv {m n : ℕ} (hm₀ : 0 < m) (hm : m < n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) :
    klDivBase2 hm.le (lowerBoundDist p m hm.le) p ≤ optDiv p m hm.le := by
  have hne : ((fun q ↦ klDivBase2 hm.le q p) '' aggregationSet p m).Nonempty :=
    (exists_mem_aggregationSet hm₀ hm.le hp).image _
  refine le_csInf hne ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (lemma1_lowerBound hm hp hq.1.isProbDist).1

/-- Attainment of the minimum in Problem 1: for every `p ∈ \mathcal{P}_n` and `0 < m ≤ n`, there
exists `q* ∈ \mathcal{A}_m(p)` attaining `D(q* \Vert p) = OPT`. -/
theorem optDiv_attained {m n : ℕ} (hm₀ : 0 < m) (hm : m ≤ n)
    {p : Fin n → ℝ} (hp : p ∈ sortedPosSimplexSet n) :
    ∃ q ∈ aggregationSet p m, klDivBase2 hm q p = optDiv p m hm := by
  classical
  have hfin : (aggregationSet p m).Finite := finite_aggregationSet p m
  have hne : (hfin.toFinset).Nonempty := by
    obtain ⟨q, hq⟩ := exists_mem_aggregationSet hm₀ hm hp
    exact ⟨q, hfin.mem_toFinset.mpr hq⟩
  obtain ⟨q₀, hq₀_fin, hq₀_min⟩ :=
    Finset.exists_min_image hfin.toFinset (fun q ↦ klDivBase2 hm q p) hne
  have hq₀ : q₀ ∈ aggregationSet p m := hfin.mem_toFinset.mp hq₀_fin
  have hle : klDivBase2 hm q₀ p ≤ optDiv p m hm := by
    refine le_csInf ((exists_mem_aggregationSet hm₀ hm hp).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hq₀_min q (hfin.mem_toFinset.mpr hq)
  exact ⟨q₀, hq₀, le_antisymm hle (optDiv_le_of_mem hm hp hq₀)⟩

end Papers.arxiv_2407_16352
