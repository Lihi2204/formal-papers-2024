module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhefan Li, Pingyi Fan, "Multi-answer
   Constrained Optimal Querying: Maximum Information Gain Coding", arXiv:2405.16753 (v1),
   https://arxiv.org/abs/2405.16753v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Answer Partitions, Subset Probabilities, and Partition Entropy

Formalizes the foundational query and partition definitions of Li and Fan
(`arXiv:2405.16753v1`, Section III-A, Definitions 1--5) on finite probability spaces `PMF X`:
pairwise disjoint $D$-tuples of subsets, $D$-ary partitions of a subset $V \subseteq X$,
total subset probability $p(U)$, partition entropy $H(S)$, optimal partitions, existence of
optimal partitions over nonempty finite query families, and strict concavity exchange lemmas.

## Main declarations
- `IsDisjointTuple`, `DPartition`, `DPartition.restrict`, `DPartition.swapMove`,
  `DPartition.answer`
- `subsetProb`, `partitionEntropy`, `partitionEntropyBase`,
  `partitionEntropy_eq_pmfShannonEntropyReal_answer`
- `IsOptimalPartition`, `IsOptimalUnconstrainedPartition`,
  `exists_isOptimalPartition_of_nonempty`, `exists_isOptimalUnconstrainedPartition`
- `negMulLog_add_lt`, `negMulLog_add_sub_gt`,
  `IsOptimalUnconstrainedPartition.exists_two_pos_parts`,
  `IsOptimalUnconstrainedPartition.prob_sub_le_of_subset`

## Source correspondence
In `MIGC.tex` (`arXiv:2405.16753v1`, Section III-A):
- Definition 1 (`MIGC.tex:260-262`): `IsDisjointTuple`
- Definition 2 (`MIGC.tex:266-268`): `DPartition`, `DPartition.restrict`
- Definition 3 (`MIGC.tex:270-275`): `subsetProb`, `subsetProb_eq_measureReal`
- Definition 4 (`MIGC.tex:277-282`): `partitionEntropy`, `partitionEntropyBase`
- Definition 5 (`MIGC.tex:284-286`): `IsOptimalPartition`, `IsOptimalUnconstrainedPartition`

## Formalization Notes
None in Section III-A.
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2405_16753

section Definitions

variable {X : Type*} {D : ℕ}

/-- A $D$-tuple of subsets of `X` whose parts are pairwise disjoint (Definition 1). -/
def IsDisjointTuple (U : Fin D → Finset X) : Prop :=
  Pairwise fun j q ↦ Disjoint (U j) (U q)

/-- Definitional unfolding of `IsDisjointTuple`. -/
lemma isDisjointTuple_def (U : Fin D → Finset X) :
    IsDisjointTuple U = Pairwise fun j q ↦ Disjoint (U j) (U q) := by rfl

/-- Equivalence characterization of `IsDisjointTuple`. -/
@[simp, grind =] lemma isDisjointTuple_iff {U : Fin D → Finset X} :
    IsDisjointTuple U ↔ Pairwise fun j q ↦ Disjoint (U j) (U q) := by rfl

/-- An ordered $D$-ary partition of a finite set `V : Finset X`, allowing empty parts
(Definition 2). -/
@[ext]
structure DPartition (D : ℕ) (V : Finset X) where
  /-- The $D$ indexed subsets forming the partition. -/
  parts : Fin D → Finset X
  /-- An element belongs to `V` if and only if it lies in some indexed part. -/
  mem_iff : ∀ x : X, x ∈ V ↔ ∃ j : Fin D, x ∈ parts j
  /-- Distinct indices correspond to disjoint subsets. -/
  disjoint : Pairwise fun j q ↦ Disjoint (parts j) (parts q)

namespace DPartition

/-- Construct a `DPartition D V` from a `biUnion` equality and pairwise disjointness. -/
def ofBiUnion [DecidableEq X] {V : Finset X} (parts : Fin D → Finset X)
    (hunion : Finset.univ.biUnion parts = V)
    (hdisj : Pairwise fun j q ↦ Disjoint (parts j) (parts q)) : DPartition D V where
  parts := parts
  mem_iff x := by
    rw [← hunion, Finset.mem_biUnion]
    simp
  disjoint := hdisj

/-- Pointwise evaluation of `DPartition.ofBiUnion`. -/
@[simp, grind =] lemma ofBiUnion_parts [DecidableEq X] {V : Finset X} (parts : Fin D → Finset X)
    (hunion : Finset.univ.biUnion parts = V)
    (hdisj : Pairwise fun j q ↦ Disjoint (parts j) (parts q)) (j : Fin D) :
    (ofBiUnion parts hunion hdisj).parts j = parts j := by rfl

/-- The `biUnion` of the parts of a `DPartition D V` equals `V`. -/
@[simp] lemma biUnion_parts [DecidableEq X] {V : Finset X} (S : DPartition D V) :
    Finset.univ.biUnion S.parts = V := by
  ext x
  rw [Finset.mem_biUnion, S.mem_iff]
  simp

/-- The parts of a `DPartition` form a disjoint $D$-tuple. -/
lemma isDisjointTuple {V : Finset X} (S : DPartition D V) :
    IsDisjointTuple S.parts := S.disjoint

/-- Every part of a `DPartition D V` is a subset of `V`. -/
lemma parts_subset {V : Finset X} (S : DPartition D V) (j : Fin D) :
    S.parts j ⊆ V := fun x hx ↦ (S.mem_iff x).mpr ⟨j, hx⟩

/-- Restrict a $D$-ary partition of `V` to any subset `W ⊆ V`. -/
def restrict [DecidableEq X] {V : Finset X} (S : DPartition D V) (W : Finset X)
    (hWV : W ⊆ V) : DPartition D W where
  parts j := S.parts j ∩ W
  mem_iff x := by
    simp only [Finset.mem_inter]
    constructor
    · intro hxW
      obtain ⟨j, hxj⟩ := (S.mem_iff x).mp (hWV hxW)
      exact ⟨j, hxj, hxW⟩
    · rintro ⟨_, _, hxW⟩
      exact hxW
  disjoint j q hjq := (S.disjoint hjq).mono Finset.inter_subset_left Finset.inter_subset_left

/-- Pointwise evaluation of `DPartition.restrict`. -/
@[simp, grind =] lemma restrict_parts [DecidableEq X] {V : Finset X} (S : DPartition D V)
    (W : Finset X) (hWV : W ⊆ V) (j : Fin D) :
    (S.restrict W hWV).parts j = S.parts j ∩ W := by rfl

/-- Move a subset `A ⊆ S.parts r` from part `r` into a distinct part `s` (`r ≠ s`). -/
def swapMove [DecidableEq X] {V : Finset X} (S : DPartition D V) {r s : Fin D} (hrs : r ≠ s)
    {A : Finset X} (hA : A ⊆ S.parts r) : DPartition D V where
  parts j := if j = r then S.parts r \ A else if j = s then S.parts s ∪ A else S.parts j
  mem_iff x := by
    constructor
    · intro hxV
      obtain ⟨j, hxj⟩ := (S.mem_iff x).mp hxV
      by_cases hjr : j = r
      · subst hjr
        by_cases hxA : x ∈ A
        · exact ⟨s, by simp [hrs.symm, Finset.mem_union, hxA]⟩
        · exact ⟨j, by simp [hxj, hxA]⟩
      · refine ⟨j, ?_⟩
        by_cases hjs : j = s
        · subst hjs; simp [hrs.symm, hxj]
        · simp [hjr, hjs, hxj]
    · rintro ⟨j, hxj⟩
      split_ifs at hxj with hjr hjs
      · exact S.parts_subset r (Finset.sdiff_subset hxj)
      · rcases Finset.mem_union.mp hxj with hxs | hxA
        · exact S.parts_subset s hxs
        · exact S.parts_subset r (hA hxA)
      · exact S.parts_subset j hxj
  disjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hdisj := fun {a b : Fin D} (hab : a ≠ b) ↦ Finset.disjoint_left.mp (S.disjoint hab)
    split_ifs at hxi with hir his <;> split_ifs at hxj with hjr hjs
    · exact hij (hir.trans hjr.symm)
    · rw [Finset.mem_sdiff] at hxi
      rw [Finset.mem_union] at hxj
      rcases hxj with hxs | hxA
      · exact hdisj (hir.symm ▸ hjs.symm ▸ hij) hxi.1 hxs
      · exact hxi.2 hxA
    · rw [Finset.mem_sdiff] at hxi
      exact hdisj (hir.symm ▸ hij) hxi.1 hxj
    · rw [Finset.mem_union] at hxi
      rw [Finset.mem_sdiff] at hxj
      rcases hxi with hxs | hxA
      · exact hdisj (his.symm ▸ hjr.symm ▸ hij) hxs hxj.1
      · exact hxj.2 hxA
    · exact hij (his.trans hjs.symm)
    · rw [Finset.mem_union] at hxi
      rcases hxi with hxs | hxA
      · exact hdisj (his.symm ▸ hij) hxs hxj
      · exact hdisj (fun h ↦ hjr h.symm) (hA hxA) hxj
    · rw [Finset.mem_sdiff] at hxj
      exact hdisj (hjr.symm ▸ hij) hxi hxj.1
    · rw [Finset.mem_union] at hxj
      rcases hxj with hxs | hxA
      · exact hdisj (hjs.symm ▸ hij) hxi hxs
      · exact hdisj hir hxi (hA hxA)
    · exact hdisj hij hxi hxj

/-- Evaluation of `DPartition.swapMove` at each index. -/
@[simp, grind =] lemma swapMove_parts [DecidableEq X] {V : Finset X} (S : DPartition D V)
    {r s : Fin D} (hrs : r ≠ s) {A : Finset X} (hA : A ⊆ S.parts r) (j : Fin D) :
    (S.swapMove hrs hA).parts j =
      if j = r then S.parts r \ A else if j = s then S.parts s ∪ A else S.parts j := by rfl

/-- On a `DPartition D V`, every element of `V` lies in a unique part `j : Fin D`. -/
lemma existsUnique_mem_parts {V : Finset X} (S : DPartition D V) {x : X} (hx : x ∈ V) :
    ∃! j : Fin D, x ∈ S.parts j := by
  obtain ⟨j, hxj⟩ := (S.mem_iff x).mp hx
  refine ⟨j, hxj, fun q hxq ↦ ?_⟩
  by_contra hqj
  exact (Finset.disjoint_left.mp (S.disjoint hqj)) hxq hxj

/-- Answer map `X → Fin D` induced by a global partition `S : DPartition D Finset.univ`. -/
def answer [Fintype X] (S : DPartition D (Finset.univ : Finset X)) (x : X) : Fin D :=
  Classical.choose (S.existsUnique_mem_parts (Finset.mem_univ x))

/-- Unfolding formula for `DPartition.answer`. -/
lemma answer_def [Fintype X] (S : DPartition D (Finset.univ : Finset X)) (x : X) :
    S.answer x = Classical.choose (S.existsUnique_mem_parts (Finset.mem_univ x)) := by rfl

/-- Each `x : X` belongs to the part `S.parts (S.answer x)`. -/
@[simp] lemma mem_parts_answer [Fintype X]
    (S : DPartition D (Finset.univ : Finset X)) (x : X) : x ∈ S.parts (S.answer x) := by
  rw [answer_def]
  exact (Classical.choose_spec (S.existsUnique_mem_parts (Finset.mem_univ x))).1

/-- Equivalence characterizing `S.answer x = j` as `x ∈ S.parts j`. -/
@[simp] lemma answer_eq_iff [Fintype X]
    (S : DPartition D (Finset.univ : Finset X)) (x : X) (j : Fin D) :
    S.answer x = j ↔ x ∈ S.parts j := by
  refine ⟨fun h ↦ h ▸ S.mem_parts_answer x, fun hxj ↦ ?_⟩
  rw [answer_def]
  exact ((Classical.choose_spec (S.existsUnique_mem_parts (Finset.mem_univ x))).2 j hxj).symm

/-- For `0 < D`, `DPartition D V` is nonempty (putting all of `V` in part `0`). -/
instance instNonempty [NeZero D] (V : Finset X) : Nonempty (DPartition D V) := by
  classical
  exact ⟨{
    parts := fun j ↦ if j = 0 then V else ∅
    mem_iff x := by
      constructor
      · intro hxV
        exact ⟨0, by simp [hxV]⟩
      · rintro ⟨j, hj⟩
        split_ifs at hj with h0
        · exact hj
        · simp at hj
    disjoint := fun i j hij ↦ by
      dsimp only
      split_ifs with hi hj
      · exact False.elim (hij (hi.trans hj.symm))
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _ }⟩

/-- When `X` is finite, `DPartition D V` is finite. -/
instance instFinite [Finite X] (V : Finset X) : Finite (DPartition D V) :=
  Finite.of_injective (fun S : DPartition D V ↦ S.parts) fun _ _ h ↦ DPartition.ext h

end DPartition

/-- Total probability $p(U) = \sum_{x \in U} p(x)$ of a subset `U : Finset X` under `p : PMF X`
(Definition 3). -/
def subsetProb (p : PMF X) (U : Finset X) : ℝ :=
  ∑ x ∈ U, (p x).toReal

/-- Definitional unfolding of `subsetProb`. -/
lemma subsetProb_def (p : PMF X) (U : Finset X) :
    subsetProb p U = ∑ x ∈ U, (p x).toReal := by rfl

/-- Total probability of the empty subset is zero. -/
@[simp, grind =] lemma subsetProb_empty (p : PMF X) : subsetProb p ∅ = 0 := by
  simp [subsetProb_def]

/-- Total probability of a singleton subset `{x}` is `(p x).toReal`. -/
@[simp, grind =] lemma subsetProb_singleton (p : PMF X) (x : X) :
    subsetProb p {x} = (p x).toReal := by
  simp [subsetProb_def]

/-- Total probability is always nonnegative. -/
lemma subsetProb_nonneg (p : PMF X) (U : Finset X) : 0 ≤ subsetProb p U := by
  rw [subsetProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Total probability of the full ground set `Finset.univ` is `1`. -/
@[simp, grind =] lemma subsetProb_univ [Fintype X] (p : PMF X) :
    subsetProb p Finset.univ = 1 := by
  rw [subsetProb_def]
  exact p.sum_toReal_eq_one

/-- Total probability is additive on disjoint finsets. -/
lemma subsetProb_union_of_disjoint [DecidableEq X] (p : PMF X) {U V : Finset X}
    (hUV : Disjoint U V) : subsetProb p (U ∪ V) = subsetProb p U + subsetProb p V := by
  rw [subsetProb_def, subsetProb_def, subsetProb_def, Finset.sum_union hUV]

/-- Total probability is monotone with respect to subset inclusion. -/
lemma subsetProb_mono (p : PMF X) {U V : Finset X} (hUV : U ⊆ V) :
    subsetProb p U ≤ subsetProb p V := by
  rw [subsetProb_def, subsetProb_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hUV fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- Total probability of a difference `U \ A` when `A ⊆ U`. -/
lemma subsetProb_sdiff [DecidableEq X] (p : PMF X) {A U : Finset X} (hAU : A ⊆ U) :
    subsetProb p (U \ A) = subsetProb p U - subsetProb p A := by
  rw [subsetProb_def, subsetProb_def, subsetProb_def, Finset.sum_sdiff_eq_sub hAU]

/-- Total probability is at most `1`. -/
lemma subsetProb_le_one [Finite X] (p : PMF X) (U : Finset X) : subsetProb p U ≤ 1 := by
  have _ : Fintype X := Fintype.ofFinite X
  have h := subsetProb_mono p (Finset.subset_univ U)
  rwa [subsetProb_univ] at h

/-- Bridge between `subsetProb p U` and the pushforward measure real value
`(p.toMeasure U).real`. -/
lemma subsetProb_eq_measureReal [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) (U : Finset X) : subsetProb p U = p.toMeasure.real (U : Set X) := by
  classical
  rw [subsetProb_def, MeasureTheory.Measure.real, p.toMeasure_apply_finset U,
    ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]

/-- If `U` is nonempty and all symbols in `U` have nonzero probability, `0 < subsetProb p U`. -/
lemma subsetProb_pos_of_nonempty {p : PMF X} {U : Finset X} (hU : U.Nonempty)
    (hp : ∀ x ∈ U, p x ≠ 0) : 0 < subsetProb p U := by
  rw [subsetProb_def]
  obtain ⟨x, hxU⟩ := hU
  have hxpos : 0 < (p x).toReal := ENNReal.toReal_pos (hp x hxU) (p.apply_ne_top x)
  exact hxpos.trans_le (Finset.single_le_sum (fun y _ ↦ ENNReal.toReal_nonneg) hxU)

/-- Sum of `subsetProb p` over the parts of a `DPartition D V` equals `subsetProb p V`. -/
lemma sum_subsetProb_parts (p : PMF X) {V : Finset X} (S : DPartition D V) :
    ∑ j : Fin D, subsetProb p (S.parts j) = subsetProb p V := by
  classical
  simp only [subsetProb_def]
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ S.disjoint hij), S.biUnion_parts]

/-- Pushforward mass `(p.map S.answer j).toReal` equals `subsetProb p (S.parts j)`. -/
lemma map_answer_toReal [Fintype X] (p : PMF X)
    (S : DPartition D (Finset.univ : Finset X)) (j : Fin D) :
    (p.map S.answer j).toReal = subsetProb p (S.parts j) := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact p.apply_ne_top x; exact ENNReal.zero_ne_top], subsetProb_def]
  have hfilt : S.parts j = Finset.univ.filter (· ∈ S.parts j) := by ext x; simp
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S.parts j
  · have hax : j = S.answer x := ((S.answer_eq_iff x j).mpr hx).symm
    simp [hax]
  · have hax : j ≠ S.answer x := fun h ↦ hx ((S.answer_eq_iff x j).mp h.symm)
    simp [hax, hx]

/-- Entropy $H(S) = -\sum_{j=1}^D p(U_j) \log p(U_j)$ of a $D$-ary partition `S`
(Definition 4). -/
def partitionEntropy (p : PMF X) {V : Finset X} (S : DPartition D V) : ℝ :=
  ∑ j : Fin D, Real.negMulLog (subsetProb p (S.parts j))

/-- Definitional unfolding of `partitionEntropy`. -/
lemma partitionEntropy_def (p : PMF X) {V : Finset X} (S : DPartition D V) :
    partitionEntropy p S = ∑ j : Fin D, Real.negMulLog (subsetProb p (S.parts j)) := by rfl

/-- Base-$D$ partition entropy $H_D(S) = H(S) / \log D$. -/
def partitionEntropyBase (p : PMF X) {V : Finset X} (S : DPartition D V) : ℝ :=
  partitionEntropy p S / Real.log D

/-- Definitional unfolding of `partitionEntropyBase`. -/
lemma partitionEntropyBase_def (p : PMF X) {V : Finset X} (S : DPartition D V) :
    partitionEntropyBase p S = partitionEntropy p S / Real.log D := by rfl

/-- Partition entropy is nonnegative for any `DPartition D V`. -/
lemma partitionEntropy_nonneg [Finite X] (p : PMF X) {V : Finset X} (S : DPartition D V) :
    0 ≤ partitionEntropy p S := by
  rw [partitionEntropy_def]
  exact Finset.sum_nonneg fun _ _ ↦
    Real.negMulLog_nonneg (subsetProb_nonneg p _) (subsetProb_le_one p _)

/-- Partition entropy of a global partition `S` equals the Shannon entropy of `p.map S.answer`. -/
theorem partitionEntropy_eq_pmfShannonEntropyReal_answer [Fintype X] (p : PMF X)
    (S : DPartition D (Finset.univ : Finset X)) :
    partitionEntropy p S = InformationTheory.pmfShannonEntropyReal (p.map S.answer) := by
  rw [partitionEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_answer_toReal]

/-- A partition `S_star ∈ A` of `V` is optimal relative to query family `A` if
`H(S) ≤ H(S_star)` for every `S ∈ A` (Definition 5). -/
def IsOptimalPartition (p : PMF X) {V : Finset X}
    (A : Set (DPartition D V)) (S_star : DPartition D V) : Prop :=
  S_star ∈ A ∧ ∀ S ∈ A, partitionEntropy p S ≤ partitionEntropy p S_star

/-- Definitional unfolding of `IsOptimalPartition`. -/
lemma isOptimalPartition_def (p : PMF X) {V : Finset X}
    (A : Set (DPartition D V)) (S_star : DPartition D V) :
    IsOptimalPartition p A S_star =
      (S_star ∈ A ∧ ∀ S ∈ A, partitionEntropy p S ≤ partitionEntropy p S_star) := by rfl

/-- Equivalence characterization of `IsOptimalPartition`. -/
@[simp, grind =] lemma isOptimalPartition_iff (p : PMF X) {V : Finset X}
    {A : Set (DPartition D V)} {S_star : DPartition D V} :
    IsOptimalPartition p A S_star ↔
      S_star ∈ A ∧ ∀ S ∈ A, partitionEntropy p S ≤ partitionEntropy p S_star := by
  rw [isOptimalPartition_def]

/-- An unconstrained partition `S_star : DPartition D V` is optimal if it maximizes
`partitionEntropy p` over all `D`-ary partitions of `V` (Definition 5). -/
def IsOptimalUnconstrainedPartition (p : PMF X) {V : Finset X}
    (S_star : DPartition D V) : Prop :=
  ∀ S : DPartition D V, partitionEntropy p S ≤ partitionEntropy p S_star

/-- Definitional unfolding of `IsOptimalUnconstrainedPartition`. -/
lemma isOptimalUnconstrainedPartition_def (p : PMF X) {V : Finset X}
    (S_star : DPartition D V) :
    IsOptimalUnconstrainedPartition p S_star =
      (∀ S : DPartition D V, partitionEntropy p S ≤ partitionEntropy p S_star) := by rfl

/-- Equivalence characterization of `IsOptimalUnconstrainedPartition`. -/
@[simp, grind =] lemma isOptimalUnconstrainedPartition_iff (p : PMF X) {V : Finset X}
    {S_star : DPartition D V} :
    IsOptimalUnconstrainedPartition p S_star ↔
      ∀ S : DPartition D V, partitionEntropy p S ≤ partitionEntropy p S_star := by
  rw [isOptimalUnconstrainedPartition_def]

/-- Unconstrained optimality coincides with optimality over `Set.univ`. -/
lemma isOptimalPartition_univ_iff (p : PMF X) {V : Finset X} (S_star : DPartition D V) :
    IsOptimalPartition p Set.univ S_star ↔ IsOptimalUnconstrainedPartition p S_star := by
  simp

/-- Any nonempty query family `A : Set (DPartition D V)` admits an optimal partition when `X` is
finite. -/
theorem exists_isOptimalPartition_of_nonempty [Finite X] (p : PMF X) {V : Finset X}
    {A : Set (DPartition D V)} (hA : A.Nonempty) :
    ∃ S_star : DPartition D V, IsOptimalPartition p A S_star := by
  classical
  let s : Finset (DPartition D V) := (Set.toFinite A).toFinset
  have hs : s.Nonempty := by
    obtain ⟨S₀, hS₀⟩ := hA
    exact ⟨S₀, (Set.Finite.mem_toFinset _).mpr hS₀⟩
  obtain ⟨S_star, hS_mem, hmax⟩ := Finset.exists_max_image s (partitionEntropy p) hs
  exact ⟨S_star, (Set.Finite.mem_toFinset _).mp hS_mem, fun S hSA ↦
    hmax S ((Set.Finite.mem_toFinset _).mpr hSA)⟩

/-- For any `0 < D` and finite `X`, every subset `V : Finset X` admits an optimal unconstrained
$D$-ary partition. -/
theorem exists_isOptimalUnconstrainedPartition [Finite X] [NeZero D] (p : PMF X)
    (V : Finset X) :
    ∃ S_star : DPartition D V, IsOptimalUnconstrainedPartition p S_star := by
  obtain ⟨S_star, hS⟩ :=
    exists_isOptimalPartition_of_nonempty p
      (A := (Set.univ : Set (DPartition D V))) Set.univ_nonempty
  exact ⟨S_star, (isOptimalPartition_univ_iff p S_star).mp hS⟩

end Definitions

section EntropyConcavity

variable {X : Type*} {D : ℕ}

/-- Strict subadditivity of `Real.negMulLog` for strictly positive arguments:
$-(a + b) \log(a + b) < -a \log a - b \log b$ for $a, b > 0$. -/
theorem negMulLog_add_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.negMulLog (a + b) < Real.negMulLog a + Real.negMulLog b := by
  have hla : Real.log a < Real.log (a + b) := Real.log_lt_log ha (lt_add_of_pos_right a hb)
  have hlb : Real.log b < Real.log (a + b) := Real.log_lt_log hb (lt_add_of_pos_left b ha)
  simp only [Real.negMulLog_def]
  nlinarith

/-- Moving positive mass `δ` from a larger bucket `b` toward a smaller bucket `a` (`a + δ < b`)
strictly increases the sum of `Real.negMulLog`:
`negMulLog a + negMulLog b < negMulLog (a + δ) + negMulLog (b - δ)`. -/
theorem negMulLog_add_sub_gt {a b δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) (hab : a + δ < b) :
    Real.negMulLog a + Real.negMulLog b < Real.negMulLog (a + δ) + Real.negMulLog (b - δ) := by
  have hba_pos : 0 < b - a := by linarith
  have hδ_lt : δ < b - a := by linarith
  have hne : a ≠ b := by linarith
  let θ : ℝ := δ / (b - a)
  have hθ_pos : 0 < θ := div_pos hδ hba_pos
  have h1θ_pos : 0 < 1 - θ := by
    rw [sub_pos, div_lt_one hba_pos]
    exact hδ_lt
  have ha_mem : a ∈ Set.Ici (0 : ℝ) := ha
  have hb_mem : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have h1 := Real.strictConcaveOn_negMulLog.2 ha_mem hb_mem hne h1θ_pos hθ_pos (by ring)
  have h2 := Real.strictConcaveOn_negMulLog.2 ha_mem hb_mem hne hθ_pos h1θ_pos (by ring)
  have hmix1 : (1 - θ) • a + θ • b = a + δ := by
    simp only [smul_eq_mul, θ]
    field_simp [hba_pos.ne']
    ring
  have hmix2 : θ • a + (1 - θ) • b = b - δ := by
    simp only [smul_eq_mul, θ]
    field_simp [hba_pos.ne']
    ring
  rw [hmix1] at h1
  rw [hmix2] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith [h1, h2]

private lemma partitionEntropy_swapMove_gt [DecidableEq X] (p : PMF X) {V : Finset X}
    (S : DPartition D V) {r s : Fin D} (hrs : r ≠ s) {A : Finset X} (hA : A ⊆ S.parts r)
    (hpos : 0 < subsetProb p A)
    (hlt : subsetProb p (S.parts s) + subsetProb p A < subsetProb p (S.parts r)) :
    partitionEntropy p S < partitionEntropy p (S.swapMove hrs hA) := by
  rw [partitionEntropy_def, partitionEntropy_def]
  have hparts_other : ∀ j : Fin D, j ≠ r → j ≠ s →
      subsetProb p ((S.swapMove hrs hA).parts j) = subsetProb p (S.parts j) := by
    intro j hjr hjs
    simp [hjr, hjs]
  have hparts_r : subsetProb p ((S.swapMove hrs hA).parts r) =
      subsetProb p (S.parts r) - subsetProb p A := by
    simp [subsetProb_sdiff p hA]
  have hparts_s : subsetProb p ((S.swapMove hrs hA).parts s) =
      subsetProb p (S.parts s) + subsetProb p A := by
    have hdisj : Disjoint (S.parts s) A :=
      (S.disjoint hrs.symm).mono_right hA
    simp [hrs.symm, subsetProb_union_of_disjoint p hdisj]
  have hpair :
      Real.negMulLog (subsetProb p (S.parts r)) + Real.negMulLog (subsetProb p (S.parts s)) <
        Real.negMulLog (subsetProb p ((S.swapMove hrs hA).parts r)) +
          Real.negMulLog (subsetProb p ((S.swapMove hrs hA).parts s)) := by
    rw [hparts_r, hparts_s]
    linarith [negMulLog_add_sub_gt (subsetProb_nonneg p (S.parts s)) hpos hlt]
  let f : Fin D → ℝ := fun j ↦ Real.negMulLog (subsetProb p (S.parts j))
  let g : Fin D → ℝ := fun j ↦ Real.negMulLog (subsetProb p ((S.swapMove hrs hA).parts j))
  have hs_mem : s ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrs.symm, Finset.mem_univ s⟩
  have hsum_f : ∑ j : Fin D, f j =
      f r + f s + ∑ j ∈ (Finset.univ.erase r).erase s, f j := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) f hs_mem, add_assoc]
  have hsum_g : ∑ j : Fin D, g j =
      g r + g s + ∑ j ∈ (Finset.univ.erase r).erase s, g j := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ r),
      ← Finset.add_sum_erase (Finset.univ.erase r) g hs_mem, add_assoc]
  have hrest : ∑ j ∈ (Finset.univ.erase r).erase s, f j =
      ∑ j ∈ (Finset.univ.erase r).erase s, g j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≠ s := (Finset.mem_erase.mp hj).1
    have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [f, g, hparts_other j hjr hjs]
  change ∑ j : Fin D, f j < ∑ j : Fin D, g j
  rw [hsum_f, hsum_g, hrest]
  linarith

/-- In an unconstrained optimal $D$-ary partition of a subset `V` with `2 ≤ D`, `2 ≤ V.card`,
and positive probabilities on `V`, no single part equals `V`, and at least two distinct parts
have strictly positive probability. -/
theorem IsOptimalUnconstrainedPartition.exists_two_pos_parts
    (hD : 2 ≤ D) {p : PMF X} {V : Finset X} (hVcard : 2 ≤ V.card)
    (hpV : ∀ x ∈ V, p x ≠ 0) {S : DPartition D V}
    (hopt : IsOptimalUnconstrainedPartition p S) :
    (∀ j : Fin D, S.parts j ≠ V) ∧
      ∃ j₁ j₂ : Fin D, j₁ ≠ j₂ ∧ 0 < subsetProb p (S.parts j₁) ∧
        0 < subsetProb p (S.parts j₂) := by
  classical
  have hnot_eq : ∀ j₀ : Fin D, S.parts j₀ ≠ V := by
    intro j₀ hj₀
    have hother_empty : ∀ j : Fin D, j ≠ j₀ → S.parts j = ∅ := by
      intro j hjj₀
      rw [← Finset.disjoint_self_iff_empty]
      have hd : Disjoint (S.parts j) (S.parts j₀) := S.disjoint hjj₀
      rw [hj₀] at hd
      exact Finset.disjoint_of_subset_right (S.parts_subset j) hd
    have hV_nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxV⟩ := hV_nonempty
    have hx_sub_V : {x} ⊆ V := Finset.singleton_subset_iff.mpr hxV
    have hrest_nonempty : (V \ {x}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hx_sub_V, Finset.card_singleton]
      omega
    have hx_sub : {x} ⊆ S.parts j₀ := by
      rw [hj₀]
      exact hx_sub_V
    let idx0 : Fin D := ⟨0, by omega⟩
    let idx1 : Fin D := ⟨1, by omega⟩
    have hfin_j1 : ∃ j₁ : Fin D, j₁ ≠ j₀ := by
      have h01 : idx0 ≠ idx1 := by simp [idx0, idx1, Fin.ext_iff]
      by_cases hj : j₀ = idx0
      · exact ⟨idx1, by simpa [hj] using h01.symm⟩
      · exact ⟨idx0, Ne.symm hj⟩
    obtain ⟨j₁, hj₁⟩ := hfin_j1
    let S' := S.swapMove hj₁.symm hx_sub
    have hprob_x : 0 < subsetProb p {x} :=
      subsetProb_pos_of_nonempty (Finset.singleton_nonempty x) fun y hy ↦
        hpV y (by rw [Finset.mem_singleton.mp hy]; exact hxV)
    have hprob_rest : 0 < subsetProb p (V \ {x}) :=
      subsetProb_pos_of_nonempty hrest_nonempty fun y hy ↦
        hpV y (Finset.sdiff_subset hy)
    have hS_ent : partitionEntropy p S = Real.negMulLog (subsetProb p V) := by
      rw [partitionEntropy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
      have hzero : ∑ j ∈ Finset.univ.erase j₀, Real.negMulLog (subsetProb p (S.parts j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [hother_empty j (Finset.mem_erase.mp hj).1, subsetProb_empty, Real.negMulLog_zero]
      rw [hzero, add_zero, hj₀]
    have hS'_ent : partitionEntropy p S' =
        Real.negMulLog (subsetProb p (V \ {x})) + Real.negMulLog (subsetProb p {x}) := by
      rw [partitionEntropy_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase (Finset.univ.erase j₀) _
          (Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ j₁⟩)]
      have hzero : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
          Real.negMulLog (subsetProb p (S'.parts j)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 : j ≠ j₁ := (Finset.mem_erase.mp hj).1
          have hj0 : j ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          have hpart : S'.parts j = ∅ := by
            simp [S', hj0, hj1, hother_empty j hj0]
          rw [hpart, subsetProb_empty, Real.negMulLog_zero]
      have hS'j₀ : S'.parts j₀ = V \ {x} := by simp [S', hj₀]
      have hS'j₁ : S'.parts j₁ = {x} := by
        simp [S', hj₁, hother_empty j₁ hj₁]
      rw [hzero, add_zero, hS'j₀, hS'j₁]
    have hV_eq : subsetProb p V = subsetProb p (V \ {x}) + subsetProb p {x} := by
      rw [subsetProb_sdiff p hx_sub_V]
      ring
    have hlt_ent : partitionEntropy p S < partitionEntropy p S' := by
      rw [hS_ent, hS'_ent, hV_eq]
      exact negMulLog_add_lt hprob_rest hprob_x
    exact (hopt S').not_gt hlt_ent
  refine ⟨hnot_eq, ?_⟩
  have hpos_exists : ∃ j₁ : Fin D, 0 < subsetProb p (S.parts j₁) := by
    have hV_nonempty : V.Nonempty := Finset.card_pos.mp (by omega)
    have hV_pos : 0 < subsetProb p V := subsetProb_pos_of_nonempty hV_nonempty hpV
    by_contra hnone
    push Not at hnone
    have hsum0 : subsetProb p V ≤ 0 := by
      rw [← sum_subsetProb_parts p S]
      exact Finset.sum_nonpos fun j _ ↦ hnone j
    linarith
  obtain ⟨j₁, hj₁⟩ := hpos_exists
  have hne_V : (V \ S.parts j₁).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hnot_eq j₁ (Finset.Subset.antisymm (S.parts_subset j₁) hempty)
  obtain ⟨y, hy⟩ := hne_V
  have hyV : y ∈ V := (Finset.mem_sdiff.mp hy).1
  have hy_not_j₁ : y ∉ S.parts j₁ := (Finset.mem_sdiff.mp hy).2
  obtain ⟨j₂, hyj₂⟩ := (S.mem_iff y).mp hyV
  have hj₁₂ : j₁ ≠ j₂ := fun h ↦ hy_not_j₁ (h ▸ hyj₂)
  have hj₂ : 0 < subsetProb p (S.parts j₂) :=
    subsetProb_pos_of_nonempty ⟨y, hyj₂⟩ fun z hz ↦ hpV z (S.parts_subset j₂ hz)
  exact ⟨j₁, j₂, hj₁₂, hj₁, hj₂⟩

/-- **Balance inequality for optimal unconstrained partitions**: if `S` is optimal on `V`, `r ≠ s`,
and `A ⊆ S.parts r` has strictly positive probability, then
`p(S_r) - p(S_s) ≤ p(A)`. -/
theorem IsOptimalUnconstrainedPartition.prob_sub_le_of_subset
    {p : PMF X} {V : Finset X} {S : DPartition D V}
    (hopt : IsOptimalUnconstrainedPartition p S) {r s : Fin D} (hrs : r ≠ s)
    {A : Finset X} (hA : A ⊆ S.parts r) (hpos : 0 < subsetProb p A) :
    subsetProb p (S.parts r) - subsetProb p (S.parts s) ≤ subsetProb p A := by
  classical
  by_contra hlt
  push Not at hlt
  have hlt' : subsetProb p (S.parts s) + subsetProb p A < subsetProb p (S.parts r) := by
    linarith
  exact (hopt (S.swapMove hrs hA)).not_gt
    (partitionEntropy_swapMove_gt p S hrs hA hpos hlt')

end EntropyConcavity

end Papers.arxiv_2405_16753

end
