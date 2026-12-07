module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh, "Center
   and radius of a subset of metric space", arXiv:2406.15772 (v1, 2024-06-22),
   https://arxiv.org/abs/2406.15772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_15772.Basic

/-!
# Center and Radius of Separated Binary Unions

This module formalizes the binary separated-union results of Section 5 of Badra and Singh,
*Center and radius of a subset of metric space* (`arXiv:2406.15772v2`), proved under standard Lean
axioms. Finite separated unions, length-space specializations, and connected-component formulas live
in `Papers/arxiv_2406_15772/FiniteUnion.lean`.

## Main declarations

- `Papers.arxiv_2406_15772.subsetCenter_union_of_subsetRadius_gt`,
  `Papers.arxiv_2406_15772.subsetRadius_union_of_subsetRadius_gt`: center and radius of a
  separated binary union when `subsetRadius B < subsetRadius A` and the untrimmed center of `A` is
  nonempty.
- `Papers.arxiv_2406_15772.subsetCenter_union_of_subsetRadius_eq`,
  `Papers.arxiv_2406_15772.subsetRadius_union_of_subsetRadius_eq`: center and radius of a
  separated binary union when `subsetRadius A = subsetRadius B` and the union of untrimmed centers
  is nonempty.
- `Papers.arxiv_2406_15772.subsetSemiRadius_union_le`: upper bound
  `subsetSemiRadius (A ∪ B) ≤ max (subsetRadius A) (subsetRadius B)` for separated subsets.
- `Papers.arxiv_2406_15772.infEDist_frontier_union_lt_of_subsetRadius_gt`,
  `Papers.arxiv_2406_15772.subsetSemiRadius_union_lt_of_subsetRadius_gt`,
  `Papers.arxiv_2406_15772.infEDist_frontier_union_lt_of_subsetRadius_eq`,
  `Papers.arxiv_2406_15772.subsetSemiRadius_union_lt_of_subsetRadius_eq`: unconditional pointwise
  strict frontier-distance bounds and compactness/attainment-repaired strict semi-radius bounds when
  the untrimmed centers are empty.
- `Papers.arxiv_2406_15772.subsetRadius_lt_subsetSemiRadius_union_of_excessSet_nonempty`,
  `Papers.arxiv_2406_15772.subsetSemiRadius_union_le_of_excessSet_eq_empty`,
  `Papers.arxiv_2406_15772.subsetCenter_union_subset_excessSet`: comparisons with `subsetRadius B`
  and center containment via `excessSet A B`.
- `Papers.arxiv_2406_15772.subsetCenter_union_of_subsetRadius_eq_top`,
  `Papers.arxiv_2406_15772.subsetRadius_union_of_subsetRadius_eq_top`,
  `Papers.arxiv_2406_15772.infEDist_frontier_union_lt_of_subsetRadius_eq_top`,
  `Papers.arxiv_2406_15772.subsetSemiRadius_union_lt_of_subsetRadius_eq_top`,
  `Papers.arxiv_2406_15772.subsetSemiRadius_union_lt_of_subsetRadius_eq_top_of_attains`: center,
  radius, pointwise strict frontier-distance bound, and repaired strict semi-radius bounds when
  `subsetRadius A = ⊤` and `subsetSemiRadius A ≤ subsetRadius B`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 5:
  - Theorem 5.1 (`\label{3.31}`(i)–(ii)): `subsetCenter_union_of_subsetRadius_gt`,
    `subsetRadius_union_of_subsetRadius_gt`, `subsetCenter_union_of_subsetRadius_eq`,
    `subsetRadius_union_of_subsetRadius_eq`.
  - Theorem 5.2: `subsetSemiRadius_union_le`.
  - Theorem 5.3 (`\label{4.2}`(i)–(ii)): `infEDist_frontier_union_lt_of_subsetRadius_gt`,
    `subsetSemiRadius_union_lt_of_subsetRadius_gt`, `infEDist_frontier_union_lt_of_subsetRadius_eq`,
    `subsetSemiRadius_union_lt_of_subsetRadius_eq`.
  - Remark 5.4 (`\label{3.32}`(i)–(ii)):
    `subsetRadius_lt_subsetSemiRadius_union_of_excessSet_nonempty`,
    `subsetSemiRadius_union_le_of_excessSet_eq_empty`.
  - Remark 5.5 (line 660): `subsetCenter_union_subset_excessSet`.
  - Theorem 5.6 (`\label{4.3}`(i)–(ii)): `subsetCenter_union_of_subsetRadius_eq_top`,
    `subsetRadius_union_of_subsetRadius_eq_top`,
    `infEDist_frontier_union_lt_of_subsetRadius_eq_top`,
    `subsetSemiRadius_union_lt_of_subsetRadius_eq_top`,
    `subsetSemiRadius_union_lt_of_subsetRadius_eq_top_of_attains`.

## Formalization Notes

In `arXiv:2406.15772v2`, Theorem 5.3 (`\label{4.2}`(i)–(ii)) and Theorem 5.6(ii)
(`\label{4.3}`(ii)) assert the strict inequality `subsetSemiRadius (A ∪ B) < subsetRadius A`
(respectively `< subsetRadius B`) without ensuring that the supremum defining
`subsetSemiRadius (A ∪ B)` is attained. While every point `x ∈ A ∪ B` satisfies the strict
pointwise bound `infEDist x (frontier (A ∪ B)) < r`, the supremum over `A ∪ B` can equal `r` when
`subsetCenter (A ∪ B)` is empty; see `README.md#formalization-notes` for counterexamples. Both
the unconditional pointwise strict inequalities and the repaired strict semi-radius inequalities
under compactness or center nonemptiness are formalized here.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Binary Separated Unions -/

section BinaryUnion

variable {X : Type*} [PseudoMetricSpace X]

private lemma infEDist_frontier_union_left {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B)) {a : X} :
    infEDist a (frontier (A ∪ B)) = min (infEDist a (frontier A)) (infEDist a (frontier B)) := by
  rw [Topology.frontier_union_eq_of_disjoint_closure hsep.1 hsep.2, infEDist_union]

/-- For separated subsets `A` and `B`, every point `a` in the untrimmed center
`subsetCenter A \ centerTrim A B` has distance `subsetRadius A` to `frontier (A ∪ B)`. -/
private lemma infEDist_frontier_union_eq_of_mem_sdiff {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    {a : X} (ha : a ∈ subsetCenter A \ centerTrim A B) :
    infEDist a (frontier (A ∪ B)) = subsetRadius A := by
  have hge : subsetRadius A ≤ infEDist a (frontier B) := by
    by_contra hlt
    push Not at hlt
    exact ha.2 (mem_centerTrim_iff.mpr ⟨ha.1, hlt⟩)
  rw [infEDist_frontier_union_left hsep, ← subsetRadius_eq_infEDist_of_mem ha.1, min_eq_left hge]

/-- If `A` and `B` are separated subsets with `subsetRadius B < subsetRadius A` and
`(subsetCenter A \ centerTrim A B).Nonempty`, then
`subsetCenter (A ∪ B) = subsetCenter A \ centerTrim A B`. -/
theorem subsetCenter_union_of_subsetRadius_gt {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hgt : subsetRadius B < subsetRadius A)
    (hne : (subsetCenter A \ centerTrim A B).Nonempty) :
    subsetCenter (A ∪ B) = subsetCenter A \ centerTrim A B := by
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀_val : infEDist a₀ (frontier (A ∪ B)) = subsetRadius A :=
    infEDist_frontier_union_eq_of_mem_sdiff hsep ha₀
  have ha₀_mem : a₀ ∈ A ∪ B := Or.inl (subsetCenter_subset A ha₀.1)
  have hub : ∀ x ∈ A ∪ B, infEDist x (frontier (A ∪ B)) ≤ subsetRadius A := by
    rintro x (hxA | hxB)
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans (infEDist_le_subsetRadius hxA)
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans ((infEDist_le_subsetRadius hxB).trans hgt.le)
  have hlt : ∀ x ∈ A ∪ B, x ∉ subsetCenter A \ centerTrim A B →
      infEDist x (frontier (A ∪ B)) < subsetRadius A := by
    rintro x (hxA | hxB) hx_not
    · by_cases hx_cent : x ∈ subsetCenter A
      · have hx_trim : x ∈ centerTrim A B := by
          by_contra hx_nt
          exact hx_not ⟨hx_cent, hx_nt⟩
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_right _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
      · have hx_lt : infEDist x (frontier A) < subsetRadius A := by
          refine lt_of_le_of_ne (infEDist_le_subsetRadius hxA) fun heq ↦ ?_
          exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxA, heq⟩)
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_left _ _).trans_lt hx_lt
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans_lt ((infEDist_le_subsetRadius hxB).trans_lt hgt)
  ext x
  simp only [mem_subsetCenter_iff]
  constructor
  · rintro ⟨hx_mem, hx_max⟩
    by_contra hx_not
    exact (hlt x hx_mem hx_not).not_ge (ha₀_val ▸ hx_max a₀ ha₀_mem)
  · intro hx
    refine ⟨Or.inl (subsetCenter_subset A hx.1), fun y hy ↦ ?_⟩
    rw [infEDist_frontier_union_eq_of_mem_sdiff hsep hx]
    exact hub y hy

/-- If `A` and `B` are separated subsets with `subsetRadius B < subsetRadius A` and
`(subsetCenter A \ centerTrim A B).Nonempty`, then `subsetRadius (A ∪ B) = subsetRadius A`. -/
theorem subsetRadius_union_of_subsetRadius_gt {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hgt : subsetRadius B < subsetRadius A)
    (hne : (subsetCenter A \ centerTrim A B).Nonempty) :
    subsetRadius (A ∪ B) = subsetRadius A := by
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀_union : a₀ ∈ subsetCenter (A ∪ B) := by
    rw [subsetCenter_union_of_subsetRadius_gt hsep hgt ⟨a₀, ha₀⟩]
    exact ha₀
  rw [subsetRadius_eq_infEDist_of_mem ha₀_union]
  exact infEDist_frontier_union_eq_of_mem_sdiff hsep ha₀

/-- If `A` and `B` are separated subsets with `subsetRadius A = subsetRadius B` and
`((subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)).Nonempty`, then
`subsetCenter (A ∪ B) = (subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)`. -/
theorem subsetCenter_union_of_subsetRadius_eq {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (heq : subsetRadius A = subsetRadius B)
    (hne : ((subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)).Nonempty) :
    subsetCenter (A ∪ B) =
      (subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A) := by
  let S := (subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)
  have hS_val : ∀ x ∈ S, infEDist x (frontier (A ∪ B)) = subsetRadius A := by
    rintro x (hxA | hxB)
    · exact infEDist_frontier_union_eq_of_mem_sdiff hsep hxA
    · rw [union_comm A B]
      have hsep' : Disjoint (closure B) A ∧ Disjoint B (closure A) := ⟨hsep.2.symm, hsep.1.symm⟩
      rw [infEDist_frontier_union_eq_of_mem_sdiff hsep' hxB, heq]
  have hS_sub : S ⊆ A ∪ B :=
    union_subset (fun _ h ↦ Or.inl (subsetCenter_subset A h.1))
      (fun _ h ↦ Or.inr (subsetCenter_subset B h.1))
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_val : infEDist x₀ (frontier (A ∪ B)) = subsetRadius A := hS_val x₀ hx₀
  have hx₀_mem : x₀ ∈ A ∪ B := hS_sub hx₀
  have hub : ∀ x ∈ A ∪ B, infEDist x (frontier (A ∪ B)) ≤ subsetRadius A := by
    rintro x (hxA | hxB)
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans (infEDist_le_subsetRadius hxA)
    · rw [infEDist_frontier_union_left hsep, heq]
      exact (min_le_right _ _).trans (infEDist_le_subsetRadius hxB)
  have hlt : ∀ x ∈ A ∪ B, x ∉ S → infEDist x (frontier (A ∪ B)) < subsetRadius A := by
    rintro x (hxA | hxB) hx_not
    · by_cases hx_cent : x ∈ subsetCenter A
      · have hx_trim : x ∈ centerTrim A B := by
          by_contra hx_nt
          exact hx_not (Or.inl ⟨hx_cent, hx_nt⟩)
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_right _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
      · have hx_lt : infEDist x (frontier A) < subsetRadius A := by
          refine lt_of_le_of_ne (infEDist_le_subsetRadius hxA) fun heq' ↦ ?_
          exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxA, heq'⟩)
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_left _ _).trans_lt hx_lt
    · by_cases hx_cent : x ∈ subsetCenter B
      · have hx_trim : x ∈ centerTrim B A := by
          by_contra hx_nt
          exact hx_not (Or.inr ⟨hx_cent, hx_nt⟩)
        rw [infEDist_frontier_union_left hsep, heq]
        exact (min_le_left _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
      · have hx_lt : infEDist x (frontier B) < subsetRadius B := by
          refine lt_of_le_of_ne (infEDist_le_subsetRadius hxB) fun heq' ↦ ?_
          exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxB, heq'⟩)
        rw [infEDist_frontier_union_left hsep, heq]
        exact (min_le_right _ _).trans_lt hx_lt
  ext x
  simp only [mem_subsetCenter_iff]
  constructor
  · rintro ⟨hx_mem, hx_max⟩
    by_contra hx_not
    exact (hlt x hx_mem hx_not).not_ge (hx₀_val ▸ hx_max x₀ hx₀_mem)
  · intro hx
    refine ⟨hS_sub hx, fun y hy ↦ ?_⟩
    rw [hS_val x hx]
    exact hub y hy

/-- If `A` and `B` are separated subsets with `subsetRadius A = subsetRadius B` and
`((subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)).Nonempty`, then
`subsetRadius (A ∪ B) = subsetRadius A`. -/
theorem subsetRadius_union_of_subsetRadius_eq {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (heq : subsetRadius A = subsetRadius B)
    (hne : ((subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A)).Nonempty) :
    subsetRadius (A ∪ B) = subsetRadius A := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_union : x₀ ∈ subsetCenter (A ∪ B) := by
    rw [subsetCenter_union_of_subsetRadius_eq hsep heq ⟨x₀, hx₀⟩]
    exact hx₀
  rw [subsetRadius_eq_infEDist_of_mem hx₀_union]
  rcases hx₀ with hxA | hxB
  · exact infEDist_frontier_union_eq_of_mem_sdiff hsep hxA
  · rw [union_comm A B]
    have hsep' : Disjoint (closure B) A ∧ Disjoint B (closure A) := ⟨hsep.2.symm, hsep.1.symm⟩
    rw [infEDist_frontier_union_eq_of_mem_sdiff hsep' hxB, heq]

/-- For separated subsets `A` and `B` of `X`,
`subsetSemiRadius (A ∪ B) ≤ max (subsetRadius A) (subsetRadius B)`. -/
theorem subsetSemiRadius_union_le {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B)) :
    subsetSemiRadius (A ∪ B) ≤ max (subsetRadius A) (subsetRadius B) := by
  rw [subsetSemiRadius_le_iff]
  rintro x (hxA | hxB)
  · rw [infEDist_frontier_union_left hsep]
    exact (min_le_left _ _).trans ((infEDist_le_subsetRadius hxA).trans (le_max_left _ _))
  · rw [infEDist_frontier_union_left hsep]
    exact (min_le_right _ _).trans ((infEDist_le_subsetRadius hxB).trans (le_max_right _ _))

/-- If `A` and `B` are separated subsets with `subsetRadius B < subsetRadius A` and
`subsetCenter A \ centerTrim A B = ∅`, then every `x ∈ A ∪ B` satisfies
`infEDist x (frontier (A ∪ B)) < subsetRadius A`. -/
theorem infEDist_frontier_union_lt_of_subsetRadius_gt {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hgt : subsetRadius B < subsetRadius A)
    (hemp : subsetCenter A \ centerTrim A B = ∅) {x : X} (hx : x ∈ A ∪ B) :
    infEDist x (frontier (A ∪ B)) < subsetRadius A := by
  rcases hx with hxA | hxB
  · by_cases hx_cent : x ∈ subsetCenter A
    · have hx_trim : x ∈ centerTrim A B := by
        by_contra hnt
        have hmem : x ∈ subsetCenter A \ centerTrim A B := ⟨hx_cent, hnt⟩
        rw [hemp] at hmem
        exact notMem_empty x hmem
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
    · have hx_lt : infEDist x (frontier A) < subsetRadius A := by
        refine lt_of_le_of_ne (infEDist_le_subsetRadius hxA) fun heq ↦ ?_
        exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxA, heq⟩)
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans_lt hx_lt
  · rw [infEDist_frontier_union_left hsep]
    exact (min_le_right _ _).trans_lt ((infEDist_le_subsetRadius hxB).trans_lt hgt)

private lemma exists_mem_attain_subsetSemiRadius_of_isCompact {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) :
    ∃ x ∈ S, infEDist x (frontier S) = subsetSemiRadius S := by
  have hcont : ContinuousOn (fun x : X ↦ infEDist x (frontier S)) S :=
    continuous_infEDist.continuousOn
  obtain ⟨x, hxS, hmax⟩ := hS.exists_isMaxOn hne hcont
  refine ⟨x, hxS, le_antisymm (infEDist_le_subsetSemiRadius hxS) ?_⟩
  rw [subsetSemiRadius_le_iff]
  exact fun y hy ↦ hmax hy

/-- If `A` and `B` are separated subsets with `subsetRadius B < subsetRadius A` and
`subsetCenter A \ centerTrim A B = ∅`, and either `IsCompact (A ∪ B)` or
`(subsetCenter (A ∪ B)).Nonempty`, then `subsetSemiRadius (A ∪ B) < subsetRadius A`. -/
theorem subsetSemiRadius_union_lt_of_subsetRadius_gt {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hgt : subsetRadius B < subsetRadius A)
    (hemp : subsetCenter A \ centerTrim A B = ∅)
    (hatt : IsCompact (A ∪ B) ∨ (subsetCenter (A ∪ B)).Nonempty) :
    subsetSemiRadius (A ∪ B) < subsetRadius A := by
  rcases (A ∪ B).eq_empty_or_nonempty with hemp_union | hne_union
  · rw [hemp_union, subsetSemiRadius_empty]
    exact bot_lt_iff_ne_bot.mpr (ne_of_gt (bot_le.trans_lt hgt))
  · rcases hatt with hcmp | ⟨c, hc⟩
    · obtain ⟨x, hx, hmax⟩ := exists_mem_attain_subsetSemiRadius_of_isCompact hcmp hne_union
      rw [← hmax]
      exact infEDist_frontier_union_lt_of_subsetRadius_gt hsep hgt hemp hx
    · rw [subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨c, hc⟩,
        subsetRadius_eq_infEDist_of_mem hc]
      exact infEDist_frontier_union_lt_of_subsetRadius_gt hsep hgt hemp (subsetCenter_subset _ hc)

/-- If `A` and `B` are separated subsets with `subsetRadius A = subsetRadius B` and
`(subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A) = ∅`, then every
`x ∈ A ∪ B` satisfies `infEDist x (frontier (A ∪ B)) < subsetRadius A`. -/
theorem infEDist_frontier_union_lt_of_subsetRadius_eq {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (heq : subsetRadius A = subsetRadius B)
    (hemp : (subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A) = ∅)
    {x : X} (hx : x ∈ A ∪ B) :
    infEDist x (frontier (A ∪ B)) < subsetRadius A := by
  have hempA : subsetCenter A \ centerTrim A B = ∅ :=
    eq_empty_of_subset_empty (hemp ▸ subset_union_left)
  have hempB : subsetCenter B \ centerTrim B A = ∅ :=
    eq_empty_of_subset_empty (hemp ▸ subset_union_right)
  rcases hx with hxA | hxB
  · by_cases hx_cent : x ∈ subsetCenter A
    · have hx_trim : x ∈ centerTrim A B := by
        by_contra hnt
        have hmem : x ∈ subsetCenter A \ centerTrim A B := ⟨hx_cent, hnt⟩
        rw [hempA] at hmem
        exact notMem_empty x hmem
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
    · have hx_lt : infEDist x (frontier A) < subsetRadius A := by
        refine lt_of_le_of_ne (infEDist_le_subsetRadius hxA) fun heq' ↦ ?_
        exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxA, heq'⟩)
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans_lt hx_lt
  · by_cases hx_cent : x ∈ subsetCenter B
    · have hx_trim : x ∈ centerTrim B A := by
        by_contra hnt
        have hmem : x ∈ subsetCenter B \ centerTrim B A := ⟨hx_cent, hnt⟩
        rw [hempB] at hmem
        exact notMem_empty x hmem
      rw [infEDist_frontier_union_left hsep, heq]
      exact (min_le_left _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
    · have hx_lt : infEDist x (frontier B) < subsetRadius B := by
        refine lt_of_le_of_ne (infEDist_le_subsetRadius hxB) fun heq' ↦ ?_
        exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxB, heq'⟩)
      rw [infEDist_frontier_union_left hsep, heq]
      exact (min_le_right _ _).trans_lt hx_lt

/-- If `A` and `B` are separated subsets with `subsetRadius A = subsetRadius B`,
`(subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A) = ∅`, and `(A ∪ B).Nonempty`,
and either `IsCompact (A ∪ B)` or `(subsetCenter (A ∪ B)).Nonempty`, then
`subsetSemiRadius (A ∪ B) < subsetRadius A`. -/
theorem subsetSemiRadius_union_lt_of_subsetRadius_eq {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (heq : subsetRadius A = subsetRadius B)
    (hemp : (subsetCenter A \ centerTrim A B) ∪ (subsetCenter B \ centerTrim B A) = ∅)
    (hne_union : (A ∪ B).Nonempty)
    (hatt : IsCompact (A ∪ B) ∨ (subsetCenter (A ∪ B)).Nonempty) :
    subsetSemiRadius (A ∪ B) < subsetRadius A := by
  rcases hatt with hcmp | ⟨c, hc⟩
  · obtain ⟨x, hx, hmax⟩ := exists_mem_attain_subsetSemiRadius_of_isCompact hcmp hne_union
    rw [← hmax]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq hsep heq hemp hx
  · rw [subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨c, hc⟩,
      subsetRadius_eq_infEDist_of_mem hc]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq hsep heq hemp (subsetCenter_subset _ hc)

/-- If `excessSet A B` is nonempty, then `subsetRadius B < subsetSemiRadius (A ∪ B)`. -/
theorem subsetRadius_lt_subsetSemiRadius_union_of_excessSet_nonempty {A B : Set X}
    (hne : (excessSet A B).Nonempty) :
    subsetRadius B < subsetSemiRadius (A ∪ B) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨haA, hlt⟩ := mem_excessSet_iff.mp ha
  exact hlt.trans_le (infEDist_le_subsetSemiRadius (Or.inl haA))

/-- For separated subsets `A` and `B`, if `excessSet A B = ∅`, then
`subsetSemiRadius (A ∪ B) ≤ subsetRadius B`. -/
theorem subsetSemiRadius_union_le_of_excessSet_eq_empty {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hemp : excessSet A B = ∅) :
    subsetSemiRadius (A ∪ B) ≤ subsetRadius B := by
  rw [subsetSemiRadius_le_iff]
  rintro x (hxA | hxB)
  · by_contra hgt
    push Not at hgt
    have hmem : x ∈ excessSet A B := mem_excessSet_iff.mpr ⟨hxA, hgt⟩
    rw [hemp] at hmem
    exact notMem_empty x hmem
  · rw [infEDist_frontier_union_left hsep]
    exact (min_le_right _ _).trans (infEDist_le_subsetRadius hxB)

/-- For separated subsets `A` and `B`, if `excessSet A B` is nonempty, then
`subsetCenter (A ∪ B) ⊆ excessSet A B`. -/
theorem subsetCenter_union_subset_excessSet {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hne : (excessSet A B).Nonempty) :
    subsetCenter (A ∪ B) ⊆ excessSet A B := by
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨ha₀A, ha₀_gt⟩ := mem_excessSet_iff.mp ha₀
  intro x hx
  obtain ⟨hx_mem, hx_max⟩ := mem_subsetCenter_iff.mp hx
  have hx_ge : infEDist a₀ (frontier (A ∪ B)) ≤ infEDist x (frontier (A ∪ B)) :=
    hx_max a₀ (Or.inl ha₀A)
  have hx_gt : subsetRadius B < infEDist x (frontier (A ∪ B)) := ha₀_gt.trans_le hx_ge
  rcases hx_mem with hxA | hxB
  · exact mem_excessSet_iff.mpr ⟨hxA, hx_gt⟩
  · exfalso
    have hle : infEDist x (frontier (A ∪ B)) ≤ subsetRadius B := by
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans (infEDist_le_subsetRadius hxB)
    exact hx_gt.not_ge hle

/-- Let `A` and `B` be separated subsets with `¬ IsClopen A`, `subsetRadius A = ⊤`, and
`subsetSemiRadius A ≤ subsetRadius B`. If `(subsetCenter B \ centerTrim B A).Nonempty`, then
`subsetCenter (A ∪ B) = subsetCenter B \ centerTrim B A`. -/
theorem subsetCenter_union_of_subsetRadius_eq_top {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hAnclop : ¬ IsClopen A) (hAtop : subsetRadius A = ⊤)
    (hsle : subsetSemiRadius A ≤ subsetRadius B)
    (hne : (subsetCenter B \ centerTrim B A).Nonempty) :
    subsetCenter (A ∪ B) = subsetCenter B \ centerTrim B A := by
  have hAcent_empty : subsetCenter A = ∅ := by
    by_contra hneA
    exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hAnclop).mp
      (nonempty_iff_ne_empty.mpr hneA) hAtop
  obtain ⟨b₀, hb₀⟩ := hne
  have hsep' : Disjoint (closure B) A ∧ Disjoint B (closure A) := ⟨hsep.2.symm, hsep.1.symm⟩
  have hb₀_val : infEDist b₀ (frontier (A ∪ B)) = subsetRadius B := by
    rw [union_comm A B]
    exact infEDist_frontier_union_eq_of_mem_sdiff hsep' hb₀
  have hb₀_mem : b₀ ∈ A ∪ B := Or.inr (subsetCenter_subset B hb₀.1)
  have hub : ∀ x ∈ A ∪ B, infEDist x (frontier (A ∪ B)) ≤ subsetRadius B := by
    rintro x (hxA | hxB)
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans ((infEDist_le_subsetSemiRadius hxA).trans hsle)
    · rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans (infEDist_le_subsetRadius hxB)
  have hlt : ∀ x ∈ A ∪ B, x ∉ subsetCenter B \ centerTrim B A →
      infEDist x (frontier (A ∪ B)) < subsetRadius B := by
    rintro x (hxA | hxB) hx_not
    · have ha_lt := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hAcent_empty hxA
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans_lt (ha_lt.trans_le hsle)
    · by_cases hx_cent : x ∈ subsetCenter B
      · have hx_trim : x ∈ centerTrim B A := by
          by_contra hnt
          exact hx_not ⟨hx_cent, hnt⟩
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_left _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
      · have hx_lt : infEDist x (frontier B) < subsetRadius B := by
          refine lt_of_le_of_ne (infEDist_le_subsetRadius hxB) fun heq ↦ ?_
          exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxB, heq⟩)
        rw [infEDist_frontier_union_left hsep]
        exact (min_le_right _ _).trans_lt hx_lt
  ext x
  simp only [mem_subsetCenter_iff]
  constructor
  · rintro ⟨hx_mem, hx_max⟩
    by_contra hx_not
    exact (hlt x hx_mem hx_not).not_ge (hb₀_val ▸ hx_max b₀ hb₀_mem)
  · intro hx
    refine ⟨Or.inr (subsetCenter_subset B hx.1), fun y hy ↦ ?_⟩
    have hx_val : infEDist x (frontier (A ∪ B)) = subsetRadius B := by
      rw [union_comm A B]
      exact infEDist_frontier_union_eq_of_mem_sdiff hsep' hx
    rw [hx_val]
    exact hub y hy

/-- Let `A` and `B` be separated subsets with `¬ IsClopen A`, `subsetRadius A = ⊤`, and
`subsetSemiRadius A ≤ subsetRadius B`. If `(subsetCenter B \ centerTrim B A).Nonempty`, then
`subsetRadius (A ∪ B) = subsetRadius B` and `subsetSemiRadius (A ∪ B) = subsetRadius B`. -/
theorem subsetRadius_union_of_subsetRadius_eq_top {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hAnclop : ¬ IsClopen A) (hAtop : subsetRadius A = ⊤)
    (hsle : subsetSemiRadius A ≤ subsetRadius B)
    (hne : (subsetCenter B \ centerTrim B A).Nonempty) :
    subsetRadius (A ∪ B) = subsetRadius B ∧ subsetSemiRadius (A ∪ B) = subsetRadius B := by
  obtain ⟨b₀, hb₀⟩ := hne
  have hb₀_union : b₀ ∈ subsetCenter (A ∪ B) := by
    rw [subsetCenter_union_of_subsetRadius_eq_top hsep hAnclop hAtop hsle ⟨b₀, hb₀⟩]
    exact hb₀
  have hsep' : Disjoint (closure B) A ∧ Disjoint B (closure A) := ⟨hsep.2.symm, hsep.1.symm⟩
  have hrad : subsetRadius (A ∪ B) = subsetRadius B := by
    rw [subsetRadius_eq_infEDist_of_mem hb₀_union, union_comm A B]
    exact infEDist_frontier_union_eq_of_mem_sdiff hsep' hb₀
  exact ⟨hrad, (subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨b₀, hb₀_union⟩).trans hrad⟩

/-- If `A` and `B` are separated subsets with `¬ IsClopen A`, `subsetRadius A = ⊤`,
`subsetSemiRadius A ≤ subsetRadius B`, and `subsetCenter B \ centerTrim B A = ∅`, then every
`x ∈ A ∪ B` satisfies `infEDist x (frontier (A ∪ B)) < subsetRadius B`. -/
theorem infEDist_frontier_union_lt_of_subsetRadius_eq_top {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hAnclop : ¬ IsClopen A) (hAtop : subsetRadius A = ⊤)
    (hsle : subsetSemiRadius A ≤ subsetRadius B)
    (hemp : subsetCenter B \ centerTrim B A = ∅) {x : X} (hx : x ∈ A ∪ B) :
    infEDist x (frontier (A ∪ B)) < subsetRadius B := by
  have hAcent_empty : subsetCenter A = ∅ := by
    by_contra hneA
    exact (subsetCenter_nonempty_iff_subsetRadius_ne_top hAnclop).mp
      (nonempty_iff_ne_empty.mpr hneA) hAtop
  rcases hx with hxA | hxB
  · have ha_lt := infEDist_lt_subsetSemiRadius_of_subsetCenter_eq_empty hAcent_empty hxA
    rw [infEDist_frontier_union_left hsep]
    exact (min_le_left _ _).trans_lt (ha_lt.trans_le hsle)
  · by_cases hx_cent : x ∈ subsetCenter B
    · have hx_trim : x ∈ centerTrim B A := by
        by_contra hnt
        have hmem : x ∈ subsetCenter B \ centerTrim B A := ⟨hx_cent, hnt⟩
        rw [hemp] at hmem
        exact notMem_empty x hmem
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_left _ _).trans_lt (mem_centerTrim_iff.mp hx_trim).2
    · have hx_lt : infEDist x (frontier B) < subsetRadius B := by
        refine lt_of_le_of_ne (infEDist_le_subsetRadius hxB) fun heq ↦ ?_
        exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxB, heq⟩)
      rw [infEDist_frontier_union_left hsep]
      exact (min_le_right _ _).trans_lt hx_lt

/-- If `A` and `B` are separated subsets with `¬ IsClopen A`, `subsetRadius A = ⊤`,
`subsetSemiRadius A < subsetRadius B`, `subsetCenter B \ centerTrim B A = ∅`, and `B.Nonempty`,
and either `IsCompact B`, `IsCompact (A ∪ B)`, or `(subsetCenter (A ∪ B)).Nonempty`, then
`subsetSemiRadius (A ∪ B) < subsetRadius B`. -/
theorem subsetSemiRadius_union_lt_of_subsetRadius_eq_top {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hAnclop : ¬ IsClopen A) (hAtop : subsetRadius A = ⊤)
    (hslt : subsetSemiRadius A < subsetRadius B)
    (hemp : subsetCenter B \ centerTrim B A = ∅)
    (hBne : B.Nonempty)
    (hatt : IsCompact B ∨ IsCompact (A ∪ B) ∨ (subsetCenter (A ∪ B)).Nonempty) :
    subsetSemiRadius (A ∪ B) < subsetRadius B := by
  have hsup_le : ∀ a ∈ A, infEDist a (frontier (A ∪ B)) ≤ subsetSemiRadius A := by
    intro a ha
    rw [infEDist_frontier_union_left hsep]
    exact (min_le_left _ _).trans (infEDist_le_subsetSemiRadius ha)
  rcases hatt with hBcmp | hABcmp | ⟨c, hc⟩
  · have hcont : ContinuousOn (fun x : X ↦ infEDist x (frontier (A ∪ B))) B :=
      continuous_infEDist.continuousOn
    obtain ⟨b₀, hb₀B, hb₀_max⟩ := hBcmp.exists_isMaxOn hBne hcont
    have hb₀_lt : infEDist b₀ (frontier (A ∪ B)) < subsetRadius B :=
      infEDist_frontier_union_lt_of_subsetRadius_eq_top hsep hAnclop hAtop hslt.le hemp
        (Or.inr hb₀B)
    refine lt_of_le_of_lt ?_ (max_lt hslt hb₀_lt)
    rw [subsetSemiRadius_le_iff]
    rintro x (hxA | hxB)
    · exact (hsup_le x hxA).trans (le_max_left _ _)
    · exact (hb₀_max hxB).trans (le_max_right _ _)
  · obtain ⟨x, hx, hmax⟩ :=
      exists_mem_attain_subsetSemiRadius_of_isCompact hABcmp (hBne.mono subset_union_right)
    rw [← hmax]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq_top hsep hAnclop hAtop hslt.le hemp hx
  · rw [subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨c, hc⟩,
      subsetRadius_eq_infEDist_of_mem hc]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq_top hsep hAnclop hAtop hslt.le hemp
      (subsetCenter_subset _ hc)

/-- If `A` and `B` are separated subsets with `¬ IsClopen A`, `subsetRadius A = ⊤`,
`subsetSemiRadius A ≤ subsetRadius B`, `subsetCenter B \ centerTrim B A = ∅`, and
`(A ∪ B).Nonempty`, and either `IsCompact (A ∪ B)` or `(subsetCenter (A ∪ B)).Nonempty`, then
`subsetSemiRadius (A ∪ B) < subsetRadius B`. -/
theorem subsetSemiRadius_union_lt_of_subsetRadius_eq_top_of_attains {A B : Set X}
    (hsep : Disjoint (closure A) B ∧ Disjoint A (closure B))
    (hAnclop : ¬ IsClopen A) (hAtop : subsetRadius A = ⊤)
    (hsle : subsetSemiRadius A ≤ subsetRadius B)
    (hemp : subsetCenter B \ centerTrim B A = ∅)
    (hne : (A ∪ B).Nonempty)
    (hatt : IsCompact (A ∪ B) ∨ (subsetCenter (A ∪ B)).Nonempty) :
    subsetSemiRadius (A ∪ B) < subsetRadius B := by
  rcases hatt with hABcmp | ⟨c, hc⟩
  · obtain ⟨x, hx, hmax⟩ := exists_mem_attain_subsetSemiRadius_of_isCompact hABcmp hne
    rw [← hmax]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq_top hsep hAnclop hAtop hsle hemp hx
  · rw [subsetSemiRadius_eq_subsetRadius_of_nonempty ⟨c, hc⟩,
      subsetRadius_eq_infEDist_of_mem hc]
    exact infEDist_frontier_union_lt_of_subsetRadius_eq_top hsep hAnclop hAtop hsle hemp
      (subsetCenter_subset _ hc)

end BinaryUnion

end Papers.arxiv_2406_15772
