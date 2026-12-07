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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_15772.Basic

/-!
# Center and Radius of Separated Finite Unions and Connected Components

This module formalizes the finite separated-union formulas of Section 5, their length-space
simplification in Section 6, and the connected-component center and radius decompositions in
length spaces and Euclidean spaces from Badra and Singh, *Center and radius of a subset of metric
space* (`arXiv:2406.15772v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.biUnionCenterTrim`,
  `Papers.arxiv_2406_15772.biUnionCenterTrim_def`,
  `Papers.arxiv_2406_15772.mem_biUnionCenterTrim_iff`: pairwise trimmed centers inside a finite
  family of subsets.
- `Papers.arxiv_2406_15772.subsetSemiRadius_biUnion_le`,
  `Papers.arxiv_2406_15772.subsetCenter_biUnion_eq`,
  `Papers.arxiv_2406_15772.subsetRadius_biUnion_eq`: semi-radius bound, center formula, and
  radius formula for finite pairwise separated unions.
- `Papers.arxiv_2406_15772.biUnionCenterTrim_eq_empty_of_isLengthSpace`,
  `Papers.arxiv_2406_15772.subsetCenter_biUnion_eq_of_isLengthSpace`,
  `Papers.arxiv_2406_15772.subsetRadius_biUnion_eq_of_isLengthSpace`: vanishing of pairwise
  trimmed centers and simplified finite separated-union formulas in length spaces.
- `Papers.arxiv_2406_15772.subsetSemiRadius_eq_iSup_connectedComponentIn`,
  `Papers.arxiv_2406_15772.subsetRadius_eq_iSup_connectedComponentIn`,
  `Papers.arxiv_2406_15772.subsetCenter_eq_biUnion_connectedComponentIn`,
  `Papers.arxiv_2406_15772.subsetRadius_eq_iSup_connectedComponentIn_of_isCompact`,
  `Papers.arxiv_2406_15772.subsetCenter_eq_biUnion_connectedComponentIn_of_isCompact`:
  connected-component decompositions of semi-radius, radius, and center in length spaces.
- `Papers.arxiv_2406_15772.euclidean_subsetCenter_biUnion_eq`,
  `Papers.arxiv_2406_15772.euclidean_subsetRadius_biUnion_eq`,
  `Papers.arxiv_2406_15772.euclidean_subsetCenter_connectedComponents`,
  `Papers.arxiv_2406_15772.euclidean_subsetRadius_connectedComponents`,
  `Papers.arxiv_2406_15772.euclidean_subsetCenter_connectedComponents_of_isCompact`,
  `Papers.arxiv_2406_15772.euclidean_subsetRadius_connectedComponents_of_isCompact`: Euclidean
  specializations on `EuclideanSpace ℝ (Fin d)`.

## Source correspondence

- `arXiv:2406.15772v2`, Section 5:
  - Theorem 5.9: `biUnionCenterTrim`, `subsetSemiRadius_biUnion_le`,
    `subsetCenter_biUnion_eq`, `subsetRadius_biUnion_eq`.
- `arXiv:2406.15772v2`, Section 6:
  - Corollary 6.21: `biUnionCenterTrim_eq_empty_of_isLengthSpace`,
    `subsetCenter_biUnion_eq_of_isLengthSpace`, `subsetRadius_biUnion_eq_of_isLengthSpace`.
  - Remark on connected components in Euclidean space (line 1015):
    `subsetSemiRadius_eq_iSup_connectedComponentIn`, `subsetRadius_eq_iSup_connectedComponentIn`,
    `subsetCenter_eq_biUnion_connectedComponentIn`,
    `subsetRadius_eq_iSup_connectedComponentIn_of_isCompact`,
    `subsetCenter_eq_biUnion_connectedComponentIn_of_isCompact`,
    `euclidean_subsetCenter_biUnion_eq`, `euclidean_subsetRadius_biUnion_eq`,
    `euclidean_subsetCenter_connectedComponents`, `euclidean_subsetRadius_connectedComponents`,
    `euclidean_subsetCenter_connectedComponents_of_isCompact`,
    `euclidean_subsetRadius_connectedComponents_of_isCompact`.

## Formalization Notes

In `arXiv:2406.15772v2`, Section 6 (Remark at lines 1015–1017), the statement that for any
disconnected proper subset `A` of Euclidean space `ℝ^d`, `subsetCenter A` is the union of centers
of the connected components of `A` with maximum radius and `subsetRadius A` equals that maximum
component radius fails for unbounded sets whose component radii do not attain their supremum (for
instance `⋃_{n ≥ 1} [n + 1 / n, n + 1]` in `EuclideanSpace ℝ (Fin 1)`, formalized in
`Papers.arxiv_2406_15772.erratum_line1015_euclidean_connectedComponents`; see
`README.md#formalization-notes`, item 6). Both the compactness-repaired theorems
(`euclidean_subsetCenter_connectedComponents_of_isCompact`,
`euclidean_subsetRadius_connectedComponents_of_isCompact`) and the attainment-guarded formulations
are proved below.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

/-! ### Finite Separated Unions -/

section FiniteUnion

variable {X : Type*} [PseudoMetricSpace X]

/-- The pairwise trimmed part of `subsetCenter (A j)` relative to the other members of a finite
family `A : ι → Set X` indexed by `I : Finset ι`: points `a ∈ subsetCenter (A j)` whose distance
to `frontier (A i)` for some `i ∈ I` with `i ≠ j` is strictly less than `subsetRadius (A j)`. -/
noncomputable def biUnionCenterTrim {ι : Type*} (I : Finset ι) (A : ι → Set X) (j : ι) : Set X :=
  {a ∈ subsetCenter (A j) | ∃ i ∈ I, i ≠ j ∧ infEDist a (frontier (A i)) < subsetRadius (A j)}

/-- Definitional unfolding of `biUnionCenterTrim`. -/
theorem biUnionCenterTrim_def {ι : Type*} (I : Finset ι) (A : ι → Set X) (j : ι) :
    biUnionCenterTrim I A j =
      {a ∈ subsetCenter (A j) |
        ∃ i ∈ I, i ≠ j ∧ infEDist a (frontier (A i)) < subsetRadius (A j)} := by rfl

@[simp, grind =]
theorem mem_biUnionCenterTrim_iff {ι : Type*} {I : Finset ι} {A : ι → Set X} {j : ι} {a : X} :
    a ∈ biUnionCenterTrim I A j ↔
      a ∈ subsetCenter (A j) ∧
        ∃ i ∈ I, i ≠ j ∧ infEDist a (frontier (A i)) < subsetRadius (A j) :=
  by rfl

/-- For a finite pairwise separated family `{A i}_{i ∈ I}` of subsets of `X`,
`subsetSemiRadius (⋃ i ∈ I, A i) ≤ ⨆ i ∈ I, subsetRadius (A i)`. -/
theorem subsetSemiRadius_biUnion_le {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j)) :
    subsetSemiRadius (⋃ i ∈ I, A i) ≤ ⨆ i ∈ I, subsetRadius (A i) := by
  rw [subsetSemiRadius_le_iff]
  intro x hx
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨i, hi, hxi⟩ := hx
  have hfr : frontier (⋃ j ∈ I, A j) = ⋃ j ∈ I, frontier (A j) :=
    Topology.frontier_biUnion_eq_of_pairwise_disjoint_closure I A hsep
  have hsub : frontier (A i) ⊆ frontier (⋃ j ∈ I, A j) := by
    rw [hfr]
    exact subset_biUnion_of_mem (u := fun j ↦ frontier (A j)) hi
  calc
    infEDist x (frontier (⋃ j ∈ I, A j))
        ≤ infEDist x (frontier (A i)) := infEDist_anti hsub
    _ ≤ subsetRadius (A i) := infEDist_le_subsetRadius hxi
    _ ≤ ⨆ j ∈ I, subsetRadius (A j) := le_biSup (fun j ↦ subsetRadius (A j)) hi

/-- Let `{A i}_{i ∈ I}` be a finite pairwise separated family of subsets of `X` and let
`R = ⨆ i ∈ I, subsetRadius (A i)`. Let `M` be the set of indices `j ∈ I` satisfying
`subsetRadius (A j) = R` and `(subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty`. If
`⋃ j ∈ M, (subsetCenter (A j) \ biUnionCenterTrim I A j)` is nonempty, then it equals
`subsetCenter (⋃ i ∈ I, A i)`. -/
theorem subsetCenter_biUnion_eq {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hne : (⋃ j ∈ {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
      subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty) :
    subsetCenter (⋃ i ∈ I, A i) =
      ⋃ j ∈ {j ∈ (I : Set ι) |
        subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
          (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
        subsetCenter (A j) \ biUnionCenterTrim I A j := by
  classical
  let R : ℝ≥0∞ := ⨆ i ∈ I, subsetRadius (A i)
  let M : Set ι := {j ∈ (I : Set ι) |
    subsetRadius (A j) = R ∧ (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty}
  let S : Set X := ⋃ j ∈ M, (subsetCenter (A j) \ biUnionCenterTrim I A j)
  have hfr : frontier (⋃ i ∈ I, A i) = ⋃ i ∈ I, frontier (A i) :=
    Topology.frontier_biUnion_eq_of_pairwise_disjoint_closure I A hsep
  have hinf_eq_iInf : ∀ y : X, infEDist y (⋃ i ∈ I, frontier (A i)) =
      ⨅ i ∈ I, infEDist y (frontier (A i)) := fun y ↦ by
    simp_rw [infEDist_iUnion]
  have hS_sub : S ⊆ ⋃ i ∈ I, A i := by
    intro x hx
    simp only [S, mem_iUnion, exists_prop] at hx
    obtain ⟨j, hjM, hj⟩ := hx
    exact mem_biUnion (show j ∈ I from hjM.1) (subsetCenter_subset (A j) hj.1)
  have hS_val : ∀ x ∈ S, infEDist x (frontier (⋃ i ∈ I, A i)) = R := by
    intro x hx
    simp only [S, mem_iUnion, exists_prop] at hx
    obtain ⟨j, hjM, hx_cent, hx_ntrim⟩ := hx
    have hjI : j ∈ I := hjM.1
    have hjR : subsetRadius (A j) = R := hjM.2.1
    rw [hfr, hinf_eq_iInf]
    refine le_antisymm ?_ ?_
    · refine (iInf₂_le j hjI).trans_eq ?_
      rw [← subsetRadius_eq_infEDist_of_mem hx_cent, hjR]
    · refine le_iInf₂ fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij
        rw [← subsetRadius_eq_infEDist_of_mem hx_cent, hjR]
      · rw [← hjR]
        by_contra hlt
        push Not at hlt
        exact hx_ntrim (mem_biUnionCenterTrim_iff.mpr ⟨hx_cent, i, hi, hij, hlt⟩)
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_val : infEDist x₀ (frontier (⋃ i ∈ I, A i)) = R := hS_val x₀ hx₀
  have hx₀_mem : x₀ ∈ ⋃ i ∈ I, A i := hS_sub hx₀
  have hub : ∀ x ∈ ⋃ i ∈ I, A i, infEDist x (frontier (⋃ i ∈ I, A i)) ≤ R := by
    intro x hx
    exact (infEDist_le_subsetSemiRadius hx).trans (subsetSemiRadius_biUnion_le I A hsep)
  have hlt : ∀ x ∈ ⋃ i ∈ I, A i, x ∉ S →
      infEDist x (frontier (⋃ i ∈ I, A i)) < R := by
    intro x hx hx_not
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨j, hjI, hxj⟩ := hx
    by_cases hjR : subsetRadius (A j) = R
    · by_cases hx_cent : x ∈ subsetCenter (A j)
      · have hx_trim : x ∈ biUnionCenterTrim I A j := by
          by_contra hx_nt
          have hjM : j ∈ M := ⟨hjI, hjR, ⟨x, hx_cent, hx_nt⟩⟩
          exact hx_not (mem_biUnion hjM ⟨hx_cent, hx_nt⟩)
        obtain ⟨_, i, hi, hij, hlt_i⟩ := mem_biUnionCenterTrim_iff.mp hx_trim
        rw [hfr, hinf_eq_iInf, ← hjR]
        exact (iInf₂_le i hi).trans_lt hlt_i
      · have hx_lt : infEDist x (frontier (A j)) < R := by
          rw [← hjR]
          refine lt_of_le_of_ne (infEDist_le_subsetRadius hxj) fun heq ↦ ?_
          exact hx_cent (mem_subsetCenter_iff_eq_subsetRadius.mpr ⟨hxj, heq⟩)
        rw [hfr, hinf_eq_iInf]
        exact (iInf₂_le j hjI).trans_lt hx_lt
    · have hj_lt : subsetRadius (A j) < R :=
        lt_of_le_of_ne (le_biSup (fun i ↦ subsetRadius (A i)) hjI) hjR
      rw [hfr, hinf_eq_iInf]
      exact (iInf₂_le j hjI).trans_lt ((infEDist_le_subsetRadius hxj).trans_lt hj_lt)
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

/-- For a finite pairwise separated family `{A i}_{i ∈ I}` of subsets of `X`, if the union of
untrimmed centers over indices attaining `⨆ i ∈ I, subsetRadius (A i)` is nonempty, then
`subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i)`. -/
theorem subsetRadius_biUnion_eq {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hne : (⋃ j ∈ {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
      subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty) :
    subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i) := by
  have hS_ne : (subsetCenter (⋃ i ∈ I, A i)).Nonempty := by
    rw [subsetCenter_biUnion_eq I A hsep hne]
    exact hne
  refine (subsetSemiRadius_eq_subsetRadius_of_nonempty hS_ne).symm.trans ?_
  refine le_antisymm (subsetSemiRadius_biUnion_le I A hsep) ?_
  obtain ⟨x, hx_cent⟩ := hS_ne
  have hx : x ∈ ⋃ j ∈ {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
      subsetCenter (A j) \ biUnionCenterTrim I A j := by
    rwa [← subsetCenter_biUnion_eq I A hsep hne]
  simp only [mem_iUnion, exists_prop] at hx
  obtain ⟨j, hjM, hx_cent_j, hx_nt⟩ := hx
  have hjR : subsetRadius (A j) = ⨆ i ∈ I, subsetRadius (A i) := hjM.2.1
  rw [← hjR]
  have hfr : frontier (⋃ i ∈ I, A i) = ⋃ i ∈ I, frontier (A i) :=
    Topology.frontier_biUnion_eq_of_pairwise_disjoint_closure I A hsep
  have hinf_eq : infEDist x (frontier (⋃ i ∈ I, A i)) = subsetRadius (A j) := by
    rw [hfr]
    simp_rw [infEDist_iUnion]
    refine le_antisymm ?_ (le_iInf₂ fun i hi ↦ ?_)
    · refine (iInf₂_le j hjM.1).trans_eq ?_
      exact (subsetRadius_eq_infEDist_of_mem hx_cent_j).symm
    · by_cases hij : i = j
      · subst hij
        rw [subsetRadius_eq_infEDist_of_mem hx_cent_j]
      · by_contra hlt
        push Not at hlt
        exact hx_nt (mem_biUnionCenterTrim_iff.mpr ⟨hx_cent_j, i, hi, hij, hlt⟩)
  rw [← hinf_eq]
  exact infEDist_le_subsetSemiRadius (subsetCenter_subset _ hx_cent)

end FiniteUnion

/-! ### Finite Separated Unions in Length Spaces -/

section LengthSpaceUnion

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]

/-- In a length space, for any finite pairwise separated family `{A i}_{i ∈ I}` and any `j ∈ I`,
the pairwise trimmed center `biUnionCenterTrim I A j` is empty. -/
theorem biUnionCenterTrim_eq_empty_of_isLengthSpace {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    {j : ι} (hj : j ∈ I) :
    biUnionCenterTrim I A j = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨ha_cent, i, hi, hij, hlt⟩ := mem_biUnionCenterTrim_iff.mp ha
  have hfr_sub : frontier (A i) ⊆ (A j)ᶜ := by
    intro y hy ha_j
    exact (hsep i hi j hj hij).notMem_of_mem_left hy.1 ha_j
  have hle : subsetRadius (A j) ≤ infEDist a (frontier (A i)) := by
    rw [← subsetQuasiRadius_eq_subsetRadius (A j)]
    have ha_qc : a ∈ subsetQuasiCenter (A j) := by
      rwa [subsetQuasiCenter_eq_subsetCenter (A j)]
    rw [subsetQuasiRadius_eq_infEDist_of_mem ha_qc]
    exact infEDist_anti hfr_sub
  exact hlt.not_ge hle

/-- In a length space, for a finite pairwise separated family `{A i}_{i ∈ I}`, if the set `M` of
indices `j ∈ I` attaining `⨆ i ∈ I, subsetRadius (A i)` with `(subsetCenter (A j)).Nonempty` is
nonempty, then `subsetCenter (⋃ i ∈ I, A i) = ⋃ j ∈ M, subsetCenter (A j)`. -/
theorem subsetCenter_biUnion_eq_of_isLengthSpace {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hM_ne : ({j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j)).Nonempty}).Nonempty) :
    subsetCenter (⋃ i ∈ I, A i) =
      ⋃ j ∈ {j ∈ (I : Set ι) |
        subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
          (subsetCenter (A j)).Nonempty},
        subsetCenter (A j) := by
  have htrim_eq : ∀ j ∈ I, subsetCenter (A j) \ biUnionCenterTrim I A j =
      subsetCenter (A j) := fun j hj ↦ by
    rw [biUnionCenterTrim_eq_empty_of_isLengthSpace I A hsep hj, sdiff_empty]
  have hfilt : {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty} =
      {j ∈ (I : Set ι) |
        subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
          (subsetCenter (A j)).Nonempty} := by
    ext j
    simp only [Set.mem_sep_iff]
    refine and_congr_right fun hjI ↦ and_congr_right fun _ ↦ ?_
    rw [htrim_eq j hjI]
  have hne : (⋃ j ∈ {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
      subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty := by
    rw [hfilt]
    obtain ⟨j₀, hj₀⟩ := hM_ne
    obtain ⟨c₀, hc₀⟩ := hj₀.2.2
    exact ⟨c₀, mem_biUnion hj₀ (by rw [htrim_eq j₀ hj₀.1]; exact hc₀)⟩
  rw [subsetCenter_biUnion_eq I A hsep hne, hfilt]
  refine iUnion₂_congr fun j hj ↦ ?_
  exact htrim_eq j hj.1

/-- In a length space, for a finite pairwise separated family `{A i}_{i ∈ I}`, if at least one
index `j ∈ I` with `(subsetCenter (A j)).Nonempty` attains `⨆ i ∈ I, subsetRadius (A i)`, then
`subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i)`. -/
theorem subsetRadius_biUnion_eq_of_isLengthSpace {ι : Type*} (I : Finset ι) (A : ι → Set X)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hM_ne : ({j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j)).Nonempty}).Nonempty) :
    subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i) := by
  have htrim_eq : ∀ j ∈ I, subsetCenter (A j) \ biUnionCenterTrim I A j =
      subsetCenter (A j) := fun j hj ↦ by
    rw [biUnionCenterTrim_eq_empty_of_isLengthSpace I A hsep hj, sdiff_empty]
  have hfilt : {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty} =
      {j ∈ (I : Set ι) |
        subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
          (subsetCenter (A j)).Nonempty} := by
    ext j
    simp only [Set.mem_sep_iff]
    refine and_congr_right fun hjI ↦ and_congr_right fun _ ↦ ?_
    rw [htrim_eq j hjI]
  have hne : (⋃ j ∈ {j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty},
      subsetCenter (A j) \ biUnionCenterTrim I A j).Nonempty := by
    rw [hfilt]
    obtain ⟨j₀, hj₀⟩ := hM_ne
    obtain ⟨c₀, hc₀⟩ := hj₀.2.2
    exact ⟨c₀, mem_biUnion hj₀ (by rw [htrim_eq j₀ hj₀.1]; exact hc₀)⟩
  exact subsetRadius_biUnion_eq I A hsep hne

end LengthSpaceUnion

/-! ### Connected Components in Length Spaces -/

section ConnectedComponents

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsLengthSpace X]

private lemma infEDist_frontier_connectedComponentIn_eq_of_mem {A : Set X} {a y : X}
    (hy : y ∈ connectedComponentIn A a) :
    infEDist y (frontier (connectedComponentIn A a)) = infEDist y (frontier A) := by
  have hyA : y ∈ A := connectedComponentIn_subset A a hy
  rw [connectedComponentIn_eq hy]
  exact Metric.infEDist_frontier_eq_of_connectedComponentIn hyA

/-- In a length space, the semi-radius of any subset `A` equals the supremum of the semi-radii of
its connected components `connectedComponentIn A a.1` over `a : A`. -/
theorem subsetSemiRadius_eq_iSup_connectedComponentIn (A : Set X) :
    subsetSemiRadius A = ⨆ a : A, subsetSemiRadius (connectedComponentIn A a.1) := by
  refine le_antisymm ?_ ?_
  · rw [subsetSemiRadius_le_iff]
    intro a ha
    rw [← Metric.infEDist_frontier_eq_of_connectedComponentIn ha]
    exact (infEDist_le_subsetSemiRadius (mem_connectedComponentIn ha)).trans
      (le_iSup (fun x : A ↦ subsetSemiRadius (connectedComponentIn A x.1)) ⟨a, ha⟩)
  · refine iSup_le fun ⟨a, _⟩ ↦ subsetSemiRadius_le_iff.mpr fun y hy ↦ ?_
    rw [infEDist_frontier_connectedComponentIn_eq_of_mem hy]
    exact infEDist_le_subsetSemiRadius (connectedComponentIn_subset A a hy)

/-- In a length space, if `A` and each of its connected components `connectedComponentIn A a`
(`a ∈ A`) have nonempty centers, then `subsetRadius A` equals the supremum of the component radii
`subsetRadius (connectedComponentIn A a.1)`. -/
theorem subsetRadius_eq_iSup_connectedComponentIn {A : Set X}
    (hne : (subsetCenter A).Nonempty)
    (hcomp : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty) :
    subsetRadius A = ⨆ a : A, subsetRadius (connectedComponentIn A a.1) := by
  rw [← subsetSemiRadius_eq_subsetRadius_of_nonempty hne,
    subsetSemiRadius_eq_iSup_connectedComponentIn A]
  exact iSup_congr fun a ↦ subsetSemiRadius_eq_subsetRadius_of_nonempty (hcomp a.1 a.2)

/-- In a length space, if `A` and each of its connected components `connectedComponentIn A a`
(`a ∈ A`) have nonempty centers, then `subsetCenter A` is the union of the centers of those
connected components of `A` whose radius equals `subsetRadius A`. -/
theorem subsetCenter_eq_biUnion_connectedComponentIn {A : Set X}
    (hne : (subsetCenter A).Nonempty)
    (hcomp : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty) :
    subsetCenter A =
      ⋃ a ∈ {x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A},
        subsetCenter (connectedComponentIn A a) := by
  have hrad_eq := subsetRadius_eq_iSup_connectedComponentIn hne hcomp
  ext y
  simp only [mem_subsetCenter_iff_eq_subsetRadius, mem_iUnion, exists_prop, Set.mem_sep_iff]
  constructor
  · rintro ⟨hyA, hy_rad⟩
    have hy_cc : y ∈ connectedComponentIn A y := mem_connectedComponentIn hyA
    have hy_le : subsetRadius (connectedComponentIn A y) ≤ subsetRadius A := by
      rw [hrad_eq]
      exact le_iSup (fun a : A ↦ subsetRadius (connectedComponentIn A a.1)) ⟨y, hyA⟩
    have hy_ge : subsetRadius A ≤ subsetRadius (connectedComponentIn A y) := by
      rw [← hy_rad, ← Metric.infEDist_frontier_eq_of_connectedComponentIn hyA]
      exact infEDist_le_subsetRadius hy_cc
    have hy_comp_rad : subsetRadius (connectedComponentIn A y) = subsetRadius A :=
      le_antisymm hy_le hy_ge
    refine ⟨y, ⟨hyA, hy_comp_rad⟩, hy_cc, ?_⟩
    rw [Metric.infEDist_frontier_eq_of_connectedComponentIn hyA, hy_rad, hy_comp_rad]
  · rintro ⟨a, ⟨_, ha_rad⟩, hy_cc, hy_dist⟩
    refine ⟨connectedComponentIn_subset A a hy_cc, ?_⟩
    rw [← infEDist_frontier_connectedComponentIn_eq_of_mem hy_cc, hy_dist, ha_rad]

private lemma isCompact_connectedComponentIn {Y : Type*} [TopologicalSpace Y] {A : Set Y}
    (hA : IsCompact A) {a : Y} (ha : a ∈ A) :
    IsCompact (connectedComponentIn A a) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  rw [connectedComponentIn_eq_image ha]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- For any nonempty compact subset `A` of a length space `X`, `subsetRadius A` equals the
supremum of the radii of the connected components of `A`, and at least one connected component
attains `subsetRadius A`. -/
theorem subsetRadius_eq_iSup_connectedComponentIn_of_isCompact {A : Set X}
    (hA : IsCompact A) (hne : A.Nonempty) :
    subsetRadius A = (⨆ a : A, subsetRadius (connectedComponentIn A a.1)) ∧
      ({x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A}).Nonempty := by
  have hcentA : (subsetCenter A).Nonempty := subsetCenter_nonempty_of_isCompact hA hne
  have hcomp : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty := fun a ha ↦
    subsetCenter_nonempty_of_isCompact (isCompact_connectedComponentIn hA ha)
      ⟨a, mem_connectedComponentIn ha⟩
  have hrad := subsetRadius_eq_iSup_connectedComponentIn hcentA hcomp
  obtain ⟨c, hc⟩ := hcentA
  have hcent_eq := subsetCenter_eq_biUnion_connectedComponentIn ⟨c, hc⟩ hcomp
  rw [hcent_eq, mem_iUnion₂] at hc
  obtain ⟨a, ha, _⟩ := hc
  exact ⟨hrad, a, ha⟩

/-- For any nonempty compact subset `A` of a length space `X`, `subsetCenter A` equals the union
of the centers of those connected components of `A` attaining `subsetRadius A`. -/
theorem subsetCenter_eq_biUnion_connectedComponentIn_of_isCompact {A : Set X}
    (hA : IsCompact A) (hne : A.Nonempty) :
    subsetCenter A =
      ⋃ a ∈ {x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A},
        subsetCenter (connectedComponentIn A a) := by
  refine subsetCenter_eq_biUnion_connectedComponentIn (subsetCenter_nonempty_of_isCompact hA hne)
    fun a ha ↦ subsetCenter_nonempty_of_isCompact (isCompact_connectedComponentIn hA ha)
      ⟨a, mem_connectedComponentIn ha⟩

end ConnectedComponents

/-! ### Euclidean Specializations -/

section EuclideanSpecializations

/-- For a finite pairwise separated family `{A i}_{i ∈ I}` in `EuclideanSpace ℝ (Fin d)` whose
maximum radius `⨆ i ∈ I, subsetRadius (A i)` is attained by at least one piece with nonempty
center, `subsetCenter (⋃ i ∈ I, A i)` is the union of `subsetCenter (A j)` over those attaining
pieces. -/
theorem euclidean_subsetCenter_biUnion_eq {ι : Type*} {d : ℕ} (I : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hM_ne : ({j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j)).Nonempty}).Nonempty) :
    subsetCenter (⋃ i ∈ I, A i) =
      ⋃ j ∈ {j ∈ (I : Set ι) |
        subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
          (subsetCenter (A j)).Nonempty},
        subsetCenter (A j) := by
  exact subsetCenter_biUnion_eq_of_isLengthSpace I A hsep hM_ne

/-- For a finite pairwise separated family `{A i}_{i ∈ I}` in `EuclideanSpace ℝ (Fin d)` whose
maximum radius `⨆ i ∈ I, subsetRadius (A i)` is attained by at least one piece with nonempty
center, `subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i)`. -/
theorem euclidean_subsetRadius_biUnion_eq {ι : Type*} {d : ℕ} (I : Finset ι)
    (A : ι → Set (EuclideanSpace ℝ (Fin d)))
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (closure (A i)) (A j))
    (hM_ne : ({j ∈ (I : Set ι) |
      subsetRadius (A j) = (⨆ i ∈ I, subsetRadius (A i)) ∧
        (subsetCenter (A j)).Nonempty}).Nonempty) :
    subsetRadius (⋃ i ∈ I, A i) = ⨆ i ∈ I, subsetRadius (A i) := by
  exact subsetRadius_biUnion_eq_of_isLengthSpace I A hsep hM_ne

/-- For a subset `A` of `EuclideanSpace ℝ (Fin d)` such that `A` and each of its connected
components `connectedComponentIn A a` (`a ∈ A`) have nonempty centers, `subsetCenter A` equals the
union of the centers of those connected components of `A` attaining `subsetRadius A`. -/
theorem euclidean_subsetCenter_connectedComponents {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hne : (subsetCenter A).Nonempty)
    (hcomp : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty) :
    subsetCenter A =
      ⋃ a ∈ {x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A},
        subsetCenter (connectedComponentIn A a) := by
  exact subsetCenter_eq_biUnion_connectedComponentIn hne hcomp

/-- For a subset `A` of `EuclideanSpace ℝ (Fin d)` such that `A` and each of its connected
components `connectedComponentIn A a` (`a ∈ A`) have nonempty centers, `subsetRadius A` equals the
supremum of the radii of the connected components of `A`. -/
theorem euclidean_subsetRadius_connectedComponents {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))}
    (hne : (subsetCenter A).Nonempty)
    (hcomp : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty) :
    subsetRadius A = ⨆ a : A, subsetRadius (connectedComponentIn A a.1) := by
  exact subsetRadius_eq_iSup_connectedComponentIn hne hcomp

/-- For any nonempty compact subset `A` of `EuclideanSpace ℝ (Fin d)`, `subsetCenter A` equals the
union of the centers of those connected components of `A` with maximum radius `subsetRadius A`. -/
theorem euclidean_subsetCenter_connectedComponents_of_isCompact {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hne : A.Nonempty) :
    subsetCenter A =
      ⋃ a ∈ {x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A},
        subsetCenter (connectedComponentIn A a) := by
  exact subsetCenter_eq_biUnion_connectedComponentIn_of_isCompact hA hne

/-- For any nonempty compact subset `A` of `EuclideanSpace ℝ (Fin d)`, `subsetRadius A` equals the
maximum of `subsetRadius (connectedComponentIn A a)` over `a ∈ A`. -/
theorem euclidean_subsetRadius_connectedComponents_of_isCompact {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsCompact A) (hne : A.Nonempty) :
    subsetRadius A = (⨆ a : A, subsetRadius (connectedComponentIn A a.1)) ∧
      ({x ∈ A | subsetRadius (connectedComponentIn A x) = subsetRadius A}).Nonempty := by
  exact subsetRadius_eq_iSup_connectedComponentIn_of_isCompact hA hne

end EuclideanSpecializations

end Papers.arxiv_2406_15772
