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

public import Papers.arxiv_2406_15772.ErrataTailSet
import Papers.arxiv_2406_15772.Examples
import Papers.arxiv_2406_15772.FiniteUnion

/-!
# Separated-Union and Connected-Component Attainment Counterexamples

This module establishes compiling Lean 4 counterexamples on the Euclidean subspaces
`Papers.arxiv_2406_15772.TwoLineSpace` and `EuclideanSpace ℝ (Fin 1)` satisfying all standing and
local assumptions for the Section 5 strict semi-radius claims and the Section 6 Euclidean
connected-component remark of Badra and Singh, *Center and radius of a subset of metric space*
(`arXiv:2406.15772v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_15772.erratum_thm4_2_part1`: counterexample on `TwoLineSpace` with
  `A = erratum2A` and `B₁ = [-1/2, 1/2] × {1/2}` (`subsetRadius B₁ < subsetRadius A < ⊤`,
  `subsetCenter A \ centerTrim A B₁ = ∅`, yet `subsetSemiRadius (A ∪ B₁) = subsetRadius A`).
- `Papers.arxiv_2406_15772.erratum_thm4_2_part2`: counterexample on `TwoLineSpace` with
  `A = erratum2A` and `B₂ = [-3/2, 1/2] × {1/2}` (`subsetRadius A = subsetRadius B₂ < ⊤`,
  `(subsetCenter A \ centerTrim A B₂) ∪ (subsetCenter B₂ \ centerTrim B₂ A) = ∅`, yet
  `subsetSemiRadius (A ∪ B₂) = subsetRadius A`).
- `Papers.arxiv_2406_15772.erratum_thm4_3_part2`: counterexample on `TwoLineSpace` with
  `A = tailBottomSet` and `B = [39/2, 43/2] × {1/2}` (`subsetRadius B < subsetRadius A = ⊤`,
  `subsetSemiRadius A ≤ subsetRadius B`, `subsetCenter B \ centerTrim B A = ∅`, yet
  `subsetSemiRadius (A ∪ B) = subsetRadius B`).
- `Papers.arxiv_2406_15772.erratum_line1015_euclidean_connectedComponents`: counterexample on
  `EuclideanSpace ℝ (Fin 1)` showing that an unbounded disconnected proper subset can have empty
  center and infinite radius while all connected components have nonempty centers and radii `< 1/2`
  with supremum `1/2`.

## Source correspondence

- `arXiv:2406.15772v1`, Section 5, Theorem 5.3 (`\label{4.2}`(i)–(ii)) and Theorem 5.6(ii)
  (`\label{4.3}`(ii)); Section 6, Remark at lines 1015–1017.

## Formalization Notes

Demonstrates that without compactness or center nonemptiness, strict pointwise frontier distance
bounds on `A ∪ B` do not force `subsetSemiRadius (A ∪ B)` below the larger finite component radius,
and unbounded disconnected proper subsets of Euclidean space need not attain a maximum component
radius; see `README.md#formalization-notes`, items 2, 3, and 6, and the repaired theorems in
`Papers/arxiv_2406_15772/Union.lean` and `Papers/arxiv_2406_15772/FiniteUnion.lean`.
-/

public section

namespace Papers.arxiv_2406_15772

open Metric Set Topology
open scoped ENNReal

section ErrataUnionCounterexamples

private lemma sqrt_half_lt_one : Real.sqrt (1 / 2 : ℝ) < 1 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma snd_zero_of_mem_erratum2A {p : TwoLineSpace} (hp : p ∈ erratum2A) :
    p.1 1 = 0 := by
  rcases mem_erratum2A_iff.mp hp with h | h
  · exact (mem_headBottomSet_iff.mp h).1
  · exact (mem_tailBottomSet_iff.mp h).1

/-- On the Euclidean subspace `TwoLineSpace`, `erratum2A` and
`B₁ = {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (-1 / 2) (1 / 2)}` are nonclopen subsets with disjoint
closures, `subsetRadius B₁ < subsetRadius erratum2A < ⊤`, and
`subsetCenter erratum2A \ centerTrim erratum2A B₁ = ∅`, yet
`subsetSemiRadius (erratum2A ∪ B₁) = subsetRadius erratum2A`. -/
theorem erratum_thm4_2_part1 :
    let B₁ : Set TwoLineSpace := {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (-1 / 2) (1 / 2)}
    ¬ IsClopen erratum2A ∧ ¬ IsClopen B₁ ∧
      Disjoint (closure erratum2A) (closure B₁) ∧
      (Disjoint (closure erratum2A) B₁ ∧ Disjoint erratum2A (closure B₁)) ∧
      subsetRadius B₁ < subsetRadius erratum2A ∧ subsetRadius erratum2A ≠ ⊤ ∧
      subsetCenter erratum2A \ centerTrim erratum2A B₁ = ∅ ∧
      subsetSemiRadius (erratum2A ∪ B₁) = subsetRadius erratum2A := by
  intro B₁
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  have h12 : (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 / 2 := Or.inr rfl
  obtain ⟨hAnclop, hAcent, hArad⟩ := erratum2A_props
  obtain ⟨hBnclop, _, hBrad⟩ :=
    twoLine_center_radius_horizontal_Icc (by norm_num : (-1 / 2 : ℝ) < 1 / 2) h12
  have hBrad' : subsetRadius B₁ = ENNReal.ofReal (1 / 2) := by
    rw [hBrad]; norm_num
  have hdisj : Disjoint (closure erratum2A) (closure B₁) :=
    twoLine_disjoint_closure_bottom_top erratum2A B₁
      (fun _ h ↦ snd_zero_of_mem_erratum2A h) (fun _ h ↦ h.1)
  have hsep : Disjoint (closure erratum2A) B₁ ∧ Disjoint erratum2A (closure B₁) :=
    twoLine_sep_bottom_top erratum2A B₁ (fun _ h ↦ snd_zero_of_mem_erratum2A h) (fun _ h ↦ h.1)
  have hB_lt_A : subsetRadius B₁ < subsetRadius erratum2A := by
    rw [hBrad', hArad]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hAfin : subsetRadius erratum2A ≠ ⊤ := hArad ▸ ENNReal.ofReal_ne_top
  have htrim : subsetCenter erratum2A \ centerTrim erratum2A B₁ = ∅ := by
    rw [hAcent, eq_empty_iff_forall_notMem]
    rintro p ⟨rfl, hnt⟩
    apply hnt
    rw [mem_centerTrim_iff]
    refine ⟨by rw [hAcent]; rfl, ?_⟩
    rw [hArad]
    have hq_fr : twoLinePt (1 / 2) (1 / 2) h12 ∈ frontier B₁ := by
      rw [twoLine_frontier_horizontal_Icc (by norm_num : (-1 / 2 : ℝ) < 1 / 2) h12]
      exact Or.inr rfl
    refine (infEDist_le_edist_of_mem hq_fr).trans_lt ?_
    rw [edist_dist, twoLinePt_dist_diff_y _ _ _ _ h0 h12 (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [show (Real.sqrt ((0 - 1 / 2 : ℝ) ^ 2 + 1 / 4) : ℝ) = Real.sqrt (1 / 2) by norm_num]
    exact sqrt_half_lt_one
  have hsrad_le : subsetSemiRadius (erratum2A ∪ B₁) ≤ subsetRadius erratum2A := by
    refine (subsetSemiRadius_union_le hsep).trans ?_
    rw [max_eq_left hB_lt_A.le]
  have hsrad_ge : subsetRadius erratum2A ≤ subsetSemiRadius (erratum2A ∪ B₁) := by
    rw [hArad]
    exact tailBottomSet_sup_union_ge_one (Or.inl rfl) hsep
      (twoLine_horizontal_Icc_far_from_tail (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by norm_num))
  exact ⟨hAnclop, hBnclop, hdisj, hsep, hB_lt_A, hAfin, htrim, le_antisymm hsrad_le hsrad_ge⟩

/-- On the Euclidean subspace `TwoLineSpace`, `erratum2A` and
`B₂ = {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (-3 / 2) (1 / 2)}` are nonclopen subsets with disjoint
closures, `subsetRadius erratum2A = subsetRadius B₂ < ⊤`, and
`(subsetCenter erratum2A \ centerTrim erratum2A B₂) ∪
  (subsetCenter B₂ \ centerTrim B₂ erratum2A) = ∅`, yet
`subsetSemiRadius (erratum2A ∪ B₂) = subsetRadius erratum2A`. -/
theorem erratum_thm4_2_part2 :
    let B₂ : Set TwoLineSpace := {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (-3 / 2) (1 / 2)}
    ¬ IsClopen erratum2A ∧ ¬ IsClopen B₂ ∧
      Disjoint (closure erratum2A) (closure B₂) ∧
      (Disjoint (closure erratum2A) B₂ ∧ Disjoint erratum2A (closure B₂)) ∧
      subsetRadius erratum2A = subsetRadius B₂ ∧ subsetRadius erratum2A ≠ ⊤ ∧
      (subsetCenter erratum2A \ centerTrim erratum2A B₂) ∪
        (subsetCenter B₂ \ centerTrim B₂ erratum2A) = ∅ ∧
      subsetSemiRadius (erratum2A ∪ B₂) = subsetRadius erratum2A := by
  intro B₂
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  have h12 : (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 / 2 := Or.inr rfl
  obtain ⟨hAnclop, hAcent, hArad⟩ := erratum2A_props
  obtain ⟨hBnclop, hBcent, hBrad⟩ :=
    twoLine_center_radius_horizontal_Icc (by norm_num : (-3 / 2 : ℝ) < 1 / 2) h12
  have hBrad' : subsetRadius B₂ = ENNReal.ofReal 1 := by
    rw [hBrad]; norm_num
  have hBcent' : subsetCenter B₂ = {twoLinePt (-1 / 2) (1 / 2) h12} := by
    rw [hBcent]; norm_num
  have hdisj : Disjoint (closure erratum2A) (closure B₂) :=
    twoLine_disjoint_closure_bottom_top erratum2A B₂
      (fun _ h ↦ snd_zero_of_mem_erratum2A h) (fun _ h ↦ h.1)
  have hsep : Disjoint (closure erratum2A) B₂ ∧ Disjoint erratum2A (closure B₂) :=
    twoLine_sep_bottom_top erratum2A B₂ (fun _ h ↦ snd_zero_of_mem_erratum2A h) (fun _ h ↦ h.1)
  have hreq : subsetRadius erratum2A = subsetRadius B₂ := hArad.trans hBrad'.symm
  have hAfin : subsetRadius erratum2A ≠ ⊤ := hArad ▸ ENNReal.ofReal_ne_top
  have htrimA : subsetCenter erratum2A \ centerTrim erratum2A B₂ = ∅ := by
    rw [hAcent, eq_empty_iff_forall_notMem]
    rintro p ⟨rfl, hnt⟩
    apply hnt
    rw [mem_centerTrim_iff]
    refine ⟨by rw [hAcent]; rfl, ?_⟩
    rw [hArad]
    have hq_fr : twoLinePt (1 / 2) (1 / 2) h12 ∈ frontier B₂ := by
      rw [twoLine_frontier_horizontal_Icc (by norm_num : (-3 / 2 : ℝ) < 1 / 2) h12]
      exact Or.inr rfl
    refine (infEDist_le_edist_of_mem hq_fr).trans_lt ?_
    rw [edist_dist, twoLinePt_dist_diff_y _ _ _ _ h0 h12 (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [show (Real.sqrt ((0 - 1 / 2 : ℝ) ^ 2 + 1 / 4) : ℝ) = Real.sqrt (1 / 2) by norm_num]
    exact sqrt_half_lt_one
  have htrimB : subsetCenter B₂ \ centerTrim B₂ erratum2A = ∅ := by
    rw [hBcent', eq_empty_iff_forall_notMem]
    rintro p ⟨rfl, hnt⟩
    apply hnt
    rw [mem_centerTrim_iff]
    refine ⟨by rw [hBcent']; rfl, ?_⟩
    rw [hBrad']
    have hq_fr : twoLinePt (-1) 0 h0 ∈ frontier erratum2A := by
      rw [erratum2A_def, Topology.frontier_union_eq_of_disjoint_closure
        sep_headBottom_tailBottom.1 sep_headBottom_tailBottom.2]
      refine Or.inl ?_
      rw [headBottomSet_def, twoLine_frontier_horizontal_Icc (by norm_num : (-1 : ℝ) < 1) h0]
      exact Or.inl rfl
    refine (infEDist_le_edist_of_mem hq_fr).trans_lt ?_
    rw [edist_dist, twoLinePt_dist_diff_y _ _ _ _ h12 h0 (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [show (Real.sqrt ((-1 / 2 - -1 : ℝ) ^ 2 + 1 / 4) : ℝ) = Real.sqrt (1 / 2) by norm_num]
    exact sqrt_half_lt_one
  have htrim : (subsetCenter erratum2A \ centerTrim erratum2A B₂) ∪
      (subsetCenter B₂ \ centerTrim B₂ erratum2A) = ∅ := by
    rw [htrimA, htrimB, union_empty]
  have hsrad_le : subsetSemiRadius (erratum2A ∪ B₂) ≤ subsetRadius erratum2A := by
    refine (subsetSemiRadius_union_le hsep).trans ?_
    rw [← hreq, max_self]
  have hsrad_ge : subsetRadius erratum2A ≤ subsetSemiRadius (erratum2A ∪ B₂) := by
    rw [hArad]
    exact tailBottomSet_sup_union_ge_one (Or.inl rfl) hsep
      (twoLine_horizontal_Icc_far_from_tail (by norm_num : (-3 / 2 : ℝ) < 1 / 2) (by norm_num))
  exact ⟨hAnclop, hBnclop, hdisj, hsep, hreq, hAfin, htrim, le_antisymm hsrad_le hsrad_ge⟩

/-- On the Euclidean subspace `TwoLineSpace`, `tailBottomSet` and
`B = {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (39 / 2) (43 / 2)}` are nonclopen subsets with disjoint
closures satisfying `subsetRadius B < subsetRadius tailBottomSet = ⊤`,
`subsetSemiRadius tailBottomSet ≤ subsetRadius B`, and
`subsetCenter B \ centerTrim B tailBottomSet = ∅`, yet
`subsetSemiRadius (tailBottomSet ∪ B) = subsetRadius B`. -/
theorem erratum_thm4_3_part2 :
    let B : Set TwoLineSpace := {p | p.1 1 = 1 / 2 ∧ p.1 0 ∈ Icc (39 / 2) (43 / 2)}
    ¬ IsClopen tailBottomSet ∧ ¬ IsClopen B ∧
      Disjoint (closure tailBottomSet) (closure B) ∧
      (Disjoint (closure tailBottomSet) B ∧ Disjoint tailBottomSet (closure B)) ∧
      subsetRadius B < subsetRadius tailBottomSet ∧
      subsetRadius tailBottomSet = ⊤ ∧
      subsetSemiRadius tailBottomSet ≤ subsetRadius B ∧
      subsetCenter B \ centerTrim B tailBottomSet = ∅ ∧
      subsetSemiRadius (tailBottomSet ∪ B) = subsetRadius B := by
  intro B
  have h0 : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2 := Or.inl rfl
  have h12 : (1 / 2 : ℝ) = 0 ∨ (1 / 2 : ℝ) = 1 / 2 := Or.inr rfl
  obtain ⟨hAnclop, _, hArad, hAsrad⟩ := tailBottomSet_props
  obtain ⟨hBnclop, hBcent, hBrad⟩ :=
    twoLine_center_radius_horizontal_Icc (by norm_num : (39 / 2 : ℝ) < 43 / 2) h12
  have hBrad' : subsetRadius B = ENNReal.ofReal 1 := by
    rw [hBrad]; norm_num
  have hBcent' : subsetCenter B = {twoLinePt (41 / 2) (1 / 2) h12} := by
    rw [hBcent]; norm_num
  have hdisj : Disjoint (closure tailBottomSet) (closure B) :=
    twoLine_disjoint_closure_bottom_top tailBottomSet B
      (fun _ h ↦ (mem_tailBottomSet_iff.mp h).1) (fun _ h ↦ h.1)
  have hsep : Disjoint (closure tailBottomSet) B ∧ Disjoint tailBottomSet (closure B) :=
    twoLine_sep_bottom_top tailBottomSet B
      (fun _ h ↦ (mem_tailBottomSet_iff.mp h).1) (fun _ h ↦ h.1)
  have hB_lt_A : subsetRadius B < subsetRadius tailBottomSet := by
    rw [hBrad', hArad]; exact ENNReal.ofReal_lt_top
  have hsle : subsetSemiRadius tailBottomSet ≤ subsetRadius B := by
    rw [hAsrad, hBrad']
  have htrimB : subsetCenter B \ centerTrim B tailBottomSet = ∅ := by
    rw [hBcent', eq_empty_iff_forall_notMem]
    rintro p ⟨rfl, hnt⟩
    apply hnt
    rw [mem_centerTrim_iff]
    refine ⟨by rw [hBcent']; rfl, ?_⟩
    rw [hBrad']
    have hq_fr : twoLinePt 20 0 h0 ∈ frontier tailBottomSet := by
      rw [tailBottomSet_frontier]
      refine ⟨twoLinePt_snd _ _ _, 2, le_rfl, Or.inl ?_⟩
      rw [twoLinePt_fst]
      norm_num
    refine (infEDist_le_edist_of_mem hq_fr).trans_lt ?_
    rw [edist_dist, twoLinePt_dist_diff_y _ _ _ _ h12 h0 (by norm_num)]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [show (Real.sqrt ((41 / 2 - 20 : ℝ) ^ 2 + 1 / 4) : ℝ) = Real.sqrt (1 / 2) by norm_num]
    exact sqrt_half_lt_one
  have hsrad_le : subsetSemiRadius (tailBottomSet ∪ B) ≤ subsetRadius B := by
    rw [subsetSemiRadius_le_iff, hBrad']
    intro x hx
    exact (infEDist_frontier_union_lt_of_subsetRadius_eq_top
      hsep hAnclop hArad hsle htrimB hx).le.trans (by rw [hBrad'])
  have hsrad_ge : subsetRadius B ≤ subsetSemiRadius (tailBottomSet ∪ B) := by
    rw [hBrad']
    exact tailBottomSet_sup_union_ge_one (Or.inr rfl) hsep
      (twoLine_horizontal_Icc_far_from_tail (by norm_num : (39 / 2 : ℝ) < 43 / 2) (by norm_num))
  exact ⟨hAnclop, hBnclop, hdisj, hsep, hB_lt_A, hArad, hsle, htrimB, le_antisymm hsrad_le hsrad_ge⟩

private noncomputable def lineIso : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 ![x]
  invFun p := p 0
  left_inv x := by simp
  right_inv p := by ext i; fin_cases i; simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]

private lemma image_connectedComponentIn_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y) {S : Set X} {x : X} (hx : x ∈ S) :
    connectedComponentIn (f '' S) (f x) = f '' connectedComponentIn S x := by
  refine subset_antisymm ?_ ?_
  · intro y hy
    have hsub : f.symm '' connectedComponentIn (f '' S) (f x) ⊆ connectedComponentIn S x := by
      have hpre : IsPreconnected (f.symm '' connectedComponentIn (f '' S) (f x)) :=
        isPreconnected_connectedComponentIn.image f.symm f.symm.continuous.continuousOn
      have hS : f.symm '' connectedComponentIn (f '' S) (f x) ⊆ S := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, rfl⟩ := connectedComponentIn_subset _ _ hz
        simpa using hw
      refine hpre.subset_connectedComponentIn ?_ hS
      exact ⟨f x, mem_connectedComponentIn (mem_image_of_mem f hx), f.left_inv x⟩
    exact ⟨f.symm y, hsub (mem_image_of_mem f.symm hy), f.right_inv y⟩
  · exact (isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
      ).subset_connectedComponentIn (mem_image_of_mem f (mem_connectedComponentIn hx))
      (image_mono (connectedComponentIn_subset S x))

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the unqualified Section 6 remark (lines
1015–1017): `A = {p | ∃ n ≥ 1, p 0 ∈ [n + 1 / n, n + 1]}` is a nonempty disconnected proper subset
whose connected components all have nonempty centers and radii `< 1 / 2` with supremum `1 / 2`,
whereas `subsetCenter A = ∅`, `subsetRadius A = ⊤ ≠ 1 / 2`, and no connected component of `A`
attains maximum radius. -/
theorem erratum_line1015_euclidean_connectedComponents :
    let A : Set (EuclideanSpace ℝ (Fin 1)) :=
      {p | ∃ n : ℕ, 1 ≤ n ∧ p 0 ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}
    A.Nonempty ∧ A ≠ Set.univ ∧ ¬ IsPreconnected A ∧
      (∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty) ∧
      (∀ a ∈ A, subsetRadius (connectedComponentIn A a) < ENNReal.ofReal (1 / 2)) ∧
      (⨆ a : A, subsetRadius (connectedComponentIn A a.1)) = ENNReal.ofReal (1 / 2) ∧
      subsetCenter A = ∅ ∧ subsetRadius A = ⊤ ∧
      subsetRadius A ≠ (⨆ a : A, subsetRadius (connectedComponentIn A a.1)) ∧
      {x ∈ A | subsetRadius (connectedComponentIn A x) =
        ⨆ a : A, subsetRadius (connectedComponentIn A a.1)} = ∅ := by
  intro A
  let Ar : Set ℝ := {x | ∃ n : ℕ, 1 ≤ n ∧ x ∈ Icc ((n : ℝ) + 1 / n) (n + 1)}
  have hA_img : A = lineIso '' Ar := by
    ext p; constructor
    · intro hp; exact ⟨p 0, hp, lineIso.right_inv p⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  have h2_Ar : (2 : ℝ) ∈ Ar := ⟨1, le_rfl, by norm_num, by norm_num⟩
  have h3_Ar : (3 : ℝ) ∈ Ar := ⟨2, by omega, by norm_num, by norm_num⟩
  have hne : A.Nonempty := ⟨lineIso 2, hA_img ▸ mem_image_of_mem lineIso h2_Ar⟩
  have hproper : A ≠ Set.univ := fun hu ↦ by
    have h0A : lineIso 0 ∈ A := hu.symm ▸ mem_univ (lineIso 0)
    obtain ⟨n, hn1, hlo, _⟩ := h0A
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have : (0 : ℝ) ≤ 1 / n := by positivity
    have h00 : (lineIso 0) 0 = 0 := rfl
    linarith
  have hnpre : ¬ IsPreconnected A := fun hpre ↦ by
    have hpre_r : IsPreconnected Ar := by
      have himg : lineIso.symm '' A = Ar := by
        rw [hA_img, ← image_comp]; exact image_id' _
      exact himg ▸ hpre.image lineIso.symm lineIso.symm.continuous.continuousOn
    have h22 : (2.2 : ℝ) ∈ Ar :=
      hpre_r.Icc_subset h2_Ar h3_Ar (show (2.2 : ℝ) ∈ Icc 2 3 from ⟨by norm_num, by norm_num⟩)
    obtain ⟨n, hn1, hlo, hhi⟩ := h22
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · norm_num at hhi
    · rcases eq_or_lt_of_le (show 2 ≤ n from hn2) with rfl | hn3
      · norm_num at hlo
      · have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        have : (0 : ℝ) ≤ 1 / n := by positivity
        linarith
  have hcc_r : ∀ {x : ℝ} {n : ℕ}, 1 ≤ n → x ∈ Icc ((n : ℝ) + 1 / n) (n + 1) →
      connectedComponentIn Ar x = Icc ((n : ℝ) + 1 / n) (n + 1) := by
    intro x n hn1 hx
    refine subset_antisymm ?_
      (isPreconnected_Icc.subset_connectedComponentIn hx fun y hy ↦ ⟨n, hn1, hy⟩)
    intro y hy
    have hxAr : x ∈ Ar := ⟨n, hn1, hx⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn_inv1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn1) hn_pos.le
    constructor
    · by_contra hlt; push Not at hlt
      let z : ℝ := max y ((n : ℝ) + 1 / (2 * n))
      have hz_lt : z < (n : ℝ) + 1 / n := max_lt hlt (by
        have : 1 / (2 * (n : ℝ)) < 1 / n :=
          one_div_lt_one_div_of_lt hn_pos (by linarith)
        linarith)
      have hz_gt : (n : ℝ) < z :=
        lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (le_max_right _ _)
      have hz_yx : z ∈ Icc y x := ⟨le_max_left _ _, hz_lt.le.trans hx.1⟩
      have hz_mem : z ∈ Ar := connectedComponentIn_subset Ar x
        (isPreconnected_connectedComponentIn.Icc_subset hy
          (mem_connectedComponentIn hxAr) hz_yx)
      obtain ⟨k, _, hk_lo, hk_hi⟩ := hz_mem
      by_cases hkn : k < n
      · have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
        linarith
      · rcases eq_or_lt_of_le (Nat.le_of_not_lt hkn) with rfl | hnk
        · linarith
        · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast hnk
          have : (0 : ℝ) < 1 / k := by positivity
          linarith
    · by_contra hgt; push Not at hgt
      let z : ℝ := min y ((n : ℝ) + 1 + 1 / (2 * (n + 1)))
      have hz_gt : (n : ℝ) + 1 < z := lt_min hgt (lt_add_of_pos_right _ (by positivity))
      have hz_lt : z < (n : ℝ) + 1 + 1 / (n + 1) := (min_le_right _ _).trans_lt (by
        have : 1 / (2 * ((n : ℝ) + 1)) < 1 / (n + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith)
      have hn1_inv1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hz_xy : z ∈ Icc x y := ⟨hx.2.trans hz_gt.le, min_le_left _ _⟩
      have hz_mem : z ∈ Ar := connectedComponentIn_subset Ar x
        (isPreconnected_connectedComponentIn.Icc_subset
          (mem_connectedComponentIn hxAr) hy hz_xy)
      obtain ⟨k, _, hk_lo, hk_hi⟩ := hz_mem
      by_cases hkn : k ≤ n
      · have : (k : ℝ) ≤ n := by exact_mod_cast hkn
        linarith
      · push Not at hkn
        rcases eq_or_lt_of_le (show n + 1 ≤ k from hkn) with rfl | hnk2
        · push_cast at hk_lo; linarith
        · have : (n : ℝ) + 2 ≤ k := by exact_mod_cast hnk2
          have : (0 : ℝ) < 1 / k := by positivity
          linarith
  have hcomp_props : ∀ a ∈ A, (subsetCenter (connectedComponentIn A a)).Nonempty ∧
      subsetRadius (connectedComponentIn A a) < ENNReal.ofReal (1 / 2) := by
    intro a ha
    rw [hA_img] at ha ⊢
    obtain ⟨x, hx, rfl⟩ := ha
    have hx_mem : x ∈ Ar := hx
    obtain ⟨n, hn1, hxn⟩ := hx
    have hcc_iso : connectedComponentIn (lineIso '' Ar) (lineIso x) =
        lineIso '' connectedComponentIn Ar x :=
      image_connectedComponentIn_homeomorph lineIso.toHomeomorph hx_mem
    rw [hcc_iso, hcc_r hn1 hxn]
    have hcmp : (subsetCenter (Icc ((n : ℝ) + 1 / n) (n + 1))).Nonempty :=
      subsetCenter_nonempty_of_isCompact isCompact_Icc ⟨x, hxn⟩
    refine ⟨(subsetCenter_nonempty_iff_of_isometryEquiv lineIso _).mp hcmp, ?_⟩
    rw [subsetRadius_image_isometryEquiv]
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have h22 : Icc (((1 : ℕ) : ℝ) + 1 / (1 : ℕ)) ((1 : ℕ) + 1) = {(2 : ℝ)} := by
        norm_num
      rw [h22, subsetRadius_of_interior_eq_empty (singleton_nonempty 2) (interior_singleton 2)]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    · have hlt_end : (n : ℝ) + 1 / n < n + 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        linarith
      rw [subsetRadius_Icc_real hlt_end]
      refine (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr ?_
      have : (0 : ℝ) < 1 / n := by positivity
      linarith
  obtain ⟨hc_r, hr_r, hs_r⟩ := example_3_7_real
  have hcentA : subsetCenter A = ∅ := by
    rw [hA_img, ← image_subsetCenter, hc_r, image_empty]
  have hradA : subsetRadius A = ⊤ := by rw [hA_img, subsetRadius_image_isometryEquiv, hr_r]
  have hsradA : subsetSemiRadius A = ENNReal.ofReal (1 / 2) := by
    rw [hA_img, subsetSemiRadius_image_isometryEquiv, hs_r]
  have hsup : (⨆ a : A, subsetRadius (connectedComponentIn A a.1)) = ENNReal.ofReal (1 / 2) := by
    rw [← hsradA, subsetSemiRadius_eq_iSup_connectedComponentIn A]
    exact iSup_congr fun a ↦
      (subsetSemiRadius_eq_subsetRadius_of_nonempty (hcomp_props a.1 a.2).1).symm
  have hemp_max : {x ∈ A | subsetRadius (connectedComponentIn A x) =
      ⨆ a : A, subsetRadius (connectedComponentIn A a.1)} = ∅ := by
    rw [hsup, eq_empty_iff_forall_notMem]
    rintro a ⟨ha, heq⟩
    exact (hcomp_props a ha).2.ne heq
  exact ⟨hne, hproper, hnpre, fun a ha ↦ (hcomp_props a ha).1,
    fun a ha ↦ (hcomp_props a ha).2, hsup, hcentA, hradA,
    by rw [hradA, hsup]; exact ENNReal.top_ne_ofReal, hemp_max⟩

end ErrataUnionCounterexamples

end Papers.arxiv_2406_15772
