module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, Oleg Verbitsky, Maksim
   Zhukovskii, "New Bounds for the Optimal Density of Covering Single-Insertion Codes via the
   Turán Density", arXiv:2409.06425 (v3), https://arxiv.org/abs/2409.06425, DOI:
   https://doi.org/10.1109/tit.2025.3557393. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.HunterWorsley
public import Papers.arxiv_2409_06425.AnalyticLimit

import Papers.arxiv_2409_06425.LowerBound
import Papers.arxiv_2409_06425.TuranBridge
import Papers.arxiv_2409_06425.TuranEquality

/-!
# Sunflower Kernel Symmetry, Splinter Stability, and Sharpness Disproofs

This module formalizes the sunflower-decomposition and splinter-symmetrization stability machinery
of Section 6 (`\label{s:further}`, lines 684–847) together with the exact `r = 2` single-insertion
covering density `s(3, 2) = 1 / 2` and the compiling errata disproofs for Theorem `\ref{thm:intro}`
at `r = 1, 2` and for the non-consecutive deletion-lift star bound (`lines 706–722` and Appendix
`lines 1043–1045`) from Oleg Pikhurko, Oleg Verbitsky, and Maksim Zhukovskii, *New bounds for the
optimal density of covering single-insertion codes via the Turán density*
(`arXiv:2409.06425v3`, `cover-arxiv-3.tex`):

1. **Sunflower kernel, petals, and residual (`lines 691–715`)**:
   `sunflowerKernel`, `sunflowerPetal`, `sunflowerResidual`, `sunflowerResidualDiff`, equivalence
   with `MeasureTheory.multiResidual` for covering codes (`sunflowerResidualDiff_eq_multiResidual`),
   residual covering (`sunflowerResidual_subset_iUnion_sunflowerResidualDiff`), and the star-tree
   refinement of the Hunter–Worsley inverse Bonferroni inequality
   (`measureReal_iUnion_delLift_le_sub_sunflowerResidualDiff`,
   `measureReal_sunflowerResidualDiff_le`).
2. **Symmetry of the trimmed sunflower kernel (`\label{cl:K-sym}`, lines 735–750)**:
   `isSymmetric_sunflowerKernel_sdiff_symmClosure`, proved unconditionally via adjacent coordinate
   transpositions generating `Equiv.Perm (Fin (r + 1))`.
3. **Splinters, extension-deletion sets, and near-symmetry stability (`\label{eq:Cde}`,
   lines 755–847)**:
   `splinter`, `smallSplinterCode`, `extDelSet`, `badExtCode`,
   `measureReal_smallSplinterCode_le`, `measureReal_symmClosure_badExtCode_le`,
   `symmClosure_diff_subset_of_splinter`,
   `measureReal_symmClosure_le_add_sqrt_symmClosure_sunflowerResidual`, and
   `symmAnalyticCoveringDensity_le_add_sqrt_measureReal_sunflowerResidual`.
4. **Exact `r = 2` density and compiling errata counterexamples**:
   `coveringDensity_three_two`, `not_inv_lt_coveringDensity_one_two`,
   `exists_not_inv_lt_coveringDensity_one_two`,
   `exists_delLift_nonconsecutive_inter_lt_sq_and_sunflowerResidualDiff_gt`, and
   `exists_measureReal_symmClosure_sunflowerResidual_gt_factorial_mul`.

## Main declarations

- `Papers.arxiv_2409_06425.sunflowerKernel`,
  `Papers.arxiv_2409_06425.sunflowerPetal`,
  `Papers.arxiv_2409_06425.sunflowerResidual`,
  `Papers.arxiv_2409_06425.sunflowerResidualDiff`
- `Papers.arxiv_2409_06425.sunflowerResidualDiff_eq_multiResidual`,
  `Papers.arxiv_2409_06425.sunflowerResidual_subset_iUnion_sunflowerResidualDiff`,
  `Papers.arxiv_2409_06425.measureReal_sunflowerResidualDiff_le`
- `Papers.arxiv_2409_06425.isSymmetric_sunflowerKernel_sdiff_symmClosure`
- `Papers.arxiv_2409_06425.splinter`,
  `Papers.arxiv_2409_06425.smallSplinterCode`,
  `Papers.arxiv_2409_06425.extDelSet`,
  `Papers.arxiv_2409_06425.badExtCode`
- `Papers.arxiv_2409_06425.measureReal_smallSplinterCode_le`,
  `Papers.arxiv_2409_06425.measureReal_symmClosure_badExtCode_le`,
  `Papers.arxiv_2409_06425.symmClosure_diff_subset_of_splinter`
- `Papers.arxiv_2409_06425.symmAnalyticCoveringDensity_le_add_sqrt_measureReal_sunflowerResidual`
- `Papers.arxiv_2409_06425.coveringDensity_three_two`,
  `Papers.arxiv_2409_06425.not_inv_lt_coveringDensity_one_two`,
  `Papers.arxiv_2409_06425.exists_not_inv_lt_coveringDensity_one_two`
- `Papers.arxiv_2409_06425.exists_delLift_nonconsecutive_inter_lt_sq_and_sunflowerResidualDiff_gt`
- `Papers.arxiv_2409_06425.exists_measureReal_symmClosure_sunflowerResidual_gt_factorial_mul`

## Source correspondence

- Sunflower decomposition $K, P_i, R, R_i$ and star-tree inverse Bonferroni refinement (Section 6,
  lines 691–715): `sunflowerKernel`, `sunflowerPetal`, `sunflowerResidual`,
  `sunflowerResidualDiff`, `sunflowerResidualDiff_eq_multiResidual`,
  `sunflowerResidual_subset_iUnion_sunflowerResidualDiff`,
  `measureReal_iUnion_delLift_le_sub_sunflowerResidualDiff`,
  `measureReal_sunflowerResidualDiff_le`.
- `\label{cl:K-sym}` (Section 6, lines 735–750):
  `isSymmetric_sunflowerKernel_sdiff_symmClosure`.
- `\label{eq:Cde}` (Section 6, lines 755–769):
  `splinter`, `smallSplinterCode`, `measureReal_smallSplinterCode_le`.
- `\label{cl:W}` (Section 6, lines 770–809):
  `extDelSet`, `badExtCode`, `measureReal_symmClosure_badExtCode_le`.
- `\label{cl:C-sym}` and symmetrization bound (Section 6, lines 814–847):
  `symmClosure_diff_subset_of_splinter`,
  `measureReal_symmClosure_le_add_sqrt_symmClosure_sunflowerResidual`,
  `symmAnalyticCoveringDensity_le_add_sqrt_measureReal_sunflowerResidual`.
- Exact `r = 2` single-insertion covering density (Section 5, line 623):
  `coveringDensity_three_two`.

## Formalization Notes

- **Section 1, Theorem `\label{thm:intro}` (lines 208–214)**: The strict lower bound
  `1 / r < s(r + 1, r)` is stated "for all `r`", whereas `s(2, 1) = 1 = 1 / 1` and
  `s(3, 2) = 1 / 2` (disproved in `not_inv_lt_coveringDensity_one_two` and
  `exists_not_inv_lt_coveringDensity_one_two`). The sharp domain is `3 ≤ r`.
- **Section 6, proof of Theorem `\label{thm:tr-sr}` (`\label{eq:lambdaR}`, lines 706–723 and
  841–847; noted in Appendix lines 1043–1045)**: Applying the star tree `T_j` requires lower
  bounding non-consecutive deletion-lift intersections `λ(C_j ∩ C_i)` by `λ(C)^2`, which fails in
  general: on `Fin 3` (`r = 2`) there is a covering code `C` of cardinality `7` with
  `λ(C_0 ∩ C_2) = 15 / 27 < 49 / 81 = λ(C)^2` and
  `λ(R_0) = 4 / 27 > 10 / 81 = (1 - λ(C))(2 λ(C) - 1)`
  (`exists_delLift_nonconsecutive_inter_lt_sq_and_sunflowerResidualDiff_gt`). In addition, line 842
  bounds `λ(\overline{R})` by `r! λ(R)` whereas `R ⊆ X^{r+1}` has `(r + 1)!` coordinate
  permutations (`exists_measureReal_symmClosure_sunflowerResidual_gt_factorial_mul`), yielding the
  factor `2 * r! * √((r + 1) * λ(R))` on general probability spaces. As the authors show in the
  Appendix, `s(k, r) = t(k, r)` holds unconditionally via random linear orderings, rendering
  Theorem `\label{thm:tr-sr}` and Corollaries `\label{cor:s-t-lower}`, and `\label{cor:s43}`
  unconditionally valid for `3 ≤ r`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set
open scoped ENNReal Topology

namespace Papers.arxiv_2409_06425

/-! ### 1. Sunflower kernel, petals, residual, and star-refinement inequalities -/

/-- The sunflower kernel `K = ⋂ i : Fin (r + 1), delLift i C` of `C ⊆ X^r` inside `X^{r+1}`,
consisting of all `(r + 1)`-tuples whose deletion at every coordinate lies in `C`. -/
def sunflowerKernel {X : Type*} {r : ℕ} (C : Set (Fin r → X)) : Set (Fin (r + 1) → X) :=
  ⋂ i : Fin (r + 1), delLift i C

theorem sunflowerKernel_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) :
    sunflowerKernel C = ⋂ i : Fin (r + 1), delLift i C := rfl

@[simp, grind =]
theorem mem_sunflowerKernel_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)}
    {x : Fin (r + 1) → X} :
    x ∈ sunflowerKernel C ↔ ∀ i : Fin (r + 1), x ∈ delLift i C := Set.mem_iInter

/-- If `C ⊆ X^r` is measurable, then `sunflowerKernel C` is measurable in `X^{r+1}`. -/
theorem measurableSet_sunflowerKernel {X : Type*} [MeasurableSpace X] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) :
    MeasurableSet (sunflowerKernel C) :=
  MeasurableSet.iInter fun i ↦ measurableSet_delLift i hC

/-- If `C ⊆ X^r` is `μ^r`-null-measurable on a probability space `(X, μ)`, then
`sunflowerKernel C` is `μ^{r+1}`-null-measurable. -/
theorem nullMeasurableSet_sunflowerKernel {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    NullMeasurableSet (sunflowerKernel C) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  NullMeasurableSet.iInter fun i ↦ nullMeasurableSet_delLift i hC

/-- The `i`-th sunflower petal `P_i = C_i \ ⋃_{j ≠ i} C_j` of `C ⊆ X^r` inside `X^{r+1}`,
consisting of all `(r + 1)`-tuples belonging to `delLift i C` and to no other deletion lift. -/
def sunflowerPetal {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (i : Fin (r + 1)) :
    Set (Fin (r + 1) → X) :=
  delLift i C \ ⋃ j ∈ Finset.univ.erase i, delLift j C

theorem sunflowerPetal_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (i : Fin (r + 1)) :
    sunflowerPetal C i = delLift i C \ ⋃ j ∈ Finset.univ.erase i, delLift j C := rfl

@[simp, grind =]
theorem mem_sunflowerPetal_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)}
    {i : Fin (r + 1)} {x : Fin (r + 1) → X} :
    x ∈ sunflowerPetal C i ↔
      x ∈ delLift i C ∧ ∀ j : Fin (r + 1), j ≠ i → x ∉ delLift j C := by
  simp only [sunflowerPetal, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_erase, Finset.mem_univ,
    and_true, not_exists]

/-- If `C ⊆ X^r` is measurable, then each petal `sunflowerPetal C i` is measurable in `X^{r+1}`. -/
theorem measurableSet_sunflowerPetal {X : Type*} [MeasurableSpace X] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) (i : Fin (r + 1)) :
    MeasurableSet (sunflowerPetal C i) :=
  (measurableSet_delLift i hC).diff <|
    MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_delLift j hC

/-- If `C ⊆ X^r` is `μ^r`-null-measurable on a probability space `(X, μ)`, then each petal
`sunflowerPetal C i` is `μ^{r+1}`-null-measurable. -/
theorem nullMeasurableSet_sunflowerPetal {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) (i : Fin (r + 1)) :
    NullMeasurableSet (sunflowerPetal C i) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  (nullMeasurableSet_delLift i hC).diff <|
    NullMeasurableSet.iUnion fun j ↦
      NullMeasurableSet.iUnion fun _ ↦ nullMeasurableSet_delLift j hC

/-- The sunflower residual `R = X^{r+1} \ (K ∪ ⋃ i, P_i)` of `C ⊆ X^r` inside `X^{r+1}`. -/
def sunflowerResidual {X : Type*} {r : ℕ} (C : Set (Fin r → X)) : Set (Fin (r + 1) → X) :=
  Set.univ \ (sunflowerKernel C ∪ ⋃ i : Fin (r + 1), sunflowerPetal C i)

theorem sunflowerResidual_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) :
    sunflowerResidual C =
      Set.univ \ (sunflowerKernel C ∪ ⋃ i : Fin (r + 1), sunflowerPetal C i) := rfl

@[simp, grind =]
theorem mem_sunflowerResidual_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)}
    {x : Fin (r + 1) → X} :
    x ∈ sunflowerResidual C ↔
      x ∉ sunflowerKernel C ∧ ∀ i : Fin (r + 1), x ∉ sunflowerPetal C i := by
  simp only [sunflowerResidual, Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union,
    Set.mem_iUnion, not_or, not_exists]

/-- If `C ⊆ X^r` is measurable, then `sunflowerResidual C` is measurable in `X^{r+1}`. -/
theorem measurableSet_sunflowerResidual {X : Type*} [MeasurableSpace X] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) :
    MeasurableSet (sunflowerResidual C) :=
  MeasurableSet.univ.diff <|
    (measurableSet_sunflowerKernel hC).union
      (MeasurableSet.iUnion fun i ↦ measurableSet_sunflowerPetal hC i)

/-- If `C ⊆ X^r` is `μ^r`-null-measurable on a probability space `(X, μ)`, then
`sunflowerResidual C` is `μ^{r+1}`-null-measurable. -/
theorem nullMeasurableSet_sunflowerResidual {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) :
    NullMeasurableSet (sunflowerResidual C) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  nullMeasurableSet_univ.diff <|
    (nullMeasurableSet_sunflowerKernel hC).union
      (NullMeasurableSet.iUnion fun i ↦ nullMeasurableSet_sunflowerPetal hC i)

private lemma mem_sunflowerKernel_of_mem_delLift_pair {X : Type*} {r : ℕ}
    {C : Set (Fin r → X)} {x : Fin (r + 1) → X} {i₁ i₂ : Fin (r + 1)} (hne : i₁ ≠ i₂)
    (h1 : x ∈ delLift i₁ C) (h2 : x ∈ delLift i₂ C) (hR : x ∉ sunflowerResidual C) :
    x ∈ sunflowerKernel C := by
  have hnotP : ∀ i : Fin (r + 1), x ∉ sunflowerPetal C i := by
    intro i hiP
    rw [mem_sunflowerPetal_iff] at hiP
    by_cases hi : i = i₁
    · subst hi; exact hiP.2 i₂ hne.symm h2
    · exact hiP.2 i₁ (Ne.symm hi) h1
  by_contra hK
  exact hR (mem_sunflowerResidual_iff.mpr ⟨hK, hnotP⟩)

/-- The `j`-th sunflower residual difference `R_j = R \ C_j` of `C ⊆ X^r` inside `X^{r+1}`. -/
def sunflowerResidualDiff {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (j : Fin (r + 1)) :
    Set (Fin (r + 1) → X) :=
  sunflowerResidual C \ delLift j C

theorem sunflowerResidualDiff_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (j : Fin (r + 1)) :
    sunflowerResidualDiff C j = sunflowerResidual C \ delLift j C := rfl

@[simp, grind =]
theorem mem_sunflowerResidualDiff_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)}
    {j : Fin (r + 1)} {x : Fin (r + 1) → X} :
    x ∈ sunflowerResidualDiff C j ↔ x ∈ sunflowerResidual C ∧ x ∉ delLift j C := Iff.rfl

/-- If `C ⊆ X^r` is measurable, then `sunflowerResidualDiff C j` is measurable in `X^{r+1}`. -/
theorem measurableSet_sunflowerResidualDiff {X : Type*} [MeasurableSpace X] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) (j : Fin (r + 1)) :
    MeasurableSet (sunflowerResidualDiff C j) :=
  (measurableSet_sunflowerResidual hC).diff (measurableSet_delLift j hC)

/-- If `C ⊆ X^r` is `μ^r`-null-measurable on a probability space `(X, μ)`, then
`sunflowerResidualDiff C j` is `μ^{r+1}`-null-measurable. -/
theorem nullMeasurableSet_sunflowerResidualDiff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ)) (j : Fin (r + 1)) :
    NullMeasurableSet (sunflowerResidualDiff C j) (Measure.pi fun _ : Fin (r + 1) ↦ μ) :=
  (nullMeasurableSet_sunflowerResidual hC).diff (nullMeasurableSet_delLift j hC)

/-- Every point of `sunflowerResidual C` lies outside `delLift j C` for at least one coordinate
`j : Fin (r + 1)`, so `sunflowerResidual C ⊆ ⋃ j, sunflowerResidualDiff C j`. -/
theorem sunflowerResidual_subset_iUnion_sunflowerResidualDiff {X : Type*} {r : ℕ}
    (C : Set (Fin r → X)) :
    sunflowerResidual C ⊆ ⋃ j : Fin (r + 1), sunflowerResidualDiff C j := by
  intro x hx
  have hnotK : x ∉ sunflowerKernel C := (mem_sunflowerResidual_iff.mp hx).1
  rw [mem_sunflowerKernel_iff] at hnotK
  push Not at hnotK
  rcases hnotK with ⟨j, hj⟩
  exact Set.mem_iUnion.mpr ⟨j, mem_sunflowerResidualDiff_iff.mpr ⟨hx, hj⟩⟩

/-- The union of `sunflowerResidualDiff C j` over all `j : Fin (r + 1)` equals
`sunflowerResidual C`. -/
theorem sunflowerResidual_eq_iUnion_sunflowerResidualDiff {X : Type*} {r : ℕ}
    (C : Set (Fin r → X)) :
    sunflowerResidual C = ⋃ j : Fin (r + 1), sunflowerResidualDiff C j :=
  Set.Subset.antisymm (sunflowerResidual_subset_iUnion_sunflowerResidualDiff C)
    (Set.iUnion_subset fun _ _ hx ↦ (mem_sunflowerResidualDiff_iff.mp hx).1)

/-- When `C ⊆ X^r` is a single-insertion covering code (`IsCoveringCode (r + 1) r C`), the `j`-th
sunflower residual difference `sunflowerResidualDiff C j` coincides with the Hunter–Worsley
off-center multi-coverage residual `MeasureTheory.multiResidual (fun i ↦ delLift i C) j`. -/
theorem sunflowerResidualDiff_eq_multiResidual {X : Type*} {r : ℕ}
    {C : Set (Fin r → X)} (hC : IsCoveringCode (r + 1) r C) (j : Fin (r + 1)) :
    sunflowerResidualDiff C j =
      MeasureTheory.multiResidual (fun i : Fin (r + 1) ↦ delLift i C) j := by
  have hunion : (⋃ i : Fin (r + 1), delLift i C) = Set.univ :=
    (isCoveringCode_succ_iff_iUnion_delLift C).mp hC
  ext x
  rw [mem_sunflowerResidualDiff_iff, MeasureTheory.mem_multiResidual_iff]
  constructor
  · rintro ⟨hxR, hxj⟩
    have hxU : x ∈ ⋃ i : Fin (r + 1), delLift i C := hunion.symm ▸ Set.mem_univ x
    rcases Set.mem_iUnion.mp hxU with ⟨i₁, hi₁⟩
    have hnotP : x ∉ sunflowerPetal C i₁ := (mem_sunflowerResidual_iff.mp hxR).2 i₁
    rw [mem_sunflowerPetal_iff] at hnotP
    push Not at hnotP
    rcases hnotP hi₁ with ⟨i₂, hne, hi₂⟩
    exact ⟨hxj, i₁, i₂, hne.symm, hi₁, hi₂⟩
  · rintro ⟨hxj, i₁, i₂, hne, hi₁, hi₂⟩
    refine ⟨?_, hxj⟩
    by_contra hxR
    have hxK := mem_sunflowerKernel_of_mem_delLift_pair hne hi₁ hi₂ hxR
    exact hxj (mem_sunflowerKernel_iff.mp hxK j)

/-- For any finite measure `μ` on `X`, the product measure of `sunflowerResidual C` is bounded by
the sum of the product measures of `sunflowerResidualDiff C j` over `j : Fin (r + 1)`. -/
theorem measureReal_sunflowerResidual_le_sum_sunflowerResidualDiff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {r : ℕ}
    (C : Set (Fin r → X)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C) ≤
      ∑ j : Fin (r + 1),
        (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidualDiff C j) := by
  let μp : Measure (Fin (r + 1) → X) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  have hle : μp (sunflowerResidual C) ≤ ∑ j : Fin (r + 1), μp (sunflowerResidualDiff C j) := by
    calc μp (sunflowerResidual C)
        ≤ μp (⋃ j : Fin (r + 1), sunflowerResidualDiff C j) :=
          measure_mono (sunflowerResidual_subset_iUnion_sunflowerResidualDiff C)
      _ ≤ ∑' j : Fin (r + 1), μp (sunflowerResidualDiff C j) := measure_iUnion_le _
      _ = ∑ j : Fin (r + 1), μp (sunflowerResidualDiff C j) := tsum_fintype _
  have hne : ∑ j : Fin (r + 1), μp (sunflowerResidualDiff C j) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μp _
  have htoReal := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_sum fun j _ ↦ measure_ne_top μp _] at htoReal
  simpa only [measureReal_def] using htoReal

/-- Star-tree refinement of the inverse Bonferroni inequality for single-insertion covering codes:
for every probability measure `μ`, every `μ^r`-null-measurable single-insertion covering code
`C ⊆ X^r`, and every center coordinate `j : Fin (r + 1)`,
`(μ^{r+1}).real (⋃ i, delLift i C) ≤ ∑ i, (μ^{r+1}).real (delLift i C)`
`- ∑ i ∈ univ.erase j, (μ^{r+1}).real (delLift j C ∩ delLift i C)`
`- (μ^{r+1}).real (sunflowerResidualDiff C j)`. -/
theorem measureReal_iUnion_delLift_le_sub_sunflowerResidualDiff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC_meas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hC_cov : IsCoveringCode (r + 1) r C) (j : Fin (r + 1)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (⋃ i : Fin (r + 1), delLift i C) ≤
      ∑ i : Fin (r + 1), (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift i C) -
        ∑ i ∈ Finset.univ.erase j,
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift j C ∩ delLift i C) -
        (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidualDiff C j) := by
  rw [sunflowerResidualDiff_eq_multiResidual hC_cov j]
  exact MeasureTheory.measureReal_iUnion_le_sum_sub_inter_sub_multiResidual
    (Measure.pi fun _ : Fin (r + 1) ↦ μ) (fun i ↦ nullMeasurableSet_delLift i hC_meas) j

/-- Upper bound on the `j`-th sunflower residual difference of a single-insertion covering code in
terms of the `j`-centered star intersections `delLift j C ∩ delLift i C`. -/
theorem measureReal_sunflowerResidualDiff_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC_meas : NullMeasurableSet C (Measure.pi fun _ : Fin r ↦ μ))
    (hC_cov : IsCoveringCode (r + 1) r C) (j : Fin (r + 1)) :
    (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidualDiff C j) ≤
      ((r : ℝ) + 1) * (Measure.pi fun _ : Fin r ↦ μ).real C - 1 -
        ∑ i ∈ Finset.univ.erase j,
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift j C ∩ delLift i C) := by
  have hstar := measureReal_iUnion_delLift_le_sub_sunflowerResidualDiff μ hC_meas hC_cov j
  have hunion : (⋃ i : Fin (r + 1), delLift i C) = Set.univ :=
    (isCoveringCode_succ_iff_iUnion_delLift C).mp hC_cov
  have huniv : (Measure.pi fun _ : Fin (r + 1) ↦ μ).real Set.univ = 1 := by
    simp [measureReal_def]
  have hsum : ∑ i : Fin (r + 1), (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (delLift i C) =
      ((r : ℝ) + 1) * (Measure.pi fun _ : Fin r ↦ μ).real C := by
    simp only [measureReal_delLift μ _ hC_meas, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [hunion, huniv, hsum] at hstar
  linarith

/-! ### 2. Symmetry of `K \ symmClosure R` -/

private lemma swap_castSucc_succ_comp_castSucc_succAbove {r : ℕ} (i k : Fin r) :
    Equiv.swap i.castSucc i.succ (i.castSucc.succAbove k) = i.succ.succAbove k := by
  rcases lt_trichotomy k i with hlt | rfl | hgt
  · have h1 : i.castSucc.succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)
    have h2 : i.succ.succAbove k = k.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _
        (by rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    rw [h1, h2]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
  · rw [Fin.succAbove_castSucc_self, Equiv.swap_apply_right,
      Fin.succAbove_of_castSucc_lt k.succ k (Fin.castSucc_lt_succ (i := k))]
  · have h1 : i.castSucc.succAbove k = k.succ :=
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hgt.le)
    have h2 : i.succ.succAbove k = k.succ :=
      Fin.succAbove_of_le_castSucc _ _
        (by rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)
    rw [h1, h2]
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)
      (fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega)

private lemma swap_castSucc_succ_comp_succ_succAbove {r : ℕ} (i k : Fin r) :
    Equiv.swap i.castSucc i.succ (i.succ.succAbove k) = i.castSucc.succAbove k := by
  rw [← swap_castSucc_succ_comp_castSucc_succAbove i k, Equiv.swap_apply_self]

private lemma swap_eq_conj_swap {α : Type*} [DecidableEq α] {a b c : α}
    (hac : a ≠ c) (hab : a ≠ b) (hcb : c ≠ b) :
    Equiv.swap a b = Equiv.swap c b * (Equiv.swap a c * Equiv.swap c b) := by
  ext z
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hza : z = a
  · subst hza
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab,
      Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hzb : z = b
    · subst hzb
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hac hab]
    · by_cases hzc : z = c
      · subst hzc
        rw [Equiv.swap_apply_of_ne_of_ne hac.symm hcb, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hab.symm hcb.symm, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb, Equiv.swap_apply_of_ne_of_ne hzc hzb,
          Equiv.swap_apply_of_ne_of_ne hza hzc, Equiv.swap_apply_of_ne_of_ne hzc hzb]

private lemma isSymmetric_of_adj_swap {X : Type*} {r : ℕ} {S : Set (Fin (r + 1) → X)}
    (hadj : ∀ i : Fin r, ∀ x ∈ S, x ∘ Equiv.swap i.castSucc i.succ ∈ S) :
    IsSymmetric S := by
  let P : Equiv.Perm (Fin (r + 1)) → Prop := fun σ ↦ ∀ x ∈ S, x ∘ σ ∈ S
  have hP_one : P 1 := fun x hx ↦ by simpa using hx
  have hP_mul : ∀ σ τ, P σ → P τ → P (σ * τ) := fun σ τ hσ hτ x hx ↦ by
    change (x ∘ σ) ∘ τ ∈ S
    exact hτ (x ∘ σ) (hσ x hx)
  have hP_lt : ∀ (d : ℕ) (a b : Fin (r + 1)), a < b → b.val - a.val = d + 1 →
      P (Equiv.swap a b) := by
    intro d
    induction d with
    | zero =>
      intro a b hab hdiff
      let i : Fin r := ⟨a.val, by omega⟩
      have ha : a = i.castSucc := Fin.ext rfl
      have hb : b = i.succ := Fin.ext (by simp [i]; omega)
      rw [ha, hb]
      exact hadj i
    | succ d ih =>
      intro a b hab hdiff
      let i : Fin r := ⟨b.val - 1, by omega⟩
      have hb : b = i.succ := Fin.ext (by simp [i]; omega)
      have hac_lt : a < i.castSucc := by
        rw [Fin.lt_def, Fin.val_castSucc]
        simp only [i]
        omega
      have hac_diff : (i.castSucc).val - a.val = d + 1 := by
        simp only [Fin.val_castSucc, i]
        omega
      have h1 : P (Equiv.swap a i.castSucc) := ih a i.castSucc hac_lt hac_diff
      have h2 : P (Equiv.swap i.castSucc b) := hb ▸ hadj i
      have hconj := swap_eq_conj_swap (a := a) (b := b) (c := i.castSucc)
        hac_lt.ne hab.ne (hb ▸ (Fin.castSucc_lt_succ (i := i)).ne)
      rw [hconj]
      exact hP_mul _ _ h2 (hP_mul _ _ h1 h2)
  have hP_swap : ∀ a b : Fin (r + 1), a ≠ b → P (Equiv.swap a b) := by
    intro a b hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hP_lt (b.val - a.val - 1) a b hlt (by omega)
    · rw [Equiv.swap_comm]
      exact hP_lt (a.val - b.val - 1) b a hgt (by omega)
  rw [isSymmetric_iff]
  intro σ
  exact Equiv.Perm.swap_induction_on σ hP_one
    fun τ a b hne hτ ↦ hP_mul _ _ (hP_swap a b hne) hτ

/-- For every set `C ⊆ X^r`, removing the symmetric closure of `sunflowerResidual C` from
`sunflowerKernel C` yields a coordinate-permutation symmetric subset of `X^{r+1}`. -/
theorem isSymmetric_sunflowerKernel_sdiff_symmClosure {X : Type*} {r : ℕ}
    (C : Set (Fin r → X)) :
    IsSymmetric (sunflowerKernel C \ symmClosure (sunflowerResidual C)) := by
  refine isSymmetric_of_adj_swap fun i x hx ↦ ?_
  rcases hx with ⟨hxK, hxnotR⟩
  let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap i.castSucc i.succ
  have hnot_symm : x ∘ σ ∉ symmClosure (sunflowerResidual C) := by
    intro hmem
    have hx_back : (x ∘ σ) ∘ σ ∈ symmClosure (sunflowerResidual C) :=
      isSymmetric_symmClosure (sunflowerResidual C) σ (x ∘ σ) hmem
    have hcomp : (x ∘ σ) ∘ σ = x := funext fun k ↦ by simp [σ]
    exact hxnotR (hcomp ▸ hx_back)
  have hnotR : x ∘ σ ∉ sunflowerResidual C :=
    fun h ↦ hnot_symm (subset_symmClosure (sunflowerResidual C) h)
  have hdel1 : x ∘ σ ∈ delLift i.castSucc C := by
    rw [mem_delLift_iff]
    have heq : (x ∘ σ) ∘ i.castSucc.succAbove = x ∘ i.succ.succAbove :=
      funext fun k ↦ congrArg x (swap_castSucc_succ_comp_castSucc_succAbove i k)
    rw [heq]
    exact mem_delLift_iff.mp (mem_sunflowerKernel_iff.mp hxK i.succ)
  have hdel2 : x ∘ σ ∈ delLift i.succ C := by
    rw [mem_delLift_iff]
    have heq : (x ∘ σ) ∘ i.succ.succAbove = x ∘ i.castSucc.succAbove :=
      funext fun k ↦ congrArg x (swap_castSucc_succ_comp_succ_succAbove i k)
    rw [heq]
    exact mem_delLift_iff.mp (mem_sunflowerKernel_iff.mp hxK i.castSucc)
  exact ⟨mem_sunflowerKernel_of_mem_delLift_pair (Fin.castSucc_lt_succ (i := i)).ne
      hdel1 hdel2 hnotR, hnot_symm⟩

/-! ### 3. Splinters, extension-deletion sets, and near-symmetry stability -/

/-- The splinter `S(x_1, …, x_r) = {t ∈ X | (x_1, …, x_{r-1}, t) ∈ C}` of `C ⊆ X^r` at `x` with
respect to the last coordinate (when `r = 0`, `{t ∈ X | x ∈ C}`). -/
def splinter {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (x : Fin r → X) : Set X :=
  {t : X | (fun i : Fin r ↦ if i.val + 1 = r then t else x i) ∈ C}

theorem splinter_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (x : Fin r → X) :
    splinter C x = {t : X | (fun i : Fin r ↦ if i.val + 1 = r then t else x i) ∈ C} := rfl

@[simp, grind =]
theorem mem_splinter_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)} {x : Fin r → X} {t : X} :
    t ∈ splinter C x ↔ (fun i : Fin r ↦ if i.val + 1 = r then t else x i) ∈ C := Iff.rfl

/-- For `r = m + 1`, `t ∈ splinter C x` if and only if updating the last coordinate `Fin.last m`
of `x` to `t` yields a tuple in `C`. -/
theorem mem_splinter_succ_iff {X : Type*} {m : ℕ} {C : Set (Fin (m + 1) → X)}
    {x : Fin (m + 1) → X} {t : X} :
    t ∈ splinter C x ↔ Function.update x (Fin.last m) t ∈ C := by
  rw [mem_splinter_iff]
  suffices h : (fun i : Fin (m + 1) ↦ if i.val + 1 = m + 1 then t else x i) =
      Function.update x (Fin.last m) t by rw [h]
  ext i
  by_cases hi : i = Fin.last m
  · subst hi; simp
  · have hne : i.val ≠ m := fun h ↦ hi (Fin.ext h)
    simp [hi, hne]

/-- If `C ⊆ X^r` is measurable, then every splinter `splinter C x` is a measurable subset of `X`. -/
theorem measurableSet_splinter {X : Type*} [MeasurableSpace X] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) (x : Fin r → X) :
    MeasurableSet (splinter C x) := by
  refine hC.preimage (measurable_pi_iff.mpr fun i ↦ ?_)
  split_ifs
  · exact measurable_id
  · exact measurable_const

/-- The subset `C' ⊆ C` of codewords whose splinter has `μ`-real measure at most `δ`. -/
def smallSplinterCode {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) (C : Set (Fin r → X)) (δ : ℝ) : Set (Fin r → X) :=
  {x ∈ C | μ.real (splinter C x) ≤ δ}

theorem smallSplinterCode_def {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) (C : Set (Fin r → X)) (δ : ℝ) :
    smallSplinterCode μ C δ = {x ∈ C | μ.real (splinter C x) ≤ δ} := rfl

@[simp, grind =]
theorem mem_smallSplinterCode_iff {X : Type*} [MeasurableSpace X] {r : ℕ}
    {μ : Measure X} {C : Set (Fin r → X)} {δ : ℝ} {x : Fin r → X} :
    x ∈ smallSplinterCode μ C δ ↔ x ∈ C ∧ μ.real (splinter C x) ≤ δ := Iff.rfl

/-- The extension-deletion set `E(x_1, …, x_r) = {(x_1, …, x_r, t) | t ∈ splinter C x}` inside
`X^{r+1}`. -/
def extDelSet {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (x : Fin r → X) :
    Set (Fin (r + 1) → X) :=
  Fin.snoc x '' splinter C x

theorem extDelSet_def {X : Type*} {r : ℕ} (C : Set (Fin r → X)) (x : Fin r → X) :
    extDelSet C x = Fin.snoc x '' splinter C x := rfl

@[simp, grind =]
theorem mem_extDelSet_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)} {x : Fin r → X}
    {z : Fin (r + 1) → X} :
    z ∈ extDelSet C x ↔ ∃ t ∈ splinter C x, Fin.snoc x t = z := Iff.rfl

/-- Appending `t` to `x` belongs to `extDelSet C x` if and only if `t ∈ splinter C x`. -/
theorem snoc_mem_extDelSet_iff {X : Type*} {r : ℕ} {C : Set (Fin r → X)} {x : Fin r → X}
    {t : X} :
    Fin.snoc x t ∈ extDelSet C x ↔ t ∈ splinter C x := by
  rw [mem_extDelSet_iff]
  refine ⟨fun ⟨s, hs, hEq⟩ ↦ ?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
  have hlast := congr_fun hEq (Fin.last r)
  simp only [Fin.snoc_last] at hlast
  exact hlast ▸ hs

/-- The subset `W ⊆ C \ C'` of codewords with large splinter whose entire extension-deletion set
`extDelSet C x` is contained in `symmClosure (sunflowerResidual C)`. -/
def badExtCode {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) (C : Set (Fin r → X)) (δ : ℝ) : Set (Fin r → X) :=
  {x ∈ C \ smallSplinterCode μ C δ | extDelSet C x ⊆ symmClosure (sunflowerResidual C)}

theorem badExtCode_def {X : Type*} [MeasurableSpace X] {r : ℕ}
    (μ : Measure X) (C : Set (Fin r → X)) (δ : ℝ) :
    badExtCode μ C δ =
      {x ∈ C \ smallSplinterCode μ C δ |
        extDelSet C x ⊆ symmClosure (sunflowerResidual C)} := rfl

@[simp, grind =]
theorem mem_badExtCode_iff {X : Type*} [MeasurableSpace X] {r : ℕ}
    {μ : Measure X} {C : Set (Fin r → X)} {δ : ℝ} {x : Fin r → X} :
    x ∈ badExtCode μ C δ ↔
      x ∈ C \ smallSplinterCode μ C δ ∧ extDelSet C x ⊆ symmClosure (sunflowerResidual C) :=
  Iff.rfl

private def snocMeasurableEquiv (X : Type*) [MeasurableSpace X] (m : ℕ) :
    ((Fin m → X) × X) ≃ᵐ (Fin (m + 1) → X) :=
  MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm

private lemma snocMeasurableEquiv_apply {X : Type*} [MeasurableSpace X] {m : ℕ}
    (p : (Fin m → X) × X) :
    snocMeasurableEquiv X m p = Fin.snoc p.1 p.2 := by
  change Fin.insertNth (α := fun _ ↦ X) (Fin.last m) p.2 p.1 = Fin.snoc p.1 p.2
  funext k
  refine Fin.succAboveCases (Fin.last m) ?_ ?_ k
  · simp
  · intro j
    rw [Fin.insertNth_apply_succAbove]
    have hsucc : (Fin.last m).succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt (Fin.last m) j j.isLt
    rw [hsucc, Fin.snoc_castSucc]

private lemma measurePreserving_snocMeasurableEquiv {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (snocMeasurableEquiv X m)
      ((Measure.pi fun _ : Fin m ↦ μ).prod μ) (Measure.pi fun _ : Fin (m + 1) ↦ μ) :=
  ((measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) ↦ X)
    (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm).comp Measure.measurePreserving_swap

private lemma splinter_snoc_eq_preimage {X : Type*} [MeasurableSpace X] {m : ℕ}
    (C : Set (Fin (m + 1) → X)) (u : Fin m → X) (t : X) :
    splinter C (Fin.snoc u t) = Prod.mk u ⁻¹' (snocMeasurableEquiv X m ⁻¹' C) := by
  ext s
  rw [mem_splinter_succ_iff, Set.mem_preimage, Set.mem_preimage, snocMeasurableEquiv_apply]
  suffices h : Function.update (Fin.snoc u t) (Fin.last m) s =
      Fin.snoc (α := fun _ ↦ X) u s by rw [h]
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp
  · intro j
    rw [Function.update_of_ne (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Over a probability space `(X, μ)`, if `C ⊆ X^r` is measurable then `smallSplinterCode μ C δ`
is measurable for every `δ : ℝ`. -/
theorem measurableSet_smallSplinterCode {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : MeasurableSet C) (δ : ℝ) :
    MeasurableSet (smallSplinterCode μ C δ) := by
  by_cases hδ : 0 ≤ δ
  · cases r with
    | zero =>
      exact Set.Subsingleton.measurableSet (s := smallSplinterCode μ C δ)
        (fun x _ y _ ↦ Subsingleton.elim x y)
    | succ m =>
      let e := snocMeasurableEquiv X m
      let S : Set ((Fin m → X) × X) := e ⁻¹' C
      have hS : MeasurableSet S := hC.preimage e.measurable
      have hf : Measurable fun u : Fin m → X ↦ μ (Prod.mk u ⁻¹' S) :=
        measurable_measure_prodMk_left hS
      have hpre : e ⁻¹' smallSplinterCode μ C δ =
          S ∩ Prod.fst ⁻¹' {u : Fin m → X | μ (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal δ} := by
        ext ⟨u, t⟩
        simp only [Set.mem_preimage, mem_smallSplinterCode_iff, Set.mem_inter_iff,
          Set.mem_ofPred_eq, S, e, snocMeasurableEquiv_apply, splinter_snoc_eq_preimage]
        refine and_congr_right fun _ ↦ ?_
        rw [measureReal_def]
        exact ⟨fun h ↦ ENNReal.ofReal_toReal (measure_ne_top μ _) ▸ ENNReal.ofReal_le_ofReal h,
          fun h ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
            (ENNReal.toReal_ofReal hδ)⟩
      have hmeas_pre : MeasurableSet (e ⁻¹' smallSplinterCode μ C δ) := by
        rw [hpre]
        exact hS.inter ((hf measurableSet_Iic).preimage measurable_fst)
      have heq : smallSplinterCode μ C δ = e.symm ⁻¹' (e ⁻¹' smallSplinterCode μ C δ) := by
        ext x; simp
      rw [heq]
      exact hmeas_pre.preimage e.symm.measurable
  · have hempty : smallSplinterCode μ C δ = ∅ := by
      ext x
      simp only [mem_smallSplinterCode_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hle
      have hnn : 0 ≤ μ.real (splinter C x) := measureReal_nonneg
      linarith
    rw [hempty]
    exact MeasurableSet.empty

/-- For any probability space `(X, μ)`, any measurable set `C ⊆ X^r`, and any `0 ≤ δ`, the product
probability measure of `smallSplinterCode μ C δ` is at most `δ`. -/
theorem measureReal_smallSplinterCode_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 ≤ δ) :
    (Measure.pi fun _ : Fin r ↦ μ).real (smallSplinterCode μ C δ) ≤ δ := by
  cases r with
  | zero =>
    by_cases hne : (smallSplinterCode μ C δ).Nonempty
    · rcases hne with ⟨x, hx⟩
      rcases mem_smallSplinterCode_iff.mp hx with ⟨hxC, hxδ⟩
      have hspl : splinter C x = Set.univ := by
        ext t
        rw [mem_splinter_iff, iff_true_intro (Set.mem_univ t), iff_true]
        have heq : (fun i : Fin 0 ↦ if i.val + 1 = 0 then t else x i) = x :=
          funext fun i ↦ Fin.elim0 i
        rwa [heq]
      have h1 : (1 : ℝ) ≤ δ := by
        simpa [hspl, measureReal_def] using hxδ
      calc (Measure.pi fun _ : Fin 0 ↦ μ).real (smallSplinterCode μ C δ)
          ≤ (Measure.pi fun _ : Fin 0 ↦ μ).real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
        _ ≤ δ := h1
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simpa using hδ
  | succ m =>
    let ν : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ μ
    let μr : Measure (Fin (m + 1) → X) := Measure.pi fun _ : Fin (m + 1) ↦ μ
    let e := snocMeasurableEquiv X m
    have mp_e := measurePreserving_snocMeasurableEquiv μ m
    let S : Set ((Fin m → X) × X) := e ⁻¹' C
    let P : Set ((Fin m → X) × X) := e ⁻¹' smallSplinterCode μ C δ
    have hP_meas : MeasurableSet P :=
      (measurableSet_smallSplinterCode μ hC δ).preimage e.measurable
    have hP_eq : μr (smallSplinterCode μ C δ) = (ν.prod μ) P :=
      (mp_e.measure_preimage (measurableSet_smallSplinterCode μ hC δ).nullMeasurableSet).symm
    have hfib_le : ∀ u : Fin m → X, μ (Prod.mk u ⁻¹' P) ≤ ENNReal.ofReal δ := by
      intro u
      by_cases hu : μ (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal δ
      · calc μ (Prod.mk u ⁻¹' P)
            ≤ μ (Prod.mk u ⁻¹' S) := measure_mono fun t ht ↦ ht.1
          _ ≤ ENNReal.ofReal δ := hu
      · have hempty : Prod.mk u ⁻¹' P = ∅ := by
          ext t
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, P, e,
            mem_smallSplinterCode_iff, snocMeasurableEquiv_apply, splinter_snoc_eq_preimage]
          rintro ⟨_, hle⟩
          rw [measureReal_def] at hle
          exact hu (ENNReal.ofReal_toReal (measure_ne_top μ _) ▸ ENNReal.ofReal_le_ofReal hle)
        rw [hempty, measure_empty]
        exact bot_le
    have hle_enn : μr (smallSplinterCode μ C δ) ≤ ENNReal.ofReal δ := by
      rw [hP_eq, Measure.prod_apply hP_meas]
      calc ∫⁻ u, μ (Prod.mk u ⁻¹' P) ∂ν
          ≤ ∫⁻ _u, ENNReal.ofReal δ ∂ν := lintegral_mono hfib_le
        _ = ENNReal.ofReal δ := by rw [lintegral_const, measure_univ, mul_one]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    rwa [ENNReal.toReal_ofReal hδ, ← measureReal_def] at htoReal

private def liftPermLast {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.lastCases (Fin.last r) (fun i ↦ (σ i).castSucc)
  invFun := Fin.lastCases (Fin.last r) (fun i ↦ (σ.symm i).castSucc)
  left_inv k := by
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i; simp
  right_inv k := by
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro i; simp

private lemma snoc_comp_liftPermLast {X : Type*} {r : ℕ} (y : Fin r → X) (t : X)
    (σ : Equiv.Perm (Fin r)) :
    Fin.snoc y t ∘ liftPermLast σ = Fin.snoc (y ∘ σ) t := by
  funext k
  refine Fin.lastCases ?_ ?_ k
  · simp [liftPermLast]
  · intro i
    simp [liftPermLast]

/-- For any probability space `(X, μ)`, any measurable set `C ⊆ X^r`, and any `0 < δ`,
`(μ^r).real (symmClosure (badExtCode μ C δ)) ≤`
`(μ^{r+1}).real (symmClosure (sunflowerResidual C)) / δ`. -/
theorem measureReal_symmClosure_badExtCode_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ} {C : Set (Fin r → X)}
    (hC : MeasurableSet C) {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin r ↦ μ).real (symmClosure (badExtCode μ C δ)) ≤
      (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (symmClosure (sunflowerResidual C)) / δ := by
  let μr : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  let μr1 : Measure (Fin (r + 1) → X) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  let C' : Set (Fin r → X) := smallSplinterCode μ C δ
  let R : Set (Fin (r + 1) → X) := sunflowerResidual C
  let e := snocMeasurableEquiv X r
  have mp_e := measurePreserving_snocMeasurableEquiv μ r
  have hSR_meas : MeasurableSet (symmClosure R) :=
    measurableSet_symmClosure (measurableSet_sunflowerResidual hC)
  let G : Set ((Fin r → X) × X) := e ⁻¹' symmClosure R
  have hG_meas : MeasurableSet G := hSR_meas.preimage e.measurable
  let updLast : (Fin r → X) × X → (Fin r → X) :=
    fun p i ↦ if i.val + 1 = r then p.2 else p.1 i
  have hupd_meas : Measurable updLast := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    dsimp only [updLast]
    split_ifs
    · exact measurable_snd
    · exact (measurable_pi_apply i).comp measurable_fst
  let B : Set ((Fin r → X) × X) := (updLast ⁻¹' C) \ G
  have hB_meas : MeasurableSet B := (hC.preimage hupd_meas).diff hG_meas
  let W_meas : Set (Fin r → X) :=
    (C \ C') ∩ {x : Fin r → X | μ (Prod.mk x ⁻¹' B) = 0}
  have hWm_meas : MeasurableSet W_meas :=
    (hC.diff (measurableSet_smallSplinterCode μ hC δ)).inter
      ((measurable_measure_prodMk_left hB_meas) (measurableSet_singleton 0))
  have hSWm_meas : MeasurableSet (symmClosure W_meas) := measurableSet_symmClosure hWm_meas
  have hW_sub : badExtCode μ C δ ⊆ W_meas := by
    intro x hx
    rcases mem_badExtCode_iff.mp hx with ⟨hxCC', hxE⟩
    refine ⟨hxCC', ?_⟩
    have hempty : Prod.mk x ⁻¹' B = ∅ := by
      ext t
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and,
        B, G, e, snocMeasurableEquiv_apply]
      intro ht_upd
      have ht_spl : t ∈ splinter C x := ht_upd
      exact fun hnot ↦ hnot (hxE (snoc_mem_extDelSet_iff.mpr ht_spl))
    simp [hempty]
  have hfib_ge : ∀ y ∈ symmClosure W_meas, ENNReal.ofReal δ ≤ μ (Prod.mk y ⁻¹' G) := by
    intro y hy
    rcases mem_symmClosure_iff.mp hy with ⟨σ, hσ⟩
    let x : Fin r → X := y ∘ σ
    have hxCC' : x ∈ C \ C' := hσ.1
    have hxB : μ (Prod.mk x ⁻¹' B) = 0 := hσ.2
    have hgt : δ < μ.real (splinter C x) := by
      have hnotC' : x ∉ C' := hxCC'.2
      rw [mem_smallSplinterCode_iff] at hnotC'
      push Not at hnotC'
      exact hnotC' hxCC'.1
    have hδ_le_spl : ENNReal.ofReal δ ≤ μ (splinter C x) := by
      rw [measureReal_def] at hgt
      exact (ENNReal.ofReal_le_ofReal hgt.le).trans_eq
        (ENNReal.ofReal_toReal (measure_ne_top μ _))
    have hspl_sub : splinter C x ⊆ (Prod.mk y ⁻¹' G) ∪ (Prod.mk x ⁻¹' B) := by
      intro t ht
      by_cases htG : Fin.snoc x t ∈ symmClosure R
      · left
        rw [Set.mem_preimage, Set.mem_preimage, snocMeasurableEquiv_apply]
        have hperm := snoc_comp_liftPermLast y t σ
        have hback := isSymmetric_symmClosure R (liftPermLast σ).symm (Fin.snoc x t) htG
        have hid : (Fin.snoc y t ∘ liftPermLast σ) ∘ (liftPermLast σ).symm = Fin.snoc y t :=
          funext fun k ↦ by simp
        rwa [← hperm, hid] at hback
      · right
        refine ⟨ht, ?_⟩
        rwa [Set.mem_preimage, snocMeasurableEquiv_apply]
    calc ENNReal.ofReal δ
        ≤ μ (splinter C x) := hδ_le_spl
      _ ≤ μ ((Prod.mk y ⁻¹' G) ∪ (Prod.mk x ⁻¹' B)) := measure_mono hspl_sub
      _ ≤ μ (Prod.mk y ⁻¹' G) + μ (Prod.mk x ⁻¹' B) := measure_union_le _ _
      _ = μ (Prod.mk y ⁻¹' G) := by rw [hxB, add_zero]
  have hprod_ge : ENNReal.ofReal δ * μr (symmClosure (badExtCode μ C δ)) ≤
      μr1 (symmClosure R) := by
    have hmono_W : μr (symmClosure (badExtCode μ C δ)) ≤ μr (symmClosure W_meas) :=
      measure_mono (symmClosure_mono hW_sub)
    have hG_eq : μr1 (symmClosure R) = (μr.prod μ) G :=
      (mp_e.measure_preimage hSR_meas.nullMeasurableSet).symm
    rw [hG_eq, Measure.prod_apply hG_meas]
    calc ENNReal.ofReal δ * μr (symmClosure (badExtCode μ C δ))
        ≤ ENNReal.ofReal δ * μr (symmClosure W_meas) := by gcongr
      _ = ∫⁻ y, Set.indicator (symmClosure W_meas) (fun _ ↦ ENNReal.ofReal δ) y ∂μr := by
          rw [lintegral_indicator hSWm_meas, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y, μ (Prod.mk y ⁻¹' G) ∂μr := by
          refine lintegral_mono fun y ↦ ?_
          by_cases hy : y ∈ symmClosure W_meas
          · rw [Set.indicator_of_mem hy]
            exact hfib_ge y hy
          · rw [Set.indicator_of_notMem hy]
            exact bot_le
  have htoReal := ENNReal.toReal_mono (measure_ne_top μr1 _) hprod_ge
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, ← measureReal_def,
    ← measureReal_def] at htoReal
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- After removing `smallSplinterCode μ C δ` and `badExtCode μ C δ` from `C`, the symmetric
closure of the remaining codewords is contained in `C` itself. -/
theorem symmClosure_diff_subset_of_splinter {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {r : ℕ} (C : Set (Fin r → X)) (δ : ℝ) :
    symmClosure (C \ (smallSplinterCode μ C δ ∪ badExtCode μ C δ)) ⊆ C := by
  cases r with
  | zero =>
    intro y hy
    rcases mem_symmClosure_iff.mp hy with ⟨σ, hσ⟩
    have hyx : y ∘ σ = y := Subsingleton.elim _ _
    exact (hyx ▸ hσ).1
  | succ m =>
    intro y hy
    rcases mem_symmClosure_iff.mp hy with ⟨σ, hσ⟩
    let x : Fin (m + 1) → X := y ∘ σ
    have hxC : x ∈ C := hσ.1
    have hxnotC' : x ∉ smallSplinterCode μ C δ := fun hm ↦ hσ.2 (Or.inl hm)
    have hxnotW : x ∉ badExtCode μ C δ := fun hm ↦ hσ.2 (Or.inr hm)
    have hnot_sub : ¬ (extDelSet C x ⊆ symmClosure (sunflowerResidual C)) :=
      fun hsub ↦ hxnotW ⟨⟨hxC, hxnotC'⟩, hsub⟩
    rw [Set.not_subset] at hnot_sub
    rcases hnot_sub with ⟨z, hzE, hznotSR⟩
    rcases mem_extDelSet_iff.mp hzE with ⟨t, ht_spl, rfl⟩
    have hnotR : Fin.snoc x t ∉ sunflowerResidual C :=
      fun hR ↦ hznotSR (subset_symmClosure (sunflowerResidual C) hR)
    have hdel_last : Fin.snoc x t ∈ delLift (Fin.last (m + 1)) C := by
      rw [mem_delLift_iff]
      have heq : Fin.snoc x t ∘ (Fin.last (m + 1)).succAbove = x := by
        funext i
        have hs : (Fin.last (m + 1)).succAbove i = i.castSucc :=
          Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) i i.isLt
        rw [Function.comp_apply, hs, Fin.snoc_castSucc]
      rwa [heq]
    have hdel_prev : Fin.snoc x t ∈ delLift (Fin.last m).castSucc C := by
      rw [mem_delLift_iff]
      have heq : Fin.snoc x t ∘ (Fin.last m).castSucc.succAbove =
          Function.update x (Fin.last m) t := by
        funext i
        by_cases hi : i = Fin.last m
        · subst hi
          rw [Function.comp_apply, Fin.succAbove_castSucc_self]
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext (by simp)
          rw [hlast, Fin.snoc_last, Function.update_self]
        · have hlt : i < Fin.last m := lt_of_le_of_ne (Fin.le_last i) hi
          rw [Function.comp_apply,
            Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt),
            Fin.snoc_castSucc, Function.update_of_ne hi]
      rw [heq]
      exact mem_splinter_succ_iff.mp ht_spl
    have hne_idx : (Fin.last m).castSucc ≠ Fin.last (m + 1) :=
      fun h ↦ by have hv := congrArg Fin.val h; simp at hv
    have hmem_KR : Fin.snoc x t ∈ sunflowerKernel C \ symmClosure (sunflowerResidual C) :=
      ⟨mem_sunflowerKernel_of_mem_delLift_pair hne_idx hdel_prev hdel_last hnotR, hznotSR⟩
    have hperm_KR := isSymmetric_sunflowerKernel_sdiff_symmClosure C
      (liftPermLast σ.symm) (Fin.snoc x t) hmem_KR
    have hsnoc_eq : Fin.snoc x t ∘ liftPermLast σ.symm = Fin.snoc y t := by
      rw [snoc_comp_liftPermLast]
      have hxy : x ∘ σ.symm = y := funext fun i ↦ by simp [x]
      rw [hxy]
    rw [hsnoc_eq] at hperm_KR
    have hy_del : Fin.snoc y t ∈ delLift (Fin.last (m + 1)) C :=
      mem_sunflowerKernel_iff.mp hperm_KR.1 (Fin.last (m + 1))
    rw [mem_delLift_iff] at hy_del
    have heq_y : Fin.snoc y t ∘ (Fin.last (m + 1)).succAbove = y := by
      funext i
      have hs : (Fin.last (m + 1)).succAbove i = i.castSucc :=
        Fin.succAbove_of_castSucc_lt (Fin.last (m + 1)) i i.isLt
      rw [Function.comp_apply, hs, Fin.snoc_castSucc]
    rwa [heq_y] at hy_del

private lemma measureReal_union_le_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] (A B : Set Ω) :
    ν.real (A ∪ B) ≤ ν.real A + ν.real B := by
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ν A, measure_ne_top ν B⟩)
    (measure_union_le A B)
  rwa [ENNReal.toReal_add (measure_ne_top ν A) (measure_ne_top ν B), ← measureReal_def,
    ← measureReal_def, ← measureReal_def] at h

private lemma le_add_two_mul_sqrt_of_forall_pos {M c F A : ℝ} (hF : 0 < F) (hA : 0 ≤ A)
    (h : ∀ δ : ℝ, 0 < δ → M ≤ c + F * δ + A / δ) :
    M ≤ c + 2 * Real.sqrt (F * A) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · rw [mul_zero, Real.sqrt_zero, mul_zero, add_zero]
    by_contra hlt
    push Not at hlt
    have hδ : 0 < (M - c) / (2 * F) := div_pos (sub_pos.mpr hlt) (by positivity)
    have hspec := h ((M - c) / (2 * F)) hδ
    have hmul : F * ((M - c) / (2 * F)) = (M - c) / 2 := by
      field_simp [hF.ne']
    rw [hmul, zero_div, add_zero] at hspec
    linarith
  · have hsF : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
    have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    let δ : ℝ := Real.sqrt A / Real.sqrt F
    have hδ_pos : 0 < δ := div_pos hsA hsF
    have hspec := h δ hδ_pos
    have h1 : F * δ = Real.sqrt (F * A) := by
      dsimp only [δ]
      have hF_sq : Real.sqrt F * Real.sqrt F = F := Real.mul_self_sqrt hF.le
      calc F * (Real.sqrt A / Real.sqrt F)
          = (Real.sqrt F * Real.sqrt F) * (Real.sqrt A / Real.sqrt F) :=
            congrArg (· * (Real.sqrt A / Real.sqrt F)) hF_sq.symm
        _ = Real.sqrt F * Real.sqrt A := by field_simp [hsF.ne']
        _ = Real.sqrt (F * A) := (Real.sqrt_mul hF.le A).symm
    have h2 : A / δ = Real.sqrt (F * A) := by
      dsimp only [δ]
      have hA_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA_pos.le
      calc A / (Real.sqrt A / Real.sqrt F)
          = (Real.sqrt A * Real.sqrt A) / (Real.sqrt A / Real.sqrt F) :=
            congrArg (· / (Real.sqrt A / Real.sqrt F)) hA_sq.symm
        _ = Real.sqrt F * Real.sqrt A := by field_simp [hsA.ne', hsF.ne']
        _ = Real.sqrt (F * A) := (Real.sqrt_mul hF.le A).symm
    linarith

/-- For any probability space `(X, μ)` and any measurable set `C ⊆ X^r`, the measure of the
symmetric closure `symmClosure C` exceeds the measure of `C` by at most
`2 * √(r! * (μ^{r+1}).real (symmClosure (sunflowerResidual C)))`. -/
theorem measureReal_symmClosure_le_add_sqrt_symmClosure_sunflowerResidual
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC : MeasurableSet C) :
    (Measure.pi fun _ : Fin r ↦ μ).real (symmClosure C) ≤
      (Measure.pi fun _ : Fin r ↦ μ).real C +
        2 * Real.sqrt ((r.factorial : ℝ) *
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (symmClosure (sunflowerResidual C))) := by
  let μr : Measure (Fin r → X) := Measure.pi fun _ : Fin r ↦ μ
  let μr1 : Measure (Fin (r + 1) → X) := Measure.pi fun _ : Fin (r + 1) ↦ μ
  have hF : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  refine le_add_two_mul_sqrt_of_forall_pos hF measureReal_nonneg fun δ hδ ↦ ?_
  let C' : Set (Fin r → X) := smallSplinterCode μ C δ
  let W : Set (Fin r → X) := badExtCode μ C δ
  have hsub : symmClosure C ⊆ C ∪ (symmClosure C' ∪ symmClosure W) := by
    intro y hy
    rcases mem_symmClosure_iff.mp hy with ⟨σ, hσ⟩
    by_cases hCW : y ∘ σ ∈ C' ∪ W
    · rcases hCW with hC' | hW
      · exact Or.inr (Or.inl ⟨σ, hC'⟩)
      · exact Or.inr (Or.inr ⟨σ, hW⟩)
    · exact Or.inl (symmClosure_diff_subset_of_splinter μ C δ ⟨σ, hσ, hCW⟩)
  have hle_union : μr.real (symmClosure C) ≤
      μr.real C + μr.real (symmClosure C') + μr.real (symmClosure W) := by
    have h1 : μr.real (symmClosure C) ≤ μr.real (C ∪ (symmClosure C' ∪ symmClosure W)) :=
      measureReal_mono hsub
    have h2 := measureReal_union_le_of_finite μr C (symmClosure C' ∪ symmClosure W)
    have h3 := measureReal_union_le_of_finite μr (symmClosure C') (symmClosure W)
    linarith
  have hC'_le : μr.real (symmClosure C') ≤ (r.factorial : ℝ) * δ :=
    (measureReal_symmClosure_le μ C').trans
      (mul_le_mul_of_nonneg_left (measureReal_smallSplinterCode_le μ hC hδ.le) hF.le)
  have hW_le : μr.real (symmClosure W) ≤ μr1.real (symmClosure (sunflowerResidual C)) / δ :=
    measureReal_symmClosure_badExtCode_le μ hC hδ
  linarith

/-- Near-symmetry stability bound for single-insertion covering codes over an arbitrary probability
space `(X, μ)`: for every measurable single-insertion covering code `C ⊆ X^r`,
`symmAnalyticCoveringDensity μ (r + 1) r ≤ (μ^r).real C +`
`2 * r! * √((r + 1) * (μ^{r+1}).real (sunflowerResidual C))`. -/
theorem symmAnalyticCoveringDensity_le_add_sqrt_measureReal_sunflowerResidual
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {r : ℕ}
    {C : Set (Fin r → X)} (hC_meas : MeasurableSet C) (hC_cov : IsCoveringCode (r + 1) r C) :
    symmAnalyticCoveringDensity μ (r + 1) r ≤
      (Measure.pi fun _ : Fin r ↦ μ).real C +
        2 * (r.factorial : ℝ) *
          Real.sqrt (((r : ℝ) + 1) *
            (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C)) := by
  have hsym_le : symmAnalyticCoveringDensity μ (r + 1) r ≤
      (Measure.pi fun _ : Fin r ↦ μ).real (symmClosure C) :=
    symmAnalyticCoveringDensity_le_measureReal μ
      (measurableSet_symmClosure hC_meas).nullMeasurableSet
      (isSymmetric_symmClosure C) (isCoveringCode_symmClosure hC_cov)
  have h1 := hsym_le.trans (measureReal_symmClosure_le_add_sqrt_symmClosure_sunflowerResidual μ
    hC_meas)
  have hSR_le :
      (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (symmClosure (sunflowerResidual C)) ≤
        ((r + 1).factorial : ℝ) *
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C) :=
    measureReal_symmClosure_le μ (sunflowerResidual C)
  have hfac_eq :
      (r.factorial : ℝ) * (((r + 1).factorial : ℝ) *
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C)) =
        ((r.factorial : ℝ) ^ 2) *
          (((r : ℝ) + 1) *
            (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring
  have hsqrt_le :
      Real.sqrt ((r.factorial : ℝ) *
          (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (symmClosure (sunflowerResidual C))) ≤
        (r.factorial : ℝ) *
          Real.sqrt (((r : ℝ) + 1) *
            (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C)) := by
    calc Real.sqrt ((r.factorial : ℝ) *
            (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (symmClosure (sunflowerResidual C)))
        ≤ Real.sqrt ((r.factorial : ℝ) * (((r + 1).factorial : ℝ) *
            (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C))) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul_of_nonneg_left hSR_le (Nat.cast_nonneg _)
      _ = Real.sqrt (((r.factorial : ℝ) ^ 2) *
            (((r : ℝ) + 1) *
              (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C))) := by
          rw [hfac_eq]
      _ = (r.factorial : ℝ) *
            Real.sqrt (((r : ℝ) + 1) *
              (Measure.pi fun _ : Fin (r + 1) ↦ μ).real (sunflowerResidual C)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  linarith

/-! ### 4. Compiling errata disproofs -/

/-- Compiling disproof of the unrestricted `1 / r < s(r + 1, r)` assertion at `r = 1` and `r = 2`:
both positive integers satisfy `s(r + 1, r) = 1 / r`, refuting `1 / r < s(r + 1, r)`. -/
theorem exists_not_inv_lt_coveringDensity_one_two :
    ¬ ((1 : ℝ) / (1 : ℕ) < coveringDensity (1 + 1) 1) ∧
      ¬ ((1 : ℝ) / (2 : ℕ) < coveringDensity (2 + 1) 2) ∧
      ∃ r : ℕ, 0 < r ∧
        Tendsto (fun n : ℕ ↦ (minCoveringCard n (r + 1) r : ℝ) / (n : ℝ) ^ r)
          atTop (𝓝 (coveringDensity (r + 1) r)) ∧
        ¬ (1 / (r : ℝ) < coveringDensity (r + 1) r) :=
  ⟨not_inv_lt_coveringDensity_one_two.1, not_inv_lt_coveringDensity_one_two.2,
    2, by omega, tendsto_minCoveringCard_div_pow (by omega) (by omega),
    by simpa using not_inv_lt_coveringDensity_one_two.2⟩

private def nonconsecWitnessCode : Finset (Fin 2 → Fin 3) :=
  { ![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2], ![2, 2] }

private lemma nonconsecWitnessCode_props :
    nonconsecWitnessCode.card = 7 ∧
    (∀ a : Fin 3 → Fin 3, ∃ i : Fin 3, a ∘ i.succAbove ∈ nonconsecWitnessCode) ∧
    (Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
      a ∘ (0 : Fin 3).succAbove ∈ nonconsecWitnessCode ∧
        a ∘ (2 : Fin 3).succAbove ∈ nonconsecWitnessCode).card = 15 ∧
    (Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
      a ∘ (0 : Fin 3).succAbove ∉ nonconsecWitnessCode ∧
        a ∘ (1 : Fin 3).succAbove ∈ nonconsecWitnessCode ∧
        a ∘ (2 : Fin 3).succAbove ∈ nonconsecWitnessCode).card = 4 := by decide

/-- Explicit counterexample on `Fin 3` (`r = 2`) with `uniformFinMeasure 3` exhibiting a covering
single-insertion code `C ⊆ (Fin 3)^2` of cardinality `7` for which the non-consecutive deletion-lift
intersection `delLift 0 C ∩ delLift 2 C` has measure `15 / 27 < 49 / 81 = ((μ^2).real C)^2` and the
residual difference `sunflowerResidualDiff C 0` has measure
`4 / 27 > 10 / 81 = (1 - (μ^2).real C) * (2 * (μ^2).real C - 1)`. -/
theorem exists_delLift_nonconsecutive_inter_lt_sq_and_sunflowerResidualDiff_gt :
    ∃ C : Finset (Fin 2 → Fin 3),
      C.card = 7 ∧
      IsCoveringCode 3 2 (C : Set (Fin 2 → Fin 3)) ∧
      (Measure.pi fun _ : Fin 3 ↦ uniformFinMeasure 3).real
          (delLift 0 (C : Set (Fin 2 → Fin 3)) ∩ delLift 2 (C : Set (Fin 2 → Fin 3))) <
        ((Measure.pi fun _ : Fin 2 ↦ uniformFinMeasure 3).real (C : Set (Fin 2 → Fin 3))) ^ 2 ∧
      (1 - (Measure.pi fun _ : Fin 2 ↦ uniformFinMeasure 3).real (C : Set (Fin 2 → Fin 3))) *
          (2 * (Measure.pi fun _ : Fin 2 ↦ uniformFinMeasure 3).real (C : Set (Fin 2 → Fin 3)) -
            1) <
        (Measure.pi fun _ : Fin 3 ↦ uniformFinMeasure 3).real
          (sunflowerResidualDiff (C : Set (Fin 2 → Fin 3)) 0) := by
  obtain ⟨hcard, hcov_dec, hinter_card, hR0_card⟩ := nonconsecWitnessCode_props
  have hCcov : IsCoveringCode 3 2 (nonconsecWitnessCode : Set (Fin 2 → Fin 3)) := by
    rw [isCoveringCode_iff]
    intro a
    obtain ⟨i, hi⟩ := hcov_dec a
    exact ⟨a ∘ i.succAbove, hi, (covers_succ_iff _ _).mpr ⟨i, rfl⟩⟩
  refine ⟨nonconsecWitnessCode, hcard, hCcov, ?_, ?_⟩
  · let F_inter : Finset (Fin 3 → Fin 3) :=
      Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
        a ∘ (0 : Fin 3).succAbove ∈ nonconsecWitnessCode ∧
          a ∘ (2 : Fin 3).succAbove ∈ nonconsecWitnessCode
    have hF_eq : (F_inter : Set (Fin 3 → Fin 3)) =
        delLift 0 (nonconsecWitnessCode : Set (Fin 2 → Fin 3)) ∩
          delLift 2 (nonconsecWitnessCode : Set (Fin 2 → Fin 3)) := by
      ext a
      simp only [F_inter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_inter_iff, mem_delLift_iff]
    rw [← hF_eq, measureReal_pi_uniformFinMeasure (by omega) F_inter,
      measureReal_pi_uniformFinMeasure (by omega) nonconsecWitnessCode, hinter_card, hcard]
    norm_num
  · let F_R0 : Finset (Fin 3 → Fin 3) :=
      Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
        a ∘ (0 : Fin 3).succAbove ∉ nonconsecWitnessCode ∧
          a ∘ (1 : Fin 3).succAbove ∈ nonconsecWitnessCode ∧
          a ∘ (2 : Fin 3).succAbove ∈ nonconsecWitnessCode
    have hR0_eq : (F_R0 : Set (Fin 3 → Fin 3)) =
        sunflowerResidualDiff (nonconsecWitnessCode : Set (Fin 2 → Fin 3)) 0 := by
      rw [sunflowerResidualDiff_eq_multiResidual hCcov 0]
      ext a
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, F_R0,
        MeasureTheory.mem_multiResidual_iff, mem_delLift_iff, Finset.mem_coe]
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h0, 1, 2, by decide, h1, h2⟩
      · rintro ⟨h0, i₁, i₂, hne, hi₁, hi₂⟩
        refine ⟨h0, ?_, ?_⟩
        · fin_cases i₁ <;> fin_cases i₂
          · exact absurd rfl hne
          · exact absurd hi₁ h0
          · exact absurd hi₁ h0
          · exact absurd hi₂ h0
          · exact absurd rfl hne
          · exact hi₁
          · exact absurd hi₂ h0
          · exact hi₂
          · exact absurd rfl hne
        · fin_cases i₁ <;> fin_cases i₂
          · exact absurd rfl hne
          · exact absurd hi₁ h0
          · exact absurd hi₁ h0
          · exact absurd hi₂ h0
          · exact absurd rfl hne
          · exact hi₂
          · exact absurd hi₂ h0
          · exact hi₁
          · exact absurd rfl hne
    rw [← hR0_eq, measureReal_pi_uniformFinMeasure (by omega) F_R0,
      measureReal_pi_uniformFinMeasure (by omega) nonconsecWitnessCode, hR0_card, hcard]
    norm_num

private def symmResidualWitnessCode : Finset (Fin 2 → Fin 3) :=
  { ![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 2] }

private def isResidualTriple (a : Fin 3 → Fin 3) : Bool :=
  !decide (∀ i : Fin 3, a ∘ i.succAbove ∈ symmResidualWitnessCode) &&
    decide (∀ i : Fin 3,
      !(a ∘ i.succAbove ∈ symmResidualWitnessCode ∧
        ∀ j : Fin 3, j ≠ i → a ∘ j.succAbove ∉ symmResidualWitnessCode))

private lemma symmResidualWitnessCode_props :
    symmResidualWitnessCode.card = 6 ∧
    (∀ a : Fin 3 → Fin 3, ∃ i : Fin 3, a ∘ i.succAbove ∈ symmResidualWitnessCode) ∧
    (Finset.univ.filter fun a : Fin 3 → Fin 3 ↦ isResidualTriple a = true).card = 5 ∧
    (Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
      ∃ σ : Equiv.Perm (Fin 3), isResidualTriple (a ∘ σ) = true).card = 12 := by decide

/-- Explicit witness on `Fin 3` (`r = 2`) showing that a single-insertion covering code
`C ⊆ (Fin 3)^2` can satisfy
`r! * (μ^{r+1}).real (sunflowerResidual C) < (μ^{r+1}).real (symmClosure (sunflowerResidual C))`
(`10 / 27 < 12 / 27`), because `sunflowerResidual C ⊆ X^{r+1}` has `(r + 1)!` coordinate
permutations rather than `r!`. -/
theorem exists_measureReal_symmClosure_sunflowerResidual_gt_factorial_mul :
    ∃ C : Finset (Fin 2 → Fin 3),
      IsCoveringCode 3 2 (C : Set (Fin 2 → Fin 3)) ∧
      ((2 : ℕ).factorial : ℝ) *
          (Measure.pi fun _ : Fin 3 ↦ uniformFinMeasure 3).real
            (sunflowerResidual (C : Set (Fin 2 → Fin 3))) <
        (Measure.pi fun _ : Fin 3 ↦ uniformFinMeasure 3).real
          (symmClosure (sunflowerResidual (C : Set (Fin 2 → Fin 3)))) := by
  obtain ⟨_, hcov_dec, hR_card, hSR_card⟩ := symmResidualWitnessCode_props
  have hCcov : IsCoveringCode 3 2 (symmResidualWitnessCode : Set (Fin 2 → Fin 3)) := by
    rw [isCoveringCode_iff]
    intro a
    obtain ⟨i, hi⟩ := hcov_dec a
    exact ⟨a ∘ i.succAbove, hi, (covers_succ_iff _ _).mpr ⟨i, rfl⟩⟩
  let F_R : Finset (Fin 3 → Fin 3) :=
    Finset.univ.filter fun a : Fin 3 → Fin 3 ↦ isResidualTriple a = true
  let F_SR : Finset (Fin 3 → Fin 3) :=
    Finset.univ.filter fun a : Fin 3 → Fin 3 ↦
      ∃ σ : Equiv.Perm (Fin 3), isResidualTriple (a ∘ σ) = true
  have hmem_R_iff : ∀ a : Fin 3 → Fin 3,
      isResidualTriple a = true ↔
        a ∈ sunflowerResidual (symmResidualWitnessCode : Set (Fin 2 → Fin 3)) := by
    intro a
    simp only [isResidualTriple, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_iff, mem_sunflowerResidual_iff, mem_sunflowerKernel_iff,
      mem_sunflowerPetal_iff, mem_delLift_iff, Finset.mem_coe]
  have hFR_eq : (F_R : Set (Fin 3 → Fin 3)) =
      sunflowerResidual (symmResidualWitnessCode : Set (Fin 2 → Fin 3)) := by
    ext a
    simp [F_R, hmem_R_iff]
  have hFSR_eq : (F_SR : Set (Fin 3 → Fin 3)) =
      symmClosure (sunflowerResidual (symmResidualWitnessCode : Set (Fin 2 → Fin 3))) := by
    ext a
    simp [F_SR, mem_symmClosure_iff, hmem_R_iff]
  refine ⟨symmResidualWitnessCode, hCcov, ?_⟩
  rw [← hFSR_eq, ← hFR_eq, measureReal_pi_uniformFinMeasure (by omega) F_R,
    measureReal_pi_uniformFinMeasure (by omega) F_SR, hR_card, hSR_card]
  norm_num [Nat.factorial]

end Papers.arxiv_2409_06425
