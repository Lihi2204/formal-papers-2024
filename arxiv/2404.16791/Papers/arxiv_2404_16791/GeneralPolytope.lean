module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Patrice Koehl,
"Extreme points of general transportation polytopes", arXiv:2404.16791 (v1),
https://arxiv.org/abs/2404.16791v1. Original paper copyright (c) 2024 Patrice Koehl,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.VonNeumannTrace
public import Mathlib.Data.Matrix.PEquiv
public import Papers.arxiv_2404_16791.BipartitePerturbation
public import Papers.arxiv_2404_16791.Defs

/-!
# Extreme Points and Convex Hull of General Transportation Polytopes

Extreme-point and convex-hull characterizations for general interval-bounded transportation
polytopes $\mathcal{U}(R_{\min}^{\max}, C_{\min}^{\max})$ over arbitrary finite index types,
together with their specialization to rectangular doubly substochastic matrices and partial
permutation matrices (`PEquiv.toMatrix`), formalizing Section 4 and Section 1 Remark ii of
Patrice Koehl, *"Extreme points of general transportation polytopes"* (`arXiv:2404.16791v1`).

## Main declarations

* Mutable-vertex and open-segment perturbation bridge:
  `Matrix.isMutableRow_of_not_exists_int_cast`,
  `Matrix.isMutableCol_of_not_exists_int_cast`,
  `Matrix.isMutableRow_of_existsUnique_isFractionalEntry`,
  `Matrix.isMutableCol_of_existsUnique_isFractionalEntry`,
  `Matrix.IsMutableVertex`, `Matrix.isMutableVertex_def`,
  `Matrix.isMutableVertex_inl`, `Matrix.isMutableVertex_inr`,
  `Matrix.isMutableVertex_of_existsUnique_adj`,
  `Matrix.exists_openSegment_mem_transportationPolytope_of_perturbation`.
* Extreme points and convex hull of $\mathcal{U}(R_{\min}^{\max}, C_{\min}^{\max})$:
  `Matrix.mem_binaryTransportationMatrices_of_mem_extremePoints`,
  `Matrix.extremePoints_transportationPolytope`,
  `Matrix.transportationPolytope_eq_convexHull`.
* Doubly substochastic and subpermutation specialization (Mirsky 1959, Čihák 1970):
  `Matrix.transportationPolytope_zero_one_eq_doublySubstochastic`,
  `Matrix.binaryTransportationMatrices_zero_one_eq_range_pequiv`,
  `Matrix.doublySubstochastic_eq_convexHull_pequiv`,
  `Matrix.extremePoints_doublySubstochastic`.

## Source correspondence

Corresponds to `arXiv:2404.16791v1` (`polytopes.tex`):
* Section 4 (`\label{lem:lem4}`):
  `Matrix.isMutableRow_of_not_exists_int_cast`,
  `Matrix.isMutableCol_of_not_exists_int_cast`,
  `Matrix.isMutableRow_of_existsUnique_isFractionalEntry`,
  `Matrix.isMutableCol_of_existsUnique_isFractionalEntry`,
  `Matrix.IsMutableVertex`, `Matrix.isMutableVertex_of_existsUnique_adj`,
  `Matrix.exists_openSegment_mem_transportationPolytope_of_perturbation`,
  `Matrix.mem_binaryTransportationMatrices_of_mem_extremePoints`.
* Section 1 (`\label{th:th2}` part a) and Section 4:
  `Matrix.extremePoints_transportationPolytope`,
  `Matrix.transportationPolytope_eq_convexHull`.
* Section 1, Remark ii ($R_{\min} = 0$, $R_{\max} = 1$, $C_{\min} = 0$, $C_{\max} = 1$):
  `Matrix.transportationPolytope_zero_one_eq_doublySubstochastic`,
  `Matrix.binaryTransportationMatrices_zero_one_eq_range_pequiv`,
  `Matrix.doublySubstochastic_eq_convexHull_pequiv`,
  `Matrix.extremePoints_doublySubstochastic`.

* Note on Section 4 (`\label{lem:lem4}`, Case 2): open alternating paths between degree-one
  fractional lines in the fractional bipartite graph are informally called "incomplete loops,
  i.e. cycles"; here Case 1 and Case 2 are split cleanly according to whether
  `SimpleGraph.bipartiteOfRel (IsFractionalEntry A)` has a cycle or is acyclic (a forest, in which
  any fractional edge lies in a maximal path between two degree-one leaves).
-/

@[expose] public section

namespace Papers.arxiv_2404_16791

open Matrix

/-! ### 1. Mutable vertices and symmetric open-segment perturbations -/

section MutableAndPerturbation
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- If `A` belongs to `transportationPolytope rMin rMax cMin cMax` and row `i` has non-integral
row sum, then row `i` is mutable (`rMin i < rowSumVec A i < rMax i`). -/
theorem isMutableRow_of_not_exists_int_cast {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ transportationPolytope rMin rMax cMin cMax) {i : μ}
    (hnot : ¬∃ z : ℤ, rowSumVec A i = (z : ℝ)) :
    IsMutableRow rMin rMax A i := by
  have hR := (mem_transportationPolytope_iff.mp hA).2.1 i
  exact isMutableRow_iff.mpr (strict_int_bounds_of_not_int_cast hR.1 hR.2 hnot)

/-- If `A` belongs to `transportationPolytope rMin rMax cMin cMax` and column `j` has non-integral
column sum, then column `j` is mutable (`cMin j < colSumVec A j < cMax j`). -/
theorem isMutableCol_of_not_exists_int_cast {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ transportationPolytope rMin rMax cMin cMax) {j : ν}
    (hnot : ¬∃ z : ℤ, colSumVec A j = (z : ℝ)) :
    IsMutableCol cMin cMax A j := by
  have hC := (mem_transportationPolytope_iff.mp hA).2.2 j
  exact isMutableCol_iff.mpr (strict_int_bounds_of_not_int_cast hC.1 hC.2 hnot)

/-- If `A` belongs to `transportationPolytope rMin rMax cMin cMax` and row `i` contains a unique
fractional entry, then row `i` is mutable. -/
theorem isMutableRow_of_existsUnique_isFractionalEntry {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ transportationPolytope rMin rMax cMin cMax) {i : μ}
    (huniq : ∃! j : ν, IsFractionalEntry A i j) :
    IsMutableRow rMin rMax A i := by
  have h01 := (mem_transportationPolytope_iff.mp hA).1
  have huniq' : ∃! j : ν, 0 < A i j ∧ A i j < 1 := by
    simpa only [isFractionalEntry_iff] using huniq
  have hnot : ¬∃ z : ℤ, rowSumVec A i = (z : ℝ) := by
    rw [rowSumVec_apply]
    exact not_exists_int_cast_row_sum_of_unique_fractional h01 huniq'
  exact isMutableRow_of_not_exists_int_cast hA hnot

/-- If `A` belongs to `transportationPolytope rMin rMax cMin cMax` and column `j` contains a unique
fractional entry, then column `j` is mutable. -/
theorem isMutableCol_of_existsUnique_isFractionalEntry {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ transportationPolytope rMin rMax cMin cMax) {j : ν}
    (huniq : ∃! i : μ, IsFractionalEntry A i j) :
    IsMutableCol cMin cMax A j := by
  have h01 := (mem_transportationPolytope_iff.mp hA).1
  have huniq' : ∃! i : μ, 0 < A i j ∧ A i j < 1 := by
    simpa only [isFractionalEntry_iff] using huniq
  have hnot : ¬∃ z : ℤ, colSumVec A j = (z : ℝ) := by
    rw [colSumVec_apply]
    exact not_exists_int_cast_col_sum_of_unique_fractional h01 huniq'
  exact isMutableCol_of_not_exists_int_cast hA hnot

/-- Unified row/column mutability predicate on `μ ⊕ ν`: `IsMutableRow rMin rMax A i` at
`Sum.inl i`, and `IsMutableCol cMin cMax A j` at `Sum.inr j`. -/
def IsMutableVertex (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) (A : Matrix μ ν ℝ) : μ ⊕ ν → Prop
  | .inl i => IsMutableRow rMin rMax A i
  | .inr j => IsMutableCol cMin cMax A j

lemma isMutableVertex_def (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ)
    (A : Matrix μ ν ℝ) (z : μ ⊕ ν) :
    IsMutableVertex rMin rMax cMin cMax A z ↔
      match z with
      | .inl i => IsMutableRow rMin rMax A i
      | .inr j => IsMutableCol cMin cMax A j := by
  cases z <;> rfl

@[simp, grind =]
lemma isMutableVertex_inl (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ)
    (A : Matrix μ ν ℝ) (i : μ) :
    IsMutableVertex rMin rMax cMin cMax A (.inl i) ↔ IsMutableRow rMin rMax A i :=
  Iff.rfl

@[simp, grind =]
lemma isMutableVertex_inr (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ)
    (A : Matrix μ ν ℝ) (j : ν) :
    IsMutableVertex rMin rMax cMin cMax A (.inr j) ↔ IsMutableCol cMin cMax A j :=
  Iff.rfl

/-- Any degree-one vertex `z : μ ⊕ ν` in the bipartite fractional-entry graph of a matrix
`A ∈ transportationPolytope rMin rMax cMin cMax` is mutable. -/
theorem isMutableVertex_of_existsUnique_adj {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ}
    {A : Matrix μ ν ℝ} (hA : A ∈ transportationPolytope rMin rMax cMin cMax) {z : μ ⊕ ν}
    (hadj : ∃! w, (SimpleGraph.bipartiteOfRel (IsFractionalEntry A)).Adj z w) :
    IsMutableVertex rMin rMax cMin cMax A z := by
  cases z with
  | inl i =>
    rw [isMutableVertex_inl]
    exact isMutableRow_of_existsUnique_isFractionalEntry hA
      ((existsUnique_adj_bipartiteOfRel_inl_iff i).mp hadj)
  | inr j =>
    rw [isMutableVertex_inr]
    exact isMutableCol_of_existsUnique_isFractionalEntry hA
      ((existsUnique_adj_bipartiteOfRel_inr_iff j).mp hadj)

/-- Given `A ∈ transportationPolytope rMin rMax cMin cMax` and a nonzero perturbation `N` supported
on fractional entries of `A` whose line sums lie in `{-1, 0, 1}` and vanish outside mutable
vertices of `A`, there exists `ε > 0` such that `A + ε • N` and `A - ε • N` are distinct members of
`transportationPolytope rMin rMax cMin cMax` whose open segment contains `A`. -/
theorem exists_openSegment_mem_transportationPolytope_of_perturbation
    {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A N : Matrix μ ν ℝ}
    (hA : A ∈ transportationPolytope rMin rMax cMin cMax)
    (hN0 : N ≠ 0)
    (hsupp : ∀ i j, ¬IsFractionalEntry A i j → N i j = 0)
    (hline : ∀ z : μ ⊕ ν,
      bipartiteLineSum N z = -1 ∨ bipartiteLineSum N z = 0 ∨ bipartiteLineSum N z = 1)
    (hmut : ∀ z : μ ⊕ ν, bipartiteLineSum N z ≠ 0 → IsMutableVertex rMin rMax cMin cMax A z) :
    ∃ ε : ℝ, 0 < ε ∧
      (A + ε • N) ∈ transportationPolytope rMin rMax cMin cMax ∧
      (A - ε • N) ∈ transportationPolytope rMin rMax cMin cMax ∧
      A + ε • N ≠ A - ε • N ∧
      A ∈ openSegment ℝ (A + ε • N) (A - ε • N) := by
  classical
  obtain ⟨h01, hR, hC⟩ := mem_transportationPolytope_iff.mp hA
  obtain ⟨i₀, _, _⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hN0 (Matrix.ext hall)
  have hne_univ : (Finset.univ : Finset (μ ⊕ ν)).Nonempty := ⟨.inl i₀, Finset.mem_univ _⟩
  let slack : μ ⊕ ν → ℝ := fun z ↦
    if bipartiteLineSum N z = 0 then 1
    else match z with
      | .inl i => min (rowSumVec A i - (rMin i : ℝ)) ((rMax i : ℝ) - rowSumVec A i)
      | .inr j => min (colSumVec A j - (cMin j : ℝ)) ((cMax j : ℝ) - colSumVec A j)
  have hslack_pos : ∀ z : μ ⊕ ν, 0 < slack z := fun z ↦ by
    dsimp only [slack]
    split_ifs with hz0
    · exact zero_lt_one
    · have hz_mut := hmut z hz0
      cases z with
      | inl i =>
        rw [isMutableVertex_inl, isMutableRow_iff] at hz_mut
        exact lt_min (sub_pos.mpr hz_mut.1) (sub_pos.mpr hz_mut.2)
      | inr j =>
        rw [isMutableVertex_inr, isMutableCol_iff] at hz_mut
        exact lt_min (sub_pos.mpr hz_mut.1) (sub_pos.mpr hz_mut.2)
  let δ : ℝ := Finset.univ.inf' hne_univ slack
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne_univ).mpr fun z _ ↦ hslack_pos z
  have hsupp' : ∀ i j, ¬(0 < A i j ∧ A i j < 1) → N i j = 0 :=
    fun i j hnot ↦ hsupp i j (mt isFractionalEntry_iff.mp hnot)
  obtain ⟨ε, hε_pos, hε_lt_δ, hE₁_box, hE₂_box, hne_E, hseg⟩ :=
    exists_eps_unitBox_openSegment h01 hN0 hsupp' hδ_pos
  have hrow_step : ∀ (s : ℝ), -ε ≤ s → s ≤ ε → ∀ i : μ,
      (rMin i : ℝ) ≤ rowSumVec (A + s • N) i ∧ rowSumVec (A + s • N) i ≤ (rMax i : ℝ) := by
    intro s hs_lo hs_hi i
    have hsum_eq : rowSumVec (A + s • N) i =
        rowSumVec A i + s * bipartiteLineSum N (.inl i) := by
      rw [rowSumVec_add, rowSumVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        rowSumVec_apply N i, bipartiteLineSum_inl]
    rw [hsum_eq]
    by_cases hz0 : bipartiteLineSum N (.inl i) = 0
    · rw [hz0, mul_zero, add_zero]
      exact hR i
    · have hle_slack : ε ≤ slack (.inl i) :=
        hε_lt_δ.le.trans (Finset.inf'_le slack (Finset.mem_univ (.inl i)))
      have hslack_eq :
          slack (.inl i) = min (rowSumVec A i - (rMin i : ℝ)) ((rMax i : ℝ) - rowSumVec A i) :=
        ite_eq_right hz0
      rw [hslack_eq, le_min_iff] at hle_slack
      rcases hline (.inl i) with hneg1 | h0 | hpos1
      · rw [hneg1]
        exact ⟨by linarith [hle_slack.1], by linarith [hle_slack.2]⟩
      · exact absurd h0 hz0
      · rw [hpos1]
        exact ⟨by linarith [hle_slack.1], by linarith [hle_slack.2]⟩
  have hcol_step : ∀ (s : ℝ), -ε ≤ s → s ≤ ε → ∀ j : ν,
      (cMin j : ℝ) ≤ colSumVec (A + s • N) j ∧ colSumVec (A + s • N) j ≤ (cMax j : ℝ) := by
    intro s hs_lo hs_hi j
    have hsum_eq : colSumVec (A + s • N) j =
        colSumVec A j + s * bipartiteLineSum N (.inr j) := by
      rw [colSumVec_add, colSumVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        colSumVec_apply N j, bipartiteLineSum_inr]
    rw [hsum_eq]
    by_cases hz0 : bipartiteLineSum N (.inr j) = 0
    · rw [hz0, mul_zero, add_zero]
      exact hC j
    · have hle_slack : ε ≤ slack (.inr j) :=
        hε_lt_δ.le.trans (Finset.inf'_le slack (Finset.mem_univ (.inr j)))
      have hslack_eq :
          slack (.inr j) = min (colSumVec A j - (cMin j : ℝ)) ((cMax j : ℝ) - colSumVec A j) :=
        ite_eq_right hz0
      rw [hslack_eq, le_min_iff] at hle_slack
      rcases hline (.inr j) with hneg1 | h0 | hpos1
      · rw [hneg1]
        exact ⟨by linarith [hle_slack.1], by linarith [hle_slack.2]⟩
      · exact absurd h0 hz0
      · rw [hpos1]
        exact ⟨by linarith [hle_slack.1], by linarith [hle_slack.2]⟩
  have hsub_eq : A - ε • N = A + (-ε) • N := by
    rw [neg_smul, sub_eq_add_neg]
  refine ⟨ε, hε_pos, ?_, ?_, hne_E, hseg⟩
  · exact mem_transportationPolytope_iff.mpr
      ⟨hE₁_box, hrow_step ε (by linarith) le_rfl, hcol_step ε (by linarith) le_rfl⟩
  · rw [hsub_eq]
    exact mem_transportationPolytope_iff.mpr ⟨hsub_eq ▸ hE₂_box,
      hrow_step (-ε) le_rfl (by linarith), hcol_step (-ε) le_rfl (by linarith)⟩

end MutableAndPerturbation

/-! ### 2. Extreme points and convex hull of $\mathcal{U}(R_{\min}^{\max}, C_{\min}^{\max})$ -/

section ExtremePointsAndHull
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- Every extreme point of `transportationPolytope rMin rMax cMin cMax` is `{0, 1}`-valued and
hence belongs to `binaryTransportationMatrices rMin rMax cMin cMax`. -/
theorem mem_binaryTransportationMatrices_of_mem_extremePoints
    {rMin rMax : μ → ℤ} {cMin cMax : ν → ℤ} {A : Matrix μ ν ℝ}
    (hExt : A ∈ (transportationPolytope rMin rMax cMin cMax).extremePoints ℝ) :
    A ∈ binaryTransportationMatrices rMin rMax cMin cMax := by
  rw [mem_extremePoints] at hExt
  obtain ⟨hA, hExtr⟩ := hExt
  rw [mem_binaryTransportationMatrices_iff]
  refine ⟨hA, ?_⟩
  by_contra hnot01
  obtain ⟨h01, hR, hC⟩ := mem_transportationPolytope_iff.mp hA
  obtain ⟨i₀, j₀, hfrac₀⟩ := (not_isZeroOneValued_iff_exists_isFractionalEntry h01).mp hnot01
  by_cases hacyc : (SimpleGraph.bipartiteOfRel (IsFractionalEntry A)).IsAcyclic
  · have hadj₀ : (SimpleGraph.bipartiteOfRel (IsFractionalEntry A)).Adj (.inl i₀) (.inr j₀) :=
      (SimpleGraph.bipartiteOfRel_adj_inl_inr _ _ _).mpr hfrac₀
    obtain ⟨u, v, p, huv, hp, _, _, hu_uniq, hv_uniq⟩ :=
      exists_leaf_path_of_isAcyclic_adj hacyc hadj₀
    let N : Matrix μ ν ℝ := walkPerturbation p (-1)
    have hnil : ¬p.Nil := by
      rintro ⟨⟩
      exact huv rfl
    have hN0 : N ≠ 0 := walkPerturbation_ne_zero_of_isTrail hp.isTrail hnil (by norm_num)
    have hsupp : ∀ i j, ¬IsFractionalEntry A i j → N i j = 0 :=
      fun i j hnr ↦ walkPerturbation_apply_eq_zero_of_not_rel p (-1) hnr
    have hline : ∀ z : μ ⊕ ν,
        bipartiteLineSum N z = -1 ∨ bipartiteLineSum N z = 0 ∨ bipartiteLineSum N z = 1 := by
      intro z
      by_cases hzu : z = u
      · subst hzu
        exact Or.inl (bipartiteLineSum_walkPerturbation_start p (-1) huv)
      · by_cases hzv : z = v
        · subst hzv
          rw [bipartiteLineSum_walkPerturbation_end p (-1) huv]
          rcases Nat.even_or_odd p.length with heven | hodd
          · rw [heven.neg_one_pow]
            exact Or.inr (Or.inr (by ring))
          · rw [hodd.neg_one_pow]
            exact Or.inl (by ring)
        · exact Or.inr (Or.inl (bipartiteLineSum_walkPerturbation_of_ne p (-1) hzu hzv))
    have hmut :
        ∀ z : μ ⊕ ν, bipartiteLineSum N z ≠ 0 → IsMutableVertex rMin rMax cMin cMax A z := by
      intro z hz0
      by_cases hzu : z = u
      · subst hzu
        exact isMutableVertex_of_existsUnique_adj hA hu_uniq
      · by_cases hzv : z = v
        · subst hzv
          exact isMutableVertex_of_existsUnique_adj hA hv_uniq
        · exact absurd (bipartiteLineSum_walkPerturbation_of_ne p (-1) hzu hzv) hz0
    obtain ⟨ε, _, hE₁, hE₂, hne, hseg⟩ :=
      exists_openSegment_mem_transportationPolytope_of_perturbation hA hN0 hsupp hline hmut
    obtain ⟨h1, h2⟩ := hExtr (A + ε • N) hE₁ (A - ε • N) hE₂ hseg
    exact hne (h1.trans h2.symm)
  · have hrel : IsFractionalEntry A = fun i j ↦ 0 < A i j ∧ A i j < 1 := by
      ext i j
      exact isFractionalEntry_iff
    obtain ⟨E₁, E₂, hne, hseg, hE₁_01, hE₂_01, hE₁_row, hE₂_row, hE₁_col, hE₂_col, _, _⟩ :=
      exists_cycle_perturbation_of_not_isAcyclic h01 (hrel ▸ hacyc)
    have hE₁_mem : E₁ ∈ transportationPolytope rMin rMax cMin cMax := by
      rw [mem_transportationPolytope_iff]
      refine ⟨hE₁_01, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [rowSumVec_apply, hE₁_row i, ← rowSumVec_apply]
        exact hR i
      · rw [colSumVec_apply, hE₁_col j, ← colSumVec_apply]
        exact hC j
    have hE₂_mem : E₂ ∈ transportationPolytope rMin rMax cMin cMax := by
      rw [mem_transportationPolytope_iff]
      refine ⟨hE₂_01, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [rowSumVec_apply, hE₂_row i, ← rowSumVec_apply]
        exact hR i
      · rw [colSumVec_apply, hE₂_col j, ← colSumVec_apply]
        exact hC j
    obtain ⟨h1, h2⟩ := hExtr E₁ hE₁_mem E₂ hE₂_mem hseg
    exact hne (h1.trans h2.symm)

/-- The extreme points of `transportationPolytope rMin rMax cMin cMax` are precisely the `{0, 1}`
matrices in `binaryTransportationMatrices rMin rMax cMin cMax`. -/
theorem extremePoints_transportationPolytope (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    (transportationPolytope rMin rMax cMin cMax).extremePoints ℝ =
      binaryTransportationMatrices rMin rMax cMin cMax :=
  Set.Subset.antisymm
    (fun _ ↦ mem_binaryTransportationMatrices_of_mem_extremePoints)
    (fun _ ↦ mem_extremePoints_transportationPolytope_of_mem_binary)

/-- The general transportation polytope `transportationPolytope rMin rMax cMin cMax` equals the
convex hull of `binaryTransportationMatrices rMin rMax cMin cMax`. -/
theorem transportationPolytope_eq_convexHull (rMin rMax : μ → ℤ) (cMin cMax : ν → ℤ) :
    transportationPolytope rMin rMax cMin cMax =
      convexHull ℝ (binaryTransportationMatrices rMin rMax cMin cMax) :=
  eq_convexHull_of_isCompact_convex_extremePoints_eq
    (isCompact_transportationPolytope rMin rMax cMin cMax)
    (convex_transportationPolytope rMin rMax cMin cMax)
    (finite_binaryTransportationMatrices rMin rMax cMin cMax)
    (extremePoints_transportationPolytope rMin rMax cMin cMax)

end ExtremePointsAndHull

/-! ### 3. Doubly substochastic and subpermutation specialization -/

section DoublySubstochasticSpecialization

private lemma eq_of_zero_one_sum_le_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ x, g x = 0 ∨ g x = 1) (hsum : ∑ x, g x ≤ 1) {x y : α}
    (hx : g x = 1) (hy : g y = 1) :
    x = y := by
  classical
  by_contra hne
  have hnn : ∀ z, 0 ≤ g z := fun z ↦ by
    rcases hg z with h0 | h1 <;> linarith
  have hpair : ∑ z ∈ ({x, y} : Finset α), g z ≤ ∑ z, g z :=
    Finset.sum_le_univ_sum_of_nonneg hnn
  rw [Finset.sum_pair hne, hx, hy] at hpair
  linarith

section NoDecidableEq
variable {μ ν : Type*} [Fintype μ] [Fintype ν]

/-- With row and column bounds `[0, 1]`, `transportationPolytope 0 1 0 1` coincides with the set of
rectangular doubly substochastic matrices `{A : Matrix μ ν ℝ | A.IsDoublySubstochastic}`. -/
theorem transportationPolytope_zero_one_eq_doublySubstochastic :
    transportationPolytope (0 : μ → ℤ) 1 (0 : ν → ℤ) 1 =
      {A : Matrix μ ν ℝ | A.IsDoublySubstochastic} := by
  ext A
  rw [mem_transportationPolytope_iff, Set.mem_ofPred_eq, isDoublySubstochastic_iff]
  constructor
  · rintro ⟨h01, hR, hC⟩
    refine ⟨fun i j ↦ (h01 i j).1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simpa only [rowSumVec_apply, Pi.one_apply, Int.cast_one] using (hR i).2
    · simpa only [colSumVec_apply, Pi.one_apply, Int.cast_one] using (hC j).2
  · intro hW
    have hW' : A.IsDoublySubstochastic := (isDoublySubstochastic_iff A).mpr hW
    refine ⟨fun i j ↦ ⟨hW'.nonneg i j, hW'.le_one i j⟩, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [rowSumVec_apply, Pi.zero_apply, Pi.one_apply, Int.cast_zero, Int.cast_one]
      exact ⟨Finset.sum_nonneg fun j _ ↦ hW'.nonneg i j, hW'.sum_row_le i⟩
    · simp only [colSumVec_apply, Pi.zero_apply, Pi.one_apply, Int.cast_zero, Int.cast_one]
      exact ⟨Finset.sum_nonneg fun i _ ↦ hW'.nonneg i j, hW'.sum_col_le j⟩

end NoDecidableEq

section WithDecidableEq
variable {μ ν : Type*} [Fintype μ] [Fintype ν] [DecidableEq ν]

/-- With row and column bounds `[0, 1]`, `binaryTransportationMatrices 0 1 0 1` coincides with the
set of partial permutation (subpermutation) matrices `{(f.toMatrix : Matrix μ ν ℝ) | f : μ ≃. ν}`.
-/
theorem binaryTransportationMatrices_zero_one_eq_range_pequiv :
    binaryTransportationMatrices (0 : μ → ℤ) 1 (0 : ν → ℤ) 1 =
      {(f.toMatrix : Matrix μ ν ℝ) | f : μ ≃. ν} := by
  ext A
  rw [mem_binaryTransportationMatrices_iff, transportationPolytope_zero_one_eq_doublySubstochastic,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hW, h01⟩
    classical
    have h01' := isZeroOneValued_iff.mp h01
    have hrow_uniq : ∀ i j₁ j₂, A i j₁ = 1 → A i j₂ = 1 → j₁ = j₂ :=
      fun i j₁ j₂ ↦ eq_of_zero_one_sum_le_one (h01' i) (hW.sum_row_le i)
    have hcol_uniq : ∀ j i₁ i₂, A i₁ j = 1 → A i₂ j = 1 → i₁ = i₂ :=
      fun j i₁ i₂ ↦ eq_of_zero_one_sum_le_one (fun i ↦ h01' i j) (hW.sum_col_le j)
    let toF : μ → Option ν := fun i ↦ if h : ∃ j, A i j = 1 then some h.choose else none
    let invF : ν → Option μ := fun j ↦ if h : ∃ i, A i j = 1 then some h.choose else none
    have htoF_iff : ∀ i j, toF i = some j ↔ A i j = 1 := fun i j ↦ by
      dsimp only [toF]
      split_ifs with h
      · exact ⟨fun hs ↦ Option.some.inj hs ▸ h.choose_spec,
          fun hij ↦ congrArg some (hrow_uniq i h.choose j h.choose_spec hij)⟩
      · exact ⟨False.elim, fun hij ↦ absurd ⟨j, hij⟩ h⟩
    have hinvF_iff : ∀ j i, invF j = some i ↔ A i j = 1 := fun j i ↦ by
      dsimp only [invF]
      split_ifs with h
      · exact ⟨fun hs ↦ Option.some.inj hs ▸ h.choose_spec,
          fun hij ↦ congrArg some (hcol_uniq j h.choose i h.choose_spec hij)⟩
      · exact ⟨False.elim, fun hij ↦ absurd ⟨i, hij⟩ h⟩
    let f : μ ≃. ν :=
      { toFun := toF
        invFun := invF
        inv := fun i j ↦ (hinvF_iff j i).trans (htoF_iff i j).symm }
    refine ⟨f, ?_⟩
    ext i j
    rw [PEquiv.toMatrix_apply]
    have hmem : j ∈ f i ↔ A i j = 1 := htoF_iff i j
    by_cases hij : A i j = 1
    · rw [ite_eq_left (hmem.mpr hij), hij]
    · rw [ite_eq_right (mt hmem.mp hij), (h01' i j).resolve_right hij]
  · rintro ⟨f, rfl⟩
    classical
    refine ⟨(isDoublySubstochastic_iff _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
      isZeroOneValued_iff.mpr fun i j ↦ ?_⟩
    · rw [PEquiv.toMatrix_apply]
      split_ifs <;> norm_num
    · simp_rw [PEquiv.toMatrix_apply]
      rcases hf : f i with - | j₀
      · simp
      · simp [Option.mem_def]
    · have hcol : ∀ i, (f.toMatrix : Matrix μ ν ℝ) i j =
          if i ∈ f.symm j then (1 : ℝ) else 0 := fun i ↦ by
        rw [PEquiv.toMatrix_apply]
        exact if_congr (PEquiv.mem_iff_mem f).symm rfl rfl
      simp_rw [hcol]
      rcases hf : f.symm j with - | i₀
      · simp
      · simp [Option.mem_def]
    · rw [PEquiv.toMatrix_apply]
      split_ifs with h
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- Every rectangular doubly substochastic matrix is a convex combination of partial permutation
matrices (`PEquiv.toMatrix`), and conversely (Mirsky 1959, Čihák 1970). -/
theorem doublySubstochastic_eq_convexHull_pequiv :
    {A : Matrix μ ν ℝ | A.IsDoublySubstochastic} =
      convexHull ℝ {(f.toMatrix : Matrix μ ν ℝ) | f : μ ≃. ν} := by
  rw [← transportationPolytope_zero_one_eq_doublySubstochastic,
    ← binaryTransportationMatrices_zero_one_eq_range_pequiv,
    transportationPolytope_eq_convexHull]

/-- The extreme points of the set of rectangular doubly substochastic matrices are precisely the
partial permutation matrices `{(f.toMatrix : Matrix μ ν ℝ) | f : μ ≃. ν}`. -/
theorem extremePoints_doublySubstochastic :
    {A : Matrix μ ν ℝ | A.IsDoublySubstochastic}.extremePoints ℝ =
      {(f.toMatrix : Matrix μ ν ℝ) | f : μ ≃. ν} := by
  rw [← transportationPolytope_zero_one_eq_doublySubstochastic,
    ← binaryTransportationMatrices_zero_one_eq_range_pequiv,
    extremePoints_transportationPolytope]

end WithDecidableEq

end DoublySubstochasticSpecialization

end Papers.arxiv_2404_16791
