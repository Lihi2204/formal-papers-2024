module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03500.AthTzaPreservation
public import Papers.arxiv_2404_03500.BarycentricFaceUniform
public import Papers.arxiv_2404_03500.EdgewiseFaceUniform

/-!
# Preservation of Athanasiadis–Tzanaki Inequalities under Barycentric and Edgewise Subdivisions

Formalization under standard Lean axioms of Corollary 2.4 (`\label{cor:bary}`, `main.tex` lines
359–363) and Corollary 2.6 (`\label{cor:edge}`, `main.tex` lines 378–382), together with explicit
non-degenerate intended-domain witnesses in dimension `2` (`d = 3`), from Lili Mu and Volkmar
Welker, *Total positivity and two inequalities by Athanasiadis and Tzanaki*
(`arXiv:2404.03500v1`).

## Main declarations

* Barycentric subdivision preservation (`\label{cor:bary}`):
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_barycentricSubdivision_asc`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_barycentricSubdivision_asc`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_barycentricSubdivision`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_barycentricSubdivision`
* Edgewise subdivision preservation (`\label{cor:edge}`):
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_edgewiseSubdivision_asc`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_edgewiseSubdivision_asc`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaOne_edgewiseSubdivision`
  - `Papers.«arxiv-2404.03500».complexSatisfiesAthTzaTwo_edgewiseSubdivision`
* Non-degenerate intended-domain joint satisfiability witnesses (`d = 3`, `r = 2`):
  - `Papers.«arxiv-2404.03500».coneTriangleBoundaryASC`
  - `Papers.«arxiv-2404.03500».exists_dim_two_sphere_barycentric_and_edgewise_athTzaOne`
  - `Papers.«arxiv-2404.03500».exists_dim_two_ball_barycentric_and_edgewise_athTzaTwo`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`):
  - Corollary 2.4 (`\label{cor:bary}`, lines 359–363) ->
    `complexSatisfiesAthTzaOne_barycentricSubdivision_asc`,
    `complexSatisfiesAthTzaTwo_barycentricSubdivision_asc`,
    `complexSatisfiesAthTzaOne_barycentricSubdivision`,
    `complexSatisfiesAthTzaTwo_barycentricSubdivision`
  - Corollary 2.6 (`\label{cor:edge}`, lines 378–382) ->
    `complexSatisfiesAthTzaOne_edgewiseSubdivision_asc`,
    `complexSatisfiesAthTzaTwo_edgewiseSubdivision_asc`,
    `complexSatisfiesAthTzaOne_edgewiseSubdivision`,
    `complexSatisfiesAthTzaTwo_edgewiseSubdivision`

-/

public section

open scoped Matrix BigOperators

universe u

namespace Papers.arxiv_2404_03500

/-! ### 1. Barycentric subdivision preservation (`\label{cor:bary}`) -/

section BarycentricCorollaries

/-- Geometric face-uniform subdivision deduction of the first part of `\label{cor:bary}` on finite
abstract simplicial complexes via `\label{pro:preserve}` and `\label{tp}`. -/
theorem complexSatisfiesAthTzaOne_barycentricSubdivision_asc {d : ℕ} {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h1 : ComplexSatisfiesAthTzaOne K.toPreAbstractSimplicialComplex d) :
    ComplexSatisfiesAthTzaOne
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex d :=
  complexSatisfiesAthTzaOne_of_subdivision (barycentricFaceUniformTriangulation d)
    (isTotallyNonnegOfOrder_two_hMatrix_barycentric d)
    (isFaceUniformSubdivisionOf_barycentricSubdivision K hK hd) h1

/-- Geometric face-uniform subdivision deduction of the second part of `\label{cor:bary}` on finite
abstract simplicial complexes via `\label{pro:preserve}` and `\label{tp}`. -/
theorem complexSatisfiesAthTzaTwo_barycentricSubdivision_asc {d : ℕ} {ι : Type u}
    {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h2 : ComplexSatisfiesAthTzaTwo K.toPreAbstractSimplicialComplex d) :
    ComplexSatisfiesAthTzaTwo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex d :=
  complexSatisfiesAthTzaTwo_of_subdivision (barycentricFaceUniformTriangulation d)
    (isTotallyNonnegOfOrder_two_hMatrix_barycentric d)
    (isFaceUniformSubdivisionOf_barycentricSubdivision K hK hd) h2

private lemma hVec_barycentricSubdivision_pre {d : ℕ} {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    hVec (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex d =
      hMatrix (barycentricFaceUniformTriangulation d) *ᵥ hVec K d := by
  have heq := barycentricSubdivision_hVector_eq_mulVec_real (d + 1) hK
    (fun σ hσ ↦ by simpa using hd σ hσ)
  simp only [Nat.add_sub_cancel] at heq
  rw [hMatrix_barycentricFaceUniformTriangulation, hVec_def, hVec_def]
  exact heq

/-- General precomplex form of the first part of `\label{cor:bary}`: barycentric subdivision
preserves `ComplexSatisfiesAthTzaOne` for every finite simplicial precomplex of face cardinality
at most `d`. -/
theorem complexSatisfiesAthTzaOne_barycentricSubdivision {d : ℕ} {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h1 : ComplexSatisfiesAthTzaOne K d) :
    ComplexSatisfiesAthTzaOne
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex d := by
  rw [complexSatisfiesAthTzaOne_def] at h1 ⊢
  rw [hVec_barycentricSubdivision_pre hK hd]
  exact h1.mulVec_hMatrix (isTotallyNonnegOfOrder_two_hMatrix_barycentric d)

/-- General precomplex form of the second part of `\label{cor:bary}`: barycentric subdivision
preserves `ComplexSatisfiesAthTzaTwo` for every finite simplicial precomplex of face cardinality
at most `d`. -/
theorem complexSatisfiesAthTzaTwo_barycentricSubdivision {d : ℕ} {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h2 : ComplexSatisfiesAthTzaTwo K d) :
    ComplexSatisfiesAthTzaTwo
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K).toPreAbstractSimplicialComplex d := by
  rw [complexSatisfiesAthTzaTwo_iff_satisfiesAthTzaTwo] at h2 ⊢
  rw [hVec_barycentricSubdivision_pre hK hd]
  exact h2.mulVec_hMatrix (isTotallyNonnegOfOrder_two_hMatrix_barycentric d)

end BarycentricCorollaries

/-! ### 2. Edgewise subdivision preservation (`\label{cor:edge}`) -/

section EdgewiseCorollaries

/-- Geometric face-uniform subdivision deduction of the first part of `\label{cor:edge}` on finite
ordered abstract simplicial complexes (`1 ≤ r`) via `\label{pro:preserve}` and `\label{thm:edge}`.
-/
theorem complexSatisfiesAthTzaOne_edgewiseSubdivision_asc {r d : ℕ} {ι : Type u} [LinearOrder ι]
    (hr : 1 ≤ r) {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h1 : ComplexSatisfiesAthTzaOne K.toPreAbstractSimplicialComplex d) :
    ComplexSatisfiesAthTzaOne (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex d :=
  complexSatisfiesAthTzaOne_of_subdivision (edgewiseFaceUniformTriangulation r d hr)
    (isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation hr d)
    (isFaceUniformSubdivisionOf_edgewiseSubdivision hr hK hd) h1

/-- Geometric face-uniform subdivision deduction of the second part of `\label{cor:edge}` on finite
ordered abstract simplicial complexes (`1 ≤ r`) via `\label{pro:preserve}` and `\label{thm:edge}`.
-/
theorem complexSatisfiesAthTzaTwo_edgewiseSubdivision_asc {r d : ℕ} {ι : Type u} [LinearOrder ι]
    (hr : 1 ≤ r) {K : AbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d)
    (h2 : ComplexSatisfiesAthTzaTwo K.toPreAbstractSimplicialComplex d) :
    ComplexSatisfiesAthTzaTwo (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex d :=
  complexSatisfiesAthTzaTwo_of_subdivision (edgewiseFaceUniformTriangulation r d hr)
    (isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation hr d)
    (isFaceUniformSubdivisionOf_edgewiseSubdivision hr hK hd) h2

private lemma hVec_edgewiseSubdivision_pre {r d : ℕ} {ι : Type*} [LinearOrder ι] (hr : 1 ≤ r)
    {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite) (hd : ∀ σ ∈ K, σ.card ≤ d) :
    hVec (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex d =
      hMatrix (edgewiseFaceUniformTriangulation r d hr) *ᵥ hVec K d := by
  rw [hMatrix_edgewiseFaceUniformTriangulation hr d, hVec_def, hVec_def]
  exact edgewiseSubdivision_hVector_eq_mulVec_real hr hK hd

/-- General precomplex form of the first part of `\label{cor:edge}`: for every `1 ≤ r`, the `r`-th
edgewise subdivision preserves `ComplexSatisfiesAthTzaOne` on every finite ordered simplicial
precomplex of face cardinality at most `d`. -/
theorem complexSatisfiesAthTzaOne_edgewiseSubdivision {r d : ℕ} {ι : Type*} [LinearOrder ι]
    (hr : 1 ≤ r) {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) (h1 : ComplexSatisfiesAthTzaOne K d) :
    ComplexSatisfiesAthTzaOne (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex d := by
  rw [complexSatisfiesAthTzaOne_def] at h1 ⊢
  rw [hVec_edgewiseSubdivision_pre hr hK hd]
  exact h1.mulVec_hMatrix (isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation hr d)

/-- General precomplex form of the second part of `\label{cor:edge}`: for every `1 ≤ r`, the `r`-th
edgewise subdivision preserves `ComplexSatisfiesAthTzaTwo` on every finite ordered simplicial
precomplex of face cardinality at most `d`. -/
theorem complexSatisfiesAthTzaTwo_edgewiseSubdivision {r d : ℕ} {ι : Type*} [LinearOrder ι]
    (hr : 1 ≤ r) {K : PreAbstractSimplicialComplex ι} (hK : K.faces.Finite)
    (hd : ∀ σ ∈ K, σ.card ≤ d) (h2 : ComplexSatisfiesAthTzaTwo K d) :
    ComplexSatisfiesAthTzaTwo (K.edgewiseSubdivision r).toPreAbstractSimplicialComplex d := by
  rw [complexSatisfiesAthTzaTwo_iff_satisfiesAthTzaTwo] at h2 ⊢
  rw [hVec_edgewiseSubdivision_pre hr hK hd]
  exact h2.mulVec_hMatrix (isTotallyNonnegOfOrder_two_hMatrix_edgewiseFaceUniformTriangulation hr d)

end EdgewiseCorollaries

/-! ### 3. Non-degenerate intended-domain joint satisfiability witnesses (`d = 3`, `r = 2`) -/

section NonVacuityWitnesses

/-- Concrete `2`-dimensional simplicial ball on `Fin 4` given by the cone from vertex `3` over the
boundary of the triangle `{0, 1, 2}` (whose facets are `{0, 1, 3}`, `{0, 2, 3}`, `{1, 2, 3}`, with
`f`-vector `(1, 4, 6, 3)` and `h`-vector `(1, 1, 1, 0)`). -/
def coneTriangleBoundaryASC : AbstractSimplicialComplex (Fin 4) where
  faces := {σ : Finset (Fin 4) | σ.Nonempty ∧ ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ σ}
  isRelLowerSet_faces := fun _ hσ ↦
    ⟨hσ.1, fun _ hsub hne ↦ ⟨hne, fun h012 ↦ hσ.2 (h012.trans hsub)⟩⟩
  singleton_mem := fun v ↦
    ⟨Finset.singleton_nonempty v, fun hsub ↦ by
      have h0 : (0 : Fin 4) = v := Finset.mem_singleton.mp (hsub (by decide))
      have h1 : (1 : Fin 4) = v := Finset.mem_singleton.mp (hsub (by decide))
      exact absurd (h0.trans h1.symm) (by decide)⟩

/-- Concrete `2`-dimensional simplicial sphere witness (`∂Δ^3` on `Fin 4`, `d = 3`) jointly
inhabiting the hypotheses of Proposition 2.2(i), Corollary 2.4(i), and Corollary 2.6(i) (`r = 2`):
`∂Δ^3` is finite, has maximal face cardinality `3`, and satisfies `ComplexSatisfiesAthTzaOne _ 3`,
as do its barycentric subdivision and its `2`nd edgewise subdivision. -/
theorem exists_dim_two_sphere_barycentric_and_edgewise_athTzaOne :
    let K := PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 4))
    K.faces.Finite ∧ (∃ σ ∈ K, σ.card = 3) ∧ (∀ σ ∈ K, σ.card ≤ 3) ∧
      ComplexSatisfiesAthTzaOne K 3 ∧
      ComplexSatisfiesAthTzaOne
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K).toPreAbstractSimplicialComplex 3 ∧
      ComplexSatisfiesAthTzaOne (K.edgewiseSubdivision 2).toPreAbstractSimplicialComplex 3 := by
  let V : Finset (Fin 4) := Finset.univ
  let K := PreAbstractSimplicialComplex.simplexBoundary V
  have hK_fin : K.faces.Finite := PreAbstractSimplicialComplex.finite_faces_simplexBoundary V
  have hK_dim : ∀ σ ∈ K, σ.card ≤ 3 := fun σ hσ ↦ by
    have hlt := Finset.card_lt_card (PreAbstractSimplicialComplex.mem_simplexBoundary.mp hσ).2
    simpa [V] using Nat.le_of_lt_succ hlt
  have hK_top : ∃ σ ∈ K, σ.card = 3 := by
    refine ⟨V.erase 0, PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨?_, ?_⟩, ?_⟩
    · exact ⟨1, Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ 1⟩⟩
    · exact Finset.erase_ssubset (Finset.mem_univ 0)
    · simp [V]
  have hK_at1 : ComplexSatisfiesAthTzaOne K 3 :=
    complexSatisfiesAthTzaOne_simplexBoundary (by simp [V])
  exact ⟨hK_fin, hK_top, hK_dim, hK_at1,
    complexSatisfiesAthTzaOne_barycentricSubdivision hK_fin hK_dim hK_at1,
    complexSatisfiesAthTzaOne_edgewiseSubdivision (by decide) hK_fin hK_dim hK_at1⟩

/-- Concrete `2`-dimensional simplicial ball witness (`coneTriangleBoundaryASC` on `Fin 4`, `d = 3`)
jointly inhabiting the hypotheses of Proposition 2.2(ii), Corollary 2.4(ii), and Corollary 2.6(ii)
(`r = 2`): `coneTriangleBoundaryASC` is finite, has maximal face cardinality `3`, and satisfies
`ComplexSatisfiesAthTzaTwo _ 3`, as do its barycentric subdivision and its `2`nd edgewise
subdivision. -/
theorem exists_dim_two_ball_barycentric_and_edgewise_athTzaTwo :
    let K := coneTriangleBoundaryASC
    K.faces.Finite ∧ (∃ σ ∈ K, σ.card = 3) ∧ (∀ σ ∈ K, σ.card ≤ 3) ∧
      ComplexSatisfiesAthTzaTwo K.toPreAbstractSimplicialComplex 3 ∧
      ComplexSatisfiesAthTzaTwo
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex 3 ∧
      ComplexSatisfiesAthTzaTwo (K.edgewiseSubdivision 2).toPreAbstractSimplicialComplex 3 := by
  let K := coneTriangleBoundaryASC
  have hK_fin : K.faces.Finite := Set.toFinite _
  have hK_dim : ∀ σ ∈ K, σ.card ≤ 3 := fun σ hσ ↦ by
    have hle := Finset.card_le_univ σ
    have h4 : Fintype.card (Fin 4) = 4 := by decide
    by_contra! hgt
    have hσ_univ : σ = Finset.univ := Finset.eq_univ_of_card σ (by omega)
    exact hσ.2 (hσ_univ ▸ Finset.subset_univ _)
  have hK_top : ∃ σ ∈ K, σ.card = 3 := by
    refine ⟨({0, 1, 3} : Finset (Fin 4)), ⟨⟨0, by decide⟩, by decide⟩, by decide⟩
  have hfc : ∀ k : ℕ, K.faceCount k =
      ((Finset.univ : Finset (Finset (Fin 4))).filter fun σ ↦
        (σ.Nonempty ∧ ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ σ) ∧ σ.card = k + 1).card := by
    intro k
    rw [AbstractSimplicialComplex.faceCount_def, PreAbstractSimplicialComplex.faceCount_def]
    have hset : {σ : Finset (Fin 4) | σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = k + 1} =
        (((Finset.univ : Finset (Finset (Fin 4))).filter fun σ ↦
          (σ.Nonempty ∧ ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ σ) ∧ σ.card = k + 1) :
          Set (Finset (Fin 4))) := by
      ext σ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
      exact Iff.rfl
    rw [hset, Set.ncard_coe_finset]
  have hfc0 : K.faceCount 0 = 4 := by rw [hfc 0]; decide
  have hfc1 : K.faceCount 1 = 6 := by rw [hfc 1]; decide
  have hfc2 : K.faceCount 2 = 3 := by rw [hfc 2]; decide
  have hhVec : ∀ i : Fin 4,
      hVec K.toPreAbstractSimplicialComplex 3 i = if i.val < 3 then 1 else 0 := by
    intro i
    rw [hVec_apply, PreAbstractSimplicialComplex.hNumber_eq_sum (Nat.lt_succ_iff.mp i.isLt)]
    fin_cases i
    · simp
    · simp [Finset.sum_range_succ, hfc0]
    · simp [Finset.sum_range_succ, hfc0, hfc1]
    · simp [Finset.sum_range_succ, hfc0, hfc1, hfc2]
  have hK_at2 : ComplexSatisfiesAthTzaTwo K.toPreAbstractSimplicialComplex 3 := by
    rw [complexSatisfiesAthTzaTwo_def]
    refine ⟨fun i _ hid ↦ by rw [hhVec i, ite_eq_left hid]; norm_num,
      by rw [hhVec (Fin.last 3)]; simp,
      fun i j hi0 hij hjd ↦ ?_⟩
    rw [hhVec j, hhVec j.rev, hhVec i, hhVec i.rev]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.rev]
  exact ⟨hK_fin, hK_top, hK_dim, hK_at2,
    complexSatisfiesAthTzaTwo_barycentricSubdivision_asc hK_fin hK_dim hK_at2,
    complexSatisfiesAthTzaTwo_edgewiseSubdivision_asc (by decide) hK_fin hK_dim hK_at2⟩

end NonVacuityWitnesses

end Papers.arxiv_2404_03500
