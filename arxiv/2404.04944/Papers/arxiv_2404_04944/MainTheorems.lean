module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.TriangularGenerators
public import Papers.arxiv_2404_04944.Counterexamples
public import Papers.arxiv_2404_04944.Invariance
public import Papers.arxiv_2404_04944.SectionEmbedding
public import Papers.arxiv_2404_04944.TupleSectionGenerators

/-!
# Main Theorems: Free Generators of $U$-Invariant Fields (`arXiv:2404.04944`)

This module formalizes Definition 2.4 (`definition_2_4_IsTriangularTransform`) and its invariance
remark (`remark_2_4_triangularTransform_isFreeGeneratingFamily`), defines the single-matrix and
matrix-tuple generating families inside the $U$-invariant field `uInvariantField K m n`, proves the
sharp repairs of Theorems 2.3 and 3.1 of A. N. Panov,
*"Fields of $U$-invariants of matrix tuples"* (over arbitrary infinite fields via the section
isomorphism `piInvariantField`, and over arbitrary fields when `m = 0` or `n ≤ 1`), deduces
pure transcendence, and gives concrete non-degenerate witnesses over `ℚ`. All proofs use only
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_04944

open PaperLib

/-! ### Definition 2.4 and Remark (`main.tex:288-294`) -/

/-- A family `ξ : ι → F` freely generates a field extension `F / K` if it is algebraically
independent over `K` and generates `F` as an intermediate field over `K`. -/
abbrev IsFreeGeneratingFamily (K : Type*) {F ι : Type*}
    [Field K] [Field F] [Algebra K F] (ξ : ι → F) : Prop :=
  Algebra.IsFreeGeneratingFamily K ξ

/-- Definition 2.4 (`main.tex:288-292`): `η` is obtained from `ξ` by a triangular transformation
relative to a linear order on `ι` if each `η a` equals `φ * ξ a + ψ` with `φ ≠ 0` and
`φ, ψ` in the intermediate field generated over `K` by `{ξ b | b < a}`. -/
abbrev definition_2_4_IsTriangularTransform (K : Type*) {F ι : Type*}
    [Field K] [Field F] [Algebra K F] [LinearOrder ι] (ξ η : ι → F) : Prop :=
  Algebra.IsTriangularTransform K ξ η

/-- Remark (`main.tex:294`): along any well-founded linear order (in particular, any finite linear
order), a triangular transformation of a free generating family is again a free generating
family. -/
theorem remark_2_4_triangularTransform_isFreeGeneratingFamily
    {K F ι : Type*} [Field K] [Field F] [Algebra K F] [LinearOrder ι] [WellFoundedLT ι]
    {ξ η : ι → F} (htri : definition_2_4_IsTriangularTransform K ξ η)
    (hξ : IsFreeGeneratingFamily K ξ) :
    IsFreeGeneratingFamily K η :=
  Algebra.IsTriangularTransform.isFreeGeneratingFamily htri hξ

/-! ### Named Generator Families in `uInvariantField` -/

/-- The single-matrix generating family `{P_{ik}(X) : i' < k} ⊔ {D_k(X) : 1 ≤ k ≤ n}` viewed
inside the `U`-invariant field `K(Mat(n))^U`. -/
noncomputable def singleGeneratorsInField (K : Type*) [Field K] (n : ℕ) :
    SingleGenIdx n → uInvariantField K 1 n :=
  fun idx ↦ ⟨singleGenerators K n idx, singleGenerators_mem_uInvariantField K n idx⟩

/-- Underlying rational function of `singleGeneratorsInField K n idx` in `K(Mat(n))`. -/
@[simp]
lemma singleGeneratorsInField_val (K : Type*) [Field K] (n : ℕ) (idx : SingleGenIdx n) :
    (singleGeneratorsInField K n idx : MatRat K 1 n) = singleGenerators K n idx := by
  unfold singleGeneratorsInField
  rfl

/-- The matrix-tuple generating family `B` viewed inside the `U`-invariant field
`K(Mat(n)^⊕m)^U`. -/
noncomputable def tupleGeneratorsInField (K : Type*) [Field K] (m n : ℕ) :
    TupleGenIdx m n → uInvariantField K m n :=
  fun idx ↦ ⟨tupleGenerators K m n idx, tupleGenerators_mem_uInvariantField K m n idx⟩

/-- Underlying rational function of `tupleGeneratorsInField K m n idx` in `K(Mat(n)^⊕m)`. -/
@[simp]
lemma tupleGeneratorsInField_val (K : Type*) [Field K] (m n : ℕ) (idx : TupleGenIdx m n) :
    (tupleGeneratorsInField K m n idx : MatRat K m n) = tupleGenerators K m n idx := by
  unfold tupleGeneratorsInField
  rfl

/-! ### Theorem 2.3 and Theorem 3.1 over Infinite Fields -/

private lemma piInvariantField_comp_singleGeneratorsInField
    (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    piInvariantField K 1 n ∘ singleGeneratorsInField K n = piSingleGenerators K n := by
  ext idx
  rcases idx with p | k
  · have hsub : singleGeneratorsInField K n (Sum.inl p) =
        ⟨toMatRat K 1 n (invPolyP₁ (genericMatrix K 1 n 0) p.1.1 p.1.2),
          toMatRat_mem_uInvariantField K 1 n
            (invPolyP₁_mem_uInvariantSubalgebra K 1 n 0 p.1.1 p.1.2)⟩ :=
      Subtype.ext (singleGenerators_inl K n p)
    simp only [Function.comp_apply, hsub, piInvariantField_toMatRat, piSingleGenerators_inl]
  · have hsub : singleGeneratorsInField K n (Sum.inr k) =
        ⟨toMatRat K 1 n (cornerMinor (genericMatrix K 1 n 0) k),
          toMatRat_mem_uInvariantField K 1 n
            (cornerMinor_mem_uInvariantSubalgebra K 1 n 0 k)⟩ :=
      Subtype.ext (singleGenerators_inr K n k)
    simp only [Function.comp_apply, hsub, piInvariantField_toMatRat, piSingleGenerators_inr]

private lemma piInvariantField_comp_tupleGeneratorsInField
    (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    piInvariantField K m n ∘ tupleGeneratorsInField K m n = piTupleGenerators K m n := by
  ext idx
  rcases idx with ⟨l, p⟩ | (⟨l, p⟩ | ⟨l, k⟩)
  · have hsub : tupleGeneratorsInField K m n (Sum.inl (l, p)) =
        ⟨toMatRat K m n
            (invPolyP (genericMatrix K m n ⟨0, by omega⟩) (genericMatrix K m n l.1) p.1.1 p.1.2),
          toMatRat_mem_uInvariantField K m n
            (invPolyP_mem_uInvariantSubalgebra K m n ⟨0, by omega⟩ l.1 p.1.1 p.1.2)⟩ :=
      Subtype.ext (tupleGenerators_inl K m n l p)
    simp only [Function.comp_apply, hsub, piInvariantField_toMatRat, piTupleGenerators_inl]
  · have hsub : tupleGeneratorsInField K m n (Sum.inr (Sum.inl (l, p))) =
        ⟨toMatRat K m n (invPolyP₁ (genericMatrix K m n l) p.1.1 p.1.2),
          toMatRat_mem_uInvariantField K m n
            (invPolyP₁_mem_uInvariantSubalgebra K m n l p.1.1 p.1.2)⟩ :=
      Subtype.ext (tupleGenerators_inr_inl K m n l p)
    simp only [Function.comp_apply, hsub, piInvariantField_toMatRat, piTupleGenerators_inr_inl]
  · have hsub : tupleGeneratorsInField K m n (Sum.inr (Sum.inr (l, k))) =
        ⟨toMatRat K m n (cornerMinor (genericMatrix K m n l) k),
          toMatRat_mem_uInvariantField K m n
            (cornerMinor_mem_uInvariantSubalgebra K m n l k)⟩ :=
      Subtype.ext (tupleGenerators_inr_inr K m n l k)
    simp only [Function.comp_apply, hsub, piInvariantField_toMatRat, piTupleGenerators_inr_inr]

/-- Theorem 2.3 (`\label{ThUone}`, `main.tex:239`, sharp repair over infinite fields): the family
`{P_{ik}(X) : i' < k} ⊔ {D_k(X) : 1 ≤ k ≤ n}` freely generates `K(Mat(n))^U` over `K`. -/
theorem theorem_2_3 (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (singleGeneratorsInField K n) := by
  refine Algebra.IsFreeGeneratingFamily.of_algHom_injective
    (piInvariantField K 1 n) (piInvariantField_injective K 1 n) ?_
  rw [piInvariantField_comp_singleGeneratorsInField]
  exact piSingleGenerators_isFreeGeneratingFamily K n

/-- Theorem 3.1 (`\label{ThU}`, `main.tex:304`, sharp repair over infinite fields): the family `B`
freely generates `K(Mat(n)^⊕m)^U` over `K`. -/
theorem theorem_3_1 (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (tupleGeneratorsInField K m n) := by
  refine Algebra.IsFreeGeneratingFamily.of_algHom_injective
    (piInvariantField K m n) (piInvariantField_injective K m n) ?_
  rw [piInvariantField_comp_tupleGeneratorsInField]
  exact piTupleGenerators_isFreeGeneratingFamily K m n

/-- Surjectivity of `π : K(Mat(n)^⊕m)^U → K(S_H)` over any infinite field `K`: together with
`piInvariantField_injective`, this shows `π` is an isomorphism `K(H)^U ≃ₐ[K] K(S_H)`. -/
theorem piInvariantField_surjective (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    Function.Surjective (piInvariantField K m n) := by
  have hle : IntermediateField.adjoin K (Set.range (piTupleGenerators K m n)) ≤
      (piInvariantField K m n).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨idx, rfl⟩
    refine ⟨tupleGeneratorsInField K m n idx, ?_⟩
    exact congrFun (piInvariantField_comp_tupleGeneratorsInField K m n) idx
  have htop : IntermediateField.adjoin K (Set.range (piTupleGenerators K m n)) = ⊤ :=
    ((Algebra.isFreeGeneratingFamily_iff K).mp
      (piTupleGenerators_isFreeGeneratingFamily K m n)).2
  rw [htop, top_le_iff] at hle
  exact AlgHom.fieldRange_eq_top.mp hle

/-- Surjectivity of `π : K(Mat(n))^U → K(S)` for a single matrix (`main.tex:282-283`). -/
theorem piInvariantField_single_surjective (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    Function.Surjective (piInvariantField K 1 n) :=
  piInvariantField_surjective K 1 n

/-- Corollary of Theorem 2.3 (`main.tex:239`): `K(Mat(n))^U / K` is purely transcendental over
any infinite field `K`. -/
theorem theorem_2_3_isPurelyTranscendental (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    Algebra.IsPurelyTranscendental K (uInvariantField K 1 n) :=
  (theorem_2_3 K n).isPurelyTranscendental

/-- Corollary of Theorem 3.1 (`main.tex:304`): `K(Mat(n)^⊕m)^U / K` is purely transcendental over
any infinite field `K`. -/
theorem theorem_3_1_isPurelyTranscendental (K : Type*) [Field K] [Infinite K] (m n : ℕ) :
    Algebra.IsPurelyTranscendental K (uInvariantField K m n) :=
  (theorem_3_1 K m n).isPurelyTranscendental

/-! ### Arbitrary-Field Boundary Cases (`m = 0` or `n ≤ 1`) -/

private lemma tupleSection_pred_of_eq_zero_or_le_one {m n : ℕ} (h : m = 0 ∨ n ≤ 1)
    (p : Fin m × Fin n × Fin n) : p.1.val = 0 → Fin.rev p.2.1 ≤ p.2.2 := by
  intro _
  rcases h with rfl | hn
  · exact Fin.elim0 p.1
  · have hi : p.2.1.val = 0 := by have := p.2.1.isLt; omega
    have hj : p.2.2.val = 0 := by have := p.2.2.isLt; omega
    change (Fin.rev p.2.1).val ≤ p.2.2.val
    rw [Fin.val_rev]
    omega

private noncomputable def sectionToMatPolyAlgHom (K : Type*) [Field K] (m n : ℕ) :
    TupleSectionPoly K m n →ₐ[K] MatPoly K m n :=
  MvPolynomial.aeval fun idx : TupleSectionIdx m n ↦ MvPolynomial.X idx.1

private lemma piSectionAlgHom_injective_of_eq_zero_or_le_one (K : Type*) [Field K] {m n : ℕ}
    (h : m = 0 ∨ n ≤ 1) :
    Function.Injective (piSectionAlgHom K m n) := by
  have hcomp : (sectionToMatPolyAlgHom K m n).comp (piSectionAlgHom K m n) =
      AlgHom.id K (MatPoly K m n) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨l, i, j⟩
    rw [AlgHom.comp_apply, piSectionAlgHom_X]
    split_ifs with hpred
    · simp [sectionToMatPolyAlgHom]
    · exact absurd (tupleSection_pred_of_eq_zero_or_le_one h (l, i, j)) hpred
  exact Function.LeftInverse.injective (g := sectionToMatPolyAlgHom K m n)
    (DFunLike.congr_fun hcomp)

private noncomputable def piSectionToRatHom (K : Type*) [Field K] (m n : ℕ) :
    MatPoly K m n →ₐ[K] TupleSectionRat K m n :=
  (toTupleSectionRat K m n).comp (piSectionAlgHom K m n)

private lemma piSectionToRatHom_injective (K : Type*) [Field K] {m n : ℕ} (h : m = 0 ∨ n ≤ 1) :
    Function.Injective (piSectionToRatHom K m n).toRingHom :=
  (toTupleSectionRat_injective K m n).comp (piSectionAlgHom_injective_of_eq_zero_or_le_one K h)

private noncomputable def piMatRatAlgHom (K : Type*) [Field K] {m n : ℕ} (h : m = 0 ∨ n ≤ 1) :
    MatRat K m n →ₐ[K] TupleSectionRat K m n where
  toRingHom := IsFractionRing.lift (piSectionToRatHom_injective K h)
  commutes' c := by
    change IsFractionRing.lift (piSectionToRatHom_injective K h)
      (algebraMap K (MatRat K m n) c) = _
    rw [IsScalarTower.algebraMap_apply K (MatPoly K m n) (MatRat K m n) c,
      IsFractionRing.lift_algebraMap]
    exact (piSectionToRatHom K m n).commutes c

private lemma piMatRatAlgHom_toMatRat (K : Type*) [Field K] {m n : ℕ} (h : m = 0 ∨ n ≤ 1)
    (p : MatPoly K m n) :
    piMatRatAlgHom K h (toMatRat K m n p) =
      toTupleSectionRat K m n (piSectionAlgHom K m n p) := by
  rw [toMatRat_def]
  change IsFractionRing.lift (piSectionToRatHom_injective K h)
    (algebraMap (MatPoly K m n) (MatRat K m n) p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Theorem 2.3 (`\label{ThUone}`, `main.tex:239`) for `n ≤ 1` over an arbitrary field `K`. -/
theorem theorem_2_3_of_le_one (K : Type*) [Field K] {n : ℕ} (hn : n ≤ 1) :
    Algebra.IsFreeGeneratingFamily K (singleGeneratorsInField K n) := by
  let φ : uInvariantField K 1 n →ₐ[K] TupleSectionRat K 1 n :=
    (piMatRatAlgHom K (Or.inr hn)).comp (uInvariantField K 1 n).val
  refine Algebra.IsFreeGeneratingFamily.of_algHom_injective φ φ.toRingHom.injective ?_
  have hcomp : φ ∘ singleGeneratorsInField K n = piSingleGenerators K n := by
    ext idx
    rcases idx with p | k
    · simp only [Function.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val,
        singleGeneratorsInField_val, singleGenerators_inl, piSingleGenerators_inl, φ]
      exact piMatRatAlgHom_toMatRat K (Or.inr hn) _
    · simp only [Function.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val,
        singleGeneratorsInField_val, singleGenerators_inr, piSingleGenerators_inr, φ]
      exact piMatRatAlgHom_toMatRat K (Or.inr hn) _
  rw [hcomp]
  exact piSingleGenerators_isFreeGeneratingFamily K n

/-- Theorem 3.1 (`\label{ThU}`, `main.tex:304`) for `m = 0 ∨ n ≤ 1` over an arbitrary field `K`. -/
theorem theorem_3_1_of_eq_zero_or_le_one (K : Type*) [Field K] {m n : ℕ} (h : m = 0 ∨ n ≤ 1) :
    Algebra.IsFreeGeneratingFamily K (tupleGeneratorsInField K m n) := by
  let φ : uInvariantField K m n →ₐ[K] TupleSectionRat K m n :=
    (piMatRatAlgHom K h).comp (uInvariantField K m n).val
  refine Algebra.IsFreeGeneratingFamily.of_algHom_injective φ φ.toRingHom.injective ?_
  have hcomp : φ ∘ tupleGeneratorsInField K m n = piTupleGenerators K m n := by
    ext idx
    rcases idx with ⟨l, p⟩ | (⟨l, p⟩ | ⟨l, k⟩)
    · simp only [Function.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val,
        tupleGeneratorsInField_val, tupleGenerators_inl, piTupleGenerators_inl, φ]
      exact piMatRatAlgHom_toMatRat K h _
    · simp only [Function.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val,
        tupleGeneratorsInField_val, tupleGenerators_inr_inl, piTupleGenerators_inr_inl, φ]
      exact piMatRatAlgHom_toMatRat K h _
    · simp only [Function.comp_apply, AlgHom.comp_apply, IntermediateField.coe_val,
        tupleGeneratorsInField_val, tupleGenerators_inr_inr, piTupleGenerators_inr_inr, φ]
      exact piMatRatAlgHom_toMatRat K h _
  rw [hcomp]
  exact piTupleGenerators_isFreeGeneratingFamily K m n

/-- Exact sharp characterization of Theorem 2.3 (`\label{ThUone}`, `main.tex:239`): the
single-matrix generating family `{P_{ik}(X) : i' < k} ⊔ {D_k(X) : 1 ≤ k ≤ n}` freely generates
`K(Mat(n))^U` over `K` if and only if `n ≤ 1` or `K` is infinite. -/
theorem theorem_2_3_iff (K : Type*) [Field K] (n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (singleGeneratorsInField K n) ↔ n ≤ 1 ∨ Infinite K := by
  constructor
  · intro hfree
    rcases finite_or_infinite K with hfin | hinf
    · left
      by_contra hlt
      have hn : 2 ≤ n := by omega
      exact theorem_2_3_not_isFreeGeneratingFamily_of_finite K hn hfree
    · exact Or.inr hinf
  · rintro (hn | hinf)
    · exact theorem_2_3_of_le_one K hn
    · exact @theorem_2_3 K _ hinf n

/-- Exact sharp characterization of Theorem 3.1 (`\label{ThU}`, `main.tex:304`): the matrix-tuple
generating family `B` freely generates `K(Mat(n)^⊕m)^U` over `K` if and only if `m = 0`, `n ≤ 1`,
or `K` is infinite. -/
theorem theorem_3_1_iff (K : Type*) [Field K] (m n : ℕ) :
    Algebra.IsFreeGeneratingFamily K (tupleGeneratorsInField K m n) ↔
      m = 0 ∨ n ≤ 1 ∨ Infinite K := by
  constructor
  · intro hfree
    rcases finite_or_infinite K with hfin | hinf
    · by_cases hm : m = 0
      · exact Or.inl hm
      · right
        left
        by_contra hlt
        have hm1 : 1 ≤ m := by omega
        have hn2 : 2 ≤ n := by omega
        exact theorem_3_1_not_isFreeGeneratingFamily_of_finite K hm1 hn2 hfree
    · exact Or.inr (Or.inr hinf)
  · rintro (hm | hn | hinf)
    · exact theorem_3_1_of_eq_zero_or_le_one K (Or.inl hm)
    · exact theorem_3_1_of_eq_zero_or_le_one K (Or.inr hn)
    · exact @theorem_3_1 K _ hinf m n

/-! ### Non-Degenerate Joint-Hypothesis Witnesses over `ℚ` -/

/-- Unconditional non-degenerate witness for Theorem 2.3 over `ℚ` with `n = 3`: the `6 = 3·4/2`
generators freely generate `ℚ(Mat(3))^U` over `ℚ`. -/
theorem nonvacuity_theorem_2_3_rat_three :
    Algebra.IsFreeGeneratingFamily ℚ (singleGeneratorsInField ℚ 3) ∧
      Fintype.card (SingleGenIdx 3) = 6 := by
  refine ⟨?_, by decide⟩
  convert theorem_2_3 ℚ 3
  exact Subsingleton.elim _ _

/-- Unconditional non-degenerate witness for Theorem 3.1 over `ℚ` with `m = 2, n = 3`: the
`15 = 3·4/2 + (2 - 1)·3²` generators freely generate `ℚ(Mat(3)^⊕2)^U` over `ℚ`. -/
theorem nonvacuity_theorem_3_1_rat_two_three :
    Algebra.IsFreeGeneratingFamily ℚ (tupleGeneratorsInField ℚ 2 3) ∧
      Fintype.card (TupleGenIdx 2 3) = 15 := by
  refine ⟨?_, by decide⟩
  convert theorem_3_1 ℚ 2 3
  exact Subsingleton.elim _ _

end Papers.arxiv_2404_04944
