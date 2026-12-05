module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Kumbhakar, "New and General Type
   Meromorphic $1$-forms on Curves", arXiv:2408.00302, https://arxiv.org/abs/2408.00302, DOI:
   https://doi.org/10.1080/00927872.2025.2569453. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00302.Defs
public import Papers.arxiv_2408_00302.RatFuncBridge
public import Papers.arxiv_2408_00302.Pullback
public import Papers.arxiv_2408_00302.RatFuncForms

import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero

/-!
# Algorithm Soundness and Laurent Polynomial Applicability

Formalizes `NGADE.tex` Section 5.1 (`arXiv:2408.00302`, lines 595–635) under standard Lean axioms
(Examples 5.1–5.3, declared as `example_5_2`–`example_5_4`, and the single higher-pole
counterexample live in `ApplicationsExamples`):

1. **Algorithm soundness & Step 2** (`algorithm_pullback_necessary`,
   `algorithm_pullback_necessary_p1`, `algorithm_step2_single_zero`,
   `algorithm_step2_single_higherPole_divides`): necessary conditions for a general-type pullback
   `(ℙ¹, ω) →^φ (Y, η)`, the single-zero strict-divisor criterion, and single higher-pole
   divisibility.
2. **Laurent polynomial applicability** (`IsLaurentPolynomial`, `not_isWeierstrassType_on_p1`,
   `laurentPoly_applicable_cases`): forms `dx / g(x)` with `g` or `g⁻¹` Laurent polynomial on `ℙ¹`
   are never Weierstrass type, have at most two zeros or two poles, and yield polynomial or
   Laurent branch data for any pullback `ℙ¹ → ℙ¹`.

## Source correspondence

* `NGADE.tex` Section 5.1 (lines 595–635): Algorithm, Step 2, and Laurent applicability.

## Formalization notes

* `NGADE.tex:621` (Algorithm Step 2) overclaims that `d = |ord_P(ω) + 1|` can be excluded when
  `ω` has a single pole of order `≥ 2`; Example 5.2 (`example_5_3` in `ApplicationsExamples.lean`)
  refutes this claim (`algorithm_step2_single_higherPole_counterexample`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped Polynomial PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section PrivateHelpers

private theorem fiberPlaces_eq_singleton_of_subset {C : Type*} [Field C] [IsAlgClosed C]
    {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) {Q : Place C Y.toScheme.functionField}
    {P : Place C X.toScheme.functionField} (hsub : fiberPlaces φ Q ⊆ {P}) :
    fiberPlaces φ Q = {P} ∧ restrictPlace φ P = Q ∧ ramificationIndex φ P = φ.degree := by
  have hfib : fiberPlaces φ Q = {P} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr <| by
      obtain ⟨P', hP'⟩ := fiberPlaces_nonempty φ Q
      exact (Finset.mem_singleton.mp (hsub hP')) ▸ hP')
  have hres : restrictPlace φ P = Q :=
    (mem_fiberPlaces_iff φ Q P).mp (hfib ▸ Finset.mem_singleton_self P)
  have hram := sum_ramificationIndex_fiberPlaces_eq_degree φ Q
  rw [hfib, Finset.sum_singleton] at hram
  exact ⟨hfib, hres, hram⟩

private theorem exists_iso_projectiveLineCurve_of_genus_eq_zero {C : Type*} [Field C]
    [IsAlgClosed C] (Y : RegularProperCurveCat C) (hgY : Y.toScheme.genus C = 0) :
    Nonempty (Y ≅ projectiveLineCurve C) := by
  have hgF : TauCeti.genus C Y.toScheme.functionField = 0 := by
    rwa [← Y.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve Y)]
  obtain ⟨Q⟩ := TauCeti.Place.nonempty Y.isFunctionField
  obtain ⟨e⟩ := TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one
    Y.isFunctionField hgF ⟨WeilDivisor.ofPoint Q, by simp [placeDegree_eq_one Y Q]⟩
  let ψ : Y.toScheme.functionField ≃ₐ[C] (projectiveLineCurve C).toScheme.functionField :=
    e.trans (p1EquivRatFunc C).symm
  refine ⟨⟨RegularProperCurveCat.homOfAlgHom ψ.symm.toAlgHom,
    RegularProperCurveCat.homOfAlgHom ψ.toAlgHom, ?_, ?_⟩⟩ <;>
  · apply RegularProperCurveCat.functionFieldAlgHom_injective; dsimp only
    rw [RegularProperCurveCat.Hom.functionFieldAlgHom_comp,
      RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
      RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
      RegularProperCurveCat.Hom.functionFieldAlgHom_id]
    ext z; first | exact ψ.apply_symm_apply z | exact ψ.symm_apply_apply z

end PrivateHelpers

section AlgorithmSoundness
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Necessary structural conditions satisfied by any general-type pullback `(ℙ¹, ω) →^φ (Y, η)`
of degree `≥ 2` (`NGADE.tex`, Section 5.1, Algorithm). -/
theorem algorithm_pullback_necessary {Y : RegularProperCurveCat C}
    (φ : projectiveLineCurve C ⟶ Y)
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hdeg : 2 ≤ φ.degree) (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1)
    (hη : η ≠ 0 := ne_zero_of_isPullback hpb hω) :
    (Y.toScheme.genus C = 0 ∧ Nonempty (Y ≅ projectiveLineCurve C)) ∧
      (2 ≤ φ.degree ∧
        2 * (φ.degree : ℤ) ≤ (∑ P ∈ zerosFinset hω, kord hω P) + (zerosFinset hω).card) ∧
      ((∀ Q ∈ zerosFinset hη, fiberPlaces φ Q ⊆ zerosFinset hω) ∧
        (∀ Q ∈ simplePolesFinset hη, fiberPlaces φ Q ⊆ simplePolesFinset hω) ∧
        (∀ Q ∈ higherPolesFinset hη, fiberPlaces φ Q ⊆ higherPolesFinset hω)) ∧
      ((∀ (e : Y ≅ projectiveLineCurve C), ∃ hdeg' : 2 ≤ (φ ≫ e.hom).degree,
          (branchDataOfHom (φ ≫ e.hom) hdeg').IsRealizable C) ∧
        ∀ Q, ∑ P ∈ fiberPlaces φ Q, ramificationIndex φ P = φ.degree) := by
  have hgY : Y.toScheme.genus C = 0 :=
    φ.genus_eq_zero_of_genus_eq_zero (isIntegrallyClosedIn_curve _) (isIntegrallyClosedIn_curve _)
      (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ) genus_projectiveLineCurve
  refine ⟨⟨hgY, exists_iso_projectiveLineCurve_of_genus_eq_zero Y hgY⟩,
    ⟨hdeg, degree_le_of_isGeneralType φ hpb hgen hω⟩,
    ⟨fun Q hQ P hP ↦ fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP,
     fun Q hQ P hP ↦ (obv_simple_pole hpb hη hω).2 Q hQ P hP,
     fun Q hQ P hP ↦ (obv_higher_pole hpb hη hω).2.2 Q hQ P hP⟩,
    ⟨fun e ↦ ⟨by
       rw [RegularProperCurveCat.Hom.degree_comp, RegularProperCurveCat.Hom.degree_iso, mul_one]
       exact hdeg, branchDataOfHom_isRealizable _ _⟩,
     fun Q ↦ sum_ramificationIndex_fiberPlaces_eq_degree φ Q⟩⟩

/-- Specialization of `algorithm_pullback_necessary` for self-maps `φ : ℙ¹ ⟶ ℙ¹`. -/
theorem algorithm_pullback_necessary_p1 (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
    {ω η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]}
    (hdeg : 2 ≤ φ.degree) (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1)
    (hη : η ≠ 0 := ne_zero_of_isPullback hpb hω) :
    (2 ≤ φ.degree ∧
      2 * (φ.degree : ℤ) ≤ (∑ P ∈ zerosFinset hω, kord hω P) + (zerosFinset hω).card) ∧
      ((∀ Q ∈ zerosFinset hη, fiberPlaces φ Q ⊆ zerosFinset hω) ∧
        (∀ Q ∈ simplePolesFinset hη, fiberPlaces φ Q ⊆ simplePolesFinset hω) ∧
        (∀ Q ∈ higherPolesFinset hη, fiberPlaces φ Q ⊆ higherPolesFinset hω)) ∧
      ((branchDataOfHom φ hdeg).IsRealizable C ∧
        ∀ Q, ∑ P ∈ fiberPlaces φ Q, ramificationIndex φ P = φ.degree) := by
  have h := algorithm_pullback_necessary φ hdeg hpb hgen hω hη
  obtain ⟨hdeg', hreal⟩ := h.2.2.2.1 (Iso.refl _)
  simp only [Iso.refl_hom, Category.comp_id] at hreal
  exact ⟨h.2.1, h.2.2.1, ⟨hreal, h.2.2.2.2⟩⟩

/-- Algorithm Step 2 (`NGADE.tex:621`) for a single zero: if `ω` is general type with one zero
`P`, then for any pullback `(X, ω) →^φ (Y, η)` of degree `≥ 2`, `φ.degree` strictly divides
`ord_P(ω) + 1`. -/
theorem algorithm_step2_single_zero {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hdeg : 2 ≤ φ.degree) (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1)
    {P : Place C X.toScheme.functionField} (hzeros : zerosFinset hω = {P}) :
    φ.degree ∣ (kord hω P + 1).natAbs ∧ φ.degree ≠ (kord hω P + 1).natAbs := by
  have hgen_η := isGeneralType_of_pullback φ hpb hgen
  have hη : η ≠ 0 := ne_zero_of_isPullback hpb hω
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType hgen_η hη
  have hsub : fiberPlaces φ Q ⊆ {P} := fun P' hP' ↦
    hzeros ▸ fiberPlaces_subset_zerosFinset hpb hη hω hQ P' hP'
  obtain ⟨_, hres, hram⟩ := fiberPlaces_eq_singleton_of_subset φ hsub
  have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
  rw [hres, hram] at hord
  have hQ_pos : 1 ≤ kord hη Q := (mem_zerosFinset_iff hη Q).mp hQ
  have hP_pos : 1 ≤ kord hω P :=
    (mem_zerosFinset_iff hω P).mp (hzeros ▸ Finset.mem_singleton_self P)
  have hnat : (kord hω P + 1).natAbs = φ.degree * (kord hη Q + 1).natAbs := by
    have := congrArg Int.natAbs hord
    simpa [Int.natAbs_mul] using this
  have hq2 : 2 ≤ (kord hη Q + 1).natAbs := by omega
  refine ⟨⟨_, hnat⟩, fun heq ↦ ?_⟩
  rw [heq] at hnat
  have h1 : 1 * (kord hω P + 1).natAbs < 2 * (kord hω P + 1).natAbs := by omega
  nlinarith

/-- Algorithm Step 2 (`NGADE.tex:621`) divisibility for a single higher-order pole: if `ω` has a
unique pole `P` of order `≥ 2`, then `φ.degree` divides `|ord_P(ω) + 1|`. -/
theorem algorithm_step2_single_higherPole_divides {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (hω : ω ≠ 0) (hη : η ≠ 0 := ne_zero_of_isPullback hpb hω)
    {P : Place C X.toScheme.functionField} (hhigh : higherPolesFinset hω = {P}) :
    φ.degree ∣ (-kord hω P - 1).natAbs := by
  have hP : P ∈ higherPolesFinset hω := hhigh ▸ Finset.mem_singleton_self P
  have hQ := (obv_higher_pole hpb hη hω).2.1 P hP
  have hsub : fiberPlaces φ (restrictPlace φ P) ⊆ {P} := fun P' hP' ↦
    hhigh ▸ (obv_higher_pole hpb hη hω).2.2 _ hQ P' hP'
  obtain ⟨_, _, hram⟩ := fiberPlaces_eq_singleton_of_subset φ hsub
  have hdvd := ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω P
  rwa [hram, show (kord hω P + 1).natAbs = (-kord hω P - 1).natAbs by
    rw [← Int.natAbs_neg]; ring_nf] at hdvd

end AlgorithmSoundness

section LaurentApplicability

/-- A nonzero rational function `g` is a Laurent polynomial (`g ∈ C[x, x⁻¹] \ {0}`). -/
def IsLaurentPolynomial {C : Type*} [Field C] (g : RatFunc C) : Prop :=
  g ≠ 0 ∧ ∃ (k : ℤ) (p : C[X]), g = RatFunc.X ^ k * algebraMap C[X] (RatFunc C) p

@[simp, grind =]
theorem isLaurentPolynomial_iff {C : Type*} [Field C] (g : RatFunc C) :
    IsLaurentPolynomial g ↔
      g ≠ 0 ∧ ∃ (k : ℤ) (p : C[X]), g = RatFunc.X ^ k * algebraMap C[X] (RatFunc C) p :=
  Iff.rfl

private theorem kord_nonneg_of_laurent {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {f : RatFunc C} (hf : IsLaurentPolynomial f) (hω : p1OfRatFunc f • p1Dx C ≠ 0)
    {a : C} (ha : a ≠ 0) : 0 ≤ kord hω (p1Point a) := by
  obtain ⟨hf0, k, p, rfl⟩ := (isLaurentPolynomial_iff f).mp hf
  have hp0 : p ≠ 0 := fun h ↦ hf0 (by simp [h])
  rw [kord_smul_p1Dx_p1Point hω a, ← ord_p1OfRatFunc_p1Point a, p1OfRatFunc_mul, p1OfRatFunc_zpow,
    p1OfRatFunc_X, (p1Point a).ord_mul (zpow_ne_zero k (p1X_ne_zero C))
      (p1OfRatFunc_ne_zero (RatFunc.algebraMap_ne_zero hp0)),
    Place.ord_zpow, ord_p1X_p1Point_of_ne_zero ha, mul_zero, zero_add,
    ord_p1OfRatFunc_p1Point, Place.ord_adicOfIrreducible_algebraMap]
  exact Int.natCast_nonneg _

/-- No nonzero meromorphic `1`-form on `ℙ¹` is of Weierstrass type (`NGADE.tex:635`). -/
theorem not_isWeierstrassType_on_p1 {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]} (hω : ω ≠ 0) :
    ¬ IsWeierstrassType ω := fun hweier ↦ by
  have hhol := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hweier) hω
  have hnonneg : 0 ≤ kdiv hω :=
    WeilDivisor.le_iff.mpr fun P ↦ by rw [WeilDivisor.coeff_zero, coeff_kdiv]; exact hhol P
  have hdeg := Divisor.degree_nonneg hnonneg
  rw [degree_kdiv hω, genus_projectiveLineCurve] at hdeg; omega

private theorem isPolynomialBranchData_of_degree_eq_two (D : AbstractBranchData)
    (hdeg : D.degree = 2) : IsPolynomialBranchData D := by
  let i0 : Fin D.branchCount := ⟨0, D.one_le_branchCount⟩
  refine (isPolynomialBranchData_iff D).mpr ⟨i0, ?_⟩
  obtain ⟨j₀, _⟩ := D.exists_one_lt_partition i0
  by_contra hne
  have h2 : 2 ≤ D.fiberSizes i0 := by have := D.one_le_fiberSizes i0; omega
  obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]; omega :
    0 < (Finset.univ.erase j₀).card)
  have := Finset.add_sum_erase Finset.univ (D.partitions i0) (Finset.mem_univ j₀)
  have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (D.partitions i0 j)) hj₁
  have := D.sum_partitions i0; have := D.one_le_partitions i0 j₁; omega

/-- Applicability of the Section 5.1 algorithm to `u' = g(u)` when `g` or `g⁻¹` is a Laurent
polynomial (`NGADE.tex:635`). -/
theorem laurentPoly_applicable_cases {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {g : RatFunc C} (hg : IsLaurentPolynomial g ∨ IsLaurentPolynomial g⁻¹)
    (hω : p1OfRatFunc g⁻¹ • p1Dx C ≠ 0 :=
      p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr
        (hg.elim (fun h ↦ inv_ne_zero ((isLaurentPolynomial_iff g).mp h).1)
          (fun h ↦ ((isLaurentPolynomial_iff g⁻¹).mp h).1))) :
    ¬ IsWeierstrassType (p1OfRatFunc g⁻¹ • p1Dx C) ∧
      (IsLaurentPolynomial g →
        (zerosFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) ⊆
            {p1Point 0, p1Infty C} ∧
          (zerosFinset hω).card ≤ 2) ∧
      (IsLaurentPolynomial g⁻¹ →
        (polesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) ⊆
            {p1Point 0, p1Infty C} ∧
          (simplePolesFinset hω).card ≤ 2 ∧ (higherPolesFinset hω).card ≤ 2) ∧
      (IsGeneralType (p1OfRatFunc g⁻¹ • p1Dx C) →
        ∀ (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
          (η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]) (hd : 2 ≤ φ.degree),
          η ≠ 0 → IsPullback φ (p1OfRatFunc g⁻¹ • p1Dx C) η →
            IsPolynomialBranchData (branchDataOfHom φ hd) ∨
              IsLaurentBranchData (branchDataOfHom φ hd)) := by
  classical
  have hsub_zeros : IsLaurentPolynomial g →
      (zerosFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) ⊆
        {p1Point 0, p1Infty C} := by
    intro hg' P hP; rw [Finset.mem_coe] at hP
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · by_cases ha : a = 0
      · subst ha; exact Set.mem_insert _ _
      · rw [mem_zerosFinset_iff, kord_smul_p1Dx_p1Point hω a, ← ord_p1OfRatFunc_p1Point a,
          p1OfRatFunc_inv, Place.ord_inv] at hP
        have hpos := kord_nonneg_of_laurent hg'
          (p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr ((isLaurentPolynomial_iff g).mp hg').1) ha
        rw [kord_smul_p1Dx_p1Point _ a, ← ord_p1OfRatFunc_p1Point a] at hpos; omega
  have hsub_poles : IsLaurentPolynomial g⁻¹ →
      (polesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) ⊆
        {p1Point 0, p1Infty C} := by
    intro hginv P hP; rw [Finset.mem_coe] at hP
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · by_cases ha : a = 0
      · subst ha; exact Set.mem_insert _ _
      · rw [mem_polesFinset_iff] at hP
        have := kord_nonneg_of_laurent hginv hω ha; omega
  let T : Finset (Place C (projectiveLineCurve C).toScheme.functionField) :=
    {p1Point 0, p1Infty C}
  have hsub_fin : ∀ (S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)),
      (S : Set _) ⊆ {p1Point 0, p1Infty C} → S ⊆ T := fun S hS P hP ↦ by
    rcases hS (Finset.mem_coe.mpr hP) with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard2 : T.card ≤ 2 := Finset.card_le_two
  refine ⟨not_isWeierstrassType_on_p1 hω,
    fun h ↦ ⟨hsub_zeros h, (Finset.card_le_card (hsub_fin _ (hsub_zeros h))).trans hcard2⟩,
    fun h ↦ ⟨hsub_poles h,
      (Finset.card_le_card (hsub_fin _ fun P hP ↦ hsub_poles h <| Finset.mem_coe.mpr <|
        (mem_polesFinset_iff hω P).mpr (by rw [Finset.mem_coe, mem_simplePolesFinset_iff] at hP
                                           omega))).trans hcard2,
      (Finset.card_le_card (hsub_fin _ fun P hP ↦ hsub_poles h <| Finset.mem_coe.mpr <|
        (mem_polesFinset_iff hω P).mpr (by rw [Finset.mem_coe, mem_higherPolesFinset_iff] at hP
                                           omega))).trans hcard2⟩,
    fun hgen φ η hd hη hpb ↦ ?_⟩
  rcases eq_or_lt_of_le hd with hdeg2 | hdeg3
  · have hdeg_bd : (branchDataOfHom φ hd).degree = φ.degree :=
      ((AbstractBranchData.realizes_iff _ _).mp (branchDataOfHom_realizes φ hd)).1.symm
    exact Or.inl (isPolynomialBranchData_of_degree_eq_two _ (hdeg_bd.trans hdeg2.symm))
  · have hQ_ex : ∃ Q : Place C (projectiveLineCurve C).toScheme.functionField,
        (fiberPlaces φ Q).card ≤ 2 := by
      rcases hg with hg' | hginv
      · obtain ⟨Q, hQ⟩ :=
          zerosFinset_nonempty_of_isGeneralType (isGeneralType_of_pullback φ hpb hgen) hη
        exact ⟨Q, (Finset.card_le_card (hsub_fin _ fun P hP ↦ hsub_zeros hg' <|
          Finset.mem_coe.mpr (fiberPlaces_subset_zerosFinset hpb hη hω hQ P
            (Finset.mem_coe.mp hP)))).trans hcard2⟩
      · have hpole_ex : (polesFinset hη).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hnn : 0 ≤ kdiv hη := WeilDivisor.le_iff.mpr fun Q ↦ by
            rw [WeilDivisor.coeff_zero, coeff_kdiv]; by_contra! hlt
            exact Finset.notMem_empty Q (hemp ▸ (mem_polesFinset_iff hη Q).mpr hlt)
          have hdeg := Divisor.degree_nonneg hnn
          rw [degree_kdiv hη, genus_projectiveLineCurve] at hdeg; omega
        obtain ⟨Q, hQ⟩ := hpole_ex
        exact ⟨Q, (Finset.card_le_card (hsub_fin _ fun P hP ↦ hsub_poles hginv <|
          Finset.mem_coe.mpr ((mem_polesFinset_pullback_iff hpb hη hω P).mpr
            ((mem_fiberPlaces_iff φ Q P).mp (Finset.mem_coe.mp hP) ▸ hQ)))).trans hcard2⟩
    obtain ⟨Q, hQ_card⟩ := hQ_ex
    have hbr : IsBranchPoint φ Q := by
      by_contra hnot; simp only [isBranchPoint_iff, not_exists, not_and, not_lt] at hnot
      have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ Q
      have hle : ∑ P ∈ fiberPlaces φ Q, ramificationIndex φ P ≤ (fiberPlaces φ Q).card :=
        (Finset.sum_le_sum fun P hP ↦ hnot P hP).trans_eq (Finset.card_eq_sum_ones _).symm
      omega
    obtain ⟨_, b, _, hb_iff, hfib⟩ :=
      (AbstractBranchData.realizes_iff (branchDataOfHom φ hd) φ).mp
        (branchDataOfHom_realizes φ hd)
    obtain ⟨i, rfl⟩ := (hb_iff Q).mp hbr
    obtain ⟨e, _⟩ := hfib i
    have heq : (branchDataOfHom φ hd).fiberSizes i = (fiberPlaces φ (b i)).card := by
      rw [← Fintype.card_fin ((branchDataOfHom φ hd).fiberSizes i), Fintype.card_congr e,
        Fintype.card_coe]
    have hpos : 1 ≤ (fiberPlaces φ (b i)).card :=
      Finset.card_pos.mpr (fiberPlaces_nonempty φ (b i))
    rcases (by omega : (fiberPlaces φ (b i)).card = 1 ∨ (fiberPlaces φ (b i)).card = 2) with
      h1 | h2
    · exact Or.inl ((isPolynomialBranchData_iff _).mpr ⟨i, heq.trans h1⟩)
    · exact Or.inr ((isLaurentBranchData_iff _).mpr ⟨i, heq.trans h2⟩)

end LaurentApplicability

end Papers.arxiv_2408_00302
