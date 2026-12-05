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

import TauCeti.FieldTheory.FunctionField.Place.Filtration
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.Transcendental
import all Papers.arxiv_2408_00302.RatFuncBridge

/-!
# Rational-Function Criteria for Exact/Exponential Forms and Hurwitz Branch Data

Formalizes Corollary 3.4 (`NGADE.tex`, lines 323–337) and Section 2.1 (lines 190–195) under
standard Lean axioms: exact and exact-and-new partial-fraction criteria on `ℙ¹`, the missing
constant-coefficient case (`ω = dx`), the exponential partial-fraction criterion, degree-`2`
branch-data realizability, and non-realizability of `{{3, 1}, {2, 2}, {2, 2}}`.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped IntermediateField Polynomial PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section FieldHelpers

variable {C : Type*} [Field C]

private def ratFuncEndAlgHom (g : RatFunc C) (hg : Transcendental C g) :
    RatFunc C →ₐ[C] RatFunc C :=
  (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental g hg).toAlgHom

private def ratFuncEndHom (g : RatFunc C) (hg : Transcendental C g) :
    projectiveLineCurve C ⟶ projectiveLineCurve C :=
  RegularProperCurveCat.homOfAlgHom ((p1EquivRatFunc C).symm.toAlgHom.comp
    ((ratFuncEndAlgHom g hg).comp (p1EquivRatFunc C).toAlgHom))

private theorem ratFuncEndAlgHom_X (g : RatFunc C) (hg : Transcendental C g) :
    ratFuncEndAlgHom g hg RatFunc.X = g := by simp [ratFuncEndAlgHom]

private theorem ratFuncEndHom_degree (g : RatFunc C) (hg : Transcendental C g) :
    (ratFuncEndHom g hg).degree =
      Module.finrank (IntermediateField.adjoin C {g}) (RatFunc C) := by
  rw [RegularProperCurveCat.Hom.degree_def, ratFuncEndHom,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
  set φ := (p1EquivRatFunc C).symm.toAlgHom.comp
    ((ratFuncEndAlgHom g hg).comp (p1EquivRatFunc C).toAlgHom)
  have hrange : (ratFuncEndAlgHom g hg).fieldRange = IntermediateField.adjoin C {g} :=
    le_antisymm (by rintro _ ⟨f, rfl⟩; exact ((RatFunc.algEquivOfTranscendental g hg) f).2)
      (IntermediateField.adjoin_simple_le_iff.mpr ⟨RatFunc.X, ratFuncEndAlgHom_X g hg⟩)
  have hmem : ∀ {x}, x ∈ φ.fieldRange ↔
      p1EquivRatFunc C x ∈ IntermediateField.adjoin C {g} := fun {x} ↦ by
    rw [← hrange]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨p1EquivRatFunc C y, by
        change ratFuncEndAlgHom g hg (p1EquivRatFunc C y) = p1EquivRatFunc C x
        rw [← hy]; exact (AlgEquiv.apply_symm_apply _ _).symm⟩,
      fun ⟨z, hz⟩ ↦ ⟨(p1EquivRatFunc C).symm z, (p1EquivRatFunc C).injective (by
        change p1EquivRatFunc C ((p1EquivRatFunc C).symm (ratFuncEndAlgHom g hg
          (p1EquivRatFunc C ((p1EquivRatFunc C).symm z)))) = _
        rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; exact hz)⟩⟩
  exact Algebra.finrank_eq_of_equiv_equiv
    { toFun := fun x ↦ ⟨p1EquivRatFunc C x.1, hmem.mp x.2⟩
      invFun := fun y ↦ ⟨(p1EquivRatFunc C).symm y.1,
        hmem.mpr (by simpa only [AlgEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    (p1EquivRatFunc C).toRingEquiv (RingHom.ext fun _ ↦ rfl)

private theorem ratFuncEndHom_pullback_p1Dx (g : RatFunc C) (hg : Transcendental C g) :
    pullbackDifferential (ratFuncEndHom g hg) (p1Dx C) =
      D C (projectiveLineCurve C).toScheme.functionField (p1OfRatFunc g) := by
  rw [p1Dx_def, pullbackDifferential_D, ratFuncEndHom,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
  congr 1; change (p1EquivRatFunc C).symm (ratFuncEndAlgHom g hg (p1EquivRatFunc C (p1X C))) = _
  rw [p1EquivRatFunc_p1X, ratFuncEndAlgHom_X, p1OfRatFunc_def]

private theorem deriv_mobiusOf_cases {a b c d : C} (hdet : a * d - b * c ≠ 0) :
    (∃ u : Cˣ, RatFunc.deriv (RatFunc.mobiusOf a b c d) = RatFunc.C (u : C)) ∨
      ∃ (r : C) (u : Cˣ), RatFunc.deriv (RatFunc.mobiusOf a b c d) =
        RatFunc.C (u : C) / (RatFunc.X - RatFunc.C r) ^ 2 := by
  have hderiv : RatFunc.deriv (RatFunc.mobiusOf a b c d) =
      RatFunc.C (a * d - b * c) / (RatFunc.C c * RatFunc.X + RatFunc.C d) ^ 2 := by
    rw [RatFunc.mobiusOf_def, RatFunc.deriv_div', RatFunc.deriv_add, RatFunc.deriv_add,
      RatFunc.deriv_mul, RatFunc.deriv_mul, RatFunc.deriv_C, RatFunc.deriv_C,
      RatFunc.deriv_C, RatFunc.deriv_C, RatFunc.deriv_X]
    simp only [zero_mul, zero_add, mul_one, add_zero]; rw [map_sub, map_mul, map_mul]; ring
  by_cases hc : c = 0
  · subst hc; have hd : d ≠ 0 := fun hd ↦ hdet (by rw [hd]; ring)
    refine Or.inl ⟨Units.mk0 (a / d) (div_ne_zero (fun ha ↦ hdet (by rw [ha]; ring)) hd), ?_⟩
    have hd0 : (RatFunc.C d : RatFunc C) ≠ 0 := (map_ne_zero _).mpr hd
    rw [hderiv, map_zero, zero_mul, zero_add, Units.val_mk0, mul_zero, sub_zero, map_mul,
      map_div₀]; field_simp
  · refine Or.inr ⟨-(d / c),
      Units.mk0 ((a * d - b * c) / c ^ 2) (div_ne_zero hdet (pow_ne_zero 2 hc)), ?_⟩
    have hc0 : (RatFunc.C c : RatFunc C) ≠ 0 := (map_ne_zero _).mpr hc
    have hx0 := TauCeti.RatFunc.X_sub_C_ne_zero (-(d / c))
    have hfac : RatFunc.C c * (RatFunc.X : RatFunc C) + RatFunc.C d =
        RatFunc.C c * (RatFunc.X - RatFunc.C (-(d / c))) := by
      rw [map_neg, map_div₀, sub_neg_eq_add, mul_add, mul_div_cancel₀ _ hc0]
    rw [hderiv, hfac, mul_pow, Units.val_mk0]; field_simp
    rw [← map_pow, ← map_mul]; congr 1; field_simp

private theorem ratFunc_deriv_div_prod {ι : Type*} (s : Finset ι) (u : ι → RatFunc C)
    (hu : ∀ i ∈ s, u i ≠ 0) :
    RatFunc.deriv (∏ i ∈ s, u i) / (∏ i ∈ s, u i) = ∑ i ∈ s, RatFunc.deriv (u i) / u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hus : ∀ i ∈ s, u i ≠ 0 := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have ha0 := hu a (Finset.mem_insert_self a s)
    have hp0 := Finset.prod_ne_zero_iff.mpr hus
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih hus, RatFunc.deriv_mul]; field_simp

private theorem ratFunc_deriv_div_pow {u : RatFunc C} (hu : u ≠ 0) (n : ℕ) :
    RatFunc.deriv (u ^ n) / u ^ n = (n : RatFunc C) * (RatFunc.deriv u / u) := by
  cases n with
  | zero => simp
  | succ n => rw [RatFunc.deriv_pow, Nat.add_sub_cancel, pow_succ]; field_simp

private theorem ratFunc_deriv_div_prod_X_sub_C (S : Finset C) (m : C → ℤ) :
    RatFunc.deriv (∏ a ∈ S, (RatFunc.X - RatFunc.C a) ^ m a) /
        (∏ a ∈ S, (RatFunc.X - RatFunc.C a) ^ m a) =
      ∑ a ∈ S, RatFunc.C (m a : C) / (RatFunc.X - RatFunc.C a) := by
  rw [ratFunc_deriv_div_prod S _ fun a _ ↦ zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hx := TauCeti.RatFunc.X_sub_C_ne_zero a
  have hz : ∀ n : ℤ, RatFunc.deriv ((RatFunc.X - RatFunc.C a) ^ n) /
      (RatFunc.X - RatFunc.C a) ^ n = (n : RatFunc C) *
      (RatFunc.deriv (RatFunc.X - RatFunc.C a) / (RatFunc.X - RatFunc.C a)) := fun n ↦ by
    cases n with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]; exact ratFunc_deriv_div_pow hx k
    | negSucc k =>
      rw [zpow_negSucc, RatFunc.deriv_inv, (div_eq_iff (pow_ne_zero _ hx)).mp
        (ratFunc_deriv_div_pow hx (k + 1)), Int.cast_negSucc]; field_simp
  rw [hz (m a), RatFunc.deriv_sub, RatFunc.deriv_X, RatFunc.deriv_C, sub_zero,
    show (m a : RatFunc C) = RatFunc.C (m a : C) by simp, mul_one_div]

end FieldHelpers

section CorollaryRatAut

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Partial-fraction characterization of exact meromorphic `1`-forms on `ℙ¹`
(`NGADE.tex`, Corollary 3.4(i), first statement). -/
theorem isExactType_p1_iff_partialFraction (f : RatFunc C) :
    IsExactType (p1OfRatFunc f • p1Dx C) ↔
      ∃ (p : C[X]) (S : Finset C) (m : C → ℕ) (d : C → ℕ → C),
        f = algebraMap C[X] (RatFunc C) p +
          ∑ a ∈ S, ∑ j ∈ Finset.Icc 2 (m a),
            RatFunc.C (d a j) / (RatFunc.X - RatFunc.C a) ^ j := by
  classical
  rw [isExactType_iff_forall_kres_eq_zero_on_p1]
  constructor
  · intro hres
    obtain ⟨p, S, m, d, hf⟩ := ratFunc_partialFraction_exists f
    have hd1 : ∀ a ∈ S, 1 ≤ m a → d a 1 = 0 := fun a ha hm ↦ by
      have h0 := hres (p1Point a)
      rw [hf, p1OfRatFunc_add, add_smul, kres_add, kres_poly_p1Dx, zero_add] at h0
      simp only [p1OfRatFunc_sum, Finset.sum_smul, kres_def,
        Place.kaehlerResidueOfPerfectField_sum] at h0; simp only [← kres_def] at h0
      rw [Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun j hj ↦ by
          rcases eq_or_lt_of_le (Finset.mem_Icc.mp hj).1 with rfl | hj2
          · simpa only [pow_one] using kres_C_div_X_sub_C_p1Point_ne hba.symm (d b 1)
          · exact kres_C_div_X_sub_C_pow_p1Dx hj2 b (d b j) (p1Point a))
        (fun hnot ↦ absurd ha hnot),
        Finset.sum_eq_single 1 (fun j hj _ ↦ kres_C_div_X_sub_C_pow_p1Dx
          (by have := Finset.mem_Icc.mp hj; omega) a (d a j) (p1Point a))
          (fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hnot)] at h0
      simpa only [pow_one, kres_C_div_X_sub_C_p1Point_self] using h0
    refine ⟨p, S, m, d, hf.trans (congrArg _ (Finset.sum_congr rfl fun a ha ↦ ?_))⟩
    by_cases hm : 1 ≤ m a
    · rw [show Finset.Icc 1 (m a) = insert 1 (Finset.Icc 2 (m a)) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), hd1 a ha hm, map_zero, zero_div, zero_add]
    · simp [show m a = 0 by omega]
  · rintro ⟨p, S, m, d, rfl⟩ P
    rw [p1OfRatFunc_add, add_smul, kres_add, kres_poly_p1Dx, zero_add]
    simp only [p1OfRatFunc_sum, Finset.sum_smul, kres_def,
      Place.kaehlerResidueOfPerfectField_sum]; simp only [← kres_def]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j hj ↦
      kres_C_div_X_sub_C_pow_p1Dx (Finset.mem_Icc.mp hj).1 a (d a j) P

private theorem exact_and_new_of_kdiv_eq_neg_two_ofPoint {f : RatFunc C}
    (hω : p1OfRatFunc f • p1Dx C ≠ 0)
    {P : Place C (projectiveLineCurve C).toScheme.functionField}
    (hkdiv : kdiv hω = (-2 : ℤ) • WeilDivisor.ofPoint P) :
    IsExactType (p1OfRatFunc f • p1Dx C) ∧ IsNew (p1OfRatFunc f • p1Dx C) := by
  set ω := p1OfRatFunc f • p1Dx C
  refine ⟨(isExactType_iff_forall_kres_eq_zero_on_p1 ω).mpr fun Q ↦ ?_,
    (isNew_iff ω).mpr ⟨hω, ?_⟩⟩
  · have hne : ∀ R ≠ P, kres R ω = 0 := fun R hRP ↦ kres_eq_zero_of_nonneg_kord hω <| by
      rw [← coeff_kdiv, hkdiv, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hRP,
        mul_zero]
    rcases eq_or_ne Q P with rfl | hQP
    · have hsum := finsum_kres_eq_zero ω; rwa [finsum_eq_single _ Q hne] at hsum
    · exact hne Q hQP
  · intro hold; obtain ⟨Y, φ, η, hdeg, hη, hpb⟩ := (isOld_iff ω).mp hold
    have hpb' : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb
    have hP_high : P ∈ higherPolesFinset hω := (mem_higherPolesFinset_iff hω P).mpr <| by
      rw [← coeff_kdiv, hkdiv, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one]
    have hQ_high := (obv_higher_pole hpb' hη hω).2.1 P hP_high
    have hfib_sub : fiberPlaces φ (restrictPlace φ P) = {P} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(mem_fiberPlaces_iff φ _ P).mpr rfl, fun P' hP' ↦ by_contra fun hne ↦ by
          have hP'_high := (obv_higher_pole hpb' hη hω).2.2 _ hQ_high P' hP'
          rw [mem_higherPolesFinset_iff, ← coeff_kdiv, hkdiv, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hP'_high; omega⟩
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ P)
    rw [hfib_sub, Finset.sum_singleton] at hsum
    have hdvd := ramificationIndex_dvd_abs_kord_add_one hpb' hη hω hP_high
    rw [← coeff_kdiv, hkdiv, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
      mul_one] at hdvd
    have := Int.eq_one_of_dvd_one (Int.natCast_nonneg _) (by simpa using hdvd); omega

private theorem kdiv_of_const_or_sq_pole {f : RatFunc C} (hf : f ≠ 0)
    (hω : p1OfRatFunc f • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf)
    (hform : (∃ d : Cˣ, f = RatFunc.C (d : C)) ∨
      ∃ (c : C) (d : Cˣ), f = RatFunc.C (d : C) / (RatFunc.X - RatFunc.C c) ^ 2) :
    ∃ P : Place C (projectiveLineCurve C).toScheme.functionField,
      kdiv hω = (-2 : ℤ) • WeilDivisor.ofPoint P := by
  rcases hform with ⟨d, rfl⟩ | ⟨c, d, rfl⟩
  · refine ⟨p1Infty C, WeilDivisor.ext fun P ↦ ?_⟩
    rw [coeff_kdiv, WeilDivisor.coeff_zsmul]
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [kord_smul_p1Dx_p1Infty hω, RatFunc.intDegree_C, WeilDivisor.coeff_ofPoint_self]; ring
    · rw [kord_smul_p1Dx_p1Point hω a, ← RatFunc.algebraMap_eq_C, Place.ord_algebraMap,
        WeilDivisor.coeff_ofPoint_of_ne (p1Point_ne_p1Infty a), mul_zero]
  · refine ⟨p1Point c, WeilDivisor.ext fun P ↦ ?_⟩
    rw [coeff_kdiv, WeilDivisor.coeff_zsmul]
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [kord_smul_p1Dx_p1Infty hω, RatFunc.intDegree_div ((map_ne_zero _).mpr d.ne_zero)
          (pow_ne_zero 2 (TauCeti.RatFunc.X_sub_C_ne_zero c)), RatFunc.intDegree_C,
        ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, ← map_pow,
        RatFunc.intDegree_polynomial, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
        WeilDivisor.coeff_ofPoint_of_ne (p1Infty_ne_p1Point c)]; norm_num
    · rw [kord_smul_p1Dx_p1Point hω a, ← ord_p1OfRatFunc_p1Point a, p1OfRatFunc_div,
        p1OfRatFunc_C, p1OfRatFunc_pow, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C,
        (p1Point a).ord_div ((map_ne_zero _).mpr d.ne_zero)
          (pow_ne_zero 2 (p1X_sub_C_ne_zero c)), Place.ord_algebraMap, (p1Point a).ord_pow]
      rcases eq_or_ne a c with rfl | hac
      · rw [ord_p1X_sub_C_p1Point, WeilDivisor.coeff_ofPoint_self]; ring
      · rw [ord_p1X_sub_C_p1Point_of_ne hac,
          WeilDivisor.coeff_ofPoint_of_ne (p1Point_inj.ne.mpr hac)]; ring

omit [IsAlgClosed C] [CharZero C] in
private theorem exact_and_new_imp_const_or_sq_pole {f : RatFunc C} (hf : f ≠ 0)
    (hω : p1OfRatFunc f • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf)
    (hex : IsExactType (p1OfRatFunc f • p1Dx C)) (hnew : IsNew (p1OfRatFunc f • p1Dx C)) :
    (∃ d : Cˣ, f = RatFunc.C (d : C)) ∨
      ∃ (c : C) (d : Cˣ), f = RatFunc.C (d : C) / (RatFunc.X - RatFunc.C c) ^ 2 := by
  obtain ⟨h, hh⟩ := (isExactType_iff _).mp hex; set g := p1EquivRatFunc C h
  have hg_tr : Transcendental C g := RatFunc.transcendental_of_ne_C g fun ⟨c, hc⟩ ↦ hω <| by
    rw [hh, (show h = algebraMap C _ c by
      rw [← p1OfRatFunc_p1EquivRatFunc h]; change p1OfRatFunc g = _; rw [hc, p1OfRatFunc_C]),
      Derivation.map_algebraMap]
  have htop : IntermediateField.adjoin C {g} = ⊤ := by
    by_contra hnot
    have hdeg_ne : (ratFuncEndHom g hg_tr).degree ≠ 1 := by
      rwa [ratFuncEndHom_degree, ne_eq, IntermediateField.finrank_eq_one_iff_eq_top]
    have := RegularProperCurveCat.Hom.degree_pos (ratFuncEndHom g hg_tr)
    exact (isNew_iff _).mp hnew |>.2 ((isOld_iff _).mpr ⟨projectiveLineCurve C,
      ratFuncEndHom g hg_tr, p1Dx C, by omega, p1Dx_ne_zero C,
      by rw [ratFuncEndHom_pullback_p1Dx, p1OfRatFunc_p1EquivRatFunc, ← hh]⟩)
  obtain ⟨a, b, c, d, hdet, hg_eq⟩ := RatFunc.exists_mobiusOf_eq_of_adjoin_eq_top htop
  rw [(p1_omega_eq_smul_p1Dx (p1OfRatFunc f • p1Dx C)).unique (y₂ := RatFunc.deriv g) rfl
    (hh.trans (by rw [← p1OfRatFunc_p1EquivRatFunc h, D_p1OfRatFunc g])), ← hg_eq]
  exact deriv_mobiusOf_cases hdet

/-- Sharp divisor characterization of exact and new `1`-forms on `ℙ¹`. -/
theorem isExactType_and_isNew_p1_iff_kdiv {f : RatFunc C} (hf : f ≠ 0)
    (hω : p1OfRatFunc f • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf) :
    IsExactType (p1OfRatFunc f • p1Dx C) ∧ IsNew (p1OfRatFunc f • p1Dx C) ↔
      ∃ P : Place C (projectiveLineCurve C).toScheme.functionField,
        kdiv hω = (-2 : ℤ) • WeilDivisor.ofPoint P :=
  ⟨fun ⟨hex, hnew⟩ ↦ kdiv_of_const_or_sq_pole hf hω
      (exact_and_new_imp_const_or_sq_pole hf hω hex hnew),
   fun ⟨_, hkdiv⟩ ↦ exact_and_new_of_kdiv_eq_neg_two_ofPoint hω hkdiv⟩

/-- Sharp repaired partial-fraction characterization of exact and new `1`-forms on `ℙ¹`
(`NGADE.tex`, Corollary 3.4(i), second statement). -/
theorem isExactType_and_isNew_p1_iff {f : RatFunc C} (hf : f ≠ 0) :
    IsExactType (p1OfRatFunc f • p1Dx C) ∧ IsNew (p1OfRatFunc f • p1Dx C) ↔
      (∃ d : Cˣ, f = RatFunc.C (d : C)) ∨
        ∃ (c : C) (d : Cˣ), f = RatFunc.C (d : C) / (RatFunc.X - RatFunc.C c) ^ 2 := by
  have hω : p1OfRatFunc f • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf
  refine ⟨fun ⟨hex, hnew⟩ ↦ exact_and_new_imp_const_or_sq_pole hf hω hex hnew, fun hform ↦ ?_⟩
  obtain ⟨P, hkdiv⟩ := kdiv_of_const_or_sq_pole hf hω hform
  exact exact_and_new_of_kdiv_eq_neg_two_ofPoint hω hkdiv

/-- Partial-fraction characterization of exponential meromorphic `1`-forms on `ℙ¹`
(`NGADE.tex`, Corollary 3.4(ii)). -/
theorem isExponentialType_p1_iff_partialFraction {f : RatFunc C} (hf : f ≠ 0) :
    IsExponentialType (p1OfRatFunc f • p1Dx C) ↔
      ∃ (c : Cˣ) (S : Finset C) (m : C → ℤ),
        S.Nonempty ∧ (∀ a ∈ S, m a ≠ 0) ∧
          f = RatFunc.C (c : C) * ∑ a ∈ S, RatFunc.C (m a : C) / (RatFunc.X - RatFunc.C a) := by
  classical
  constructor
  · intro hexp
    have hω : p1OfRatFunc f • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf
    obtain ⟨_, hhigh_empty, c₀, hc₀, hres_simp⟩ := key_proposition_exponential hexp hω
    let S : Finset C := (simplePolesFinset hω).preimage p1Point p1Point_injective.injOn
    let d : C → C := fun a ↦ kres (p1Point a) (p1OfRatFunc f • p1Dx C)
    let g : RatFunc C := ∑ a ∈ S, RatFunc.C (d a) / (RatFunc.X - RatFunc.C a)
    have hf_eq : f = g := by
      by_contra hfg
      have hη : p1OfRatFunc (f - g) • p1Dx C ≠ 0 :=
        p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr (sub_ne_zero.mpr hfg)
      have hkres_pt : ∀ b : C, kres (p1Point b) (p1OfRatFunc (f - g) • p1Dx C) = 0 := fun b ↦ by
        rw [p1OfRatFunc_sub, sub_smul, kres_sub]
        simp only [g, p1OfRatFunc_sum, Finset.sum_smul, kres_def,
          Place.kaehlerResidueOfPerfectField_sum]; simp only [← kres_def]
        by_cases hb : b ∈ S
        · rw [Finset.sum_eq_single b (fun a _ hab ↦ kres_C_div_X_sub_C_p1Point_ne hab.symm (d a))
            (fun h ↦ absurd hb h), kres_C_div_X_sub_C_p1Point_self, sub_self]
        · rw [Finset.sum_eq_zero fun a ha ↦
            kres_C_div_X_sub_C_p1Point_ne (by rintro rfl; exact hb ha) (d a), sub_zero]
          have hnh : p1Point b ∉ higherPolesFinset hω := hhigh_empty ▸ Finset.notMem_empty _
          have hns : p1Point b ∉ simplePolesFinset hω := fun h ↦ hb (Finset.mem_preimage.mpr h)
          rw [mem_higherPolesFinset_iff] at hnh; rw [mem_simplePolesFinset_iff] at hns
          exact kres_eq_zero_of_nonneg_kord hω (by omega)
      have hge_neg_one : ∀ P, -1 ≤ kord hη P := by
        have hfilt : ∀ (P : Place C (projectiveLineCurve C).toScheme.functionField) (k : ℤ),
            k ≤ P.ord (p1OfRatFunc f) →
            (∀ a ∈ S, d a ≠ 0 →
              k ≤ P.ord (p1OfRatFunc (RatFunc.C (d a) / (RatFunc.X - RatFunc.C a)))) →
            k ≤ P.ord (p1OfRatFunc (f - g)) := fun P k hfk hgk ↦ by
          refine (P.mem_filtration_iff_le_ord (p1OfRatFunc_ne_zero (sub_ne_zero.mpr hfg))).mp ?_
          rw [p1OfRatFunc_sub, p1OfRatFunc_sum]
          refine sub_mem ((P.mem_filtration_iff_le_ord (p1OfRatFunc_ne_zero hf)).mpr hfk)
            (sum_mem fun a ha ↦ ?_)
          by_cases hda : d a = 0
          · rw [hda, map_zero, zero_div, p1OfRatFunc_zero]; exact zero_mem _
          · exact (P.mem_filtration_iff_le_ord (p1OfRatFunc_ne_zero (div_ne_zero
              ((map_ne_zero _).mpr hda) (TauCeti.RatFunc.X_sub_C_ne_zero a)))).mpr
              (hgk a ha hda)
        intro P
        have hnh : P ∉ higherPolesFinset hω := hhigh_empty ▸ Finset.notMem_empty _
        rw [mem_higherPolesFinset_iff] at hnh
        rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
        · rw [kord_smul_p1Dx_p1Infty hω] at hnh
          have hord := hfilt (p1Infty C) 1 (by rw [ord_p1OfRatFunc_p1Infty]; omega)
            fun a _ hda ↦ by
              rw [ord_p1OfRatFunc_p1Infty, RatFunc.intDegree_div ((map_ne_zero _).mpr hda)
                  (TauCeti.RatFunc.X_sub_C_ne_zero a), RatFunc.intDegree_C,
                ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
                RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]; omega
          rw [kord_smul_p1Dx_p1Infty hη, ← ord_p1OfRatFunc_p1Infty]; omega
        · rw [kord_smul_p1Dx_p1Point hω b, ← ord_p1OfRatFunc_p1Point b] at hnh
          have hord := hfilt (p1Point b) (-1) (by omega) fun a _ hda ↦ by
            rw [p1OfRatFunc_div, p1OfRatFunc_C, p1OfRatFunc_sub, p1OfRatFunc_X,
              p1OfRatFunc_C, (p1Point b).ord_div ((map_ne_zero _).mpr hda)
                (p1X_sub_C_ne_zero a), Place.ord_algebraMap]
            rcases eq_or_ne b a with rfl | hba
            · rw [ord_p1X_sub_C_p1Point]; omega
            · rw [ord_p1X_sub_C_p1Point_of_ne hba]; omega
          rw [kord_smul_p1Dx_p1Point hη b, ← ord_p1OfRatFunc_p1Point b]; omega
      have hdeg_nn : 0 ≤ Divisor.degree (kdiv hη) := by
        rw [Divisor.degree_eq_sum_support]
        refine Finset.sum_nonneg fun P _ ↦ mul_nonneg ?_ (Int.natCast_nonneg _)
        change 0 ≤ (kdiv hη).coeff P; rw [coeff_kdiv]
        have hge := hge_neg_one P; by_contra hlt
        have hord : kord hη P = -1 := by omega
        refine kres_ne_zero_of_kord_eq_neg_one hη hord ?_
        rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
        · have hsum := finsum_kres_eq_zero (p1OfRatFunc (f - g) • p1Dx C)
          rwa [finsum_eq_single _ (p1Infty C) fun Q hQ ↦ (eq_p1Infty_or_exists_eq_p1Point Q).elim
            (fun h ↦ absurd h hQ) (fun ⟨b, hb⟩ ↦ hb ▸ hkres_pt b)] at hsum
        · exact hkres_pt b
      rw [degree_kdiv hη, genus_projectiveLineCurve] at hdeg_nn; omega
    have hS_ne : S.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; dsimp [g] at hf_eq
      exact hf (by rwa [hemp, Finset.sum_empty] at hf_eq)
    choose m hm_ne hm_eq using
      fun a (ha : a ∈ S) ↦ hres_simp (p1Point a) (Finset.mem_preimage.mp ha)
    refine ⟨Units.mk0 c₀ hc₀, S, fun a ↦ if ha : a ∈ S then m a ha else 0, hS_ne,
      fun a ha ↦ by simpa [ha] using hm_ne a ha, ?_⟩
    rw [hf_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    dsimp only; split_ifs
    rw [show d a = c₀ * (m a ha : C) from hm_eq a ha, map_mul, mul_div_assoc, Units.val_mk0]
  · rintro ⟨c, S, m, _, _, rfl⟩
    let h : RatFunc C := ∏ a ∈ S, (RatFunc.X - RatFunc.C a) ^ (m a)
    refine (isExponentialType_iff _).mpr ⟨p1OfRatFunc h, (c⁻¹ : Cˣ).1,
      p1OfRatFunc_ne_zero (Finset.prod_ne_zero_iff.mpr fun a _ ↦
        zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero a)), c⁻¹.ne_zero, ?_⟩
    rw [D_p1OfRatFunc, smul_smul, ← p1OfRatFunc_C, ← p1OfRatFunc_mul, ← p1OfRatFunc_inv,
      ← p1OfRatFunc_mul, ← ratFunc_deriv_div_prod_X_sub_C S m]
    congr 2; rw [Units.val_inv_eq_inv_val, map_inv₀, mul_inv, inv_inv, div_eq_mul_inv]; ring

end CorollaryRatAut

/-- Counterexample showing the missing constant-coefficient case `ω = d dx` in
`NGADE.tex`, Corollary 3.4(i) (line 327). -/
theorem rat_aut_exact_new_constant_counterexample {C : Type*} [Field C] [IsAlgClosed C]
    [CharZero C] :
    IsExactType (p1Dx C) ∧ IsNew (p1Dx C) ∧
      ¬ ∃ c d : C, (1 : RatFunc C) = RatFunc.C d / (RatFunc.X - RatFunc.C c) ^ 2 := by
  have hexnew := (isExactType_and_isNew_p1_iff (C := C) one_ne_zero).mpr (Or.inl ⟨1, by simp⟩)
  rw [← show (p1Dx C : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]) =
    p1OfRatFunc (1 : RatFunc C) • p1Dx C by rw [p1OfRatFunc_one, one_smul]] at hexnew
  refine ⟨hexnew.1, hexnew.2, fun ⟨c, d, h⟩ ↦ ?_⟩
  have hmul : (RatFunc.X - RatFunc.C c : RatFunc C) ^ 2 = RatFunc.C d := by
    simpa [one_mul] using (eq_div_iff (pow_ne_zero 2 (TauCeti.RatFunc.X_sub_C_ne_zero c))).mp h
  have hdeg := congrArg RatFunc.intDegree hmul
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, ← map_pow,
    RatFunc.intDegree_polynomial, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    RatFunc.intDegree_C] at hdeg; omega

section BranchDataRealizability

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Every degree-`2` abstract branch data is realizable over `C` (`NGADE.tex`, Section 2.1). -/
theorem branchData_degree_two_isRealizable (D : AbstractBranchData) (hdeg : D.degree = 2) :
    D.IsRealizable C := by
  have hfib : ∀ i, D.fiberSizes i = 1 := fun i ↦ by
    obtain ⟨j₀, hj₀⟩ := D.exists_one_lt_partition i; by_contra hne
    have h2 : 2 ≤ D.fiberSizes i := by have := D.one_le_fiberSizes i; omega
    obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]; omega :
      0 < (Finset.univ.erase j₀).card)
    have := Finset.add_sum_erase Finset.univ (D.partitions i) (Finset.mem_univ j₀)
    have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (D.partitions i j)) hj₁
    have := D.sum_partitions i; have := D.one_le_partitions i j₁; omega
  have hbc : D.branchCount = branchDataTwoTwo.branchCount := by
    have hrh := D.riemann_hurwitz
    have hsum1 : ∑ i : Fin D.branchCount, (D.fiberSizes i : ℤ) = D.branchCount := by simp [hfib]
    rw [hsum1, hdeg] at hrh; rw [show branchDataTwoTwo.branchCount = 2 from rfl]; omega
  obtain ⟨φ, hreal₂⟩ :=
    (AbstractBranchData.isRealizable_iff C branchDataTwoTwo).mp branchDataTwoTwo_isRealizable
  obtain ⟨hdeg₂, b₂, hb₂_inj, hb₂_iff, hfib₂⟩ :=
    (AbstractBranchData.realizes_iff branchDataTwoTwo φ).mp hreal₂
  refine (AbstractBranchData.isRealizable_iff C D).mpr ⟨φ,
    (AbstractBranchData.realizes_iff D φ).mpr ⟨hdeg₂.trans hdeg.symm,
      fun i ↦ b₂ (finCongr hbc i), hb₂_inj.comp (finCongr hbc).injective,
      fun Q ↦ by rw [hb₂_iff]; exact ⟨fun ⟨j, hj⟩ ↦ ⟨(finCongr hbc).symm j, by simpa using hj⟩,
        fun ⟨i, hi⟩ ↦ ⟨finCongr hbc i, hi⟩⟩,
      fun i ↦ by
        obtain ⟨e, he⟩ := hfib₂ (finCongr hbc i)
        refine ⟨(finCongr ((hfib i).trans
          (rfl : 1 = branchDataTwoTwo.fiberSizes (finCongr hbc i)))).trans e, fun j ↦ ?_⟩
        change ramificationIndex φ (e (finCongr _ j)).1 = D.partitions i j
        have hsum := D.sum_partitions i
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ absurd (by have := hfib i; ext; omega) hkj)
          (fun h ↦ absurd (Finset.mem_univ j) h), hdeg] at hsum; rw [he, hsum]; rfl⟩⟩

omit [IsAlgClosed C] [CharZero C] in
private theorem place_map_inj {K' L' : Type*} [Field K'] [Field L'] [Algebra C K'] [Algebra C L']
    (e : K' ≃ₐ[C] L') : Function.Injective (Place.map e) := fun _ _ h ↦
  (Place.mapEquiv e).injective (by rw [Place.mapEquiv_apply, Place.mapEquiv_apply]; exact h)

omit [CharZero C] in
private theorem exists_algEquiv_two_places
    {P₀ P₁ : Place C (projectiveLineCurve C).toScheme.functionField} (hP₀₁ : P₀ ≠ P₁) :
    ∃ ψ : (projectiveLineCurve C).toScheme.functionField ≃ₐ[C] RatFunc C,
      P₀.map ψ = Place.infty C ∧
      P₁.map ψ = Place.adicOfIrreducible (Polynomial.irreducible_X (R := C)) := by
  have hdeg : ∀ P : Place C (projectiveLineCurve C).toScheme.functionField,
      (P.map (p1EquivRatFunc C)).degree = 1 := fun P ↦ by
    rw [Place.degree_map, placeDegree_eq_one]
  have hR₀₁ : P₀.map (p1EquivRatFunc C) ≠ P₁.map (p1EquivRatFunc C) :=
    (place_map_inj (p1EquivRatFunc C)).ne hP₀₁
  have hint : ∀ x : C, (RatFunc.X - RatFunc.C x).intDegree = 1 := fun x ↦ by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
      RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C]; norm_num
  have hne_ord : ∀ x y : C, x ≠ y →
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C x)).ord
        (RatFunc.X - RatFunc.C y) = 0 := fun x y hxy ↦
    Place.ord_X_sub_C_eq_zero_of_ne y (fun h ↦ hxy (Place.adicOfIrreducible_X_sub_C_injective h))
      (Place.adicOfIrreducible_ne_infty _)
  have hσ : ∃ σ : RatFunc C ≃ₐ[C] RatFunc C,
      (P₀.map (p1EquivRatFunc C)).ord (σ RatFunc.X) = -1 ∧
      (P₁.map (p1EquivRatFunc C)).ord (σ RatFunc.X) = 1 := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (hdeg P₀) with h₀ | ⟨a, h₀⟩
    · rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (hdeg P₁) with h₁ | ⟨b, h₁⟩
      · exact absurd (h₀.trans h₁.symm) hR₀₁
      · let σ : RatFunc C ≃ₐ[C] RatFunc C :=
          RatFunc.mobiusAutOf (a := 1) (b := -b) (c := 0) (d := 1) (by norm_num)
        have hσX : σ RatFunc.X = RatFunc.X - RatFunc.C b := by
          simp [σ, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def, sub_eq_add_neg]
        exact ⟨σ, by rw [hσX, h₀, Place.ord_infty, hint],
          by rw [hσX, h₁, Place.ord_adicOfIrreducible_X_sub_C_self]⟩
    · rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (hdeg P₁) with h₁ | ⟨b, h₁⟩
      · let σ : RatFunc C ≃ₐ[C] RatFunc C :=
          RatFunc.mobiusAutOf (a := 0) (b := 1) (c := 1) (d := -a) (by norm_num)
        have hσX : σ RatFunc.X = (RatFunc.X - RatFunc.C a)⁻¹ := by
          simp [σ, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def, sub_eq_add_neg]
        exact ⟨σ, by rw [hσX, h₀, Place.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self],
          by rw [hσX, h₁, Place.ord_inv, Place.ord_infty, hint]; norm_num⟩
      · have hab : a ≠ b := fun h ↦ hR₀₁ (by rw [h₀, h₁, h])
        let σ : RatFunc C ≃ₐ[C] RatFunc C :=
          RatFunc.mobiusAutOf (a := 1) (b := -b) (c := 1) (d := -a)
            (fun h ↦ hab (by linear_combination -h))
        have hσX : σ RatFunc.X = (RatFunc.X - RatFunc.C b) / (RatFunc.X - RatFunc.C a) := by
          simp [σ, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def, sub_eq_add_neg]
        exact ⟨σ, by rw [hσX, h₀, Place.ord_div _ (TauCeti.RatFunc.X_sub_C_ne_zero b)
              (TauCeti.RatFunc.X_sub_C_ne_zero a), Place.ord_adicOfIrreducible_X_sub_C_self,
            hne_ord a b hab, zero_sub],
          by rw [hσX, h₁, Place.ord_div _ (TauCeti.RatFunc.X_sub_C_ne_zero b)
              (TauCeti.RatFunc.X_sub_C_ne_zero a), Place.ord_adicOfIrreducible_X_sub_C_self,
            hne_ord b a hab.symm, sub_zero]⟩
  obtain ⟨σ, hord₀, hord₁⟩ := hσ; let ψ := (p1EquivRatFunc C).trans σ.symm
  have hordX : ∀ P : Place C (projectiveLineCurve C).toScheme.functionField,
      (P.map ψ).ord RatFunc.X = (P.map (p1EquivRatFunc C)).ord (σ RatFunc.X) := fun P ↦ by
    rw [Place.ord_map, Place.ord_map]; rfl
  refine ⟨ψ, ?_, Place.ord_X_pos_iff.mp (by rw [hordX, hord₁]; decide)⟩
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C
      (by rw [Place.degree_map, placeDegree_eq_one] : (P₀.map ψ).degree = 1) with h | ⟨a, ha⟩
  · exact h
  · have hge := (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
      ).mem_integers_iff_ord_nonneg.mp (Place.X_mem_integers_adicOfIrreducible _)
    rw [← ha, hordX, hord₀] at hge; omega

omit [IsAlgClosed C] [CharZero C] in
private theorem eq_C_leadingCoeff_mul_sq_of_ord_eq_two {p : C[X]} (hdeg : p.natDegree = 4)
    {a₀ a₁ : C} (ha : a₀ ≠ a₁)
    (hord₀ : (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a₀)).ord
      (algebraMap C[X] (RatFunc C) p) = 2)
    (hord₁ : (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a₁)).ord
      (algebraMap C[X] (RatFunc C) p) = 2) :
    ∃ q : C[X], q.Monic ∧ q.natDegree = 2 ∧ p = Polynomial.C p.leadingCoeff * q ^ 2 := by
  let q : C[X] := (Polynomial.X - Polynomial.C a₀) * (Polynomial.X - Polynomial.C a₁)
  have hq_monic : q.Monic := (Polynomial.monic_X_sub_C a₀).mul (Polynomial.monic_X_sub_C a₁)
  have hq_deg : q.natDegree = 2 := by
    rw [show q = (Polynomial.X - Polynomial.C a₀) * (Polynomial.X - Polynomial.C a₁) from rfl,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a₀) (Polynomial.X_sub_C_ne_zero a₁),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hdvd : ∀ a, (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
      (algebraMap C[X] (RatFunc C) p) = 2 → (Polynomial.X - Polynomial.C a) ^ 2 ∣ p := fun a h ↦
    by rw [Place.ord_adicOfIrreducible_algebraMap] at h
       exact (show multiplicity (Polynomial.X - Polynomial.C a) p = 2 by omega) ▸
         pow_multiplicity_dvd _ _
  have hcop : IsCoprime (Polynomial.X - Polynomial.C a₀) (Polynomial.X - Polynomial.C a₁) :=
    ⟨Polynomial.C (a₁ - a₀)⁻¹, -Polynomial.C (a₁ - a₀)⁻¹, by
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, show (Polynomial.X - Polynomial.C a₀) -
          (Polynomial.X - Polynomial.C a₁) = Polynomial.C (a₁ - a₀) by rw [map_sub]; ring,
        ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr ha.symm), map_one]⟩
  obtain ⟨r, hr⟩ := (hcop.pow (m := 2) (n := 2)).mul_dvd (hdvd a₀ hord₀) (hdvd a₁ hord₁)
  have hqr : p = r * q ^ 2 := by rw [hr, mul_comm, mul_pow]
  have hr_deg : r.natDegree = 0 := by
    have hmul := congrArg Polynomial.natDegree hqr
    rw [Polynomial.natDegree_mul (fun hr0 ↦ by rw [hr0, zero_mul] at hqr; simp [hqr] at hdeg)
      (hq_monic.pow 2).ne_zero, hdeg, Polynomial.natDegree_pow, hq_deg] at hmul; omega
  have hpr : p = Polynomial.C (r.coeff 0) * q ^ 2 := by
    rw [hqr, Polynomial.eq_C_of_natDegree_eq_zero hr_deg, Polynomial.coeff_C_zero]
  have hlc : p.leadingCoeff = r.coeff 0 := by
    rw [hpr, Polynomial.leadingCoeff_mul_monic (hq_monic.pow 2), Polynomial.leadingCoeff_C]
  exact ⟨q, hq_monic, hq_deg, hlc ▸ hpr⟩

/-- Non-realizability of the degree-`4` branch data `{{3, 1}, {2, 2}, {2, 2}}`
(`NGADE.tex`, Section 2.1, lines 190 and 195). -/
theorem branchDataFourThree_not_isRealizable : ¬ branchDataFourThree.IsRealizable C := by
  classical
  rw [AbstractBranchData.isRealizable_iff]; rintro ⟨φ, hreal⟩
  obtain ⟨-, b, hb_inj, -, hfib⟩ := (AbstractBranchData.realizes_iff _ _).mp hreal
  let K := (projectiveLineCurve C).toScheme.functionField
  let i₀ : Fin branchDataFourThree.branchCount := ⟨0, Nat.zero_lt_succ 2⟩
  let i₁ : Fin branchDataFourThree.branchCount := ⟨1, Nat.one_lt_succ_succ 1⟩
  let i₂ : Fin branchDataFourThree.branchCount := ⟨2, Nat.lt_succ_self 2⟩
  let Q₀ := b i₀; let Q₁ := b i₁; let Q₂ := b i₂
  have hQ₀₁ : Q₀ ≠ Q₁ := hb_inj.ne (fun h ↦ absurd (congrArg Fin.val h) (by decide))
  have hQ₀₂ : Q₀ ≠ Q₂ := hb_inj.ne (fun h ↦ absurd (congrArg Fin.val h) (by decide))
  have hQ₁₂ : Q₁ ≠ Q₂ := hb_inj.ne (fun h ↦ absurd (congrArg Fin.val h) (by decide))
  obtain ⟨e₀', he₀'⟩ := hfib i₀; obtain ⟨e₁', he₁'⟩ := hfib i₁; obtain ⟨e₂', he₂'⟩ := hfib i₂
  let mkE {i} (e' : Fin (branchDataFourThree.fiberSizes i) ≃ ↥(fiberPlaces φ (b i)))
      (h : 2 = branchDataFourThree.fiberSizes i) := (finCongr h).trans e'
  let e₀ := mkE e₀' rfl; let e₁ := mkE e₁' rfl; let e₂ := mkE e₂' rfl
  have he₀ : ∀ j : Fin 2, ramificationIndex φ (e₀ j).1 = ![3, 1] j := fun j ↦ by
    fin_cases j <;> [exact he₀' ⟨0, by decide⟩; exact he₀' ⟨1, by decide⟩]
  have he₁ : ∀ j : Fin 2, ramificationIndex φ (e₁ j).1 = 2 := fun j ↦ by
    fin_cases j <;> [exact he₁' ⟨0, by decide⟩; exact he₁' ⟨1, by decide⟩]
  have he₂ : ∀ j : Fin 2, ramificationIndex φ (e₂ j).1 = 2 := fun j ↦ by
    fin_cases j <;> [exact he₂' ⟨0, by decide⟩; exact he₂' ⟨1, by decide⟩]
  let P₀ := (e₀ 0).1; let P₁ := (e₀ 1).1
  have hP₀₁ : P₀ ≠ P₁ := fun h ↦ absurd (e₀.injective (Subtype.ext h)) (by decide)
  have hfib_Q₀ : ∀ P ∈ fiberPlaces φ Q₀, P = P₀ ∨ P = P₁ := fun P hP ↦ by
    obtain ⟨j, hj⟩ := e₀.surjective ⟨P, hP⟩; fin_cases j <;>
      [exact Or.inl (congrArg Subtype.val hj).symm; exact Or.inr (congrArg Subtype.val hj).symm]
  obtain ⟨τ₀, hQ₀_τ₀, hQ₁_τ₀⟩ := exists_algEquiv_two_places hQ₀₁
  obtain ⟨c, hc_ne, hQ₂_τ₀⟩ : ∃ c : C, c ≠ 0 ∧
      Q₂.map τ₀ = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C c) := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (by
        rw [Place.degree_map, placeDegree_eq_one] : (Q₂.map τ₀).degree = 1) with h | ⟨c, hc⟩
    · exact absurd (place_map_inj τ₀ (h.trans hQ₀_τ₀.symm)) hQ₀₂.symm
    · exact ⟨c, fun hc0 ↦ hQ₁₂.symm (place_map_inj τ₀ (by
        subst hc0; rw [hc, hQ₁_τ₀]
        exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by simp))), hc⟩
  let σc : RatFunc C ≃ₐ[C] RatFunc C :=
    RatFunc.mobiusAutOf (a := c⁻¹) (b := 0) (c := 0) (d := 1) (by simp [hc_ne])
  have hσc_X : σc RatFunc.X = RatFunc.C c⁻¹ * RatFunc.X := by
    simp [σc, RatFunc.mobiusAutOf_X, RatFunc.mobiusOf_def]
  let τ : K ≃ₐ[C] RatFunc C := τ₀.trans σc.symm; let z : K := τ.symm RatFunc.X
  have hord_τ : ∀ (Q : Place C K) (r : RatFunc C),
      Q.ord (τ.symm r) = (Q.map τ₀).ord (σc r) := fun Q r ↦ by rw [Place.ord_map]; rfl
  have hord_C : ∀ (R : Place C (RatFunc C)) {u : C}, u ≠ 0 → ∀ {g : RatFunc C}, g ≠ 0 →
      R.ord (RatFunc.C u * g) = R.ord g := fun R u hu g hg ↦ by
    rw [R.ord_mul ((map_ne_zero _).mpr hu) hg, ← RatFunc.algebraMap_eq_C,
      Place.ord_algebraMap, zero_add]
  have hz_Q₀ : Q₀.ord z = -1 := by
    rw [show z = τ.symm RatFunc.X from rfl, hord_τ, hσc_X, hQ₀_τ₀,
      hord_C _ (inv_ne_zero hc_ne) RatFunc.X_ne_zero, Place.ord_infty, RatFunc.intDegree_X]
  have hz_Q₁ : Q₁.ord z = 1 := by
    rw [show z = τ.symm RatFunc.X from rfl, hord_τ, hσc_X, hQ₁_τ₀,
      hord_C _ (inv_ne_zero hc_ne) RatFunc.X_ne_zero, Place.ord_adicOfIrreducible_X_self]
  have hz_sub_Q₀ : Q₀.ord (z - 1) = -1 := by
    have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Place.ord_zero] at hz_Q₀; norm_num at hz_Q₀
    rw [sub_eq_add_neg, Q₀.ord_add_eq_min_of_ord_ne hz_ne (neg_ne_zero.mpr one_ne_zero)
      (by rw [hz_Q₀, Place.ord_neg, Place.ord_one]; decide), hz_Q₀, Place.ord_neg,
      Place.ord_one]; decide
  have hz_sub_Q₂ : Q₂.ord (z - 1) = 1 := by
    rw [show z - 1 = τ.symm (RatFunc.X - 1) by simp [z], hord_τ, map_sub, map_one, hσc_X,
      show RatFunc.C c⁻¹ * RatFunc.X - 1 = RatFunc.C c⁻¹ * (RatFunc.X - RatFunc.C c) by
        rw [mul_sub, ← map_mul, inv_mul_cancel₀ hc_ne, map_one],
      hQ₂_τ₀, hord_C _ (inv_ne_zero hc_ne) (TauCeti.RatFunc.X_sub_C_ne_zero c),
      Place.ord_adicOfIrreducible_X_sub_C_self]
  have hz_nn : ∀ Q, Q ≠ Q₀ → 0 ≤ Q.ord z := fun Q hQ₀ ↦ by
    rw [show z = τ.symm RatFunc.X from rfl, hord_τ, hσc_X]
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (by
        rw [Place.degree_map, placeDegree_eq_one] : (Q.map τ₀).degree = 1) with h | ⟨r, hr⟩
    · exact absurd (place_map_inj τ₀ (h.trans hQ₀_τ₀.symm)) hQ₀
    · rw [hr, hord_C _ (inv_ne_zero hc_ne) RatFunc.X_ne_zero]
      exact (Place.adicOfIrreducible _).mem_integers_iff_ord_nonneg.mp
        (Place.X_mem_integers_adicOfIrreducible _)
  obtain ⟨ψ, hP₀_ψ, hP₁_ψ⟩ := exists_algEquiv_two_places hP₀₁
  let f : RatFunc C := ψ (φ.hom.functionFieldAlgHom C z)
  have hord_f : ∀ P,
      (P.map ψ).ord f = (ramificationIndex φ P : ℤ) * (restrictPlace φ P).ord z := fun P ↦ by
    rw [show f = ψ (φ.hom.functionFieldAlgHom C z) from rfl,
      Place.ord_map, AlgEquiv.symm_apply_apply, ord_pullback_eq]
  have hord_f_sub : ∀ P, (P.map ψ).ord (f - 1) =
      (ramificationIndex φ P : ℤ) * (restrictPlace φ P).ord (z - 1) := fun P ↦ by
    rw [show f - 1 = ψ (φ.hom.functionFieldAlgHom C (z - 1)) by
        dsimp only [f]; rw [map_sub, map_one, map_sub, map_one],
      Place.ord_map, AlgEquiv.symm_apply_apply, ord_pullback_eq]
  have hnz : ∀ {g : RatFunc C} {w : K},
      (∀ P, (P.map ψ).ord g = (ramificationIndex φ P : ℤ) * (restrictPlace φ P).ord w) →
      Q₀.ord w = -1 → g ≠ 0 := fun hg hw h0 ↦ by
    have := hg P₀; rw [h0, Place.ord_zero, (mem_fiberPlaces_iff φ Q₀ P₀).mp (e₀ 0).2, hw] at this
    have := ramificationIndex_pos φ P₀; nlinarith
  have hf_ne : f ≠ 0 := hnz hord_f hz_Q₀; have hf_sub_ne : f - 1 ≠ 0 := hnz hord_f_sub hz_sub_Q₀
  have hpol : ∃ p : C[X], algebraMap C[X] (RatFunc C) p = RatFunc.X * f := by
    refine Place.forall_ord_adicOfIrreducible_nonneg_iff.mp fun q hq ↦ ?_
    let R := Place.adicOfIrreducible hq; let P := (Place.mapEquiv ψ).symm R
    have hPR : P.map ψ = R := by
      simpa only [Place.mapEquiv_apply] using (Place.mapEquiv ψ).apply_symm_apply R
    have hX_nn := R.mem_integers_iff_ord_nonneg.mp (Place.X_mem_integers_adicOfIrreducible hq)
    rw [R.ord_mul RatFunc.X_ne_zero hf_ne, ← hPR]
    by_cases hPP₀ : P = P₀
    · exact absurd (hPR.symm.trans (by rw [hPP₀, hP₀_ψ])) (Place.adicOfIrreducible_ne_infty hq)
    · by_cases hPP₁ : P = P₁
      · rw [hPP₁, hP₁_ψ, Place.ord_adicOfIrreducible_X_self, ← hP₁_ψ, hord_f, he₀ 1,
          (mem_fiberPlaces_iff φ Q₀ P₁).mp (e₀ 1).2, hz_Q₀]; norm_num
      · have hf_nn : 0 ≤ (P.map ψ).ord f := by
          rw [hord_f]
          exact mul_nonneg (Int.natCast_nonneg _)
            (hz_nn _ fun hQ ↦ (hfib_Q₀ P ((mem_fiberPlaces_iff φ Q₀ P).mpr hQ)).elim hPP₀ hPP₁)
        rw [← hPR] at hX_nn; omega
  obtain ⟨p, hp⟩ := hpol
  have hp_deg : p.natDegree = 4 := by
    have hord := (Place.infty C).ord_mul RatFunc.X_ne_zero hf_ne
    rw [← hp, Place.ord_infty, RatFunc.intDegree_polynomial, Place.ord_infty, RatFunc.intDegree_X,
      ← hP₀_ψ, hord_f, (mem_fiberPlaces_iff φ Q₀ P₀).mp (e₀ 0).2, hz_Q₀, he₀ 0] at hord
    dsimp at hord; omega
  have hfactor : ∀ {g : RatFunc C} (hg : g ≠ 0) {q : C[X]}
      (hq : algebraMap C[X] (RatFunc C) q = RatFunc.X * g) (hq_deg : q.natDegree = 4)
      {Q : Place C K} (hQ_ne : Q ≠ Q₀) (e : Fin 2 ≃ ↥(fiberPlaces φ Q))
      (he : ∀ j : Fin 2, ramificationIndex φ (e j).1 = 2)
      (hg_ord : ∀ P, restrictPlace φ P = Q → ramificationIndex φ P = 2 → (P.map ψ).ord g = 2),
      ∃ r : C[X], r.Monic ∧ r.natDegree = 2 ∧ q = Polynomial.C q.leadingCoeff * r ^ 2 := by
    intro g hg q hq hq_deg Q hQ_ne e he hg_ord
    have hpt : ∀ j : Fin 2, ∃ a : C, a ≠ 0 ∧
        (e j).1.map ψ = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := fun j ↦ by
      have hPQ₀ : restrictPlace φ (e j).1 ≠ Q₀ := by
        rw [(mem_fiberPlaces_iff φ Q (e j).1).mp (e j).2]; exact hQ_ne
      have hPP₀ : (e j).1 ≠ P₀ := fun h0 ↦
        hPQ₀ (by rw [h0]; exact (mem_fiberPlaces_iff φ Q₀ P₀).mp (e₀ 0).2)
      have hPP₁ : (e j).1 ≠ P₁ := fun h1 ↦
        hPQ₀ (by rw [h1]; exact (mem_fiberPlaces_iff φ Q₀ P₁).mp (e₀ 1).2)
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C (by
          rw [Place.degree_map, placeDegree_eq_one] : ((e j).1.map ψ).degree = 1) with
          h | ⟨a, ha⟩
      · exact absurd (place_map_inj ψ (h.trans hP₀_ψ.symm)) hPP₀
      · refine ⟨a, fun ha0 ↦ hPP₁ (place_map_inj ψ ?_), ha⟩
        subst ha0; rw [ha, hP₁_ψ]
        exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mpr (by simp)
    obtain ⟨a₀, ha₀_ne, ha₀_eq⟩ := hpt 0; obtain ⟨a₁, ha₁_ne, ha₁_eq⟩ := hpt 1
    have ha₀₁ : a₀ ≠ a₁ := fun h ↦ absurd (e.injective (Subtype.ext (place_map_inj ψ
      (show (e 0).1.map ψ = (e 1).1.map ψ by rw [ha₀_eq, h, ← ha₁_eq])))) (by decide)
    have hord_q : ∀ j a, a ≠ 0 →
        (e j).1.map ψ = Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) →
        (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord
          (algebraMap C[X] (RatFunc C) q) = 2 := fun j a ha_ne ha_eq ↦ by
      rw [hq, (Place.adicOfIrreducible _).ord_mul RatFunc.X_ne_zero hg,
        Place.ord_adicOfIrreducible_X, ite_eq_right_iff.mpr fun ⟨u, hu⟩ ↦ by
          have := congrArg (Polynomial.eval a) hu; simp at this; exact absurd this.symm ha_ne,
        zero_add, ← ha_eq, hg_ord _ ((mem_fiberPlaces_iff φ Q _).mp (e j).2) (he j)]
    exact eq_C_leadingCoeff_mul_sq_of_ord_eq_two hq_deg ha₀₁
      (hord_q 0 a₀ ha₀_ne ha₀_eq) (hord_q 1 a₁ ha₁_ne ha₁_eq)
  obtain ⟨q₁, hq₁_monic, hq₁_deg, hq₁_eq⟩ := hfactor hf_ne hp hp_deg hQ₀₁.symm e₁ he₁
    (fun P hP hram ↦ by rw [hord_f, hP, hz_Q₁, hram]; norm_num)
  have hpx_eq : algebraMap C[X] (RatFunc C) (p - Polynomial.X) = RatFunc.X * (f - 1) := by
    rw [map_sub, RatFunc.algebraMap_X, hp]; ring
  have hpx_deg : (p - Polynomial.X).natDegree = 4 :=
    (Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [hp_deg, Polynomial.natDegree_X]; decide)).trans hp_deg
  obtain ⟨q₂, hq₂_monic, hq₂_deg, hq₂_eq⟩ := hfactor hf_sub_ne hpx_eq hpx_deg hQ₀₂.symm e₂ he₂
    (fun P hP hram ↦ by rw [hord_f_sub, hP, hz_sub_Q₂, hram]; norm_num)
  have hlc_eq : (p - Polynomial.X).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hpx_deg, Polynomial.coeff_sub,
      Polynomial.coeff_X_of_ne_one (by decide), sub_zero, ← hp_deg]; rfl
  have hprod : Polynomial.C p.leadingCoeff * (q₁ - q₂) * (q₁ + q₂) = Polynomial.X := by
    rw [show Polynomial.C p.leadingCoeff * (q₁ - q₂) * (q₁ + q₂) =
        Polynomial.C p.leadingCoeff * q₁ ^ 2 - Polynomial.C p.leadingCoeff * q₂ ^ 2 by ring,
      ← hq₁_eq, ← hlc_eq, ← hq₂_eq]; ring
  have hsum_deg : 2 ≤ (q₁ + q₂).natDegree := Polynomial.le_natDegree_of_ne_zero (by
    rw [Polynomial.coeff_add, ← hq₁_deg, ← Polynomial.leadingCoeff, hq₁_monic.leadingCoeff,
      hq₁_deg, ← hq₂_deg, ← Polynomial.leadingCoeff, hq₂_monic.leadingCoeff]; norm_num)
  have hdeg_prod := congrArg Polynomial.natDegree hprod
  rw [Polynomial.natDegree_mul
      (fun h0 ↦ by rw [h0, zero_mul] at hprod; exact Polynomial.X_ne_zero hprod.symm)
    (Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < (q₁ + q₂).natDegree)),
    Polynomial.natDegree_X] at hdeg_prod; omega

end BranchDataRealizability

end Papers.arxiv_2408_00302
