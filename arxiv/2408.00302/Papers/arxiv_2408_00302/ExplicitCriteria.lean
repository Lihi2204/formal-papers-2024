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

import TauCeti.FieldTheory.RatFunc.PowerTower
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Explicit Criteria and Section 5.2 Examples for New and General Type 1-Forms

Formalizes `NGADE.tex` Section 5.2 (`arXiv:2408.00302`, lines 737–768) under standard Lean
axioms (in `NGADE.tex`, `Algorithm 5.1` uses a separate counter before `Examples 5.1–5.3`, so the
compiled labels are `Proposition 5.4`, `Example 5.5`, `Proposition 5.6`, and `Example 5.7`):

1. **Proposition 5.4 (declared as `proposition_5_5`)**: a general-type
   `1`-form with a single zero `P` such that `ord_P(ω) + 1` is prime is new.
2. **Example 5.5 (declared as `example_5_6_i`, `example_5_6_ii_counterexample`,
   `example_5_6_ii_repaired`, `example_5_6_iii`)**: `y' = y^3 - y^2` and `y' = y/(y+1)`, the
   counterexample `y' = y^3` refuting `(a_2, a_3) ≠ (0, 0)` in `NGADE.tex:745`, the repaired
   criterion when `g(y) ≠ a_n y^n`, and `y' = y^n - 1` (`n ≥ 3`, `n - 1` prime).
3. **Proposition 5.6 (declared as `proposition_5_7`)**: a general-type
   `1`-form with two zeros of orders `1` and `m` such that `m + 1` and `m + 3` are prime is new.
4. **Example 5.7 (declared as `example_5_8_counterexample`, `example_5_8_repaired`)**:
   counterexample `y' = y(y^2 - 1)^2(y^2 - 4)^4` refuting the existential proper-divisor phrasing
   of `NGADE.tex:762`, and the repaired universal all-divisors criterion.

## Source correspondence

* `NGADE.tex` Section 5.2: Proposition 5.4 (lines 737–741, declared as `proposition_5_5`),
  Example 5.5 (lines 743–748, declared as `example_5_6_*`), Proposition 5.6 (lines 749–756,
  declared as `proposition_5_7`), and Example 5.7 (lines 757–768, declared as `example_5_8_*`).

## Formalization notes

* `NGADE.tex:745` (Example 5.5(ii)): `(a_2, a_3) ≠ (0, 0)` allows `y' = y^3` (`n = 3, a_2 = 0,
  a_3 = 1`, `n - 1 = 2` prime), whose form `dx / x^3 = d(-(2 x^2)⁻¹)` is exact and old
  (`example_5_6_ii_counterexample`). The repaired condition requires `a_k ≠ 0` for some
  `2 ≤ k < n` (`example_5_6_ii_repaired`).
* `NGADE.tex:762` (Example 5.7): requires only a single proper divisor `s` not dividing all `r_i`,
  allowing `y' = y(y^2 - 1)^2(y^2 - 4)^4` (`M = 12`, `s = 3 ∤ 2`) to pull back along `x ↦ x^2`
  (`example_5_8_counterexample`). Requiring the condition for all proper divisors `s` of `M`
  repairs the criterion (`example_5_8_repaired`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped Polynomial IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section PrivateHelpers

private theorem transcendental_X_sq (C : Type*) [Field C] :
    Transcendental C (RatFunc.X ^ 2 : RatFunc C) := by
  apply RatFunc.transcendental_of_ne_C; rintro ⟨c, hc⟩
  have hdeg := congrArg RatFunc.intDegree hc
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial,
    ← RatFunc.algebraMap_C, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_C] at hdeg; omega

private def sqRatFuncAlgHom (C : Type*) [Field C] : RatFunc C →ₐ[C] RatFunc C :=
  (IntermediateField.val _).comp
    (RatFunc.algEquivOfTranscendental
      (RatFunc.X ^ 2 : RatFunc C) (transcendental_X_sq C)).toAlgHom

private theorem sqRatFuncAlgHom_X (C : Type*) [Field C] :
    sqRatFuncAlgHom C RatFunc.X = RatFunc.X ^ 2 := by
  simp only [sqRatFuncAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    RatFunc.algEquivOfTranscendental_X, IntermediateField.coe_val]

private def sqP1Hom (C : Type*) [Field C] : projectiveLineCurve C ⟶ projectiveLineCurve C :=
  RegularProperCurveCat.homOfAlgHom
    ((p1EquivRatFunc C).symm.toAlgHom.comp ((sqRatFuncAlgHom C).comp (p1EquivRatFunc C).toAlgHom))

private theorem sqP1Hom_degree (C : Type*) [Field C] : (sqP1Hom C).degree = 2 := by
  rw [RegularProperCurveCat.Hom.degree_def, sqP1Hom,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
  set φ := (p1EquivRatFunc C).symm.toAlgHom.comp
    ((sqRatFuncAlgHom C).comp (p1EquivRatFunc C).toAlgHom)
  have hrange : (sqRatFuncAlgHom C).fieldRange =
      IntermediateField.adjoin C {(RatFunc.X : RatFunc C) ^ 2} :=
    le_antisymm (by rintro _ ⟨f, rfl⟩; exact ((RatFunc.algEquivOfTranscendental _ _) f).2)
      (IntermediateField.adjoin_simple_le_iff.mpr ⟨RatFunc.X, sqRatFuncAlgHom_X C⟩)
  have hmem : ∀ {x}, x ∈ φ.fieldRange ↔
      p1EquivRatFunc C x ∈ IntermediateField.adjoin C {(RatFunc.X : RatFunc C) ^ 2} :=
      fun {x} ↦ by
    rw [← hrange]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨p1EquivRatFunc C y,
        ((p1EquivRatFunc C).apply_symm_apply _).symm.trans (congrArg (p1EquivRatFunc C) hy)⟩,
      fun ⟨z, hz⟩ ↦ ⟨(p1EquivRatFunc C).symm z, (p1EquivRatFunc C).injective
        (((p1EquivRatFunc C).apply_symm_apply _).trans
          ((congrArg (sqRatFuncAlgHom C) ((p1EquivRatFunc C).apply_symm_apply z)).trans hz))⟩⟩
  rw [Algebra.finrank_eq_of_equiv_equiv
    ({ toFun := fun x ↦ ⟨p1EquivRatFunc C x.1, hmem.mp x.2⟩
       invFun := fun y ↦ ⟨(p1EquivRatFunc C).symm y.1,
         hmem.mpr (by simpa only [AlgEquiv.apply_symm_apply] using y.2)⟩
       left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
       right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) })
    (p1EquivRatFunc C).toRingEquiv (RingHom.ext fun _ ↦ rfl),
    TauCeti.RatFunc.finrank_adjoin_X_pow]

private theorem sqP1Hom_pullback_p1OfRatFunc {C : Type*} [Field C] (f : RatFunc C) :
    pullbackDifferential (sqP1Hom C) (p1OfRatFunc f • p1Dx C) =
      p1OfRatFunc (sqRatFuncAlgHom C f * (2 * RatFunc.X)) • p1Dx C := by
  have hp_f : (sqP1Hom C).hom.functionFieldAlgHom C (p1OfRatFunc f) =
      p1OfRatFunc (sqRatFuncAlgHom C f) := by
    rw [sqP1Hom, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    change (p1EquivRatFunc C).symm (sqRatFuncAlgHom C (p1EquivRatFunc C (p1OfRatFunc f))) = _
    rw [p1EquivRatFunc_p1OfRatFunc, p1OfRatFunc_def]
  have hp_dx : pullbackDifferential (sqP1Hom C) (p1Dx C) =
      p1OfRatFunc (2 * (RatFunc.X : RatFunc C)) • p1Dx C := by
    conv_lhs => rw [p1Dx_def]
    rw [pullbackDifferential_D, sqP1Hom, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    change D C _ ((p1EquivRatFunc C).symm (sqRatFuncAlgHom C (p1EquivRatFunc C (p1X C)))) = _
    rw [p1EquivRatFunc_p1X, sqRatFuncAlgHom_X, ← p1OfRatFunc_def, D_p1OfRatFunc]
    congr 2; rw [RatFunc.deriv_pow, RatFunc.deriv_X]; simp
  rw [pullbackDifferential_smul, hp_f, hp_dx, smul_smul, ← p1OfRatFunc_mul]

private theorem fiberPlaces_eq_singleton_of_subset {C : Type*} [Field C] [IsAlgClosed C]
    {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) {Q : Place C Y.toScheme.functionField}
    {P : Place C X.toScheme.functionField} (hsub : fiberPlaces φ Q ⊆ {P}) :
    fiberPlaces φ Q = {P} ∧ restrictPlace φ P = Q ∧ ramificationIndex φ P = φ.degree := by
  have hfib : fiberPlaces φ Q = {P} :=
    Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr <| by
      obtain ⟨P', hP'⟩ := fiberPlaces_nonempty φ Q
      exact (Finset.mem_singleton.mp (hsub hP')) ▸ hP')
  have hram := sum_ramificationIndex_fiberPlaces_eq_degree φ Q
  rw [hfib, Finset.sum_singleton] at hram
  exact ⟨hfib, (mem_fiberPlaces_iff φ Q P).mp (hfib ▸ Finset.mem_singleton_self P), hram⟩

private abbrev invPolyForm {C : Type*} [Field C] (p : C[X]) :
    Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  p1OfRatFunc (algebraMap C[X] (RatFunc C) p)⁻¹ • p1Dx C

private theorem invPolyForm_ne_zero {C : Type*} [Field C] {p : C[X]} (hp : p ≠ 0) :
    invPolyForm p ≠ 0 :=
  p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr (inv_ne_zero (RatFunc.algebraMap_ne_zero hp))

section InvPolyOrders
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem kord_invPolyForm_p1Point {p : C[X]} (hp : p ≠ 0) (a : C) :
    kord (invPolyForm_ne_zero hp) (p1Point a) = -(p.rootMultiplicity a : ℤ) := by
  classical
  rw [kord_smul_p1Dx_p1Point _ a, Place.ord_inv, Place.ord_adicOfIrreducible_algebraMap,
    Polynomial.rootMultiplicity_eq_multiplicity]
  simp [hp]

private theorem kord_invPolyForm_p1Infty {p : C[X]} (hp : p ≠ 0) :
    kord (invPolyForm_ne_zero hp) (p1Infty C) = (p.natDegree : ℤ) - 2 := by
  rw [kord_smul_p1Dx_p1Infty _, RatFunc.intDegree_inv, RatFunc.intDegree_polynomial]; ring

private theorem zerosFinset_invPolyForm {p : C[X]} (hp : p ≠ 0) (hdeg : 3 ≤ p.natDegree) :
    zerosFinset (invPolyForm_ne_zero hp) = {p1Infty C} := by
  ext P; rw [Finset.mem_singleton, mem_zerosFinset_iff]
  constructor
  · intro hpos; rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rfl
    · rw [kord_invPolyForm_p1Point hp a] at hpos; omega
  · rintro rfl; rw [kord_invPolyForm_p1Infty hp]; omega

private theorem kres_invPolyForm_of_rootMult_eq_one {p : C[X]} (hp : p ≠ 0) (a : C)
    (hm : p.rootMultiplicity a = 1) :
    kres (p1Point a) (invPolyForm p) = (p.derivative.eval a)⁻¹ := by
  have hroot : p.IsRoot a := (Polynomial.rootMultiplicity_pos hp).mp (by omega)
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hq_eval : q.eval a = p.derivative.eval a := by
    have hd := congrArg (Polynomial.eval a ∘ Polynomial.derivative) hq
    simp only [Function.comp_apply, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hd
    rw [sub_self, zero_mul, add_zero] at hd
    exact hd.symm
  have hq_ne : q.eval a ≠ 0 := fun h0 ↦ by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr h0
    have := (Polynomial.le_rootMultiplicity_iff hp (n := 2)).mpr ⟨r, by rw [hq, hr]; ring⟩; omega
  let c := (p.derivative.eval a)⁻¹
  have hrem_root : (1 - Polynomial.C c * q).IsRoot a := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, c, ← hq_eval]; rw [inv_mul_cancel₀ hq_ne, sub_self]
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hrem_root
  have hQ_ne : (algebraMap C[X] (RatFunc C) q : RatFunc C) ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h0 ↦ hq_ne (by rw [h0, Polynomial.eval_zero])
  have hx_ne : (RatFunc.X - RatFunc.C a : RatFunc C) ≠ 0 := TauCeti.RatFunc.X_sub_C_ne_zero a
  have hdecomp : (algebraMap C[X] (RatFunc C) p : RatFunc C)⁻¹ =
      RatFunc.C c / (RatFunc.X - RatFunc.C a) +
      algebraMap C[X] (RatFunc C) r / algebraMap C[X] (RatFunc C) q := by
    have h1 : (1 : C[X]) = Polynomial.C c * q + (Polynomial.X - Polynomial.C a) * r := by
      have hsub := congrArg (Polynomial.C c * q + ·) hr
      simpa using hsub
    have h2 := congrArg (algebraMap C[X] (RatFunc C)) h1
    have hq_rat : (algebraMap C[X] (RatFunc C) p : RatFunc C) =
        (RatFunc.X - RatFunc.C a) * algebraMap C[X] (RatFunc C) q := by
      rw [hq, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hq_rat]
    simp only [map_one, map_add, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      at h2
    field_simp [hx_ne, hQ_ne]
    rw [h2]; ring
  have hres_rem : kres (p1Point a) (p1OfRatFunc
      (algebraMap C[X] (RatFunc C) r / algebraMap C[X] (RatFunc C) q) • p1Dx C) = 0 := by
    by_cases hr0 : r = 0
    · rw [hr0, map_zero, zero_div, p1OfRatFunc_zero, zero_smul, kres_zero]
    have hω_rem : p1OfRatFunc
        (algebraMap C[X] (RatFunc C) r / algebraMap C[X] (RatFunc C) q) • p1Dx C ≠ 0 :=
      p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr
        (div_ne_zero (RatFunc.algebraMap_ne_zero hr0) hQ_ne)
    refine kres_eq_zero_of_nonneg_kord hω_rem ?_
    rw [kord_smul_p1Dx_p1Point hω_rem a, ← ord_p1OfRatFunc_p1Point a, p1OfRatFunc_div,
      (p1Point a).ord_div (p1OfRatFunc_ne_zero (RatFunc.algebraMap_ne_zero hr0))
        (p1OfRatFunc_ne_zero hQ_ne), ord_p1OfRatFunc_p1Point, ord_p1OfRatFunc_p1Point,
      Place.ord_adicOfIrreducible_algebraMap, Place.ord_adicOfIrreducible_algebraMap,
      multiplicity_eq_zero_of_not_dvd fun hd ↦ hq_ne (Polynomial.dvd_iff_isRoot.mp hd)]
    omega
  rw [invPolyForm, hdecomp, p1OfRatFunc_add, add_smul, kres_add,
    kres_C_div_X_sub_C_p1Point_self, hres_rem, add_zero]

private theorem isGeneralType_of_higherPole_and_not_exact {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) {P : Place C X.toScheme.functionField}
    (hP : P ∈ higherPolesFinset hω) (hnot_ex : ¬ IsExactType ω) : IsGeneralType ω := by
  refine (isGeneralType_iff ω).mpr ⟨hω, hnot_ex,
    fun hexp ↦ Finset.notMem_empty P ((key_proposition_exponential hexp hω).2.1 ▸ hP),
    fun hweier ↦ ?_⟩
  have := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hweier) hω P
  rw [mem_higherPolesFinset_iff] at hP; omega

omit [IsAlgClosed C] in
private theorem coeff_deriv_mul {A B : C[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hpos : 0 < A.natDegree) :
    (A.derivative * B).coeff (A.natDegree + B.natDegree - 1) =
      (A.natDegree : C) * A.leadingCoeff * B.leadingCoeff := by
  have hAd_c : A.derivative.coeff (A.natDegree - 1) = (A.natDegree : C) * A.leadingCoeff := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpos, Polynomial.leadingCoeff, mul_comm]
    congr 1; exact_mod_cast Nat.sub_add_cancel hpos
  have hAd_ne : A.derivative ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hAd_c
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (Polynomial.leadingCoeff_ne_zero.mpr hA)
      hAd_c.symm
  have hAd_deg : A.derivative.natDegree = A.natDegree - 1 :=
    le_antisymm (Polynomial.natDegree_derivative_le A) (Polynomial.le_natDegree_of_ne_zero (by
      rw [hAd_c]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne')
        (Polynomial.leadingCoeff_ne_zero.mpr hA)))
  rw [show A.natDegree + B.natDegree - 1 = (A.derivative * B).natDegree by
      rw [Polynomial.natDegree_mul hAd_ne hB, hAd_deg]; omega,
    ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff,
    hAd_deg, hAd_c]

omit [IsAlgClosed C] in
private theorem natDegree_deriv_mul_sub {A B : C[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (hne : A.natDegree ≠ B.natDegree) :
    (A.derivative * B - A * B.derivative).natDegree = A.natDegree + B.natDegree - 1 := by
  have hleA : (A.derivative * B).natDegree ≤ A.natDegree + B.natDegree - 1 := by
    rcases eq_or_ne A.natDegree 0 with h0 | _
    · simp [Polynomial.derivative_of_natDegree_zero h0]
    · exact Polynomial.natDegree_mul_le.trans
        (by have := Polynomial.natDegree_derivative_le A; omega)
  have hleB : (A * B.derivative).natDegree ≤ A.natDegree + B.natDegree - 1 := by
    rcases eq_or_ne B.natDegree 0 with h0 | _
    · simp [Polynomial.derivative_of_natDegree_zero h0]
    · exact Polynomial.natDegree_mul_le.trans
        (by have := Polynomial.natDegree_derivative_le B; omega)
  refine le_antisymm ((Polynomial.natDegree_sub_le _ _).trans (max_le hleA hleB))
    (Polynomial.le_natDegree_of_ne_zero ?_)
  have hcA : (A.derivative * B).coeff (A.natDegree + B.natDegree - 1) =
      (A.natDegree : C) * A.leadingCoeff * B.leadingCoeff := by
    rcases eq_or_ne A.natDegree 0 with h0 | hpos
    · simp [Polynomial.derivative_of_natDegree_zero h0, h0]
    · exact coeff_deriv_mul hA hB (Nat.pos_of_ne_zero hpos)
  have hcB : (A * B.derivative).coeff (A.natDegree + B.natDegree - 1) =
      (B.natDegree : C) * A.leadingCoeff * B.leadingCoeff := by
    rcases eq_or_ne B.natDegree 0 with h0 | hpos
    · simp [Polynomial.derivative_of_natDegree_zero h0, h0]
    · rw [mul_comm A, add_comm A.natDegree]
      exact (coeff_deriv_mul hB hA (Nat.pos_of_ne_zero hpos)).trans (by ring)
  rw [Polynomial.coeff_sub, hcA, hcB,
    show (A.natDegree : C) * A.leadingCoeff * B.leadingCoeff -
        (B.natDegree : C) * A.leadingCoeff * B.leadingCoeff =
      ((A.natDegree : C) - (B.natDegree : C)) * A.leadingCoeff * B.leadingCoeff by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
    (Polynomial.leadingCoeff_ne_zero.mpr hA)) (Polynomial.leadingCoeff_ne_zero.mpr hB)

private theorem not_isExactType_invPolyForm_of_root_zero {p : C[X]} (hp : p ≠ 0)
    (hdeg : 3 ≤ p.natDegree) (h0 : p.IsRoot 0) (hndvd : ¬ Polynomial.X ^ p.natDegree ∣ p) :
    ¬ IsExactType (invPolyForm p) := by
  classical
  intro hex; obtain ⟨h, hh⟩ := (isExactType_iff _).mp hex
  set f := p1EquivRatFunc C h
  have hderiv : RatFunc.deriv f = (algebraMap C[X] (RatFunc C) p)⁻¹ := by
    have hd : p1OfRatFunc (RatFunc.deriv f) • p1Dx C =
        p1OfRatFunc (algebraMap C[X] (RatFunc C) p)⁻¹ • p1Dx C := by
      rw [← D_p1OfRatFunc, p1OfRatFunc_p1EquivRatFunc, ← hh]
    exact (p1_omega_eq_smul_p1Dx _).unique hd.symm rfl
  let u := f.num; let v := f.denom; let w : C[X] := u.derivative * v - u * v.derivative
  have hv : v ≠ 0 := f.denom_ne_zero
  have hwp : w * p = v ^ 2 := by
    rw [RatFunc.deriv_def, map_sub, map_mul, map_mul, map_pow] at hderiv
    have hV : (algebraMap C[X] (RatFunc C) v) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (RatFunc.algebraMap_ne_zero hv)
    have hP : algebraMap C[X] (RatFunc C) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
    have hrat : algebraMap C[X] (RatFunc C) (w * p) = algebraMap C[X] (RatFunc C) (v ^ 2) := by
      rw [map_mul, map_pow]; dsimp only [w, u, v]; rw [map_sub, map_mul, map_mul]
      calc ((algebraMap C[X] (RatFunc C) f.num.derivative *
              algebraMap C[X] (RatFunc C) f.denom -
            algebraMap C[X] (RatFunc C) f.num *
              algebraMap C[X] (RatFunc C) f.denom.derivative) *
            algebraMap C[X] (RatFunc C) p)
          = ((algebraMap C[X] (RatFunc C) f.num.derivative *
                algebraMap C[X] (RatFunc C) f.denom -
              algebraMap C[X] (RatFunc C) f.num *
                algebraMap C[X] (RatFunc C) f.denom.derivative) /
              (algebraMap C[X] (RatFunc C) f.denom) ^ 2) *
              (algebraMap C[X] (RatFunc C) f.denom) ^ 2 *
              algebraMap C[X] (RatFunc C) p := by rw [div_mul_cancel₀ _ hV]
        _ = (algebraMap C[X] (RatFunc C) p)⁻¹ * (algebraMap C[X] (RatFunc C) f.denom) ^ 2 *
              algebraMap C[X] (RatFunc C) p := by rw [hderiv]
        _ = (algebraMap C[X] (RatFunc C) f.denom) ^ 2 := by
            rw [mul_comm _ ((algebraMap C[X] (RatFunc C) f.denom) ^ 2), mul_assoc,
              inv_mul_cancel₀ hP, mul_one]
    exact RatFunc.algebraMap_injective C hrat
  have hw0 : w ≠ 0 := fun h0' ↦ pow_ne_zero 2 hv (by rw [← hwp, h0', zero_mul])
  have hu_le : u.natDegree ≤ v.natDegree := by
    by_contra! hlt
    have hw_deg := natDegree_deriv_mul_sub (Polynomial.ne_zero_of_natDegree_gt (by omega))
      hv hlt.ne'
    have hd := congrArg Polynomial.natDegree hwp
    rw [Polynomial.natDegree_mul hw0 hp, Polynomial.natDegree_pow, hw_deg] at hd; omega
  have hv_pos : 0 < v.natDegree := by
    by_contra! h0'; have hv0 : v.natDegree = 0 := by omega
    have hu0 : u.natDegree = 0 := by omega
    exact hw0 (by dsimp only [w]; rw [Polynomial.derivative_of_natDegree_zero hu0,
      Polynomial.derivative_of_natDegree_zero hv0]; simp)
  let c : C := u.coeff v.natDegree / v.leadingCoeff
  let u₀ : C[X] := u - Polynomial.C c * v
  have hw_eq : w = u₀.derivative * v - u₀ * v.derivative := by
    dsimp only [w, u₀]; rw [Polynomial.derivative_sub, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add]; ring
  have hu₀_ne : u₀ ≠ 0 := fun h0' ↦
    hw0 (by rw [hw_eq, h0', zero_mul, Polynomial.derivative_zero, zero_mul, sub_self])
  have hu₀_lt : u₀.natDegree < v.natDegree := by
    refine (Polynomial.natDegree_lt_iff_degree_lt hu₀_ne).mpr
      ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun m hm ↦ ?_)
    dsimp only [u₀, c]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [← Polynomial.leadingCoeff, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hv),
        sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero, sub_zero]
  have hcop₀ : IsCoprime u₀ v := by
    obtain ⟨a, b, hab⟩ := f.isCoprime_num_denom
    exact ⟨a, b + a * Polynomial.C c, by dsimp only [u₀]; linear_combination hab⟩
  have hd_eq := congrArg Polynomial.natDegree hwp
  rw [Polynomial.natDegree_mul hw0 hp, Polynomial.natDegree_pow, hw_eq,
    natDegree_deriv_mul_sub hu₀_ne hv hu₀_lt.ne] at hd_eq
  have hvd_ne : v.derivative ≠ 0 := fun h0' ↦ by
    have := congrArg (fun q : C[X] ↦ q.coeff (v.natDegree - 1)) h0'
    have hcast : ((v.natDegree - 1 : ℕ) : C) + 1 = (v.natDegree : C) := by
      exact_mod_cast Nat.sub_add_cancel hv_pos
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, Nat.sub_add_cancel hv_pos,
      ← Polynomial.leadingCoeff, hcast] at this
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hv)
      (Nat.cast_ne_zero.mpr hv_pos.ne') this
  have hmult : ∀ r ∈ v.roots.toFinset, p.rootMultiplicity r = v.rootMultiplicity r + 1 := by
    intro r hr
    have hr_root : v.IsRoot r := (Polynomial.mem_roots hv).mp (Multiset.mem_toFinset.mp hr)
    have hk_pos : 1 ≤ v.rootMultiplicity r := (Polynomial.rootMultiplicity_pos hv).mpr hr_root
    set k := v.rootMultiplicity r
    have hvd_m : v.derivative.rootMultiplicity r = k - 1 :=
      Polynomial.derivative_rootMultiplicity_of_root hr_root
    have hu₀_nr : ¬ u₀.IsRoot r := fun h0' ↦ Polynomial.not_isUnit_X_sub_C r
      (hcop₀.isUnit_of_dvd' (Polynomial.dvd_iff_isRoot.mpr h0')
        (Polynomial.dvd_iff_isRoot.mpr hr_root))
    have hd_lo : (Polynomial.X - Polynomial.C r) ^ (k - 1) ∣ w := by
      rw [hw_eq]; exact dvd_sub
        (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega)).trans
          (Polynomial.pow_rootMultiplicity_dvd v r)) _)
        (dvd_mul_of_dvd_right (hvd_m ▸ Polynomial.pow_rootMultiplicity_dvd v.derivative r) _)
    have hd_hi : ¬ (Polynomial.X - Polynomial.C r) ^ k ∣ w := fun hd ↦ by
      have hdv : (Polynomial.X - Polynomial.C r) ^ k ∣ u₀.derivative * v :=
        dvd_mul_of_dvd_right (Polynomial.pow_rootMultiplicity_dvd v r) _
      have hle := (Polynomial.le_rootMultiplicity_iff (mul_ne_zero hu₀_ne hvd_ne)).mpr
        ((dvd_sub_right hdv).mp (hw_eq ▸ hd))
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hu₀_ne hvd_ne),
        Polynomial.rootMultiplicity_eq_zero hu₀_nr, hvd_m, zero_add] at hle; omega
    have hw_m : w.rootMultiplicity r = k - 1 := by
      have h1 := (Polynomial.le_rootMultiplicity_iff hw0).mpr hd_lo
      have h2 : ¬ k ≤ w.rootMultiplicity r :=
        fun hle ↦ hd_hi ((Polynomial.le_rootMultiplicity_iff hw0).mp hle)
      omega
    have hwp_m := congrArg (fun q : C[X] ↦ q.rootMultiplicity r) hwp
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hw0 hp), sq,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hv hv), hw_m] at hwp_m; omega
  have hsum_v : ∑ r ∈ v.roots.toFinset, v.rootMultiplicity r = v.natDegree := by
    rw [(IsAlgClosed.splits v).natDegree_eq_card_roots]
    simp_rw [← Polynomial.count_roots v]; exact Multiset.toFinset_sum_count_eq v.roots
  have hsum_p_le : ∑ r ∈ v.roots.toFinset, p.rootMultiplicity r ≤ p.natDegree := by
    have hsub : v.roots.toFinset ⊆ p.roots.toFinset := fun r hr ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, ← Polynomial.rootMultiplicity_pos hp]
      rw [hmult r hr]; omega
    calc ∑ r ∈ v.roots.toFinset, p.rootMultiplicity r
        ≤ ∑ r ∈ p.roots.toFinset, p.rootMultiplicity r := Finset.sum_le_sum_of_subset hsub
      _ = p.roots.card := by
          simp_rw [← Polynomial.count_roots p]; exact Multiset.toFinset_sum_count_eq p.roots
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hsum_eq : ∑ r ∈ v.roots.toFinset, p.rootMultiplicity r =
      v.natDegree + v.roots.toFinset.card := by
    simp [Finset.sum_congr rfl hmult, Finset.sum_add_distrib, hsum_v]
  have hcard_pos : 0 < v.roots.toFinset.card := by
    rw [Finset.card_pos, Multiset.toFinset_nonempty, ← Multiset.card_pos,
      ← (IsAlgClosed.splits v).natDegree_eq_card_roots]
    exact hv_pos
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp (le_antisymm (by omega) hcard_pos)
  have hvr₀ : v.rootMultiplicity r₀ = v.natDegree := by
    rw [← hsum_v, hr₀, Finset.sum_singleton]
  have hdvd_p : (Polynomial.X - Polynomial.C r₀) ^ p.natDegree ∣ p :=
    (Polynomial.le_rootMultiplicity_iff hp).mp
      (by rw [hmult r₀ (hr₀ ▸ Finset.mem_singleton_self r₀), hvr₀]; omega)
  have hr₀_zero : r₀ = 0 := by
    obtain ⟨q, hq⟩ := hdvd_p
    have hq_ne : q ≠ 0 := fun hq0 ↦ hp (by rw [hq, hq0, mul_zero])
    have hq_deg : q.natDegree = 0 := by
      have hm := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r₀)) hq_ne,
        Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at hm; omega
    have hq_ev : q.eval 0 ≠ 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, Polynomial.eval_C]
      exact fun hc ↦ hq_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero])
    have hev := congrArg (Polynomial.eval 0) hq
    rw [h0, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, zero_sub] at hev
    rcases mul_eq_zero.mp hev.symm with hpow | hq0
    · exact neg_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    · exact absurd hq0 hq_ev
  rw [hr₀_zero, map_zero, sub_zero] at hdvd_p
  exact hndvd hdvd_p

omit [IsAlgClosed C] [CharZero C] in
private theorem rat_pow_eq_one_cases {q : ℚ} {n : ℕ} (hn : 3 ≤ n) (hq : q ^ n = 1) :
    q = 1 ∨ q = -1 := by
  have h1 : |q| ^ n = 1 := by rw [← abs_pow, hq, abs_one]
  have hq_abs : |q| = 1 := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : |q| ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (abs_nonneg q) (by omega)
      rw [one_pow] at this; linarith
    · have : 1 ^ n < |q| ^ n := pow_lt_pow_left₀ hgt zero_le_one (by omega)
      rw [one_pow] at this; linarith
  exact (abs_eq zero_le_one).mp hq_abs

end InvPolyOrders

end PrivateHelpers

section PropositionsAndExamples

/-- **Proposition 5.4** (`NGADE.tex`, lines 737–741; declared as
`proposition_5_5`): a general-type `1`-form with a unique zero `P` of order `m` such that `m + 1`
is prime is new. -/
theorem proposition_5_5 {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hgen : IsGeneralType ω) (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1)
    {P : Place C X.toScheme.functionField} (hzeros : zerosFinset hω = {P})
    (hprime : Nat.Prime (kord hω P + 1).natAbs) : IsNew ω := by
  refine (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb hgen) hη
  obtain ⟨_, hres, hram⟩ := fiberPlaces_eq_singleton_of_subset φ
    (fun P' hP' ↦ hzeros ▸ fiberPlaces_subset_zerosFinset hpb hη hω hQ P' hP')
  have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
  rw [hres, hram] at hord
  have hnat : (kord hω P + 1).natAbs = φ.degree * (kord hη Q + 1).natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hord
  have hq2 : 2 ≤ (kord hη Q + 1).natAbs := by
    have := (mem_zerosFinset_iff hη Q).mp hQ; omega
  rcases (Nat.dvd_prime hprime).mp ⟨_, hnat⟩ with h1 | heq
  · omega
  · rw [heq] at hnat
    have : 1 * (kord hω P + 1).natAbs < 2 * (kord hω P + 1).natAbs := by
      have := hprime.pos; omega
    nlinarith

/-- **Example 5.5(i)** (`NGADE.tex:744`; declared as `example_5_6_i`): `y' = y^3 - y^2` and
`y' = y / (y + 1)` are new and of general type. -/
theorem example_5_6_i (C : Type*) [Field C] [IsAlgClosed C] [CharZero C] :
    let ω₁ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X : RatFunc C) ^ 3 - RatFunc.X ^ 2)⁻¹ • p1Dx C
    let ω₂ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (((RatFunc.X : RatFunc C) + 1) / RatFunc.X) • p1Dx C
    (IsNew ω₁ ∧ IsGeneralType ω₁) ∧ (IsNew ω₂ ∧ IsGeneralType ω₂) := by
  classical
  intro ω₁ ω₂
  have h1 : IsNew ω₁ ∧ IsGeneralType ω₁ := by
    let p : C[X] := Polynomial.X ^ 3 - Polynomial.X ^ 2
    have hp_eq : p = Polynomial.X ^ 2 * (Polynomial.X - 1) := by dsimp [p]; ring
    have hp_deg : p.natDegree = 3 := by
      rw [hp_eq, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero)
        (by simpa using Polynomial.X_sub_C_ne_zero (1 : C)), Polynomial.natDegree_pow,
        Polynomial.natDegree_X, ← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
    have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
    have hω₁ : ω₁ = invPolyForm p := by
      dsimp only [ω₁, invPolyForm, p]; simp only [map_sub, map_pow, RatFunc.algebraMap_X]
    have hω₁_ne : ω₁ ≠ 0 := hω₁ ▸ invPolyForm_ne_zero hp_ne
    have hfac_ne : (Polynomial.X : C[X]) ^ 2 * (Polynomial.X - 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)
        (by simpa using Polynomial.X_sub_C_ne_zero (1 : C))
    have hk0 : kord hω₁_ne (p1Point (0 : C)) = -2 := by
      rw [kord_congr hω₁ hω₁_ne (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 0,
        hp_eq, Polynomial.rootMultiplicity_mul hfac_ne,
        show (Polynomial.X ^ 2 : C[X]).rootMultiplicity 0 = 2 by
          simpa using Polynomial.rootMultiplicity_X_sub_C_pow (R := C) 0 2,
        Polynomial.rootMultiplicity_eq_zero (by simp)]; norm_num
    have hk1 : kord hω₁_ne (p1Point (1 : C)) = -1 := by
      rw [kord_congr hω₁ hω₁_ne (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 1,
        hp_eq, Polynomial.rootMultiplicity_mul hfac_ne,
        Polynomial.rootMultiplicity_eq_zero (by simp),
        show (Polynomial.X - 1 : C[X]).rootMultiplicity 1 = 1 by
          rw [← Polynomial.C_1, Polynomial.rootMultiplicity_X_sub_C]; simp]; norm_num
    have hgen : IsGeneralType ω₁ := isGeneralType_of_higherPole_of_simplePole hω₁_ne
      ⟨p1Point 0, (mem_higherPolesFinset_iff hω₁_ne _).mpr (by rw [hk0])⟩
      ⟨p1Point 1, (mem_simplePolesFinset_iff hω₁_ne _).mpr hk1⟩
    have hzeros : zerosFinset hω₁_ne = {p1Infty C} := by
      ext P; rw [mem_zerosFinset_iff, kord_congr hω₁ hω₁_ne (invPolyForm_ne_zero hp_ne),
        ← mem_zerosFinset_iff, zerosFinset_invPolyForm hp_ne (by rw [hp_deg])]
    have hkinf : kord hω₁_ne (p1Infty C) = 1 := by
      rw [kord_congr hω₁ hω₁_ne (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Infty hp_ne,
        hp_deg]; norm_num
    exact ⟨proposition_5_5 hgen hω₁_ne hzeros (by rw [hkinf]; exact Nat.prime_two), hgen⟩
  have h2 : IsNew ω₂ ∧ IsGeneralType ω₂ := by
    have hx_ne : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
    have hx1_ne : (RatFunc.X + 1 : RatFunc C) ≠ 0 := by
      simpa [sub_neg_eq_add] using TauCeti.RatFunc.X_sub_C_ne_zero (-1 : C)
    have hω₂ : ω₂ ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr (div_ne_zero hx1_ne hx_ne)
    have hsum_eq : p1X C + 1 = p1X C - algebraMap C _ (-1 : C) := by
      rw [map_neg, map_one, sub_neg_eq_add]
    have hpt_ord (a : C) : kord hω₂ (p1Point a) =
        (p1Point a).ord (p1X C + 1) - (p1Point a).ord (p1X C) := by
      rw [kord_smul_p1Dx_p1Point hω₂ a, ← ord_p1OfRatFunc_p1Point a, p1OfRatFunc_div,
        p1OfRatFunc_add, p1OfRatFunc_X, p1OfRatFunc_one,
        (p1Point a).ord_div (hsum_eq ▸ p1X_sub_C_ne_zero (-1 : C)) (p1X_ne_zero C)]
    have hkm1 : kord hω₂ (p1Point (-1 : C)) = 1 := by
      rw [hpt_ord (-1), hsum_eq, ord_p1X_sub_C_p1Point, ord_p1X_p1Point_of_ne_zero (by norm_num)]
      norm_num
    have hk0 : kord hω₂ (p1Point (0 : C)) = -1 := by
      rw [hpt_ord 0, hsum_eq, ord_p1X_sub_C_p1Point_of_ne (by norm_num), ord_p1X_p1Point_zero]
      norm_num
    have hkinf : kord hω₂ (p1Infty C) = -2 := by
      rw [kord_smul_p1Dx_p1Infty hω₂, RatFunc.intDegree_div hx1_ne hx_ne,
        show (RatFunc.X + 1 : RatFunc C) = algebraMap C[X] (RatFunc C) (Polynomial.X + 1) by
          simp [RatFunc.algebraMap_X],
        ← RatFunc.algebraMap_X, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
        show (Polynomial.X + 1 : C[X]) = Polynomial.X - Polynomial.C (-1 : C) by simp,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X]; norm_num
    have hgen : IsGeneralType ω₂ := isGeneralType_of_higherPole_of_simplePole hω₂
      ⟨p1Infty C, (mem_higherPolesFinset_iff hω₂ _).mpr (by rw [hkinf])⟩
      ⟨p1Point 0, (mem_simplePolesFinset_iff hω₂ _).mpr hk0⟩
    have hzeros : zerosFinset hω₂ = {p1Point (-1 : C)} := by
      ext P; rw [Finset.mem_singleton, mem_zerosFinset_iff]
      rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
      · rw [hkinf]; exact iff_of_false (by omega) (p1Infty_ne_p1Point _)
      · rw [hpt_ord a, hsum_eq]
        rcases eq_or_ne a (-1) with rfl | ham1
        · rw [ord_p1X_sub_C_p1Point, ord_p1X_p1Point_of_ne_zero (by norm_num)]
          exact iff_of_true (by norm_num) rfl
        · rcases eq_or_ne a 0 with rfl | ha0
          · rw [ord_p1X_sub_C_p1Point_of_ne (by norm_num), ord_p1X_p1Point_zero]
            exact iff_of_false (by omega) (p1Point_inj.ne.mpr (by norm_num))
          · rw [ord_p1X_sub_C_p1Point_of_ne ham1, ord_p1X_p1Point_of_ne_zero ha0]
            exact iff_of_false (by omega) (p1Point_inj.ne.mpr ham1)
    exact ⟨proposition_5_5 hgen hω₂ hzeros (by rw [hkm1]; exact Nat.prime_two), hgen⟩
  exact ⟨h1, h2⟩

/-- **Counterexample to `NGADE.tex:745` (`Example 5.5(ii)`, declared as
`example_5_6_ii_counterexample`)**: `y' = y^3` (`n = 3`, `a₂ = 0`, `a₃ = 1`, `(a₂, a₃) ≠ (0, 0)`,
`n - 1 = 2` prime) has `ω = dx / x^3 = d(-(2 x^2)⁻¹)`, which is exact and pulls back from
`(2 x^2)⁻¹ dx` along `x ↦ x^2`. -/
theorem example_5_6_ii_counterexample (C : Type*) [Field C] [CharZero C] :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X : RatFunc C) ^ 3)⁻¹ • p1Dx C
    IsExactType ω ∧ IsOld ω := by
  intro ω
  have hx : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
  have h2 : (RatFunc.C (2 : C) : RatFunc C) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
  have h2_eq : (RatFunc.C (2 : C) : RatFunc C) = 2 := by simp only [map_ofNat]
  have hex : IsExactType ω := by
    refine (isExactType_iff ω).mpr
      ⟨p1OfRatFunc (-((RatFunc.C (2 : C) * RatFunc.X ^ 2)⁻¹)), ?_⟩
    dsimp only [ω]; rw [D_p1OfRatFunc]; congr 2
    rw [RatFunc.deriv_neg, RatFunc.deriv_inv, RatFunc.deriv_mul, RatFunc.deriv_C, zero_mul,
      zero_add, RatFunc.deriv_pow, RatFunc.deriv_X, mul_one, h2_eq]
    simp only [Nat.cast_ofNat]
    field_simp [hx]; ring
  have hold : IsOld ω := by
    let η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (RatFunc.C (2 : C) * RatFunc.X ^ 2)⁻¹ • p1Dx C
    have hη : η ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr
      (inv_ne_zero (mul_ne_zero h2 (pow_ne_zero 2 hx)))
    refine (isOld_iff ω).mpr ⟨projectiveLineCurve C, sqP1Hom C, η, by rw [sqP1Hom_degree], hη, ?_⟩
    dsimp only [η, ω]
    rw [sqP1Hom_pullback_p1OfRatFunc, map_inv₀, map_mul, map_pow, ← RatFunc.algebraMap_eq_C,
      AlgHom.commutes, sqRatFuncAlgHom_X, RatFunc.algebraMap_eq_C, h2_eq]
    congr 2; field_simp [hx]
  exact ⟨hex, hold⟩

/-- **Repaired Example 5.5(ii)** (`NGADE.tex:745`; declared as `example_5_6_ii_repaired`): for
`3 ≤ n` with `n - 1` prime and `g(y) = ∑ k ∈ [2, n], a_k y^k` with `a_n ≠ 0` and `a_k ≠ 0` for some
`2 ≤ k < n`, `y' = g(y)` is new and of general type. -/
theorem example_5_6_ii_repaired {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (hn : 3 ≤ n) (hp : Nat.Prime (n - 1)) (a : ℕ → C) (han : a n ≠ 0)
    (hak : ∃ k ∈ Finset.Ico 2 n, a k ≠ 0) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (∑ k ∈ Finset.Icc 2 n, RatFunc.C (a k) * RatFunc.X ^ k)⁻¹ • p1Dx C
    IsNew ω ∧ IsGeneralType ω := by
  intro ω
  let p : C[X] := ∑ k ∈ Finset.Icc 2 n, Polynomial.C (a k) * Polynomial.X ^ k
  have hp_coeff (m : ℕ) (hm : m ∈ Finset.Icc 2 n) : p.coeff m = a m := by
    dsimp only [p]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single m (fun k _ hkm ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkm])
      (fun hnot ↦ absurd hm hnot), Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hp_deg : p.natDegree = n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow k).le.trans (Finset.mem_Icc.mp hk).2))
    (by rw [hp_coeff n (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]; exact han)
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hω_eq : ω = invPolyForm p := by
    dsimp only [ω, invPolyForm, p]
    simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hω : ω ≠ 0 := hω_eq ▸ invPolyForm_ne_zero hp_ne
  have hmult0 : 2 ≤ p.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hp_ne).mpr <| by
    simpa using Finset.dvd_sum fun k hk ↦
      dvd_mul_of_dvd_right (pow_dvd_pow _ (Finset.mem_Icc.mp hk).1) (Polynomial.C (a k))
  have hndvd_xn : ¬ Polynomial.X ^ p.natDegree ∣ p := fun hdvd ↦ by
    obtain ⟨k, hk, hak_ne⟩ := hak
    have h0 := (Polynomial.X_pow_dvd_iff.mp hdvd) k (by rw [hp_deg]; exact (Finset.mem_Ico.mp hk).2)
    rw [hp_coeff k (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hk).1,
      (Finset.mem_Ico.mp hk).2.le⟩)] at h0; exact hak_ne h0
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_and_not_exact hω
    ((mem_higherPolesFinset_iff hω _).mpr <| by
      rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 0]; omega)
    (hω_eq ▸ not_isExactType_invPolyForm_of_root_zero hp_ne (by rw [hp_deg]; omega)
      ((Polynomial.rootMultiplicity_pos hp_ne).mp (by omega)) hndvd_xn)
  have hzeros : zerosFinset hω = {p1Infty C} := by
    ext P; rw [mem_zerosFinset_iff, kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne),
      ← mem_zerosFinset_iff, zerosFinset_invPolyForm hp_ne (by rw [hp_deg]; omega)]
  have hkinf : kord hω (p1Infty C) = (n : ℤ) - 2 := by
    rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Infty hp_ne, hp_deg]
  exact ⟨proposition_5_5 hgen hω hzeros (by
    rw [hkinf]; simpa [show (n : ℤ) - 2 + 1 = ((n - 1 : ℕ) : ℤ) by omega] using hp), hgen⟩

/-- **Example 5.5(iii)** (`NGADE.tex:746`; declared as `example_5_6_iii`): for `3 ≤ n` with
`n - 1` prime, `y' = y^n - 1` is new and of general type. -/
theorem example_5_6_iii {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {n : ℕ} (hn : 3 ≤ n) (hp : Nat.Prime (n - 1)) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X : RatFunc C) ^ n - 1)⁻¹ • p1Dx C
    IsNew ω ∧ IsGeneralType ω := by
  classical
  intro ω
  let p : C[X] := Polynomial.X ^ n - 1
  have hp_deg : p.natDegree = n := by
    dsimp only [p]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; omega),
      Polynomial.natDegree_X_pow]
  have hp_ne : p ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  have hω_eq : ω = invPolyForm p := by
    dsimp only [ω, invPolyForm, p]; simp only [map_sub, map_pow, map_one, RatFunc.algebraMap_X]
  have hω : ω ≠ 0 := hω_eq ▸ invPolyForm_ne_zero hp_ne
  have hderiv : p.derivative = Polynomial.C (n : C) * Polynomial.X ^ (n - 1) := by
    dsimp only [p]; rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, map_natCast]
  have hsep : p.Separable := by
    refine ⟨-1, Polynomial.C (n : C)⁻¹ * Polynomial.X, ?_⟩
    have hx : Polynomial.X * Polynomial.X ^ (n - 1) = (Polynomial.X : C[X]) ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hderiv]; dsimp only [p]
    calc (-1 : C[X]) * (Polynomial.X ^ n - 1) + Polynomial.C (n : C)⁻¹ * Polynomial.X *
          (Polynomial.C (n : C) * Polynomial.X ^ (n - 1))
        = (Polynomial.C (n : C)⁻¹ * Polynomial.C (n : C)) *
            (Polynomial.X * Polynomial.X ^ (n - 1)) - (Polynomial.X ^ n - 1) := by ring
      _ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), map_one,
            one_mul, hx]; ring
  have hmult_root : ∀ ζ : C, ζ ^ n = 1 → p.rootMultiplicity ζ = 1 := fun ζ hζ ↦ by
    have hr : p.IsRoot ζ := by simp [p, hζ]
    have hnd : ¬ p.derivative.IsRoot ζ := fun hd ↦ by
      rw [Polynomial.IsRoot, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at hd
      rcases mul_eq_zero.mp hd with hn0 | hpow
      · exact Nat.cast_ne_zero.mpr (by omega) hn0
      · have h0 : ζ = 0 := eq_zero_of_pow_eq_zero hpow
        rw [h0, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp_ne).not.mpr
      (not_and.mpr fun _ ↦ hnd)
    have hpos := (Polynomial.rootMultiplicity_pos hp_ne).mpr hr
    omega
  have hres_root : ∀ ζ : C, ζ ^ n = 1 → kres (p1Point ζ) ω = ζ / (n : C) := fun ζ hζ ↦ by
    rw [hω_eq, kres_invPolyForm_of_rootMult_eq_one hp_ne ζ (hmult_root ζ hζ), hderiv,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hζ; norm_num at hζ
    have hpow : ζ * ζ ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega), hζ]
    calc ((n : C) * ζ ^ (n - 1))⁻¹ = ζ * ((n : C) * (ζ * ζ ^ (n - 1)))⁻¹ := by
          field_simp [hζ_ne, Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      _ = ζ / (n : C) := by rw [hpow, mul_one, div_eq_mul_inv]
  have hnot_ex : ¬ IsExactType ω := fun hex ↦ by
    have hres := (key_proposition_exact hex hω).2.2 (p1Point (1 : C))
    rw [hres_root 1 (one_pow n)] at hres
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hres
  have hnot_weier : ¬ IsWeierstrassType ω := fun hw ↦ by
    have hk := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hw) hω (p1Point (1 : C))
    rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 1,
      hmult_root 1 (one_pow n)] at hk; omega
  have hnot_exp : ¬ IsExponentialType ω := fun hexp ↦ by
    obtain ⟨_, _, _, _, hmul_res⟩ := key_proposition_exponential hexp hω
    have hcard_roots : p.roots.toFinset.card = n := by
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
        ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hp_deg]
    obtain ⟨ζ, hζ_mem, hζ1, hζm1⟩ : ∃ ζ ∈ p.roots.toFinset, ζ ≠ (1 : C) ∧ ζ ≠ -1 := by
      by_contra hsub; push Not at hsub
      have hle := Finset.card_le_card (s := p.roots.toFinset) (t := {(1 : C), -1}) fun x hx ↦ by
        by_cases hx1 : x = 1; · simp [hx1]
        · simp [hsub x hx hx1]
      have h2 := Finset.card_le_two (a := (1 : C)) (b := -1)
      omega
    have hζ : ζ ^ n = 1 := by
      simpa [p, sub_eq_zero] using (Polynomial.mem_roots hp_ne).mp (Multiset.mem_toFinset.mp hζ_mem)
    obtain ⟨m₁, hm₁, hr₁⟩ := hmul_res (p1Point 1) ((mem_simplePolesFinset_iff hω _).mpr <| by
      rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 1,
        hmult_root 1 (one_pow n)]; norm_num)
    obtain ⟨m₂, hm₂, hr₂⟩ := hmul_res (p1Point ζ) ((mem_simplePolesFinset_iff hω _).mpr <| by
      rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne ζ,
        hmult_root ζ hζ]; norm_num)
    rw [hres_root 1 (one_pow n)] at hr₁; rw [hres_root ζ hζ] at hr₂
    let q : ℚ := (m₂ : ℚ) / (m₁ : ℚ)
    have hζ_rat : ζ = (q : C) := by
      have h1 : (m₁ : C) * (ζ / (n : C)) = (m₂ : C) * (1 / (n : C)) := by rw [hr₂, hr₁]; ring
      have h2 : (m₁ : C) * ζ = (m₂ : C) := by
        have hn_ne : (n : C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm := congrArg (· * (n : C)) h1
        simpa only [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hn_ne, mul_one] using hm
      dsimp only [q]; rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
      exact (eq_div_iff (Int.cast_ne_zero.mpr hm₁)).mpr (by rw [mul_comm]; exact h2)
    have hqn : q ^ n = 1 := Rat.cast_injective (α := C) (by
      rw [Rat.cast_pow, Rat.cast_one, ← hζ_rat, hζ])
    rcases rat_pow_eq_one_cases hn hqn with hq1 | hqm1
    · rw [hq1, Rat.cast_one] at hζ_rat; exact hζ1 hζ_rat
    · rw [hqm1, Rat.cast_neg, Rat.cast_one] at hζ_rat; exact hζm1 hζ_rat
  have hgen : IsGeneralType ω := (isGeneralType_iff ω).mpr ⟨hω, hnot_ex, hnot_exp, hnot_weier⟩
  have hzeros : zerosFinset hω = {p1Infty C} := by
    ext P; rw [mem_zerosFinset_iff, kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne),
      ← mem_zerosFinset_iff, zerosFinset_invPolyForm hp_ne (by rw [hp_deg]; omega)]
  have hkinf : kord hω (p1Infty C) = (n : ℤ) - 2 := by
    rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Infty hp_ne, hp_deg]
  exact ⟨proposition_5_5 hgen hω hzeros (by
    rw [hkinf]; simpa [show (n : ℤ) - 2 + 1 = ((n - 1 : ℕ) : ℤ) by omega] using hp), hgen⟩

/-- **Proposition 5.6** (`NGADE.tex`, lines 749–756; declared as
`proposition_5_7`): a general-type `1`-form with exactly two zeros `P₁, P₂` of orders `1` and `m`
such that `m + 1` and `m + 3` are prime is new. -/
theorem proposition_5_7 {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hgen : IsGeneralType ω) (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1)
    {P₁ P₂ : Place C X.toScheme.functionField} (hP₁₂ : P₁ ≠ P₂)
    (hzeros : (zerosFinset hω : Set (Place C X.toScheme.functionField)) = {P₁, P₂})
    {m : ℕ} (hk₁ : kord hω P₁ = 1) (hk₂ : kord hω P₂ = (m : ℤ))
    (hp₁ : Nat.Prime (m + 1)) (hp₃ : Nat.Prime (m + 3)) : IsNew ω := by
  classical
  refine (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb hgen) hη
  have hfib_sub : ∀ P ∈ fiberPlaces φ Q, P = P₁ ∨ P = P₂ := fun P hP ↦ by
    have hmem : P ∈ (zerosFinset hω : Set (Place C X.toScheme.functionField)) :=
      Finset.mem_coe.mpr (fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP)
    rw [hzeros] at hmem; simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hq2 : 2 ≤ (kord hη Q + 1).natAbs := by
    have := (mem_zerosFinset_iff hη Q).mp hQ; omega
  have hord_mul : ∀ P ∈ fiberPlaces φ Q,
      (kord hω P + 1).natAbs = ramificationIndex φ P * (kord hη Q + 1).natAbs := fun P hP ↦ by
    have h := ord_pullbackDifferential_add_one φ hpb hη hω P
    rw [(mem_fiberPlaces_iff φ Q P).mp hP] at h
    simpa [Int.natAbs_mul] using congrArg Int.natAbs h
  by_cases h₁ : P₁ ∈ fiberPlaces φ Q
  · by_cases h₂ : P₂ ∈ fiberPlaces φ Q
    · have hfib_eq : fiberPlaces φ Q = {P₁, P₂} := Finset.ext fun P ↦
        ⟨fun hP ↦ by rcases hfib_sub P hP with rfl | rfl <;> simp,
          fun hP ↦ by rcases Finset.mem_insert.mp hP with rfl | hP' <;>
            [exact h₁; rwa [Finset.mem_singleton.mp hP']]⟩
      have hdeg_sum : ramificationIndex φ P₁ + ramificationIndex φ P₂ = φ.degree := by
        have := sum_ramificationIndex_fiberPlaces_eq_degree φ Q
        rwa [hfib_eq, Finset.sum_pair hP₁₂] at this
      have ho₁ := ord_pullbackDifferential_add_one φ hpb hη hω P₁
      have ho₂ := ord_pullbackDifferential_add_one φ hpb hη hω P₂
      rw [(mem_fiberPlaces_iff φ Q P₁).mp h₁, hk₁] at ho₁
      rw [(mem_fiberPlaces_iff φ Q P₂).mp h₂, hk₂] at ho₂
      have hsum : (m : ℤ) + 3 = (φ.degree : ℤ) * (kord hη Q + 1) := by
        calc (m : ℤ) + 3 = (1 + 1) + ((m : ℤ) + 1) := by ring
          _ = ((ramificationIndex φ P₁ : ℤ) + ramificationIndex φ P₂) * (kord hη Q + 1) := by
              rw [ho₁, ho₂]; ring
          _ = (φ.degree : ℤ) * (kord hη Q + 1) := by rw [← Nat.cast_add, hdeg_sum]
      have hnat : m + 3 = φ.degree * (kord hη Q + 1).natAbs := by
        simpa [show ((m : ℤ) + 3).natAbs = m + 3 by omega, Int.natAbs_mul] using
          congrArg Int.natAbs hsum
      rcases (Nat.dvd_prime hp₃).mp ⟨_, hnat⟩ with h1 | heq
      · omega
      · rw [heq] at hnat; have : 1 * (m + 3) < 2 * (m + 3) := by omega
        nlinarith
    · obtain ⟨_, _, hram⟩ := fiberPlaces_eq_singleton_of_subset φ fun P hP ↦
        Finset.mem_singleton.mpr ((hfib_sub P hP).elim id fun h ↦ absurd (h ▸ hP) h₂)
      have hnat := hord_mul P₁ h₁; rw [hk₁, hram] at hnat
      have : 2 * 2 ≤ φ.degree * (kord hη Q + 1).natAbs := Nat.mul_le_mul hdeg hq2
      omega
  · obtain ⟨_, _, hram⟩ := fiberPlaces_eq_singleton_of_subset φ fun P hP ↦
      Finset.mem_singleton.mpr ((hfib_sub P hP).elim (fun h ↦ absurd (h ▸ hP) h₁) id)
    obtain ⟨P, hP⟩ := fiberPlaces_nonempty φ Q
    have h₂ : P₂ ∈ fiberPlaces φ Q := (hfib_sub P hP).elim (fun h ↦ absurd (h ▸ hP) h₁) (· ▸ hP)
    have hnat := hord_mul P₂ h₂; rw [hk₂, hram, show ((m : ℤ) + 1).natAbs = m + 1 by omega] at hnat
    rcases (Nat.dvd_prime hp₁).mp ⟨_, hnat⟩ with h1 | heq
    · omega
    · rw [heq] at hnat; have : 1 * (m + 1) < 2 * (m + 1) := by omega
      nlinarith

/-- **Counterexample to `NGADE.tex:762` (`Example 5.7`, declared as
`example_5_8_counterexample`)**: `ω = dx / (x (x^2 - 1)^2 (x^2 - 4)^4)` has `∑ m_i = 12` with
multiplicities `{2, 4}` each appearing twice and proper divisor `s = 3 ∤ 2`, yet `ω` is of general
type and old, pulling back from `dy / (2 y (y - 1)^2 (y - 4)^4)` along `x ↦ x^2`. -/
theorem example_5_8_counterexample (C : Type*) [Field C] [IsAlgClosed C] [CharZero C] :
    let R : C := 0
    let S : Fin 4 → C := ![1, -1, 2, -2]
    let m : Fin 4 → ℕ := ![2, 2, 4, 4]
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X - RatFunc.C R) *
        ∏ i : Fin 4, (RatFunc.X - RatFunc.C (S i)) ^ (m i))⁻¹ • p1Dx C
    Function.Injective S ∧ (∀ i, S i ≠ R) ∧ (∀ i, 2 ≤ m i) ∧
      ω = p1OfRatFunc ((RatFunc.X : RatFunc C) * ((RatFunc.X : RatFunc C) ^ 2 - 1) ^ 2 *
        ((RatFunc.X : RatFunc C) ^ 2 - 4) ^ 4)⁻¹ • p1Dx C ∧
      (∃ s : ℕ, 1 < s ∧ s < ∑ i, m i ∧ s ∣ ∑ i, m i ∧
        ∃ k : ℕ, ¬ s ∣ (Finset.univ.filter fun i : Fin 4 ↦ m i = k).card) ∧
      IsGeneralType ω ∧ IsOld ω := by
  classical
  intro R S m ω
  have hS : Function.Injective S := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [S] at h
  have hR : ∀ i, S i ≠ R := fun i ↦ by fin_cases i <;> norm_num [S, R]
  have hm : ∀ i, 2 ≤ m i := fun i ↦ by fin_cases i <;> decide
  have hx : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
  have hx21 : (RatFunc.X : RatFunc C) ^ 2 - 1 ≠ 0 := by
    rw [show (RatFunc.X : RatFunc C) ^ 2 - 1 =
      (RatFunc.X - RatFunc.C 1) * (RatFunc.X - RatFunc.C (-1)) by
      rw [map_one, map_neg, map_one]; ring]
    exact mul_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero (1 : C))
      (TauCeti.RatFunc.X_sub_C_ne_zero (-1 : C))
  have hx24 : (RatFunc.X : RatFunc C) ^ 2 - 4 ≠ 0 := by
    rw [show (RatFunc.X : RatFunc C) ^ 2 - 4 =
      (RatFunc.X - RatFunc.C 2) * (RatFunc.X - RatFunc.C (-2)) by
      simp only [map_neg, ← RatFunc.algebraMap_eq_C, map_ofNat]; ring]
    exact mul_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero (2 : C))
      (TauCeti.RatFunc.X_sub_C_ne_zero (-2 : C))
  have hω_eq : ω = p1OfRatFunc ((RatFunc.X : RatFunc C) * ((RatFunc.X : RatFunc C) ^ 2 - 1) ^ 2 *
      ((RatFunc.X : RatFunc C) ^ 2 - 4) ^ 4)⁻¹ • p1Dx C := by
    dsimp only [ω, R, S, m]; rw [Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, sub_zero,
      map_neg, map_one, map_ofNat, sub_neg_eq_add]; congr 3; ring
  let p : C[X] := Polynomial.X * (Polynomial.X ^ 2 - 1) ^ 2 * (Polynomial.X ^ 2 - 4) ^ 4
  have hp_eq : ((RatFunc.X : RatFunc C) * (RatFunc.X ^ 2 - 1) ^ 2 * (RatFunc.X ^ 2 - 4) ^ 4) =
      algebraMap C[X] (RatFunc C) p := by simp [p, RatFunc.algebraMap_X, map_ofNat]
  have hp_ne : p ≠ 0 := fun h0 ↦
    mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hx21)) (pow_ne_zero 4 hx24)
      (by rw [hp_eq, h0, map_zero])
  have hω_inv : ω = invPolyForm p := by rw [hω_eq, hp_eq]
  have hω : ω ≠ 0 := hω_inv ▸ invPolyForm_ne_zero hp_ne
  have hx21p : (Polynomial.X ^ 2 - 1 : C[X]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hx24p : (Polynomial.X ^ 2 - 4 : C[X]) ^ 4 ≠ 0 :=
    pow_ne_zero 4 fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hk0 : kord hω (p1Point (0 : C)) = -1 := by
    rw [kord_congr hω_inv hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 0]
    dsimp only [p]
    rw [Polynomial.rootMultiplicity_mul
        (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hx21p) hx24p),
      Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hx21p),
      show (Polynomial.X : C[X]).rootMultiplicity 0 = 1 by
        rw [← sub_zero (Polynomial.X : C[X]), ← Polynomial.C_0,
          Polynomial.rootMultiplicity_X_sub_C]; simp,
      Polynomial.rootMultiplicity_eq_zero (by norm_num),
      Polynomial.rootMultiplicity_eq_zero (by norm_num)]; norm_num
  have hk1 : kord hω (p1Point (1 : C)) = -2 := by
    rw [kord_congr hω_inv hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne 1]
    dsimp only [p]
    rw [Polynomial.rootMultiplicity_mul
        (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hx21p) hx24p),
      Polynomial.rootMultiplicity_mul (mul_ne_zero Polynomial.X_ne_zero hx21p),
      Polynomial.rootMultiplicity_eq_zero (by norm_num : (Polynomial.X : C[X]).eval 1 ≠ 0),
      Polynomial.rootMultiplicity_eq_zero (by norm_num :
        ((Polynomial.X ^ 2 - 4 : C[X]) ^ 4).eval 1 ≠ 0),
      show (Polynomial.X ^ 2 - 1 : C[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) by ring,
      mul_pow, Polynomial.rootMultiplicity_mul (mul_ne_zero
        (pow_ne_zero 2 (by simpa using Polynomial.X_sub_C_ne_zero (1 : C)))
        (pow_ne_zero 2 (by simpa [sub_neg_eq_add] using Polynomial.X_sub_C_ne_zero (-1 : C)))),
      show ((Polynomial.X - 1 : C[X]) ^ 2).rootMultiplicity 1 = 2 by
        rw [← Polynomial.C_1]; exact Polynomial.rootMultiplicity_X_sub_C_pow 1 2,
      Polynomial.rootMultiplicity_eq_zero (by norm_num)]; norm_num
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨p1Point 1, (mem_higherPolesFinset_iff hω _).mpr (by rw [hk1])⟩
    ⟨p1Point 0, (mem_simplePolesFinset_iff hω _).mpr hk0⟩
  have hold : IsOld ω := by
    let η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (RatFunc.C (2 : C) * RatFunc.X * (RatFunc.X - 1) ^ 2 *
        (RatFunc.X - 4) ^ 4)⁻¹ • p1Dx C
    have hη : η ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr (inv_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ((map_ne_zero _).mpr two_ne_zero) hx)
        (pow_ne_zero 2 (by simpa using TauCeti.RatFunc.X_sub_C_ne_zero (1 : C))))
        (pow_ne_zero 4 (by
          simpa only [← RatFunc.algebraMap_eq_C, map_ofNat] using
            TauCeti.RatFunc.X_sub_C_ne_zero (4 : C)))))
    refine (isOld_iff ω).mpr ⟨projectiveLineCurve C, sqP1Hom C, η, by rw [sqP1Hom_degree], hη, ?_⟩
    rw [hω_eq]; dsimp only [η]
    rw [sqP1Hom_pullback_p1OfRatFunc]
    simp only [map_inv₀, map_mul, map_pow, map_sub, map_one, map_ofNat, sqRatFuncAlgHom_X]
    congr 2; field_simp [hx, hx21, hx24]
  have hm12 : ∑ i, m i = 12 := by
    dsimp only [m]; rw [Fin.sum_univ_four]; norm_num
  have hs : ∃ s : ℕ, 1 < s ∧ s < ∑ i, m i ∧ s ∣ ∑ i, m i ∧
      ∃ k : ℕ, ¬ s ∣ (Finset.univ.filter fun i : Fin 4 ↦ m i = k).card :=
    ⟨3, by decide, by rw [hm12]; decide, by rw [hm12]; decide, 2, by dsimp only [m]; decide⟩
  exact ⟨hS, hR, hm, hω_eq, hs, hgen, hold⟩

/-- **Repaired Example 5.7** (`NGADE.tex:757–768`; declared as `example_5_8_repaired`): for
`ω = dx / ((x - R) ∏ i, (x - S i)^(m i))` with `S` injective, `S i ≠ R`, `m i ≥ 2`, and
`M := ∑ i, m i`, if every proper divisor `s` of `M` (`1 < s < M`) fails to divide the count of some
multiplicity `k`, then `ω` is new and of general type. -/
theorem example_5_8_repaired {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]
    {ι : Type*} [Fintype ι] [Nonempty ι] (S : ι → C) (hS : Function.Injective S)
    (m : ι → ℕ) (hm : ∀ i, 2 ≤ m i) (R : C) (hR : ∀ i, S i ≠ R)
    (hdiv : ∀ s : ℕ, 1 < s → s < ∑ i, m i → s ∣ ∑ i, m i →
      ∃ k : ℕ, ¬ s ∣ (Finset.univ.filter fun i ↦ m i = k).card) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X - RatFunc.C R) *
        ∏ i, (RatFunc.X - RatFunc.C (S i)) ^ (m i))⁻¹ • p1Dx C
    IsNew ω ∧ IsGeneralType ω := by
  classical
  intro ω
  let p : C[X] := (Polynomial.X - Polynomial.C R) * ∏ i, (Polynomial.X - Polynomial.C (S i)) ^ m i
  have hp_monic : p.Monic :=
    (Polynomial.monic_X_sub_C R).mul (Polynomial.monic_prod_of_monic _ _ fun i _ ↦
      (Polynomial.monic_X_sub_C (S i)).pow (m i))
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_deg : p.natDegree = 1 + ∑ i, m i := by
    dsimp only [p]
    rw [Polynomial.natDegree_mul' (by
        rw [Polynomial.leadingCoeff_X_sub_C,
          (Polynomial.monic_prod_of_monic _ _ fun i _ ↦
            (Polynomial.monic_X_sub_C (S i)).pow (m i)).leadingCoeff, one_mul]; exact one_ne_zero),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_prod' _ _ (fun h0 ↦ by
        simp only [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_X_sub_C, one_pow,
          Finset.prod_const_one, one_ne_zero] at h0)]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hM_ge2 : 2 ≤ ∑ i, m i := (hm i₀).trans
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (Finset.mem_univ i₀))
  have hω_eq : ω = invPolyForm p := by
    dsimp only [ω, invPolyForm, p]
    simp only [map_mul, map_prod, map_pow, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hω : ω ≠ 0 := hω_eq ▸ invPolyForm_ne_zero hp_ne
  have hord_pt : ∀ a : C, kord hω (p1Point a) =
      -((if a = R then (1 : ℕ) else 0) + ∑ i, if a = S i then m i else 0 : ℤ) := fun a ↦ by
    rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Point hp_ne a]
    dsimp only [p]
    have hprod_ne : (∏ i : ι, (Polynomial.X - Polynomial.C (S i)) ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (S i))
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero R) hprod_ne)]
    have hprod_mult : ∀ s : Finset ι,
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (S i)) ^ m i).rootMultiplicity a =
          ∑ i ∈ s, if a = S i then m i else 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, Polynomial.rootMultiplicity_mul
          (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (S j)))
            (Finset.prod_ne_zero_iff.mpr fun i _ ↦
              pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (S i)))), ih]
        congr 1; split_ifs with ha
        · rw [ha]; exact Polynomial.rootMultiplicity_X_sub_C_pow (S j) (m j)
        · exact Polynomial.rootMultiplicity_eq_zero fun hr ↦ by
            have hr0 : a - S j = 0 := eq_zero_of_pow_eq_zero (by simpa [Polynomial.IsRoot] using hr)
            exact ha (sub_eq_zero.mp hr0)
    rw [hprod_mult Finset.univ, Polynomial.rootMultiplicity_X_sub_C]
    split_ifs with h <;> simp [h]
  have hkR : kord hω (p1Point R) = -1 := by
    rw [hord_pt R, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (hR i)]
    norm_num
  have hkS : ∀ i : ι, kord hω (p1Point (S i)) = -(m i : ℤ) := fun i ↦ by
    rw [hord_pt (S i), ite_eq_right_iff.mpr fun h ↦ absurd h (hR i), Finset.sum_eq_single i
      (fun j _ hji ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hS h.symm) hji)
      (fun h ↦ absurd (Finset.mem_univ i) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num
  have hk_other : ∀ a : C, a ≠ R → (∀ i, a ≠ S i) → kord hω (p1Point a) = 0 := fun a haR haS ↦ by
    rw [hord_pt a, ite_eq_right_iff.mpr fun h ↦ absurd h haR,
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (haS i)]
    norm_num
  have hkinf : kord hω (p1Infty C) = ((∑ i, m i : ℕ) : ℤ) - 1 := by
    rw [kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne), kord_invPolyForm_p1Infty hp_ne, hp_deg]
    push_cast; ring
  have hzeros : zerosFinset hω = {p1Infty C} := by
    ext P; rw [mem_zerosFinset_iff, kord_congr hω_eq hω (invPolyForm_ne_zero hp_ne),
      ← mem_zerosFinset_iff, zerosFinset_invPolyForm hp_ne (by rw [hp_deg]; omega)]
  have hsimp : simplePolesFinset hω = {p1Point R} := by
    ext P; rw [Finset.mem_singleton, mem_simplePolesFinset_iff]
    refine ⟨fun hP ↦ ?_, fun h ↦ h ▸ hkR⟩
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [hkinf] at hP; omega
    · by_cases haR : a = R; · rw [haR]
      · by_cases haS : ∃ i, a = S i
        · obtain ⟨i, rfl⟩ := haS; rw [hkS i] at hP; have := hm i; omega
        · push Not at haS; rw [hk_other a haR haS] at hP; omega
  have hhigh_iff : ∀ P, P ∈ higherPolesFinset hω ↔ ∃ i : ι, P = p1Point (S i) := fun P ↦ by
    rw [mem_higherPolesFinset_iff]
    refine ⟨fun hP ↦ ?_, fun ⟨i, h⟩ ↦ h ▸ by rw [hkS i]; have := hm i; omega⟩
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [hkinf] at hP; omega
    · by_cases haR : a = R; · rw [haR, hkR] at hP; omega
      · by_cases haS : ∃ i, a = S i; · obtain ⟨i, rfl⟩ := haS; exact ⟨i, rfl⟩
        · push Not at haS; rw [hk_other a haR haS] at hP; omega
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨p1Point (S i₀), (hhigh_iff _).mpr ⟨i₀, rfl⟩⟩ ⟨p1Point R, hsimp ▸ Finset.mem_singleton_self _⟩
  refine ⟨(isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb hgen) hη
  obtain ⟨_, hres_inf, hram_inf⟩ := fiberPlaces_eq_singleton_of_subset φ
    (fun P hP ↦ hzeros ▸ fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP)
  have hord_inf := ord_pullbackDifferential_add_one φ hpb hη hω (p1Infty C)
  rw [hres_inf, hram_inf, hkinf] at hord_inf
  have hM_eq : ∑ i, m i = φ.degree * (kord hη Q + 1).natAbs := by
    have h1 := congrArg Int.natAbs hord_inf
    rw [show ((∑ i, m i : ℕ) : ℤ) - 1 + 1 = ((∑ i, m i : ℕ) : ℤ) by ring, Int.natAbs_natCast,
      Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
  have hlt_M : φ.degree < ∑ i, m i := by
    have := (mem_zerosFinset_iff hη Q).mp hQ
    rw [hM_eq]; exact lt_mul_of_one_lt_right (by omega) (by omega)
  have hQR := (obv_simple_pole hpb hη hω).1 (p1Point R) (hsimp ▸ Finset.mem_singleton_self _)
  obtain ⟨_, _, hram_R⟩ := fiberPlaces_eq_singleton_of_subset φ
    (fun P hP ↦ hsimp ▸ (obv_simple_pole hpb hη hω).2 _ hQR P hP)
  have hgY : Y.toScheme.genus C = 0 :=
    φ.genus_eq_zero_of_genus_eq_zero (isIntegrallyClosedIn_curve _) (isIntegrallyClosedIn_curve _)
      (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ) genus_projectiveLineCurve
  have hram_S : ∀ i : ι, ramificationIndex φ (p1Point (S i)) = 1 := fun i ↦ by
    have hrh := sum_ramificationIndex_sub_one_le_riemann_hurwitz φ
      ({p1Point (S i), p1Infty C, p1Point R})
    have hnot1 : p1Point (S i) ∉ ({p1Infty C, p1Point R} :
        Finset (Place C (projectiveLineCurve C).toScheme.functionField)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨p1Point_ne_p1Infty (S i), p1Point_inj.ne.mpr (hR i)⟩
    rw [genus_projectiveLineCurve, hgY, Finset.sum_insert hnot1,
      Finset.sum_pair (p1Infty_ne_p1Point R), hram_inf, hram_R] at hrh
    have hpos := ramificationIndex_pos φ (p1Point (S i)); omega
  obtain ⟨k, hk_ndvd⟩ := hdiv φ.degree hdeg hlt_M ⟨_, hM_eq⟩
  let A : Finset ι := Finset.univ.filter fun i ↦ m i = k
  let f : ι → Place C Y.toScheme.functionField := fun i ↦ restrictPlace φ (p1Point (S i))
  have hfib_card : ∀ Q' ∈ A.image f, (A.filter fun i ↦ f i = Q').card = φ.degree := by
    rintro Q' hQ'; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hQ'
    have hmj : m j = k := (Finset.mem_filter.mp hj).2
    have hQ_high := (obv_higher_pole hpb hη hω).2.1 _ ((hhigh_iff _).mpr ⟨j, rfl⟩)
    have hbij : (A.filter fun i ↦ f i = f j).card = (fiberPlaces φ (f j)).card := by
      refine Finset.card_bij (fun i _ ↦ p1Point (S i))
        (fun i hi ↦ (mem_fiberPlaces_iff φ _ _).mpr (Finset.mem_filter.mp hi).2)
        (fun _ _ _ _ h ↦ hS (p1Point_injective h)) fun P hP ↦ ?_
      obtain ⟨i, rfl⟩ := (hhigh_iff P).mp ((obv_higher_pole hpb hη hω).2.2 _ hQ_high P hP)
      have hkeq := obv_fiber_kord_eq hpb hη hω hP ((mem_fiberPlaces_iff φ _ _).mpr rfl)
        (hram_S i) (hram_S j)
      rw [hkS i, hkS j] at hkeq
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩,
        (mem_fiberPlaces_iff φ _ _).mp hP⟩, rfl⟩
    rw [hbij]
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (f j)
    have h1 : ∑ P ∈ fiberPlaces φ (f j), ramificationIndex φ P =
        ∑ _P ∈ fiberPlaces φ (f j), 1 := Finset.sum_congr rfl fun P hP ↦ by
      obtain ⟨i, rfl⟩ := (hhigh_iff P).mp ((obv_higher_pole hpb hη hω).2.2 _ hQ_high P hP)
      exact hram_S i
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum; exact hsum
  exact hk_ndvd (by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := A.image f)
      (fun i hi ↦ Finset.mem_image_of_mem f hi), Finset.sum_congr rfl hfib_card,
      Finset.sum_const, nsmul_eq_mul]
    exact dvd_mul_left φ.degree (A.image f).card)

end PropositionsAndExamples

end Papers.arxiv_2408_00302
