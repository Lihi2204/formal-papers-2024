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
public import Papers.arxiv_2408_00302.Applications

import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Algorithm Applications: Examples 5.1–5.3 and Step 2 Counterexample

Formalizes `NGADE.tex` Examples 5.1, 5.2, and 5.3 (`arXiv:2408.00302`, lines 639–721; declared as
`example_5_2`, `example_5_3`, and `example_5_4`) and the single higher-pole counterexample refuting
Algorithm Step 2's exclusion claim (`NGADE.tex:621`) under standard Lean axioms:

1. **`example_5_2` (Example 5.1)**: `ω = dx / (x^2 (x - 1)^3 (x - 2)^5)` on `ℙ¹` is new and of
   general type, with `div(ω) = 8[∞] - 2[0] - 3[1] - 5[2]`.
2. **`example_5_3` (Example 5.2)** & **`algorithm_step2_single_higherPole_counterexample`**:
   `ω = 2 dx / (x^3 (x^2 - 1))` on `ℙ¹` is general type and old, pulling back from
   `η = dx / (x^3 - x^2)` along `φ(x) = x^2` (`deg(φ) = 2 = |-3 + 1|`), with unique higher pole at
   `0` of order `-3`, refuting Step 2's exclusion of `d = |ord_P(ω) + 1|`.
3. **`example_5_4` (Example 5.3)**: for distinct `a 0, ..., a 6 ∈ C`,
   `((x - a 0)^2 (x - a 1) (x - a 2) / ((x - a 3) (x - a 4) (x - a 5)^2 (x - a 6)^2)) dx`
   on `ℙ¹` is new and of general type.

## Source correspondence

* `NGADE.tex` Section 5.1 (line 621): Algorithm Step 2 single higher-pole claim.
* `NGADE.tex` Section 5.2, Examples 5.1–5.3 (lines 639–721; declared as
  `example_5_2`–`example_5_4`).

## Formalization notes

* `NGADE.tex:621` (Algorithm Step 2) overclaims that `d = |ord_P(ω) + 1|` can be excluded when
  `ω` has a single pole of order `≥ 2`; Example 5.2 (`example_5_3`, `d = 2 = |-3 + 1|`) refutes
  this (`algorithm_step2_single_higherPole_counterexample`).
* `NGADE.tex:665` (Table 1) prints `5` for the place `2`.
* `NGADE.tex:679, 684` (Example 5.2, `example_5_3`) print `[i], [-i]` and `φ(±i) = 1` for
  `2 dx / (x^3 (x^2 - 1))`, whereas the simple poles of `x^2 - 1` are `[1], [-1]` with
  `φ(±1) = 1`.
* `NGADE.tex:690` omits `dx` in the display of Example 5.3 (`example_5_4`), and `NGADE.tex:717`
  prints `ord_{a_2} = ord_{a_2}` instead of `ord_{a_2} = ord_{a_3}`.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped Polynomial IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section PrivateHelpers

private def p1ProdCRatFunc {C : Type*} [Field C] {s : ℕ} (u : C) (c : Fin s → C)
    (d : Fin s → ℤ) : RatFunc C :=
  RatFunc.C u * ∏ i : Fin s, (RatFunc.X - RatFunc.C (c i)) ^ (d i)

private def p1ProdCForm {C : Type*} [Field C] {s : ℕ} (u : C) (c : Fin s → C) (d : Fin s → ℤ) :
    Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  p1OfRatFunc (p1ProdCRatFunc u c d) • p1Dx C

private theorem p1ProdCForm_ne_zero {C : Type*} [Field C] {s : ℕ} {u : C} (hu : u ≠ 0)
    (c : Fin s → C) (d : Fin s → ℤ) : p1ProdCForm u c d ≠ 0 := by
  rw [p1ProdCForm, ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff, p1ProdCRatFunc, mul_eq_zero]
  rintro (h0 | h0)
  · exact hu (RatFunc.C_injective (h0.trans (map_zero _).symm))
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦
      zpow_ne_zero (d i) (TauCeti.RatFunc.X_sub_C_ne_zero (c i))) h0

section ProdDivisor
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem kord_p1ProdCForm_point_general [DecidableEq C] {s : ℕ} {u : C} (hu : u ≠ 0)
    (c : Fin s → C) (d : Fin s → ℤ) (a : C) :
    kord (p1ProdCForm_ne_zero hu c d) (p1Point a) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ c i = a), d i := by
  have hk := kord_smul_p1Dx_p1Point
    (show p1OfRatFunc (p1ProdCRatFunc u c d) • p1Dx C ≠ 0 from p1ProdCForm_ne_zero hu c d) a
  change kord (p1ProdCForm_ne_zero hu c d) (p1Point a) = _ at hk
  have hprod_ne : (∏ i : Fin s, (p1X C - algebraMap C _ (c i)) ^ (d i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (p1X_sub_C_ne_zero (c i))
  rw [hk, ← ord_p1OfRatFunc_p1Point a, show p1OfRatFunc (p1ProdCRatFunc u c d) =
      algebraMap C _ u * ∏ i : Fin s, (p1X C - algebraMap C _ (c i)) ^ (d i) by
      simp only [p1ProdCRatFunc, p1OfRatFunc_mul, p1OfRatFunc_C, p1OfRatFunc_prod,
        p1OfRatFunc_zpow, p1OfRatFunc_sub, p1OfRatFunc_X],
    (p1Point a).ord_mul ((map_ne_zero _).mpr hu) hprod_ne, Place.ord_algebraMap, zero_add,
    (p1Point a).ord_prod Finset.univ fun i _ ↦ zpow_ne_zero _ (p1X_sub_C_ne_zero (c i)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Place.ord_zpow]; split_ifs with h
  · rw [h, ord_p1X_sub_C_p1Point, mul_one]
  · rw [ord_p1X_sub_C_p1Point_of_ne (Ne.symm h), mul_zero]

private theorem kord_p1ProdCForm_point {s : ℕ} {u : C} (hu : u ≠ 0) {c : Fin s → C}
    (hc : Function.Injective c) (d : Fin s → ℤ) (i : Fin s) :
    kord (p1ProdCForm_ne_zero hu c d) (p1Point (c i)) = d i := by
  classical
  rw [kord_p1ProdCForm_point_general hu,
    show Finset.univ.filter (fun j : Fin s ↦ c j = c i) = {i} by ext j; simp [hc.eq_iff],
    Finset.sum_singleton]

private theorem kord_p1ProdCForm_point_of_forall_ne {s : ℕ} {u : C} (hu : u ≠ 0) (c : Fin s → C)
    (d : Fin s → ℤ) {a : C} (ha : ∀ i, a ≠ c i) :
    kord (p1ProdCForm_ne_zero hu c d) (p1Point a) = 0 := by
  classical
  rw [kord_p1ProdCForm_point_general hu, Finset.filter_eq_empty_iff.mpr fun i _ h ↦ ha i h.symm,
    Finset.sum_empty]

private theorem kord_p1ProdCForm_infty {s : ℕ} {u : C} (hu : u ≠ 0) {c : Fin s → C}
    (hc : Function.Injective c) (d : Fin s → ℤ) :
    kord (p1ProdCForm_ne_zero hu c d) (p1Infty C) = -(∑ i : Fin s, d i) - 2 := by
  classical
  set hω := p1ProdCForm_ne_zero hu c d
  let F : Finset (Place C (projectiveLineCurve C).toScheme.functionField) :=
    insert (p1Infty C) (Finset.univ.image fun i : Fin s ↦ p1Point (c i))
  have hsupp : (kdiv hω).support ⊆ F := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, coeff_kdiv] at hP
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · exact Finset.mem_insert_self _ _
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · push Not at ha; exact absurd (kord_p1ProdCForm_point_of_forall_ne hu c d ha) hP
  have hdeg := degree_kdiv hω
  rw [genus_projectiveLineCurve, Divisor.degree_eq_sum_support,
    Finset.sum_subset hsupp (fun P _ hP ↦ by rw [Finsupp.notMem_support_iff.mp hP, zero_mul])]
    at hdeg
  have hdeg' : ∑ P ∈ F, kord hω P = -2 := by
    simp only [placeDegree_eq_one (projectiveLineCurve C), Nat.cast_one, mul_one,
      Nat.cast_zero, mul_zero, zero_sub] at hdeg
    convert hdeg using 2 with P; exact (coeff_kdiv hω P).symm
  have hnot : p1Infty C ∉ Finset.univ.image (fun i : Fin s ↦ p1Point (c i)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩; exact p1Point_ne_p1Infty (c i) hi
  rw [Finset.sum_insert hnot,
    Finset.sum_image (fun i _ j _ hij ↦ hc (p1Point_injective hij)),
    Finset.sum_congr rfl fun i _ ↦ kord_p1ProdCForm_point hu hc d i] at hdeg'
  have hdeg'' : kord hω (p1Infty C) + ∑ i : Fin s, d i = -2 := hdeg'; omega

private theorem mem_p1ProdCForm_iff_general {s : ℕ} {u : C} (hu : u ≠ 0) {c : Fin s → C}
    (hc : Function.Injective c) (d : Fin s → ℤ) (pred : ℤ → Prop) (h0 : ¬ pred 0)
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    pred (kord (p1ProdCForm_ne_zero hu c d) P) ↔
      (P = p1Infty C ∧ pred (-(∑ i : Fin s, d i) - 2)) ∨
        ∃ i : Fin s, P = p1Point (c i) ∧ pred (d i) := by
  constructor
  · intro hp; rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [kord_p1ProdCForm_infty hu hc d] at hp; exact Or.inl ⟨rfl, hp⟩
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha; rw [kord_p1ProdCForm_point hu hc d i] at hp
        exact Or.inr ⟨i, rfl, hp⟩
      · push Not at ha; rw [kord_p1ProdCForm_point_of_forall_ne hu c d ha] at hp
        exact absurd hp h0
  · rintro (⟨rfl, hp⟩ | ⟨i, rfl, hdi⟩)
    · rwa [kord_p1ProdCForm_infty hu hc d]
    · rwa [kord_p1ProdCForm_point hu hc d i]

end ProdDivisor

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
    congr 2
    rw [RatFunc.deriv_pow, RatFunc.deriv_X]; simp
  rw [pullbackDifferential_smul, hp_f, hp_dx, smul_smul, ← p1OfRatFunc_mul]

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

end PrivateHelpers

section Examples

/-- **Example 5.1** (declared as `example_5_2`; `NGADE.tex:639–672`):
`ω = dx / (x^2 (x - 1)^3 (x - 2)^5)` on `ℙ¹` is new and of general type, with
`div(ω) = 8[∞] - 2[0] - 3[1] - 5[2]`. -/
theorem example_5_2 (C : Type*) [Field C] [IsAlgClosed C] [CharZero C] :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X : RatFunc C) ^ 2 * (RatFunc.X - 1) ^ 3 *
        (RatFunc.X - 2) ^ 5)⁻¹ • p1Dx C
    ∃ hω : ω ≠ 0,
      IsNew ω ∧ IsGeneralType ω ∧
        zerosFinset hω = {p1Infty C} ∧ kord hω (p1Infty C) = 8 ∧
        simplePolesFinset hω = ∅ ∧
        (higherPolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
          {p1Point 0, p1Point 1, p1Point 2} ∧
        kord hω (p1Point 0) = -2 ∧ kord hω (p1Point 1) = -3 ∧ kord hω (p1Point 2) = -5 := by
  classical
  intro ω
  let c : Fin 3 → C := ![0, 1, 2]; let d : Fin 3 → ℤ := ![-2, -3, -5]
  have hc : Function.Injective c := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [c] at h
  have hω_eq : ω = p1ProdCForm (1 : C) c d := by
    dsimp only [ω, p1ProdCForm, p1ProdCRatFunc]
    rw [Fin.prod_univ_three]; simp only [c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_one, map_zero, sub_zero, one_mul,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl,
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      show (RatFunc.C (2 : C) : RatFunc C) = 2 by simp only [map_ofNat]]
    congr 2; rw [mul_inv, mul_inv, mul_assoc]
  have hω : ω ≠ 0 := hω_eq ▸ p1ProdCForm_ne_zero (one_ne_zero (α := C)) c d
  have hk_val : ∀ i : Fin 3, kord hω (p1Point (c i)) = d i := fun i ↦ by
    rw [kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero c d)]
    exact kord_p1ProdCForm_point one_ne_zero hc d i
  have hk0 : kord hω (p1Point 0) = -2 := hk_val 0
  have hk1 : kord hω (p1Point 1) = -3 := hk_val 1
  have hk2 : kord hω (p1Point 2) = -5 := hk_val 2
  have hk_inf : kord hω (p1Infty C) = 8 := by
    rw [kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero c d),
      kord_p1ProdCForm_infty one_ne_zero hc d]; simp [d, Fin.sum_univ_three]
  have hsum_d : -(∑ i : Fin 3, d i) - 2 = 8 := by simp [d, Fin.sum_univ_three]
  have hzeros : zerosFinset hω = {p1Infty C} := by
    ext P; rw [Finset.mem_singleton, mem_zerosFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero c d),
      mem_p1ProdCForm_iff_general one_ne_zero hc d (0 < ·) (by omega) P, hsum_d]
    exact ⟨fun h ↦ h.elim (·.1) fun ⟨i, _, hi⟩ ↦ by fin_cases i <;> simp [d] at hi,
      fun h ↦ Or.inl ⟨h, by omega⟩⟩
  have hsimp : simplePolesFinset hω = ∅ := by
    ext P; simp only [Finset.notMem_empty, iff_false]
    rw [mem_simplePolesFinset_iff, kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero c d),
      mem_p1ProdCForm_iff_general one_ne_zero hc d (· = -1) (by omega) P, hsum_d]
    rintro (⟨_, h⟩ | ⟨i, _, hi⟩)
    · omega
    · fin_cases i <;> simp [d] at hi
  have hhigh :
      (higherPolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
      {p1Point 0, p1Point 1, p1Point 2} := by
    ext P; rw [Finset.mem_coe, mem_higherPolesFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero c d),
      mem_p1ProdCForm_iff_general one_ne_zero hc d (· ≤ -2) (by omega) P, hsum_d]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hi⟩ ↦ by omega) fun ⟨i, hP, _⟩ ↦ hP ▸ by
        fin_cases i <;> dsimp [c] <;>
          first | exact Set.mem_insert _ _ |
            exact Set.mem_insert_of_mem _ (Set.mem_insert _ _) |
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
      fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact Or.inr ⟨0, rfl, by simp [d]⟩
    · exact Or.inr ⟨1, rfl, by simp [d]⟩
    · exact Or.inr ⟨2, rfl, by simp [d]⟩
  have hhigh_mem : ∀ P, P ∈ higherPolesFinset hω ↔
      P = p1Point 0 ∨ P = p1Point 1 ∨ P = p1Point 2 := fun P ↦ by
    have h := congrArg
      (fun S : Set (Place C (projectiveLineCurve C).toScheme.functionField) ↦ P ∈ S) hhigh
    simpa only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff] using Iff.of_eq h
  have hres0 : kres (p1Point 0) ω = (11 / 64 : C) := by
    let q : C[X] := (Polynomial.X - 1) ^ 3 * (Polynomial.X - 2) ^ 5
    let F : C[X] := 64 - (2 + 11 * Polynomial.X) * q
    have hq_eval0 : q.eval 0 = 32 := by simp [q]; norm_num
    have hq_ne0 : q ≠ 0 := fun h ↦ by simp [h] at hq_eval0
    have hF0 : F.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [F, q]; norm_num
    have hF1 : F.coeff 1 = 0 := by
      rw [← show F.derivative.eval 0 = F.coeff 1 by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp]
      simp only [F, q, Polynomial.derivative_sub, Polynomial.derivative_ofNat, zero_sub,
        Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X, mul_one,
        zero_add, Polynomial.derivative_pow, Polynomial.derivative_one, sub_zero,
        Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      norm_num
    obtain ⟨p, hpoly⟩ := (Polynomial.X_pow_dvd_iff (n := 2)).mpr fun k hk ↦ by
      interval_cases k <;> assumption
    let Q : RatFunc C := algebraMap C[X] (RatFunc C) q
    let P : RatFunc C := algebraMap C[X] (RatFunc C) p
    let rem : RatFunc C := P / ((64 : RatFunc C) * Q)
    have hQ_ne : Q ≠ 0 := RatFunc.algebraMap_ne_zero hq_ne0
    have hQ_eq : (RatFunc.X - 1 : RatFunc C) ^ 3 * (RatFunc.X - 2) ^ 5 = Q := by
      simp [Q, q, map_mul, map_pow, map_sub, RatFunc.algebraMap_X, map_one, map_ofNat]
    have hx_ne : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
    have halg : (64 : RatFunc C) = (2 + 11 * RatFunc.X) * Q + RatFunc.X ^ 2 * P := by
      have h := congrArg (algebraMap C[X] (RatFunc C)) (eq_add_of_sub_eq' hpoly)
      simpa only [F, Q, P, map_add, map_mul, map_pow, RatFunc.algebraMap_X, map_ofNat,
        add_comm] using h
    have hdec : (RatFunc.X ^ 2 * (RatFunc.X - 1) ^ 3 * (RatFunc.X - 2) ^ 5 : RatFunc C)⁻¹ =
        RatFunc.C (1 / 32 : C) / (RatFunc.X - RatFunc.C 0) ^ 2 +
        RatFunc.C (11 / 64 : C) / (RatFunc.X - RatFunc.C 0) + rem := by
      simp only [mul_assoc, hQ_eq, map_zero, sub_zero, map_div₀, map_one, map_ofNat]
      dsimp only [rem]; field_simp [hx_ne, hQ_ne]; linear_combination 32 * halg
    have hrem_res : kres (p1Point 0) (p1OfRatFunc rem • p1Dx C) = 0 := by
      by_cases hp0 : p = 0
      · rw [show rem = 0 by simp [rem, P, hp0], p1OfRatFunc_zero, zero_smul, kres_zero]
      have hrem_ne : p1OfRatFunc rem • p1Dx C ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr
        (div_ne_zero (RatFunc.algebraMap_ne_zero hp0) (mul_ne_zero (by norm_num) hQ_ne))
      refine kres_eq_zero_of_nonneg_kord hrem_ne ?_
      rw [kord_smul_p1Dx_p1Point hrem_ne 0, ← ord_p1OfRatFunc_p1Point 0,
        show rem = algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) (64 * q) by
          simp [rem, P, Q, map_mul, map_ofNat],
        p1OfRatFunc_div, (p1Point 0).ord_div
          (p1OfRatFunc_ne_zero (RatFunc.algebraMap_ne_zero hp0))
          (p1OfRatFunc_ne_zero (RatFunc.algebraMap_ne_zero (mul_ne_zero (by norm_num) hq_ne0))),
        ord_p1OfRatFunc_p1Point, ord_p1OfRatFunc_p1Point,
        Place.ord_adicOfIrreducible_algebraMap, Place.ord_adicOfIrreducible_algebraMap]
      have hndvd : ¬ (Polynomial.X - Polynomial.C (0 : C)) ∣ 64 * q := fun hdvd ↦ by
        have := congrArg (Polynomial.eval 0) hdvd.choose_spec
        simp [hq_eval0] at this
      rw [multiplicity_eq_zero_of_not_dvd hndvd]; omega
    change kres (p1Point 0) ω = _
    dsimp only [ω]; rw [hdec, p1OfRatFunc_add, p1OfRatFunc_add, add_smul, add_smul, kres_add,
      kres_add, kres_C_div_X_sub_C_pow_p1Dx (by decide : 2 ≤ 2) 0 (1 / 32) (p1Point 0),
      kres_C_div_X_sub_C_p1Point_self 0 (11 / 64), hrem_res, zero_add, add_zero]
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_kres_ne_zero hω
    ⟨p1Point 0, (hhigh_mem _).mpr (Or.inl rfl), by rw [hres0]; norm_num⟩
  refine ⟨hω, (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen, hzeros, hk_inf, hsimp, hhigh, hk0,
    hk1, hk2⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  obtain ⟨hdvd, hne⟩ := algorithm_step2_single_zero φ hdeg hpb hgen hω hzeros
  rw [hk_inf] at hdvd hne
  have hdeg3 : φ.degree = 3 := by
    have hle : φ.degree ≤ 9 := Nat.le_of_dvd (by decide) hdvd
    interval_cases φ.degree
    all_goals first | rfl | exact absurd hdvd (by decide) | exact absurd hne (by decide)
  have hQ₀ : restrictPlace φ (p1Point 0) ∈ higherPolesFinset hη :=
    (obv_higher_pole hpb hη hω).2.1 _ ((hhigh_mem _).mpr (Or.inl rfl))
  have he0 : ramificationIndex φ (p1Point 0) = 1 := Nat.eq_one_of_dvd_one
    (by simpa [hk0] using ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω (p1Point 0))
  have hfib_sub : fiberPlaces φ (restrictPlace φ (p1Point 0)) ⊆
      {p1Point 0, p1Point 1, p1Point 2} := fun P hP ↦ by
    rcases (hhigh_mem P).mp ((obv_higher_pole hpb hη hω).2.2 _ hQ₀ P hP) with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have he_le2 : ramificationIndex φ (p1Point 2) ≤ 3 := by
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ (p1Point 2))
    have hmem : p1Point 2 ∈ fiberPlaces φ (restrictPlace φ (p1Point 2)) :=
      (mem_fiberPlaces_iff φ _ _).mpr rfl
    have hle := Finset.single_le_sum (f := ramificationIndex φ) (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  have hnot2 : p1Point 2 ∉ fiberPlaces φ (restrictPlace φ (p1Point 0)) := fun h2 ↦ by
    have hmul := obv_fiber_mul hpb hη hω ((mem_fiberPlaces_iff φ _ _).mpr rfl) h2
    rw [hk0, hk2, he0] at hmul; omega
  have hmem1 : p1Point 1 ∈ fiberPlaces φ (restrictPlace φ (p1Point 0)) := by
    by_contra h1
    have hsub0 : fiberPlaces φ (restrictPlace φ (p1Point 0)) ⊆ {p1Point 0} := fun P hP ↦ by
      rcases Finset.mem_insert.mp (hfib_sub hP) with rfl | h12
      · exact Finset.mem_singleton_self _
      · rcases Finset.mem_insert.mp h12 with rfl | h2
        · exact absurd hP h1
        · rw [Finset.mem_singleton] at h2; subst h2; exact absurd hP hnot2
    obtain ⟨_, _, hram0⟩ := fiberPlaces_eq_singleton_of_subset φ hsub0; omega
  have hQ₂_ne : restrictPlace φ (p1Point 2) ≠ restrictPlace φ (p1Point 0) := fun h ↦
    hnot2 ((mem_fiberPlaces_iff φ _ _).mpr h)
  have hsub2 : fiberPlaces φ (restrictPlace φ (p1Point 2)) ⊆ {p1Point 2} := fun P hP ↦ by
    have hQ₂ : restrictPlace φ (p1Point 2) ∈ higherPolesFinset hη :=
      (obv_higher_pole hpb hη hω).2.1 _ ((hhigh_mem _).mpr (Or.inr (Or.inr rfl)))
    rcases (hhigh_mem P).mp ((obv_higher_pole hpb hη hω).2.2 _ hQ₂ P hP) with rfl | rfl | rfl
    · exact absurd ((mem_fiberPlaces_iff φ _ _).mp hP) hQ₂_ne.symm
    · exact absurd (((mem_fiberPlaces_iff φ _ _).mp hP).symm.trans
        ((mem_fiberPlaces_iff φ _ _).mp hmem1)) hQ₂_ne
    · exact Finset.mem_singleton_self _
  obtain ⟨_, _, hram2⟩ := fiberPlaces_eq_singleton_of_subset φ hsub2
  have hdvd4 : ramificationIndex φ (p1Point 2) ∣ 4 := by
    simpa [hk2] using ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω (p1Point 2)
  rw [hram2, hdeg3] at hdvd4; norm_num at hdvd4

/-- **Example 5.2** (declared as `example_5_3`; `NGADE.tex:674–685`):
`ω = 2 dx / (x^3 (x^2 - 1))` on `ℙ¹` is old and of general type, pulling back from
`η = dx / (x^3 - x^2)` along `φ(x) = x^2` (`deg(φ) = 2`). -/
theorem example_5_3 (C : Type*) [Field C] [IsAlgClosed C] [CharZero C] :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (RatFunc.C (2 : C) /
        ((RatFunc.X : RatFunc C) ^ 3 * (RatFunc.X ^ 2 - 1))) • p1Dx C
    let η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X : RatFunc C) ^ 3 - RatFunc.X ^ 2)⁻¹ • p1Dx C
    ∃ (hω : ω ≠ 0) (φ : projectiveLineCurve C ⟶ projectiveLineCurve C),
      IsGeneralType ω ∧ IsOld ω ∧
        φ.degree = 2 ∧ η ≠ 0 ∧ IsPullback φ ω η ∧
        zerosFinset hω = {p1Infty C} ∧ kord hω (p1Infty C) = 3 ∧
        (simplePolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
          {p1Point 1, p1Point (-1)} ∧
        higherPolesFinset hω = {p1Point 0} ∧ kord hω (p1Point 0) = -3 := by
  classical
  intro ω η
  let c : Fin 3 → C := ![0, 1, -1]; let d : Fin 3 → ℤ := ![-3, -1, -1]
  have hc : Function.Injective c := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [c] at h
  have hx : (RatFunc.X : RatFunc C) ≠ 0 := RatFunc.X_ne_zero
  have hx1 : (RatFunc.X - 1 : RatFunc C) ≠ 0 := by
    simpa using TauCeti.RatFunc.X_sub_C_ne_zero (1 : C)
  have hxp1 : (RatFunc.X + 1 : RatFunc C) ≠ 0 := by
    simpa [sub_neg_eq_add] using TauCeti.RatFunc.X_sub_C_ne_zero (-1 : C)
  have hx2 : (RatFunc.X : RatFunc C) ^ 2 - 1 ≠ 0 := by
    rw [show (RatFunc.X : RatFunc C) ^ 2 - 1 = (RatFunc.X - 1) * (RatFunc.X + 1) by ring]
    exact mul_ne_zero hx1 hxp1
  have hω_eq : ω = p1ProdCForm (2 : C) c d := by
    dsimp only [ω, p1ProdCForm, p1ProdCRatFunc]
    rw [Fin.prod_univ_three]; simp only [c, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_zero, sub_zero, map_neg, map_one, sub_neg_eq_add,
      show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, pow_one]
    congr 2; field_simp [hx, hx1, hxp1, hx2]; ring
  have hω : ω ≠ 0 := hω_eq ▸ p1ProdCForm_ne_zero (two_ne_zero (α := C)) c d
  have hk0 : kord hω (p1Point 0) = -3 := by
    rw [kord_congr hω_eq hω (p1ProdCForm_ne_zero two_ne_zero c d)]
    exact kord_p1ProdCForm_point two_ne_zero hc d 0
  have hk_inf : kord hω (p1Infty C) = 3 := by
    rw [kord_congr hω_eq hω (p1ProdCForm_ne_zero two_ne_zero c d),
      kord_p1ProdCForm_infty two_ne_zero hc d]
    simp [d, Fin.sum_univ_three]
  have hsum_d : -(∑ i : Fin 3, d i) - 2 = 3 := by simp [d, Fin.sum_univ_three]
  have hzeros : zerosFinset hω = {p1Infty C} := by
    ext P; rw [Finset.mem_singleton, mem_zerosFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero two_ne_zero c d),
      mem_p1ProdCForm_iff_general two_ne_zero hc d (0 < ·) (by omega) P, hsum_d]
    exact ⟨fun h ↦ h.elim (·.1) fun ⟨i, _, hi⟩ ↦ by fin_cases i <;> simp [d] at hi,
      fun h ↦ Or.inl ⟨h, by omega⟩⟩
  have hsimp :
      (simplePolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
      {p1Point 1, p1Point (-1)} := by
    ext P; rw [Finset.mem_coe, mem_simplePolesFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero two_ne_zero c d),
      mem_p1ProdCForm_iff_general two_ne_zero hc d (· = -1) (by omega) P, hsum_d]
    constructor
    · rintro (⟨_, hi⟩ | ⟨i, hP, hi⟩)
      · omega
      · rw [hP]; fin_cases i <;> dsimp [c]
        · simp [d] at hi
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · rintro (rfl | rfl)
      · exact Or.inr ⟨1, rfl, by simp [d]⟩
      · exact Or.inr ⟨2, rfl, by simp [d]⟩
  have hhigh : higherPolesFinset hω = {p1Point 0} := by
    ext P; rw [Finset.mem_singleton, mem_higherPolesFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero two_ne_zero c d),
      mem_p1ProdCForm_iff_general two_ne_zero hc d (· ≤ -2) (by omega) P, hsum_d]
    constructor
    · rintro (⟨_, hi⟩ | ⟨i, hP, hi⟩)
      · omega
      · rw [hP]; fin_cases i <;> first | rfl | simp [d] at hi
    · exact fun h ↦ Or.inr ⟨0, h, by simp [d]⟩
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨p1Point 0, hhigh ▸ Finset.mem_singleton_self _⟩
    ⟨p1Point 1, Finset.mem_coe.mp (hsimp ▸ Set.mem_insert _ _)⟩
  have hη : η ≠ 0 := by
    rw [ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff, inv_eq_zero,
      show (RatFunc.X ^ 3 - RatFunc.X ^ 2 : RatFunc C) = RatFunc.X ^ 2 * (RatFunc.X - 1) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hx) hx1
  have hpb : IsPullback (sqP1Hom C) ω η := by
    rw [isPullback_iff]; dsimp only [η, ω]
    rw [sqP1Hom_pullback_p1OfRatFunc, map_inv₀, map_sub, map_pow, map_pow, sqRatFuncAlgHom_X]
    congr 2
    rw [show ((RatFunc.X : RatFunc C) ^ 2) ^ 3 - ((RatFunc.X : RatFunc C) ^ 2) ^ 2 =
        RatFunc.X ^ 4 * (RatFunc.X ^ 2 - 1) by ring,
      show (RatFunc.C (2 : C) : RatFunc C) = 2 by simp only [map_ofNat]]
    field_simp [hx, hx2]
  exact ⟨hω, sqP1Hom C, hgen, (isOld_iff ω).mpr ⟨projectiveLineCurve C, sqP1Hom C, η,
    by rw [sqP1Hom_degree], hη, (isPullback_iff _ _ _).mp hpb⟩,
    sqP1Hom_degree C, hη, hpb, hzeros, hk_inf, hsimp, hhigh, hk0⟩

/-- Counterexample refuting Algorithm Step 2 (`NGADE.tex:621`) for a single higher-order pole:
`ω = 2 dx / (x^3 (x^2 - 1))` has a unique higher pole at `0` (`kord = -3`), yet pulls back
along `φ(x) = x^2` of degree `2 = |-3 + 1|`. -/
theorem algorithm_step2_single_higherPole_counterexample (C : Type*) [Field C] [IsAlgClosed C]
    [CharZero C] :
    ∃ (ω η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C])
      (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
      (P : Place C (projectiveLineCurve C).toScheme.functionField) (hω : ω ≠ 0),
      IsGeneralType ω ∧ higherPolesFinset hω = {P} ∧ 2 ≤ φ.degree ∧ η ≠ 0 ∧
        IsPullback φ ω η ∧ φ.degree = (-kord hω P - 1).natAbs := by
  obtain ⟨hω, φ, hgen, -, hdeg, hη, hpb, -, -, -, hhigh, hk0⟩ := example_5_3 C
  exact ⟨_, _, φ, p1Point 0, hω, hgen, hhigh, by omega, hη, hpb, by rw [hdeg, hk0]; decide⟩

/-- **Example 5.3** (declared as `example_5_4`; `NGADE.tex:689–721`): for distinct
`a 0, ..., a 6 ∈ C`, the form
`((x - a 0)^2 (x - a 1) (x - a 2) / ((x - a 3) (x - a 4) (x - a 5)^2 (x - a 6)^2)) dx`
on `ℙ¹` is new and of general type. -/
theorem example_5_4 {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] (a : Fin 7 → C)
    (ha : Function.Injective a) :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc
        (((RatFunc.X - RatFunc.C (a 0)) ^ 2 * (RatFunc.X - RatFunc.C (a 1)) *
            (RatFunc.X - RatFunc.C (a 2))) /
          ((RatFunc.X - RatFunc.C (a 3)) * (RatFunc.X - RatFunc.C (a 4)) *
            (RatFunc.X - RatFunc.C (a 5)) ^ 2 * (RatFunc.X - RatFunc.C (a 6)) ^ 2)) •
        p1Dx C
    ∃ hω : ω ≠ 0,
      IsNew ω ∧ IsGeneralType ω ∧
        (zerosFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
          {p1Point (a 0), p1Point (a 1), p1Point (a 2)} ∧
        (simplePolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
          {p1Point (a 3), p1Point (a 4)} ∧
        (higherPolesFinset hω : Set (Place C (projectiveLineCurve C).toScheme.functionField)) =
          {p1Point (a 5), p1Point (a 6)} ∧
        kord hω (p1Point (a 0)) = 2 ∧ kord hω (p1Point (a 1)) = 1 ∧
        kord hω (p1Point (a 2)) = 1 ∧ kord hω (p1Point (a 5)) = -2 ∧
        kord hω (p1Point (a 6)) = -2 := by
  classical
  intro ω
  let d : Fin 7 → ℤ := ![2, 1, 1, -1, -1, -2, -2]
  have hω_eq : ω = p1ProdCForm (1 : C) a d := by
    dsimp only [ω, p1ProdCForm, p1ProdCRatFunc]
    rw [Fin.prod_univ_seven]; simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_one, one_mul, zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_neg, pow_one]
    congr 2; rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]; simp only [mul_assoc]
  have hω : ω ≠ 0 := hω_eq ▸ p1ProdCForm_ne_zero (one_ne_zero (α := C)) a d
  have hk_val : ∀ i : Fin 7, kord hω (p1Point (a i)) = d i := fun i ↦ by
    rw [kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero a d)]
    exact kord_p1ProdCForm_point one_ne_zero ha d i
  have hk0 : kord hω (p1Point (a 0)) = 2 := hk_val 0
  have hk1 : kord hω (p1Point (a 1)) = 1 := hk_val 1
  have hk2 : kord hω (p1Point (a 2)) = 1 := hk_val 2
  have hk5 : kord hω (p1Point (a 5)) = -2 := hk_val 5
  have hk6 : kord hω (p1Point (a 6)) = -2 := hk_val 6
  have hsum_d : -(∑ i : Fin 7, d i) - 2 = 0 := by simp [d, Fin.sum_univ_seven]
  have hzeros : (zerosFinset hω : Set _) = {p1Point (a 0), p1Point (a 1), p1Point (a 2)} := by
    ext P; rw [Finset.mem_coe, mem_zerosFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero a d),
      mem_p1ProdCForm_iff_general one_ne_zero ha d (0 < ·) (by omega) P, hsum_d]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hi⟩ ↦ by omega) fun ⟨i, hP, hi⟩ ↦ hP ▸ by
        fin_cases i <;> first | exact Set.mem_insert _ _ |
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _) |
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) |
          simp [d] at hi,
      fun h ↦ ?_⟩
    rcases h with rfl | rfl | rfl
    · exact Or.inr ⟨0, rfl, by simp [d]⟩
    · exact Or.inr ⟨1, rfl, by simp [d]⟩
    · exact Or.inr ⟨2, rfl, by simp [d]⟩
  have hsimp : (simplePolesFinset hω : Set _) = {p1Point (a 3), p1Point (a 4)} := by
    ext P; rw [Finset.mem_coe, mem_simplePolesFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero a d),
      mem_p1ProdCForm_iff_general one_ne_zero ha d (· = -1) (by omega) P, hsum_d]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hi⟩ ↦ by omega) fun ⟨i, hP, hi⟩ ↦ hP ▸ by
        fin_cases i <;> first | exact Set.mem_insert _ _ |
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _) | simp [d] at hi,
      fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact Or.inr ⟨3, rfl, by simp [d]⟩
    · exact Or.inr ⟨4, rfl, by simp [d]⟩
  have hhigh : (higherPolesFinset hω : Set _) = {p1Point (a 5), p1Point (a 6)} := by
    ext P; rw [Finset.mem_coe, mem_higherPolesFinset_iff,
      kord_congr hω_eq hω (p1ProdCForm_ne_zero one_ne_zero a d),
      mem_p1ProdCForm_iff_general one_ne_zero ha d (· ≤ -2) (by omega) P, hsum_d]
    refine ⟨fun h ↦ h.elim (fun ⟨_, hi⟩ ↦ by omega) fun ⟨i, hP, hi⟩ ↦ hP ▸ by
        fin_cases i <;> first | exact Set.mem_insert _ _ |
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _) | simp [d] at hi,
      fun h ↦ ?_⟩
    rcases h with rfl | rfl
    · exact Or.inr ⟨5, rfl, by simp [d]⟩
    · exact Or.inr ⟨6, rfl, by simp [d]⟩
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨p1Point (a 5), Finset.mem_coe.mp (hhigh ▸ Set.mem_insert _ _)⟩
    ⟨p1Point (a 3), Finset.mem_coe.mp (hsimp ▸ Set.mem_insert _ _)⟩
  refine ⟨hω, (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen, hzeros, hsimp, hhigh,
    hk0, hk1, hk2, hk5, hk6⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  have he5 : ramificationIndex φ (p1Point (a 5)) = 1 := Nat.eq_one_of_dvd_one
    (by simpa [hk5] using ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω (p1Point (a 5)))
  have he6 : ramificationIndex φ (p1Point (a 6)) = 1 := Nat.eq_one_of_dvd_one
    (by simpa [hk6] using ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω (p1Point (a 6)))
  have hQ₅ : restrictPlace φ (p1Point (a 5)) ∈ higherPolesFinset hη :=
    (obv_higher_pole hpb hη hω).2.1 _ (Finset.mem_coe.mp (hhigh ▸ Set.mem_insert _ _))
  have hfib5 : fiberPlaces φ (restrictPlace φ (p1Point (a 5))) ⊆
      {p1Point (a 5), p1Point (a 6)} := fun P hP ↦ by
    have hm : P ∈ ({p1Point (a 5), p1Point (a 6)} : Set _) := by
      rw [← hhigh]; exact Finset.mem_coe.mpr ((obv_higher_pole hpb hη hω).2.2 _ hQ₅ P hP)
    rcases hm with rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hdeg2 : φ.degree = 2 := by
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ (p1Point (a 5)))
    have hle : ∑ P ∈ fiberPlaces φ (restrictPlace φ (p1Point (a 5))), ramificationIndex φ P ≤
        ∑ P ∈ ({p1Point (a 5), p1Point (a 6)} : Finset _), ramificationIndex φ P :=
      Finset.sum_le_sum_of_subset_of_nonneg hfib5 fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair (p1Point_inj.ne.mpr (ha.ne (by decide))), he5, he6] at hle; omega
  have he0 : ramificationIndex φ (p1Point (a 0)) = 1 := by
    have hdvd : ramificationIndex φ (p1Point (a 0)) ∣ 3 := by
      simpa [hk0] using ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω (p1Point (a 0))
    have hle : ramificationIndex φ (p1Point (a 0)) ≤ φ.degree := by
      have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ (p1Point (a 0)))
      exact (Finset.single_le_sum (f := ramificationIndex φ) (fun _ _ ↦ Nat.zero_le _)
        ((mem_fiberPlaces_iff φ _ _).mpr rfl)).trans hsum.le
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h | h <;> omega
  have hQ₀ : restrictPlace φ (p1Point (a 0)) ∈ zerosFinset hη := by
    by_contra hnot
    have heq := (restrictPlace_notMem_zerosFinset_iff hpb hη hω
      (Finset.mem_coe.mp (hzeros ▸ Set.mem_insert _ _))).mp hnot
    rw [he0, hk0] at heq; omega
  have hfib0_sub : fiberPlaces φ (restrictPlace φ (p1Point (a 0))) ⊆
      {p1Point (a 0), p1Point (a 1), p1Point (a 2)} := fun P hP ↦ by
    have hm : P ∈ ({p1Point (a 0), p1Point (a 1), p1Point (a 2)} : Set _) := by
      rw [← hzeros]
      exact Finset.mem_coe.mpr (fiberPlaces_subset_zerosFinset hpb hη hω hQ₀ P hP)
    rcases hm with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hmem0 : p1Point (a 0) ∈ fiberPlaces φ (restrictPlace φ (p1Point (a 0))) :=
    (mem_fiberPlaces_iff φ _ _).mpr rfl
  have hsum_erase : ∑ P ∈ (fiberPlaces φ (restrictPlace φ (p1Point (a 0)))).erase (p1Point (a 0)),
      ramificationIndex φ P = 1 := by
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ (p1Point (a 0)))
    rw [← Finset.add_sum_erase _ _ hmem0, he0, hdeg2] at hsum; omega
  obtain ⟨P₁, hP₁_erase, -⟩ := Finset.sum_pos_iff.mp (by omega :
    0 < ∑ P ∈ (fiberPlaces φ (restrictPlace φ (p1Point (a 0)))).erase (p1Point (a 0)),
      ramificationIndex φ P)
  obtain ⟨hP₁_ne, hP₁_fib⟩ := Finset.mem_erase.mp hP₁_erase
  have he1 : ramificationIndex φ P₁ = 1 := by
    have hle := Finset.single_le_sum (f := ramificationIndex φ)
      (fun _ _ ↦ Nat.zero_le _) hP₁_erase
    have hpos := ramificationIndex_pos φ P₁; omega
  have hk_eq := obv_fiber_kord_eq hpb hη hω hP₁_fib hmem0 he1 he0
  rcases Finset.mem_insert.mp (hfib0_sub hP₁_fib) with h | h
  · exact hP₁_ne h
  · rcases Finset.mem_insert.mp h with h | h
    · rw [h, hk1, hk0] at hk_eq; omega
    · rw [Finset.mem_singleton.mp h, hk2, hk0] at hk_eq; omega

end Examples

end Papers.arxiv_2408_00302
