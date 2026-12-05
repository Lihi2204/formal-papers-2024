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
public import Papers.arxiv_2408_00302.EllipticHyperelliptic
public import Papers.arxiv_2408_00302.HigherPoleFamilies

import PaperLib.FieldTheory.RatFunc.FractionDegree
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Explicit Curve Examples and Counterexamples

This module formalizes the projective-line examples and remarks of Section 4 of *New and General
Type Meromorphic $1$-forms on Curves* (`arXiv:2408.00302`) under standard Lean axioms (the
elliptic and hyperelliptic examples 4.4–4.5 live in `CurveExamplesHyperelliptic`):

1. **Remark 4.2 counterexample (`remark_zeros_hurwitz_counterexample`)**: an explicit pullback on
   `ℙ¹` whose zero orders satisfy the Hurwitz criterion `2 g_X + r + n - 1` and are distinct,
   yet the form is of general type and old.
2. **Examples 4.3 (`example_4_3_i`, `example_4_3_ii`)**: explicit new and general type `1`-forms
   on `ℙ¹` with `(r, n, m) = (5, 2, 4)` and `(3, 0, 7)`.
3. **Remark 4.8 (`remark_omegaDivisor_elliptic_witness`)**: explicit witness of a new and general
   type `1`-form in `Ω(R₁ + σ(R₁) + 2 T₀ + 4 T₁)` on any genus-`1` odd model `OddModel X 1`.

## Source correspondence

* `NGADE.tex` Section 4.1: Remark 4.2 (lines 416–418) and Examples 4.3 (lines 442–451).
* `NGADE.tex` Section 4.2: Remark 4.8 (lines 503–505).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped IntermediateField Polynomial PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section P1ExampleEngine

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private def p1ProdRatFunc {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) : RatFunc C :=
  ∏ i : Fin s, (RatFunc.X - RatFunc.C (c i)) ^ (d i)

private def p1ProdForm {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  p1OfRatFunc (p1ProdRatFunc c d) • p1Dx C

omit [IsAlgClosed C] [CharZero C] in
private theorem p1ProdForm_ne_zero {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ) :
    p1ProdForm c d ≠ 0 := by
  rw [p1ProdForm, ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff, p1ProdRatFunc]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero (d i) (TauCeti.RatFunc.X_sub_C_ne_zero (c i))

private theorem kord_p1ProdForm_point_general [DecidableEq C] {s : ℕ} (c : Fin s → C)
    (d : Fin s → ℤ) (a : C) :
    kord (p1ProdForm_ne_zero c d) (p1Point a) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ c i = a), d i := by
  have hk := kord_smul_p1Dx_p1Point
    (show p1OfRatFunc (p1ProdRatFunc c d) • p1Dx C ≠ 0 from p1ProdForm_ne_zero c d) a
  change kord (p1ProdForm_ne_zero c d) (p1Point a) = _ at hk
  rw [hk, ← ord_p1OfRatFunc_p1Point a, show p1OfRatFunc (p1ProdRatFunc c d) =
      ∏ i : Fin s, (p1X C - algebraMap C _ (c i)) ^ (d i) by
      simp only [p1ProdRatFunc, p1OfRatFunc_prod, p1OfRatFunc_zpow, p1OfRatFunc_sub,
        p1OfRatFunc_X, p1OfRatFunc_C],
    (p1Point a).ord_prod Finset.univ fun i _ ↦ zpow_ne_zero _ (p1X_sub_C_ne_zero (c i)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Place.ord_zpow]; split_ifs with h
  · rw [h, ord_p1X_sub_C_p1Point, mul_one]
  · rw [ord_p1X_sub_C_p1Point_of_ne (Ne.symm h), mul_zero]

private theorem kord_p1ProdForm_point {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (i : Fin s) :
    kord (p1ProdForm_ne_zero c d) (p1Point (c i)) = d i := by
  classical
  rw [kord_p1ProdForm_point_general,
    show Finset.univ.filter (fun j : Fin s ↦ c j = c i) = {i} by ext j; simp [hc.eq_iff],
    Finset.sum_singleton]

private theorem kord_p1ProdForm_point_of_forall_ne {s : ℕ} (c : Fin s → C) (d : Fin s → ℤ)
    {a : C} (ha : ∀ i, a ≠ c i) : kord (p1ProdForm_ne_zero c d) (p1Point a) = 0 := by
  classical
  rw [kord_p1ProdForm_point_general, Finset.filter_eq_empty_iff.mpr fun i _ h ↦ ha i h.symm,
    Finset.sum_empty]

private theorem kord_p1ProdForm_infty {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) : kord (p1ProdForm_ne_zero c d) (p1Infty C) = -(∑ i : Fin s, d i) - 2 := by
  classical
  set hω := p1ProdForm_ne_zero c d
  let F : Finset (Place C (projectiveLineCurve C).toScheme.functionField) :=
    insert (p1Infty C) (Finset.univ.image fun i : Fin s ↦ p1Point (c i))
  have hsupp : (kdiv hω).support ⊆ F := fun P hP ↦ by
    rw [WeilDivisor.mem_support_iff, coeff_kdiv] at hP
    rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · exact Finset.mem_insert_self _ _
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · push Not at ha; exact absurd (kord_p1ProdForm_point_of_forall_ne c d ha) hP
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
    Finset.sum_congr rfl fun i _ ↦ kord_p1ProdForm_point hc d i] at hdeg'
  have hdeg'' : kord hω (p1Infty C) + ∑ i : Fin s, d i = -2 := hdeg'; omega

private theorem mem_p1ProdForm_iff_general {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (pred : ℤ → Prop) (h0 : ¬ pred 0)
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    pred (kord (p1ProdForm_ne_zero c d) P) ↔
      (P = p1Infty C ∧ pred (-(∑ i : Fin s, d i) - 2)) ∨
        ∃ i : Fin s, P = p1Point (c i) ∧ pred (d i) := by
  constructor
  · intro hp; rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
    · rw [kord_p1ProdForm_infty hc d] at hp; exact Or.inl ⟨rfl, hp⟩
    · by_cases ha : ∃ i, a = c i
      · obtain ⟨i, rfl⟩ := ha; rw [kord_p1ProdForm_point hc d i] at hp
        exact Or.inr ⟨i, rfl, hp⟩
      · push Not at ha; rw [kord_p1ProdForm_point_of_forall_ne c d ha] at hp; exact absurd hp h0
  · rintro (⟨rfl, hp⟩ | ⟨i, rfl, hdi⟩)
    · rwa [kord_p1ProdForm_infty hc d]
    · rwa [kord_p1ProdForm_point hc d i]

private theorem p1ProdForm_finset_eq
    [DecidableEq (Place C (projectiveLineCurve C).toScheme.functionField)]
    {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (hsum : ∑ i : Fin s, d i = -2)
    (S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)) (pred : ℤ → Prop)
    [DecidablePred pred] (h0 : ¬ pred 0)
    (hS : ∀ P, P ∈ S ↔ pred (kord (p1ProdForm_ne_zero c d) P)) :
    S = (Finset.univ.filter (fun i : Fin s ↦ pred (d i))).image (fun i ↦ p1Point (c i)) := by
  ext P; rw [hS, mem_p1ProdForm_iff_general hc d pred h0 P, hsum]
  simp only [show -(-2 : ℤ) - 2 = 0 by norm_num]
  constructor
  · rintro (⟨_, hp⟩ | ⟨i, hP, hi⟩)
    · exact absurd hp h0
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hP.symm⟩
  · intro hP; obtain ⟨i, hi, hPi⟩ := Finset.mem_image.mp hP
    exact Or.inr ⟨i, hPi.symm, (Finset.mem_filter.mp hi).2⟩

private theorem card_p1ProdForm_eq {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (hsum : ∑ i : Fin s, d i = -2)
    (S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)) (pred : ℤ → Prop)
    [DecidablePred pred] (h0 : ¬ pred 0)
    (hS : ∀ P, P ∈ S ↔ pred (kord (p1ProdForm_ne_zero c d) P)) :
    S.card = (Finset.univ.filter (fun i : Fin s ↦ pred (d i))).card := by
  classical
  rw [p1ProdForm_finset_eq hc d hsum S pred h0 hS,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hc (p1Point_injective h))]

private theorem sum_p1ProdForm_eq {s : ℕ} {c : Fin s → C} (hc : Function.Injective c)
    (d : Fin s → ℤ) (hsum : ∑ i : Fin s, d i = -2)
    (S : Finset (Place C (projectiveLineCurve C).toScheme.functionField)) (pred : ℤ → Prop)
    [DecidablePred pred] (h0 : ¬ pred 0)
    (hS : ∀ P, P ∈ S ↔ pred (kord (p1ProdForm_ne_zero c d) P)) (f : ℤ → ℤ) :
    ∑ P ∈ S, f (kord (p1ProdForm_ne_zero c d) P) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ pred (d i)), f (d i) := by
  classical
  rw [p1ProdForm_finset_eq hc d hsum S pred h0 hS,
    Finset.sum_image (fun _ _ _ _ h ↦ hc (p1Point_injective h))]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [kord_p1ProdForm_point hc d i]

omit [IsAlgClosed C] [CharZero C] in
private def p1EndAlgHom (g : RatFunc C) (hg : Transcendental C g) : RatFunc C →ₐ[C] RatFunc C :=
  (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental g hg).toAlgHom

omit [IsAlgClosed C] [CharZero C] in
private def p1EndHom (g : RatFunc C) (hg : Transcendental C g) :
    projectiveLineCurve C ⟶ projectiveLineCurve C :=
  RegularProperCurveCat.homOfAlgHom ((p1EquivRatFunc C).symm.toAlgHom.comp
    ((p1EndAlgHom g hg).comp (p1EquivRatFunc C).toAlgHom))

omit [IsAlgClosed C] [CharZero C] in
private theorem p1EndAlgHom_X (g : RatFunc C) (hg : Transcendental C g) :
    p1EndAlgHom g hg RatFunc.X = g := by simp [p1EndAlgHom]

omit [IsAlgClosed C] [CharZero C] in
private theorem p1EndHom_degree (g : RatFunc C) (hg : Transcendental C g) :
    (p1EndHom g hg).degree = Module.finrank (IntermediateField.adjoin C {g}) (RatFunc C) := by
  rw [RegularProperCurveCat.Hom.degree_def, p1EndHom,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
  set φ := (p1EquivRatFunc C).symm.toAlgHom.comp
    ((p1EndAlgHom g hg).comp (p1EquivRatFunc C).toAlgHom)
  have hrange : (p1EndAlgHom g hg).fieldRange = IntermediateField.adjoin C {g} :=
    le_antisymm (by rintro _ ⟨f, rfl⟩; exact ((RatFunc.algEquivOfTranscendental g hg) f).2)
      (IntermediateField.adjoin_simple_le_iff.mpr ⟨RatFunc.X, p1EndAlgHom_X g hg⟩)
  have hmem : ∀ {x}, x ∈ φ.fieldRange ↔ p1EquivRatFunc C x ∈ IntermediateField.adjoin C {g} := by
    intro x; rw [← hrange]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨p1EquivRatFunc C y,
        ((p1EquivRatFunc C).apply_symm_apply _).symm.trans (congrArg (p1EquivRatFunc C) hy)⟩,
      fun ⟨z, hz⟩ ↦ ⟨(p1EquivRatFunc C).symm z, (p1EquivRatFunc C).injective
        (((p1EquivRatFunc C).apply_symm_apply _).trans
          ((congrArg (p1EndAlgHom g hg) ((p1EquivRatFunc C).apply_symm_apply z)).trans hz))⟩⟩
  exact Algebra.finrank_eq_of_equiv_equiv
    { toFun := fun x ↦ ⟨p1EquivRatFunc C x.1, hmem.mp x.2⟩
      invFun := fun y ↦ ⟨(p1EquivRatFunc C).symm y.1,
        hmem.mpr (by simpa only [AlgEquiv.apply_symm_apply] using y.2)⟩
      left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
    (p1EquivRatFunc C).toRingEquiv (RingHom.ext fun _ ↦ rfl)

omit [IsAlgClosed C] [CharZero C] in
private theorem p1EndHom_pullback (g : RatFunc C) (hg : Transcendental C g) (f : RatFunc C) :
    pullbackDifferential (p1EndHom g hg) (p1OfRatFunc f • p1Dx C) =
      p1OfRatFunc (p1EndAlgHom g hg f * RatFunc.deriv g) • p1Dx C := by
  have hp_f : (p1EndHom g hg).hom.functionFieldAlgHom C (p1OfRatFunc f) =
      p1OfRatFunc (p1EndAlgHom g hg f) := by
    rw [p1EndHom, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    change (p1EquivRatFunc C).symm (p1EndAlgHom g hg (p1EquivRatFunc C (p1OfRatFunc f))) = _
    rw [p1EquivRatFunc_p1OfRatFunc, p1OfRatFunc_def]
  have hp_dx : pullbackDifferential (p1EndHom g hg) (p1Dx C) =
      p1OfRatFunc (RatFunc.deriv g) • p1Dx C := by
    conv_lhs => rw [p1Dx_def]
    rw [pullbackDifferential_D, p1EndHom,
      RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    change D C _ ((p1EquivRatFunc C).symm
      (p1EndAlgHom g hg (p1EquivRatFunc C (p1X C)))) = _
    rw [p1EquivRatFunc_p1X, p1EndAlgHom_X, ← p1OfRatFunc_def, D_p1OfRatFunc]
  rw [pullbackDifferential_smul, hp_f, hp_dx, smul_smul, p1OfRatFunc_mul]

end P1ExampleEngine

section Remark42AndExamples43

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- **Counterexample to Remark 4.2 (`NGADE.tex:416–418`)**: pulling back
`η = y^2 / (y + 27)^3 dy` along `φ(x) = x^4 - 4 x^3` produces
`ω = 4 x^8 (x - 4)^2 dx / ((x - 3)^5 (x^2 + 2x + 3)^3)`, which has `r = 2` zeros of distinct
orders `8, 2` satisfying `(8 + 1), (2 + 1) ∈ hurwitzSet (2 g + r + n - 1) = hurwitzSet 2`,
`n = 1` simple pole at `∞`, and `m = 3` higher poles, yet is `IsGeneralType` and `IsOld`.
Compare with the sharp repaired criterion `isNew_and_isGeneralType_of_zeros_hurwitz`. -/
theorem remark_zeros_hurwitz_counterexample :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (RatFunc.C (4 : C) * RatFunc.X ^ 8 * (RatFunc.X - RatFunc.C (4 : C)) ^ 2 /
        ((RatFunc.X - RatFunc.C (3 : C)) ^ 5 *
          (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)) ^ 3)) • p1Dx C
    ∃ hω : ω ≠ 0,
      (zerosFinset hω).card = 2 ∧
      (simplePolesFinset hω).card = 1 ∧
      (higherPolesFinset hω).card = 3 ∧
      (∀ P ∈ zerosFinset hω, (kord hω P + 1).natAbs ∈
        hurwitzSet (2 * (projectiveLineCurve C).toScheme.genus C +
          (zerosFinset hω).card + (simplePolesFinset hω).card - 1)) ∧
      (∃ P₀ ∈ zerosFinset hω, ∀ P ∈ zerosFinset hω, P ≠ P₀ → kord hω P ≠ kord hω P₀) ∧
      IsGeneralType ω ∧ IsOld ω := by
  classical
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : C) two_pos
  let c : Fin 5 → C := ![0, 4, 3, -1 + s, -1 - s]
  let d : Fin 5 → ℤ := ![8, 2, -5, -3, -3]
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hc : Function.Injective c := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      simp only [c, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    all_goals first
      | rfl
      | (norm_num at hij; done)
      | exact absurd (by linear_combination hij : (2 : C) * s = 0) (mul_ne_zero two_ne_zero hs0)
      | exact absurd (by linear_combination -hij : (2 : C) * s = 0) (mul_ne_zero two_ne_zero hs0)
      | (have h2 := congrArg (fun t : C ↦ (t + 1) ^ 2) hij
         ring_nf at h2; rw [hs] at h2; norm_num at h2)
  have hquad : RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C) =
      (RatFunc.X - RatFunc.C (-1 + s)) * (RatFunc.X - RatFunc.C (-1 - s)) := by
    have h2 : s ^ 2 = -2 := hs
    calc RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)
        = RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (1 - s ^ 2) := by
          congr 1; rw [h2]; norm_num
      _ = (RatFunc.X - RatFunc.C (-1 + s)) * (RatFunc.X - RatFunc.C (-1 - s)) := by
          simp only [map_sub, map_add, map_neg, map_one, map_pow, map_ofNat]; ring
  let u4 : Cˣ := Units.mk0 (4 : C) (by norm_num)
  let ωbase := p1ProdForm c d
  have hω_eq : (p1OfRatFunc (RatFunc.C (4 : C) * RatFunc.X ^ 8 *
        (RatFunc.X - RatFunc.C (4 : C)) ^ 2 /
        ((RatFunc.X - RatFunc.C (3 : C)) ^ 5 *
          (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)) ^ 3)) • p1Dx C) =
      algebraMap C (projectiveLineCurve C).toScheme.functionField (u4 : C) • ωbase := by
    dsimp only [ωbase]; rw [p1ProdForm, ← p1OfRatFunc_C (u4 : C), smul_smul, ← p1OfRatFunc_mul]
    congr 2; rw [p1ProdRatFunc]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, c, d, u4, Units.val_mk0,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, map_zero, sub_zero, zpow_ofNat,
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) from rfl, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl,
      zpow_neg, zpow_natCast, hquad]
    simp only [div_eq_mul_inv, mul_pow, mul_inv_rev, mul_assoc]
    congr 3; rw [mul_comm, mul_assoc, mul_left_comm]
  have hωb : ωbase ≠ 0 := p1ProdForm_ne_zero c d
  have hω : (p1OfRatFunc (RatFunc.C (4 : C) * RatFunc.X ^ 8 *
        (RatFunc.X - RatFunc.C (4 : C)) ^ 2 /
        ((RatFunc.X - RatFunc.C (3 : C)) ^ 5 *
          (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)) ^ 3)) • p1Dx C) ≠
      0 := by
    rw [hω_eq]; exact smul_ne_zero ((map_ne_zero _).mpr u4.ne_zero) hωb
  have hk_eq (P) : kord hω P = kord hωb P := by
    have := kord_smul_const hωb u4 P (smul_ne_zero ((map_ne_zero _).mpr u4.ne_zero) hωb)
    rwa [← kord_congr hω_eq hω (smul_ne_zero ((map_ne_zero _).mpr u4.ne_zero) hωb) P] at this
  have hd_sum : ∑ i : Fin 5, d i = -1 := by decide
  have hk_inf : kord hωb (p1Infty C) = -1 := by
    rw [kord_p1ProdForm_infty hc d, hd_sum]; norm_num
  have hzeros_eq : zerosFinset hω = {p1Point (0 : C), p1Point (4 : C)} := by
    ext P; rw [mem_zerosFinset_iff, hk_eq, mem_p1ProdForm_iff_general hc d (0 < ·) (by omega),
      hd_sum, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, h⟩ | ⟨i, rfl, hi⟩)
      · norm_num at h
      · fin_cases i <;> dsimp only [c, d] at hi ⊢ <;>
          first | exact absurd hi (by decide) | (left; rfl) | (right; rfl)
    · rintro (rfl | rfl) <;> [exact Or.inr ⟨0, rfl, by decide⟩; exact Or.inr ⟨1, rfl, by decide⟩]
  have hsimp_eq : simplePolesFinset hω = {p1Infty C} := by
    ext P; rw [mem_simplePolesFinset_iff, hk_eq,
      mem_p1ProdForm_iff_general hc d (· = -1) (by omega), hd_sum, Finset.mem_singleton]
    constructor
    · rintro (⟨rfl, _⟩ | ⟨i, _, hi⟩)
      · rfl
      · fin_cases i <;> exact absurd hi (by decide)
    · rintro rfl; exact Or.inl ⟨rfl, by norm_num⟩
  have hhigh_eq : higherPolesFinset hω =
      {p1Point (3 : C), p1Point (-1 + s), p1Point (-1 - s)} := by
    ext P; rw [mem_higherPolesFinset_iff, hk_eq,
      mem_p1ProdForm_iff_general hc d (· ≤ -2) (by omega), hd_sum,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (⟨_, h⟩ | ⟨i, rfl, hi⟩)
      · norm_num at h
      · fin_cases i <;> dsimp only [c, d] at hi ⊢ <;>
          first | exact absurd hi (by decide) | (left; rfl) | (right; left; rfl) |
            (right; right; rfl)
    · rintro (rfl | rfl | rfl)
      · exact Or.inr ⟨2, rfl, by decide⟩
      · exact Or.inr ⟨3, rfl, by decide⟩
      · exact Or.inr ⟨4, rfl, by decide⟩
  have hcard_z : (zerosFinset hω).card = 2 := by
    rw [hzeros_eq, Finset.card_pair (p1Point_injective.ne (by norm_num))]
  have hcard_s : (simplePolesFinset hω).card = 1 := by rw [hsimp_eq, Finset.card_singleton]
  have hcard_h : (higherPolesFinset hω).card = 3 := by
    rw [hhigh_eq, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact p1Point_injective.ne (hc.ne (by decide : (3 : Fin 5) ≠ 4))
    · simp only [Finset.mem_insert, Finset.mem_singleton, p1Point_inj]
      rintro (h | h)
      · exact absurd h (hc.ne (by decide : (2 : Fin 5) ≠ 3))
      · exact absurd h (hc.ne (by decide : (2 : Fin 5) ≠ 4))
  have hhur : ∀ P ∈ zerosFinset hω, (kord hω P + 1).natAbs ∈
      hurwitzSet (2 * (projectiveLineCurve C).toScheme.genus C +
        (zerosFinset hω).card + (simplePolesFinset hω).card - 1) := fun P hP ↦ by
    rw [genus_projectiveLineCurve, hcard_z, hcard_s, show 2 * 0 + 2 + 1 - 1 = 2 by norm_num]
    rw [hzeros_eq, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · rw [hk_eq, show (0 : C) = c 0 from rfl, kord_p1ProdForm_point hc d 0,
        show (d 0 + 1).natAbs = 9 by decide, mem_hurwitzSet_iff]
      refine ⟨by norm_num, fun q hq hq2 ↦ ?_⟩
      interval_cases q <;> first | rfl | norm_num at hq
    · rw [hk_eq, show (4 : C) = c 1 from rfl, kord_p1ProdForm_point hc d 1,
        show (d 1 + 1).natAbs = 3 by decide]
      exact prime_mem_hurwitzSet_of_lt (by decide) (by decide)
  have hdist : ∃ P₀ ∈ zerosFinset hω, ∀ P ∈ zerosFinset hω, P ≠ P₀ → kord hω P ≠ kord hω P₀ := by
    refine ⟨p1Point (0 : C), by rw [hzeros_eq]; exact Finset.mem_insert_self _ _,
      fun P hP hne ↦ ?_⟩
    rw [hzeros_eq, Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl
    · exact absurd rfl hne
    · rw [hk_eq, hk_eq, show (4 : C) = c 1 from rfl, show (0 : C) = c 0 from rfl,
        kord_p1ProdForm_point hc d 1, kord_p1ProdForm_point hc d 0]; decide
  have hgen : IsGeneralType _ := isGeneralType_of_higherPole_of_simplePole hω
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  refine ⟨hω, hcard_z, hcard_s, hcard_h, hhur, hdist, hgen, ?_⟩
  let p : C[X] := Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 3
  have hp_deg : p.natDegree = 4 := by dsimp only [p]; compute_degree!
  let g : RatFunc C := RatFunc.X ^ 4 - RatFunc.C (4 : C) * RatFunc.X ^ 3
  have hg_div : g = algebraMap C[X] (RatFunc C) p / algebraMap C[X] (RatFunc C) 1 := by
    simp [g, p]
  have hg_tr : Transcendental C g := by
    rw [hg_div]
    exact RatFunc.transcendental_of_ne_C _ (RatFunc.div_ne_C_of_lt (by simp)
      (by rw [hp_deg, Polynomial.natDegree_one]; decide))
  let φ := p1EndHom g hg_tr
  have hdeg : 2 ≤ φ.degree := by
    rw [p1EndHom_degree, hg_div,
      RatFunc.finrank_adjoin_div_eq_max_natDegree isCoprime_one_right one_ne_zero,
      hp_deg, Polynomial.natDegree_one]; decide
  let ηf : RatFunc C := RatFunc.X ^ 2 / (RatFunc.X + RatFunc.C (27 : C)) ^ 3
  let η := p1OfRatFunc ηf • p1Dx C
  have hη_ne : η ≠ 0 := by
    rw [ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff]
    exact div_ne_zero (pow_ne_zero 2 RatFunc.X_ne_zero) (pow_ne_zero 3 (by
      rw [show (RatFunc.X : RatFunc C) + RatFunc.C (27 : C) = RatFunc.X - RatFunc.C (-27 : C)
        by rw [map_neg, sub_neg_eq_add]]
      exact TauCeti.RatFunc.X_sub_C_ne_zero (-27)))
  have hpb : pullbackDifferential φ η =
      p1OfRatFunc (RatFunc.C (4 : C) * RatFunc.X ^ 8 * (RatFunc.X - RatFunc.C (4 : C)) ^ 2 /
        ((RatFunc.X - RatFunc.C (3 : C)) ^ 5 *
          (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)) ^ 3)) •
        p1Dx C := by
    rw [p1EndHom_pullback]; congr 2
    have hmap_ηf : p1EndAlgHom g hg_tr ηf = g ^ 2 / (g + RatFunc.C (27 : C)) ^ 3 := by
      simp only [ηf, map_div₀, map_pow, map_add, ← RatFunc.algebraMap_eq_C, AlgHom.commutes,
        p1EndAlgHom_X]
    have hderiv_g : RatFunc.deriv g =
        RatFunc.C (4 : C) * RatFunc.X ^ 3 - RatFunc.C (12 : C) * RatFunc.X ^ 2 := by
      simp only [g, RatFunc.deriv_sub, RatFunc.deriv_pow, RatFunc.deriv_X, RatFunc.deriv_mul,
        RatFunc.deriv_C, zero_mul, zero_add, mul_one]
      simp only [map_ofNat]; ring
    have hfac_27 : g + RatFunc.C (27 : C) =
        (RatFunc.X - RatFunc.C (3 : C)) ^ 2 *
          (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C)) := by
      simp only [g, map_ofNat]; ring
    have hne_x3 : (RatFunc.X - RatFunc.C (3 : C) : RatFunc C) ≠ 0 :=
      TauCeti.RatFunc.X_sub_C_ne_zero 3
    have hne_q : (RatFunc.X ^ 2 + RatFunc.C (2 : C) * RatFunc.X + RatFunc.C (3 : C) :
        RatFunc C) ≠ 0 := by
      rw [hquad]; exact mul_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero _)
        (TauCeti.RatFunc.X_sub_C_ne_zero _)
    rw [hmap_ηf, hderiv_g, hfac_27]
    field_simp [hne_x3, hne_q]
    simp only [g, map_ofNat]; ring
  exact (isOld_iff _).mpr ⟨projectiveLineCurve C, φ, η, hdeg, hη_ne, hpb⟩

/-- **Example 4.3(i) (`NGADE.tex:444–445`)**: an explicit new and general type `1`-form on `ℙ¹`
with `(r, n, m) = (5, 2, 4)`. -/
theorem example_4_3_i :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc (((RatFunc.X - RatFunc.C (1 : C)) ^ 10 *
          (RatFunc.X - RatFunc.C (2 : C)) ^ 24 *
          (RatFunc.X - RatFunc.C (3 : C)) ^ 11 *
          (RatFunc.X - RatFunc.C (4 : C)) ^ 21 *
          (RatFunc.X - RatFunc.C (5 : C)) ^ 4) /
        ((RatFunc.X - RatFunc.C (6 : C)) *
          (RatFunc.X - RatFunc.C (7 : C)) *
          (RatFunc.X - RatFunc.C (8 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (12 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (23 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (25 : C)) ^ 20)) • p1Dx C
    ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
      (zerosFinset hω).card = 5 ∧ (simplePolesFinset hω).card = 2 ∧
      (higherPolesFinset hω).card = 4 := by
  classical
  let cℕ : Fin 11 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 12, 23, 25]
  let c : Fin 11 → C := fun i ↦ (cℕ i : C)
  let d : Fin 11 → ℤ := ![10, 24, 11, 21, 4, -1, -1, -14, -18, -18, -20]
  have hc : Function.Injective c := Nat.cast_injective.comp (by decide : Function.Injective cℕ)
  have hd_sum : ∑ i : Fin 11, d i = -2 := by decide
  have hω_eq : (p1OfRatFunc (((RatFunc.X - RatFunc.C (1 : C)) ^ 10 *
          (RatFunc.X - RatFunc.C (2 : C)) ^ 24 *
          (RatFunc.X - RatFunc.C (3 : C)) ^ 11 *
          (RatFunc.X - RatFunc.C (4 : C)) ^ 21 *
          (RatFunc.X - RatFunc.C (5 : C)) ^ 4) /
        ((RatFunc.X - RatFunc.C (6 : C)) *
          (RatFunc.X - RatFunc.C (7 : C)) *
          (RatFunc.X - RatFunc.C (8 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (12 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (23 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (25 : C)) ^ 20)) • p1Dx C) =
      p1ProdForm c d := by
    congr 2; rw [p1ProdRatFunc]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, c, cℕ, d, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_one, Nat.cast_ofNat, zpow_ofNat,
      show (-1 : ℤ) = -((1 : ℕ) : ℤ) from rfl, show (-14 : ℤ) = -((14 : ℕ) : ℤ) from rfl,
      show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, show (-20 : ℤ) = -((20 : ℕ) : ℤ) from rfl,
      zpow_neg, pow_one]
    simp only [div_eq_mul_inv, mul_inv_rev]; ac_rfl
  rw [hω_eq]; let hω := p1ProdForm_ne_zero c d
  have hcz : (zerosFinset hω).card = 5 := by
    rw [card_p1ProdForm_eq hc d hd_sum _ (0 < ·) (by omega) (mem_zerosFinset_iff hω)]; decide
  have hcs : (simplePolesFinset hω).card = 2 := by
    rw [card_p1ProdForm_eq hc d hd_sum _ (· = -1) (by omega) (mem_simplePolesFinset_iff hω)]
    decide
  have hch : (higherPolesFinset hω).card = 4 := by
    rw [card_p1ProdForm_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω)]
    decide
  have hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈
      hurwitzSet (2 * (projectiveLineCurve C).toScheme.genus C +
        (zerosFinset hω).card + (simplePolesFinset hω).card - 1) := fun S hS ↦ by
    rw [genus_projectiveLineCurve, hcz, hcs]
    rw [p1ProdForm_finset_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω),
      Finset.mem_image] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [kord_p1ProdForm_point hc d i]; fin_cases i <;> dsimp only [d] at hi ⊢
    all_goals first | exact absurd hi (by decide) | (apply prime_mem_hurwitzSet_of_lt <;> decide)
  have hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀ := by
    refine ⟨p1Point (c 7), (mem_higherPolesFinset_iff hω _).mpr
      (by rw [kord_p1ProdForm_point hc d 7]; decide), fun S hS hne ↦ ?_⟩
    rw [p1ProdForm_finset_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω),
      Finset.mem_image] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [kord_p1ProdForm_point hc d i, kord_p1ProdForm_point hc d 7]
    fin_cases i <;> dsimp only [d] at hi ⊢
    all_goals first | exact absurd hi (by decide) | exact absurd rfl hne | decide
  have hng := isNew_and_isGeneralType_of_simplePoles_nonempty hω
    (by omega) (by omega) (by omega) hhur hdist
  exact ⟨hω, hng.1, hng.2, hcz, hcs, hch⟩

/-- **Example 4.3(ii) (`NGADE.tex:446–448`)**: an explicit new and general type `1`-form on `ℙ¹`
with `(r, n, m) = (3, 0, 7)`. -/
theorem example_4_3_ii :
    let ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      p1OfRatFunc ((RatFunc.X ^ 103 * (RatFunc.X - RatFunc.C (2 : C)) ^ 2 *
          (RatFunc.X - RatFunc.C (3 : C)) ^ 3) /
        ((RatFunc.X - RatFunc.C (1 : C)) ^ 12 *
          (RatFunc.X - RatFunc.C (5 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (6 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (7 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (8 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (9 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (10 : C)) ^ 20)) • p1Dx C
    ∃ hω : ω ≠ 0, IsNew ω ∧ IsGeneralType ω ∧
      (zerosFinset hω).card = 3 ∧ (simplePolesFinset hω).card = 0 ∧
      (higherPolesFinset hω).card = 7 := by
  classical
  let cℕ : Fin 10 → ℕ := ![0, 2, 3, 1, 5, 6, 7, 8, 9, 10]
  let c : Fin 10 → C := fun i ↦ (cℕ i : C)
  let d : Fin 10 → ℤ := ![103, 2, 3, -12, -14, -14, -14, -18, -18, -20]
  have hc : Function.Injective c := Nat.cast_injective.comp (by decide : Function.Injective cℕ)
  have hd_sum : ∑ i : Fin 10, d i = -2 := by decide
  have hω_eq : (p1OfRatFunc ((RatFunc.X ^ 103 * (RatFunc.X - RatFunc.C (2 : C)) ^ 2 *
          (RatFunc.X - RatFunc.C (3 : C)) ^ 3) /
        ((RatFunc.X - RatFunc.C (1 : C)) ^ 12 *
          (RatFunc.X - RatFunc.C (5 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (6 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (7 : C)) ^ 14 *
          (RatFunc.X - RatFunc.C (8 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (9 : C)) ^ 18 *
          (RatFunc.X - RatFunc.C (10 : C)) ^ 20)) • p1Dx C) = p1ProdForm c d := by
    congr 2; rw [p1ProdRatFunc]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, c, cℕ, d, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      map_zero, sub_zero, zpow_ofNat,
      show (-12 : ℤ) = -((12 : ℕ) : ℤ) from rfl, show (-14 : ℤ) = -((14 : ℕ) : ℤ) from rfl,
      show (-18 : ℤ) = -((18 : ℕ) : ℤ) from rfl, show (-20 : ℤ) = -((20 : ℕ) : ℤ) from rfl,
      zpow_neg]
    simp only [div_eq_mul_inv, mul_inv_rev]; ac_rfl
  rw [hω_eq]; let hω := p1ProdForm_ne_zero c d
  have hcz : (zerosFinset hω).card = 3 := by
    rw [card_p1ProdForm_eq hc d hd_sum _ (0 < ·) (by omega) (mem_zerosFinset_iff hω)]; decide
  have hcs_empty : simplePolesFinset hω = ∅ := by
    rw [p1ProdForm_finset_eq hc d hd_sum _ (· = -1) (by omega) (mem_simplePolesFinset_iff hω),
      show Finset.univ.filter (fun i : Fin 10 ↦ d i = -1) = ∅ by decide, Finset.image_empty]
  have hcs : (simplePolesFinset hω).card = 0 := by rw [hcs_empty, Finset.card_empty]
  have hch : (higherPolesFinset hω).card = 7 := by
    rw [card_p1ProdForm_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω)]
    decide
  have hhur : ∀ S ∈ higherPolesFinset hω, Nat.Prime (-kord hω S - 1).natAbs ∧
      (-kord hω S - 1).natAbs ∈
        hurwitzSet (2 * (projectiveLineCurve C).toScheme.genus C +
          (zerosFinset hω).card + (higherPolesFinset hω).card) := fun S hS ↦ by
    rw [genus_projectiveLineCurve, hcz, hch]
    rw [p1ProdForm_finset_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω),
      Finset.mem_image] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [kord_p1ProdForm_point hc d i]; fin_cases i <;> dsimp only [d] at hi ⊢
    all_goals first
      | exact absurd hi (by decide)
      | exact ⟨by decide, by apply prime_mem_hurwitzSet_of_lt <;> decide⟩
  have hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀ := by
    refine ⟨p1Point (c 3), (mem_higherPolesFinset_iff hω _).mpr
      (by rw [kord_p1ProdForm_point hc d 3]; decide), fun S hS hne ↦ ?_⟩
    rw [p1ProdForm_finset_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω),
      Finset.mem_image] at hS
    obtain ⟨i, hi, rfl⟩ := hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [kord_p1ProdForm_point hc d i, kord_p1ProdForm_point hc d 3]
    fin_cases i <;> dsimp only [d] at hi ⊢
    all_goals first | exact absurd hi (by decide) | exact absurd rfl hne | decide
  have hzero : ∃ P₀ ∈ zerosFinset hω,
      (∑ S ∈ higherPolesFinset hω, ((-kord hω S : ℤ) - 1)) ≤ kord hω P₀ := by
    refine ⟨p1Point (c 0), (mem_zerosFinset_iff hω _).mpr
      (by rw [kord_p1ProdForm_point hc d 0]; decide), ?_⟩
    rw [sum_p1ProdForm_eq hc d hd_sum _ (· ≤ -2) (by omega) (mem_higherPolesFinset_iff hω)
      (fun x ↦ -x - 1), kord_p1ProdForm_point hc d 0]; decide
  have hng := isNew_and_isGeneralType_of_no_simplePoles hω (by omega) hcs_empty (by omega)
    hhur hdist hzero
  exact ⟨hω, hng.1, hng.2, hcz, hcs, hch⟩

end Remark42AndExamples43

section Remark48

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem kord_smul_unit_ell {X : RegularProperCurveCat C} {f : X.toScheme.functionField}
    (hf : f ≠ 0) {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (P : Place C X.toScheme.functionField) :
    kord (smul_ne_zero hf hω) P = P.ord f + kord hω P := by
  let uf : X.toScheme.functionFieldˣ := Units.mk0 f hf
  rw [← coeff_kdiv, kdiv_congr (show f • ω = uf • ω from rfl) _ (smul_ne_zero uf.ne_zero hω),
    kdiv_smul hω uf, WeilDivisor.coeff_add, Divisor.coeff_principal, coeff_kdiv]; rfl

omit [IsAlgClosed C] [CharZero C] in
private theorem ord_x_sub_eq_zero_of_ord_eq_one_ell {X : RegularProperCurveCat C} {g : ℕ}
    (M : OddModel X g) {P : Place C X.toScheme.functionField} {a b : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hba : b ≠ a) :
    P.ord (M.x - algebraMap C X.toScheme.functionField b) = 0 := by
  by_contra h0
  have hd1 : (M.x - algebraMap C _ a) + -(M.x - algebraMap C _ b) =
      algebraMap C X.toScheme.functionField (b - a) := by simp only [map_sub]; ring
  have hle1 := P.min_ord_le_ord_add (f := M.x - algebraMap C _ a) (g := -(M.x - algebraMap C _ b))
    (hd1 ▸ (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hba))
  rw [hd1, P.ord_algebraMap, hPa, Place.ord_neg] at hle1
  have hd2 : -(M.x - algebraMap C _ a) + algebraMap C X.toScheme.functionField (b - a) =
      -(M.x - algebraMap C _ b) := by simp only [map_sub]; ring
  have hle2 := P.min_ord_le_ord_add (f := -(M.x - algebraMap C _ a))
    (g := algebraMap C _ (b - a)) (hd2 ▸ neg_ne_zero.mpr (M.x_sub_ne_zero b))
  rw [hd2, Place.ord_neg, Place.ord_neg, hPa, P.ord_algebraMap] at hle2; omega

/-- **Remark 4.8 (`NGADE.tex:503–505`)**: for any non-`2`-torsion place `R₁` (`σ(R₁) ≠ R₁`) and
distinct `2`-torsion places `T₀, T₁` on an elliptic curve `OddModel X 1`, the space
`Ω(R₁ + σ(R₁) + 2 T₀ + 4 T₁)` contains a new and general type `1`-form. -/
theorem remark_omegaDivisor_elliptic_witness {X : RegularProperCurveCat C} (M : OddModel X 1)
    {R₁ : Place C X.toScheme.functionField} (hR₁ : M.conjugatePlace R₁ ≠ R₁) :
    let D : Divisor C X.toScheme.functionField :=
      WeilDivisor.ofPoint R₁ + WeilDivisor.ofPoint (M.conjugatePlace R₁) +
        (2 : ℤ) • WeilDivisor.ofPoint (M.specialPlace 0) +
        (4 : ℤ) • WeilDivisor.ofPoint (M.specialPlace 1)
    ∃ ω ∈ omegaDivisor X D, IsNew ω ∧ IsGeneralType ω := by
  classical
  obtain ⟨a, ha, hR₁x, hR₁y⟩ : ∃ a : C, (∀ t, a ≠ M.e t) ∧
      R₁.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧ R₁.ord M.y = 0 := by
    rcases M.place_trichotomy R₁ with hinf | ⟨t, hsp⟩ | ⟨a, ha, hxa, hy0, -⟩
    · exact absurd (hinf ▸ M.conjugatePlace_inftyPlace) hR₁
    · exact absurd (hsp ▸ M.conjugatePlace_specialPlace t) hR₁
    · exact ⟨a, ha, hxa, hy0⟩
  let k : Fin (2 * 1 + 1) → ℤ := ![-2, -3, 0]
  let ω₀ := M.meromorphicForm ![] ![] ![] ![] ![] k 1
  let hω₀ := M.meromorphicForm_ne_zero ![] ![] ![] ![] ![] k 1
  let f : X.toScheme.functionField := (M.x - algebraMap C X.toScheme.functionField a)⁻¹
  have hf : f ≠ 0 := inv_ne_zero (M.x_sub_ne_zero a)
  let ω := f • ω₀
  have hω : ω ≠ 0 := smul_ne_zero hf hω₀
  have hk_eq (P : Place C X.toScheme.functionField) :
      kord hω P = -P.ord (M.x - algebraMap C X.toScheme.functionField a) + kord hω₀ P := by
    rw [kord_smul_unit_ell hf hω₀ P, Place.ord_inv]
  have hk_inf : kord hω M.inftyPlace = 6 := by
    rw [hk_eq, M.ord_inftyPlace_x_sub a, M.kord_meromorphicForm_elliptic_inftyPlace]; decide
  have hk_sp (t : Fin (2 * 1 + 1)) : kord hω (M.specialPlace t) = 2 * k t + 2 := by
    rw [hk_eq, M.ord_specialPlace_x_sub_of_ne t (ha t).symm, neg_zero, zero_add,
      M.kord_meromorphicForm_specialPlace ![] ![] ![] ![] ![] k 1 t
        (fun i ↦ i.elim0) (fun j ↦ j.elim0) (fun s ↦ s.elim0)]
    ring
  have hk_ord_zero {P : Place C X.toScheme.functionField} {b : C} (hb : ∀ t, b ≠ M.e t)
      (hPb : P.ord (M.x - algebraMap C X.toScheme.functionField b) = 1) (hy0 : P.ord M.y = 0) :
      kord hω₀ P = 0 := by
    rw [M.kord_meromorphicForm_ordinary ![] ![] ![] ![] ![] k 1 hPb hy0
      (fun j ↦ j.elim0) (fun s ↦ s.elim0) (fun t ↦ (hb t).symm),
      Finset.univ_eq_empty, Finset.sum_empty]
  have hk_ord_a {P : Place C X.toScheme.functionField}
      (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0) :
      kord hω P = -1 := by
    rw [hk_eq, hPa, hk_ord_zero ha hPa hy0, add_zero]
  have hfib_a : ∀ P : Place C X.toScheme.functionField,
      0 < P.ord (M.x - algebraMap C X.toScheme.functionField a) →
        P = R₁ ∨ P = M.conjugatePlace R₁ := by
    have hne : ∏ t : Fin 3, (a - M.e t) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (ha t)
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t : Fin 3, (a - M.e t)) two_pos
    obtain ⟨_, -, -, -, -, -, -, hfib⟩ := M.exists_ordinaryPair
      (fun h0 ↦ hne (by rw [← hb, h0, zero_pow two_ne_zero])) hb
    intro P hP; rcases hfib R₁ (by omega) with rfl | rfl
    · exact hfib P hP
    · simpa only [M.conjugatePlace_conjugatePlace, or_comm] using hfib P hP
  have hk0 : k 0 = -2 := rfl; have hk1 : k 1 = -3 := rfl; have hk2 : k 2 = 0 := rfl
  have hmem : ω ∈ omegaDivisor X (WeilDivisor.ofPoint R₁ +
      WeilDivisor.ofPoint (M.conjugatePlace R₁) +
      (2 : ℤ) • WeilDivisor.ofPoint (M.specialPlace 0) +
      (4 : ℤ) • WeilDivisor.ofPoint (M.specialPlace 1)) := by
    rw [mem_omegaDivisor_iff]; intro hω'; refine WeilDivisor.le_iff.mpr fun P ↦ ?_
    rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl hω' hω, WeilDivisor.coeff_add,
      WeilDivisor.coeff_add, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]
    have hnn (P' : Place C X.toScheme.functionField) :
        0 ≤ (WeilDivisor.ofPoint R₁).coeff P' ∧
          0 ≤ (WeilDivisor.ofPoint (M.conjugatePlace R₁)).coeff P' ∧
          0 ≤ (WeilDivisor.ofPoint (M.specialPlace 0)).coeff P' ∧
          0 ≤ (WeilDivisor.ofPoint (M.specialPlace 1)).coeff P' := by
      have h0 (Q : Place C X.toScheme.functionField) : 0 ≤ (WeilDivisor.ofPoint Q).coeff P' := by
        by_cases h : Q = P'
        · rw [h, WeilDivisor.coeff_ofPoint_self]; norm_num
        · rw [WeilDivisor.coeff_ofPoint_of_ne (Ne.symm h)]
      exact ⟨h0 _, h0 _, h0 _, h0 _⟩
    rcases M.place_trichotomy P with rfl | ⟨t, rfl⟩ | ⟨b, hb, hPb, hPy, -⟩
    · rw [hk_inf]; have := hnn M.inftyPlace; linarith
    · rw [hk_sp t]; fin_cases t <;>
        [ (simp only [Fin.zero_eta]; rw [hk0, WeilDivisor.coeff_ofPoint_self]);
          (simp only [Fin.mk_one]; rw [hk1, WeilDivisor.coeff_ofPoint_self]);
          (simp only [Fin.reduceFinMk]; rw [hk2]) ] <;>
        [have := hnn (M.specialPlace 0); have := hnn (M.specialPlace 1);
         have := hnn (M.specialPlace 2)] <;> linarith
    · obtain ⟨h1, h2, h3, h4⟩ := hnn P
      by_cases hba : b = a
      · subst hba; rw [hk_ord_a hPb hPy]
        rcases hfib_a P (by omega) with rfl | rfl <;>
          simp only [WeilDivisor.coeff_ofPoint_self] at h1 h2 ⊢ <;> linarith
      · rw [hk_eq, ord_x_sub_eq_zero_of_ord_eq_one_ell M hPb (Ne.symm hba),
          hk_ord_zero hb hPb hPy]; linarith
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨M.specialPlace 0, (mem_higherPolesFinset_iff hω _).mpr (by rw [hk_sp 0, hk0]; omega)⟩
    ⟨R₁, (mem_simplePolesFinset_iff hω _).mpr (hk_ord_a hR₁x hR₁y)⟩
  have hzeros : ∀ P ∈ zerosFinset hω, P = M.inftyPlace ∨ P = M.specialPlace 2 := fun P hP ↦ by
    rw [mem_zerosFinset_iff] at hP
    rcases M.place_trichotomy P with rfl | ⟨t, rfl⟩ | ⟨b, hb, hPb, hPy, -⟩
    · exact Or.inl rfl
    · rw [hk_sp t] at hP; fin_cases t
      · simp only [Fin.zero_eta] at hP; rw [hk0] at hP; omega
      · simp only [Fin.mk_one] at hP; rw [hk1] at hP; omega
      · exact Or.inr rfl
    · by_cases hba : b = a
      · subst hba; rw [hk_ord_a hPb hPy] at hP; omega
      · rw [hk_eq, ord_x_sub_eq_zero_of_ord_eq_one_ell M hPb (Ne.symm hba),
          hk_ord_zero hb hPb hPy] at hP; omega
  refine ⟨ω, hmem, (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb⟩ := (isOld_iff ω).mp hold
  have hpb' : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb' hgen) hη
  have hQ_pos : (2 : ℤ) ≤ kord hη Q + 1 := by rw [mem_zerosFinset_iff] at hQ; omega
  have hfib_sub : fiberPlaces φ Q ⊆ {M.inftyPlace, M.specialPlace 2} := fun P hP ↦ by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hzeros P (fiberPlaces_subset_zerosFinset hpb' hη hω hQ P hP)
  have hnot (P) (hP : P ∈ fiberPlaces φ Q) : ramificationIndex φ P = 1 := by
    have hord := ord_pullbackDifferential_add_one φ hpb' hη hω P
    rw [(mem_fiberPlaces_iff φ Q P).mp hP] at hord
    have he : (1 : ℤ) ≤ ramificationIndex φ P := by exact_mod_cast ramificationIndex_pos φ P
    rcases Finset.mem_insert.mp (hfib_sub hP) with rfl | hsp
    · rw [hk_inf] at hord; have : (ramificationIndex φ M.inftyPlace : ℤ) ≤ 3 := by nlinarith
      rcases (by omega : ramificationIndex φ M.inftyPlace = 1 ∨
          ramificationIndex φ M.inftyPlace = 2 ∨ ramificationIndex φ M.inftyPlace = 3) with
        h | h | h <;> rw [h] at hord <;> omega
    · obtain rfl := Finset.mem_singleton.mp hsp; rw [hk_sp 2, hk2] at hord
      have : (ramificationIndex φ (M.specialPlace 2) : ℤ) = 1 := by nlinarith
      exact_mod_cast this
  have hcard : (fiberPlaces φ Q).card = 2 := by
    have hle1 : φ.degree ≤ (fiberPlaces φ Q).card := by
      rw [← sum_ramificationIndex_fiberPlaces_eq_degree φ Q]
      simpa using Finset.sum_le_sum fun P hP ↦ (hnot P hP).le
    have hle2 := Finset.card_le_card hfib_sub
    have hpair : ({M.inftyPlace, M.specialPlace 2} : Finset _).card ≤ 2 := Finset.card_le_two
    omega
  have heq_set : fiberPlaces φ Q = {M.inftyPlace, M.specialPlace 2} :=
    Finset.eq_of_subset_of_card_le hfib_sub
      (by rw [hcard, Finset.card_pair (M.specialPlace_ne_inftyPlace 2).symm])
  have hm1 : M.inftyPlace ∈ fiberPlaces φ Q := heq_set ▸ Finset.mem_insert_self _ _
  have hm2 : M.specialPlace 2 ∈ fiberPlaces φ Q :=
    heq_set ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have h7 := ord_pullbackDifferential_add_one φ hpb' hη hω M.inftyPlace
  have h3 := ord_pullbackDifferential_add_one φ hpb' hη hω (M.specialPlace 2)
  rw [(mem_fiberPlaces_iff φ Q _).mp hm1, hk_inf, hnot _ hm1] at h7
  rw [(mem_fiberPlaces_iff φ Q _).mp hm2, hk_sp 2, hk2, hnot _ hm2] at h3; omega

end Remark48

end Papers.arxiv_2408_00302
