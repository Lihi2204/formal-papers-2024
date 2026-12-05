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
public import Papers.arxiv_2408_00302.SimplePoleCriteria
public import Papers.arxiv_2408_00302.RatFuncForms

import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative

/-!
# Classification of `Ω(D)` on `ℙ¹` and Sharp Repaired Theorem 4.11

Formalizes Proposition 4.9 (`NGADE.tex`, lines 508–537, complete classification of `Ω(D)` on
`ℙ¹`) and the sharp repaired Theorem 4.11 (`NGADE.tex`, lines 575–590) constructing a
`min n (m / 2)`-dimensional subspace `W ≤ Ω(D)` whose every nonzero element is new and of general
type on arbitrary curves (`dim_thm_repaired_general`) as well as `ℙ¹`, elliptic, and
hyperelliptic curves.

## Formalization notes

* `NGADE.tex` Proposition 4.9 (lines 509–510) omits the trivial exceptional divisors `D = 0` and
  `D = R₁`, where `Ω(D) = ⊥` (`omegaDivisor_p1_zero_eq_bot`, `omegaDivisor_p1_ofPoint_eq_bot`).
* `NGADE.tex` Theorem 4.11 (lines 575–579) overclaims dimension `n ⌊m/2⌋` and relies on a single
  threshold `s` for all `w_i`; the sharp valid bound is `min n (m / 2)` for a constructed subspace
  using distinct primes `q_t > 2 g + n + m + 2` satisfying `q_t + 1 ≤ w_{2t+1}`
  (`dim_thm_repaired_general` and `dim_thm_*_repaired`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential
open TauCeti.AlgebraicGeometry.RegularProperCurveCat
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section LocalKordHelpers

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem kord_algebraMap_smul {X : RegularProperCurveCat C} {c : C} (hc : c ≠ 0)
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (h : algebraMap C X.toScheme.functionField c • ω ≠ 0 :=
      smul_ne_zero ((_root_.map_ne_zero _).mpr hc) hω)
    (P : Place C X.toScheme.functionField) :
    kord h P = kord hω P :=
  kord_smul_const hω (Units.mk0 c hc) P h

private theorem kord_D_cases_local {X : RegularProperCurveCat C} {h : X.toScheme.functionField}
    (hDh : D C X.toScheme.functionField h ≠ 0) (P : Place C X.toScheme.functionField) :
    (P.ord h = 0 → 0 ≤ kord hDh P) ∧ (P.ord h ≠ 0 → kord hDh P = P.ord h - 1) := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  have ht0 : t ≠ 0 := fun h0 ↦ one_ne_zero (ht.symm.trans (by rw [h0, Place.ord_zero]))
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
  let _ := hsep; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
  rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
      (isIntegrallyClosedIn_curve X) hDh (derivativeOfSeparating_smul_D htr h).symm P,
    KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
      (isIntegrallyClosedIn_curve X) ht (P.D_ne_zero_of_ord_eq_one ht), add_zero]
  refine ⟨fun hord0 ↦ P.mem_integers_iff_ord_nonneg.mp
      (P.derivativeOfSeparating_mem_integers ht htr (P.mem_integers_iff_ord_nonneg.mpr hord0.ge)),
    fun hordne ↦ ?_⟩
  have hh0 : h ≠ 0 := fun h0 ↦ hordne (by rw [h0, Place.ord_zero])
  set m : ℤ := P.ord h
  have hmF : algebraMap C X.toScheme.functionField (m : C) ≠ 0 :=
    (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hordne)
  have hm_eq : m • (t⁻¹ * h) = algebraMap C _ (m : C) * (t⁻¹ * h) := by
    rw [zsmul_eq_mul, map_intCast]
  have hlead_ne : m • (t⁻¹ * h) ≠ 0 :=
    hm_eq ▸ mul_ne_zero hmF (mul_ne_zero (inv_ne_zero ht0) hh0)
  have hord_lead : P.ord (m • (t⁻¹ * h)) = m - 1 := by
    rw [hm_eq, P.ord_mul hmF (mul_ne_zero (inv_ne_zero ht0) hh0), P.ord_algebraMap, zero_add,
      P.ord_mul (inv_ne_zero ht0) hh0, P.ord_inv, ht]; ring
  have hrem : derivativeOfSeparating htr h - m • (t⁻¹ * h) ∈ P.filtration (m - 1 + 1) := by
    rw [sub_add_cancel]
    exact P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr (P.mem_filtration_ord h)
  rw [show derivativeOfSeparating htr h = m • (t⁻¹ * h) +
      (derivativeOfSeparating htr h - m • (t⁻¹ * h)) by abel]
  rcases eq_or_ne (derivativeOfSeparating htr h - m • (t⁻¹ * h)) 0 with hr0 | hrne
  · rw [hr0, add_zero, hord_lead]
  · have hfilt := (P.mem_filtration_iff_le_ord hrne).mp hrem
    rw [P.ord_add_eq_min_of_ord_ne hlead_ne hrne (by rw [hord_lead]; omega), hord_lead,
      min_eq_left (by omega)]

private theorem kord_add_eq_left_of_lt {X : RegularProperCurveCat C}
    {ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    {P : Place C X.toScheme.functionField} (hlt : kord hω₁ P < kord hω₂ P) :
    ∃ hsum : ω₁ + ω₂ ≠ 0, kord hsum P = kord hω₁ P := by
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
  let _ := hsep; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
  let b := kaehlerBasisOfSeparating htr
  set f₁ := b.coord () ω₁; set f₂ := b.coord () ω₂
  have h₁ : ω₁ = f₁ • D C X.toScheme.functionField t := by simpa [b, f₁] using (b.sum_repr ω₁).symm
  have h₂ : ω₂ = f₂ • D C X.toScheme.functionField t := by simpa [b, f₂] using (b.sum_repr ω₂).symm
  have hDt := P.D_ne_zero_of_ord_eq_one ht
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hω₁ (by rw [h₁, h0, zero_smul])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hω₂ (by rw [h₂, h0, zero_smul])
  have hord₁ : kord hω₁ P = P.ord f₁ := by
    rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
        (isIntegrallyClosedIn_curve X) hω₁ h₁ P,
      KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
        (isIntegrallyClosedIn_curve X) ht hDt, add_zero]
  have hord₂ : kord hω₂ P = P.ord f₂ := by
    rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
        (isIntegrallyClosedIn_curve X) hω₂ h₂ P,
      KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
        (isIntegrallyClosedIn_curve X) ht hDt, add_zero]
  have hne_ord : P.ord f₁ ≠ P.ord f₂ := by rw [← hord₁, ← hord₂]; exact hlt.ne
  have hfs_ne : f₁ + f₂ ≠ 0 := fun h0 ↦ hne_ord (by
    rw [eq_neg_of_add_eq_zero_left h0, Place.ord_neg])
  have hsum_eq : ω₁ + ω₂ = (f₁ + f₂) • D C X.toScheme.functionField t := by
    rw [h₁, h₂, add_smul]
  have hsum_ne : ω₁ + ω₂ ≠ 0 := hsum_eq ▸ smul_ne_zero hfs_ne hDt
  refine ⟨hsum_ne, ?_⟩
  rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
      (isIntegrallyClosedIn_curve X) hsum_ne hsum_eq P,
    KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
      (isIntegrallyClosedIn_curve X) ht hDt, add_zero,
    P.ord_add_eq_min_of_ord_ne hf₁ hf₂ hne_ord, min_eq_left (by omega), ← hord₁]

private theorem le_kord_add {X : RegularProperCurveCat C}
    {ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]} {k : ℤ} {P : Place C X.toScheme.functionField}
    (h₁ : ∀ h : ω₁ ≠ 0, k ≤ kord h P) (h₂ : ∀ h : ω₂ ≠ 0, k ≤ kord h P)
    (hs : ω₁ + ω₂ ≠ 0) : k ≤ kord hs P := by
  rcases eq_or_ne ω₁ 0 with rfl | hω₁
  · have hs' : ω₂ ≠ 0 := by simpa only [zero_add] using hs
    rw [kord_congr (zero_add ω₂) hs hs']; exact h₂ hs'
  rcases eq_or_ne ω₂ 0 with rfl | hω₂
  · have hs' : ω₁ ≠ 0 := by simpa only [add_zero] using hs
    rw [kord_congr (add_zero ω₁) hs hs']; exact h₁ hs'
  obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
  obtain ⟨htr, hsep⟩ := P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
  let _ := hsep; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
  let b := kaehlerBasisOfSeparating htr
  set f₁ := b.coord () ω₁; set f₂ := b.coord () ω₂
  have hw₁ : ω₁ = f₁ • D C X.toScheme.functionField t := by simpa [b, f₁] using (b.sum_repr ω₁).symm
  have hw₂ : ω₂ = f₂ • D C X.toScheme.functionField t := by simpa [b, f₂] using (b.sum_repr ω₂).symm
  have hDt := P.D_ne_zero_of_ord_eq_one ht
  have hf₁ : f₁ ≠ 0 := fun h0 ↦ hω₁ (by rw [hw₁, h0, zero_smul])
  have hf₂ : f₂ ≠ 0 := fun h0 ↦ hω₂ (by rw [hw₂, h0, zero_smul])
  have hsum_eq : ω₁ + ω₂ = (f₁ + f₂) • D C X.toScheme.functionField t := by
    rw [hw₁, hw₂, add_smul]
  have hfs_ne : f₁ + f₂ ≠ 0 := fun h0 ↦ hs (by rw [hsum_eq, h0, zero_smul])
  have hord₁ : kord hω₁ P = P.ord f₁ := by
    rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
        (isIntegrallyClosedIn_curve X) hω₁ hw₁ P,
      KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
        (isIntegrallyClosedIn_curve X) ht hDt, add_zero]
  have hord₂ : kord hω₂ P = P.ord f₂ := by
    rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
        (isIntegrallyClosedIn_curve X) hω₂ hw₂ P,
      KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
        (isIntegrallyClosedIn_curve X) ht hDt, add_zero]
  have hord_sum : kord hs P = P.ord (f₁ + f₂) := by
    rw [kord_def, KaehlerDifferential.kaehlerOrder_eq_ord_add_of_smul_D X.isFunctionField
        (isIntegrallyClosedIn_curve X) hs hsum_eq P,
      KaehlerDifferential.kaehlerOrder_D_of_ord_eq_one X.isFunctionField
        (isIntegrallyClosedIn_curve X) ht hDt, add_zero]
  have hmin := P.min_ord_le_ord_add hfs_ne
  rw [hord_sum]; exact (le_min (hord₁ ▸ h₁ hω₁) (hord₂ ▸ h₂ hω₂)).trans hmin

end LocalKordHelpers

section Proposition49

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Exceptional case `D = 0` of `Ω(D)` on `ℙ¹` (`NGADE.tex:509`, omitted in Prop. 4.9). -/
theorem omegaDivisor_p1_zero_eq_bot :
    omegaDivisor (projectiveLineCurve C) 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ω hω_mem; by_contra hω
  have hneg := (mem_omegaDivisor_iff).mp hω_mem hω
  rw [neg_zero] at hneg
  have hdeg := Divisor.degree_nonneg hneg
  rw [degree_kdiv hω, genus_projectiveLineCurve] at hdeg; omega

/-- Exceptional case `D = [P]` of `Ω(D)` on `ℙ¹` (`NGADE.tex:509`, omitted in Prop. 4.9). -/
theorem omegaDivisor_p1_ofPoint_eq_bot
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    omegaDivisor (projectiveLineCurve C) (WeilDivisor.ofPoint P) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ω hω_mem; by_contra hω
  have hle := Divisor.degree_le_of_le ((mem_omegaDivisor_iff).mp hω_mem hω)
  rw [map_neg, Divisor.degree_ofPoint, placeDegree_eq_one, degree_kdiv hω,
    genus_projectiveLineCurve] at hle
  omega

/-- Exceptional case `D = [P₁] + [P₂]` (`P₁ ≠ P₂`) of `Proposition 4.9` (`NGADE.tex:509`):
every nonzero `ω ∈ Ω([P₁] + [P₂])` on `ℙ¹` is of exponential type (and old), so none is of general
type or new. -/
theorem not_exists_isGeneralType_omegaDivisor_p1_two_simple
    {P₁ P₂ : Place C (projectiveLineCurve C).toScheme.functionField} (hP : P₁ ≠ P₂)
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]}
    (hω_mem : ω ∈ omegaDivisor (projectiveLineCurve C)
      (WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂)) (hω : ω ≠ 0) :
    IsExponentialType ω ∧ IsOld ω ∧ ¬ IsGeneralType ω ∧ ¬ IsNew ω := by
  have hneg : -(WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂) = kdiv hω := by
    have hle := (mem_omegaDivisor_iff).mp hω_mem hω
    have hnn : 0 ≤ kdiv hω - -(WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂) :=
      sub_nonneg.mpr hle
    have hdeg : Divisor.degree (kdiv hω - -(WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂)) =
        0 := by
      rw [map_sub, map_neg, map_add, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
        placeDegree_eq_one, placeDegree_eq_one, degree_kdiv hω, genus_projectiveLineCurve]; norm_num
    exact (sub_eq_zero.mp ((Divisor.degree_eq_zero_iff (projectiveLineCurve C).isFunctionField
      hnn).mp hdeg)).symm
  have hord₁ : kord hω P₁ = -1 := by
    rw [← coeff_kdiv, ← hneg, WeilDivisor.coeff_neg, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP, add_zero]
  have hord₂ : kord hω P₂ = -1 := by
    rw [← coeff_kdiv, ← hneg, WeilDivisor.coeff_neg, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_of_ne hP.symm, WeilDivisor.coeff_ofPoint_self, zero_add]
  have hord_other : ∀ Q, Q ≠ P₁ → Q ≠ P₂ → kord hω Q = 0 := fun Q hQ₁ hQ₂ ↦ by
    rw [← coeff_kdiv, ← hneg, WeilDivisor.coeff_neg, WeilDivisor.coeff_add,
      WeilDivisor.coeff_ofPoint_of_ne hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ₂, add_zero, neg_zero]
  let ratPt (a : C) : (projectiveLineCurve C).toScheme.functionField :=
    p1X C - algebraMap C _ a
  have hrat_ord : ∃ u : (projectiveLineCurve C).toScheme.functionField,
      u ≠ 0 ∧ P₁.ord u = 1 ∧ P₂.ord u = -1 ∧ ∀ Q, Q ≠ P₁ → Q ≠ P₂ → Q.ord u = 0 := by
    rcases eq_p1Infty_or_exists_eq_p1Point P₁ with rfl | ⟨a, rfl⟩
    · rcases eq_p1Infty_or_exists_eq_p1Point P₂ with rfl | ⟨b, rfl⟩
      · exact absurd rfl hP
      · refine ⟨(ratPt b)⁻¹, inv_ne_zero (p1X_sub_C_ne_zero b),
          by rw [Place.ord_inv, ord_p1X_sub_C_p1Infty]; norm_num,
          by rw [Place.ord_inv, ord_p1X_sub_C_p1Point], fun Q hQ₁ hQ₂ ↦ by
            rw [Place.ord_inv, ord_p1X_sub_C_ne hQ₂ hQ₁, neg_zero]⟩
    · rcases eq_p1Infty_or_exists_eq_p1Point P₂ with rfl | ⟨b, rfl⟩
      · refine ⟨ratPt a, p1X_sub_C_ne_zero a, ord_p1X_sub_C_p1Point a,
          ord_p1X_sub_C_p1Infty a, fun Q hQ₁ hQ₂ ↦ ord_p1X_sub_C_ne hQ₁ hQ₂⟩
      · have hab : a ≠ b := fun h ↦ hP (by rw [h])
        refine ⟨ratPt a / ratPt b, div_ne_zero (p1X_sub_C_ne_zero a) (p1X_sub_C_ne_zero b),
          by rw [Place.ord_div _ (p1X_sub_C_ne_zero a) (p1X_sub_C_ne_zero b),
            ord_p1X_sub_C_p1Point, ord_p1X_sub_C_p1Point_of_ne hab, sub_zero],
          by rw [Place.ord_div _ (p1X_sub_C_ne_zero a) (p1X_sub_C_ne_zero b),
            ord_p1X_sub_C_p1Point_of_ne hab.symm, ord_p1X_sub_C_p1Point, zero_sub],
          fun Q hQ₁ hQ₂ ↦ by
            rcases eq_p1Infty_or_exists_eq_p1Point Q with rfl | ⟨d, rfl⟩
            · rw [Place.ord_div _ (p1X_sub_C_ne_zero a) (p1X_sub_C_ne_zero b),
                ord_p1X_sub_C_p1Infty, ord_p1X_sub_C_p1Infty, sub_self]
            · rw [Place.ord_div _ (p1X_sub_C_ne_zero a) (p1X_sub_C_ne_zero b),
                ord_p1X_sub_C_p1Point_of_ne fun h ↦ hQ₁ (by rw [h]),
                ord_p1X_sub_C_p1Point_of_ne fun h ↦ hQ₂ (by rw [h]), sub_self]⟩
  obtain ⟨u, hu, hu₁, hu₂, hu_other⟩ := hrat_ord
  have hu_tr : Transcendental C u := P₁.transcendental_of_ord_ne_zero (by omega)
  let _ := (projectiveLineCurve C).isFunctionField.finiteDimensional_adjoin hu_tr
  have _ := charZero_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective C C⟮u⟯)
  have hDu : D C (projectiveLineCurve C).toScheme.functionField u ≠ 0 :=
    D_ne_zero_of_separating hu_tr
  set η₀ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] := u⁻¹ • D C _ u
  have hη₀ : η₀ ≠ 0 := smul_ne_zero (inv_ne_zero hu) hDu
  have hη₀_mem : η₀ ∈ omegaDivisor (projectiveLineCurve C)
      (WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂) := by
    refine (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_add, coeff_kdiv]
    let uu : (projectiveLineCurve C).toScheme.functionFieldˣ := (Units.mk0 u hu)⁻¹
    have hk := kdiv_smul hDu uu
    have hu_eq : η₀ = (uu : (projectiveLineCurve C).toScheme.functionField) •
        KaehlerDifferential.D C _ u := by
      dsimp only [η₀, uu]; rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    have hcongr := kdiv_congr hu_eq h0 (smul_ne_zero uu.ne_zero hDu)
    have hq : kord h0 Q = -Q.ord u + kord hDu Q := by
      rw [← coeff_kdiv, hcongr, hk, WeilDivisor.coeff_add, Divisor.coeff_principal,
        Units.val_inv_eq_inv_val, Units.val_mk0, Place.ord_inv, coeff_kdiv]
    rw [hq]; by_cases hQ₁ : Q = P₁
    · subst hQ₁; rw [hu₁, (kord_D_cases_local hDu Q).2 (by omega), hu₁,
        WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP]; omega
    · by_cases hQ₂ : Q = P₂
      · subst hQ₂; rw [hu₂, (kord_D_cases_local hDu Q).2 (by omega), hu₂,
          WeilDivisor.coeff_ofPoint_of_ne hP.symm, WeilDivisor.coeff_ofPoint_self]; omega
      · have hle := (kord_D_cases_local hDu Q).1 (hu_other Q hQ₁ hQ₂)
        rw [hu_other Q hQ₁ hQ₂, WeilDivisor.coeff_ofPoint_of_ne hQ₁,
          WeilDivisor.coeff_ofPoint_of_ne hQ₂]; omega
  have hres_η₀ : kres P₁ η₀ = 1 := by
    rw [kres_def, P₁.kaehlerResidueOfPerfectField_smul_D (placeDegree_eq_one _ P₁) hu₁
      (projectiveLineCurve C).isFunctionField, ← zpow_neg_one, ← one_smul C (u ^ (-1 : ℤ)),
      map_smul, Place.residue_zpow_uniformizer]
    simp only [↓reduceIte, smul_eq_mul, mul_one]
  set c : C := kres P₁ ω
  have hc0 : c ≠ 0 := kres_ne_zero_of_kord_eq_neg_one hω hord₁
  let cη₀ : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
    algebraMap C (projectiveLineCurve C).toScheme.functionField c • η₀
  have hdiff_mem : ω - cη₀ ∈ omegaDivisor (projectiveLineCurve C) 0 := by
    have hmem2 : ω - cη₀ ∈ omegaDivisor (projectiveLineCurve C)
        (WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂) :=
      (omegaDivisor _ _).sub_mem hω_mem ((omegaDivisor _ _).smul_mem c hη₀_mem)
    have hr1 : kres P₁ (ω - cη₀) = 0 := by
      dsimp only [cη₀]; rw [kres_sub, kres_smul_const, hres_η₀, mul_one, sub_self]
    have hr2 : kres P₂ (ω - cη₀) = 0 := by
      have hfin := finsum_kres_eq_zero (ω - cη₀)
      rw [finsum_eq_single _ P₂ fun Q hQ ↦ by
        rcases eq_or_ne Q P₁ with rfl | hQ₁
        · exact hr1
        · rcases eq_or_ne (ω - cη₀) 0 with h0 | hne
          · rw [h0, kres_zero]
          · have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp hmem2 hne) Q
            rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_add,
              WeilDivisor.coeff_ofPoint_of_ne hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ,
              coeff_kdiv] at hle
            exact kres_eq_zero_of_nonneg_kord hne (by omega)] at hfin
      exact hfin
    rw [mem_omegaDivisor_iff]; intro hne; refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_zero, neg_zero, coeff_kdiv]
    have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp hmem2 hne) Q
    rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_add, coeff_kdiv] at hle
    by_cases hQ₁ : Q = P₁
    · subst hQ₁
      have hne1 : kord hne Q ≠ -1 := fun h1 ↦ kres_ne_zero_of_kord_eq_neg_one hne h1 hr1
      rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hP] at hle; omega
    · by_cases hQ₂ : Q = P₂
      · subst hQ₂
        have hne1 : kord hne Q ≠ -1 := fun h1 ↦ kres_ne_zero_of_kord_eq_neg_one hne h1 hr2
        rw [WeilDivisor.coeff_ofPoint_of_ne hP.symm, WeilDivisor.coeff_ofPoint_self] at hle; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ₁, WeilDivisor.coeff_ofPoint_of_ne hQ₂] at hle; omega
  rw [omegaDivisor_p1_zero_eq_bot, Submodule.mem_bot, sub_eq_zero] at hdiff_mem
  have hexp : IsExponentialType ω := by
    rw [isExponentialType_iff]
    refine ⟨u, c⁻¹, hu, inv_ne_zero hc0, ?_⟩
    rw [hdiff_mem]; dsimp only [cη₀, η₀]; rw [smul_smul]; congr 1
    rw [mul_inv, map_inv₀, inv_inv, mul_comm]
  have hold : IsOld ω := by
    have hu2_tr : Transcendental C (u ^ 2) :=
      P₁.transcendental_of_ord_ne_zero (by rw [Place.ord_pow, hu₁]; decide)
    let alg : (projectiveLineCurve C).toScheme.functionField →ₐ[C]
        (projectiveLineCurve C).toScheme.functionField :=
      ((C⟮u ^ 2⟯.val.comp (RatFunc.algEquivOfTranscendental (u ^ 2) hu2_tr).toAlgHom).comp
        (p1EquivRatFunc C).toAlgHom)
    let φ : projectiveLineCurve C ⟶ projectiveLineCurve C := RegularProperCurveCat.homOfAlgHom alg
    have hφ_x : φ.hom.functionFieldAlgHom C (p1X C) = u ^ 2 := by
      rw [RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
      change C⟮u ^ 2⟯.val (RatFunc.algEquivOfTranscendental (u ^ 2) hu2_tr
        (p1EquivRatFunc C (p1X C))) = u ^ 2
      rw [p1EquivRatFunc_p1X, IntermediateField.coe_val, RatFunc.algEquivOfTranscendental_X]
    have hram : ramificationIndex φ P₁ = 2 := by
      have hord := ord_pullback_eq φ P₁ (p1X C)
      rw [hφ_x, Place.ord_pow, hu₁] at hord
      rcases eq_p1Infty_or_exists_eq_p1Point (restrictPlace φ P₁) with h | ⟨a, ha⟩
      · rw [h, ord_p1X_p1Infty] at hord
        have := ramificationIndex_pos φ P₁; omega
      · rw [ha] at hord; rcases eq_or_ne a 0 with rfl | ha0
        · rw [ord_p1X_p1Point_zero] at hord; omega
        · rw [ord_p1X_p1Point_of_ne_zero ha0] at hord; omega
    have hdeg : 2 ≤ φ.degree := by
      have hle := Finset.single_le_sum (fun P _ ↦ Nat.zero_le (ramificationIndex φ P))
        ((mem_fiberPlaces_iff φ _ P₁).mpr rfl)
      rw [sum_ramificationIndex_fiberPlaces_eq_degree] at hle; omega
    let η : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
      (algebraMap C _ (c / 2) * (p1X C)⁻¹) • p1Dx C
    have hη : η ≠ 0 := by
      intro h0; dsimp only [η] at h0
      rw [← p1OfRatFunc_C, ← p1OfRatFunc_X, ← p1OfRatFunc_inv, ← p1OfRatFunc_mul,
        p1OfRatFunc_smul_p1Dx_eq_zero_iff, mul_eq_zero, inv_eq_zero, map_eq_zero] at h0
      rcases h0 with h | h
      · exact hc0 (by
          have : c = (c / 2) * 2 := by ring
          rw [this, h, zero_mul])
      · exact RatFunc.X_ne_zero h
    have hpb : pullbackDifferential φ η = ω := by
      dsimp only [η]
      rw [pullbackDifferential_smul, map_mul, AlgHom.commutes, map_inv₀,
        hφ_x, p1Dx_def, pullbackDifferential_D, hφ_x, Derivation.leibniz_pow]
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, two_smul, ← add_smul, ← two_mul, smul_smul,
        hdiff_mem]
      dsimp only [cη₀, η₀]; rw [smul_smul]; congr 1
      have h2 : (2 : (projectiveLineCurve C).toScheme.functionField) ≠ 0 := by
        rw [← map_ofNat (algebraMap C (projectiveLineCurve C).toScheme.functionField)]
        exact (_root_.map_ne_zero _).mpr two_ne_zero
      rw [map_div₀, map_ofNat]; field_simp [hu, h2]
    exact (isOld_iff ω).mpr ⟨projectiveLineCurve C, φ, η, hdeg, hη, hpb⟩
  exact ⟨hexp, hold, fun hgen ↦ (isGeneralType_iff ω).mp hgen |>.2.2.1 hexp,
    fun hnew ↦ (isNew_iff ω).mp hnew |>.2 hold⟩

/-- Exceptional case `D = w • [S]` (`2 ≤ w`) of `Proposition 4.9` (`NGADE.tex:509–510, 529–536`):
every nonzero `ω ∈ Ω(w • [S])` on `ℙ¹` is exact (hence not of general type). -/
theorem not_exists_isGeneralType_omegaDivisor_p1_single_higher
    {S : Place C (projectiveLineCurve C).toScheme.functionField} {w : ℕ}
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]}
    (hω_mem : ω ∈ omegaDivisor (projectiveLineCurve C) ((w : ℤ) • WeilDivisor.ofPoint S))
    (hω : ω ≠ 0) :
    IsExactType ω ∧ ¬ IsGeneralType ω := by
  have hneS : ∀ Q ≠ S, kres Q ω = 0 := fun Q hQ ↦ kres_eq_zero_of_nonneg_kord hω <| by
    have hle := WeilDivisor.coeff_le_coeff ((mem_omegaDivisor_iff).mp hω_mem hω) Q
    rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQ,
      mul_zero, neg_zero, coeff_kdiv] at hle
    exact hle
  have hS : kres S ω = 0 := by
    have hfin := finsum_kres_eq_zero ω
    rwa [finsum_eq_single _ S hneS] at hfin
  have hex : IsExactType ω := (isExactType_iff_forall_kres_eq_zero_on_p1 ω).mpr fun Q ↦ by
    rcases eq_or_ne Q S with rfl | hQ
    · exact hS
    · exact hneS Q hQ
  exact ⟨hex, fun hgen ↦ (isGeneralType_iff ω).mp hgen |>.2.1 hex⟩

/-- Second half of `Proposition 4.9` for `D = w • [S]` (`2 ≤ w`) on `ℙ¹`: there exists a new
(and exact) differential in `Ω(w • [S])` (`NGADE.tex:510, 536`). -/
theorem exists_isNew_isExactType_omegaDivisor_p1_single_higher
    (S : Place C (projectiveLineCurve C).toScheme.functionField) {w : ℕ} (hw : 2 ≤ w) :
    ∃ ω ∈ omegaDivisor (projectiveLineCurve C) ((w : ℤ) • WeilDivisor.ofPoint S),
      IsNew ω ∧ IsExactType ω := by
  obtain ⟨ω, hω, hS, hreg⟩ := exists_differential_single_double_pole S
  have hmem : ω ∈ omegaDivisor (projectiveLineCurve C) ((w : ℤ) • WeilDivisor.ofPoint S) :=
    (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_zsmul, coeff_kdiv, kord_congr rfl h0 hω Q]
      by_cases hQ : Q = S
      · subst hQ; rw [WeilDivisor.coeff_ofPoint_self]; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero, neg_zero]; exact hreg Q hQ
  have hnew : IsNew ω := (isNew_iff ω).mpr ⟨hω, fun hold ↦ by
    obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
    have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
    have hQ := (obv_higher_pole hpb hη hω).2.1 S ((mem_higherPolesFinset_iff hω S).mpr (by omega))
    have hfib : fiberPlaces φ (restrictPlace φ S) = {S} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨(mem_fiberPlaces_iff φ _ S).mpr rfl, fun P hP ↦ by
        have hPh := (obv_higher_pole hpb hη hω).2.2 _ hQ P hP
        rw [mem_higherPolesFinset_iff] at hPh; by_contra hPS; have := hreg P hPS; omega⟩
    have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ S)
    rw [hfib, Finset.sum_singleton] at hsum
    have hdvd := ramificationIndex_dvd_kord_add_one hpb hη hω S
    rw [hS, hsum] at hdvd
    have := Int.le_of_dvd one_pos (by simpa using dvd_neg.mpr hdvd : (φ.degree : ℤ) ∣ 1); omega⟩
  exact ⟨ω, hmem, hnew, (not_exists_isGeneralType_omegaDivisor_p1_single_higher hmem hω).1⟩

private theorem exists_isNew_general_p1_one_two
    {D : Divisor C (projectiveLineCurve C).toScheme.functionField} (hD : 0 ≤ D)
    {A B : Place C (projectiveLineCurve C).toScheme.functionField} (hAB : A ≠ B)
    (hA : 1 ≤ D.coeff A) (hB : 2 ≤ D.coeff B) :
    ∃ ω ∈ omegaDivisor (projectiveLineCurve C) D, IsNew ω ∧ IsGeneralType ω := by
  classical
  have _ := TauCeti.Place.infinite (projectiveLineCurve C).isFunctionField
  obtain ⟨Pinf, hPinf⟩ := Infinite.exists_notMem_finset ({A, B} : Finset _)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hPinf
  let D₀ : Divisor C (projectiveLineCurve C).toScheme.functionField :=
    WeilDivisor.ofPoint Pinf - WeilDivisor.ofPoint A - (2 : ℤ) • WeilDivisor.ofPoint B
  have hD₀_deg : Divisor.degree D₀ = -2 := by
    simp only [D₀, map_sub, map_zsmul, Divisor.degree_ofPoint, placeDegree_eq_one, Nat.cast_one,
      smul_eq_mul, mul_one]; norm_num
  obtain ⟨ω, hω, hkdiv⟩ := exists_omega_div_eq_on_p1 D₀ hD₀_deg
  have hordA : kord hω A = -1 := by
    rw [← coeff_kdiv, hkdiv]; simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.1),
      WeilDivisor.coeff_ofPoint_of_ne hAB]; norm_num
  have hordB : kord hω B = -2 := by
    rw [← coeff_kdiv, hkdiv]; simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.2),
      WeilDivisor.coeff_ofPoint_of_ne hAB.symm]; norm_num
  have hord_other : ∀ Q, Q ≠ Pinf → Q ≠ A → Q ≠ B → kord hω Q = 0 := fun Q h1 h2 h3 ↦ by
    rw [← coeff_kdiv, hkdiv]; simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2,
      WeilDivisor.coeff_ofPoint_of_ne h3]; norm_num
  have hmem : ω ∈ omegaDivisor (projectiveLineCurve C) D :=
    (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl h0 hω Q]
      by_cases hQP : Q = Pinf
      · subst hQP; rw [← coeff_kdiv, hkdiv]; simp only [D₀, WeilDivisor.coeff_sub,
          WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
          WeilDivisor.coeff_ofPoint_of_ne hPinf.1, WeilDivisor.coeff_ofPoint_of_ne hPinf.2]
        have hnn := WeilDivisor.coeff_le_coeff hD Q
        rw [WeilDivisor.coeff_zero] at hnn; omega
      · by_cases hQA : Q = A
        · subst hQA; rw [hordA]; omega
        · by_cases hQB : Q = B
          · subst hQB; rw [hordB]; omega
          · rw [hord_other Q hQP hQA hQB]
            have hnn := WeilDivisor.coeff_le_coeff hD Q
            rw [WeilDivisor.coeff_zero] at hnn; omega
  have hgen : IsGeneralType ω := isGeneralType_of_higherPole_of_simplePole hω
    ⟨B, (mem_higherPolesFinset_iff hω B).mpr (by rw [hordB])⟩
    ⟨A, (mem_simplePolesFinset_iff hω A).mpr hordA⟩
  refine ⟨ω, hmem, (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen⟩
  obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
  have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
  have hQB := (obv_higher_pole hpb hη hω).2.1 B ((mem_higherPolesFinset_iff hω B).mpr (by omega))
  have hfib : fiberPlaces φ (restrictPlace φ B) = {B} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(mem_fiberPlaces_iff φ _ B).mpr rfl, fun P hP ↦ by
      have hPh := (obv_higher_pole hpb hη hω).2.2 _ hQB P hP
      rw [mem_higherPolesFinset_iff] at hPh; by_contra hPB
      by_cases hPA : P = A
      · rw [hPA, hordA] at hPh; omega
      · by_cases hPP : P = Pinf
        · rw [hPP, ← coeff_kdiv, hkdiv] at hPh
          simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hPinf.1,
            WeilDivisor.coeff_ofPoint_of_ne hPinf.2] at hPh; norm_num at hPh
        · rw [hord_other P hPP hPA hPB] at hPh; omega⟩
  have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ (restrictPlace φ B)
  rw [hfib, Finset.sum_singleton] at hsum
  have hdvd := ramificationIndex_dvd_kord_add_one hpb hη hω B
  rw [hordB, hsum] at hdvd
  have := Int.le_of_dvd one_pos (by simpa using dvd_neg.mpr hdvd : (φ.degree : ℤ) ∣ 1); omega

/-- **Proposition 4.9** (`NGADE.tex`, lines 508–537): for every effective divisor `D ≥ 0` on `ℙ¹`,
`Ω(D)` contains a new and general type `1`-form unless `D = 0`, `D = [P]`, `D = [P₁] + [P₂]`
(`P₁ ≠ P₂`), or `D = w • [S]` (`2 ≤ w`). -/
theorem exists_isNew_and_isGeneralType_omegaDivisor_p1
    {D : Divisor C (projectiveLineCurve C).toScheme.functionField} (hD : 0 ≤ D)
    (h0 : D ≠ 0) (h1 : ¬ ∃ P, D = WeilDivisor.ofPoint P)
    (h2 : ¬ ∃ P₁ P₂, P₁ ≠ P₂ ∧ D = WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂)
    (hw : ¬ ∃ S w, 2 ≤ w ∧ D = (w : ℤ) • WeilDivisor.ofPoint S) :
    ∃ ω ∈ omegaDivisor (projectiveLineCurve C) D, IsNew ω ∧ IsGeneralType ω := by
  classical
  by_cases hcard3 : 3 ≤ D.support.card
  · obtain ⟨ω, hmem, hng⟩ :=
      (corollary_1_3_i hD (by rw [genus_projectiveLineCurve]; omega)).nonempty
    exact ⟨ω, hmem, hng⟩
  have hsupp_ne : D.support.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
    exact h0 hemp
  have hcard_pos : 0 < D.support.card := Finset.card_pos.mpr hsupp_ne
  rcases (by omega : D.support.card = 1 ∨ D.support.card = 2) with hcard1 | hcard2
  · obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hcard1
    have hDS : 1 ≤ D.coeff S := by
      have hne : D.coeff S ≠ 0 := WeilDivisor.mem_support_iff.mp (hS ▸ Finset.mem_singleton_self S)
      have hnn := WeilDivisor.coeff_le_coeff hD S
      rw [WeilDivisor.coeff_zero] at hnn; omega
    have hD_eq : D = D.coeff S • WeilDivisor.ofPoint S := by
      ext Q; rw [WeilDivisor.coeff_zsmul]
      rcases eq_or_ne Q S with rfl | hQS
      · rw [WeilDivisor.coeff_ofPoint_self, mul_one]
      · have hnot : Q ∉ D.support := by rw [hS, Finset.mem_singleton]; exact hQS
        rw [WeilDivisor.coeff_ofPoint_of_ne hQS, mul_zero,
          not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hnot)]
    rcases (by omega : D.coeff S = 1 ∨ 2 ≤ D.coeff S) with hc1 | hc2
    · exact absurd ⟨S, by rw [hD_eq, hc1, one_zsmul]⟩ h1
    · refine absurd ⟨S, (D.coeff S).toNat, by omega, ?_⟩ hw
      conv_lhs => rw [hD_eq]
      rw [Int.toNat_of_nonneg (by omega)]
  · obtain ⟨A, B, hAB, hAB_supp⟩ := Finset.card_eq_two.mp hcard2
    have hA_ge : 1 ≤ D.coeff A := by
      have hne : D.coeff A ≠ 0 :=
        WeilDivisor.mem_support_iff.mp (hAB_supp ▸ Finset.mem_insert_self A {B})
      have hnn := WeilDivisor.coeff_le_coeff hD A
      rw [WeilDivisor.coeff_zero] at hnn; omega
    have hB_ge : 1 ≤ D.coeff B := by
      have hne : D.coeff B ≠ 0 := WeilDivisor.mem_support_iff.mp
        (hAB_supp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
      have hnn := WeilDivisor.coeff_le_coeff hD B
      rw [WeilDivisor.coeff_zero] at hnn; omega
    by_cases hA2 : 2 ≤ D.coeff A
    · by_cases hB2 : 2 ≤ D.coeff B
      · have _ := TauCeti.Place.infinite (projectiveLineCurve C).isFunctionField
        obtain ⟨Pinf, hPinf⟩ := Infinite.exists_notMem_finset ({A, B} : Finset _)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hPinf
        let D₀ : Divisor C (projectiveLineCurve C).toScheme.functionField :=
          (2 : ℤ) • WeilDivisor.ofPoint Pinf - (2 : ℤ) • WeilDivisor.ofPoint A -
            (2 : ℤ) • WeilDivisor.ofPoint B
        have hD₀_deg : Divisor.degree D₀ = -2 := by
          simp only [D₀, map_sub, map_zsmul, Divisor.degree_ofPoint, placeDegree_eq_one,
            Nat.cast_one, smul_eq_mul, mul_one]; norm_num
        obtain ⟨ω, hω, hkdiv⟩ := exists_omega_div_eq_on_p1 D₀ hD₀_deg
        have hordP : kord hω Pinf = 2 := by
          rw [← coeff_kdiv, hkdiv]
          simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hPinf.1,
            WeilDivisor.coeff_ofPoint_of_ne hPinf.2]
          norm_num
        have hordA : kord hω A = -2 := by
          rw [← coeff_kdiv, hkdiv]
          simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.1),
            WeilDivisor.coeff_ofPoint_of_ne hAB]
          norm_num
        have hordB : kord hω B = -2 := by
          rw [← coeff_kdiv, hkdiv]
          simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.2),
            WeilDivisor.coeff_ofPoint_of_ne hAB.symm]
          norm_num
        have hord_other : ∀ Q, Q ≠ Pinf → Q ≠ A → Q ≠ B → kord hω Q = 0 := fun Q h1 h2 h3 ↦ by
          rw [← coeff_kdiv, hkdiv]
          simp only [D₀, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul,
            WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2,
            WeilDivisor.coeff_ofPoint_of_ne h3]
          norm_num
        have hmem : ω ∈ omegaDivisor (projectiveLineCurve C) D :=
          (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ by
            rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl h0 hω Q]
            by_cases hQP : Q = Pinf
            · subst hQP; rw [hordP]
              have hnn := WeilDivisor.coeff_le_coeff hD Q
              rw [WeilDivisor.coeff_zero] at hnn; omega
            · by_cases hQA : Q = A
              · subst hQA; rw [hordA]; omega
              · by_cases hQB : Q = B
                · subst hQB; rw [hordB]; omega
                · rw [hord_other Q hQP hQA hQB]
                  have hnn := WeilDivisor.coeff_le_coeff hD Q
                  rw [WeilDivisor.coeff_zero] at hnn; omega
        have hnot_ex : ¬ IsExactType ω := by
          intro hex; obtain ⟨f, hf_eq⟩ := (isExactType_iff ω).mp hex
          have hDf :
              KaehlerDifferential.D C (projectiveLineCurve C).toScheme.functionField f ≠ 0 :=
            hf_eq ▸ hω
          have hord_Pinf_ge : 0 ≤ Pinf.ord f := by
            by_contra! hlt
            have hk := (kord_D_cases_local hDf Pinf).2 hlt.ne
            rw [← kord_congr hf_eq hω hDf Pinf, hordP] at hk; omega
          obtain ⟨c, hc⟩ := (Pinf.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp
            (placeDegree_eq_one _ Pinf) f (Pinf.mem_integers_iff_ord_nonneg.mpr hord_Pinf_ge)
          set f₀ := f - algebraMap C _ c
          have hDf₀_eq :
              ω = KaehlerDifferential.D C (projectiveLineCurve C).toScheme.functionField f₀ := by
            dsimp only [f₀]; rw [hf_eq, map_sub, Derivation.map_algebraMap, sub_zero]
          have hDf₀ :
              KaehlerDifferential.D C (projectiveLineCurve C).toScheme.functionField f₀ ≠ 0 :=
            hDf₀_eq ▸ hω
          have hf₀_ne : f₀ ≠ 0 := fun hz ↦ hDf₀ (by rw [hz, map_zero])
          have hf₀_pos : 0 < Pinf.ord f₀ := (Pinf.valuation_lt_one_iff_ord_pos hf₀_ne).mp hc
          have hPinf_eq : Pinf.ord f₀ = 3 := by
            have := (kord_D_cases_local hDf₀ Pinf).2 hf₀_pos.ne'
            rw [← kord_congr hDf₀_eq hω hDf₀ Pinf, hordP] at this; omega
          have hA_eq : A.ord f₀ = -1 := by
            obtain ⟨c1, c2⟩ := kord_D_cases_local hDf₀ A
            have hk := (kord_congr hDf₀_eq hω hDf₀ A).symm.trans hordA
            rcases eq_or_ne (A.ord f₀) 0 with h0' | hne' <;> [have := c1 h0'; have := c2 hne'] <;>
              omega
          have hB_eq : B.ord f₀ = -1 := by
            obtain ⟨c1, c2⟩ := kord_D_cases_local hDf₀ B
            have hk := (kord_congr hDf₀_eq hω hDf₀ B).symm.trans hordB
            rcases eq_or_ne (B.ord f₀) 0 with h0' | hne' <;> [have := c1 h0'; have := c2 hne'] <;>
              omega
          have hQ_ge : ∀ Q, Q ≠ A → Q ≠ B → 0 ≤ Q.ord f₀ := fun Q hQA hQB ↦ by
            by_contra! hlt
            have hk := (kord_D_cases_local hDf₀ Q).2 hlt.ne
            rw [← kord_congr hDf₀_eq hω hDf₀ Q] at hk
            by_cases hQP : Q = Pinf
            · rw [hQP, hPinf_eq] at hlt; omega
            · rw [hord_other Q hQP hQA hQB] at hk; omega
          let u := Units.mk0 f₀ hf₀_ne
          have hdiv_le : (3 : ℤ) • WeilDivisor.ofPoint Pinf - WeilDivisor.ofPoint A -
              WeilDivisor.ofPoint B ≤ Divisor.principal (projectiveLineCurve C).isFunctionField u :=
            WeilDivisor.le_iff.mpr fun Q ↦ by
              rw [Divisor.coeff_principal, Units.val_mk0, WeilDivisor.coeff_sub,
                WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
              by_cases hQP : Q = Pinf
              · subst hQP
                simp only [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hPinf.1,
                  WeilDivisor.coeff_ofPoint_of_ne hPinf.2]
                omega
              · by_cases hQA : Q = A
                · subst hQA
                  simp only [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hAB,
                    WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.1)]
                  omega
                · by_cases hQB : Q = B
                  · subst hQB
                    simp only [WeilDivisor.coeff_ofPoint_self,
                      WeilDivisor.coeff_ofPoint_of_ne hAB.symm,
                      WeilDivisor.coeff_ofPoint_of_ne (Ne.symm hPinf.2)]
                    omega
                  · simp only [WeilDivisor.coeff_ofPoint_of_ne hQP,
                      WeilDivisor.coeff_ofPoint_of_ne hQA, WeilDivisor.coeff_ofPoint_of_ne hQB]
                    have := hQ_ge Q hQA hQB; omega
          have hdeg_le := Divisor.degree_le_of_le hdiv_le
          rw [Divisor.degree_principal, map_sub, map_sub, map_zsmul, Divisor.degree_ofPoint,
            Divisor.degree_ofPoint, Divisor.degree_ofPoint, placeDegree_eq_one,
            placeDegree_eq_one, placeDegree_eq_one] at hdeg_le
          norm_num at hdeg_le
        have hgen : IsGeneralType ω := by
          refine (isGeneralType_iff ω).mpr ⟨hω, hnot_ex, fun hexp ↦ ?_, fun hweier ↦ ?_⟩
          · have hemp := (key_proposition_exponential hexp hω).2.1
            have hA_mem : A ∈ higherPolesFinset hω :=
              (mem_higherPolesFinset_iff hω A).mpr (by rw [hordA])
            rw [hemp] at hA_mem; exact Finset.notMem_empty A hA_mem
          · have hhol := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hweier) hω A
            rw [hordA] at hhol; omega
        refine ⟨ω, hmem, (isNew_iff ω).mpr ⟨hω, fun hold ↦ ?_⟩, hgen⟩
        obtain ⟨Y, φ, η, hdeg, hη, hpb_eq⟩ := (isOld_iff ω).mp hold
        have hpb : IsPullback φ ω η := (isPullback_iff φ ω η).mpr hpb_eq
        obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
          (isGeneralType_of_pullback φ hpb hgen) hη
        have hfib : fiberPlaces φ Q = {Pinf} := Finset.eq_singleton_iff_unique_mem.mpr <| by
          refine ⟨?_, fun P hP ↦ ?_⟩
          · obtain ⟨P, hP⟩ := fiberPlaces_nonempty φ Q
            have hPz := fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP
            rw [mem_zerosFinset_iff] at hPz
            have hPeq : P = Pinf := by
              by_contra hPP
              by_cases hPA : P = A
              · rw [hPA, hordA] at hPz; omega
              · by_cases hPB : P = B
                · rw [hPB, hordB] at hPz; omega
                · rw [hord_other P hPP hPA hPB] at hPz; omega
            rwa [← hPeq]
          · have hPz := fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP
            rw [mem_zerosFinset_iff] at hPz
            by_contra hPP
            by_cases hPA : P = A
            · rw [hPA, hordA] at hPz; omega
            · by_cases hPB : P = B
              · rw [hPB, hordB] at hPz; omega
              · rw [hord_other P hPP hPA hPB] at hPz; omega
        have hsum := sum_ramificationIndex_fiberPlaces_eq_degree φ Q
        rw [hfib, Finset.sum_singleton] at hsum
        have hord := ord_pullbackDifferential_add_one φ hpb hη hω Pinf
        rw [hordP, (mem_fiberPlaces_iff φ Q Pinf).mp (hfib ▸ Finset.mem_singleton_self Pinf),
          hsum] at hord
        rw [mem_zerosFinset_iff] at hQ
        nlinarith
      · exact exists_isNew_general_p1_one_two hD hAB.symm hB_ge hA2
    · by_cases hB2 : 2 ≤ D.coeff B
      · exact exists_isNew_general_p1_one_two hD hAB hA_ge hB2
      · refine absurd ⟨A, B, hAB, ?_⟩ h2
        ext Q; rw [WeilDivisor.coeff_add]
        rcases eq_or_ne Q A with rfl | hQA
        · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hAB]; omega
        · rcases eq_or_ne Q B with rfl | hQB
          · rw [WeilDivisor.coeff_ofPoint_of_ne hAB.symm, WeilDivisor.coeff_ofPoint_self]; omega
          · have hnot : Q ∉ D.support := by
              rw [hAB_supp, Finset.mem_insert, Finset.mem_singleton]; exact not_or.mpr ⟨hQA, hQB⟩
            rw [WeilDivisor.coeff_ofPoint_of_ne hQA, WeilDivisor.coeff_ofPoint_of_ne hQB,
              add_zero, not_ne_iff.mp (mt WeilDivisor.mem_support_iff.mpr hnot)]

end Proposition49

section RepairedTheorem411

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Existence of `k` strictly increasing primes strictly greater than `B` (used to specialize the
repaired Theorem 4.11 threshold). -/
theorem exists_strictMono_primes_gt (B k : ℕ) :
    ∃ q : Fin k → ℕ, StrictMono q ∧ ∀ t, Nat.Prime (q t) ∧ B < q t := by
  induction k with
  | zero => exact ⟨Fin.elim0, fun i _ _ ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ k ih =>
    obtain ⟨q, hmono, hq⟩ := ih
    let M : ℕ := if h : 0 < k then max B (q ⟨k - 1, Nat.sub_lt h one_pos⟩) else B
    obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
    have hM_lt : M < p := by omega
    have hsnoc (t : Fin (k + 1)) :
        Fin.snoc (α := fun _ ↦ ℕ) q p t = if ht : t.1 < k then q ⟨t.1, ht⟩ else p := by
      refine Fin.lastCases ?_ (fun i ↦ ?_) t
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, i.isLt]
    refine ⟨Fin.snoc (α := fun _ ↦ ℕ) q p, fun i j hij ↦ ?_, fun t ↦ ?_⟩
    · rw [hsnoc i, hsnoc j]; split_ifs with hi hj hj
      · exact hmono (Fin.lt_def.mp hij)
      · have hB : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
        have hle := hmono.monotone (show (⟨i.1, hi⟩ : Fin k) ≤ ⟨k - 1, Nat.sub_lt hB one_pos⟩
          from Fin.le_def.mpr (by dsimp; omega))
        have hqM : q ⟨k - 1, Nat.sub_lt hB one_pos⟩ ≤ M := by simp [M, hB]
        omega
      · exfalso; have := Fin.lt_def.mp hij; omega
      · exfalso; have := Fin.lt_def.mp hij; omega
    · rw [hsnoc t]; split_ifs with ht
      · exact hq ⟨t.1, ht⟩
      · have hBM : B ≤ M := by by_cases hk : 0 < k <;> simp [M, hk]
        exact ⟨hp_prime, by omega⟩

private theorem exists_double_pole_at_pair {X : RegularProperCurveCat C}
    {S T₀ : Place C X.toScheme.functionField} (hST : S ≠ T₀) {k : ℕ} (hk : 2 ≤ k) :
    ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      kord hω S = -(k : ℤ) ∧ (-1 : ℤ) ≤ kord hω T₀ ∧
      ∀ Q, Q ≠ S → Q ≠ T₀ → 0 ≤ kord hω Q := by
  classical
  let D₁ : Divisor C X.toScheme.functionField :=
    ((k - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint S + WeilDivisor.ofPoint T₀
  let D₂ : Divisor C X.toScheme.functionField :=
    (k : ℤ) • WeilDivisor.ofPoint S + WeilDivisor.ofPoint T₀
  have hD₁_pos : 0 < D₁ := lt_of_le_of_ne
    (add_nonneg (smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
      (WeilDivisor.ofPoint_nonneg _))
    fun h0 ↦ by
      have hc := congrArg (fun D : Divisor C X.toScheme.functionField ↦ D.coeff T₀) h0
      simp only [D₁, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hST.symm, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_zero, mul_zero, zero_add] at hc; omega
  have hD₂_pos : 0 < D₂ := lt_of_le_of_ne
    (add_nonneg (smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
      (WeilDivisor.ofPoint_nonneg _))
    fun h0 ↦ by
      have hc := congrArg (fun D : Divisor C X.toScheme.functionField ↦ D.coeff T₀) h0
      simp only [D₂, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
        WeilDivisor.coeff_ofPoint_of_ne hST.symm, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_zero, mul_zero, zero_add] at hc; omega
  have hD₁_le_D₂ : D₁ ≤ D₂ := WeilDivisor.le_iff.mpr fun Q ↦ by
    by_cases hQS : Q = S
    · subst hQS; simp [D₁, D₂, WeilDivisor.coeff_ofPoint_of_ne hST]
    · simp [D₁, D₂, WeilDivisor.coeff_ofPoint_of_ne hQS]
  have hle_sub : omegaDivisor X D₁ ≤ omegaDivisor X D₂ := fun ω hω ↦
    (mem_omegaDivisor_iff).mpr fun h0 ↦
      (neg_le_neg hD₁_le_D₂).trans ((mem_omegaDivisor_iff).mp hω h0)
  have hfin₁ := finrank_omegaDivisor_of_pos hD₁_pos
  have hfin₂ := finrank_omegaDivisor_of_pos hD₂_pos
  have hdeg_diff : Divisor.degree D₂ = Divisor.degree D₁ + 1 := by
    simp only [D₁, D₂, map_add, map_zsmul, Divisor.degree_ofPoint, placeDegree_eq_one, Nat.cast_one,
      smul_eq_mul, mul_one]; omega
  have hnot_le : ¬ omegaDivisor X D₂ ≤ omegaDivisor X D₁ := fun hle ↦ by
    have _ : FiniteDimensional C ↥(omegaDivisor X D₁) := by
      rw [omegaDivisor_def]; exact finiteDimensional_kaehlerOmegaDivisor _ _ D₁
    have _ : FiniteDimensional C ↥(omegaDivisor X D₂) := by
      rw [omegaDivisor_def]; exact finiteDimensional_kaehlerOmegaDivisor _ _ D₂
    have hfr := Submodule.finrank_mono hle; omega
  obtain ⟨ω, hω₂, hω₁⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hω : ω ≠ 0 := fun h0 ↦ hω₁ (h0 ▸ (omegaDivisor X D₁).zero_mem)
  have hmem := (mem_omegaDivisor_iff).mp hω₂ hω
  have hS_ge : -(k : ℤ) ≤ kord hω S := by
    have hc := WeilDivisor.coeff_le_coeff hmem S
    rw [WeilDivisor.coeff_neg, coeff_kdiv, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hST] at hc; omega
  have hT_ge : (-1 : ℤ) ≤ kord hω T₀ := by
    have hc := WeilDivisor.coeff_le_coeff hmem T₀
    rw [WeilDivisor.coeff_neg, coeff_kdiv, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hST.symm, WeilDivisor.coeff_ofPoint_self] at hc; omega
  have hreg : ∀ Q, Q ≠ S → Q ≠ T₀ → 0 ≤ kord hω Q := fun Q hQS hQT ↦ by
    have hc := WeilDivisor.coeff_le_coeff hmem Q
    rw [WeilDivisor.coeff_neg, coeff_kdiv, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hQS, WeilDivisor.coeff_ofPoint_of_ne hQT] at hc; omega
  have hS_eq : kord hω S = -(k : ℤ) := by
    by_contra hne
    have hS_ge' : -((k - 1 : ℕ) : ℤ) ≤ kord hω S := by omega
    refine hω₁ ((mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ ?_)
    rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl h0 hω Q]
    by_cases hQS : Q = S
    · subst hQS; dsimp only [D₁]
      rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self,
        WeilDivisor.coeff_ofPoint_of_ne hST, mul_one, add_zero]
      exact hS_ge'
    · by_cases hQT : Q = T₀
      · subst hQT; dsimp only [D₁]
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul,
          WeilDivisor.coeff_ofPoint_of_ne hST.symm, WeilDivisor.coeff_ofPoint_self, mul_zero,
          zero_add]
        exact hT_ge
      · dsimp only [D₁]
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_of_ne hQS,
          WeilDivisor.coeff_ofPoint_of_ne hQT, mul_zero, add_zero, neg_zero]
        exact hreg Q hQS hQT
  exact ⟨ω, hω, hS_eq, hT_ge, hreg⟩

private theorem exists_pole_order_with_residue {X : RegularProperCurveCat C}
    {S R T₀ : Place C X.toScheme.functionField} (hSR : S ≠ R) (hST : S ≠ T₀) (hRT : R ≠ T₀)
    {k : ℕ} (hk : 2 ≤ k) (r : C) (hr : r ≠ 0) :
    ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      kord hω S = -(k : ℤ) ∧ kord hω R = -1 ∧ (-1 : ℤ) ≤ kord hω T₀ ∧
      (∀ Q, Q ≠ S → Q ≠ R → Q ≠ T₀ → 0 ≤ kord hω Q) ∧
      kres S ω = r ∧ kres R ω ≠ 0 := by
  classical
  obtain ⟨α, hα_reg, -, hα_poles, hα_res, hα_ne_fn⟩ :=
    (exists_differential_simplePoles_residue ({S, R} : Finset _)
      (fun P ↦ if P.1 = S then 1 else -1)).mpr (by
        rw [Finset.sum_coe_sort ({S, R} : Finset _) (fun P ↦ if P = S then 1 else -1),
          Finset.sum_pair hSR]
        simp [hSR.symm])
  have hS_in : S ∈ ({S, R} : Finset _) := Finset.mem_insert_self _ _
  have hR_in : R ∈ ({S, R} : Finset _) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hα : α ≠ 0 := hα_ne_fn ⟨⟨S, hS_in⟩, by simp⟩
  have hα_S : kord hα S = -1 := (hα_poles hα S hS_in).2 (by simp)
  have hα_R : kord hα R = -1 :=
    (hα_poles hα R hR_in).2 (by simp [ite_eq_right_iff.mpr fun h ↦ absurd h hSR.symm])
  have hkα_S : kres S α = 1 := by simpa using hα_res S hS_in
  have hkα_R : kres R α = -1 := by
    simpa [ite_eq_right_iff.mpr fun h ↦ absurd h hSR.symm] using hα_res R hR_in
  obtain ⟨β, hβ, hβ_S, hβ_T, hβ_reg⟩ := exists_double_pole_at_pair hST hk
  let c₀ : C := if kres S β = -1 then 2 else 1
  have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> norm_num
  have hres_sum : c₀ + kres S β ≠ 0 := by
    dsimp [c₀]; split_ifs with h <;> intro h0
    · rw [h] at h0; norm_num at h0
    · exact absurd (by linear_combination h0 : kres S β = -1) h
  let γ : Ω[X.toScheme.functionField⁄C] := β + algebraMap C X.toScheme.functionField c₀ • α
  have hc₀α : algebraMap C X.toScheme.functionField c₀ • α ≠ 0 :=
    smul_ne_zero ((_root_.map_ne_zero _).mpr hc₀) hα
  have hk_c₀α_S : kord hc₀α S = -1 := by
    rw [kord_algebraMap_smul hc₀ hα hc₀α S, hα_S]
  have hk_c₀α_R : kord hc₀α R = -1 := by
    rw [kord_algebraMap_smul hc₀ hα hc₀α R, hα_R]
  obtain ⟨hγ, hk_γS⟩ := kord_add_eq_left_of_lt hβ hc₀α (by rw [hβ_S, hk_c₀α_S]; omega)
  have hk_γS' : kord hγ S = -(k : ℤ) := by rw [hk_γS, hβ_S]
  obtain ⟨hγ', hk_γR⟩ := kord_add_eq_left_of_lt hc₀α hβ
    (by rw [hk_c₀α_R]; have := hβ_reg R hSR.symm hRT; omega)
  have hk_γR' : kord hγ R = -1 := by
    rw [kord_congr (add_comm β _) hγ hγ' R, hk_γR, hk_c₀α_R]
  have hk_γT : (-1 : ℤ) ≤ kord hγ T₀ := le_kord_add
    (fun h ↦ by rw [kord_congr rfl h hβ T₀]; exact hβ_T)
    (fun h ↦ by
      rw [kord_algebraMap_smul hc₀ hα h T₀]
      have := hα_reg hα T₀ (fun hm ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.elim hST.symm hRT.symm)
      omega) hγ
  have hk_γ_reg : ∀ Q, Q ≠ S → Q ≠ R → Q ≠ T₀ → 0 ≤ kord hγ Q := fun Q hQS hQR hQT ↦
    le_kord_add (fun h ↦ by rw [kord_congr rfl h hβ Q]; exact hβ_reg Q hQS hQT)
      (fun h ↦ by
        rw [kord_algebraMap_smul hc₀ hα h Q]
        exact hα_reg hα Q (by simp [hQS, hQR])) hγ
  have hkres_γS : kres S γ = c₀ + kres S β := by
    rw [kres_add, kres_smul_const, hkα_S, mul_one, add_comm]
  have hkres_γR : kres R γ = -c₀ := by
    have hk_βR : kres R β = 0 := kres_eq_zero_of_nonneg_kord hβ (hβ_reg R hSR.symm hRT)
    rw [kres_add, kres_smul_const, hkα_R, hk_βR, mul_neg, mul_one, zero_add]
  let μ : C := r / (c₀ + kres S β)
  have hμ : μ ≠ 0 := div_ne_zero hr hres_sum
  let ω := algebraMap C X.toScheme.functionField μ • γ
  have hω : ω ≠ 0 := smul_ne_zero ((_root_.map_ne_zero _).mpr hμ) hγ
  have hk_smul (Q : Place C X.toScheme.functionField) : kord hω Q = kord hγ Q :=
    kord_algebraMap_smul hμ hγ hω Q
  refine ⟨ω, hω, (hk_smul S).trans hk_γS', (hk_smul R).trans hk_γR',
    (hk_smul T₀).symm ▸ hk_γT, fun Q hQS hQR hQT ↦ (hk_smul Q).symm ▸ hk_γ_reg Q hQS hQR hQT,
    by rw [kres_smul_const, hkres_γS]; dsimp only [μ]; rw [div_mul_cancel₀ _ hres_sum],
    by rw [kres_smul_const, hkres_γR]; exact mul_ne_zero hμ (neg_ne_zero.mpr hc₀)⟩

private theorem exists_prime_order_with_residue {X : RegularProperCurveCat C}
    {S T₀ : Place C X.toScheme.functionField} (hST : S ≠ T₀)
    {k : ℕ} (hk : 2 ≤ k) (r : C) (hr : r ≠ 0) :
    ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      kord hω S = -(k : ℤ) ∧ (-1 : ℤ) ≤ kord hω T₀ ∧
      (∀ Q, Q ≠ S → Q ≠ T₀ → 0 ≤ kord hω Q) ∧ kres S ω = r := by
  classical
  obtain ⟨α, hα_reg, -, hα_poles, hα_res, hα_ne_fn⟩ :=
    (exists_differential_simplePoles_residue ({S, T₀} : Finset _)
      (fun P ↦ if P.1 = S then 1 else -1)).mpr (by
        rw [Finset.sum_coe_sort ({S, T₀} : Finset _) (fun P ↦ if P = S then 1 else -1),
          Finset.sum_pair hST]
        simp [hST.symm])
  have hS_in : S ∈ ({S, T₀} : Finset _) := Finset.mem_insert_self _ _
  have hα : α ≠ 0 := hα_ne_fn ⟨⟨S, hS_in⟩, by simp⟩
  have hα_S : kord hα S = -1 := (hα_poles hα S hS_in).2 (by simp)
  have hkα_S : kres S α = 1 := by simpa using hα_res S hS_in
  obtain ⟨β, hβ, hβ_S, hβ_T, hβ_reg⟩ := exists_double_pole_at_pair hST hk
  let c₀ : C := if kres S β = -1 then 2 else 1
  have hc₀ : c₀ ≠ 0 := by dsimp [c₀]; split_ifs <;> norm_num
  have hres_sum : c₀ + kres S β ≠ 0 := by
    dsimp [c₀]; split_ifs with h <;> intro h0
    · rw [h] at h0; norm_num at h0
    · exact absurd (by linear_combination h0 : kres S β = -1) h
  let δ : Ω[X.toScheme.functionField⁄C] := β + algebraMap C X.toScheme.functionField c₀ • α
  have hc₀α : algebraMap C X.toScheme.functionField c₀ • α ≠ 0 :=
    smul_ne_zero ((_root_.map_ne_zero _).mpr hc₀) hα
  have hk_c₀α_S : kord hc₀α S = -1 := by
    rw [kord_algebraMap_smul hc₀ hα hc₀α S, hα_S]
  obtain ⟨hδ, hk_δS⟩ := kord_add_eq_left_of_lt hβ hc₀α (by rw [hβ_S, hk_c₀α_S]; omega)
  have hk_δS' : kord hδ S = -(k : ℤ) := by rw [hk_δS, hβ_S]
  have hk_δT : (-1 : ℤ) ≤ kord hδ T₀ := le_kord_add
    (fun h ↦ by rw [kord_congr rfl h hβ T₀]; exact hβ_T)
    (fun h ↦ by
      rw [kord_algebraMap_smul hc₀ hα h T₀]
      have hT_in : T₀ ∈ ({S, T₀} : Finset _) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have := (hα_poles hα T₀ hT_in).2
        (by simp [ite_eq_right_iff.mpr fun hm ↦ absurd hm hST.symm])
      omega) hδ
  have hk_δ_reg : ∀ Q, Q ≠ S → Q ≠ T₀ → 0 ≤ kord hδ Q := fun Q hQS hQT ↦
    le_kord_add (fun h ↦ by rw [kord_congr rfl h hβ Q]; exact hβ_reg Q hQS hQT)
      (fun h ↦ by
        rw [kord_algebraMap_smul hc₀ hα h Q]
        exact hα_reg hα Q (by simp [hQS, hQT])) hδ
  have hkres_δS : kres S δ = c₀ + kres S β := by
    rw [kres_add, kres_smul_const, hkα_S, mul_one, add_comm]
  let μ : C := r / (c₀ + kres S β)
  have hμ : μ ≠ 0 := div_ne_zero hr hres_sum
  let ω := algebraMap C X.toScheme.functionField μ • δ
  have hω : ω ≠ 0 := smul_ne_zero ((_root_.map_ne_zero _).mpr hμ) hδ
  have hk_smul (Q : Place C X.toScheme.functionField) : kord hω Q = kord hδ Q :=
    kord_algebraMap_smul hμ hδ hω Q
  refine ⟨ω, hω, (hk_smul S).trans hk_δS', (hk_smul T₀).symm ▸ hk_δT,
    fun Q hQS hQT ↦ (hk_smul Q).symm ▸ hk_δ_reg Q hQS hQT,
    by rw [kres_smul_const, hkres_δS]; dsimp only [μ]; rw [div_mul_cancel₀ _ hres_sum]⟩

/-- **Sharp Repaired Theorem 4.11** on an arbitrary curve `X` (`NGADE.tex:575–590`): given
`n ≥ 1`, `m ≥ 2`, `k := min n (m / 2)`, disjoint simple/higher/anchor places `R, S, T₀`, and
strictly increasing primes `q : Fin k → ℕ` above `2 * g + n + m + 2` with `q t + 1 ≤ w (2t+1)`,
there exists a `k`-dimensional subspace `W ≤ Ω(D)` whose every nonzero element is new and of
general type. -/
theorem dim_thm_repaired_general {X : RegularProperCurveCat C}
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (R : Fin n → Place C X.toScheme.functionField)
    (S : Fin m → Place C X.toScheme.functionField)
    (T₀ : Place C X.toScheme.functionField)
    (hR : Function.Injective R) (hS : Function.Injective S)
    (hRS : ∀ i j, R i ≠ S j) (hRT : ∀ i, R i ≠ T₀) (hST : ∀ j, S j ≠ T₀)
    (w : Fin m → ℕ) (hw : ∀ j, 2 ≤ w j) {v₀ : ℕ} (hv₀ : 1 ≤ v₀)
    (q : Fin (min n (m / 2)) → ℕ) (hq_prime : ∀ t, Nat.Prime (q t)) (hq_mono : StrictMono q)
    (hq_gt : ∀ t, 2 * X.toScheme.genus C + n + m + 2 < q t)
    (hq_le : ∀ t : Fin (min n (m / 2)), q t + 1 ≤ w ⟨2 * t.1 + 1, by omega⟩) :
    let D : Divisor C X.toScheme.functionField :=
      (∑ i : Fin n, WeilDivisor.ofPoint (R i)) +
        (∑ j : Fin m, (w j : ℤ) • WeilDivisor.ofPoint (S j)) +
        (v₀ : ℤ) • WeilDivisor.ofPoint T₀
    ∃ W : Submodule C Ω[X.toScheme.functionField⁄C],
      W ≤ omegaDivisor X D ∧ Module.finrank C W = min n (m / 2) ∧ 1 ≤ Module.finrank C W ∧
      ∀ θ ∈ W, θ ≠ 0 → IsNew θ ∧ IsGeneralType θ := by
  classical
  intro D
  let k : ℕ := min n (m / 2)
  obtain ⟨α₀, _, hlin₀⟩ := exists_three_rat_linearIndependent (C := C)
  have hα₀_ne : α₀ ≠ 0 := by simpa using hlin₀.ne_zero 1
  have hα₀_nrat : ¬ ∃ r : ℚ, α₀ = (r : C) := fun ⟨r, hr⟩ ↦ by
    have hz := (Fintype.linearIndependent_iff.mp hlin₀) ![r, -1, 0] <| by
      simp [Fin.sum_univ_three, Rat.smul_def, hr]
    simpa using hz 1
  let Rt (t : Fin k) : Place C X.toScheme.functionField := R ⟨t.1, by omega⟩
  let S1 (t : Fin k) : Place C X.toScheme.functionField := S ⟨2 * t.1, by omega⟩
  let S2 (t : Fin k) : Place C X.toScheme.functionField := S ⟨2 * t.1 + 1, by omega⟩
  have hRt_inj : Function.Injective Rt := fun t₁ t₂ h ↦ Fin.ext (by
    have := Fin.ext_iff.mp (hR h); simpa using this)
  have hS1_inj : Function.Injective S1 := fun t₁ t₂ h ↦ Fin.ext (by
    have := Fin.ext_iff.mp (hS h); dsimp at this; omega)
  have hS2_inj : Function.Injective S2 := fun t₁ t₂ h ↦ Fin.ext (by
    have := Fin.ext_iff.mp (hS h); dsimp at this; omega)
  have hS12 : ∀ t₁ t₂, S1 t₁ ≠ S2 t₂ := fun t₁ t₂ h ↦ by
    have := Fin.ext_iff.mp (hS h); dsimp at this; omega
  have build (t : Fin k) : ∃ (ω : Ω[X.toScheme.functionField⁄C]) (hω : ω ≠ 0),
      kord hω (Rt t) = -1 ∧ kord hω (S1 t) = -2 ∧ kord hω (S2 t) = -((q t : ℤ) + 1) ∧
      (-1 : ℤ) ≤ kord hω T₀ ∧
      (∀ Q, Q ≠ Rt t → Q ≠ S1 t → Q ≠ S2 t → Q ≠ T₀ → 0 ≤ kord hω Q) ∧
      kres (Rt t) ω ≠ 0 ∧ kres (S1 t) ω = 1 ∧ kres (S2 t) ω = α₀ := by
    have hR_S1 : S1 t ≠ Rt t := (hRS ⟨t.1, by omega⟩ ⟨2 * t.1, by omega⟩).symm
    have hR_S2 : Rt t ≠ S2 t := hRS ⟨t.1, by omega⟩ ⟨2 * t.1 + 1, by omega⟩
    have hS1_T : S1 t ≠ T₀ := hST ⟨2 * t.1, by omega⟩
    have hS2_T : S2 t ≠ T₀ := hST ⟨2 * t.1 + 1, by omega⟩
    have hR_T : Rt t ≠ T₀ := hRT ⟨t.1, by omega⟩
    obtain ⟨γ, hγ, hγ_S1, hγ_R, hγ_T, hγ_reg, hk_γS1, hk_γR⟩ :=
      exists_pole_order_with_residue hR_S1 hS1_T hR_T le_rfl (1 : C) one_ne_zero
    obtain ⟨δ, hδ, hδ_S2, hδ_T, hδ_reg, hk_δS2⟩ := exists_prime_order_with_residue hS2_T
      (by have := (hq_prime t).two_le; omega : 2 ≤ q t + 1) α₀ hα₀_ne
    have hγ_S2 : 0 ≤ kord hγ (S2 t) := hγ_reg (S2 t) (hS12 t t).symm hR_S2.symm hS2_T
    have hδ_S1 : 0 ≤ kord hδ (S1 t) := hδ_reg (S1 t) (hS12 t t) hS1_T
    have hδ_R : 0 ≤ kord hδ (Rt t) := hδ_reg (Rt t) hR_S2 hR_T
    obtain ⟨hω, hk_R⟩ := kord_add_eq_left_of_lt hγ hδ (by rw [hγ_R]; omega)
    obtain ⟨hω', hk_S1⟩ := kord_add_eq_left_of_lt hγ hδ (by rw [hγ_S1]; omega)
    obtain ⟨hω'', hk_S2⟩ := kord_add_eq_left_of_lt hδ hγ (by
      rw [hδ_S2]; have := (hq_prime t).two_le; omega)
    refine ⟨γ + δ, hω, by rw [hk_R, hγ_R], by rw [kord_congr rfl hω hω', hk_S1, hγ_S1]; norm_num,
      by rw [kord_congr (add_comm γ δ) hω hω'', hk_S2, hδ_S2]; push_cast; ring,
      le_kord_add (fun h ↦ by rw [kord_congr rfl h hγ]; exact hγ_T)
        (fun h ↦ by rw [kord_congr rfl h hδ]; exact hδ_T) hω,
      fun Q hQR hQS1 hQS2 hQT ↦ le_kord_add
        (fun h ↦ by rw [kord_congr rfl h hγ]; exact hγ_reg Q hQS1 hQR hQT)
        (fun h ↦ by rw [kord_congr rfl h hδ]; exact hδ_reg Q hQS2 hQT) hω, ?_, ?_, ?_⟩
    · have hkδR : kres (Rt t) δ = 0 := kres_eq_zero_of_nonneg_kord hδ hδ_R
      rw [kres_add, hkδR, add_zero]; exact hk_γR
    · have hkδS1 : kres (S1 t) δ = 0 := kres_eq_zero_of_nonneg_kord hδ hδ_S1
      rw [kres_add, hkδS1, add_zero]; exact hk_γS1
    · have hkγS2 : kres (S2 t) γ = 0 := kres_eq_zero_of_nonneg_kord hγ hγ_S2
      rw [kres_add, hkγS2, zero_add]; exact hk_δS2
  choose ω hω_ne hω_R hω_S1 hω_S2 hω_T hω_reg hres_R hres_S1 hres_S2 using build
  have hD_nn : 0 ≤ D := add_nonneg (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _)
    (Finset.sum_nonneg fun j _ ↦ smul_nonneg (Int.natCast_nonneg _)
      (WeilDivisor.ofPoint_nonneg _))) (smul_nonneg (Int.natCast_nonneg _)
      (WeilDivisor.ofPoint_nonneg _))
  have hω_mem (t : Fin k) : ω t ∈ omegaDivisor X D :=
    (mem_omegaDivisor_iff).mpr fun h0 ↦ WeilDivisor.le_iff.mpr fun Q ↦ by
      rw [WeilDivisor.coeff_neg, coeff_kdiv, kord_congr rfl h0 (hω_ne t) Q]
      by_cases hQR : Q = Rt t
      · subst hQR; rw [hω_R t]
        have hc : (WeilDivisor.ofPoint (Rt t)).coeff (Rt t) ≤ D.coeff (Rt t) := by
          refine WeilDivisor.coeff_le_coeff ?_ (Rt t)
          refine (Finset.single_le_sum (f := fun i ↦ WeilDivisor.ofPoint (R i))
            (fun _ _ ↦ WeilDivisor.ofPoint_nonneg _) (Finset.mem_univ _)).trans ?_
          exact (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
            smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))).trans
            (le_add_of_nonneg_right (smul_nonneg (Int.natCast_nonneg _)
              (WeilDivisor.ofPoint_nonneg _)))
        rw [WeilDivisor.coeff_ofPoint_self] at hc; omega
      · by_cases hQS1 : Q = S1 t
        · subst hQS1; rw [hω_S1 t]
          have hc : ((w ⟨2 * t.1, by omega⟩ : ℤ) • WeilDivisor.ofPoint (S1 t)).coeff (S1 t) ≤
              D.coeff (S1 t) := by
            refine WeilDivisor.coeff_le_coeff ?_ (S1 t)
            refine (Finset.single_le_sum
              (f := fun j ↦ (w j : ℤ) • WeilDivisor.ofPoint (S j))
              (fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
              (Finset.mem_univ _)).trans ?_
            exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
              WeilDivisor.ofPoint_nonneg _)).trans (le_add_of_nonneg_right (smul_nonneg
              (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)))
          rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hc
          have := hw ⟨2 * t.1, by omega⟩; omega
        · by_cases hQS2 : Q = S2 t
          · subst hQS2; rw [hω_S2 t]
            have hc : ((w ⟨2 * t.1 + 1, by omega⟩ : ℤ) •
                WeilDivisor.ofPoint (S2 t)).coeff (S2 t) ≤ D.coeff (S2 t) := by
              refine WeilDivisor.coeff_le_coeff ?_ (S2 t)
              refine (Finset.single_le_sum
                (f := fun j ↦ (w j : ℤ) • WeilDivisor.ofPoint (S j))
                (fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
                (Finset.mem_univ _)).trans ?_
              exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
                WeilDivisor.ofPoint_nonneg _)).trans (le_add_of_nonneg_right (smul_nonneg
                (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)))
            rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hc
            have := hq_le t; omega
          · by_cases hQT : Q = T₀
            · rw [hQT]
              have hc : ((v₀ : ℤ) • WeilDivisor.ofPoint T₀).coeff T₀ ≤ D.coeff T₀ := by
                refine WeilDivisor.coeff_le_coeff (le_add_of_nonneg_left (add_nonneg
                  (Finset.sum_nonneg fun _ _ ↦ WeilDivisor.ofPoint_nonneg _)
                  (Finset.sum_nonneg fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _)
                    (WeilDivisor.ofPoint_nonneg _)))) T₀
              rw [WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one] at hc
              have := hω_T t; omega
            · have := hω_reg t Q hQR hQS1 hQS2 hQT
              have hnn := WeilDivisor.coeff_le_coeff hD_nn Q
              rw [WeilDivisor.coeff_zero] at hnn; omega
  have hω_out_res (t' t : Fin k) (hne : t' ≠ t) :
      kres (Rt t') (ω t) = 0 ∧ kres (S1 t') (ω t) = 0 ∧ kres (S2 t') (ω t) = 0 := by
    refine ⟨kres_eq_zero_of_nonneg_kord (hω_ne t) (hω_reg t (Rt t') (hRt_inj.ne hne)
        (hRS _ _) (hRS _ _) (hRT _)),
      kres_eq_zero_of_nonneg_kord (hω_ne t) (hω_reg t (S1 t') (hRS _ _).symm
        (hS1_inj.ne hne) (hS12 _ _) (hST _)),
      kres_eq_zero_of_nonneg_kord (hω_ne t) (hω_reg t (S2 t') (hRS _ _).symm
        (hS12 _ _).symm (hS2_inj.ne hne) (hST _))⟩
  have hli : LinearIndependent C ω := by
    rw [Fintype.linearIndependent_iff]; intro a ha t₀
    have hk := congrArg (kres (Rt t₀)) ha
    rw [kres_zero, kres_def, Place.kaehlerResidueOfPerfectField_sum] at hk
    simp only [← kres_def] at hk
    rw [Finset.sum_congr rfl fun t _ ↦ by
        rw [← IsScalarTower.algebraMap_smul X.toScheme.functionField, kres_smul_const],
      Finset.sum_eq_single t₀ (fun t _ ht ↦ by rw [(hω_out_res t₀ t ht.symm).1, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ t₀) h)] at hk
    exact (mul_eq_zero.mp hk).resolve_right (hres_R t₀)
  let W : Submodule C Ω[X.toScheme.functionField⁄C] := Submodule.span C (Set.range ω)
  have hdim_W : Module.finrank C W = k := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨W, Submodule.span_le.mpr (Set.range_subset_iff.mpr hω_mem), hdim_W,
    by rw [hdim_W]; dsimp only [k]; omega, fun θ hθW hθ ↦ ?_⟩
  rw [Submodule.mem_span_range_iff_exists_fun] at hθW
  obtain ⟨a, ha_eq⟩ := hθW
  let A : Finset (Fin k) := Finset.univ.filter fun t ↦ a t ≠ 0
  have hA_ne : A.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ha0 : ∀ t, a t = 0 := fun t ↦ by_contra fun hne ↦
      Finset.notMem_empty t (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
    exact hθ (ha_eq.symm.trans (Finset.sum_eq_zero fun t _ ↦ by rw [ha0 t, zero_smul]))
  let tstar := A.max' hA_ne
  have htstar_mem : tstar ∈ A := Finset.max'_mem A hA_ne
  have ha_tstar : a tstar ≠ 0 := (Finset.mem_filter.mp htstar_mem).2
  have htstar_le : ∀ t ∈ A, t ≤ tstar := fun t ht ↦ Finset.le_max' A t ht
  have hθ_sum : ∀ {s : Finset (Fin k)}, (∀ t, t ∉ s → a t = 0) →
      θ = ∑ t ∈ s, algebraMap C X.toScheme.functionField (a t) • ω t := by
    intro s hs; rw [← ha_eq]; symm
    exact Finset.sum_subset (Finset.subset_univ s) fun t _ hts ↦ by
      rw [hs t hts, map_zero, zero_smul]
  have hθ_A := hθ_sum (fun t ht ↦ by
    by_contra hne; exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩))
  have hk_term {t : Fin k} (ht : a t ≠ 0) :
      algebraMap C X.toScheme.functionField (a t) • ω t ≠ 0 :=
    smul_ne_zero ((_root_.map_ne_zero _).mpr ht) (hω_ne t)
  have hk_ord_term {t : Fin k} (ht : a t ≠ 0) (Q : Place C X.toScheme.functionField) :
      kord (hk_term ht) Q = kord (hω_ne t) Q := by
    have heqv : algebraMap C X.toScheme.functionField (a t) • ω t =
        algebraMap C _ (Units.mk0 (a t) ht : C) • ω t := rfl
    rw [kord_congr heqv (hk_term ht) (smul_ne_zero ((_root_.map_ne_zero _).mpr ht) (hω_ne t)) Q,
      kord_smul_const (hω_ne t) (Units.mk0 (a t) ht) Q]
  have hsum_kord_ge {s : Finset (Fin k)} (hs : ∀ t ∈ s, a t ≠ 0)
      (Q : Place C X.toScheme.functionField) (k₀ : ℤ)
      (hnon : ∀ t ∈ s, k₀ ≤ kord (hω_ne t) Q)
      (hne : (∑ t ∈ s, algebraMap C X.toScheme.functionField (a t) • ω t) ≠ 0) :
      k₀ ≤ kord hne Q := by
    induction s using Finset.induction_on with
    | empty => simp at hne
    | insert t s' hts ih =>
      have hsum_ins := Finset.sum_insert (f := fun x ↦
        algebraMap C X.toScheme.functionField (a x) • ω x) hts
      have hne' : algebraMap C X.toScheme.functionField (a t) • ω t +
          ∑ x ∈ s', algebraMap C X.toScheme.functionField (a x) • ω x ≠ 0 :=
        hsum_ins ▸ hne
      rw [kord_congr hsum_ins hne hne' Q]
      exact le_kord_add
        (fun h ↦ by
          rw [kord_congr rfl h (hk_term (hs t (Finset.mem_insert_self t s'))),
            hk_ord_term (hs t (Finset.mem_insert_self t s')) Q]
          exact hnon t (Finset.mem_insert_self t s'))
        (fun h ↦ ih (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
          (fun x hx ↦ hnon x (Finset.mem_insert_of_mem hx)) h) hne'
  have hord_eval {t₀ : Fin k} (ht₀ : t₀ ∈ A) {Q : Place C X.toScheme.functionField} {kQ : ℤ}
      (hkQ_neg : kQ < 0) (hQt : kord (hω_ne t₀) Q = kQ)
      (hQother : ∀ t ∈ A, t ≠ t₀ → 0 ≤ kord (hω_ne t) Q) :
      kord hθ Q = kQ := by
    have ha_t₀ : a t₀ ≠ 0 := (Finset.mem_filter.mp ht₀).2
    have hsplit : θ = algebraMap C X.toScheme.functionField (a t₀) • ω t₀ +
        ∑ t ∈ A.erase t₀, algebraMap C X.toScheme.functionField (a t) • ω t := by
      have hsum_er := Finset.add_sum_erase A
        (fun t ↦ algebraMap C X.toScheme.functionField (a t) • ω t) ht₀
      dsimp only [A] at hsum_er; rw [hθ_A, ← hsum_er]
    set rest := ∑ t ∈ A.erase t₀, algebraMap C X.toScheme.functionField (a t) • ω t
    rcases eq_or_ne rest 0 with hr0 | hrne
    · rw [hr0, add_zero] at hsplit
      rw [kord_congr hsplit hθ (hk_term ha_t₀) Q, hk_ord_term ha_t₀ Q, hQt]
    · have hrest_ge : 0 ≤ kord hrne Q := hsum_kord_ge
        (fun t ht ↦ (Finset.mem_filter.mp (Finset.erase_subset _ _ ht)).2) Q 0
        (fun t ht ↦ hQother t (Finset.erase_subset _ _ ht) (Finset.mem_erase.mp ht).1) hrne
      obtain ⟨hsum, hkeq⟩ := kord_add_eq_left_of_lt (hk_term ha_t₀) hrne (by
        rw [hk_ord_term ha_t₀ Q, hQt]; omega)
      rw [kord_congr hsplit.symm hsum hθ Q, hk_ord_term ha_t₀ Q, hQt] at hkeq
      exact hkeq
  have hθ_R {t₀ : Fin k} (ht₀ : t₀ ∈ A) : kord hθ (Rt t₀) = -1 :=
    hord_eval ht₀ (by norm_num) (hω_R t₀) fun t _ ht ↦
      hω_reg t (Rt t₀) (hRt_inj.ne ht.symm) (hRS _ _) (hRS _ _) (hRT _)
  have hθ_S1 {t₀ : Fin k} (ht₀ : t₀ ∈ A) : kord hθ (S1 t₀) = -2 :=
    hord_eval ht₀ (by norm_num) (hω_S1 t₀) fun t _ ht ↦
      hω_reg t (S1 t₀) (hRS _ _).symm (hS1_inj.ne ht.symm) (hS12 _ _) (hST _)
  have hθ_S2 {t₀ : Fin k} (ht₀ : t₀ ∈ A) : kord hθ (S2 t₀) = -((q t₀ : ℤ) + 1) :=
    hord_eval ht₀ (by omega) (hω_S2 t₀) fun t _ ht ↦
      hω_reg t (S2 t₀) (hRS _ _).symm (hS12 _ _).symm (hS2_inj.ne ht.symm) (hST _)
  have hθ_Rstar : kord hθ (Rt tstar) = -1 := hθ_R htstar_mem
  have hθ_S1star : kord hθ (S1 tstar) = -2 := hθ_S1 htstar_mem
  have hθ_S2star : kord hθ (S2 tstar) = -((q tstar : ℤ) + 1) := hθ_S2 htstar_mem
  have hθ_T₀ : (-1 : ℤ) ≤ kord hθ T₀ := by
    have hθ_ne' : (∑ t ∈ A, algebraMap C X.toScheme.functionField (a t) • ω t) ≠ 0 :=
      hθ_A ▸ hθ
    rw [kord_congr hθ_A hθ hθ_ne' T₀]
    exact hsum_kord_ge (fun t ht ↦ (Finset.mem_filter.mp ht).2) T₀ (-1)
      (fun t _ ↦ hω_T t) hθ_ne'
  have hkres_S1 : kres (S1 tstar) θ = a tstar := by
    rw [hθ_A, kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp only [← kres_def, kres_smul_const]
    rw [Finset.sum_eq_single tstar (fun t _ ht ↦ by rw [(hω_out_res tstar t ht.symm).2.1, mul_zero])
      (fun h ↦ absurd htstar_mem h), hres_S1 tstar, mul_one]
  have hkres_S2 : kres (S2 tstar) θ = α₀ * a tstar := by
    rw [hθ_A, kres_def, Place.kaehlerResidueOfPerfectField_sum]
    simp only [← kres_def, kres_smul_const]
    rw [Finset.sum_eq_single tstar (fun t _ ht ↦ by rw [(hω_out_res tstar t ht.symm).2.2, mul_zero])
      (fun h ↦ absurd htstar_mem h), hres_S2 tstar, mul_comm]
  have hn_pos : 0 < (simplePolesFinset hθ).card :=
    Finset.card_pos.mpr ⟨Rt tstar, (mem_simplePolesFinset_iff hθ _).mpr hθ_Rstar⟩
  have hm_ge2 : 2 ≤ (higherPolesFinset hθ).card := by
    have hsub : {S1 tstar, S2 tstar} ⊆ higherPolesFinset hθ := by
      intro Q hQ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl
      · exact (mem_higherPolesFinset_iff hθ _).mpr (by rw [hθ_S1star])
      · have := (hq_prime tstar).two_le
        exact (mem_higherPolesFinset_iff hθ _).mpr (by rw [hθ_S2star]; omega)
    calc 2 = ({S1 tstar, S2 tstar} : Finset _).card := (Finset.card_pair (hS12 tstar tstar)).symm
      _ ≤ (higherPolesFinset hθ).card := Finset.card_le_card hsub
  have hθ_reg_out {Q : Place C X.toScheme.functionField}
      (hQR : ∀ t ∈ A, Q ≠ Rt t) (hQS1 : ∀ t ∈ A, Q ≠ S1 t)
      (hQS2 : ∀ t ∈ A, Q ≠ S2 t) (hQT : Q ≠ T₀) : 0 ≤ kord hθ Q := by
    have hθ_ne' : (∑ t ∈ A, algebraMap C X.toScheme.functionField (a t) • ω t) ≠ 0 :=
      hθ_A ▸ hθ
    rw [kord_congr hθ_A hθ hθ_ne' Q]
    exact hsum_kord_ge (fun t ht ↦ (Finset.mem_filter.mp ht).2) Q 0
      (fun t ht ↦ hω_reg t Q (hQR t ht) (hQS1 t ht) (hQS2 t ht) hQT) hθ_ne'
  have hsp_sub : simplePolesFinset hθ ⊆ insert T₀ (Finset.univ.image R) := fun Q hQ ↦ by
    rw [mem_simplePolesFinset_iff] at hQ
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hnot
    have hQR : ∀ t ∈ A, Q ≠ Rt t := fun t _ ↦ Ne.symm (hnot.2 ⟨t.1, by omega⟩)
    by_cases hS1 : ∃ t ∈ A, Q = S1 t
    · obtain ⟨t, ht, rfl⟩ := hS1; rw [hθ_S1 ht] at hQ; omega
    · by_cases hS2 : ∃ t ∈ A, Q = S2 t
      · obtain ⟨t, ht, rfl⟩ := hS2
        have := (hq_prime t).two_le; rw [hθ_S2 ht] at hQ; omega
      · push Not at hS1 hS2
        have := hθ_reg_out hQR hS1 hS2 hnot.1; omega
  have hhp_cases : ∀ Q ∈ higherPolesFinset hθ,
      (∃ t ∈ A, Q = S1 t ∧ kord hθ Q = -2) ∨
        (∃ t ∈ A, Q = S2 t ∧ kord hθ Q = -((q t : ℤ) + 1)) := fun Q hQ ↦ by
    rw [mem_higherPolesFinset_iff] at hQ
    by_cases hS1 : ∃ t ∈ A, Q = S1 t
    · obtain ⟨t, ht, rfl⟩ := hS1; exact Or.inl ⟨t, ht, rfl, hθ_S1 ht⟩
    · by_cases hS2 : ∃ t ∈ A, Q = S2 t
      · obtain ⟨t, ht, rfl⟩ := hS2; exact Or.inr ⟨t, ht, rfl, hθ_S2 ht⟩
      · push Not at hS1 hS2
        by_cases hR' : ∃ t ∈ A, Q = Rt t
        · obtain ⟨t, ht, rfl⟩ := hR'; rw [hθ_R ht] at hQ; omega
        · by_cases hT' : Q = T₀
          · rw [hT'] at hQ; omega
          · push Not at hR'; have := hθ_reg_out hR' hS1 hS2 hT'; omega
  have hhp_sub : higherPolesFinset hθ ⊆ Finset.univ.image S := fun Q hQ ↦ by
    rcases hhp_cases Q hQ with ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩ <;>
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hsp_card : (simplePolesFinset hθ).card ≤ n + 1 := by
    have h1 := Finset.card_le_card hsp_sub
    have h2 := Finset.card_insert_le T₀ (Finset.univ.image R)
    have h3 : (Finset.univ.image R).card ≤ n :=
      Finset.card_image_le.trans (Fintype.card_fin n).le
    omega
  have hhp_card : (higherPolesFinset hθ).card ≤ m := by
    have h1 := Finset.card_le_card hhp_sub
    have h2 : (Finset.univ.image S).card ≤ m :=
      Finset.card_image_le.trans (Fintype.card_fin m).le
    omega
  have hhur : ∀ Q ∈ higherPolesFinset hθ, (-kord hθ Q - 1).natAbs ∈
      hurwitzSet (2 * X.toScheme.genus C + (simplePolesFinset hθ).card +
        (higherPolesFinset hθ).card + 1) := fun Q hQ ↦ by
    rcases hhp_cases Q hQ with ⟨t, -, -, hkQ⟩ | ⟨t, -, -, hkQ⟩
    · rw [hkQ, show (-(-2 : ℤ) - 1).natAbs = 1 by decide]
      exact one_mem_hurwitzSet _
    · rw [hkQ, show (-(-((q t : ℤ) + 1)) - 1).natAbs = q t by omega]
      exact prime_mem_hurwitzSet_of_lt (hq_prime t) (by have := hq_gt t; omega)
  have hdist : ∃ Q₀ ∈ higherPolesFinset hθ,
      ∀ Q ∈ higherPolesFinset hθ, Q ≠ Q₀ → kord hθ Q ≠ kord hθ Q₀ := by
    refine ⟨S2 tstar, (mem_higherPolesFinset_iff hθ _).mpr (by
        have := (hq_prime tstar).two_le; rw [hθ_S2star]; omega), fun Q hQ hne ↦ ?_⟩
    rcases hhp_cases Q hQ with ⟨t, -, -, hkQ⟩ | ⟨t, -, hQt, hkQ⟩
    · have := (hq_prime tstar).two_le; rw [hkQ, hθ_S2star]; omega
    · have htne : t ≠ tstar := fun h ↦ hne (hQt.trans (congrArg S2 h))
      have hqne : q t ≠ q tstar := hq_mono.injective.ne htne
      rw [hkQ, hθ_S2star]; omega
  have hres : ∃ Q₁ ∈ higherPolesFinset hθ, ∃ Q₂ ∈ higherPolesFinset hθ,
      kres Q₁ θ ≠ 0 ∧ kres Q₂ θ ≠ 0 ∧ ¬ ∃ r : ℚ, kres Q₁ θ = (r : C) * kres Q₂ θ := by
    refine ⟨S2 tstar, (mem_higherPolesFinset_iff hθ _).mpr (by
        have := (hq_prime tstar).two_le; rw [hθ_S2star]; omega),
      S1 tstar, (mem_higherPolesFinset_iff hθ _).mpr (by rw [hθ_S1star]),
      by rw [hkres_S2]; exact mul_ne_zero hα₀_ne ha_tstar,
      by rw [hkres_S1]; exact ha_tstar, ?_⟩
    rintro ⟨r, hr⟩
    rw [hkres_S2, hkres_S1] at hr
    exact hα₀_nrat ⟨r, mul_right_cancel₀ ha_tstar hr⟩
  exact isNew_and_isGeneralType_dim_count_of_ne_rat_mul hθ hn_pos hm_ge2 hhur hdist hres

private theorem omegaDivisor_mono {X : RegularProperCurveCat C}
    {D₁ D₂ : Divisor C X.toScheme.functionField} (hD : D₁ ≤ D₂) :
    omegaDivisor X D₁ ≤ omegaDivisor X D₂ := fun _ hω ↦
  (mem_omegaDivisor_iff).mpr fun h0 ↦ (neg_le_neg hD).trans ((mem_omegaDivisor_iff).mp hω h0)

/-- **Sharp Repaired Theorem 4.11(i)** on `ℙ¹` (`NGADE.tex:576`): given distinct simple poles `R`,
distinct higher poles `S` (disjoint from `R`), `1 ≤ z₀`, `2 ≤ w j`, and strictly increasing primes
`q : Fin (min n (m / 2)) → ℕ` above `n + m + 2` with `q t + 1 ≤ w ⟨2 * t.1 + 1, _⟩`, `Ω(D)`
contains a `(min n (m / 2))`-dimensional subspace whose every nonzero element is new and general. -/
theorem dim_thm_p1_repaired {n m z₀ : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) (hz₀ : 1 ≤ z₀)
    (R : Fin n → C) (S : Fin m → C)
    (hR : Function.Injective R) (hS : Function.Injective S) (hRS : ∀ i j, R i ≠ S j)
    (w : Fin m → ℕ) (hw : ∀ j, 2 ≤ w j)
    (q : Fin (min n (m / 2)) → ℕ) (hq_prime : ∀ t, Nat.Prime (q t)) (hq_mono : StrictMono q)
    (hq_gt : ∀ t, n + m + 2 < q t)
    (hq_le : ∀ t : Fin (min n (m / 2)), q t + 1 ≤ w ⟨2 * t.1 + 1, by omega⟩) :
    let D : Divisor C (projectiveLineCurve C).toScheme.functionField :=
      (∑ i : Fin n, WeilDivisor.ofPoint (p1Point (R i))) +
        (z₀ : ℤ) • WeilDivisor.ofPoint (p1Infty C) +
        ∑ j : Fin m, (w j : ℤ) • WeilDivisor.ofPoint (p1Point (S j))
    ∃ W : Submodule C Ω[(projectiveLineCurve C).toScheme.functionField⁄C],
      W ≤ omegaDivisor (projectiveLineCurve C) D ∧ Module.finrank C W = min n (m / 2) ∧
      1 ≤ Module.finrank C W ∧ ∀ θ ∈ W, θ ≠ 0 → IsNew θ ∧ IsGeneralType θ := by
  intro D
  obtain ⟨W, hW, hdim, hpos, hng⟩ := dim_thm_repaired_general hn hm
    (fun i ↦ p1Point (R i)) (fun j ↦ p1Point (S j)) (p1Infty C)
    (p1Point_injective.comp hR) (p1Point_injective.comp hS)
    (fun i j ↦ p1Point_injective.ne (hRS i j))
    (fun i ↦ p1Point_ne_p1Infty (R i)) (fun j ↦ p1Point_ne_p1Infty (S j))
    w hw hz₀ q hq_prime hq_mono
    (fun t ↦ by rw [genus_projectiveLineCurve]; simpa using hq_gt t) hq_le
  refine ⟨W, hW.trans (omegaDivisor_mono (le_of_eq ?_)), hdim, hpos, hng⟩
  dsimp only [D]; abel

/-- **Sharp Repaired Theorem 4.11(ii)** on an elliptic curve (`NGADE.tex:577`): for an elliptic
model `M : OddModel X 1`, distinct ordinary places `R` and `S` (disjoint from each other,
special places, and `∞`), `1 ≤ n`, `2 ≤ m`, `2 ≤ w j`, not all `v`/`vinf` zero, and strictly
increasing primes `q : Fin (min n (m / 2)) → ℕ` above `n + m + 4` with
`q t + 1 ≤ w ⟨2 * t.1 + 1, _⟩`, `Ω(D)` contains a `(min n (m / 2))`-dimensional subspace whose
every nonzero element is new and of general type. -/
theorem dim_thm_elliptic_repaired {X : RegularProperCurveCat C} (M : OddModel X 1)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (R : Fin n → Place C X.toScheme.functionField)
    (S : Fin m → Place C X.toScheme.functionField)
    (hR : Function.Injective R) (hS : Function.Injective S) (hRS : ∀ i j, R i ≠ S j)
    (hRT : ∀ i t, R i ≠ M.specialPlace t) (hRI : ∀ i, R i ≠ M.inftyPlace)
    (hST : ∀ j t, S j ≠ M.specialPlace t) (hSI : ∀ j, S j ≠ M.inftyPlace)
    (w : Fin m → ℕ) (hw : ∀ j, 2 ≤ w j) (v : Fin 3 → ℕ) (vinf : ℕ)
    (hv : (∃ t, 1 ≤ v t) ∨ 1 ≤ vinf)
    (q : Fin (min n (m / 2)) → ℕ) (hq_prime : ∀ t, Nat.Prime (q t)) (hq_mono : StrictMono q)
    (hq_gt : ∀ t, n + m + 4 < q t)
    (hq_le : ∀ t : Fin (min n (m / 2)), q t + 1 ≤ w ⟨2 * t.1 + 1, by omega⟩) :
    let D : Divisor C X.toScheme.functionField :=
      (∑ i : Fin n, (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        (∑ j : Fin m, (w j : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
        (∑ t : Fin 3, (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
        (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace
    ∃ W : Submodule C Ω[X.toScheme.functionField⁄C],
      W ≤ omegaDivisor X D ∧ Module.finrank C W = min n (m / 2) ∧ 1 ≤ Module.finrank C W ∧
      ∀ θ ∈ W, θ ≠ 0 → IsNew θ ∧ IsGeneralType θ := by
  intro D
  have hD₁₂ : (∑ i : Fin n, WeilDivisor.ofPoint (R i)) +
      ∑ j : Fin m, (w j : ℤ) • WeilDivisor.ofPoint (S j) ≤
      (∑ i : Fin n, (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        ∑ j : Fin m, (w j : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j))) :=
    add_le_add
      (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg _))
      (Finset.sum_le_sum fun j _ ↦ by
        rw [smul_add]; exact le_add_of_nonneg_right
          (smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)))
  have hD_sp_nn : 0 ≤ ∑ t : Fin 3, (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t) :=
    Finset.sum_nonneg fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  have hD_inf_nn : 0 ≤ (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace :=
    smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  rcases hv with ⟨t₀, ht₀⟩ | hinf
  · obtain ⟨W, hW, hdim, hpos, hng⟩ := dim_thm_repaired_general hn hm R S (M.specialPlace t₀)
      hR hS hRS (fun i ↦ hRT i t₀) (fun j ↦ hST j t₀) w hw ht₀ q hq_prime hq_mono
      (fun t ↦ by rw [M.genus_eq]; have := hq_gt t; omega) hq_le
    refine ⟨W, hW.trans (omegaDivisor_mono ?_), hdim, hpos, hng⟩
    have hT_le : (v t₀ : ℤ) • WeilDivisor.ofPoint (M.specialPlace t₀) ≤
        (∑ t : Fin 3, (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
          (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace :=
      (Finset.single_le_sum (f := fun t ↦ (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t))
        (fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
        (Finset.mem_univ t₀)).trans (le_add_of_nonneg_right hD_inf_nn)
    exact (add_le_add hD₁₂ hT_le).trans_eq (add_assoc _ _ _).symm
  · obtain ⟨W, hW, hdim, hpos, hng⟩ := dim_thm_repaired_general hn hm R S M.inftyPlace
      hR hS hRS hRI hSI w hw hinf q hq_prime hq_mono
      (fun t ↦ by rw [M.genus_eq]; have := hq_gt t; omega) hq_le
    refine ⟨W, hW.trans (omegaDivisor_mono ?_), hdim, hpos, hng⟩
    have hI_le : (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace ≤
        (∑ t : Fin 3, (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
          (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace := le_add_of_nonneg_left hD_sp_nn
    exact (add_le_add hD₁₂ hI_le).trans_eq (add_assoc _ _ _).symm

/-- **Sharp Repaired Theorem 4.11(iii)** on a hyperelliptic curve (`NGADE.tex:578`): for an
odd-degree model `M : OddModel X g` (`1 ≤ g`), distinct ordinary places `R` and `S` (disjoint from
each other, special places, and `∞`), `1 ≤ n`, `2 ≤ m`, `2 ≤ w j`, not all `v`/`vinf` zero, and
strictly increasing primes `q : Fin (min n (m / 2)) → ℕ` above `2 * g + n + m + 2` with
`q t + 1 ≤ w ⟨2 * t.1 + 1, _⟩`, `Ω(D)` contains a `(min n (m / 2))`-dimensional subspace whose
every nonzero element is new and of general type. -/
theorem dim_thm_hyperelliptic_repaired {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (R : Fin n → Place C X.toScheme.functionField)
    (S : Fin m → Place C X.toScheme.functionField)
    (hR : Function.Injective R) (hS : Function.Injective S) (hRS : ∀ i j, R i ≠ S j)
    (hRT : ∀ i t, R i ≠ M.specialPlace t) (hRI : ∀ i, R i ≠ M.inftyPlace)
    (hST : ∀ j t, S j ≠ M.specialPlace t) (hSI : ∀ j, S j ≠ M.inftyPlace)
    (w : Fin m → ℕ) (hw : ∀ j, 2 ≤ w j) (v : Fin (2 * g + 1) → ℕ) (vinf : ℕ)
    (hv : (∃ t, 1 ≤ v t) ∨ 1 ≤ vinf)
    (q : Fin (min n (m / 2)) → ℕ) (hq_prime : ∀ t, Nat.Prime (q t)) (hq_mono : StrictMono q)
    (hq_gt : ∀ t, 2 * g + n + m + 2 < q t)
    (hq_le : ∀ t : Fin (min n (m / 2)), q t + 1 ≤ w ⟨2 * t.1 + 1, by omega⟩) :
    let D : Divisor C X.toScheme.functionField :=
      (∑ i : Fin n, (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        (∑ j : Fin m, (w j : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j)))) +
        (∑ t : Fin (2 * g + 1), (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
        (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace
    ∃ W : Submodule C Ω[X.toScheme.functionField⁄C],
      W ≤ omegaDivisor X D ∧ Module.finrank C W = min n (m / 2) ∧ 1 ≤ Module.finrank C W ∧
      ∀ θ ∈ W, θ ≠ 0 → IsNew θ ∧ IsGeneralType θ := by
  intro D
  have hD₁₂ : (∑ i : Fin n, WeilDivisor.ofPoint (R i)) +
      ∑ j : Fin m, (w j : ℤ) • WeilDivisor.ofPoint (S j) ≤
      (∑ i : Fin n, (WeilDivisor.ofPoint (R i) + WeilDivisor.ofPoint (M.conjugatePlace (R i)))) +
        ∑ j : Fin m, (w j : ℤ) •
          (WeilDivisor.ofPoint (S j) + WeilDivisor.ofPoint (M.conjugatePlace (S j))) :=
    add_le_add
      (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg _))
      (Finset.sum_le_sum fun j _ ↦ by
        rw [smul_add]; exact le_add_of_nonneg_right
          (smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)))
  have hD_sp_nn : 0 ≤ ∑ t : Fin (2 * g + 1),
      (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t) :=
    Finset.sum_nonneg fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  have hD_inf_nn : 0 ≤ (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace :=
    smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  rcases hv with ⟨t₀, ht₀⟩ | hinf
  · obtain ⟨W, hW, hdim, hpos, hng⟩ := dim_thm_repaired_general hn hm R S (M.specialPlace t₀)
      hR hS hRS (fun i ↦ hRT i t₀) (fun j ↦ hST j t₀) w hw ht₀ q hq_prime hq_mono
      (fun t ↦ by rw [M.genus_eq]; exact hq_gt t) hq_le
    refine ⟨W, hW.trans (omegaDivisor_mono ?_), hdim, hpos, hng⟩
    have hT_le : (v t₀ : ℤ) • WeilDivisor.ofPoint (M.specialPlace t₀) ≤
        (∑ t : Fin (2 * g + 1), (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
          (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace :=
      (Finset.single_le_sum
        (f := fun t ↦ (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t))
        (fun _ _ ↦ smul_nonneg (Int.natCast_nonneg _) (WeilDivisor.ofPoint_nonneg _))
        (Finset.mem_univ t₀)).trans (le_add_of_nonneg_right hD_inf_nn)
    exact (add_le_add hD₁₂ hT_le).trans_eq (add_assoc _ _ _).symm
  · obtain ⟨W, hW, hdim, hpos, hng⟩ := dim_thm_repaired_general hn hm R S M.inftyPlace
      hR hS hRS hRI hSI w hw hinf q hq_prime hq_mono
      (fun t ↦ by rw [M.genus_eq]; exact hq_gt t) hq_le
    refine ⟨W, hW.trans (omegaDivisor_mono ?_), hdim, hpos, hng⟩
    have hI_le : (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace ≤
        (∑ t : Fin (2 * g + 1), (v t : ℤ) • WeilDivisor.ofPoint (M.specialPlace t)) +
          (vinf : ℤ) • WeilDivisor.ofPoint M.inftyPlace := le_add_of_nonneg_left hD_sp_nn
    exact (add_le_add hD₁₂ hI_le).trans_eq (add_assoc _ _ _).symm

end RepairedTheorem411

end Papers.arxiv_2408_00302
