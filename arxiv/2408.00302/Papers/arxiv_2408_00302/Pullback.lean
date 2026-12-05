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

import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Differential.Kaehler
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Elliptic.NormalForm
import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Pullback Behavior, Classification Criteria, and Ramification Bounds

Pullback formulas for `kord` and `kres`, pole/zero invariance under pullback, characterizations of
exact/exponential/Weierstrass/general type `1`-forms, pullback degree bounds, and Riemann–Hurwitz
criteria for new general type `1`-forms (`NGADE.tex` Sections 3, 4.1, and 4.2).

## Formalization notes

* In `NGADE.tex` Remark `(i)^*` (line 417), the Hurwitz threshold `2g_X + r + n - 1` and
  distinctness on `higherPolesFinset` are slightly misstated; the sharp valid statement
  (`isNew_and_isGeneralType_of_zeros_hurwitz`) uses `2g_X + n + m - 1` and distinctness on
  `zerosFinset`.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section PullbackBase
variable {C : Type*} [Field C] {X Y : RegularProperCurveCat C}

/-- If `(X, ω)` pulls back from `(Y, η)` and `ω ≠ 0`, then `η ≠ 0`. -/
theorem ne_zero_of_isPullback {φ : X ⟶ Y} {ω : Ω[X.toScheme.functionField⁄C]}
    {η : Ω[Y.toScheme.functionField⁄C]} (hpb : IsPullback φ ω η) (hω : ω ≠ 0) : η ≠ 0 :=
  fun h0 ↦ hω (by rw [← (isPullback_iff φ ω η).mp hpb, h0, pullbackDifferential_zero])

/-- Pullback preserves exact type differentials. -/
theorem isExactType_pullback (φ : X ⟶ Y) {η : Ω[Y.toScheme.functionField⁄C]}
    (h : IsExactType η) : IsExactType (pullbackDifferential φ η) := by
  obtain ⟨f, rfl⟩ := (isExactType_iff η).mp h
  exact (isExactType_iff _).mpr ⟨φ.hom.functionFieldAlgHom C f, pullbackDifferential_D φ f⟩

/-- Pullback preserves exponential type differentials. -/
theorem isExponentialType_pullback (φ : X ⟶ Y) {η : Ω[Y.toScheme.functionField⁄C]}
    (h : IsExponentialType η) : IsExponentialType (pullbackDifferential φ η) := by
  obtain ⟨f, c, hf, hc, rfl⟩ := (isExponentialType_iff η).mp h
  refine (isExponentialType_iff _).mpr ⟨φ.hom.functionFieldAlgHom C f, c,
    fun h0 ↦ hf ((φ.hom.functionFieldAlgHom C).injective (by rwa [map_zero])), hc, ?_⟩
  rw [pullbackDifferential_smul, pullbackDifferential_D, map_inv₀, map_mul, AlgHom.commutes]

/-- Pullback preserves Weierstrass type differentials. -/
theorem isWeierstrassType_pullback (φ : X ⟶ Y) {η : Ω[Y.toScheme.functionField⁄C]}
    (h : IsWeierstrassType η) : IsWeierstrassType (pullbackDifferential φ η) := by
  obtain ⟨g, f, a, b, hg, hdisc, heq, rfl⟩ := (isWeierstrassType_iff η).mp h
  refine (isWeierstrassType_iff _).mpr ⟨φ.hom.functionFieldAlgHom C g,
    φ.hom.functionFieldAlgHom C f, a, b,
    fun h0 ↦ hg ((φ.hom.functionFieldAlgHom C).injective (by rwa [map_zero])), hdisc,
    by simpa only [map_pow, map_add, map_mul, AlgHom.commutes] using
      congrArg (φ.hom.functionFieldAlgHom C) heq,
    by rw [pullbackDifferential_smul, pullbackDifferential_D, map_inv₀]⟩

end PullbackBase

section PullbackOrdersAndResidues
variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Pullback formula for local orders: `ord_P(φ^* η) + 1 = e_P (ord_{φ(P)}(η) + 1)`. -/
theorem ord_pullbackDifferential_add_one {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) :
    kord hω P + 1 = (ramificationIndex φ P : ℤ) * (kord hη (restrictPlace φ P) + 1) := by
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
  have hω_eq := ((isPullback_iff φ ω η).mp hpb).symm.trans (pullbackDifferential_eq_map φ η)
  rw [kord_congr hω_eq hω (hω_eq ▸ hω) P, kord_def, kord_def, restrictPlace_def,
    ramificationIndex_def]
  exact KaehlerDifferential.kaehlerOrder_map_add_one_of_charZero Y.isFunctionField
    X.isFunctionField (isIntegrallyClosedIn_curve Y) (isIntegrallyClosedIn_curve X) hη P
    (hω_eq ▸ hω)

/-- Pullback formula for residues: `res_P(φ^* η) = e_P · res_{φ(P)}(η)`. -/
theorem kres_pullbackDifferential {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (P : Place C X.toScheme.functionField) :
    kres P ω = (ramificationIndex φ P : C) * kres (restrictPlace φ P) η := by
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  rw [((isPullback_iff φ ω η).mp hpb).symm.trans (pullbackDifferential_eq_map φ η),
    kres_def, kres_def, restrictPlace_def, ramificationIndex_def]
  exact TauCeti.Place.kaehlerResidueOfPerfectField_map P (placeDegree_eq_one X P)
    (placeDegree_eq_one Y _) Y.isFunctionField X.isFunctionField η

section Obv
variable {X Y : RegularProperCurveCat C} {φ : X ⟶ Y}
  {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}

/-- A place `P` is a simple pole of `φ^* η` iff `restrictPlace φ P` is a simple pole of `η`. -/
theorem mem_simplePolesFinset_pullback_iff (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) :
    P ∈ simplePolesFinset hω ↔ restrictPlace φ P ∈ simplePolesFinset hη := by
  rw [mem_simplePolesFinset_iff, mem_simplePolesFinset_iff]
  have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
  have he := Int.natCast_ne_zero.mpr (ramificationIndex_pos φ P).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, neg_add_cancel, mul_zero] at hord; omega⟩
  have := (mul_eq_zero.mp (by omega :
    (ramificationIndex φ P : ℤ) * (kord hη (restrictPlace φ P) + 1) = 0)).resolve_left he
  omega

/-- Forward and fiberwise invariance of simple poles under pullback. -/
theorem obv_simple_pole (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη) :
    (∀ P ∈ simplePolesFinset hω, restrictPlace φ P ∈ simplePolesFinset hη) ∧
      (∀ Q ∈ simplePolesFinset hη, ∀ P ∈ fiberPlaces φ Q, P ∈ simplePolesFinset hω) :=
  ⟨fun P hP ↦ (mem_simplePolesFinset_pullback_iff hpb hη hω P).mp hP, fun Q hQ P hP ↦
    (mem_simplePolesFinset_pullback_iff hpb hη hω P).mpr ((mem_fiberPlaces_iff φ Q P).mp hP ▸ hQ)⟩

/-- `ramificationIndex φ P` divides `(kord hω P + 1).natAbs` for every place `P`. -/
theorem ramificationIndex_dvd_kord_add_one_natAbs (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) : ramificationIndex φ P ∣ (kord hω P + 1).natAbs :=
  Int.natCast_dvd.mp ⟨_, ord_pullbackDifferential_add_one φ hpb hη hω P⟩

/-- `(ramificationIndex φ P : ℤ)` divides `kord hω P + 1` for every place `P`. -/
theorem ramificationIndex_dvd_kord_add_one (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) : (ramificationIndex φ P : ℤ) ∣ kord hω P + 1 :=
  ⟨_, ord_pullbackDifferential_add_one φ hpb hη hω P⟩

/-- On higher poles, `(ramificationIndex φ P : ℤ) ∣ |kord hω P + 1|`. -/
theorem ramificationIndex_dvd_abs_kord_add_one (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {P : Place C X.toScheme.functionField} (_hP : P ∈ higherPolesFinset hω) :
    (ramificationIndex φ P : ℤ) ∣ |kord hω P + 1| :=
  Int.natCast_dvd.mpr
    (by rw [Int.natAbs_abs]; exact ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω P)

/-- A place `P` is a higher pole of `φ^* η` iff `restrictPlace φ P` is a higher pole of `η`. -/
theorem mem_higherPolesFinset_pullback_iff (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) :
    P ∈ higherPolesFinset hω ↔ restrictPlace φ P ∈ higherPolesFinset hη := by
  rw [mem_higherPolesFinset_iff, mem_higherPolesFinset_iff]
  have := ord_pullbackDifferential_add_one φ hpb hη hω P
  have : (1 : ℤ) ≤ ramificationIndex φ P := by exact_mod_cast ramificationIndex_pos φ P
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Divisibility, forward invariance, and fiberwise invariance for higher poles under pullback. -/
theorem obv_higher_pole (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη) :
    (∀ P ∈ higherPolesFinset hω, (ramificationIndex φ P : ℤ) ∣ |kord hω P + 1|) ∧
      (∀ P ∈ higherPolesFinset hω, restrictPlace φ P ∈ higherPolesFinset hη) ∧
      (∀ Q ∈ higherPolesFinset hη, ∀ P ∈ fiberPlaces φ Q, P ∈ higherPolesFinset hω) :=
  ⟨fun _ hP ↦ ramificationIndex_dvd_abs_kord_add_one hpb hη hω hP,
    fun P hP ↦ (mem_higherPolesFinset_pullback_iff hpb hη hω P).mp hP, fun Q hQ P hP ↦
    (mem_higherPolesFinset_pullback_iff hpb hη hω P).mpr ((mem_fiberPlaces_iff φ Q P).mp hP ▸ hQ)⟩

/-- Every fiber over a zero of `η` lies in the zeros of `φ^* η`. -/
theorem fiberPlaces_subset_zerosFinset (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {Q : Place C Y.toScheme.functionField} (hQ : Q ∈ zerosFinset hη) :
    ∀ P ∈ fiberPlaces φ Q, P ∈ zerosFinset hω := fun P hP ↦ by
  rw [mem_fiberPlaces_iff] at hP; rw [mem_zerosFinset_iff] at hQ ⊢
  have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
  have : (1 : ℤ) ≤ ramificationIndex φ P := by exact_mod_cast ramificationIndex_pos φ P
  rw [hP] at hord; nlinarith

/-- A zero `P` of `φ^* η` does not map to a zero of `η` iff `e_P = ord_P(φ^* η) + 1`. -/
theorem restrictPlace_notMem_zerosFinset_iff (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {P : Place C X.toScheme.functionField} (hP : P ∈ zerosFinset hω) :
    restrictPlace φ P ∉ zerosFinset hη ↔ (ramificationIndex φ P : ℤ) = kord hω P + 1 := by
  rw [mem_zerosFinset_iff] at hP ⊢
  have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
  have he : (0 : ℤ) < ramificationIndex φ P := by exact_mod_cast ramificationIndex_pos φ P
  have : (0 : ℤ) < kord hη (restrictPlace φ P) + 1 := by by_contra!; nlinarith
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Divisibility and image characterization for zeros under pullback. -/
theorem obv_zero (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη) :
    (∀ P ∈ zerosFinset hω, (ramificationIndex φ P : ℤ) ∣ kord hω P + 1) ∧
      (∀ Q ∈ zerosFinset hη, ∀ P ∈ fiberPlaces φ Q, P ∈ zerosFinset hω) ∧
      (∀ P ∈ zerosFinset hω,
        restrictPlace φ P ∉ zerosFinset hη ↔ (ramificationIndex φ P : ℤ) = kord hω P + 1) :=
  ⟨fun P _ ↦ ramificationIndex_dvd_kord_add_one hpb hη hω P,
    fun _ hQ ↦ fiberPlaces_subset_zerosFinset hpb hη hω hQ,
    fun _ hP ↦ restrictPlace_notMem_zerosFinset_iff hpb hη hω hP⟩

/-- Cross-multiplied fiber identity `(ord_{P₁}(ω) + 1) e_{P₂} = (ord_{P₂}(ω) + 1) e_{P₁}`. -/
theorem obv_fiber_mul (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {Q : Place C Y.toScheme.functionField} {P₁ P₂ : Place C X.toScheme.functionField}
    (hP₁ : P₁ ∈ fiberPlaces φ Q) (hP₂ : P₂ ∈ fiberPlaces φ Q) :
    (kord hω P₁ + 1) * (ramificationIndex φ P₂ : ℤ) =
      (kord hω P₂ + 1) * (ramificationIndex φ P₁ : ℤ) := by
  rw [ord_pullbackDifferential_add_one φ hpb hη hω P₁, (mem_fiberPlaces_iff φ Q P₁).mp hP₁,
    ord_pullbackDifferential_add_one φ hpb hη hω P₂, (mem_fiberPlaces_iff φ Q P₂).mp hP₂]; ring

/-- Quotient fiber identity `(ord_{P₁}(ω) + 1) / e_{P₁} = (ord_{P₂}(ω) + 1) / e_{P₂}`. -/
theorem obv_fiber_div (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {Q : Place C Y.toScheme.functionField} {P₁ P₂ : Place C X.toScheme.functionField}
    (hP₁ : P₁ ∈ fiberPlaces φ Q) (hP₂ : P₂ ∈ fiberPlaces φ Q) :
    (kord hω P₁ + 1) / (ramificationIndex φ P₁ : ℤ) =
      (kord hω P₂ + 1) / (ramificationIndex φ P₂ : ℤ) := by
  rw [ord_pullbackDifferential_add_one φ hpb hη hω P₁, (mem_fiberPlaces_iff φ Q P₁).mp hP₁,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (ramificationIndex_pos φ P₁).ne'),
    ord_pullbackDifferential_add_one φ hpb hη hω P₂, (mem_fiberPlaces_iff φ Q P₂).mp hP₂,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (ramificationIndex_pos φ P₂).ne')]

/-- Unramified places in the same fiber have identical local order under pullback. -/
theorem obv_fiber_kord_eq (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {Q : Place C Y.toScheme.functionField} {P₁ P₂ : Place C X.toScheme.functionField}
    (hP₁ : P₁ ∈ fiberPlaces φ Q) (hP₂ : P₂ ∈ fiberPlaces φ Q)
    (he₁ : ramificationIndex φ P₁ = 1) (he₂ : ramificationIndex φ P₂ = 1) :
    kord hω P₁ = kord hω P₂ := by
  have := obv_fiber_mul hpb hη hω hP₁ hP₂; rw [he₁, he₂] at this; omega

/-- A place `P` is a pole of `φ^* η` iff `restrictPlace φ P` is a pole of `η`. -/
theorem mem_polesFinset_pullback_iff (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    (P : Place C X.toScheme.functionField) :
    P ∈ polesFinset hω ↔ restrictPlace φ P ∈ polesFinset hη := by
  rw [mem_polesFinset_iff, mem_polesFinset_iff]
  have := ord_pullbackDifferential_add_one φ hpb hη hω P
  have : (0 : ℤ) < ramificationIndex φ P := by exact_mod_cast ramificationIndex_pos φ P
  exact ⟨fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- Pullback of a pole `Q` of residue `a` yields poles at all `P ∈ φ⁻¹(Q)` of residue `e_P a`. -/
theorem obv_residue (hpb : IsPullback φ ω η) (hη : η ≠ 0)
    (hω : ω ≠ 0 := (isPullback_iff φ ω η).mp hpb ▸ pullbackDifferential_ne_zero φ hη)
    {Q : Place C Y.toScheme.functionField} (hQ : Q ∈ polesFinset hη) {a : C} (ha : kres Q η = a) :
    ∀ P ∈ fiberPlaces φ Q, P ∈ polesFinset hω ∧ kres P ω = (ramificationIndex φ P : C) * a :=
  fun P hP ↦ ⟨(mem_polesFinset_pullback_iff hpb hη hω P).mpr
      ((mem_fiberPlaces_iff φ Q P).mp hP ▸ hQ),
    by rw [kres_pullbackDifferential φ hpb P, (mem_fiberPlaces_iff φ Q P).mp hP, ha]⟩

end Obv
end PullbackOrdersAndResidues

section KeyProposition

private theorem transcendental_of_D_ne_zero {C : Type*} [Field C] [IsAlgClosed C]
    {X : RegularProperCurveCat C} {h : X.toScheme.functionField}
    (hDh : D C X.toScheme.functionField h ≠ 0) : Transcendental C h := fun halg ↦ by
  obtain ⟨c, hc⟩ := (isIntegrallyClosedIn_curve X).isIntegral_iff.mp halg.isIntegral
  exact hDh (hc ▸ Derivation.map_algebraMap (D C X.toScheme.functionField) c)

private theorem D_ne_zero_of_exists_ord_ne_zero {C : Type*} [Field C] [CharZero C]
    {X : RegularProperCurveCat C} {z : X.toScheme.functionField}
    {P : Place C X.toScheme.functionField} (hord : P.ord z ≠ 0) :
    D C X.toScheme.functionField z ≠ 0 := fun h0 ↦ by
  have htr := P.transcendental_of_ord_ne_zero hord
  let _ := X.isFunctionField.finiteDimensional_adjoin htr
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective C C⟮z⟯)
  exact D_ne_zero_of_separating htr h0

private theorem ord_add_of_mem_filtration {C : Type*} [Field C]
    {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    {x r : X.toScheme.functionField} (hx : x ≠ 0) (hr : r ∈ P.filtration (P.ord x + 1)) :
    P.ord (x + r) = P.ord x := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [add_zero]
  · have := (P.mem_filtration_iff_le_ord hr0).mp hr
    exact (P.ord_add_eq_min_of_ord_ne hx hr0 (by omega)).trans (min_eq_left (by omega))

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem kord_D_cases {X : RegularProperCurveCat C} {h : X.toScheme.functionField}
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
    (map_ne_zero _).mpr (Int.cast_ne_zero.mpr hordne)
  have hm_eq : m • (t⁻¹ * h) = algebraMap C _ (m : C) * (t⁻¹ * h) := by
    rw [zsmul_eq_mul, map_intCast]
  have hlead_ne : m • (t⁻¹ * h) ≠ 0 := hm_eq ▸ mul_ne_zero hmF (mul_ne_zero (inv_ne_zero ht0) hh0)
  have hord_lead : P.ord (m • (t⁻¹ * h)) = m - 1 := by
    rw [hm_eq, P.ord_mul hmF (mul_ne_zero (inv_ne_zero ht0) hh0), P.ord_algebraMap, zero_add,
      P.ord_mul (inv_ne_zero ht0) hh0, P.ord_inv, ht]; ring
  rw [show derivativeOfSeparating htr h = m • (t⁻¹ * h) +
        (derivativeOfSeparating htr h - m • (t⁻¹ * h)) by abel,
    ord_add_of_mem_filtration P hlead_ne (by
      rw [hord_lead, sub_add_cancel]
      exact P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr (P.mem_filtration_ord h)),
    hord_lead]

private theorem kord_smul_inv_eq {X : RegularProperCurveCat C} {g h : X.toScheme.functionField}
    (hg : g ≠ 0) (hDh : D C X.toScheme.functionField h ≠ 0) (hω : g⁻¹ • D C _ h ≠ 0)
    (P : Place C X.toScheme.functionField) : kord hω P = -P.ord g + kord hDh P := by
  have hk := KaehlerDifferential.kaehlerOrder_smul X.isFunctionField
    (isIntegrallyClosedIn_curve X) hDh (Units.mk0 g hg)⁻¹ P
  rw [kord_def, kord_def]; simpa [Units.val_inv_eq_inv_val, Place.ord_inv] using hk

/-- An exact nonzero 1-form has at least one higher pole, no simple poles, and zero residues. -/
theorem key_proposition_exact {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hex : IsExactType ω) (hω : ω ≠ 0) :
    (higherPolesFinset hω).Nonempty ∧ simplePolesFinset hω = ∅ ∧
      (∀ P : Place C X.toScheme.functionField, kres P ω = 0) := by
  obtain ⟨h, rfl⟩ := (isExactType_iff ω).mp hex
  obtain ⟨P₀, hP₀⟩ :=
    TauCeti.Place.exists_ord_neg X.isFunctionField (transcendental_of_D_ne_zero hω)
  refine ⟨⟨P₀, (mem_higherPolesFinset_iff hω P₀).mpr
      (by have := (kord_D_cases hω P₀).2 hP₀.ne; omega)⟩,
    Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_,
    fun P ↦ by rw [kres_def, TauCeti.Place.kaehlerResidueOfPerfectField_D]⟩
  rw [mem_simplePolesFinset_iff] at hP; obtain ⟨c1, c2⟩ := kord_D_cases hω P
  rcases eq_or_ne (P.ord h) 0 with h0 | hne <;> [have := c1 h0; have := c2 hne] <;> omega

/-- An exponential nonzero 1-form has at least one simple pole, no higher poles, and residues at
simple poles that are nonzero integer multiples of a common nonzero scalar. -/
theorem key_proposition_exponential {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hexp : IsExponentialType ω) (hω : ω ≠ 0) :
    (simplePolesFinset hω).Nonempty ∧ higherPolesFinset hω = ∅ ∧
      ∃ c : C, c ≠ 0 ∧ ∀ P ∈ simplePolesFinset hω, ∃ m : ℤ, m ≠ 0 ∧ kres P ω = c * m := by
  obtain ⟨h, a, hh, ha, rfl⟩ := (isExponentialType_iff ω).mp hexp
  have hDh : D C X.toScheme.functionField h ≠ 0 := fun h0 ↦ hω (by rw [h0, smul_zero])
  have hkord (P : Place C X.toScheme.functionField) : kord hω P = -P.ord h + kord hDh P := by
    rw [kord_smul_inv_eq (mul_ne_zero ((map_ne_zero _).mpr ha) hh) hDh hω P,
      P.ord_mul ((map_ne_zero _).mpr ha) hh, P.ord_algebraMap, zero_add]
  obtain ⟨P₀, hP₀⟩ :=
    TauCeti.Place.exists_ord_neg X.isFunctionField (transcendental_of_D_ne_zero hDh)
  refine ⟨⟨P₀, (mem_simplePolesFinset_iff hω P₀).mpr
      (by rw [hkord P₀, (kord_D_cases hDh P₀).2 hP₀.ne]; ring)⟩,
    Finset.eq_empty_iff_forall_notMem.mpr fun P hP ↦ ?_, a⁻¹, inv_ne_zero ha, fun P hP ↦ ?_⟩
  · rw [mem_higherPolesFinset_iff, hkord P] at hP; obtain ⟨c1, c2⟩ := kord_D_cases hDh P
    rcases eq_or_ne (P.ord h) 0 with h0 | hne <;> [have := c1 h0; have := c2 hne] <;> omega
  · rw [mem_simplePolesFinset_iff, hkord P] at hP
    refine ⟨P.ord h, fun h0 ↦ by have := (kord_D_cases hDh P).1 h0; omega, ?_⟩
    obtain ⟨t, ht, -⟩ := P.exists_ord_eq_one_and_forall_mem_ord_eq_zero ∅
    obtain ⟨htr_t, hsep_t⟩ :=
      P.transcendental_and_isSeparable_adjoin_of_ord_eq_one X.isFunctionField ht
    let _ := hsep_t; let _ := P.isSeparable_residueField_of_perfectField X.isFunctionField
    set m : ℤ := P.ord h
    set g := h⁻¹ * derivativeOfSeparating htr_t h - algebraMap C _ (m : C) * t⁻¹
    have hg_int : g ∈ P.integers := by
      have hrem : h⁻¹ * (derivativeOfSeparating htr_t h - m • (t⁻¹ * h)) ∈ P.integers := by
        rw [← P.mem_filtration_zero_iff]
        simpa only [m, Place.ord_inv, neg_add_cancel] using P.mul_mem_filtration
          (P.mem_filtration_ord h⁻¹)
          (P.derivativeOfSeparating_sub_zsmul_mem_filtration ht htr_t (P.mem_filtration_ord h))
      convert hrem using 1; dsimp [g]; rw [mul_sub, zsmul_eq_mul, map_intCast]; field_simp
    have hω_decomp : (algebraMap C X.toScheme.functionField a * h)⁻¹ •
        D C X.toScheme.functionField h =
        algebraMap C X.toScheme.functionField (a⁻¹ * (m : C)) •
          (t⁻¹ • D C X.toScheme.functionField t) +
        (algebraMap C X.toScheme.functionField a⁻¹ * g) • D C X.toScheme.functionField t := by
      rw [← derivativeOfSeparating_smul_D htr_t h, smul_smul, smul_smul, ← add_smul]
      congr 1; dsimp [g]; rw [map_mul, map_inv₀, map_intCast]; field_simp [ha]; ring
    rw [hω_decomp, kres_add, kres_smul_const, kres_def, kres_def,
      P.kaehlerResidueOfPerfectField_smul_D (placeDegree_eq_one X P) ht X.isFunctionField,
      P.kaehlerResidueOfPerfectField_smul_D (placeDegree_eq_one X P) ht X.isFunctionField,
      P.residue_inv_uniformizer (placeDegree_eq_one X P) ht,
      P.residue_eq_zero_of_mem_integers (placeDegree_eq_one X P) ht
        (mul_mem (P.algebraMap_mem_integers a⁻¹) hg_int), mul_one, add_zero]

/-- Every 1-form of Weierstrass type is holomorphic. -/
theorem key_proposition_weierstrass {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hweier : IsWeierstrassType ω) : IsHolomorphic ω := by
  rw [isHolomorphic_iff]; intro hω P
  obtain ⟨g, h, a, b, hg0, hdisc, heq, rfl⟩ := (isWeierstrassType_iff ω).mp hweier
  have hDh : D C X.toScheme.functionField h ≠ 0 := fun h0 ↦ hω (by rw [h0, smul_zero])
  have hg2_ord : P.ord (g ^ 2) = 2 * P.ord g := by simp [P.ord_pow]
  rw [kord_smul_inv_eq hg0 hDh hω P]
  have hconst_mul {x : X.toScheme.functionField} (c : C) {m : ℤ} (hx : x ∈ P.filtration m) :
      algebraMap C X.toScheme.functionField c * x ∈ P.filtration m := by
    simpa only [zero_add] using P.mul_mem_filtration
      (P.mem_filtration_zero_iff.mpr (P.algebraMap_mem_integers c)) hx
  rcases lt_or_ge (P.ord h) 0 with hlt | hge
  · have hh0 : h ≠ 0 := fun h0 ↦ hlt.ne (by rw [h0, Place.ord_zero])
    have hord3 : P.ord (h ^ 3) = 3 * P.ord h := by simp [P.ord_pow]
    have hord_g2 : 2 * P.ord g = 3 * P.ord h := by
      rw [← hg2_ord, show g ^ 2 = h ^ 3 + (algebraMap C _ a * h + algebraMap C _ b) by
        rw [heq]; ring, ord_add_of_mem_filtration P (pow_ne_zero 3 hh0) ?_, hord3]
      rw [hord3]; exact add_mem (P.filtration_antitone (by omega)
        (hconst_mul a (P.mem_filtration_ord h)))
        (P.filtration_antitone (by omega) (P.mem_filtration_zero_iff.mpr
          (P.algebraMap_mem_integers b)))
    have := (kord_D_cases hDh P).2 hlt.ne; omega
  · have hh_int : h ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hge
    have hg_nonneg : 0 ≤ P.ord g := by
      have h2 := P.mem_integers_iff_ord_nonneg.mp (heq ▸ add_mem (add_mem (pow_mem hh_int 3)
        (mul_mem (P.algebraMap_mem_integers a) hh_int)) (P.algebraMap_mem_integers b))
      rw [hg2_ord] at h2; omega
    rcases eq_or_lt_of_le hg_nonneg with hg_zero | hg_pos
    · rw [← hg_zero, neg_zero, zero_add]; obtain ⟨c1, c2⟩ := kord_D_cases hDh P
      rcases eq_or_ne (P.ord h) 0 with h0 | hne
      · exact c1 h0
      · have := c2 hne; omega
    · obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp
        (placeDegree_eq_one X P) h hh_int
      set h₀ := h - algebraMap C X.toScheme.functionField c
      have hDh₀_eq : D C X.toScheme.functionField h₀ = D C X.toScheme.functionField h := by
        dsimp [h₀]; rw [map_sub]; exact sub_eq_self.mpr (Derivation.map_algebraMap _ c)
      have hDh₀ : D C X.toScheme.functionField h₀ ≠ 0 := hDh₀_eq.symm ▸ hDh
      have hh₀_ne : h₀ ≠ 0 := fun h0 ↦ hDh₀ (by rw [h0, map_zero])
      have hh₀_pos : 0 < P.ord h₀ := (P.valuation_lt_one_iff_ord_pos hh₀_ne).mp hc
      have hpow_filt (k : ℕ) (m : ℤ) (hm : m ≤ k * P.ord h₀) : h₀ ^ k ∈ P.filtration m :=
        (P.mem_filtration_iff_le_ord (pow_ne_zero k hh₀_ne)).mpr (by rw [P.ord_pow]; exact hm)
      have hexp_g2 : g ^ 2 = (h₀ ^ 3 + algebraMap C _ (3 * c) * h₀ ^ 2 +
          algebraMap C _ (3 * c ^ 2 + a) * h₀) + algebraMap C _ (c ^ 3 + a * c + b) := by
        rw [heq, show h = h₀ + algebraMap C _ c by dsimp [h₀]; abel]
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      have hc_root : c ^ 3 + a * c + b = 0 := by_contra fun hne ↦ by
        have hmem : algebraMap C X.toScheme.functionField (c ^ 3 + a * c + b) ∈
            P.filtration 1 := by
          rw [show algebraMap C X.toScheme.functionField (c ^ 3 + a * c + b) =
              g ^ 2 - (h₀ ^ 3 + algebraMap C _ (3 * c) * h₀ ^ 2 +
                algebraMap C _ (3 * c ^ 2 + a) * h₀) by rw [hexp_g2]; ring]
          exact sub_mem ((P.mem_filtration_iff_le_ord (pow_ne_zero 2 hg0)).mpr (by omega))
            (add_mem (add_mem (hpow_filt 3 1 (by omega))
              (hconst_mul _ (hpow_filt 2 1 (by omega))))
              (pow_one h₀ ▸ hconst_mul _ (hpow_filt 1 1 (by omega))))
        have hle := (P.mem_filtration_iff_le_ord ((map_ne_zero _).mpr hne)).mp hmem
        rw [P.ord_algebraMap] at hle; omega
      have hderiv_ne : 3 * c ^ 2 + a ≠ 0 := fun h0 ↦ hdisc <| by
        have ha' : a = -(3 * c ^ 2) := eq_neg_of_add_eq_zero_right h0
        rw [ha', show b = 2 * c ^ 3 by rw [ha'] at hc_root; linear_combination hc_root]; ring
      have hlead_ne := mul_ne_zero ((map_ne_zero (algebraMap C _)).mpr hderiv_ne) hh₀_ne
      have hord_lead : P.ord (algebraMap C _ (3 * c ^ 2 + a) * h₀) = P.ord h₀ := by
        rw [P.ord_mul ((map_ne_zero _).mpr hderiv_ne) hh₀_ne, P.ord_algebraMap, zero_add]
      have hord_g2 : 2 * P.ord g = P.ord h₀ := by
        rw [← hg2_ord, show g ^ 2 = algebraMap C _ (3 * c ^ 2 + a) * h₀ +
            (h₀ ^ 3 + algebraMap C _ (3 * c) * h₀ ^ 2) by
            rw [hexp_g2, hc_root, map_zero, add_zero]; ring,
          ord_add_of_mem_filtration P hlead_ne ?_, hord_lead]
        rw [hord_lead]
        exact add_mem (hpow_filt 3 _ (by omega)) (hconst_mul _ (hpow_filt 2 _ (by omega)))
      rw [kord_congr hDh₀_eq.symm hDh hDh₀ P, (kord_D_cases hDh₀ P).2 hh₀_pos.ne']; omega

private theorem isGeneralType_of_higherPole {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) {P : Place C X.toScheme.functionField}
    (hP : P ∈ higherPolesFinset hω) (hnot_ex : ¬ IsExactType ω) : IsGeneralType ω := by
  refine (isGeneralType_iff ω).mpr ⟨hω, hnot_ex,
    fun hexp ↦ Finset.notMem_empty P ((key_proposition_exponential hexp hω).2.1 ▸ hP),
    fun hweier ↦ ?_⟩
  have := (isHolomorphic_iff ω).mp (key_proposition_weierstrass hweier) hω P
  rw [mem_higherPolesFinset_iff] at hP; omega

/-- A nonzero 1-form with a higher pole having nonzero residue is of general type. -/
theorem isGeneralType_of_higherPole_kres_ne_zero {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hres : ∃ P ∈ higherPolesFinset hω, kres P ω ≠ 0) : IsGeneralType ω :=
  let ⟨_, hP, hk⟩ := hres
  isGeneralType_of_higherPole hω hP fun h ↦ hk ((key_proposition_exact h hω).2.2 _)

/-- A nonzero 1-form having both a higher pole and a simple pole is of general type. -/
theorem isGeneralType_of_higherPole_of_simplePole {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hhigh : (higherPolesFinset hω).Nonempty) (hsimp : (simplePolesFinset hω).Nonempty) :
    IsGeneralType ω :=
  let ⟨_, hP⟩ := hhigh; let ⟨Q, hQ⟩ := hsimp
  isGeneralType_of_higherPole hω hP fun h ↦
    Finset.notMem_empty Q ((key_proposition_exact h hω).2.1 ▸ hQ)

end KeyProposition

section GeneralTypeAndDegBound

/-- If `(X, ω)` pulls back from `(Y, η)` and `ω` is of general type, then so is `η`. -/
theorem isGeneralType_of_pullback {C : Type*} [Field C] {X Y : RegularProperCurveCat C}
    (φ : X ⟶ Y) {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω) : IsGeneralType η := by
  rcases (isGeneralType_iff ω).mp hgen with ⟨hω, h1, h2, h3⟩
  have hpb_eq := (isPullback_iff φ ω η).mp hpb
  exact (isGeneralType_iff η).mpr ⟨ne_zero_of_isPullback hpb hω,
    fun hex ↦ h1 (hpb_eq ▸ isExactType_pullback φ hex),
    fun hexp ↦ h2 (hpb_eq ▸ isExponentialType_pullback φ hexp),
    fun hweier ↦ h3 (hpb_eq ▸ isWeierstrassType_pullback φ hweier)⟩

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem exists_const_smul_eq_of_kdiv_le {X : RegularProperCurveCat C}
    {ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]} (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0)
    (hle : kdiv hω₁ ≤ kdiv hω₂) :
    ∃ c : Cˣ, ω₁ = algebraMap C X.toScheme.functionField (c : C) • ω₂ := by
  have heq : kdiv hω₁ = kdiv hω₂ :=
    (sub_eq_zero.mp ((Divisor.degree_eq_zero_iff X.isFunctionField (sub_nonneg.mpr hle)).mp
      (by rw [map_sub, degree_kdiv, degree_kdiv, sub_self]))).symm
  obtain ⟨x, hx, hsep⟩ :=
    X.isFunctionField.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  let _ := hsep; set b := kaehlerBasisOfSeparating hx
  have hω₁' : ω₁ = b.coord () ω₁ • D C _ x := by simpa [b] using (b.sum_repr ω₁).symm
  have hω₂' : ω₂ = b.coord () ω₂ • D C _ x := by simpa [b] using (b.sum_repr ω₂).symm
  have hb₁ : b.coord () ω₁ ≠ 0 := fun h0 ↦ hω₁ (by rw [hω₁', h0, zero_smul])
  have hb₂ : b.coord () ω₂ ≠ 0 := fun h0 ↦ hω₂ (by rw [hω₂', h0, zero_smul])
  set z : X.toScheme.functionFieldˣ :=
    Units.mk0 (b.coord () ω₁ / b.coord () ω₂) (div_ne_zero hb₁ hb₂)
  have hsmul : ω₁ = (z : X.toScheme.functionField) • ω₂ := by
    rw [hω₁', hω₂', smul_smul]; congr 1; dsimp [z]; exact (div_mul_cancel₀ _ hb₂).symm
  have h1 := kdiv_congr hsmul hω₁ (smul_ne_zero z.ne_zero hω₂)
  rw [kdiv_smul hω₂ z, ← heq] at h1
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff X.isFunctionField
    (isIntegrallyClosedIn_curve X) z).mp
    (add_right_cancel (by simpa only [zero_add] using h1.symm))
  exact ⟨Units.mk0 c fun h0 ↦ z.ne_zero (by rw [← hc, h0, map_zero]),
    by rw [hsmul]; congr 1; exact hc.symm⟩

omit [CharZero C] in
private theorem exists_principal_sub_of_genus_eq_zero {X : RegularProperCurveCat C}
    (hg0 : X.toScheme.genus C = 0) (A B : Place C X.toScheme.functionField) :
    ∃ z : X.toScheme.functionFieldˣ,
      Divisor.principal X.isFunctionField z = WeilDivisor.ofPoint A - WeilDivisor.ofPoint B := by
  have hgF : TauCeti.genus C X.toScheme.functionField = 0 := by
    rwa [← X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]
  obtain ⟨P₀⟩ := TauCeti.Place.nonempty X.isFunctionField
  obtain ⟨e⟩ := TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one
    X.isFunctionField hgF ⟨WeilDivisor.ofPoint P₀, by simp [placeDegree_eq_one X P₀]⟩
  let eqv := Divisor.degreeZeroClassGroupEquivOfRingEquiv (RingEquiv.refl C) e.toRingEquiv
    e.commutes X.isFunctionField (TauCeti.IsFunctionField.ratFunc C)
  have hc0 : (⟨(Place.orderSystem X.isFunctionField).divisorClass
      (WeilDivisor.ofPoint A - WeilDivisor.ofPoint B), by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass]; simp [placeDegree_eq_one X]⟩ :
      (Divisor.degreeClass X.isFunctionField).ker) = 0 :=
    eqv.injective (Subtype.ext (by
      rw [map_zero, ZeroMemClass.coe_zero, ← AddSubgroup.mem_bot,
        ← Divisor.ker_degreeClass_ratFunc_eq_bot C]
      exact (eqv _).2))
  exact (Divisor.divisorClass_eq_zero_iff X.isFunctionField).mp (congrArg Subtype.val hc0)

omit [IsAlgClosed C] [CharZero C] in
private theorem ord_of_principal_sub {X : RegularProperCurveCat C}
    {z : X.toScheme.functionFieldˣ} {A B : Place C X.toScheme.functionField}
    (hz : Divisor.principal X.isFunctionField z = WeilDivisor.ofPoint A - WeilDivisor.ofPoint B)
    (hAB : A ≠ B) :
    A.ord (z : X.toScheme.functionField) = 1 ∧ B.ord (z : X.toScheme.functionField) = -1 ∧
      ∀ R, R ≠ A → R ≠ B → R.ord (z : X.toScheme.functionField) = 0 := by
  have hR (R : Place C X.toScheme.functionField) : R.ord (z : X.toScheme.functionField) =
      (WeilDivisor.ofPoint A).coeff R - (WeilDivisor.ofPoint B).coeff R := by
    rw [← Divisor.coeff_principal X.isFunctionField z R, hz, WeilDivisor.coeff_sub]
  refine ⟨by rw [hR, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_of_ne hAB]; ring,
    by rw [hR, WeilDivisor.coeff_ofPoint_of_ne hAB.symm, WeilDivisor.coeff_ofPoint_self]; ring,
    fun R hRA hRB ↦ by
      rw [hR, WeilDivisor.coeff_ofPoint_of_ne hRA, WeilDivisor.coeff_ofPoint_of_ne hRB, sub_zero]⟩

/-- Every meromorphic 1-form of general type has at least one zero. -/
theorem zerosFinset_nonempty_of_isGeneralType {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1) : (zerosFinset hω).Nonempty := by
  classical
  by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
  have hle (P : Place C X.toScheme.functionField) : kord hω P ≤ 0 := by
    by_contra! h; exact Finset.notMem_empty P (hnone ▸ (mem_zerosFinset_iff hω P).mpr h)
  have hneg : 0 ≤ -kdiv hω := WeilDivisor.le_iff.mpr fun P ↦ by
    rw [WeilDivisor.coeff_zero, WeilDivisor.coeff_neg, coeff_kdiv]; exact neg_nonneg.mpr (hle P)
  have hg_le : X.toScheme.genus C ≤ 1 := by
    have := Divisor.degree_nonneg hneg; rw [map_neg, degree_kdiv] at this; omega
  rcases eq_or_lt_of_le hg_le with hg1 | hg0'
  · have hdiv0 : kdiv hω = 0 := neg_eq_zero.mp ((Divisor.degree_eq_zero_iff X.isFunctionField
      hneg).mp (by rw [map_neg, degree_kdiv, hg1]; norm_num))
    have hω_mem : ω ∈ omegaDivisor X 0 := (mem_omegaDivisor_iff).mpr fun h0 ↦ by
      rw [neg_zero, ← hdiv0, kdiv_congr rfl h0 hω]
    have hgF : TauCeti.genus C X.toScheme.functionField = 1 := by
      rwa [← X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]
    obtain ⟨P, W, x, y, hP, _, hcoords⟩ :=
      (isEllipticFunctionField_of_genus_eq_one X.isFunctionField
        hgF).exists_isWeierstrassCoordinates_isCharNeTwoNF X.isFunctionField
        (isIntegrallyClosedIn_curve X) two_ne_zero
    let _ : Invertible (2 : C) := invertibleOfNonzero two_ne_zero
    let _ : Invertible (3 : C) := invertibleOfNonzero three_ne_zero
    let Cnf := W.toShortNF; set W' := Cnf • W
    have hW'_short : W'.IsShortNF := W.toShortNF_spec
    have hcoords' := hcoords.variableChange Cnf
    have hW'_ell : W'.IsElliptic := hcoords'.isElliptic X.isFunctionField hP (by omega)
    set x' := algebraMap C X.toScheme.functionField ((Cnf⁻¹).u : C) ^ 2 * x +
      algebraMap C X.toScheme.functionField (Cnf⁻¹).r
    set y' := algebraMap C X.toScheme.functionField ((Cnf⁻¹).u : C) ^ 3 * y +
      algebraMap C X.toScheme.functionField (Cnf⁻¹).u ^ 2 *
        algebraMap C X.toScheme.functionField (Cnf⁻¹).s * x +
      algebraMap C X.toScheme.functionField (Cnf⁻¹).t
    have hdisc : 4 * W'.a₄ ^ 3 + 27 * W'.a₆ ^ 2 ≠ 0 := by
      have hΔ : W'.Δ ≠ 0 := W'.coe_Δ' ▸ W'.Δ'.ne_zero
      rw [WeierstrassCurve.Δ_of_isShortNF] at hΔ; exact right_ne_zero_of_mul hΔ
    have heq' : y' ^ 2 = x' ^ 3 + algebraMap C _ W'.a₄ * x' + algebraMap C _ W'.a₆ := by
      simpa [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
        W'.a₁_of_isShortNF, W'.a₂_of_isShortNF, W'.a₃_of_isShortNF] using
        ((W'.baseChange X.toScheme.functionField).toAffine.equation_iff x' y').mp
          hcoords'.equation
    let _ := hcoords'.isSeparable_adjoin_x X.isFunctionField hP
    set ω₀ : Ω[X.toScheme.functionField⁄C] := y'⁻¹ • D C _ x'
    have hω₀_ne := smul_ne_zero (inv_ne_zero hcoords'.y_ne_zero)
      (D_ne_zero_of_separating hcoords'.transcendental_x)
    have hweier₀ : IsWeierstrassType ω₀ :=
      (isWeierstrassType_iff ω₀).mpr ⟨y', x', W'.a₄, W'.a₆, hcoords'.y_ne_zero, hdisc, heq', rfl⟩
    have hω₀_mem : ω₀ ∈ omegaDivisor X 0 := (mem_omegaDivisor_iff).mpr fun h0 ↦
      WeilDivisor.le_iff.mpr fun Q ↦ by
        rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_zero, neg_zero, coeff_kdiv]
        exact (isHolomorphic_iff ω₀).mp (key_proposition_weierstrass hweier₀) h0 Q
    obtain ⟨_, _, hv⟩ := _root_.finrank_eq_one_iff'.mp
      (by rw [finrank_omegaDivisor_zero, hg1] : Module.finrank C ↥(omegaDivisor X 0) = 1)
    obtain ⟨c₀, hc₀⟩ := hv ⟨ω₀, hω₀_mem⟩; obtain ⟨c₁, hc₁⟩ := hv ⟨ω, hω_mem⟩
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
      hω₀_ne (congrArg Subtype.val (hc₀.symm.trans (by rw [h0, zero_smul])))
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦
      hω (congrArg Subtype.val (hc₁.symm.trans (by rw [h0, zero_smul])))
    have hscale : ω = algebraMap C X.toScheme.functionField (c₁ / c₀) • ω₀ := by
      simpa only [Submodule.coe_smul_of_tower, algebraMap_smul] using congrArg Subtype.val
        (show ⟨ω, hω_mem⟩ = (c₁ / c₀) • (⟨ω₀, hω₀_mem⟩ : ↥(omegaDivisor X 0)) by
          rw [← hc₀, smul_smul, div_mul_cancel₀ _ hc₀_ne, hc₁])
    exact (isGeneralType_iff ω).mp hgen |>.2.2.2 (hscale ▸
      (isWeierstrassType_smul_const (Units.mk0 (c₁ / c₀) (div_ne_zero hc₁_ne hc₀_ne)) ω₀).mpr
        hweier₀)
  · have hg0 : X.toScheme.genus C = 0 := by omega
    have hneg_sum : ∑ P ∈ (kdiv hω).support, (-kord hω P) = 2 := by
      have hdeg := degree_kdiv hω; rw [Divisor.degree_eq_sum_support, hg0] at hdeg
      have hsum : ∑ P ∈ (kdiv hω).support, kord hω P = -2 := by
        simpa [placeDegree_eq_one X, show ∀ P, (kdiv hω) P = kord hω P from coeff_kdiv hω] using
          hdeg
      rw [Finset.sum_neg_distrib, hsum]; norm_num
    have hpos_term : ∀ P ∈ (kdiv hω).support, 1 ≤ -kord hω P := fun P hP ↦ by
      rw [WeilDivisor.mem_support_iff, coeff_kdiv] at hP; have := hle P; omega
    have hcard_le : (kdiv hω).support.card ≤ 2 := by
      have := Finset.sum_le_sum hpos_term
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hneg_sum] at this; omega
    have hcard_pos : 0 < (kdiv hω).support.card := by_contra fun h0 ↦ by
      rw [Finset.card_eq_zero.mp (by omega : (kdiv hω).support.card = 0), Finset.sum_empty]
        at hneg_sum; omega
    have hnot_supp {R} (hR : R ∉ (kdiv hω).support) : kord hω R = 0 := by_contra fun h0 ↦
      hR (WeilDivisor.mem_support_iff.mpr (by rwa [coeff_kdiv]))
    rcases (by omega : (kdiv hω).support.card = 1 ∨ (kdiv hω).support.card = 2) with h1 | h2
    · obtain ⟨P, hsupp⟩ := Finset.card_eq_one.mp h1
      have hordP : kord hω P = -2 := by rw [hsupp, Finset.sum_singleton] at hneg_sum; omega
      have := TauCeti.Place.infinite X.isFunctionField; obtain ⟨Q, hQP⟩ := exists_ne P
      obtain ⟨z, hz⟩ := exists_principal_sub_of_genus_eq_zero hg0 Q P
      obtain ⟨hQz, hPz, hRz⟩ := ord_of_principal_sub hz hQP
      have hDz := D_ne_zero_of_exists_ord_ne_zero (by omega : P.ord (z : _) ≠ 0)
      obtain ⟨c, hc⟩ := exists_const_smul_eq_of_kdiv_le hω hDz <|
        WeilDivisor.le_iff.mpr fun R ↦ by
          rw [coeff_kdiv, coeff_kdiv]
          rcases eq_or_ne R P with rfl | hRP
          · rw [hordP, (kord_D_cases hDz R).2 (by omega), hPz]; norm_num
          · rw [hnot_supp (by simp [hsupp, hRP])]; rcases eq_or_ne R Q with rfl | hRQ
            · rw [(kord_D_cases hDz R).2 (by omega), hQz]; norm_num
            · exact (kord_D_cases hDz R).1 (hRz R hRQ hRP)
      exact (isGeneralType_iff ω).mp hgen |>.2.1
        (hc ▸ (isExactType_smul_const c _).mpr ((isExactType_iff _).mpr ⟨_, rfl⟩))
    · obtain ⟨P₁, P₂, hP₁₂, hsupp⟩ := Finset.card_eq_two.mp h2
      have hsum2 : (-kord hω P₁) + (-kord hω P₂) = 2 := by
        rwa [hsupp, Finset.sum_pair hP₁₂] at hneg_sum
      have := hpos_term P₁ (hsupp ▸ Finset.mem_insert_self P₁ _)
      have := hpos_term P₂ (hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self P₂))
      obtain ⟨z, hz⟩ := exists_principal_sub_of_genus_eq_zero hg0 P₁ P₂
      obtain ⟨hP₁z, hP₂z, hRz⟩ := ord_of_principal_sub hz hP₁₂
      have hDz := D_ne_zero_of_exists_ord_ne_zero (by omega : P₁.ord (z : _) ≠ 0)
      set ω₀ : Ω[X.toScheme.functionField⁄C] :=
        (z : X.toScheme.functionField)⁻¹ • D C X.toScheme.functionField (z : _)
      have hω₀_ne : ω₀ ≠ 0 := smul_ne_zero (inv_ne_zero z.ne_zero) hDz
      obtain ⟨c, hc⟩ := exists_const_smul_eq_of_kdiv_le hω hω₀_ne <|
        WeilDivisor.le_iff.mpr fun R ↦ by
          rw [coeff_kdiv, coeff_kdiv, kord_smul_inv_eq z.ne_zero hDz hω₀_ne R]
          by_cases hR₁ : R = P₁
          · subst hR₁; rw [(kord_D_cases hDz R).2 (by omega), hP₁z]; omega
          · by_cases hR₂ : R = P₂
            · subst hR₂; rw [(kord_D_cases hDz R).2 (by omega), hP₂z]; omega
            · rw [hnot_supp (by simp [hsupp, hR₁, hR₂]), hRz R hR₁ hR₂, neg_zero, zero_add]
              exact (kord_D_cases hDz R).1 (hRz R hR₁ hR₂)
      exact (isGeneralType_iff ω).mp hgen |>.2.2.1 (hc ▸ (isExponentialType_smul_const c ω₀).mpr
        ((isExponentialType_iff ω₀).mpr ⟨(z : _), 1, z.ne_zero, one_ne_zero, by simp [ω₀]⟩))

/-- Pullback degree upper bound: for a general-type pullback `(X, ω) →^φ (Y, η)`,
`2 deg(φ) ≤ ∑_{P ∈ zeros(ω)} (ord_P(ω) + 1)`. -/
theorem degree_le_of_isGeneralType {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1) :
    2 * (φ.degree : ℤ) ≤
      (∑ P ∈ zerosFinset hω, kord hω P) + ((zerosFinset hω).card : ℤ) := by
  have hgen_η := isGeneralType_of_pullback φ hpb hgen
  have hη : η ≠ 0 := (isGeneralType_iff η).mp hgen_η |>.1
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType hgen_η hη
  have hsum1 : 2 * (φ.degree : ℤ) ≤ ∑ P ∈ fiberPlaces φ Q, (kord hω P + 1) := by
    rw [← sum_ramificationIndex_fiberPlaces_eq_degree φ Q, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun P hP ↦ ?_
    have hord := ord_pullbackDifferential_add_one φ hpb hη hω P
    rw [(mem_fiberPlaces_iff φ Q P).mp hP] at hord; rw [mem_zerosFinset_iff] at hQ
    have : (0 : ℤ) ≤ ramificationIndex φ P := Int.natCast_nonneg _; nlinarith
  calc 2 * (φ.degree : ℤ) ≤ ∑ P ∈ fiberPlaces φ Q, (kord hω P + 1) := hsum1
    _ ≤ ∑ P ∈ zerosFinset hω, (kord hω P + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun P hP ↦ fiberPlaces_subset_zerosFinset hpb hη hω hQ P hP)
          fun P hP _ ↦ by rw [mem_zerosFinset_iff] at hP; omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Rational-field variant of `degree_le_of_isGeneralType`. -/
theorem degree_le_of_isGeneralType_rat {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hpb : IsPullback φ ω η) (hgen : IsGeneralType ω)
    (hω : ω ≠ 0 := (isGeneralType_iff ω).mp hgen |>.1) :
    (φ.degree : ℚ) ≤
      ((∑ P ∈ zerosFinset hω, kord hω P : ℤ) + ((zerosFinset hω).card : ℤ) : ℚ) / 2 := by
  have : (2 : ℚ) * (φ.degree : ℚ) ≤
      ((∑ P ∈ zerosFinset hω, kord hω P : ℤ) + ((zerosFinset hω).card : ℤ) : ℚ) := by
    exact_mod_cast degree_le_of_isGeneralType φ hpb hgen hω
  linarith

end GeneralTypeAndDegBound

section RiemannHurwitzCriteria

/-- Fiberwise ramification sum identity: `∑_{P ∈ φ⁻¹(Q)} (e_P - 1) = deg(φ) - #φ⁻¹(Q)`. -/
theorem sum_ramificationIndex_sub_one_fiberPlaces {C : Type*} [Field C] [IsAlgClosed C]
    {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) (Q : Place C Y.toScheme.functionField) :
    ∑ P ∈ fiberPlaces φ Q, ((ramificationIndex φ P : ℤ) - 1) =
      (φ.degree : ℤ) - ((fiberPlaces φ Q).card : ℤ) := by
  rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_ramificationIndex_fiberPlaces_eq_degree,
    Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem exists_ne_in_fiberPlaces {C : Type*} [Field C] [IsAlgClosed C]
    {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) (hdeg : 2 ≤ φ.degree)
    {P₀ : Place C X.toScheme.functionField} (he₀ : ramificationIndex φ P₀ = 1) :
    ∃ P₁ ∈ fiberPlaces φ (restrictPlace φ P₀), P₁ ≠ P₀ := by
  by_contra!
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (fun P hP ↦ Finset.mem_singleton.mpr (this P hP))
    fun P _ _ ↦ Nat.zero_le (ramificationIndex φ P)
  rw [Finset.sum_singleton, he₀, sum_ramificationIndex_fiberPlaces_eq_degree φ _] at hle; omega

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- Tame Riemann–Hurwitz bound: `∑_{P ∈ S} (e_P - 1) ≤ 2 g(X) - 2 - deg(φ) (2 g(Y) - 2)`. -/
theorem sum_ramificationIndex_sub_one_le_riemann_hurwitz {X Y : RegularProperCurveCat C}
    (φ : X ⟶ Y) (S : Finset (Place C X.toScheme.functionField)) :
    ∑ P ∈ S, ((ramificationIndex φ P : ℤ) - 1) ≤
      2 * (X.toScheme.genus C : ℤ) - 2 -
        (φ.degree : ℤ) * (2 * (Y.toScheme.genus C : ℤ) - 2) := by
  classical
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have hf : φ.IsSeparable := RegularProperCurveCat.Hom.IsSeparable.of_charZero φ
  have _ := hf.algebra_isSeparable
  have hrh := (φ.two_mul_genus_sub_two_eq_tameRamificationDivisor_iff
    (isIntegrallyClosedIn_curve X) (isIntegrallyClosedIn_curve Y) hf).mpr
    (fun P ↦ TauCeti.Place.isTame_of_charZero C Y.toScheme.functionField P)
  rw [φ.relativeDegree_tameRamificationDivisor hf] at hrh
  set D := Divisor.tameDifferent C X.toScheme.functionField Y.isFunctionField
  have hD_nonneg := Divisor.tameDifferent_nonneg C X.toScheme.functionField Y.isFunctionField
  have hdeg_eq : Divisor.degree D = ∑ P ∈ D.support, D.coeff P :=
    (Divisor.degree_eq_sum_support D).trans <| Finset.sum_congr rfl fun P _ ↦ by
      rw [placeDegree_eq_one X P, Nat.cast_one, mul_one]; rfl
  have hS_le : ∑ P ∈ S, D.coeff P ≤ ∑ P ∈ D.support, D.coeff P :=
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      fun P _ _ ↦ WeilDivisor.coeff_le_coeff hD_nonneg P).trans_eq
      (Finset.sum_subset Finset.subset_union_right fun P _ hP ↦
        by_contra fun h0 ↦ hP (WeilDivisor.mem_support_iff.mpr h0)).symm
  have hS_eq : ∑ P ∈ S, ((ramificationIndex φ P : ℤ) - 1) = ∑ P ∈ S, D.coeff P :=
    Finset.sum_congr rfl fun P _ ↦ by rw [ramificationIndex_def, Divisor.coeff_tameDifferent]
  omega

/-- Ramification index bound when `g(Y) ≥ 1`: `e_P ≤ 2 g(X) - 1` at every place `P`. -/
theorem ramificationIndex_le_two_mul_genus_sub_one {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (hgY : 1 ≤ Y.toScheme.genus C) (P : Place C X.toScheme.functionField) :
    ramificationIndex φ P ≤ 2 * X.toScheme.genus C - 1 := by
  have := hgY.trans (φ.genus_le_genus (isIntegrallyClosedIn_curve X)
    (isIntegrallyClosedIn_curve Y) (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ))
  have hrh := sum_ramificationIndex_sub_one_le_riemann_hurwitz φ {P}
  rw [Finset.sum_singleton] at hrh
  have : 0 ≤ (φ.degree : ℤ) * (2 * (Y.toScheme.genus C : ℤ) - 2) :=
    mul_nonneg (Int.natCast_nonneg _) (by omega)
  omega

private theorem ramificationIndex_eq_one_of_hurwitz_two_fibers
    {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) {P : Place C X.toScheme.functionField}
    {N m : ℕ} (S₁ S₂ : Finset (Place C X.toScheme.functionField)) (hm : m ∈ hurwitzSet N)
    (hdvd : ramificationIndex φ P ∣ m) (hbd_pos : 2 * X.toScheme.genus C - 1 ≤ N)
    (hbd_zero : Y.toScheme.genus C = 0 →
      ∃ Q₁ Q₂ : Place C Y.toScheme.functionField,
        Q₁ ≠ Q₂ ∧ P ∉ fiberPlaces φ Q₁ ∧ P ∉ fiberPlaces φ Q₂ ∧
          fiberPlaces φ Q₁ ⊆ S₁ ∧ fiberPlaces φ Q₂ ⊆ S₂ ∧
          2 * X.toScheme.genus C + S₁.card + S₂.card - 1 ≤ N) :
    ramificationIndex φ P = 1 := by
  classical
  refine eq_one_of_mem_hurwitzSet_of_dvd_of_le hm hdvd ?_
  by_cases hgY : 1 ≤ Y.toScheme.genus C
  · exact (ramificationIndex_le_two_mul_genus_sub_one φ hgY P).trans hbd_pos
  · obtain ⟨Q₁, Q₂, hQ₁₂, hP₁, hP₂, hsub₁, hsub₂, hN⟩ := hbd_zero (by omega)
    have hc₁ := Finset.card_le_card hsub₁; have hc₂ := Finset.card_le_card hsub₂
    have hdisj : Disjoint (fiberPlaces φ Q₁) (fiberPlaces φ Q₂) :=
      Finset.disjoint_left.mpr fun U hU1 hU2 ↦ hQ₁₂
        (((mem_fiberPlaces_iff φ Q₁ U).mp hU1).symm.trans ((mem_fiberPlaces_iff φ Q₂ U).mp hU2))
    have hrh := sum_ramificationIndex_sub_one_le_riemann_hurwitz φ
      (insert P (fiberPlaces φ Q₁ ∪ fiberPlaces φ Q₂))
    rw [show Y.toScheme.genus C = 0 by omega,
      Finset.sum_insert (Finset.notMem_union.mpr ⟨hP₁, hP₂⟩), Finset.sum_union hdisj,
      sum_ramificationIndex_sub_one_fiberPlaces, sum_ramificationIndex_sub_one_fiberPlaces] at hrh
    have := ramificationIndex_pos φ P; omega

private theorem exists_ne_of_two_le_card {α : Type*} {s : Finset α} (hs : 2 ≤ s.card) (a : α) :
    ∃ b ∈ s, b ≠ a := by
  classical
  by_contra!; have := (Finset.card_le_card fun b hb ↦ Finset.mem_singleton.mpr (this b hb)).trans
    (Finset.card_singleton a).le; omega

private theorem disj_ord {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) {P : Place C X.toScheme.functionField} :
    (P ∈ zerosFinset hω → P ∉ simplePolesFinset hω ∧ P ∉ higherPolesFinset hω) ∧
      (P ∈ simplePolesFinset hω → P ∉ higherPolesFinset hω) := by
  simp only [mem_zerosFinset_iff, mem_simplePolesFinset_iff, mem_higherPolesFinset_iff]; omega

omit [IsAlgClosed C] [CharZero C] in
private theorem isNew_and_general_of_not_pullback {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (hgen : IsGeneralType ω)
    (hnot : ∀ {Y : RegularProperCurveCat C} (φ : X ⟶ Y) (η : Ω[Y.toScheme.functionField⁄C]),
      2 ≤ φ.degree → η ≠ 0 → IsPullback φ ω η → False) : IsNew ω ∧ IsGeneralType ω :=
  ⟨(isNew_iff ω).mpr ⟨hω, fun hold ↦ by
    rcases (isOld_iff ω).mp hold with ⟨_, φ, η, hd, hη, hpb⟩
    exact hnot φ η hd hη ((isPullback_iff φ ω η).mpr hpb)⟩, hgen⟩

private theorem false_of_higherPole_unramified {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hdeg : 2 ≤ φ.degree) (hpb : IsPullback φ ω η) (hη : η ≠ 0) (hω : ω ≠ 0)
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀)
    (heS : ∀ S ∈ higherPolesFinset hω,
      ramificationIndex φ S ∣ (-kord hω S - 1).natAbs → ramificationIndex φ S = 1) : False := by
  obtain ⟨S₀, hS₀, hunique⟩ := hdist
  have hdvd (S) : ramificationIndex φ S ∣ (-kord hω S - 1).natAbs := by
    rw [show (-kord hω S - 1).natAbs = (kord hω S + 1).natAbs by rw [← Int.natAbs_neg]; ring_nf]
    exact ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω S
  obtain ⟨S₁, hS₁_fib, hne⟩ := exists_ne_in_fiberPlaces φ hdeg (heS S₀ hS₀ (hdvd S₀))
  have hS₁_high :=
    (obv_higher_pole hpb hη hω).2.2 _ ((obv_higher_pole hpb hη hω).2.1 S₀ hS₀) S₁ hS₁_fib
  exact hunique S₁ hS₁_high hne (obv_fiber_kord_eq hpb hη hω hS₁_fib
    ((mem_fiberPlaces_iff φ _ S₀).mpr rfl) (heS S₁ hS₁_high (hdvd S₁)) (heS S₀ hS₀ (hdvd S₀)))

private theorem false_of_simplePole_and_second_fiber {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {ω : Ω[X.toScheme.functionField⁄C]} {η : Ω[Y.toScheme.functionField⁄C]}
    (hdeg : 2 ≤ φ.degree) (hpb : IsPullback φ ω η) (hη : η ≠ 0) (hω : ω ≠ 0)
    (hn : 0 < (simplePolesFinset hω).card) {N : ℕ}
    (S₂ : Finset (Place C X.toScheme.functionField))
    (hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈ hurwitzSet N)
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀)
    (hbd_pos : 2 * X.toScheme.genus C - 1 ≤ N)
    (hbd_zero : Y.toScheme.genus C = 0 → ∀ S ∈ higherPolesFinset hω,
      ∃ Q₂ : Place C Y.toScheme.functionField,
        Q₂ ∉ simplePolesFinset hη ∧ S ∉ fiberPlaces φ Q₂ ∧ fiberPlaces φ Q₂ ⊆ S₂ ∧
          2 * X.toScheme.genus C + (simplePolesFinset hω).card + S₂.card - 1 ≤ N) : False := by
  obtain ⟨R, hR⟩ := Finset.card_pos.mp hn; have hQR := (obv_simple_pole hpb hη hω).1 R hR
  have hsub₁ : fiberPlaces φ (restrictPlace φ R) ⊆ simplePolesFinset hω :=
    fun _ ↦ (obv_simple_pole hpb hη hω).2 _ hQR _
  refine false_of_higherPole_unramified φ hdeg hpb hη hω hdist fun S hS hdvd ↦
    ramificationIndex_eq_one_of_hurwitz_two_fibers φ
      (simplePolesFinset hω) S₂ (hhur S hS) hdvd hbd_pos fun hg0 ↦ ?_
  obtain ⟨Q₂, hQ₂_not, hS_not, hsub₂, hN⟩ := hbd_zero hg0 S hS
  exact ⟨restrictPlace φ R, Q₂, fun h ↦ hQ₂_not (h ▸ hQR),
    fun hm ↦ (disj_ord hω).2 (hsub₁ hm) hS, hS_not, hsub₁, hsub₂, hN⟩

/-- Criterion for `IsNew` and `IsGeneralType` with at least one simple pole. -/
theorem isNew_and_isGeneralType_of_simplePoles_nonempty {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hr : 0 < (zerosFinset hω).card) (hn : 0 < (simplePolesFinset hω).card)
    (hm : 2 ≤ (higherPolesFinset hω).card)
    (hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈
      hurwitzSet
        (2 * X.toScheme.genus C + (zerosFinset hω).card + (simplePolesFinset hω).card - 1))
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀) :
    IsNew ω ∧ IsGeneralType ω := by
  have hgen := isGeneralType_of_higherPole_of_simplePole hω
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp hn)
  refine isNew_and_general_of_not_pullback hω hgen fun {Y} φ η hdeg hη hpb ↦ ?_
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb hgen) hη
  have hsubQ : fiberPlaces φ Q ⊆ zerosFinset hω :=
    fun _ ↦ fiberPlaces_subset_zerosFinset hpb hη hω hQ _
  exact false_of_simplePole_and_second_fiber φ hdeg hpb hη hω hn (zerosFinset hω) hhur hdist
    (by omega) fun _ S hS ↦ ⟨Q, ((disj_ord hη).1 hQ).1,
      fun hm ↦ ((disj_ord hω).1 (hsubQ hm)).2 hS, hsubQ, by omega⟩

private theorem not_isExactType_of_zero_ge_sum {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hzero : ∃ P₀ ∈ zerosFinset hω,
      (∑ S ∈ higherPolesFinset hω, ((-kord hω S : ℤ) - 1)) ≤ kord hω P₀) :
    ¬ IsExactType ω := fun hex ↦ by
  classical
  obtain ⟨f, hf_eq⟩ := (isExactType_iff ω).mp hex; obtain ⟨P₀, hP₀, hP₀_le⟩ := hzero
  have hDh : D C X.toScheme.functionField f ≠ 0 := hf_eq ▸ hω
  have hmem_int : f ∈ P₀.integers := by_contra fun hnot ↦ by
    have hlt := Int.lt_of_not_ge (P₀.mem_integers_iff_ord_nonneg.not.mp hnot)
    have := kord_congr hf_eq hω hDh P₀; have := (kord_D_cases hDh P₀).2 hlt.ne
    rw [mem_zerosFinset_iff] at hP₀; omega
  obtain ⟨c, hc⟩ := (P₀.degree_eq_one_iff_forall_exists_valuation_sub_lt_one).mp
    (placeDegree_eq_one X P₀) f hmem_int
  set f₀ := f - algebraMap C X.toScheme.functionField c
  have hDf₀_eq : ω = D C X.toScheme.functionField f₀ := by
    dsimp [f₀]; rw [hf_eq, map_sub]; exact (sub_eq_self.mpr (Derivation.map_algebraMap _ c)).symm
  have hDf₀ : D C X.toScheme.functionField f₀ ≠ 0 := hDf₀_eq ▸ hω
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hDf₀ (by rw [h0, map_zero])
  have hf₀_pos : 0 < P₀.ord f₀ := (P₀.valuation_lt_one_iff_ord_pos hf₀_ne).mp hc
  set u : X.toScheme.functionFieldˣ := Units.mk0 f₀ hf₀_ne
  have hsupp : (Divisor.poles X.isFunctionField u).support = higherPolesFinset hω := by
    ext S; rw [Divisor.mem_support_poles_iff, mem_higherPolesFinset_iff,
      kord_congr hDf₀_eq hω hDf₀ S]; simp only [u, Units.val_mk0]
    refine ⟨fun h ↦ by rw [(kord_D_cases hDf₀ S).2 h.ne]; omega, fun h ↦ ?_⟩
    by_contra! hge; obtain ⟨c1, c2⟩ := kord_D_cases hDf₀ S
    rcases eq_or_lt_of_le hge with h0 | hgt <;> [have := c1 h0.symm; have := c2 hgt.ne'] <;> omega
  have hdeg_poles : Divisor.degree (Divisor.poles X.isFunctionField u) =
      ∑ S ∈ higherPolesFinset hω, ((-kord hω S : ℤ) - 1) := by
    rw [Divisor.degree_eq_sum_support, hsupp]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hlt : S.ord f₀ < 0 := by
      have hu := (Divisor.mem_support_poles_iff X.isFunctionField).mp (hsupp.symm ▸ hS)
      simpa only [u, Units.val_mk0] using hu
    have h1 : (Divisor.poles X.isFunctionField u).coeff S = -S.ord f₀ := by
      rw [Divisor.coeff_poles]; simp only [u, Units.val_mk0]; exact sup_of_le_left (by omega)
    have h2 : kord hω S = S.ord f₀ - 1 := by
      rw [kord_congr hDf₀_eq hω hDf₀ S, (kord_D_cases hDf₀ S).2 hlt.ne]
    rw [placeDegree_eq_one X S, Nat.cast_one, mul_one]
    change (Divisor.poles X.isFunctionField u).coeff S = (-kord hω S : ℤ) - 1; omega
  have h1 := Divisor.degree_le_of_le (D := P₀.ord f₀ • WeilDivisor.ofPoint P₀)
    (E := Divisor.zeros X.isFunctionField u) <| WeilDivisor.le_iff.mpr fun R ↦ by
      rw [WeilDivisor.coeff_zsmul, Divisor.coeff_zeros]; dsimp [u]
      by_cases hR : R = P₀ <;> simp [hR]
  rw [Divisor.degree_zeros_eq_degree_poles, map_zsmul, Divisor.degree_ofPoint,
    placeDegree_eq_one X P₀, Nat.cast_one, smul_eq_mul, mul_one] at h1
  have := (kord_congr hDf₀_eq hω hDf₀ P₀).trans ((kord_D_cases hDf₀ P₀).2 hf₀_pos.ne'); omega

/-- Criterion for `IsNew` and `IsGeneralType` with no simple poles. -/
theorem isNew_and_isGeneralType_of_no_simplePoles {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hr : 0 < (zerosFinset hω).card) (hn : simplePolesFinset hω = ∅)
    (hm : 2 ≤ (higherPolesFinset hω).card)
    (hhur : ∀ S ∈ higherPolesFinset hω, Nat.Prime (-kord hω S - 1).natAbs ∧
      (-kord hω S - 1).natAbs ∈
        hurwitzSet (2 * X.toScheme.genus C + (zerosFinset hω).card + (higherPolesFinset hω).card))
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀)
    (hzero : ∃ P₀ ∈ zerosFinset hω,
      (∑ S ∈ higherPolesFinset hω, ((-kord hω S : ℤ) - 1)) ≤ kord hω P₀) :
    IsNew ω ∧ IsGeneralType ω := by
  classical
  obtain ⟨S_any, hS_any⟩ := Finset.card_pos.mp (by omega : 0 < (higherPolesFinset hω).card)
  have hgen := isGeneralType_of_higherPole hω hS_any (not_isExactType_of_zero_ge_sum hω hzero)
  refine isNew_and_general_of_not_pullback hω hgen fun {Y} φ η hdeg hη hpb ↦ ?_
  obtain ⟨Q, hQ⟩ := zerosFinset_nonempty_of_isGeneralType
    (isGeneralType_of_pullback φ hpb hgen) hη
  have hsubQ : fiberPlaces φ Q ⊆ zerosFinset hω :=
    fun _ ↦ fiberPlaces_subset_zerosFinset hpb hη hω hQ _
  refine false_of_higherPole_unramified φ hdeg hpb hη hω hdist fun S hS hdvd ↦ ?_
  have hQS_ne := (obv_higher_pole hpb hη hω).2.1 S hS
  by_cases htwo : 1 ≤ Y.toScheme.genus C ∨ 2 ≤ (higherPolesFinset hη).card
  · refine ramificationIndex_eq_one_of_hurwitz_two_fibers φ
      (zerosFinset hω) (higherPolesFinset hω) (hhur S hS).2 hdvd (by omega) fun _ ↦ ?_
    obtain ⟨Q₂, hQ₂, hQ₂_ne⟩ :=
      exists_ne_of_two_le_card (htwo.resolve_left (by omega)) (restrictPlace φ S)
    exact ⟨Q, Q₂, fun h ↦ ((disj_ord hη).1 hQ).2 (h ▸ hQ₂),
      fun hm ↦ ((disj_ord hω).1 (hsubQ hm)).2 hS,
      fun hm ↦ hQ₂_ne ((mem_fiberPlaces_iff φ Q₂ S).mp hm).symm, hsubQ,
      fun _ ↦ (obv_higher_pole hpb hη hω).2.2 Q₂ hQ₂ _, by omega⟩
  · have hgY0 : Y.toScheme.genus C = 0 := by omega
    obtain ⟨Q₂, hQ₂_eq⟩ := Finset.card_eq_one.mp
      (Nat.le_antisymm (by omega) (Finset.card_pos.mpr ⟨_, hQS_ne⟩))
    have hQ₂_mem : Q₂ ∈ higherPolesFinset hη := hQ₂_eq ▸ Finset.mem_singleton_self Q₂
    have hSQ₂ : restrictPlace φ S = Q₂ := Finset.mem_singleton.mp (hQ₂_eq ▸ hQS_ne)
    have hQQ₂ : Q ≠ Q₂ := fun h ↦ ((disj_ord hη).1 hQ).2 (h ▸ hQ₂_mem)
    have hdegB := Divisor.degree_le_of_le
      (D := kord hη Q₂ • WeilDivisor.ofPoint Q₂ + kord hη Q • WeilDivisor.ofPoint Q)
      (E := kdiv hη) <| WeilDivisor.le_iff.mpr fun P ↦ by
        rw [WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul, coeff_kdiv]
        by_cases hPQ₂ : P = Q₂
        · subst hPQ₂; simp [WeilDivisor.coeff_ofPoint_of_ne hQQ₂.symm]
        · by_cases hPQ : P = Q
          · subst hPQ; simp [WeilDivisor.coeff_ofPoint_of_ne hQQ₂]
          · simp only [WeilDivisor.coeff_ofPoint_of_ne hPQ₂, WeilDivisor.coeff_ofPoint_of_ne hPQ,
              mul_zero, add_zero]; by_contra! hlt
            rcases (by omega : kord hη P = -1 ∨ kord hη P ≤ -2) with h1 | h2
            · obtain ⟨U, hU⟩ := fiberPlaces_nonempty φ P
              exact Finset.notMem_empty U (hn ▸ (obv_simple_pole hpb hη hω).2 P
                ((mem_simplePolesFinset_iff hη P).mpr h1) U hU)
            · exact hPQ₂ (Finset.mem_singleton.mp
                (hQ₂_eq ▸ (mem_higherPolesFinset_iff hη P).mpr h2))
    rw [map_add, map_zsmul, map_zsmul, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      placeDegree_eq_one Y Q₂, placeDegree_eq_one Y Q, degree_kdiv, hgY0] at hdegB
    rw [mem_zerosFinset_iff] at hQ
    have hQ₂_le3 : kord hη Q₂ ≤ -3 := by
      simp only [Nat.cast_one, smul_eq_mul, mul_one] at hdegB; omega
    have hord := ord_pullbackDifferential_add_one φ hpb hη hω S; rw [hSQ₂] at hord
    have hprime := (hhur S hS).1
    rw [show (-kord hω S - 1 : ℤ) = (ramificationIndex φ S : ℤ) * (-kord hη Q₂ - 1) by linarith,
      Int.natAbs_mul, Int.natAbs_natCast] at hprime
    rcases (Nat.dvd_prime hprime).mp ⟨(-kord hη Q₂ - 1).natAbs, rfl⟩ with h1 | heq
    · exact h1
    · have : 2 ≤ (-kord hη Q₂ - 1).natAbs := by omega
      have := ramificationIndex_pos φ S; nlinarith

/-- Sharp repaired Remark `(i)^*`: criterion for `IsNew` and `IsGeneralType` using Hurwitz
threshold `2 g_X + n + m - 1` and a unique zero order in `zerosFinset`. -/
theorem isNew_and_isGeneralType_of_zeros_hurwitz {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hr : 0 < (zerosFinset hω).card) (hn : 0 < (simplePolesFinset hω).card)
    (hm : 2 ≤ (higherPolesFinset hω).card)
    (hhur : ∀ P ∈ zerosFinset hω, (kord hω P + 1).natAbs ∈
      hurwitzSet (2 * X.toScheme.genus C + (simplePolesFinset hω).card +
        (higherPolesFinset hω).card - 1))
    (hdist : ∃ P₀ ∈ zerosFinset hω,
      ∀ P ∈ zerosFinset hω, P ≠ P₀ → kord hω P ≠ kord hω P₀) :
    IsNew ω ∧ IsGeneralType ω := by
  classical
  have _ := hr; have hhigh_ne := Finset.card_pos.mp (by omega : 0 < (higherPolesFinset hω).card)
  have hsimp_ne := Finset.card_pos.mp hn
  have hgen := isGeneralType_of_higherPole_of_simplePole hω hhigh_ne hsimp_ne
  refine isNew_and_general_of_not_pullback hω hgen fun {Y} φ η hdeg hη hpb ↦ ?_
  obtain ⟨R, hR⟩ := hsimp_ne; obtain ⟨S, hS⟩ := hhigh_ne
  have hQR := (obv_simple_pole hpb hη hω).1 R hR
  have hQS := (obv_higher_pole hpb hη hω).2.1 S hS
  have hsub₁ : fiberPlaces φ (restrictPlace φ R) ⊆ simplePolesFinset hω :=
    fun _ ↦ (obv_simple_pole hpb hη hω).2 _ hQR _
  have hsub₂ : fiberPlaces φ (restrictPlace φ S) ⊆ higherPolesFinset hω :=
    fun _ ↦ (obv_higher_pole hpb hη hω).2.2 _ hQS _
  have heP (P) (hP : P ∈ zerosFinset hω) : ramificationIndex φ P = 1 :=
    ramificationIndex_eq_one_of_hurwitz_two_fibers φ (simplePolesFinset hω) (higherPolesFinset hω)
      (hhur P hP) (ramificationIndex_dvd_kord_add_one_natAbs hpb hη hω P) (by omega) fun _ ↦
      ⟨restrictPlace φ R, restrictPlace φ S, fun h ↦ (disj_ord hη).2 hQR (h ▸ hQS),
        fun hm ↦ ((disj_ord hω).1 hP).1 (hsub₁ hm),
        fun hm ↦ ((disj_ord hω).1 hP).2 (hsub₂ hm), hsub₁, hsub₂, le_rfl⟩
  obtain ⟨P₀, hP₀, hunique⟩ := hdist
  have hQ₀_zero : restrictPlace φ P₀ ∈ zerosFinset hη := by_contra fun hnot ↦ by
    have heq := (restrictPlace_notMem_zerosFinset_iff hpb hη hω hP₀).mp hnot
    rw [heP P₀ hP₀, Nat.cast_one] at heq; rw [mem_zerosFinset_iff] at hP₀; omega
  obtain ⟨P₁, hP₁_fib, hne⟩ := exists_ne_in_fiberPlaces φ hdeg (heP P₀ hP₀)
  have hP₁_zero := fiberPlaces_subset_zerosFinset hpb hη hω hQ₀_zero P₁ hP₁_fib
  exact hunique P₁ hP₁_zero hne (obv_fiber_kord_eq hpb hη hω hP₁_fib
    ((mem_fiberPlaces_iff φ _ P₀).mpr rfl) (heP P₁ hP₁_zero) (heP P₀ hP₀))

/-- Residue linear-independence criterion for `IsNew` and `IsGeneralType`. -/
theorem isNew_and_isGeneralType_dim_count {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hn : 0 < (simplePolesFinset hω).card) (hm : 2 ≤ (higherPolesFinset hω).card)
    (hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈
      hurwitzSet (2 * X.toScheme.genus C + (simplePolesFinset hω).card +
        (higherPolesFinset hω).card + 1))
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀)
    (hres : ∃ S₁ ∈ higherPolesFinset hω, ∃ S₂ ∈ higherPolesFinset hω,
      LinearIndependent ℚ ![kres S₁ ω, kres S₂ ω]) :
    IsNew ω ∧ IsGeneralType ω := by
  have hhigh_ne := Finset.card_pos.mp (by omega : 0 < (higherPolesFinset hω).card)
  have hgen := isGeneralType_of_higherPole_of_simplePole hω hhigh_ne (Finset.card_pos.mp hn)
  refine isNew_and_general_of_not_pullback hω hgen fun {Y} φ η hdeg hη hpb ↦ ?_
  obtain ⟨S₁, hS₁, S₂, hS₂, hlin⟩ := hres
  have htwo_high : 2 ≤ (higherPolesFinset hη).card := by
    by_contra hlt; obtain ⟨S, hS⟩ := hhigh_ne
    have := Finset.card_pos.mpr ⟨_, (obv_higher_pole hpb hη hω).2.1 S hS⟩
    obtain ⟨Q, hQ_eq⟩ := Finset.card_eq_one.mp (by omega : (higherPolesFinset hη).card = 1)
    have hS₁_Q := Finset.mem_singleton.mp (hQ_eq ▸ (obv_higher_pole hpb hη hω).2.1 S₁ hS₁)
    have hS₂_Q := Finset.mem_singleton.mp (hQ_eq ▸ (obv_higher_pole hpb hη hω).2.1 S₂ hS₂)
    have hcoef := (Fintype.linearIndependent_iff.mp hlin)
      ![(ramificationIndex φ S₂ : ℚ), -(ramificationIndex φ S₁ : ℚ)] <| by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Rat.smul_def, Rat.cast_natCast, Rat.cast_neg]
        rw [kres_pullbackDifferential φ hpb S₁, kres_pullbackDifferential φ hpb S₂, hS₁_Q, hS₂_Q]
        ring
    have h0 := hcoef 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_eq_zero] at h0
    exact (Nat.cast_ne_zero.mpr (ramificationIndex_pos φ S₁).ne') h0
  exact false_of_simplePole_and_second_fiber φ hdeg hpb hη hω hn (higherPolesFinset hω) hhur hdist
    (by omega) fun _ S _ ↦ by
      obtain ⟨Q₂, hQ₂, hQ₂_ne⟩ := exists_ne_of_two_le_card htwo_high (restrictPlace φ S)
      exact ⟨Q₂, fun h ↦ (disj_ord hη).2 h hQ₂,
        fun hm ↦ hQ₂_ne ((mem_fiberPlaces_iff φ Q₂ S).mp hm).symm,
        fun _ ↦ (obv_higher_pole hpb hη hω).2.2 Q₂ hQ₂ _, by omega⟩

/-- Equivalent formulation of `isNew_and_isGeneralType_dim_count` with explicit non-rational-ratio
residues. -/
theorem isNew_and_isGeneralType_dim_count_of_ne_rat_mul {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hn : 0 < (simplePolesFinset hω).card) (hm : 2 ≤ (higherPolesFinset hω).card)
    (hhur : ∀ S ∈ higherPolesFinset hω, (-kord hω S - 1).natAbs ∈
      hurwitzSet (2 * X.toScheme.genus C + (simplePolesFinset hω).card +
        (higherPolesFinset hω).card + 1))
    (hdist : ∃ S₀ ∈ higherPolesFinset hω,
      ∀ S ∈ higherPolesFinset hω, S ≠ S₀ → kord hω S ≠ kord hω S₀)
    (hres : ∃ S₁ ∈ higherPolesFinset hω, ∃ S₂ ∈ higherPolesFinset hω,
      kres S₁ ω ≠ 0 ∧ kres S₂ ω ≠ 0 ∧ ¬ ∃ q : ℚ, kres S₁ ω = (q : C) * kres S₂ ω) :
    IsNew ω ∧ IsGeneralType ω := by
  obtain ⟨S₁, hS₁, S₂, hS₂, _, hk₂, hnot⟩ := hres
  refine isNew_and_isGeneralType_dim_count hω hn hm hhur hdist ⟨S₁, hS₁, S₂, hS₂, ?_⟩
  rw [Fintype.linearIndependent_iff]; intro c hc
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Rat.smul_def] at hc
  by_cases hc0 : c 0 = 0
  · rw [hc0, Rat.cast_zero, zero_mul, zero_add] at hc
    have hc1 := (mul_eq_zero.mp hc).elim Rat.cast_eq_zero.mp fun h ↦ (hk₂ h).elim
    intro i; fin_cases i <;> simp [hc0, hc1]
  · refine (hnot ⟨-(c 1 / c 0), ?_⟩).elim
    have hdiv := congrArg ((c 0 : C)⁻¹ * ·) (by linear_combination hc :
      (c 0 : C) * kres S₁ ω = -(c 1 : C) * kres S₂ ω)
    rw [← mul_assoc, inv_mul_cancel₀ (Rat.cast_ne_zero.mpr hc0), one_mul] at hdiv
    rw [hdiv, Rat.cast_neg, Rat.cast_div]; ring

end RiemannHurwitzCriteria

end Papers.arxiv_2408_00302
