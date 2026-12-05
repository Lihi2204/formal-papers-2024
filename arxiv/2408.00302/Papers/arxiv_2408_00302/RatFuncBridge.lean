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
public import PaperLib.FieldTheory.RatFunc.Derivative
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

import Mathlib.Algebra.Polynomial.PartialFractions
import TauCeti.FieldTheory.RatFunc.PowerTower

/-!
# Projective Line Bridge, Exactness Criterion, and Abstract Branch Data

This module develops the canonical bridge between `projectiveLineCurve C` and `RatFunc C`,
computes divisors, orders, derivatives, and residues of Kähler differentials on `ℙ¹`, establishes
partial-fraction decomposition, the zero-residue exactness criterion, and existence of
differentials with prescribed canonical divisor on `ℙ¹`, and formalizes abstract branch data and
Hurwitz realizability (`NGADE.tex` Section 2.1).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.RegularProperCurveCat KaehlerDifferential
open scoped Polynomial PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section P1FunctionField

/-- Canonical `C`-algebra equivalence between `C(ℙ¹)` and `RatFunc C`. -/
def p1EquivRatFunc (C : Type*) [Field C] :
    (projectiveLineCurve C).toScheme.functionField ≃ₐ[C] RatFunc C :=
  projectiveLine.functionFieldEquiv C

theorem p1EquivRatFunc_def (C : Type*) [Field C] :
    p1EquivRatFunc C = projectiveLine.functionFieldEquiv C := by rw [p1EquivRatFunc]

/-- Transport of `f : RatFunc C` into the function field of `projectiveLineCurve C`. -/
def p1OfRatFunc {C : Type*} [Field C] (f : RatFunc C) :
    (projectiveLineCurve C).toScheme.functionField := (p1EquivRatFunc C).symm f

theorem p1OfRatFunc_def {C : Type*} [Field C] (f : RatFunc C) :
    p1OfRatFunc f = (p1EquivRatFunc C).symm f := by rw [p1OfRatFunc]
@[grind =] theorem p1EquivRatFunc_p1OfRatFunc {C : Type*} [Field C] (f : RatFunc C) :
    p1EquivRatFunc C (p1OfRatFunc f) = f := by rw [p1OfRatFunc_def, AlgEquiv.apply_symm_apply]
@[grind =] theorem p1OfRatFunc_p1EquivRatFunc {C : Type*} [Field C]
    (z : (projectiveLineCurve C).toScheme.functionField) :
    p1OfRatFunc (p1EquivRatFunc C z) = z := by rw [p1OfRatFunc_def, AlgEquiv.symm_apply_apply]

/-- The standard coordinate function `x` on `projectiveLineCurve C`. -/
def p1X (C : Type*) [Field C] : (projectiveLineCurve C).toScheme.functionField :=
  p1OfRatFunc (RatFunc.X : RatFunc C)

theorem p1X_def (C : Type*) [Field C] : p1X C = p1OfRatFunc (RatFunc.X : RatFunc C) := by rw [p1X]
theorem p1EquivRatFunc_p1X (C : Type*) [Field C] : p1EquivRatFunc C (p1X C) = RatFunc.X := by
  rw [p1X_def, p1EquivRatFunc_p1OfRatFunc]
theorem p1X_ne_zero (C : Type*) [Field C] : p1X C ≠ 0 := by
  rw [p1X_def, p1OfRatFunc_def]; exact (map_ne_zero _).mpr RatFunc.X_ne_zero
theorem p1X_transcendental (C : Type*) [Field C] : Transcendental C (p1X C) := by
  intro h; have h' := h.algHom (p1EquivRatFunc C).toAlgHom
  change IsAlgebraic C (p1EquivRatFunc C (p1X C)) at h'
  rw [p1EquivRatFunc_p1X] at h'; exact RatFunc.transcendental_X h'

/-- The canonical coordinate differential `dx` on `projectiveLineCurve C`. -/
def p1Dx (C : Type*) [Field C] : Ω[(projectiveLineCurve C).toScheme.functionField⁄C] :=
  D C (projectiveLineCurve C).toScheme.functionField (p1X C)

theorem p1Dx_def (C : Type*) [Field C] :
    p1Dx C = D C (projectiveLineCurve C).toScheme.functionField (p1X C) := by rw [p1Dx]
theorem p1Dx_ne_zero (C : Type*) [Field C] : p1Dx C ≠ 0 := by
  intro h; have hmap := congrArg (KaehlerDifferential.mapSemilinear (p1EquivRatFunc C).toAlgHom) h
  rw [p1Dx_def, mapSemilinear_D, map_zero] at hmap
  change D C (RatFunc C) (p1EquivRatFunc C (p1X C)) = 0 at hmap
  rw [p1EquivRatFunc_p1X] at hmap; exact RatFunc.D_X_ne_zero C hmap

/-- The place at infinity on `projectiveLineCurve C`. -/
def p1Infty (C : Type*) [Field C] : Place C (projectiveLineCurve C).toScheme.functionField :=
  Place.map (p1EquivRatFunc C).symm (Place.infty C)

theorem p1Infty_def (C : Type*) [Field C] :
    p1Infty C = Place.map (p1EquivRatFunc C).symm (Place.infty C) := by rw [p1Infty]

variable {C : Type*} [Field C]

theorem p1OfRatFunc_injective : Function.Injective (p1OfRatFunc (C := C)) := fun _ _ h ↦ by
  rw [p1OfRatFunc_def, p1OfRatFunc_def] at h; exact (p1EquivRatFunc C).symm.injective h
theorem p1OfRatFunc_surjective : Function.Surjective (p1OfRatFunc (C := C)) :=
  fun z ↦ ⟨p1EquivRatFunc C z, p1OfRatFunc_p1EquivRatFunc z⟩
@[simp, grind =] theorem p1OfRatFunc_eq_zero_iff {f : RatFunc C} : p1OfRatFunc f = 0 ↔ f = 0 := by
  rw [p1OfRatFunc_def]; exact map_eq_zero_iff _ (p1EquivRatFunc C).symm.injective
theorem p1OfRatFunc_ne_zero {f : RatFunc C} (hf : f ≠ 0) : p1OfRatFunc f ≠ 0 :=
  p1OfRatFunc_eq_zero_iff.not.mpr hf
@[simp] theorem p1OfRatFunc_zero : p1OfRatFunc (0 : RatFunc C) = 0 := by
  rw [p1OfRatFunc_def, map_zero]
@[simp] theorem p1OfRatFunc_one : p1OfRatFunc (1 : RatFunc C) = 1 := by
  rw [p1OfRatFunc_def, map_one]
@[simp] theorem p1OfRatFunc_C (c : C) :
    p1OfRatFunc (RatFunc.C c) =
      algebraMap C (projectiveLineCurve C).toScheme.functionField c := by
  rw [p1OfRatFunc_def, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
@[simp] theorem p1OfRatFunc_add (f g : RatFunc C) :
    p1OfRatFunc (f + g) = p1OfRatFunc f + p1OfRatFunc g := by simp only [p1OfRatFunc_def, map_add]
@[simp] theorem p1OfRatFunc_sub (f g : RatFunc C) :
    p1OfRatFunc (f - g) = p1OfRatFunc f - p1OfRatFunc g := by simp only [p1OfRatFunc_def, map_sub]
@[simp] theorem p1OfRatFunc_neg (f : RatFunc C) : p1OfRatFunc (-f) = -p1OfRatFunc f := by
  simp only [p1OfRatFunc_def, map_neg]
@[simp] theorem p1OfRatFunc_mul (f g : RatFunc C) :
    p1OfRatFunc (f * g) = p1OfRatFunc f * p1OfRatFunc g := by simp only [p1OfRatFunc_def, map_mul]
@[simp] theorem p1OfRatFunc_div (f g : RatFunc C) :
    p1OfRatFunc (f / g) = p1OfRatFunc f / p1OfRatFunc g := by
  simp only [p1OfRatFunc_def, map_div₀]
@[simp] theorem p1OfRatFunc_inv (f : RatFunc C) : p1OfRatFunc f⁻¹ = (p1OfRatFunc f)⁻¹ := by
  simp only [p1OfRatFunc_def, map_inv₀]
@[simp] theorem p1OfRatFunc_pow (f : RatFunc C) (n : ℕ) :
    p1OfRatFunc (f ^ n) = p1OfRatFunc f ^ n := by simp only [p1OfRatFunc_def, map_pow]
@[simp] theorem p1OfRatFunc_zpow (f : RatFunc C) (n : ℤ) :
    p1OfRatFunc (f ^ n) = p1OfRatFunc f ^ n := by simp only [p1OfRatFunc_def, map_zpow₀]
@[simp] theorem p1OfRatFunc_sum {ι : Type*} (s : Finset ι) (f : ι → RatFunc C) :
    p1OfRatFunc (∑ i ∈ s, f i) = ∑ i ∈ s, p1OfRatFunc (f i) := by
  simp only [p1OfRatFunc_def, map_sum]
@[simp] theorem p1OfRatFunc_prod {ι : Type*} (s : Finset ι) (f : ι → RatFunc C) :
    p1OfRatFunc (∏ i ∈ s, f i) = ∏ i ∈ s, p1OfRatFunc (f i) := by
  simp only [p1OfRatFunc_def, map_prod]
@[simp] theorem p1OfRatFunc_X : p1OfRatFunc (RatFunc.X : RatFunc C) = p1X C := by rw [p1X_def]
theorem p1OfRatFunc_algebraMap_polynomial (p : C[X]) :
    p1OfRatFunc (algebraMap C[X] (RatFunc C) p) = Polynomial.aeval (p1X C) p := by
  rw [p1OfRatFunc_def, ← RatFunc.aeval_X_left_eq_algebraMap,
    show p1X C = (p1EquivRatFunc C).symm.toAlgHom RatFunc.X from rfl,
    ← AlgEquiv.coe_toAlgHom, Polynomial.aeval_algHom_apply]
theorem p1X_sub_C_ne_zero (a : C) :
    p1X C - algebraMap C (projectiveLineCurve C).toScheme.functionField a ≠ 0 := by
  rw [← p1OfRatFunc_C, ← p1OfRatFunc_X, ← p1OfRatFunc_sub]
  exact p1OfRatFunc_ne_zero (TauCeti.RatFunc.X_sub_C_ne_zero a)

/-- The finite place `x = a` on `projectiveLineCurve C`. -/
def p1Point (a : C) : Place C (projectiveLineCurve C).toScheme.functionField :=
  Place.map (p1EquivRatFunc C).symm (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a))

theorem p1Point_def (a : C) :
    p1Point a = Place.map (p1EquivRatFunc C).symm
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)) := by rw [p1Point]
@[simp] theorem p1Point_ne_p1Infty (a : C) : p1Point a ≠ p1Infty C := by
  rw [p1Point_def, p1Infty_def, ← Place.mapEquiv_apply, ← Place.mapEquiv_apply]
  exact (Place.mapEquiv (p1EquivRatFunc C).symm).injective.ne
    (Place.adicOfIrreducible_ne_infty (Polynomial.irreducible_X_sub_C a))
@[simp] theorem p1Infty_ne_p1Point (a : C) : p1Infty C ≠ p1Point a := (p1Point_ne_p1Infty a).symm
theorem p1Point_injective : Function.Injective (p1Point (C := C)) := fun _ _ hab ↦ by
  rw [p1Point_def, p1Point_def, ← Place.mapEquiv_apply, ← Place.mapEquiv_apply] at hab
  exact Place.adicOfIrreducible_X_sub_C_injective
    ((Place.mapEquiv (p1EquivRatFunc C).symm).injective hab)
@[simp, grind =] theorem p1Point_inj {a b : C} : p1Point a = p1Point b ↔ a = b :=
  p1Point_injective.eq_iff

/-- Over an algebraically closed field `C`, every place of `ℙ¹_C` is `p1Infty C` or `p1Point a`
for a unique `a : C`. -/
theorem eq_p1Infty_or_exists_eq_p1Point [IsAlgClosed C]
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    P = p1Infty C ∨ ∃ a : C, P = p1Point a := by
  let Q := P.map (p1EquivRatFunc C)
  have hQ : Q.degree = 1 :=
    Q.degree_eq_one_of_isAlgClosed_of_isFunctionField (IsFunctionField.ratFunc C)
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQ with h | ⟨a, h⟩
  · exact Or.inl (by rw [p1Infty_def, ← h, show Q = P.map (p1EquivRatFunc C) from rfl,
      Place.map_symm_map])
  · exact Or.inr ⟨a, by rw [p1Point_def, ← h, show Q = P.map (p1EquivRatFunc C) from rfl,
      Place.map_symm_map]⟩

@[simp] theorem ord_p1OfRatFunc_p1Infty (f : RatFunc C) :
    (p1Infty C).ord (p1OfRatFunc f) = -f.intDegree := by
  rw [p1Infty_def, p1OfRatFunc_def, Place.ord_map_apply, Place.ord_infty]
theorem ord_p1OfRatFunc_p1Point (a : C) (f : RatFunc C) :
    (p1Point a).ord (p1OfRatFunc f) =
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord f := by
  rw [p1Point_def, p1OfRatFunc_def, Place.ord_map_apply]
@[grind =] theorem ord_p1X_sub_C_p1Point (a : C) :
    (p1Point a).ord (p1X C - algebraMap C _ a) = 1 := by
  rw [← p1OfRatFunc_X, ← p1OfRatFunc_C a, ← p1OfRatFunc_sub, ord_p1OfRatFunc_p1Point,
    Place.ord_adicOfIrreducible_X_sub_C_self]
theorem ord_p1X_sub_C_p1Point_of_ne {a b : C} (hab : b ≠ a) :
    (p1Point b).ord (p1X C - algebraMap C _ a) = 0 := by
  rw [← p1OfRatFunc_X, ← p1OfRatFunc_C a, ← p1OfRatFunc_sub, ord_p1OfRatFunc_p1Point]
  exact Place.ord_X_sub_C_eq_zero_of_ne a
    (fun h ↦ hab (Place.adicOfIrreducible_X_sub_C_injective h))
    (Place.adicOfIrreducible_ne_infty _)
@[grind =] theorem ord_p1X_sub_C_p1Infty (a : C) :
    (p1Infty C).ord (p1X C - algebraMap C _ a) = -1 := by
  rw [← p1OfRatFunc_X, ← p1OfRatFunc_C a, ← p1OfRatFunc_sub, ord_p1OfRatFunc_p1Infty,
    ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_sub_C, Nat.cast_one]
theorem ord_p1X_sub_C_ne [IsAlgClosed C] {a : C}
    {P : Place C (projectiveLineCurve C).toScheme.functionField}
    (hPa : P ≠ p1Point a) (hPinf : P ≠ p1Infty C) : P.ord (p1X C - algebraMap C _ a) = 0 := by
  rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
  · exact absurd rfl hPinf
  · exact ord_p1X_sub_C_p1Point_of_ne fun h ↦ hPa (by rw [h])
@[simp] theorem ord_p1X_p1Infty : (p1Infty C).ord (p1X C) = -1 := by
  simpa only [map_zero, sub_zero] using ord_p1X_sub_C_p1Infty (0 : C)
@[simp] theorem ord_p1X_p1Point_zero : (p1Point (0 : C)).ord (p1X C) = 1 := by
  simpa only [map_zero, sub_zero] using ord_p1X_sub_C_p1Point (0 : C)
theorem ord_p1X_p1Point_of_ne_zero {a : C} (ha : a ≠ 0) : (p1Point a).ord (p1X C) = 0 := by
  simpa only [map_zero, sub_zero] using ord_p1X_sub_C_p1Point_of_ne ha
theorem ord_p1X_ne [IsAlgClosed C] {P : Place C (projectiveLineCurve C).toScheme.functionField}
    (hP0 : P ≠ p1Point (0 : C)) (hPinf : P ≠ p1Infty C) : P.ord (p1X C) = 0 := by
  simpa only [map_zero, sub_zero] using ord_p1X_sub_C_ne hP0 hPinf

end P1FunctionField

section P1Differentials

variable {C : Type*} [Field C]

private theorem D_p1X_pow (n : ℕ) :
    D C (projectiveLineCurve C).toScheme.functionField (p1X C ^ n) =
      ((n : _) * p1X C ^ (n - 1)) • p1Dx C := by
  induction n with
  | zero => rw [pow_zero, ← map_one (algebraMap C _), Derivation.map_algebraMap, Nat.cast_zero,
      zero_mul, zero_smul]
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, p1Dx_def, smul_smul, ← add_smul]; congr 1
    cases n with
    | zero => simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add, Nat.cast_one,
        one_mul]
    | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring

private theorem D_aeval_p1X (p : C[X]) :
    D C (projectiveLineCurve C).toScheme.functionField (Polynomial.aeval (p1X C) p) =
      Polynomial.aeval (p1X C) p.derivative • p1Dx C := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => simp only [map_add, add_smul, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, ← Algebra.smul_def,
      Derivation.map_smul, Polynomial.derivative_C_mul_X_pow, map_mul, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, D_p1X_pow, ← smul_assoc]; congr 1
    simp only [Algebra.smul_def, map_mul, map_natCast, mul_assoc, map_pow, Polynomial.aeval_X]

/-- Compatibility of `D` on `ℙ¹` with `RatFunc.deriv`. -/
theorem D_p1OfRatFunc (f : RatFunc C) :
    D C (projectiveLineCurve C).toScheme.functionField (p1OfRatFunc f) =
      p1OfRatFunc (RatFunc.deriv f) • p1Dx C := by
  set u := p1OfRatFunc (algebraMap C[X] (RatFunc C) f.num)
  set v := p1OfRatFunc (algebraMap C[X] (RatFunc C) f.denom)
  have hv_ne : v ≠ 0 := p1OfRatFunc_ne_zero (RatFunc.algebraMap_ne_zero f.denom_ne_zero)
  have hdiv : p1OfRatFunc f = u / v := by conv_lhs => rw [← f.num_div_denom, p1OfRatFunc_div]
  have hleib := congrArg (D C (projectiveLineCurve C).toScheme.functionField)
    (div_mul_cancel₀ u hv_ne)
  rw [Derivation.leibniz] at hleib
  have hDpoly : ∀ q : C[X], D C (projectiveLineCurve C).toScheme.functionField
      (p1OfRatFunc (algebraMap C[X] (RatFunc C) q)) =
      p1OfRatFunc (algebraMap C[X] (RatFunc C) q.derivative) • p1Dx C := fun q ↦ by
    rw [p1OfRatFunc_algebraMap_polynomial, D_aeval_p1X, ← p1OfRatFunc_algebraMap_polynomial]
  have hinv := congrArg (v⁻¹ • ·) (eq_sub_of_add_eq' hleib)
  rw [smul_smul, inv_mul_cancel₀ hv_ne, one_smul, ← hdiv] at hinv
  rw [hinv, smul_sub, hDpoly, hDpoly, smul_smul, smul_smul, smul_smul, hdiv, ← sub_smul]; congr 1
  rw [RatFunc.deriv_def, p1OfRatFunc_div, map_sub, map_mul, map_mul, map_pow,
    p1OfRatFunc_sub, p1OfRatFunc_mul, p1OfRatFunc_mul, p1OfRatFunc_pow]
  change _ = (_ * v - u * _) / v ^ 2; field_simp [hv_ne]

/-- Every Kähler differential on `ℙ¹` has a unique representation `p1OfRatFunc f • p1Dx C`. -/
theorem p1_omega_eq_smul_p1Dx (ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]) :
    ∃! f : RatFunc C, ω = p1OfRatFunc f • p1Dx C := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hmem : ω ∈ Submodule.span (projectiveLineCurve C).toScheme.functionField
        (Set.range (D C _)) := by rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hmem using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨z, rfl⟩ := hx; obtain ⟨f, rfl⟩ := p1OfRatFunc_surjective z
      exact ⟨RatFunc.deriv f, D_p1OfRatFunc f⟩
    | zero => exact ⟨0, by rw [p1OfRatFunc_zero, zero_smul]⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨f₁, rfl⟩ := ih₁; obtain ⟨f₂, rfl⟩ := ih₂
      exact ⟨f₁ + f₂, by rw [p1OfRatFunc_add, add_smul]⟩
    | smul c _ _ ih =>
      obtain ⟨f, rfl⟩ := ih; obtain ⟨g, rfl⟩ := p1OfRatFunc_surjective c
      exact ⟨g * f, by rw [p1OfRatFunc_mul, mul_smul]⟩
  · intro f₁ f₂ h₁ h₂
    rcases smul_eq_zero.mp (by rw [p1OfRatFunc_sub, sub_smul, ← h₁, ← h₂, sub_self] :
        p1OfRatFunc (f₁ - f₂) • p1Dx C = 0) with h0 | hdx0
    · exact sub_eq_zero.mp (p1OfRatFunc_eq_zero_iff.mp h0)
    · exact absurd hdx0 (p1Dx_ne_zero C)

@[simp, grind =] theorem p1OfRatFunc_smul_p1Dx_eq_zero_iff {f : RatFunc C} :
    p1OfRatFunc f • p1Dx C = 0 ↔ f = 0 :=
  ⟨fun h ↦ (smul_eq_zero.mp h).elim p1OfRatFunc_eq_zero_iff.mp
    (fun h0 ↦ absurd h0 (p1Dx_ne_zero C)),
   fun h ↦ by rw [h, p1OfRatFunc_zero, zero_smul]⟩

theorem p1OfRatFunc_ne_zero_of_smul_p1Dx_ne_zero {f : RatFunc C}
    (hω : p1OfRatFunc f • p1Dx C ≠ 0) : f ≠ 0 :=
  fun h ↦ hω (p1OfRatFunc_smul_p1Dx_eq_zero_iff.mpr h)

private theorem C_div_X_sub_C_pow_ne_zero (a : C) {c : C} (hc : c ≠ 0) (k : ℕ) :
    p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ k) • p1Dx C ≠ 0 := by
  rw [ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff, div_eq_zero_iff]; rintro (h0 | h0)
  · exact hc (RatFunc.C_injective (h0.trans (map_zero _).symm))
  · exact pow_ne_zero k (TauCeti.RatFunc.X_sub_C_ne_zero a) h0

end P1Differentials

section P1DivisorAndResidues

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

@[simp] theorem kord_p1Dx_p1Point (a : C) : kord (p1Dx_ne_zero C) (p1Point a) = 0 := by
  have hDt : D C _ (p1X C - algebraMap C _ a) = p1Dx C := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero, p1Dx_def]
  rw [kord_congr hDt.symm (p1Dx_ne_zero C) (by rw [hDt]; exact p1Dx_ne_zero C) (p1Point a),
    kord_def, kaehlerOrder_D_of_ord_eq_one]; exact ord_p1X_sub_C_p1Point a

theorem kord_p1Dx_ne_p1Infty {P : Place C (projectiveLineCurve C).toScheme.functionField}
    (hP : P ≠ p1Infty C) : kord (p1Dx_ne_zero C) P = 0 := by
  rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
  · exact absurd rfl hP
  · exact kord_p1Dx_p1Point a

omit [CharZero C] in
private theorem coeff_eq_zero_of_deg_zero_of_ne_p1Infty
    {E : Divisor C (projectiveLineCurve C).toScheme.functionField}
    (hdeg : Divisor.degree E = 0) (hne : ∀ P ≠ p1Infty C, E.coeff P = 0) : E = 0 := by
  have hsub : E.support ⊆ {p1Infty C} := fun P hP ↦ by
    rw [Finset.mem_singleton]; by_contra hPinf
    exact (WeilDivisor.mem_support_iff.mp hP) (hne P hPinf)
  rw [Divisor.degree_eq_sum_support,
    Finset.sum_subset hsub (fun P _ hP ↦ by rw [Finsupp.notMem_support_iff.mp hP, zero_mul]),
    Finset.sum_singleton, placeDegree_eq_one, Nat.cast_one, mul_one] at hdeg
  exact WeilDivisor.ext fun P ↦ by
    rcases eq_or_ne P (p1Infty C) with rfl | hPinf; · exact hdeg
    · exact hne P hPinf

@[simp] theorem kord_p1Dx_p1Infty : kord (p1Dx_ne_zero C) (p1Infty C) = -2 := by
  have h0 : Divisor.degree (kdiv (p1Dx_ne_zero C) - (-2 : ℤ) • WeilDivisor.ofPoint (p1Infty C)) =
      0 := by
    rw [Divisor.degree_sub, degree_kdiv, genus_projectiveLineCurve, Divisor.degree_zsmul,
      Divisor.degree_ofPoint, placeDegree_eq_one]; norm_num
  have hE := coeff_eq_zero_of_deg_zero_of_ne_p1Infty h0 fun P hP ↦ by
    rw [WeilDivisor.coeff_sub, coeff_kdiv, kord_p1Dx_ne_p1Infty hP, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero, sub_zero]
  have hinf := congrArg (fun D ↦ D.coeff (p1Infty C)) hE
  rw [WeilDivisor.coeff_sub, coeff_kdiv, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_zero] at hinf; omega

/-- Divisor of `dx` on `ℙ¹_C`: `div(dx) = -2 [∞]`. -/
@[simp] theorem kdiv_p1Dx :
    kdiv (p1Dx_ne_zero C) = (-2 : ℤ) • WeilDivisor.ofPoint (p1Infty C) := by
  refine WeilDivisor.ext fun P ↦ ?_; rw [coeff_kdiv, WeilDivisor.coeff_zsmul]
  rcases eq_or_ne P (p1Infty C) with rfl | hP
  · rw [kord_p1Dx_p1Infty, WeilDivisor.coeff_ofPoint_self, mul_one]
  · rw [kord_p1Dx_ne_p1Infty hP, WeilDivisor.coeff_ofPoint_of_ne hP, mul_zero]

/-- Divisor of `f dx` on `ℙ¹_C`: `div(f dx) = div(f) - 2 [∞]`. -/
theorem kdiv_smul_p1Dx {f : RatFunc C} (hω : p1OfRatFunc f • p1Dx C ≠ 0) :
    kdiv hω =
      Divisor.principal (projectiveLineCurve C).isFunctionField
        (Units.mk0 (p1OfRatFunc f)
          (p1OfRatFunc_ne_zero (p1OfRatFunc_ne_zero_of_smul_p1Dx_ne_zero hω))) +
        (-2 : ℤ) • WeilDivisor.ofPoint (p1Infty C) := by
  let u : (projectiveLineCurve C).toScheme.functionFieldˣ :=
    Units.mk0 (p1OfRatFunc f) (p1OfRatFunc_ne_zero (p1OfRatFunc_ne_zero_of_smul_p1Dx_ne_zero hω))
  exact (kdiv_congr (rfl : p1OfRatFunc f • p1Dx C = (u : _) • p1Dx C) hω
      (smul_ne_zero u.ne_zero (p1Dx_ne_zero C))).trans
    ((kdiv_smul (p1Dx_ne_zero C) u).trans (congrArg _ kdiv_p1Dx))

@[simp] theorem kord_smul_p1Dx_p1Point {f : RatFunc C} (hω : p1OfRatFunc f • p1Dx C ≠ 0) (a : C) :
    kord hω (p1Point a) =
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).ord f := by
  rw [← coeff_kdiv, kdiv_smul_p1Dx hω, WeilDivisor.coeff_add, Divisor.coeff_principal,
    Units.val_mk0, WeilDivisor.coeff_zsmul,
    WeilDivisor.coeff_ofPoint_of_ne (p1Point_ne_p1Infty a), mul_zero, add_zero,
    ord_p1OfRatFunc_p1Point]

@[simp] theorem kord_smul_p1Dx_p1Infty {f : RatFunc C} (hω : p1OfRatFunc f • p1Dx C ≠ 0) :
    kord hω (p1Infty C) = -f.intDegree - 2 := by
  rw [← coeff_kdiv, kdiv_smul_p1Dx hω, WeilDivisor.coeff_add, Divisor.coeff_principal,
    Units.val_mk0, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
    ord_p1OfRatFunc_p1Infty]; ring

theorem kres_smul_p1Dx_p1Point_eq_residue (a : C) (f : RatFunc C) :
    kres (p1Point a) (p1OfRatFunc f • p1Dx C) =
      (p1Point a).residue (placeDegree_eq_one (projectiveLineCurve C) (p1Point a))
        (ord_p1X_sub_C_p1Point a) (p1OfRatFunc f) := by
  have hDt : D C _ (p1X C - algebraMap C _ a) = p1Dx C := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero, p1Dx_def]
  rw [kres_def, ← hDt, Place.kaehlerResidueOfPerfectField_smul_D _ (placeDegree_eq_one _ _)
    (ord_p1X_sub_C_p1Point a) (projectiveLineCurve C).isFunctionField]

@[simp] theorem kres_smul_p1Dx_p1Point (a : C) (f : RatFunc C) :
    kres (p1Point a) (p1OfRatFunc f • p1Dx C) =
      (Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)).residue
        (Place.degree_adicOfIrreducible_X_sub_C a)
        (Place.ord_adicOfIrreducible_X_sub_C_self a) f := by
  let F := (projectiveLineCurve C).toScheme.functionField
  let _ : Algebra (RatFunc C) F := (p1EquivRatFunc C).symm.toAlgHom.toRingHom.toAlgebra
  have _ : IsScalarTower C (RatFunc C) F :=
    .of_algebraMap_eq' (p1EquivRatFunc C).symm.toAlgHom.comp_algebraMap.symm
  have _ : FiniteDimensional (RatFunc C) F :=
    Module.Finite.of_equiv_equiv (RingEquiv.refl (RatFunc C))
      (p1EquivRatFunc C).symm.toRingEquiv (RingHom.ext fun _ ↦ rfl)
  have hres_eq : (p1Point a).restrict C (RatFunc C) =
      Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a) := by
    rw [Place.restrict_eq_iff_integers_le]; intro z hz
    rw [p1Point_def, Place.mem_integers_iff_ord_nonneg, Place.ord_map]
    change 0 ≤ (Place.adicOfIrreducible _).ord (p1EquivRatFunc C ((p1EquivRatFunc C).symm z))
    rw [AlgEquiv.apply_symm_apply, ← Place.mem_integers_iff_ord_nonneg]; exact hz
  have he : Place.ramificationIdx (RatFunc C) (p1Point a) = 1 := by
    have hord := Place.ord_algebraMap_restrict C (RatFunc C) (p1Point a) (RatFunc.X - RatFunc.C a)
    change (p1Point a).ord (p1OfRatFunc (RatFunc.X - RatFunc.C a)) = _ at hord
    rw [p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C, ord_p1X_sub_C_p1Point, hres_eq,
      Place.ord_adicOfIrreducible_X_sub_C_self, mul_one] at hord
    exact_mod_cast hord.symm
  have hmap : KaehlerDifferential.map C C (RatFunc C) F
      (f • D C (RatFunc C) (RatFunc.X - RatFunc.C a)) = p1OfRatFunc f • p1Dx C := by
    rw [map_smul, map_D]; change p1OfRatFunc f • D C F (p1OfRatFunc (RatFunc.X - RatFunc.C a)) = _
    rw [p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C, map_sub, Derivation.map_algebraMap,
      sub_zero, p1Dx_def]
  have hQ : ((p1Point a).restrict C (RatFunc C)).degree = 1 := by
    rw [hres_eq, Place.degree_adicOfIrreducible_X_sub_C]
  have hpull := Place.kaehlerResidueOfPerfectField_map (k := C) (F := RatFunc C) (F' := F)
    (p1Point a) (placeDegree_eq_one (projectiveLineCurve C) (p1Point a)) hQ
    (IsFunctionField.ratFunc C) (projectiveLineCurve C).isFunctionField
    (f • D C (RatFunc C) (RatFunc.X - RatFunc.C a))
  rw [kres_def, ← hmap, hpull, he, Nat.cast_one, one_mul]
  generalize (p1Point a).restrict C (RatFunc C) = Q at hres_eq hQ; subst hres_eq
  exact Place.kaehlerResidueOfPerfectField_smul_D _ (Place.degree_adicOfIrreducible_X_sub_C a)
    (Place.ord_adicOfIrreducible_X_sub_C_self a) (IsFunctionField.ratFunc C) f

theorem kres_C_div_X_sub_C_p1Point_self (a c : C) :
    kres (p1Point a) (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) • p1Dx C) = c := by
  rw [kres_smul_p1Dx_p1Point_eq_residue, p1OfRatFunc_div, p1OfRatFunc_C, p1OfRatFunc_sub,
    p1OfRatFunc_X, p1OfRatFunc_C, div_eq_mul_inv, ← zpow_neg_one, ← Algebra.smul_def, map_smul,
    Place.residue_zpow_uniformizer, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul,
    mul_one]

private theorem kres_C_div_X_sub_C_pow_p1Point_of_ne {a b : C} (hba : b ≠ a) (c : C) (k : ℕ) :
    kres (p1Point b)
      (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ k) • p1Dx C) = 0 := by
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_div, p1OfRatFunc_zero, zero_smul, kres_zero]
  have hω := C_div_X_sub_C_pow_ne_zero a hc k
  refine kres_eq_zero_of_nonneg_kord hω ?_
  rw [kord_smul_p1Dx_p1Point hω b, ← ord_p1OfRatFunc_p1Point b, p1OfRatFunc_div, p1OfRatFunc_C,
    p1OfRatFunc_pow, p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C,
    (p1Point b).ord_div ((map_ne_zero _).mpr hc) (pow_ne_zero k (p1X_sub_C_ne_zero a)),
    Place.ord_algebraMap, (p1Point b).ord_pow, ord_p1X_sub_C_p1Point_of_ne hba, mul_zero,
    sub_zero]

theorem kres_C_div_X_sub_C_p1Point_ne {a b : C} (hba : b ≠ a) (c : C) :
    kres (p1Point b) (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a)) • p1Dx C) = 0 := by
  simpa using kres_C_div_X_sub_C_pow_p1Point_of_ne hba c 1

private theorem kres_p1Infty_of_forall_p1Point
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]}
    (hfin : ∀ b : C, kres (p1Point b) ω = 0) : kres (p1Infty C) ω = 0 := by
  have hsum := finsum_kres_eq_zero ω
  rwa [finsum_eq_single _ (p1Infty C) fun Q hQ ↦ by
    rcases eq_p1Infty_or_exists_eq_p1Point Q with rfl | ⟨b, rfl⟩
    · exact absurd rfl hQ
    · exact hfin b] at hsum

theorem kres_C_div_X_sub_C_pow_p1Dx {k : ℕ} (hk : 2 ≤ k) (a c : C)
    (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    kres P (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ k) • p1Dx C) = 0 := by
  have hfin : ∀ b : C,
      kres (p1Point b) (p1OfRatFunc (RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ k) • p1Dx C) = 0 :=
    fun b ↦ by
      by_cases hba : b = a
      · subst hba
        rw [kres_smul_p1Dx_p1Point_eq_residue, p1OfRatFunc_div, p1OfRatFunc_C, p1OfRatFunc_pow,
          p1OfRatFunc_sub, p1OfRatFunc_X, p1OfRatFunc_C, div_eq_mul_inv, ← zpow_natCast,
          ← zpow_neg, ← Algebra.smul_def, map_smul, Place.residue_zpow_uniformizer,
          ite_eq_right_iff.mpr fun h ↦ by omega, smul_zero]
      · exact kres_C_div_X_sub_C_pow_p1Point_of_ne hba c k
  rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
  · exact kres_p1Infty_of_forall_p1Point hfin
  · exact hfin b

theorem kres_poly_p1Dx (p : C[X]) (P : Place C (projectiveLineCurve C).toScheme.functionField) :
    kres P (p1OfRatFunc (algebraMap C[X] (RatFunc C) p) • p1Dx C) = 0 := by
  have hfin : ∀ b : C,
      kres (p1Point b) (p1OfRatFunc (algebraMap C[X] (RatFunc C) p) • p1Dx C) = 0 := fun b ↦ by
    by_cases hp : p = 0
    · rw [hp, map_zero, p1OfRatFunc_zero, zero_smul, kres_zero]
    have hω : p1OfRatFunc (algebraMap C[X] (RatFunc C) p) • p1Dx C ≠ 0 := by
      rw [ne_eq, p1OfRatFunc_smul_p1Dx_eq_zero_iff]; exact RatFunc.algebraMap_ne_zero hp
    refine kres_eq_zero_of_nonneg_kord hω ?_
    rw [kord_smul_p1Dx_p1Point hω b, Place.ord_adicOfIrreducible_algebraMap]
    exact Int.natCast_nonneg _
  rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
  · exact kres_p1Infty_of_forall_p1Point hfin
  · exact hfin b

end P1DivisorAndResidues

section PartialFractionsAndExactness

variable {C : Type*} [Field C]

private theorem isCoprime_X_sub_C_of_ne {a b : C} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  refine ⟨Polynomial.C (b - a)⁻¹, -Polynomial.C (b - a)⁻¹, ?_⟩
  calc Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C a) +
        -Polynomial.C (b - a)⁻¹ * (Polynomial.X - Polynomial.C b)
      = Polynomial.C (b - a)⁻¹ *
          ((Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b)) := by ring
    _ = 1 := by
      rw [show (Polynomial.X - Polynomial.C a) - (Polynomial.X - Polynomial.C b) =
        Polynomial.C (b - a) by rw [map_sub]; ring, ← Polynomial.C_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), map_one]

/-- Over an algebraically closed field `C`, every rational function decomposes as a polynomial
plus a finite sum of polar terms `C (d a j) / (X - C a)^j`. -/
theorem ratFunc_partialFraction_exists [IsAlgClosed C] (f : RatFunc C) :
    ∃ (p : C[X]) (S : Finset C) (m : C → ℕ) (d : C → ℕ → C),
      f = algebraMap C[X] (RatFunc C) p +
        ∑ a ∈ S, ∑ j ∈ Finset.Icc 1 (m a),
          RatFunc.C (d a j) / (RatFunc.X - RatFunc.C a) ^ j := by
  classical
  let S : Finset C := f.denom.roots.toFinset
  let m : C → ℕ := fun a ↦ f.denom.roots.count a
  have hdenom : f.denom = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ m a := by
    have hs := (IsAlgClosed.splits f.denom).eq_prod_roots_of_monic f.monic_denom
    rwa [Finset.prod_multiset_map_count] at hs
  let gi : C → RatFunc C := fun a ↦ (RatFunc.X - RatFunc.C a)⁻¹
  have hgi : ∀ a ∈ S, gi a * algebraMap C[X] (RatFunc C) (Polynomial.X - Polynomial.C a) = 1 :=
    fun a _ ↦ by
      simp only [gi, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
      exact inv_mul_cancel₀ (TauCeti.RatFunc.X_sub_C_ne_zero a)
  obtain ⟨q, r, hr, hpf⟩ :=
    Polynomial.mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := RatFunc C) f.num (fun a _ ↦ Polynomial.monic_X_sub_C a)
      (fun _ _ _ _ hab ↦ isCoprime_X_sub_C_of_ne hab) m hgi
  have hf_eq : f = algebraMap C[X] (RatFunc C) f.num * ∏ a ∈ S, gi a ^ m a := by
    have hprod : (∏ a ∈ S, gi a ^ m a) = (algebraMap C[X] (RatFunc C) f.denom)⁻¹ := by
      rw [hdenom, map_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      rw [map_pow, ← inv_pow]; congr 1; simp [gi, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    rw [hprod, ← div_eq_mul_inv, RatFunc.num_div_denom]
  rw [← hf_eq] at hpf
  let d : C → ℕ → C := fun a k ↦
    if hk : 1 ≤ k ∧ k ≤ m a then (r a ⟨k - 1, by omega⟩).coeff 0 else 0
  refine ⟨q, S, m, d, hpf.trans (congrArg _ (Finset.sum_congr rfl fun a ha ↦ ?_))⟩
  refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
    (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, j.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega))
    (fun k hk ↦ ⟨⟨k - 1, by rw [Finset.mem_Icc] at hk; omega⟩, Finset.mem_univ _,
      by rw [Finset.mem_Icc] at hk; dsimp; omega⟩) (fun j _ ↦ ?_)
  have hdeg_lt : (r a j).degree < (Polynomial.X - Polynomial.C a).degree := hr a ha j
  rw [Polynomial.degree_X_sub_C] at hdeg_lt
  have hnat0 : (r a j).natDegree = 0 := Nat.eq_zero_of_not_pos fun hpos ↦
    not_lt_of_ge (WithBot.coe_le_coe.mpr hpos)
      ((Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hpos)) ▸ hdeg_lt)
  have hd : d a (j.1 + 1) = (r a j).coeff 0 := by
    simp [d, show 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ m a by omega]
  rw [hd, Polynomial.eq_C_of_natDegree_eq_zero hnat0, Polynomial.coeff_C_zero,
    RatFunc.algebraMap_C]
  simp only [gi, inv_pow, div_eq_mul_inv]

private theorem exists_antideriv_poly [CharZero C] (p : C[X]) : ∃ q : C[X], q.derivative = p := by
  induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => obtain ⟨q₁, hq₁⟩ := h₁; obtain ⟨q₂, hq₂⟩ := h₂
                     exact ⟨q₁ + q₂, by rw [Polynomial.derivative_add, hq₁, hq₂]⟩
  | monomial n c =>
    refine ⟨Polynomial.C (c / ((n : C) + 1)) * Polynomial.X ^ (n + 1), ?_⟩
    have hn : (n : C) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      div_mul_cancel₀ _ hn, Polynomial.C_mul_X_pow_eq_monomial]

private theorem exists_antideriv_pole [CharZero C] (a c : C) {j : ℕ} (hj : 2 ≤ j) :
    ∃ g : RatFunc C, RatFunc.deriv g = RatFunc.C c / (RatFunc.X - RatFunc.C a) ^ j := by
  let k := j - 1; have hk0 : (k : C) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨RatFunc.C (-c / (k : C)) / (RatFunc.X - RatFunc.C a) ^ k, ?_⟩
  rw [RatFunc.deriv_div', RatFunc.deriv_C, zero_mul, zero_sub, RatFunc.deriv_pow,
    RatFunc.deriv_sub, RatFunc.deriv_X, RatFunc.deriv_C, sub_zero, mul_one,
    show ((k : ℕ) : RatFunc C) = RatFunc.C (k : C) by simp, ← pow_mul,
    show k * 2 = k - 1 + (k + 1) by omega, pow_add]
  have hkpow : (RatFunc.X - RatFunc.C a : RatFunc C) ^ (k - 1) ≠ 0 :=
    pow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero a)
  rw [show -(RatFunc.C (-c / (k : C)) * (RatFunc.C (k : C) *
      (RatFunc.X - RatFunc.C a) ^ (k - 1))) =
      (RatFunc.X - RatFunc.C a) ^ (k - 1) * RatFunc.C c by
    rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hk0, map_neg, neg_mul, neg_neg, mul_comm],
    mul_div_mul_left _ _ hkpow, show k + 1 = j by omega]

private theorem ratFunc_deriv_sum {ι : Type*} (s : Finset ι) (u : ι → RatFunc C) :
    RatFunc.deriv (∑ i ∈ s, u i) = ∑ i ∈ s, RatFunc.deriv (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hx ih => simp [Finset.sum_insert hx, RatFunc.deriv_add, ih]

/-- On `ℙ¹_C`, a Kähler differential `ω` is exact iff all its residues vanish. -/
theorem isExactType_iff_forall_kres_eq_zero_on_p1 [IsAlgClosed C] [CharZero C]
    (ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]) :
    IsExactType ω ↔
      ∀ P : Place C (projectiveLineCurve C).toScheme.functionField, kres P ω = 0 := by
  classical
  constructor
  · intro hex P; obtain ⟨h, rfl⟩ := (isExactType_iff ω).mp hex
    rw [kres_def, Place.kaehlerResidueOfPerfectField_D]
  · intro hres
    obtain ⟨f, rfl, -⟩ := p1_omega_eq_smul_p1Dx ω
    obtain ⟨p, S, m, d, hf⟩ := ratFunc_partialFraction_exists f
    have hd1 : ∀ a ∈ S, 1 ≤ m a → d a 1 = 0 := fun a ha hm ↦ by
      have h0 := hres (p1Point a)
      rw [hf, p1OfRatFunc_add, add_smul, kres_add, kres_poly_p1Dx, zero_add] at h0
      simp only [p1OfRatFunc_sum, Finset.sum_smul, kres_def,
        Place.kaehlerResidueOfPerfectField_sum] at h0
      simp only [← kres_def] at h0; rw [Finset.sum_eq_single a] at h0
      · rw [Finset.sum_eq_single 1] at h0
        · simpa only [pow_one, kres_C_div_X_sub_C_p1Point_self] using h0
        · intro j hj _; rw [Finset.mem_Icc] at hj
          exact kres_C_div_X_sub_C_pow_p1Dx (by omega) a (d a j) (p1Point a)
        · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩) hnot
      · intro b _ hba; refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_Icc] at hj
        rcases eq_or_lt_of_le hj.1 with rfl | hj2
        · simpa only [pow_one] using kres_C_div_X_sub_C_p1Point_ne hba.symm (d b 1)
        · exact kres_C_div_X_sub_C_pow_p1Dx hj2 b (d b j) (p1Point a)
      · exact fun hnot ↦ absurd ha hnot
    obtain ⟨q, hq⟩ := exists_antideriv_poly p
    have hpole : ∀ a ∈ S, ∀ j ∈ Finset.Icc 1 (m a),
        ∃ g : RatFunc C, RatFunc.deriv g = RatFunc.C (d a j) / (RatFunc.X - RatFunc.C a) ^ j := by
      intro a ha j hj; rw [Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1 with rfl | hj2
      · exact ⟨0, by rw [RatFunc.deriv_zero, hd1 a ha hj.2, map_zero, zero_div]⟩
      · exact exists_antideriv_pole a (d a j) hj2
    choose g hg using hpole
    let H : RatFunc C := algebraMap C[X] (RatFunc C) q +
      ∑ a ∈ S.attach, ∑ j ∈ (Finset.Icc 1 (m a.1)).attach, g a.1 a.2 j.1 j.2
    have hH : RatFunc.deriv H = f := by
      rw [show H = algebraMap C[X] (RatFunc C) q + _ from rfl, RatFunc.deriv_add,
        RatFunc.deriv_algebraMap, hq, ratFunc_deriv_sum, hf]
      congr 1; rw [← Finset.sum_attach S]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [ratFunc_deriv_sum, ← Finset.sum_attach (Finset.Icc 1 (m a.1))]
      exact Finset.sum_congr rfl fun j _ ↦ hg a.1 a.2 j.1 j.2
    exact (isExactType_iff _).mpr ⟨p1OfRatFunc H, by rw [D_p1OfRatFunc, hH]⟩

/-- A Kähler differential on `ℙ¹_C` with no simple poles and zero residues everywhere is exact. -/
theorem isExactType_of_no_simple_poles_and_zero_res_on_p1 [IsAlgClosed C] [CharZero C]
    {ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (_hs : simplePolesFinset hω = ∅)
    (hres : ∀ P : Place C (projectiveLineCurve C).toScheme.functionField, kres P ω = 0) :
    IsExactType ω := (isExactType_iff_forall_kres_eq_zero_on_p1 ω).mpr hres

/-- Every divisor of degree `-2` on `ℙ¹_C` is the divisor of a nonzero Kähler differential. -/
theorem exists_omega_div_eq_on_p1 [IsAlgClosed C] [CharZero C]
    (D : Divisor C (projectiveLineCurve C).toScheme.functionField) (hD : Divisor.degree D = -2) :
    ∃ (ω : Ω[(projectiveLineCurve C).toScheme.functionField⁄C]) (hω : ω ≠ 0), kdiv hω = D := by
  classical
  let S : Finset C := D.support.preimage p1Point p1Point_injective.injOn
  let f : RatFunc C := ∏ a ∈ S, (RatFunc.X - RatFunc.C a) ^ (D.coeff (p1Point a))
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ ↦
    zpow_ne_zero _ (TauCeti.RatFunc.X_sub_C_ne_zero a)
  let ω := p1OfRatFunc f • p1Dx C
  have hω : ω ≠ 0 := p1OfRatFunc_smul_p1Dx_eq_zero_iff.not.mpr hf_ne
  refine ⟨ω, hω, sub_eq_zero.mp (coeff_eq_zero_of_deg_zero_of_ne_p1Infty ?_ fun P hP ↦ ?_)⟩
  · rw [Divisor.degree_sub, degree_kdiv hω, genus_projectiveLineCurve, hD]; norm_num
  · rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨b, rfl⟩
    · exact absurd rfl hP
    rw [WeilDivisor.coeff_sub, coeff_kdiv, sub_eq_zero, kord_smul_p1Dx_p1Point hω b,
      ← ord_p1OfRatFunc_p1Point b,
      show p1OfRatFunc f = ∏ a ∈ S, (p1X C - algebraMap C _ a) ^ (D.coeff (p1Point a)) by
        simp only [f, p1OfRatFunc_prod, p1OfRatFunc_zpow, p1OfRatFunc_sub, p1OfRatFunc_X,
          p1OfRatFunc_C],
      (p1Point b).ord_prod S fun a _ ↦ zpow_ne_zero _ (p1X_sub_C_ne_zero a)]
    by_cases hb : b ∈ S
    · rw [Finset.sum_eq_single b]
      · rw [Place.ord_zpow, ord_p1X_sub_C_p1Point, mul_one]
      · intro a _ hab; rw [Place.ord_zpow, ord_p1X_sub_C_p1Point_of_ne (Ne.symm hab), mul_zero]
      · exact fun hnot ↦ absurd hb hnot
    · have hb0 : D.coeff (p1Point b) = 0 := by
        by_contra hne; exact hb (Finset.mem_preimage.mpr (WeilDivisor.mem_support_iff.mpr hne))
      rw [hb0]; exact Finset.sum_eq_zero fun a ha ↦ by
        rw [Place.ord_zpow,
          ord_p1X_sub_C_p1Point_of_ne (fun hba ↦ by rw [hba] at hb; exact hb ha), mul_zero]

end PartialFractionsAndExactness

section BranchData

/-- Abstract branch data for a branched covering of `ℙ¹` (`NGADE.tex`, Section 2.1, Definition
and equation `\label{Rie-Hur}`). -/
@[ext]
structure AbstractBranchData where
  /-- Degree `d ≥ 2` of the covering. -/
  degree : ℕ
  two_le_degree : 2 ≤ degree
  /-- Number `n ≥ 1` of branch points. -/
  branchCount : ℕ
  one_le_branchCount : 1 ≤ branchCount
  /-- Fiber cardinality `k_i ≥ 1` over the `i`-th branch point. -/
  fiberSizes : Fin branchCount → ℕ
  one_le_fiberSizes : ∀ i, 1 ≤ fiberSizes i
  /-- Ramification indices `e_{i,1}, ..., e_{i,k_i}` over the `i`-th branch point. -/
  partitions : (i : Fin branchCount) → Fin (fiberSizes i) → ℕ
  one_le_partitions : ∀ i j, 1 ≤ partitions i j
  exists_one_lt_partition : ∀ i, ∃ j, 1 < partitions i j
  sum_partitions : ∀ i, ∑ j, partitions i j = degree
  riemann_hurwitz : (∑ i, (fiberSizes i : ℤ)) = ((branchCount : ℤ) - 2) * (degree : ℤ) + 2

theorem AbstractBranchData.two_le_branchCount (D : AbstractBranchData) : 2 ≤ D.branchCount := by
  by_contra hlt
  have h1 : D.branchCount = 1 := by have := D.one_le_branchCount; omega
  have hrh := D.riemann_hurwitz; let i0 : Fin D.branchCount := ⟨0, by omega⟩
  have hle : (1 : ℤ) ≤ ∑ i, (D.fiberSizes i : ℤ) :=
    (Int.ofNat_le.mpr (D.one_le_fiberSizes i0)).trans
      (Finset.single_le_sum (fun i _ ↦ Int.natCast_nonneg _) (Finset.mem_univ i0))
  have hdeg := D.two_le_degree; nlinarith

/-- `Q` is a branch point of `φ : X ⟶ Y` if some point in `φ⁻¹(Q)` has ramification index `> 1`.
-/
def IsBranchPoint {C : Type*} [Field C] {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) : Prop :=
  ∃ P ∈ fiberPlaces φ Q, 1 < ramificationIndex φ P
@[simp, grind =] theorem isBranchPoint_iff {C : Type*} [Field C] {X Y : RegularProperCurveCat C}
    (φ : X ⟶ Y) (Q : Place C Y.toScheme.functionField) :
    IsBranchPoint φ Q ↔ ∃ P ∈ fiberPlaces φ Q, 1 < ramificationIndex φ P := Iff.rfl

/-- A morphism `φ : ℙ¹_C ⟶ ℙ¹_C` realizes `D : AbstractBranchData` when `φ.degree = D.degree`
and the branch points of `φ` are bijectively indexed by `i : Fin D.branchCount` with fiber
ramification partitions matching `D.partitions i`. -/
def AbstractBranchData.Realizes {C : Type*} [Field C] (D : AbstractBranchData)
    (φ : projectiveLineCurve C ⟶ projectiveLineCurve C) : Prop :=
  φ.degree = D.degree ∧
    ∃ (b : Fin D.branchCount → Place C (projectiveLineCurve C).toScheme.functionField),
      Function.Injective b ∧ (∀ Q, IsBranchPoint φ Q ↔ ∃ i, b i = Q) ∧
      ∀ i, ∃ (e : Fin (D.fiberSizes i) ≃ ↥(fiberPlaces φ (b i))),
        ∀ j, ramificationIndex φ (e j).1 = D.partitions i j
@[simp, grind =] theorem AbstractBranchData.realizes_iff {C : Type*} [Field C]
    (D : AbstractBranchData) (φ : projectiveLineCurve C ⟶ projectiveLineCurve C) :
    D.Realizes φ ↔
      φ.degree = D.degree ∧
        ∃ (b : Fin D.branchCount → Place C (projectiveLineCurve C).toScheme.functionField),
          Function.Injective b ∧ (∀ Q, IsBranchPoint φ Q ↔ ∃ i, b i = Q) ∧
          ∀ i, ∃ (e : Fin (D.fiberSizes i) ≃ ↥(fiberPlaces φ (b i))),
            ∀ j, ramificationIndex φ (e j).1 = D.partitions i j := Iff.rfl

/-- Abstract branch data `D` is realizable over `C` if some morphism `φ : ℙ¹_C ⟶ ℙ¹_C`
realizes `D`. -/
def AbstractBranchData.IsRealizable (C : Type*) [Field C] (D : AbstractBranchData) : Prop :=
  ∃ φ : projectiveLineCurve C ⟶ projectiveLineCurve C, D.Realizes φ
@[simp, grind =] theorem AbstractBranchData.isRealizable_iff (C : Type*) [Field C]
    (D : AbstractBranchData) :
    D.IsRealizable C ↔
      ∃ φ : projectiveLineCurve C ⟶ projectiveLineCurve C, D.Realizes φ := Iff.rfl

section BranchDataOfHom

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private def branchPointsFinsetGen {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) :
    Finset (Place C Y.toScheme.functionField) := by
  classical
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
  exact (Divisor.different C X.toScheme.functionField Y.isFunctionField).support.image
    (restrictPlace φ)

omit [IsAlgClosed C] in
private theorem coeff_different_gen {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) :
    let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
    have _ := φ.finiteDimensional_functionField
    have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
    (Divisor.different C X.toScheme.functionField Y.isFunctionField).coeff P =
      (ramificationIndex φ P : ℤ) - 1 := by
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
  have hd := (Divisor.coeff_different_add_one_eq_ramificationIdx_iff Y.isFunctionField P).mpr
    (Place.isTame_of_charZero C Y.toScheme.functionField P)
  rw [ramificationIndex_def]; omega

omit [IsAlgClosed C] in
private theorem mem_branchPointsFinsetGen_iff {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) :
    Q ∈ branchPointsFinsetGen φ ↔ IsBranchPoint φ Q := by
  classical
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
  rw [branchPointsFinsetGen, Finset.mem_image]; constructor
  · rintro ⟨P, hP, rfl⟩; have hpos := ramificationIndex_pos φ P
    refine ⟨P, (mem_fiberPlaces_iff φ _ P).mpr rfl, ?_⟩
    rw [WeilDivisor.mem_support_iff, coeff_different_gen φ P] at hP; omega
  · rintro ⟨P, hPQ, hram⟩; refine ⟨P, ?_, (mem_fiberPlaces_iff φ Q P).mp hPQ⟩
    rw [WeilDivisor.mem_support_iff, coeff_different_gen φ P]; omega

private theorem branchPointsFinsetGen_rh {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (hX : X.toScheme.genus C = 0) (hY : Y.toScheme.genus C = 0) :
    (∑ Q ∈ branchPointsFinsetGen φ, ((fiberPlaces φ Q).card : ℤ)) =
      ((branchPointsFinsetGen φ).card - 2 : ℤ) * (φ.degree : ℤ) + 2 := by
  classical
  let _ := φ.functionFieldAlgebra; have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have hsep := RegularProperCurveCat.Hom.IsSeparable.of_charZero φ
  have _ := hsep.algebra_isSeparable
  have hrh := φ.riemann_hurwitz (isIntegrallyClosedIn_curve X) (isIntegrallyClosedIn_curve Y) hsep
  rw [hX, hY, Nat.cast_zero, mul_zero, zero_sub,
    RegularProperCurveCat.Hom.relativeDegree_ramificationDivisor] at hrh
  have hR_sum :
      ∑ P ∈ (Divisor.different C X.toScheme.functionField Y.isFunctionField).support,
        (Divisor.different C X.toScheme.functionField Y.isFunctionField).coeff P =
      2 * (φ.degree : ℤ) - 2 := by
    have hdegR :
        Divisor.degree (Divisor.different C X.toScheme.functionField Y.isFunctionField) =
          ∑ P ∈ (Divisor.different C X.toScheme.functionField Y.isFunctionField).support,
            (Divisor.different C X.toScheme.functionField Y.isFunctionField).coeff P := by
      rw [Divisor.degree_eq_sum_support]
      exact Finset.sum_congr rfl fun P _ ↦ by rw [placeDegree_eq_one, Nat.cast_one, mul_one]; rfl
    rw [← hdegR]; omega
  have hsub : (Divisor.different C X.toScheme.functionField Y.isFunctionField).support ⊆
      (branchPointsFinsetGen φ).biUnion (fiberPlaces φ) := fun P hP ↦
    Finset.mem_biUnion.mpr ⟨restrictPlace φ P, Finset.mem_image_of_mem _ hP,
      (mem_fiberPlaces_iff φ _ P).mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (branchPointsFinsetGen φ : Set _) (fiberPlaces φ) :=
    fun Q₁ _ Q₂ _ hne ↦ Finset.disjoint_left.mpr fun P h₁ h₂ ↦
      hne (((mem_fiberPlaces_iff φ Q₁ P).mp h₁).symm.trans ((mem_fiberPlaces_iff φ Q₂ P).mp h₂))
  rw [Finset.sum_subset hsub (fun P _ hP ↦
      Classical.not_not.mp fun h ↦ hP (WeilDivisor.mem_support_iff.mpr h)),
    Finset.sum_biUnion hdisj] at hR_sum
  have hfib : ∀ Q ∈ branchPointsFinsetGen φ,
      ∑ P ∈ fiberPlaces φ Q,
        (Divisor.different C X.toScheme.functionField Y.isFunctionField).coeff P =
      (φ.degree : ℤ) - (fiberPlaces φ Q).card := fun Q _ ↦ by
    simp_rw [coeff_different_gen φ, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← Nat.cast_sum, sum_ramificationIndex_fiberPlaces_eq_degree]
  rw [Finset.sum_congr rfl hfib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hR_sum
  linarith

private def branchPointEquiv (φ : projectiveLineCurve C ⟶ projectiveLineCurve C) :
    Fin (branchPointsFinsetGen φ).card ≃ ↥(branchPointsFinsetGen φ) :=
  (Finset.equivFin (branchPointsFinsetGen φ)).symm

private def fiberPointEquiv (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
    (i : Fin (branchPointsFinsetGen φ).card) :
    Fin (fiberPlaces φ (branchPointEquiv φ i).1).card ≃
      ↥(fiberPlaces φ (branchPointEquiv φ i).1) :=
  (Finset.equivFin (fiberPlaces φ (branchPointEquiv φ i).1)).symm

/-- Extract the `AbstractBranchData` of a nonconstant morphism `φ : ℙ¹_C ⟶ ℙ¹_C`. -/
def branchDataOfHom (φ : projectiveLineCurve C ⟶ projectiveLineCurve C) (hdeg : 2 ≤ φ.degree) :
    AbstractBranchData where
  degree := φ.degree
  two_le_degree := hdeg
  branchCount := (branchPointsFinsetGen φ).card
  one_le_branchCount := by
    have hrh := branchPointsFinsetGen_rh φ genus_projectiveLineCurve genus_projectiveLineCurve
    by_contra h0; have hc : (branchPointsFinsetGen φ).card = 0 := by omega
    rw [hc, Finset.card_eq_zero.mp hc, Finset.sum_empty] at hrh; norm_num at hrh; omega
  fiberSizes := fun i ↦ (fiberPlaces φ (branchPointEquiv φ i).1).card
  one_le_fiberSizes := fun i ↦
    Finset.card_pos.mpr (fiberPlaces_nonempty φ (branchPointEquiv φ i).1)
  partitions := fun i j ↦ ramificationIndex φ (fiberPointEquiv φ i j).1
  one_le_partitions := fun i j ↦ ramificationIndex_pos φ (fiberPointEquiv φ i j).1
  exists_one_lt_partition := fun i ↦ by
    obtain ⟨P, hPQ, hram⟩ :=
      (mem_branchPointsFinsetGen_iff φ (branchPointEquiv φ i).1).mp (branchPointEquiv φ i).2
    exact ⟨(fiberPointEquiv φ i).symm ⟨P, hPQ⟩, by rw [Equiv.apply_symm_apply]; exact hram⟩
  sum_partitions := fun i ↦ by
    rw [Fintype.sum_equiv (fiberPointEquiv φ i) _ (fun P ↦ ramificationIndex φ P.1) (fun _ ↦ rfl),
      Finset.sum_coe_sort (fiberPlaces φ (branchPointEquiv φ i).1),
      sum_ramificationIndex_fiberPlaces_eq_degree]
  riemann_hurwitz := by
    rw [Fintype.sum_equiv (branchPointEquiv φ)
        (fun i ↦ ((fiberPlaces φ (branchPointEquiv φ i).1).card : ℤ))
        (fun Q : ↥(branchPointsFinsetGen φ) ↦ ((fiberPlaces φ (Q : Place C _)).card : ℤ))
        (fun _ ↦ rfl),
      Finset.sum_coe_sort _ (fun Q ↦ ((fiberPlaces φ Q).card : ℤ))]
    exact branchPointsFinsetGen_rh φ genus_projectiveLineCurve genus_projectiveLineCurve

theorem branchDataOfHom_realizes (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
    (hdeg : 2 ≤ φ.degree) : (branchDataOfHom φ hdeg).Realizes φ := by
  let eB := branchPointEquiv φ
  refine ⟨rfl, fun i ↦ (eB i).1, fun _ _ h ↦ eB.injective (Subtype.ext h), fun Q ↦ ?_,
    fun i ↦ ⟨fiberPointEquiv φ i, fun _ ↦ rfl⟩⟩
  rw [← mem_branchPointsFinsetGen_iff]
  exact ⟨fun hQ ↦ ⟨eB.symm ⟨Q, hQ⟩, congrArg Subtype.val (eB.apply_symm_apply ⟨Q, hQ⟩)⟩,
    fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2⟩

theorem branchDataOfHom_isRealizable (φ : projectiveLineCurve C ⟶ projectiveLineCurve C)
    (hdeg : 2 ≤ φ.degree) : (branchDataOfHom φ hdeg).IsRealizable C :=
  ⟨φ, branchDataOfHom_realizes φ hdeg⟩

end BranchDataOfHom

/-- Polynomial branch data: at least one branch point has a singleton fiber (`k_i = 1`). -/
def IsPolynomialBranchData (D : AbstractBranchData) : Prop := ∃ i, D.fiberSizes i = 1
@[simp, grind =] theorem isPolynomialBranchData_iff (D : AbstractBranchData) :
    IsPolynomialBranchData D ↔ ∃ i, D.fiberSizes i = 1 := Iff.rfl

/-- Laurent polynomial branch data: at least one branch point has fiber of size `2` (`k_i = 2`).
-/
def IsLaurentBranchData (D : AbstractBranchData) : Prop := ∃ i, D.fiberSizes i = 2
@[simp, grind =] theorem isLaurentBranchData_iff (D : AbstractBranchData) :
    IsLaurentBranchData D ↔ ∃ i, D.fiberSizes i = 2 := Iff.rfl

/-- The degree-`2` branch data `{{2}, {2}}` (`d = 2, n = 2`). -/
def branchDataTwoTwo : AbstractBranchData where
  degree := 2
  two_le_degree := le_rfl
  branchCount := 2
  one_le_branchCount := by decide
  fiberSizes := fun _ ↦ 1
  one_le_fiberSizes := fun _ ↦ le_rfl
  partitions := fun _ _ ↦ 2
  one_le_partitions := fun _ _ ↦ by decide
  exists_one_lt_partition := fun _ ↦ ⟨⟨0, by decide⟩, by decide⟩
  sum_partitions := fun _ ↦ by decide
  riemann_hurwitz := by decide

theorem branchDataTwoTwo_isPolynomial : IsPolynomialBranchData branchDataTwoTwo :=
  ⟨⟨0, by dsimp [branchDataTwoTwo]; decide⟩, rfl⟩

/-- The non-realizable degree-`4` branch data `{{3, 1}, {2, 2}, {2, 2}}` (`d = 4, n = 3`). -/
def branchDataFourThree : AbstractBranchData where
  degree := 4
  two_le_degree := by decide
  branchCount := 3
  one_le_branchCount := by decide
  fiberSizes := fun _ ↦ 2
  one_le_fiberSizes := fun _ ↦ by decide
  partitions := ![![3, 1], ![2, 2], ![2, 2]]
  one_le_partitions := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  exists_one_lt_partition := fun i ↦ by fin_cases i <;> exact ⟨0, by decide⟩
  sum_partitions := fun i ↦ by fin_cases i <;> decide
  riemann_hurwitz := by decide

theorem branchDataFourThree_isLaurent : IsLaurentBranchData branchDataFourThree :=
  ⟨⟨0, by dsimp [branchDataFourThree]; decide⟩, rfl⟩

section RealizabilityWitness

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
  have hmem : ∀ {x}, x ∈ φ.fieldRange ↔ p1EquivRatFunc C x ∈ (sqRatFuncAlgHom C).fieldRange := by
    intro x; constructor
    · rintro ⟨y, rfl⟩; exact ⟨p1EquivRatFunc C y, by
        change sqRatFuncAlgHom C (p1EquivRatFunc C y) = p1EquivRatFunc C
          ((p1EquivRatFunc C).symm (sqRatFuncAlgHom C (p1EquivRatFunc C y)))
        rw [AlgEquiv.apply_symm_apply]⟩
    · rintro ⟨z, hz⟩; refine ⟨(p1EquivRatFunc C).symm z, (p1EquivRatFunc C).injective ?_⟩
      change p1EquivRatFunc C ((p1EquivRatFunc C).symm (sqRatFuncAlgHom C
        (p1EquivRatFunc C ((p1EquivRatFunc C).symm z)))) = p1EquivRatFunc C x
      rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]; exact hz
  rw [Algebra.finrank_eq_of_equiv_equiv
    ({ toFun := fun x : φ.fieldRange ↦
         (⟨p1EquivRatFunc C x.1, hmem.mp x.2⟩ : (sqRatFuncAlgHom C).fieldRange)
       invFun := fun y ↦ ⟨(p1EquivRatFunc C).symm y.1,
         hmem.mpr (by simpa only [AlgEquiv.apply_symm_apply] using y.2)⟩
       left_inv := fun _ ↦ Subtype.ext (AlgEquiv.symm_apply_apply _ _)
       right_inv := fun _ ↦ Subtype.ext (AlgEquiv.apply_symm_apply _ _)
       map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
       map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) })
    (p1EquivRatFunc C).toRingEquiv (RingHom.ext fun _ ↦ rfl),
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivOfEq hrange).toRingEquiv
      (RingEquiv.refl (RatFunc C)) (RingHom.ext fun _ ↦ rfl),
    TauCeti.RatFunc.finrank_adjoin_X_pow]

private theorem sqP1Hom_fiber_singleton {C : Type*} [Field C] [IsAlgClosed C]
    {P Q : Place C (projectiveLineCurve C).toScheme.functionField}
    (hres : restrictPlace (sqP1Hom C) P = Q) (hram : ramificationIndex (sqP1Hom C) P = 2) :
    fiberPlaces (sqP1Hom C) Q = {P} := by
  classical
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨(mem_fiberPlaces_iff _ _ _).mpr hres, fun P' hP' ↦ ?_⟩; by_contra hne
  have hsum := sum_ramificationIndex_fiberPlaces_eq_degree (sqP1Hom C) Q
  rw [sqP1Hom_degree C] at hsum
  have hle : ∑ x ∈ {P, P'}, ramificationIndex (sqP1Hom C) x ≤
      ∑ x ∈ fiberPlaces (sqP1Hom C) Q, ramificationIndex (sqP1Hom C) x :=
    Finset.sum_le_sum_of_subset fun x hx ↦ (Finset.mem_insert.mp hx).elim
      (fun h ↦ h ▸ (mem_fiberPlaces_iff _ _ _).mpr hres) (fun h ↦ Finset.mem_singleton.mp h ▸ hP')
  rw [Finset.sum_pair (Ne.symm hne), hram] at hle
  have hpos := ramificationIndex_pos (sqP1Hom C) P'; omega

private def sqP1Hom_fiberEquiv {C : Type*} [Field C]
    {P Q : Place C (projectiveLineCurve C).toScheme.functionField}
    (hfib : fiberPlaces (sqP1Hom C) Q = {P}) :
    Fin 1 ≃ ↥(fiberPlaces (sqP1Hom C) Q) where
  toFun := fun _ ↦ ⟨P, hfib ▸ Finset.mem_singleton_self _⟩
  invFun := fun _ ↦ 0; left_inv := fun j ↦ by fin_cases j; rfl
  right_inv := fun ⟨R, hR⟩ ↦ Subtype.ext (by rw [hfib, Finset.mem_singleton] at hR; exact hR.symm)

/-- Concrete realizability witness for `{{2}, {2}}` via the squaring map `x ↦ x^2` on `ℙ¹_C`. -/
theorem branchDataTwoTwo_isRealizable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C] :
    branchDataTwoTwo.IsRealizable C := by
  have hfn : (sqP1Hom C).hom.functionFieldAlgHom C (p1X C) = p1X C ^ 2 := by
    rw [sqP1Hom, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    change (p1EquivRatFunc C).symm (sqRatFuncAlgHom C (p1EquivRatFunc C (p1X C))) = _
    rw [p1EquivRatFunc_p1X, sqRatFuncAlgHom_X, ← p1OfRatFunc_def, p1OfRatFunc_pow, p1OfRatFunc_X]
  have hp0 : restrictPlace (sqP1Hom C) (p1Point (0 : C)) = p1Point (0 : C) ∧
      ramificationIndex (sqP1Hom C) (p1Point (0 : C)) = 2 := by
    have hord := ord_pullback_eq (sqP1Hom C) (p1Point (0 : C)) (p1X C)
    rw [hfn, Place.ord_pow, ord_p1X_p1Point_zero, mul_one] at hord
    have hp : (0 : ℤ) ≤ ramificationIndex (sqP1Hom C) (p1Point (0 : C)) := Int.natCast_nonneg _
    have hpos : 0 < (restrictPlace (sqP1Hom C) (p1Point (0 : C))).ord (p1X C) := by
      by_contra hle; rw [not_lt] at hle; have := mul_nonpos_of_nonneg_of_nonpos hp hle; omega
    have hr : restrictPlace (sqP1Hom C) (p1Point (0 : C)) = p1Point (0 : C) := by
      by_contra hne; by_cases hinf : restrictPlace (sqP1Hom C) (p1Point (0 : C)) = p1Infty C
      · rw [hinf, ord_p1X_p1Infty] at hpos; omega
      · rw [ord_p1X_ne hne hinf] at hpos; omega
    rw [hr, ord_p1X_p1Point_zero, mul_one] at hord; exact ⟨hr, by omega⟩
  have hpinf : restrictPlace (sqP1Hom C) (p1Infty C) = p1Infty C ∧
      ramificationIndex (sqP1Hom C) (p1Infty C) = 2 := by
    have hord := ord_pullback_eq (sqP1Hom C) (p1Infty C) (p1X C)
    rw [hfn, Place.ord_pow, ord_p1X_p1Infty] at hord
    have hp : (0 : ℤ) ≤ ramificationIndex (sqP1Hom C) (p1Infty C) := Int.natCast_nonneg _
    have hneg : (restrictPlace (sqP1Hom C) (p1Infty C)).ord (p1X C) < 0 := by
      by_contra hge; rw [not_lt] at hge; have := mul_nonneg hp hge; omega
    have hr : restrictPlace (sqP1Hom C) (p1Infty C) = p1Infty C := by
      rcases eq_p1Infty_or_exists_eq_p1Point (restrictPlace (sqP1Hom C) (p1Infty C)) with
        h | ⟨a, ha⟩
      · exact h
      · rw [ha] at hneg; by_cases ha0 : a = 0
        · subst ha0; rw [ord_p1X_p1Point_zero] at hneg; omega
        · rw [ord_p1X_p1Point_of_ne_zero ha0] at hneg; omega
    rw [hr, ord_p1X_p1Infty] at hord; exact ⟨hr, by omega⟩
  have hpa : ∀ a : C, a ≠ 0 → ramificationIndex (sqP1Hom C) (p1Point a) = 1 := fun a ha ↦ by
    have hfn_sub : (sqP1Hom C).hom.functionFieldAlgHom C (p1X C - algebraMap C _ (a ^ 2)) =
        (p1X C - algebraMap C _ a) * (p1X C + algebraMap C _ a) := by
      rw [map_sub, AlgHom.commutes, hfn, map_pow]; ring
    have hord := ord_pullback_eq (sqP1Hom C) (p1Point a) (p1X C - algebraMap C _ (a ^ 2))
    have hsum : p1X C + algebraMap C _ a = p1X C - algebraMap C _ (-a) := by
      rw [map_neg, sub_neg_eq_add]
    rw [hfn_sub, (p1Point a).ord_mul (p1X_sub_C_ne_zero a) (hsum ▸ p1X_sub_C_ne_zero (-a)),
      ord_p1X_sub_C_p1Point a, hsum, ord_p1X_sub_C_p1Point_of_ne (fun h ↦ ha <|
        (mul_eq_zero.mp (by linear_combination h : (2 : C) * a = 0)).resolve_left two_ne_zero),
      add_zero] at hord
    exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp ⟨_, hord⟩)
  let b : Fin branchDataTwoTwo.branchCount →
      Place C (projectiveLineCurve C).toScheme.functionField :=
    fun i ↦ if i.1 = 0 then p1Point 0 else p1Infty C
  refine ⟨sqP1Hom C, sqP1Hom_degree C, b, fun i j h ↦ ?_, fun Q ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [b] at h
    all_goals first | rfl | exact absurd h (p1Point_ne_p1Infty 0) |
      exact absurd h (p1Infty_ne_p1Point 0)
  · constructor
    · rintro ⟨P, hPQ, hram⟩; rcases eq_p1Infty_or_exists_eq_p1Point P with rfl | ⟨a, rfl⟩
      · exact ⟨⟨1, by dsimp [branchDataTwoTwo]; decide⟩,
          by rw [← (mem_fiberPlaces_iff _ _ _).mp hPQ, hpinf.1]; rfl⟩
      · by_cases ha0 : a = 0
        · subst ha0; exact ⟨⟨0, by dsimp [branchDataTwoTwo]; decide⟩,
            by rw [← (mem_fiberPlaces_iff _ _ _).mp hPQ, hp0.1]; rfl⟩
        · have := hpa a ha0; omega
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨p1Point 0, (mem_fiberPlaces_iff _ _ _).mpr hp0.1, by simp [hp0.2]⟩
      · exact ⟨p1Infty C, (mem_fiberPlaces_iff _ _ _).mpr hpinf.1, by simp [hpinf.2]⟩
  · fin_cases i
    · exact ⟨(Equiv.cast rfl).trans (sqP1Hom_fiberEquiv (sqP1Hom_fiber_singleton hp0.1 hp0.2)),
        fun _ ↦ hp0.2⟩
    · exact ⟨(Equiv.cast rfl).trans
        (sqP1Hom_fiberEquiv (sqP1Hom_fiber_singleton hpinf.1 hpinf.2)), fun _ ↦ hpinf.2⟩

end RealizabilityWitness

end BranchData

end Papers.arxiv_2408_00302
