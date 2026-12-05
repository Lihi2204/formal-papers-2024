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

public import PaperLib.AlgebraicGeometry.Curves.FiniteMorphism
public import PaperLib.FieldTheory.FunctionField.KaehlerDivisor
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
public import TauCeti.RingTheory.Kaehler.MapSemilinear

import TauCeti.FieldTheory.FunctionField.Differential.Independence
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental

/-!
# Core Definitions for New and General Type Meromorphic 1-Forms on Curves

This module sets up the shared definitions and API lemmas on canonical curve and Kähler-differential
carriers for the formalization of *New and General Type Meromorphic $1$-forms on Curves*
(`arXiv:2408.00302`):

1. Function-field divisor, local order, residue, and pole-bounded space `Ω(D)` for Kähler
   differentials `ω : Ω[X.toScheme.functionField⁄C]` on a regular proper curve `X` over an
   algebraically closed field `C` of characteristic zero.
2. Pullback `pullbackDifferential φ η` along a dominant curve morphism `φ : X ⟶ Y`, fiber places,
   ramification indices, and the degree-ramification sum formula.
3. Classification of pairs `(X, ω)`: exact, exponential, Weierstrass, and general type, together
   with `IsOld` and `IsNew`, zero/pole counting sets, elliptic/hyperelliptic curve predicates, and
   the divisor-exclusion set `hurwitzSet n = 𝔇(n)`.

## Source correspondence

* `NGADE.tex` Section 1 (`\label{Intro}`, lines 67–85): definitions of pairs `(X, ω)`, exact,
  exponential, Weierstrass, and general type, and new vs. old differentials.
* `NGADE.tex` Section 3 (`\label{gen-type-equ}`, line 269): pullback of pairs `(X, ω) →^φ (Y, η)`.
* `NGADE.tex` Section 4.1 (line 373): `𝔇(n)` (`hurwitzSet n`).
* `NGADE.tex` Section 4.2 (line 499): `Ω(D)` (`omegaDivisor`).
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential
open scoped PaperLib.AlgebraicGeometry.Curves

namespace TauCeti.AlgebraicGeometry.RegularProperCurveCat

/-- Alias for `PaperLib.AlgebraicGeometry.Curves.isFunctionField`. -/
abbrev isFunctionField := @PaperLib.AlgebraicGeometry.Curves.isFunctionField
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField`. -/
abbrev genus_toScheme_eq_genus_functionField :=
  @PaperLib.AlgebraicGeometry.Curves.genus_toScheme_eq_genus_functionField
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve`. -/
abbrev projectiveLineCurve (k : Type*) [Field k] : RegularProperCurveCat k :=
  PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve k
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve_toScheme`. -/
@[simp] theorem projectiveLineCurve_toScheme (k : Type*) [Field k] :
    (projectiveLineCurve k).toScheme = projectiveLine k :=
  PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve_toScheme
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve`. -/
theorem genus_projectiveLineCurve {k : Type*} [Field k] :
    (projectiveLineCurve k).toScheme.genus k = 0 :=
  PaperLib.AlgebraicGeometry.Curves.genus_projectiveLineCurve

namespace Hom

/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id`. -/
abbrev functionFieldAlgHom_id := @PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_id
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp`. -/
abbrev functionFieldAlgHom_comp := @PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgHom_comp
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra`. -/
abbrev functionFieldAlgebra := @PaperLib.AlgebraicGeometry.Curves.Hom.functionFieldAlgebra
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply`. -/
abbrev algebraMap_functionFieldAlgebra_apply :=
  @PaperLib.AlgebraicGeometry.Curves.Hom.algebraMap_functionFieldAlgebra_apply
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.isScalarTower_functionField`. -/
abbrev isScalarTower_functionField :=
  @PaperLib.AlgebraicGeometry.Curves.Hom.isScalarTower_functionField
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.finiteDimensional_functionField`. -/
abbrev finiteDimensional_functionField :=
  @PaperLib.AlgebraicGeometry.Curves.Hom.finiteDimensional_functionField
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree`. -/
abbrev degree {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y) : ℕ :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_def`. -/
theorem degree_def {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y) :
    degree f = Module.finrank (f.hom.functionFieldAlgHom k).fieldRange X.toScheme.functionField :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_def f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_eq_finrank_toAlgebra`. -/
theorem degree_eq_finrank_toAlgebra {k : Type*} [Field k] {X Y : RegularProperCurveCat k}
    (f : X ⟶ Y) :
    let _ := functionFieldAlgebra f
    degree f = Module.finrank Y.toScheme.functionField X.toScheme.functionField :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_eq_finrank_toAlgebra f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_id`. -/
@[simp] theorem degree_id {k : Type*} [Field k] (X : RegularProperCurveCat k) :
    degree (𝟙 X : X ⟶ X) = 1 :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_id X
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos`. -/
theorem degree_pos {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y) :
    0 < degree f :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_pos f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_comp`. -/
theorem degree_comp {k : Type*} [Field k] {X Y Z : RegularProperCurveCat k}
    (f : X ⟶ Y) (g : Y ⟶ Z) : degree (f ≫ g) = degree f * degree g :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_comp f g
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.degree_iso`. -/
@[simp] theorem degree_iso {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (e : X ≅ Y) :
    degree e.hom = 1 :=
  PaperLib.AlgebraicGeometry.Curves.Hom.degree_iso e
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable`. -/
abbrev IsSeparable {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y) : Prop :=
  PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.algebra_isSeparable`. -/
theorem IsSeparable.algebra_isSeparable {k : Type*} [Field k] {X Y : RegularProperCurveCat k}
    {f : X ⟶ Y} (hf : IsSeparable f) :
    let _ := functionFieldAlgebra f
    Algebra.IsSeparable Y.toScheme.functionField X.toScheme.functionField :=
  PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.algebra_isSeparable hf
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.comp`. -/
theorem IsSeparable.comp {k : Type*} [Field k] {X Y Z : RegularProperCurveCat k}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsSeparable f) (hg : IsSeparable g) :
    IsSeparable (f ≫ g) :=
  PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.comp hf hg
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero`. -/
theorem IsSeparable.of_charZero {k : Type*} [Field k] [CharZero k]
    {X Y : RegularProperCurveCat k} (f : X ⟶ Y) : IsSeparable f :=
  PaperLib.AlgebraicGeometry.Curves.Hom.IsSeparable.of_charZero f
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz`. -/
theorem riemann_hurwitz {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    2 * (X.toScheme.genus k : ℤ) - 2 =
      degree f * (2 * (Y.toScheme.genus k : ℤ) - 2) +
        SchemeWeilDivisor.relativeDegree
          (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
          (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor f hf) :=
  PaperLib.AlgebraicGeometry.Curves.Hom.riemann_hurwitz f hX hY hf
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.relativeDegree_ramificationDivisor`. -/
theorem relativeDegree_ramificationDivisor {k : Type*} [Field k] {X Y : RegularProperCurveCat k}
    (f : X ⟶ Y) (hf : IsSeparable f) :
    let _ := functionFieldAlgebra f; have _ := isScalarTower_functionField f
    have _ := finiteDimensional_functionField f; have _ := hf.algebra_isSeparable
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
        (PaperLib.AlgebraicGeometry.Curves.Hom.ramificationDivisor f hf) =
      Divisor.degree (Divisor.different k X.toScheme.functionField (isFunctionField Y)) :=
  PaperLib.AlgebraicGeometry.Curves.Hom.relativeDegree_ramificationDivisor f hf
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.relativeDegree_tameRamificationDivisor`. -/
theorem relativeDegree_tameRamificationDivisor {k : Type*} [Field k]
    {X Y : RegularProperCurveCat k} (f : X ⟶ Y) (hf : IsSeparable f) :
    let _ := functionFieldAlgebra f; have _ := isScalarTower_functionField f
    have _ := finiteDimensional_functionField f; have _ := hf.algebra_isSeparable
    SchemeWeilDivisor.relativeDegree (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
        (PaperLib.AlgebraicGeometry.Curves.Hom.tameRamificationDivisor f hf) =
      Divisor.degree (Divisor.tameDifferent k X.toScheme.functionField (isFunctionField Y)) :=
  PaperLib.AlgebraicGeometry.Curves.Hom.relativeDegree_tameRamificationDivisor f hf
/-- Alias for
`PaperLib.AlgebraicGeometry.Curves.Hom.two_mul_genus_sub_two_eq_tameRamificationDivisor_iff`. -/
theorem two_mul_genus_sub_two_eq_tameRamificationDivisor_iff {k : Type*} [Field k]
    {X Y : RegularProperCurveCat k} (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    let _ := functionFieldAlgebra f; have _ := isScalarTower_functionField f
    have _ := finiteDimensional_functionField f; have _ := hf.algebra_isSeparable
    2 * (X.toScheme.genus k : ℤ) - 2 =
        degree f * (2 * (Y.toScheme.genus k : ℤ) - 2) +
          SchemeWeilDivisor.relativeDegree
            (X.toScheme ↘ _root_.AlgebraicGeometry.Spec (.of k))
            (PaperLib.AlgebraicGeometry.Curves.Hom.tameRamificationDivisor f hf) ↔
      ∀ P : Place k X.toScheme.functionField, Place.IsTame k Y.toScheme.functionField P :=
  PaperLib.AlgebraicGeometry.Curves.Hom.two_mul_genus_sub_two_eq_tameRamificationDivisor_iff
    f hX hY hf
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.genus_le_genus`. -/
theorem genus_le_genus {k : Type*} [Field k] {X Y : RegularProperCurveCat k} (f : X ⟶ Y)
    (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f) :
    Y.toScheme.genus k ≤ X.toScheme.genus k :=
  PaperLib.AlgebraicGeometry.Curves.Hom.genus_le_genus f hX hY hf
/-- Alias for `PaperLib.AlgebraicGeometry.Curves.Hom.genus_eq_zero_of_genus_eq_zero`. -/
theorem genus_eq_zero_of_genus_eq_zero {k : Type*} [Field k] {X Y : RegularProperCurveCat k}
    (f : X ⟶ Y) (hX : IsIntegrallyClosedIn k X.toScheme.functionField)
    (hY : IsIntegrallyClosedIn k Y.toScheme.functionField) (hf : IsSeparable f)
    (hgX : X.toScheme.genus k = 0) : Y.toScheme.genus k = 0 :=
  PaperLib.AlgebraicGeometry.Curves.Hom.genus_eq_zero_of_genus_eq_zero f hX hY hf hgX

end Hom

end TauCeti.AlgebraicGeometry.RegularProperCurveCat

namespace Papers.arxiv_2408_00302

section CurveBase

variable {C : Type*} [Field C] [IsAlgClosed C]

/-- Over an algebraically closed base field `C`, `C` is integrally closed in the function field of
any regular proper curve `X`. -/
theorem isIntegrallyClosedIn_curve (X : RegularProperCurveCat C) :
    IsIntegrallyClosedIn C X.toScheme.functionField :=
  isIntegrallyClosedIn_of_isAlgClosed

/-- Every place of the function field of a regular proper curve over an algebraically closed field
`C` has degree `1`. -/
theorem placeDegree_eq_one (X : RegularProperCurveCat C)
    (P : Place C X.toScheme.functionField) : P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField X.isFunctionField

end CurveBase

section CurveAPI

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

/-- The canonical divisor `div(ω)` of a nonzero meromorphic 1-form `ω` on `X`. -/
def kdiv {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) :
    Divisor C X.toScheme.functionField :=
  kaehlerDivisor X.isFunctionField (isIntegrallyClosedIn_curve X) hω

/-- Definitional formula for `kdiv`. -/
theorem kdiv_def {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) :
    kdiv hω = kaehlerDivisor X.isFunctionField (isIntegrallyClosedIn_curve X) hω := by
  rw [kdiv]

/-- The local order `ord_P(ω)` of a nonzero meromorphic 1-form `ω` at a place `P` of `X`. -/
def kord {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (P : Place C X.toScheme.functionField) : ℤ :=
  kaehlerOrder X.isFunctionField (isIntegrallyClosedIn_curve X) hω P

/-- Definitional formula for `kord`. -/
theorem kord_def {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (P : Place C X.toScheme.functionField) :
    kord hω P = kaehlerOrder X.isFunctionField (isIntegrallyClosedIn_curve X) hω P := by
  rw [kord]

/-- Coefficient of `kdiv hω` at `P` equals `kord hω P`. -/
@[simp, grind =]
theorem coeff_kdiv {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (P : Place C X.toScheme.functionField) : (kdiv hω).coeff P = kord hω P := by
  rw [kdiv_def, kord_def, coeff_kaehlerDivisor]

/-- Order invariance under replacing `ω` with an equal differential. -/
theorem kord_congr {X : RegularProperCurveCat C} {ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]}
    (h : ω₁ = ω₂) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) (P : Place C X.toScheme.functionField) :
    kord hω₁ P = kord hω₂ P := by
  subst h; rfl

/-- Divisor invariance under replacing `ω` with an equal differential. -/
theorem kdiv_congr {X : RegularProperCurveCat C} {ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]}
    (h : ω₁ = ω₂) (hω₁ : ω₁ ≠ 0) (hω₂ : ω₂ ≠ 0) :
    kdiv hω₁ = kdiv hω₂ := by
  subst h; rfl

/-- Degree of `kdiv hω` is `2 g(X) - 2`. -/
@[simp, grind =]
theorem degree_kdiv {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) :
    Divisor.degree (kdiv hω) = 2 * (X.toScheme.genus C : ℤ) - 2 := by
  rw [kdiv_def, degree_kaehlerDivisor,
    X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]

/-- Scaling a nonzero differential by a unit `z` of the function field adds `div(z)`. -/
theorem kdiv_smul {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) (z : X.toScheme.functionFieldˣ) :
    kdiv (smul_ne_zero z.ne_zero hω) =
      Divisor.principal X.isFunctionField z + kdiv hω := by
  rw [kdiv_def, kdiv_def, kaehlerDivisor_smul]

/-- Scaling a nonzero differential by a nonzero constant `c : Cˣ` preserves `div(ω)`. -/
@[simp, grind =]
theorem kdiv_smul_const {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) (c : Cˣ)
    (hcω : algebraMap C X.toScheme.functionField (c : C) • ω ≠ 0 :=
      smul_ne_zero ((map_ne_zero _).mpr c.ne_zero) hω) :
    kdiv hcω = kdiv hω := by
  let uc : X.toScheme.functionFieldˣ := Units.map (algebraMap C X.toScheme.functionField) c
  have hpri : Divisor.principal X.isFunctionField uc = 0 := by
    ext P
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zero]
    exact P.ord_algebraMap (c : C)
  have hcongr := kdiv_congr (show algebraMap C X.toScheme.functionField (c : C) • ω =
    (uc : X.toScheme.functionField) • ω from rfl) hcω (smul_ne_zero uc.ne_zero hω)
  rw [hcongr, kdiv_smul hω uc, hpri, zero_add]

/-- Scaling a nonzero differential by a nonzero constant `c : Cˣ` preserves `kord`. -/
@[simp, grind =]
theorem kord_smul_const {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) (c : Cˣ) (P : Place C X.toScheme.functionField)
    (hcω : algebraMap C X.toScheme.functionField (c : C) • ω ≠ 0 :=
      smul_ne_zero ((map_ne_zero _).mpr c.ne_zero) hω) :
    kord hcω P = kord hω P := by
  rw [← coeff_kdiv, kdiv_smul_const hω c hcω, coeff_kdiv]

/-- The residue `res_P(ω)` of a meromorphic 1-form `ω` at a place `P` of `X`. -/
def kres {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (ω : Ω[X.toScheme.functionField⁄C]) : C :=
  P.kaehlerResidueOfPerfectField (placeDegree_eq_one X P) X.isFunctionField ω

/-- Definitional formula for `kres`. -/
theorem kres_def {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    kres P ω = P.kaehlerResidueOfPerfectField (placeDegree_eq_one X P) X.isFunctionField ω := by
  rw [kres]

@[simp, grind =]
theorem kres_zero {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField) :
    kres P (0 : Ω[X.toScheme.functionField⁄C]) = 0 := by
  rw [kres_def, map_zero]

@[simp, grind =]
theorem kres_add {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]) :
    kres P (ω₁ + ω₂) = kres P ω₁ + kres P ω₂ := by
  rw [kres_def, kres_def, kres_def, Place.kaehlerResidueOfPerfectField_add]

@[simp, grind =]
theorem kres_neg {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    kres P (-ω) = -kres P ω := by
  rw [kres_def, kres_def, map_neg]

@[simp, grind =]
theorem kres_sub {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (ω₁ ω₂ : Ω[X.toScheme.functionField⁄C]) :
    kres P (ω₁ - ω₂) = kres P ω₁ - kres P ω₂ := by
  rw [kres_def, kres_def, kres_def, map_sub]

@[grind =]
theorem kres_smul_const {X : RegularProperCurveCat C} (P : Place C X.toScheme.functionField)
    (c : C) (ω : Ω[X.toScheme.functionField⁄C]) :
    kres P (algebraMap C X.toScheme.functionField c • ω) = c * kres P ω := by
  rw [kres_def, kres_def, Place.kaehlerResidueOfPerfectField_smul_algebraMap]

/-- Regular differentials (`0 ≤ kord hω P`) have zero residue at `P`. -/
theorem kres_eq_zero_of_nonneg_kord {X : RegularProperCurveCat C}
    {P : Place C X.toScheme.functionField} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hord : 0 ≤ kord hω P) : kres P ω = 0 := by
  rw [kord_def] at hord
  rw [kres_def]
  exact P.kaehlerResidueOfPerfectField_eq_zero_of_nonneg_order (placeDegree_eq_one X P)
    X.isFunctionField (isIntegrallyClosedIn_curve X) hω hord

/-- Simple poles (`kord hω P = -1`) have nonzero residue at `P`. -/
theorem kres_ne_zero_of_kord_eq_neg_one {X : RegularProperCurveCat C}
    {P : Place C X.toScheme.functionField} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hord : kord hω P = -1) : kres P ω ≠ 0 := by
  rw [kord_def] at hord
  rw [kres_def]
  exact P.kaehlerResidueOfPerfectField_ne_zero_of_order_eq_neg_one (placeDegree_eq_one X P)
    X.isFunctionField (isIntegrallyClosedIn_curve X) hω hord

/-- If `kres P ω ≠ 0`, then `ω` has a pole at `P` (`kord hω P < 0`). -/
theorem kord_neg_of_kres_ne_zero {X : RegularProperCurveCat C}
    {P : Place C X.toScheme.functionField} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0)
    (hres : kres P ω ≠ 0) : kord hω P < 0 := by
  by_contra hge
  push Not at hge
  exact hres (kres_eq_zero_of_nonneg_kord hω hge)

/-- Residue theorem on `X`: the finite sum of residues of `ω` over all places vanishes. -/
theorem finsum_kres_eq_zero {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) :
    ∑ᶠ P : Place C X.toScheme.functionField, kres P ω = 0 := by
  simpa only [kres_def] using
    finsum_kaehlerResidueOfPerfectField_eq_zero X.isFunctionField ω

/-- A 1-form `ω` is holomorphic on `X` (`0 ≤ kord hω P` at every place `P`, or `ω = 0`). -/
def IsHolomorphic {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ∀ hω : ω ≠ 0, ∀ P : Place C X.toScheme.functionField, 0 ≤ kord hω P

@[simp, grind =]
theorem isHolomorphic_iff {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    IsHolomorphic ω ↔ ∀ hω : ω ≠ 0, ∀ P : Place C X.toScheme.functionField, 0 ≤ kord hω P :=
  Iff.rfl

/-- The `C`-subspace `Ω(D)` of meromorphic 1-forms on `X` with `div(ω) ≥ -D`. -/
def omegaDivisor (X : RegularProperCurveCat C) (D : Divisor C X.toScheme.functionField) :
    Submodule C Ω[X.toScheme.functionField⁄C] :=
  kaehlerOmegaDivisor X.isFunctionField (isIntegrallyClosedIn_curve X) D

/-- Definitional formula for `omegaDivisor`. -/
theorem omegaDivisor_def (X : RegularProperCurveCat C) (D : Divisor C X.toScheme.functionField) :
    omegaDivisor X D = kaehlerOmegaDivisor X.isFunctionField (isIntegrallyClosedIn_curve X) D := by
  rw [omegaDivisor]

@[simp, grind =]
theorem mem_omegaDivisor_iff {X : RegularProperCurveCat C}
    {D : Divisor C X.toScheme.functionField} {ω : Ω[X.toScheme.functionField⁄C]} :
    ω ∈ omegaDivisor X D ↔ ∀ hω : ω ≠ 0, -D ≤ kdiv hω := by
  rw [omegaDivisor_def, mem_kaehlerOmegaDivisor_iff]
  simp only [kdiv_def]

/-- `C`-dimension of `Ω(D)` for a strictly positive divisor `D > 0` on `X`. -/
theorem finrank_omegaDivisor_of_pos {X : RegularProperCurveCat C}
    {D : Divisor C X.toScheme.functionField} (hD : 0 < D) :
    (Module.finrank C ↥(omegaDivisor X D) : ℤ) =
      Divisor.degree D + (X.toScheme.genus C : ℤ) - 1 := by
  rw [omegaDivisor_def, finrank_kaehlerOmegaDivisor_of_pos _ _ hD,
    X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]

/-- `C`-dimension of `Ω(0)` equals the genus `g(X)`. -/
@[simp]
theorem finrank_omegaDivisor_zero (X : RegularProperCurveCat C) :
    Module.finrank C ↥(omegaDivisor X 0) = X.toScheme.genus C := by
  rw [omegaDivisor_def, finrank_kaehlerOmegaDivisor_zero,
    X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]

/-- Finite set of places where a nonzero 1-form `ω` has a zero (`0 < kord hω P`). -/
def zerosFinset {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) :
    Finset (Place C X.toScheme.functionField) :=
  (kdiv hω).support.filter fun P ↦ 0 < kord hω P

@[simp, grind =]
theorem mem_zerosFinset_iff {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    P ∈ zerosFinset hω ↔ 0 < kord hω P := by
  rw [zerosFinset, Finset.mem_filter, WeilDivisor.mem_support_iff, coeff_kdiv]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_gt h, h⟩⟩

/-- Finite set of places where a nonzero 1-form `ω` has a simple pole (`kord hω P = -1`). -/
def simplePolesFinset {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) : Finset (Place C X.toScheme.functionField) :=
  (kdiv hω).support.filter fun P ↦ kord hω P = -1

@[simp, grind =]
theorem mem_simplePolesFinset_iff {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    P ∈ simplePolesFinset hω ↔ kord hω P = -1 := by
  rw [simplePolesFinset, Finset.mem_filter, WeilDivisor.mem_support_iff, coeff_kdiv]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Finite set of places where a nonzero 1-form `ω` has a pole of order at least `2`. -/
def higherPolesFinset {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) : Finset (Place C X.toScheme.functionField) :=
  (kdiv hω).support.filter fun P ↦ kord hω P ≤ -2

@[simp, grind =]
theorem mem_higherPolesFinset_iff {X : RegularProperCurveCat C}
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    P ∈ higherPolesFinset hω ↔ kord hω P ≤ -2 := by
  rw [higherPolesFinset, Finset.mem_filter, WeilDivisor.mem_support_iff, coeff_kdiv]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩

/-- Finite set of all poles of a nonzero 1-form `ω` (`kord hω P < 0`). -/
def polesFinset {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) :
    Finset (Place C X.toScheme.functionField) :=
  (kdiv hω).support.filter fun P ↦ kord hω P < 0

@[simp, grind =]
theorem mem_polesFinset_iff {X : RegularProperCurveCat C} {ω : Ω[X.toScheme.functionField⁄C]}
    (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    P ∈ polesFinset hω ↔ kord hω P < 0 := by
  rw [polesFinset, Finset.mem_filter, WeilDivisor.mem_support_iff, coeff_kdiv]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne_of_lt h, h⟩⟩

/-- Finite set of places where a 1-form `ω` has nonzero residue (`kres P ω ≠ 0`). -/
def nonzeroResFinset {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    Finset (Place C X.toScheme.functionField) :=
  (finite_support_kaehlerResidueOfPerfectField X.isFunctionField ω).toFinset

@[simp, grind =]
theorem mem_nonzeroResFinset_iff {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) (P : Place C X.toScheme.functionField) :
    P ∈ nonzeroResFinset ω ↔ kres P ω ≠ 0 := by
  rw [nonzeroResFinset, Set.Finite.mem_toFinset, Function.mem_support, kres_def]

/-- Sum of `kres` over `nonzeroResFinset ω` equals `0`. -/
theorem sum_kres_nonzeroResFinset {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) :
    ∑ P ∈ nonzeroResFinset ω, kres P ω = 0 := by
  have hfin := finsum_kres_eq_zero ω
  rw [finsum_eq_sum_of_support_subset _ (fun P hP ↦ by
    rwa [Finset.mem_coe, mem_nonzeroResFinset_iff])] at hfin
  exact hfin

end CurveAPI

section PullbackDef

variable {C : Type*} [Field C]

/-- Pullback `φ^* η` of a Kähler 1-form along a dominant morphism `φ : X ⟶ Y` of curves. -/
def pullbackDifferential {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η : Ω[Y.toScheme.functionField⁄C]) : Ω[X.toScheme.functionField⁄C] :=
  KaehlerDifferential.mapSemilinear (φ.hom.functionFieldAlgHom C) η

/-- Definitional formula for `pullbackDifferential`. -/
theorem pullbackDifferential_def {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ η =
      KaehlerDifferential.mapSemilinear (φ.hom.functionFieldAlgHom C) η := by
  rw [pullbackDifferential]

/-- Bridge expressing `pullbackDifferential φ η` as `KaehlerDifferential.map`. -/
theorem pullbackDifferential_eq_map {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η : Ω[Y.toScheme.functionField⁄C]) :
    let _ := φ.functionFieldAlgebra
    have _ := φ.isScalarTower_functionField
    pullbackDifferential φ η =
      KaehlerDifferential.map C C Y.toScheme.functionField X.toScheme.functionField η := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have hhom : IsScalarTower.toAlgHom C Y.toScheme.functionField X.toScheme.functionField =
      φ.hom.functionFieldAlgHom C := by
    ext z
    exact φ.algebraMap_functionFieldAlgebra_apply z
  rw [pullbackDifferential_def, ← hhom, mapSemilinear_toAlgHom_apply]

@[simp, grind =]
theorem pullbackDifferential_zero {X Y : RegularProperCurveCat C} (φ : X ⟶ Y) :
    pullbackDifferential φ (0 : Ω[Y.toScheme.functionField⁄C]) = 0 := by
  rw [pullbackDifferential_def, map_zero]

@[simp, grind =]
theorem pullbackDifferential_add {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η₁ η₂ : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ (η₁ + η₂) =
      pullbackDifferential φ η₁ + pullbackDifferential φ η₂ := by
  rw [pullbackDifferential_def, pullbackDifferential_def, pullbackDifferential_def, map_add]

@[simp, grind =]
theorem pullbackDifferential_neg {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ (-η) = -pullbackDifferential φ η := by
  rw [pullbackDifferential_def, pullbackDifferential_def, map_neg]

@[simp, grind =]
theorem pullbackDifferential_sub {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η₁ η₂ : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ (η₁ - η₂) =
      pullbackDifferential φ η₁ - pullbackDifferential φ η₂ := by
  rw [pullbackDifferential_def, pullbackDifferential_def, pullbackDifferential_def, map_sub]

@[simp, grind =]
theorem pullbackDifferential_smul {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (z : Y.toScheme.functionField) (η : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ (z • η) = φ.hom.functionFieldAlgHom C z • pullbackDifferential φ η := by
  rw [pullbackDifferential_def, pullbackDifferential_def, mapSemilinear_smul]

@[grind =]
theorem pullbackDifferential_smul_const {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (c : C) (η : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ (algebraMap C Y.toScheme.functionField c • η) =
      algebraMap C X.toScheme.functionField c • pullbackDifferential φ η := by
  rw [pullbackDifferential_smul, AlgHom.commutes]

@[simp, grind =]
theorem pullbackDifferential_D {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (z : Y.toScheme.functionField) :
    pullbackDifferential φ (D C Y.toScheme.functionField z) =
      D C X.toScheme.functionField (φ.hom.functionFieldAlgHom C z) := by
  rw [pullbackDifferential_def, mapSemilinear_D]

@[simp, grind =]
theorem pullbackDifferential_id (X : RegularProperCurveCat C)
    (η : Ω[X.toScheme.functionField⁄C]) :
    pullbackDifferential (𝟙 X) η = η := by
  rw [pullbackDifferential_def, RegularProperCurveCat.Hom.functionFieldAlgHom_id,
    mapSemilinear_id_apply]

theorem pullbackDifferential_comp {X Y Z : RegularProperCurveCat C} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (η : Ω[Z.toScheme.functionField⁄C]) :
    pullbackDifferential (φ ≫ ψ) η = pullbackDifferential φ (pullbackDifferential ψ η) := by
  rw [pullbackDifferential_def, pullbackDifferential_def, pullbackDifferential_def,
    RegularProperCurveCat.Hom.functionFieldAlgHom_comp, mapSemilinear_comp_apply]

end PullbackDef

section PullbackField

variable {C : Type*} [Field C]

/-- Restricting a place `P` of `X` along `φ : X ⟶ Y` yields a place `restrictPlace φ P` of `Y`. -/
def restrictPlace {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) : Place C Y.toScheme.functionField :=
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  P.restrict C Y.toScheme.functionField

/-- Definitional formula for `restrictPlace`. -/
theorem restrictPlace_def {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) :
    let _ := φ.functionFieldAlgebra
    have _ := φ.isScalarTower_functionField
    have _ := φ.finiteDimensional_functionField
    have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
    restrictPlace φ P = P.restrict C Y.toScheme.functionField := by
  rw [restrictPlace]

/-- Ramification index `e_P` of `P` with respect to `φ : X ⟶ Y`. -/
def ramificationIndex {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) : ℕ :=
  let _ := φ.functionFieldAlgebra
  Place.ramificationIdx Y.toScheme.functionField P

/-- Definitional formula for `ramificationIndex`. -/
theorem ramificationIndex_def {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) :
    let _ := φ.functionFieldAlgebra
    ramificationIndex φ P = Place.ramificationIdx Y.toScheme.functionField P := by
  rw [ramificationIndex]

/-- The ramification index at every place is positive. -/
theorem ramificationIndex_pos {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) : 0 < ramificationIndex φ P := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  rw [ramificationIndex_def]
  exact Place.ramificationIdx_pos Y.toScheme.functionField P

/-- Pullback of valuations scales orders by `ramificationIndex φ P`. -/
theorem ord_pullback_eq {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (P : Place C X.toScheme.functionField) (z : Y.toScheme.functionField) :
    P.ord (φ.hom.functionFieldAlgHom C z) =
      (ramificationIndex φ P : ℤ) * (restrictPlace φ P).ord z := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  rw [ramificationIndex_def, restrictPlace_def, ← φ.algebraMap_functionFieldAlgebra_apply]
  exact Place.ord_algebraMap_restrict C Y.toScheme.functionField P z

/-- The finite fiber `φ⁻¹(Q)` of places of `X` mapping to `Q` under `φ : X ⟶ Y`. -/
def fiberPlaces {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) : Finset (Place C X.toScheme.functionField) :=
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  (Place.finite_setOf_restrict_eq (k' := C) (F' := X.toScheme.functionField)
    C Y.toScheme.functionField Q).toFinset

@[simp, grind =]
theorem mem_fiberPlaces_iff {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) (P : Place C X.toScheme.functionField) :
    P ∈ fiberPlaces φ Q ↔ restrictPlace φ P = Q := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  rw [fiberPlaces, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, restrictPlace_def]

/-- Surjectivity of `restrictPlace φ`: every place `Q` of `Y` has nonempty fiber in `X`. -/
theorem fiberPlaces_nonempty {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) : (fiberPlaces φ Q).Nonempty := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional Y.isFunctionField
    X.isFunctionField Q
  exact ⟨P, (mem_fiberPlaces_iff φ Q P).mpr (by rw [restrictPlace_def]; exact hP)⟩

/-- A pair `(X, ω)` is a pullback of `(Y, η)` via `φ` if `φ^* η = ω`. -/
def IsPullback {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (ω : Ω[X.toScheme.functionField⁄C]) (η : Ω[Y.toScheme.functionField⁄C]) : Prop :=
  pullbackDifferential φ η = ω

@[simp, grind =]
theorem isPullback_iff {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (ω : Ω[X.toScheme.functionField⁄C]) (η : Ω[Y.toScheme.functionField⁄C]) :
    IsPullback φ ω η ↔ pullbackDifferential φ η = ω :=
  Iff.rfl

/-- A 1-form `ω` on `X` is **old** if it pulls back from some `(Y, η)` along a morphism of
degree `≥ 2`. -/
def IsOld {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ∃ (Y : RegularProperCurveCat C) (φ : X ⟶ Y) (η : Ω[Y.toScheme.functionField⁄C]),
    2 ≤ φ.degree ∧ η ≠ 0 ∧ pullbackDifferential φ η = ω

@[simp, grind =]
theorem isOld_iff {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    IsOld ω ↔ ∃ (Y : RegularProperCurveCat C) (φ : X ⟶ Y) (η : Ω[Y.toScheme.functionField⁄C]),
      2 ≤ φ.degree ∧ η ≠ 0 ∧ pullbackDifferential φ η = ω :=
  Iff.rfl

/-- A nonzero 1-form `ω` on `X` is **new** if it is not old. -/
def IsNew {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ω ≠ 0 ∧ ¬ IsOld ω

@[simp, grind =]
theorem isNew_iff {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    IsNew ω ↔ ω ≠ 0 ∧ ¬ IsOld ω :=
  Iff.rfl

/-- Scaling by `c : Cˣ` preserves `IsOld`. -/
theorem isOld_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsOld (algebraMap C X.toScheme.functionField (c : C) • ω) ↔ IsOld ω := by
  constructor
  · rintro ⟨Y, φ, η, hdeg, hη, hpb⟩
    refine ⟨Y, φ, algebraMap C Y.toScheme.functionField (c⁻¹ : Cˣ).1 • η, hdeg,
      smul_ne_zero ((map_ne_zero _).mpr c⁻¹.ne_zero) hη, ?_⟩
    rw [pullbackDifferential_smul_const, hpb, smul_smul, ← map_mul,
      show (c⁻¹ : Cˣ).1 * (c : C) = 1 from c.inv_mul, map_one, one_smul]
  · rintro ⟨Y, φ, η, hdeg, hη, hpb⟩
    refine ⟨Y, φ, algebraMap C Y.toScheme.functionField (c : C) • η, hdeg,
      smul_ne_zero ((map_ne_zero _).mpr c.ne_zero) hη, ?_⟩
    rw [pullbackDifferential_smul_const, hpb]

/-- Scaling by `c : Cˣ` preserves `IsNew`. -/
theorem isNew_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsNew (algebraMap C X.toScheme.functionField (c : C) • ω) ↔ IsNew ω := by
  rw [isNew_iff, isNew_iff, isOld_smul_const]
  exact and_congr_left' (smul_ne_zero_iff_right ((map_ne_zero _).mpr c.ne_zero))

/-- A 1-form `ω` is of **exact type** if `ω = dh` for some rational function `h`. -/
def IsExactType {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ∃ h : X.toScheme.functionField, ω = D C X.toScheme.functionField h

@[simp, grind =]
theorem isExactType_iff {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    IsExactType ω ↔ ∃ h : X.toScheme.functionField, ω = D C X.toScheme.functionField h :=
  Iff.rfl

/-- A 1-form `ω` is of **exponential type** if `ω = dh / (c h)` for some nonzero `h` and
`c ∈ Cˣ`. -/
def IsExponentialType {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ∃ (h : X.toScheme.functionField) (c : C),
    h ≠ 0 ∧ c ≠ 0 ∧ ω = (algebraMap C X.toScheme.functionField c * h)⁻¹ • D C _ h

@[simp, grind =]
theorem isExponentialType_iff {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsExponentialType ω ↔ ∃ (h : X.toScheme.functionField) (c : C),
      h ≠ 0 ∧ c ≠ 0 ∧ ω = (algebraMap C X.toScheme.functionField c * h)⁻¹ • D C _ h :=
  Iff.rfl

/-- A 1-form `ω` is of **Weierstrass type** if `ω = dh / g` with `g^2 = h^3 + a h + b` and
`4 a^3 + 27 b^2 ≠ 0`. -/
def IsWeierstrassType {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ∃ (g h : X.toScheme.functionField) (a b : C),
    g ≠ 0 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
      g ^ 2 = h ^ 3 + algebraMap C X.toScheme.functionField a * h +
        algebraMap C X.toScheme.functionField b ∧
      ω = g⁻¹ • D C X.toScheme.functionField h

@[simp, grind =]
theorem isWeierstrassType_iff {X : RegularProperCurveCat C}
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsWeierstrassType ω ↔ ∃ (g h : X.toScheme.functionField) (a b : C),
      g ≠ 0 ∧ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 ∧
        g ^ 2 = h ^ 3 + algebraMap C X.toScheme.functionField a * h +
          algebraMap C X.toScheme.functionField b ∧
        ω = g⁻¹ • D C X.toScheme.functionField h :=
  Iff.rfl

/-- A nonzero 1-form `ω` is of **general type** if it is not exact, exponential, or
Weierstrass type. -/
def IsGeneralType {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) : Prop :=
  ω ≠ 0 ∧ ¬ IsExactType ω ∧ ¬ IsExponentialType ω ∧ ¬ IsWeierstrassType ω

@[simp, grind =]
theorem isGeneralType_iff {X : RegularProperCurveCat C} (ω : Ω[X.toScheme.functionField⁄C]) :
    IsGeneralType ω ↔ ω ≠ 0 ∧ ¬ IsExactType ω ∧ ¬ IsExponentialType ω ∧ ¬ IsWeierstrassType ω :=
  Iff.rfl

/-- Scaling by `c : Cˣ` preserves `IsExactType`. -/
theorem isExactType_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsExactType (algebraMap C X.toScheme.functionField (c : C) • ω) ↔ IsExactType ω := by
  have smul_D (d : C) (h : X.toScheme.functionField) :
      algebraMap C X.toScheme.functionField d • D C X.toScheme.functionField h =
        D C X.toScheme.functionField (algebraMap C X.toScheme.functionField d * h) := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
  constructor
  · rintro ⟨h, hω⟩
    refine ⟨algebraMap C _ (c⁻¹ : Cˣ).1 * h, ?_⟩
    rw [← smul_D, ← hω, smul_smul, ← map_mul, show (c⁻¹ : Cˣ).1 * (c : C) = 1 from c.inv_mul,
      map_one, one_smul]
  · rintro ⟨h, rfl⟩
    exact ⟨algebraMap C _ (c : C) * h, smul_D (c : C) h⟩

/-- Scaling by `c : Cˣ` preserves `IsExponentialType`. -/
theorem isExponentialType_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsExponentialType (algebraMap C X.toScheme.functionField (c : C) • ω) ↔
      IsExponentialType ω := by
  have scale (d : Cˣ) (ω' : Ω[X.toScheme.functionField⁄C]) :
      IsExponentialType ω' →
        IsExponentialType (algebraMap C X.toScheme.functionField (d : C) • ω') := by
    rintro ⟨h, a, hh, ha, rfl⟩
    refine ⟨h, (d⁻¹ : Cˣ).1 * a, hh, mul_ne_zero d⁻¹.ne_zero ha, ?_⟩
    rw [smul_smul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, mul_inv, mul_inv, mul_inv, inv_inv]
    congr 1; ring
  refine ⟨fun h ↦ ?_, scale c ω⟩
  simpa only [smul_smul, ← map_mul, c.inv_mul, map_one, one_smul] using scale c⁻¹ _ h

/-- Scaling by `c : Cˣ` preserves `IsWeierstrassType`. -/
theorem isWeierstrassType_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsWeierstrassType (algebraMap C X.toScheme.functionField (c : C) • ω) ↔
      IsWeierstrassType ω := by
  have scale (d : Cˣ) (ω' : Ω[X.toScheme.functionField⁄C]) :
      IsWeierstrassType ω' →
        IsWeierstrassType (algebraMap C X.toScheme.functionField (d : C) • ω') := by
    rintro ⟨g, h, a, b, hg, hdisc, heq, rfl⟩
    let d1 := algebraMap C X.toScheme.functionField (d⁻¹ : Cˣ).1
    have hd1 : d1 ≠ 0 := (map_ne_zero _).mpr d⁻¹.ne_zero
    refine ⟨d1 ^ 3 * g, d1 ^ 2 * h, ((d⁻¹ : Cˣ).1) ^ 4 * a, ((d⁻¹ : Cˣ).1) ^ 6 * b,
      mul_ne_zero (pow_ne_zero 3 hd1) hg, ?_, ?_, ?_⟩
    · calc 4 * (((d⁻¹ : Cˣ).1) ^ 4 * a) ^ 3 + 27 * (((d⁻¹ : Cˣ).1) ^ 6 * b) ^ 2
          = ((d⁻¹ : Cˣ).1) ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
        _ ≠ 0 := mul_ne_zero (pow_ne_zero 12 d⁻¹.ne_zero) hdisc
    · calc (d1 ^ 3 * g) ^ 2 = d1 ^ 6 * g ^ 2 := by ring
        _ = d1 ^ 6 * (h ^ 3 + algebraMap C _ a * h + algebraMap C _ b) := by rw [heq]
        _ = (d1 ^ 2 * h) ^ 3 + algebraMap C _ (((d⁻¹ : Cˣ).1) ^ 4 * a) * (d1 ^ 2 * h) +
              algebraMap C _ (((d⁻¹ : Cˣ).1) ^ 6 * b) := by
          simp only [d1, map_mul, map_pow]
          ring
    · have hDh : D C X.toScheme.functionField (d1 ^ 2 * h) =
          d1 ^ 2 • D C X.toScheme.functionField h := by
        rw [show d1 ^ 2 = algebraMap C X.toScheme.functionField ((d⁻¹ : Cˣ).1 ^ 2) by
              simp only [d1, map_pow],
          Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
      have hinv : d1⁻¹ = algebraMap C X.toScheme.functionField (d : C) := by
        simp only [d1, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
      have hcoeff : (d1 ^ 3)⁻¹ * d1 ^ 2 = algebraMap C X.toScheme.functionField (d : C) := by
        calc (d1 ^ 3)⁻¹ * d1 ^ 2 = d1⁻¹ * ((d1 ^ 2)⁻¹ * d1 ^ 2) := by
              rw [show d1 ^ 3 = d1 ^ 2 * d1 by ring, mul_inv]; ring
          _ = d1⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hd1), mul_one]
          _ = algebraMap C X.toScheme.functionField (d : C) := hinv
      rw [hDh, smul_smul, smul_smul, mul_inv, ← hcoeff]
      congr 1; ring
  refine ⟨fun h ↦ ?_, scale c ω⟩
  simpa only [smul_smul, ← map_mul, c.inv_mul, map_one, one_smul] using scale c⁻¹ _ h

/-- Scaling by `c : Cˣ` preserves `IsGeneralType`. -/
theorem isGeneralType_smul_const {X : RegularProperCurveCat C} (c : Cˣ)
    (ω : Ω[X.toScheme.functionField⁄C]) :
    IsGeneralType (algebraMap C X.toScheme.functionField (c : C) • ω) ↔ IsGeneralType ω := by
  rw [isGeneralType_iff, isGeneralType_iff, isExactType_smul_const,
    isExponentialType_smul_const, isWeierstrassType_smul_const]
  exact and_congr_left' (smul_ne_zero_iff_right ((map_ne_zero _).mpr c.ne_zero))

end PullbackField

section PullbackAlgClosed

variable {C : Type*} [Field C] [IsAlgClosed C]

/-- Degree-ramification identity over algebraically closed `C`: `∑_{P ∈ φ⁻¹(Q)} e_P = deg(φ)`. -/
theorem sum_ramificationIndex_fiberPlaces_eq_degree {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (Q : Place C Y.toScheme.functionField) :
    ∑ P ∈ fiberPlaces φ Q, ramificationIndex φ P = φ.degree := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite Y.toScheme.functionField X.toScheme.functionField
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isFunctionField
    C Y.toScheme.functionField Y.isFunctionField Q
    (fun P ↦ by simpa only [restrictPlace_def] using mem_fiberPlaces_iff φ Q P)
  have hdeg : ∀ P ∈ fiberPlaces φ Q,
      ramificationIndex φ P *
        Place.relativeDegree C Y.toScheme.functionField P = ramificationIndex φ P := by
    intro P _
    have hrel : Place.relativeDegree C Y.toScheme.functionField P = 1 := by
      have hP1 := placeDegree_eq_one X P
      have hQ1 := placeDegree_eq_one Y (P.restrict C Y.toScheme.functionField)
      have hm := Place.degree_eq_degree_restrict_mul_relativeDegree (k := C)
        (F := Y.toScheme.functionField) (P' := P)
      rw [hP1, hQ1, one_mul] at hm
      exact hm.symm
    rw [ramificationIndex_def, hrel, mul_one]
  simp_rw [← ramificationIndex_def] at hsum
  rw [Finset.sum_congr rfl hdeg] at hsum
  rw [φ.degree_eq_finrank_toAlgebra]
  exact hsum

end PullbackAlgClosed

section PullbackFiberDegree

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

@[simp, grind =]
theorem pullbackDifferential_eq_zero_iff {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    (η : Ω[Y.toScheme.functionField⁄C]) :
    pullbackDifferential φ η = 0 ↔ η = 0 := by
  let _ := φ.functionFieldAlgebra
  have _ := φ.isScalarTower_functionField
  have _ := φ.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero φ).algebra_isSeparable
  rw [pullbackDifferential_eq_map, kaehlerDifferential_map_eq_zero_iff Y.isFunctionField
    X.isFunctionField (isIntegrallyClosedIn_curve Y) (isIntegrallyClosedIn_curve X)]

theorem pullbackDifferential_ne_zero {X Y : RegularProperCurveCat C} (φ : X ⟶ Y)
    {η : Ω[Y.toScheme.functionField⁄C]} (hη : η ≠ 0) : pullbackDifferential φ η ≠ 0 :=
  (pullbackDifferential_eq_zero_iff φ η).not.mpr hη

end PullbackFiberDegree

section CurveTypesAndHurwitzSet

/-- A regular proper curve `X` over `C` is **elliptic** if its function field is elliptic. -/
def IsEllipticCurve {C : Type*} [Field C] (X : RegularProperCurveCat C) : Prop :=
  IsEllipticFunctionField C X.toScheme.functionField

/-- Characterization of elliptic curves over an algebraically closed field as genus `1`. -/
theorem isEllipticCurve_iff_genus_eq_one {C : Type*} [Field C] [IsAlgClosed C]
    (X : RegularProperCurveCat C) : IsEllipticCurve X ↔ X.toScheme.genus C = 1 := by
  rw [IsEllipticCurve, X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]
  exact ⟨fun h ↦ h.genus_eq_one,
    fun h ↦ isEllipticFunctionField_of_genus_eq_one X.isFunctionField h⟩

/-- A regular proper curve `X` over `C` is **hyperelliptic** if its function field is
hyperelliptic. -/
def IsHyperellipticCurve {C : Type*} [Field C] (X : RegularProperCurveCat C) : Prop :=
  IsHyperellipticFunctionField C X.toScheme.functionField

@[simp, grind =]
theorem isHyperellipticCurve_iff {C : Type*} [Field C] (X : RegularProperCurveCat C) :
    IsHyperellipticCurve X ↔ IsHyperellipticFunctionField C X.toScheme.functionField :=
  Iff.rfl

/-- The set `𝔇(n)` of positive integers having no divisor in `2 .. n`. -/
def hurwitzSet (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ∀ d : ℕ, d ∣ m → d ≤ n → d = 1}

@[simp, grind =]
theorem mem_hurwitzSet_iff {n m : ℕ} :
    m ∈ hurwitzSet n ↔ 0 < m ∧ ∀ d : ℕ, d ∣ m → d ≤ n → d = 1 :=
  Iff.rfl

theorem one_mem_hurwitzSet (n : ℕ) : 1 ∈ hurwitzSet n :=
  ⟨Nat.one_pos, fun _ hd _ ↦ Nat.eq_one_of_dvd_one hd⟩

theorem hurwitzSet_antitone : Antitone hurwitzSet := by
  intro n₁ n₂ hle m hm
  exact ⟨hm.1, fun d hd hdn₁ ↦ hm.2 d hd (hdn₁.trans hle)⟩

theorem prime_mem_hurwitzSet_of_lt {n p : ℕ} (hp : Nat.Prime p) (hn : n < p) :
    p ∈ hurwitzSet n := by
  refine ⟨hp.pos, fun d hd hdn ↦ ?_⟩
  rcases hp.eq_one_or_self_of_dvd d hd with rfl | rfl
  · rfl
  · omega

theorem eq_one_of_mem_hurwitzSet_of_dvd_of_le {n m d : ℕ} (hm : m ∈ hurwitzSet n)
    (hd : d ∣ m) (hle : d ≤ n) : d = 1 :=
  hm.2 d hd hle

end CurveTypesAndHurwitzSet

end Papers.arxiv_2408_00302
