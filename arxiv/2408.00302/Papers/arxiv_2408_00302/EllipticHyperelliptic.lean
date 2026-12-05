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

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.FieldTheory.FunctionField.Elliptic.NormalForm
import TauCeti.FieldTheory.FunctionField.Elliptic.Nonsingular
import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Model
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Model
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalPoint
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Derivative
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Elliptic and Hyperelliptic Curves, Odd-Degree Models, Divisors, and Residues

This module formalizes Section 2.2 and the curve and residue
constructions of Sections 4.1–4.2 (`NGADE.tex`, lines 203–257, 455–471, 503–505, 561–585)
for `arXiv:2408.00302`:

1. `OddModel X g`: odd-degree Weierstrass/hyperelliptic coordinates `(x, y)` on a regular proper
   curve `X` over `C` satisfying `y ^ 2 = ∏ t : Fin (2 * g + 1), (x - e t)` with distinct roots
   `e t ∈ C` and `1 ≤ g`, together with the genus `g(X) = g`, the degree-2 cover `X ⟶ ℙ¹_C`,
   the hyperelliptic involution, the special places `inftyPlace` and `specialPlace t`, ordinary
   pairs `P, conjugatePlace P` above `x = a`, uniformizers, and `kord (dx)` at every place.
2. Universal existence of `OddModel`: `exists_oddModel_of_isEllipticCurve` (`g = 1`) and
   `exists_oddModel_of_isHyperellipticCurve` (`g ≥ 2`), plus the explicit construction
   `curveOfOddRoots hg he` from any `2 * g + 1` distinct roots `e`, instantiated on
   `E₀ : y^2 = x^3 - 4x` and `H₀ : y^2 = x(x+1)(x+2)(x-2)(x-3)`.
3. Exact divisor/order formulas (`\ref{1-form-elliptic}` and `\ref{1-form-H}`) for
   `OddModel.meromorphicForm`, the parity observation (`Even l → IsOld`, `Odd l → Even` orders at
   special points), and residue evaluations at ordinary simple and higher-order poles.

## Formalization notes

The minor index/summation typos in `NGADE.tex` displays at lines 220–221 and 254 are written in
their mathematically intended form.
-/

public section

noncomputable section

open CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry KaehlerDifferential
open scoped IntermediateField PaperLib.AlgebraicGeometry.Curves

namespace Papers.arxiv_2408_00302

section OddModelCore

variable {C : Type*} [Field C]

private theorem squarefree_prod_X_sub_C {n : ℕ} {e : Fin n → C} (he : Function.Injective e) :
    Squarefree (∏ t : Fin n, (Polynomial.X - Polynomial.C (e t))) :=
  (Polynomial.separable_prod_X_sub_C_iff.mpr he).squarefree

/-- An odd-degree hyperelliptic (or elliptic, when `g = 1`) model of a regular proper curve `X`
over `C`: coordinates `x, y ∈ C(X)` generating `C(X) / C` with `y ^ 2 = ∏ t, (x - e t)` for
`2 * g + 1` distinct branch roots `e t ∈ C` and `1 ≤ g`. -/
structure OddModel (X : RegularProperCurveCat C) (g : ℕ) where
  /-- Affine `x`-coordinate in the function field of `X`. -/
  x : X.toScheme.functionField
  /-- Affine `y`-coordinate in the function field of `X`. -/
  y : X.toScheme.functionField
  /-- The `2 * g + 1` distinct finite branch values in `C`. -/
  e : Fin (2 * g + 1) → C
  /-- Genus lower bound `1 ≤ g`. -/
  hg : 1 ≤ g
  /-- `x` is transcendental over `C`. -/
  hx : Transcendental C x
  /-- The finite branch values `e t` are pairwise distinct. -/
  he : Function.Injective e
  /-- Odd-degree Weierstrass equation `y ^ 2 = ∏ t, (x - e t)`. -/
  hy_sq : y ^ 2 = ∏ t : Fin (2 * g + 1), (x - algebraMap C X.toScheme.functionField (e t))
  /-- Coordinates `x` and `y` generate the function field `C(X)` over `C`. -/
  hgen : C⟮x⟯⟮y⟯ = ⊤

namespace OddModel

variable {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)

/-- The monic squarefree polynomial `∏ t, (X - C (M.e t))` of degree `2 * g + 1`. -/
def poly : C[X] := ∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (M.e t))

theorem poly_def : M.poly = ∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (M.e t)) := by
  rw [poly]

theorem monic_poly : M.poly.Monic := by
  rw [poly_def]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

theorem natDegree_poly : M.poly.natDegree = 2 * g + 1 := by
  rw [poly_def, Polynomial.natDegree_prod_of_monic Finset.univ _
    (fun t _ ↦ Polynomial.monic_X_sub_C (M.e t))]; simp

theorem poly_ne_zero : M.poly ≠ 0 := M.monic_poly.ne_zero

theorem odd_natDegree_poly : Odd M.poly.natDegree := by rw [M.natDegree_poly]; exact ⟨g, by omega⟩

theorem squarefree_poly : Squarefree M.poly := by rw [poly_def]; exact squarefree_prod_X_sub_C M.he

theorem eval_poly (a : C) : M.poly.eval a = ∏ t : Fin (2 * g + 1), (a - M.e t) := by
  rw [poly_def, Polynomial.eval_prod]; simp

theorem x_ne_zero : M.x ≠ 0 := M.hx.ne_zero

theorem x_sub_ne_zero (a : C) : M.x - algebraMap C X.toScheme.functionField a ≠ 0 :=
  fun h ↦ M.hx ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap a)

private theorem aeval_x_poly : Polynomial.aeval M.x M.poly = M.y ^ 2 := by
  rw [poly_def, map_prod, M.hy_sq]; exact Finset.prod_congr rfl fun _ _ ↦ by simp

theorem y_ne_zero : M.y ≠ 0 := fun hy0 ↦ M.hx ⟨M.poly, M.poly_ne_zero, by
  rw [M.aeval_x_poly, hy0, zero_pow two_ne_zero]⟩

theorem adjoin_pair_eq_top : C⟮M.y, M.x⟯ = ⊤ := by
  have h1 := IntermediateField.adjoin_simple_adjoin_simple C M.x M.y
  rw [M.hgen, IntermediateField.restrictScalars_top, Set.pair_comm] at h1; exact h1.symm

/-- Canonical `RatFunc C`-algebra structure on `C(X)` induced by `M.x`. -/
abbrev ratFuncAlgebra : Algebra (RatFunc C) X.toScheme.functionField :=
  ratFuncAlgebraOfTranscendental M.hx

theorem isScalarTower_ratFunc :
    let _ := M.ratFuncAlgebra; IsScalarTower C (RatFunc C) X.toScheme.functionField :=
  isScalarTower_ratFuncAlgebraOfTranscendental M.hx

theorem y_sq_ratFunc :
    let _ := M.ratFuncAlgebra
    M.y ^ 2 = algebraMap (RatFunc C) X.toScheme.functionField
      (algebraMap C[X] (RatFunc C) M.poly) := by
  intro _
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
    RatFunc.algEquivOfTranscendental_algebraMap,
    IntermediateField.AdjoinSimple.coe_aeval_gen_apply, M.aeval_x_poly]

theorem adjoin_y_eq_top : let _ := M.ratFuncAlgebra; (RatFunc C)⟮M.y⟯ = ⊤ :=
  adjoin_eq_top_ratFunc_of_adjoin_pair_eq_top M.hx M.adjoin_pair_eq_top

theorem finrank_ratFunc :
    let _ := M.ratFuncAlgebra; Module.finrank (RatFunc C) X.toScheme.functionField = 2 := by
  intro _
  exact finrank_ratFunc_eq_two_of_sq_eq_of_odd M.odd_natDegree_poly M.adjoin_y_eq_top M.y_sq_ratFunc

theorem finiteDimensional_ratFunc :
    let _ := M.ratFuncAlgebra; FiniteDimensional (RatFunc C) X.toScheme.functionField := by
  intro _; exact Module.finite_of_finrank_pos (by rw [M.finrank_ratFunc]; exact Nat.zero_lt_two)

theorem isIntegral_ratFunc :
    let _ := M.ratFuncAlgebra; Algebra.IsIntegral (RatFunc C) X.toScheme.functionField := by
  let _ := M.ratFuncAlgebra; have _ := M.finiteDimensional_ratFunc
  exact Algebra.IsIntegral.of_finite (RatFunc C) X.toScheme.functionField

theorem isSeparable_ratFunc [CharZero C] :
    let _ := M.ratFuncAlgebra; Algebra.IsSeparable (RatFunc C) X.toScheme.functionField := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have _ := M.finiteDimensional_ratFunc
  exact (finiteDimensional_and_isSeparable_of_sq_eq two_ne_zero M.squarefree_poly
    M.odd_natDegree_poly.pos M.adjoin_y_eq_top M.y_sq_ratFunc).2

theorem finrank_adjoin_x : Module.finrank C⟮M.x⟯ X.toScheme.functionField = 2 := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  rw [← M.finrank_ratFunc, ← finrank_adjoin_algebraMap_X,
    algebraMap_ratFuncAlgebraOfTranscendental_X M.hx]

include M in
theorem genus_functionField [CharZero C] : TauCeti.genus C X.toScheme.functionField = g := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have h := genus_eq_of_sq_eq two_ne_zero M.squarefree_poly M.odd_natDegree_poly.pos
    M.adjoin_y_eq_top M.y_sq_ratFunc
  rw [M.natDegree_poly] at h; omega

include M in
/-- An odd-degree model of degree `2 * g + 1` forces the curve `X` to have genus `g`. -/
theorem genus_eq [IsAlgClosed C] [CharZero C] : X.toScheme.genus C = g := by
  rw [X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]
  exact M.genus_functionField

include M in
/-- If `g = 1`, then `X` is an elliptic curve. -/
theorem isEllipticCurve [IsAlgClosed C] [CharZero C] (hg1 : g = 1) : IsEllipticCurve X :=
  (isEllipticCurve_iff_genus_eq_one X).mpr (M.genus_eq.trans hg1)

include M in
/-- If `2 ≤ g`, then `X` is a hyperelliptic curve. -/
theorem isHyperellipticCurve [CharZero C] (hg2 : 2 ≤ g) : IsHyperellipticCurve X := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  rw [isHyperellipticCurve_iff]
  exact isHyperellipticFunctionField_of_sq_eq two_ne_zero M.squarefree_poly
    (by rw [M.natDegree_poly]; omega) M.adjoin_y_eq_top M.y_sq_ratFunc

/-- Canonical `C`-algebra equivalence between `C(ℙ¹)` and `RatFunc C`. -/
def p1Equiv :
    (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField ≃ₐ[C] RatFunc C :=
  projectiveLine.functionFieldEquiv C

/-- The `C`-algebra embedding `C(ℙ¹) →ₐ[C] C(X)` sending the affine coordinate `X` to `M.x`. -/
def ratFuncAlgHom :
    (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField →ₐ[C]
      X.toScheme.functionField :=
  (C⟮M.x⟯.val.comp (RatFunc.algEquivOfTranscendental M.x M.hx).toAlgHom).comp
    (p1Equiv (C := C)).toAlgHom

theorem ratFuncAlgHom_def :
    M.ratFuncAlgHom =
      (C⟮M.x⟯.val.comp (RatFunc.algEquivOfTranscendental M.x M.hx).toAlgHom).comp
        (p1Equiv (C := C)).toAlgHom := by rw [ratFuncAlgHom]

theorem ratFuncAlgHom_apply_symm (r : RatFunc C) :
    let _ := M.ratFuncAlgebra
    M.ratFuncAlgHom ((p1Equiv (C := C)).symm r) =
      algebraMap (RatFunc C) X.toScheme.functionField r := by
  intro _
  rw [ratFuncAlgHom_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, IntermediateField.coe_val,
    algebraMap_ratFuncAlgebraOfTranscendental_apply]

/-- The degree-2 projection `X ⟶ ℙ¹_C` induced by the coordinate `M.x`. -/
def projX : X ⟶ RegularProperCurveCat.projectiveLineCurve C :=
  RegularProperCurveCat.homOfAlgHom M.ratFuncAlgHom

theorem projX_def : M.projX = RegularProperCurveCat.homOfAlgHom M.ratFuncAlgHom := by rw [projX]

theorem projX_degree : M.projX.degree = 2 := by
  let _ := M.ratFuncAlgebra; let _ := M.projX.functionFieldAlgebra
  have hfr : Module.finrank (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField
      X.toScheme.functionField = Module.finrank (RatFunc C) X.toScheme.functionField := by
    refine Algebra.finrank_eq_of_equiv_equiv (p1Equiv (C := C)).toRingEquiv (RingEquiv.refl _) ?_
    ext r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.refl_apply, AlgEquiv.coe_toRingEquiv]
    rw [RegularProperCurveCat.Hom.algebraMap_functionFieldAlgebra_apply, projX_def,
      RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom, ratFuncAlgHom_def,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      IntermediateField.coe_val, ← algebraMap_ratFuncAlgebraOfTranscendental_apply M.hx]
  rw [M.projX.degree_eq_finrank_toAlgebra, hfr, M.finrank_ratFunc]

theorem pullbackDifferential_projX_D :
    pullbackDifferential M.projX
      (D C (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField
        ((p1Equiv (C := C)).symm RatFunc.X)) = D C X.toScheme.functionField M.x := by
  let _ := M.ratFuncAlgebra
  rw [pullbackDifferential_D, projX_def, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom,
    M.ratFuncAlgHom_apply_symm, algebraMap_ratFuncAlgebraOfTranscendental_X]

theorem D_x_ne_zero [IsAlgClosed C] [CharZero C] : D C X.toScheme.functionField M.x ≠ 0 := by
  rw [← M.pullbackDifferential_projX_D]
  refine pullbackDifferential_ne_zero M.projX ?_
  let Q₀ : Place C (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField :=
    (Place.adicOfIrreducible (irreducible_X (R := C))).map (p1Equiv (C := C)).symm
  have hQ₀ : Q₀.ord ((p1Equiv (C := C)).symm RatFunc.X) = 1 := by
    simp only [Q₀, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply]
    exact Place.ord_adicOfIrreducible_X_self
  have _ := Q₀.isSeparable_residueField_of_perfectField
    (RegularProperCurveCat.projectiveLineCurve C).isFunctionField
  exact Q₀.D_ne_zero_of_ord_eq_one hQ₀

private theorem restrictPlace_projX (P : Place C X.toScheme.functionField) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    restrictPlace M.projX P = (P.restrict C (RatFunc C)).map (p1Equiv (C := C)).symm := by
  intro _ _ _
  let _ := M.projX.functionFieldAlgebra; have _ := M.projX.isScalarTower_functionField
  have _ := M.projX.finiteDimensional_functionField
  have _ := Algebra.IsIntegral.of_finite
    (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField X.toScheme.functionField
  rw [restrictPlace_def, Place.restrict_eq_iff_integers_le]; intro f hf
  rw [Place.mem_integers_map_iff, AlgEquiv.symm_symm] at hf
  rw [M.projX.algebraMap_functionFieldAlgebra_apply, projX_def,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
  have hf' := (P.mem_integers_restrict_iff C (RatFunc C) _).mp hf
  rwa [← M.ratFuncAlgHom_apply_symm, AlgEquiv.symm_apply_apply] at hf'

private theorem ramificationIndex_projX (P : Place C X.toScheme.functionField) :
    let _ := M.ratFuncAlgebra
    ramificationIndex M.projX P = Place.ramificationIdx (RatFunc C) P := by
  intro _; let _ := M.projX.functionFieldAlgebra
  rw [ramificationIndex_def]; symm
  refine Place.ramificationIdx_eq_of_ringEquiv
    (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField P
    (p1Equiv (C := C)).symm.toRingEquiv fun r ↦ ?_
  rw [M.projX.algebraMap_functionFieldAlgebra_apply, projX_def,
    RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom, AlgEquiv.coe_toRingEquiv,
    M.ratFuncAlgHom_apply_symm]

private theorem x_sub_eq_algebraMap (a : C) :
    let _ := M.ratFuncAlgebra
    M.x - algebraMap C X.toScheme.functionField a =
      algebraMap (RatFunc C) X.toScheme.functionField (RatFunc.X - RatFunc.C a) := by
  intro _; have _ := M.isScalarTower_ratFunc
  rw [map_sub, ← RatFunc.algebraMap_eq_C,
    ← IsScalarTower.algebraMap_apply C (RatFunc C) X.toScheme.functionField,
    algebraMap_ratFuncAlgebraOfTranscendental_X M.hx]

/-- The unique place of `X` at infinity (`∞` of `M.x`). -/
def inftyPlace : Place C X.toScheme.functionField :=
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd M.odd_natDegree_poly M.adjoin_y_eq_top
    M.y_sq_ratFunc).choose

theorem restrict_inftyPlace :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    M.inftyPlace.restrict C (RatFunc C) = Place.infty C := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  exact (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd M.odd_natDegree_poly
    M.adjoin_y_eq_top M.y_sq_ratFunc).choose_spec.1

theorem eq_inftyPlace_of_restrict_eq_infty :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    ∀ Q : Place C X.toScheme.functionField,
      Q.restrict C (RatFunc C) = Place.infty C → Q = M.inftyPlace := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  exact (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd M.odd_natDegree_poly
    M.adjoin_y_eq_top M.y_sq_ratFunc).choose_spec.2.2

theorem ramificationIndex_inftyPlace :
    let _ := M.ratFuncAlgebra; Place.ramificationIdx (RatFunc C) M.inftyPlace = 2 := by
  intro _; have _ := M.isScalarTower_ratFunc; have _ := M.finiteDimensional_ratFunc
  have htot := M.inftyPlace.isTotallyRamified_of_sq_eq_of_odd M.odd_natDegree_poly
    M.adjoin_y_eq_top M.y_sq_ratFunc M.restrict_inftyPlace
  rwa [Place.isTotallyRamified_iff, M.finrank_ratFunc] at htot

theorem ord_inftyPlace_x : M.inftyPlace.ord M.x = -2 := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  rw [← algebraMap_ratFuncAlgebraOfTranscendental_X M.hx,
    Place.ord_algebraMap_restrict C (RatFunc C), M.restrict_inftyPlace,
    M.ramificationIndex_inftyPlace, Place.ord_infty, RatFunc.intDegree_X]; norm_num

theorem ord_inftyPlace_x_sub (a : C) :
    M.inftyPlace.ord (M.x - algebraMap C X.toScheme.functionField a) = -2 := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  rw [M.x_sub_eq_algebraMap a, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    Place.ord_algebraMap_restrict C (RatFunc C), M.restrict_inftyPlace,
    M.ramificationIndex_inftyPlace, Place.ord_infty, RatFunc.intDegree_polynomial,
    Polynomial.natDegree_X_sub_C]; norm_num

theorem ord_inftyPlace_y : M.inftyPlace.ord M.y = -(2 * (g : ℤ) + 1) := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  have h := congrArg M.inftyPlace.ord M.y_sq_ratFunc
  rw [Place.ord_pow, Place.ord_algebraMap_restrict C (RatFunc C), M.restrict_inftyPlace,
    M.ramificationIndex_inftyPlace, Place.ord_infty, RatFunc.intDegree_polynomial,
    M.natDegree_poly] at h; omega

/-- The uniformizer `x ^ g / y` at `M.inftyPlace` has order `1` (`NGADE.tex:214, 240`). -/
theorem ord_inftyPlace_uniformizer : M.inftyPlace.ord (M.x ^ g / M.y) = 1 := by
  rw [M.inftyPlace.ord_div (pow_ne_zero g M.x_ne_zero) M.y_ne_zero, Place.ord_pow,
    M.ord_inftyPlace_x, M.ord_inftyPlace_y]; ring

private theorem existsUnique_place_above_root [CharZero C] (t : Fin (2 * g + 1)) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    ∃! P : Place C X.toScheme.functionField,
      P.restrict C (RatFunc C) = Place.adicOfIrreducible (irreducible_X_sub_C (M.e t)) := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have _ := M.finiteDimensional_ratFunc; have _ := M.isSeparable_ratFunc
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc C)
    X.isFunctionField (Place.adicOfIrreducible (irreducible_X_sub_C (M.e t)))
  have hram : 1 < Place.ramificationIdx (RatFunc C) P :=
    (Place.one_lt_ramificationIdx_iff_of_sq_eq two_ne_zero M.squarefree_poly
      M.adjoin_y_eq_top M.y_sq_ratFunc P).mpr <| Or.inr ⟨Polynomial.X - Polynomial.C (M.e t),
        irreducible_X_sub_C (M.e t), by
          rw [poly_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t), hP⟩
  have hle : Place.ramificationIdx (RatFunc C) P ≤ 2 := by
    simpa [M.finrank_ratFunc] using Place.ramificationIdx_le_finrank (F := RatFunc C) P
  have htot : P.IsTotallyRamified (RatFunc C) :=
    (Place.isTotallyRamified_iff (RatFunc C)).mpr (by rw [M.finrank_ratFunc]; omega)
  exact ⟨P, hP, fun Q hQ ↦ Place.eq_of_isTotallyRamified C (RatFunc C) htot (hQ.trans hP.symm)⟩

/-- The unique ramified branch place `T_t = (e_t, 0)` on `X`. -/
def specialPlace [CharZero C] (t : Fin (2 * g + 1)) : Place C X.toScheme.functionField :=
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  (M.existsUnique_place_above_root t).choose

theorem restrict_specialPlace [CharZero C] (t : Fin (2 * g + 1)) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    (M.specialPlace t).restrict C (RatFunc C) =
      Place.adicOfIrreducible (irreducible_X_sub_C (M.e t)) := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact (M.existsUnique_place_above_root t).choose_spec.1

theorem eq_specialPlace_of_restrict_eq [CharZero C] (t : Fin (2 * g + 1)) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    ∀ Q : Place C X.toScheme.functionField,
      Q.restrict C (RatFunc C) = Place.adicOfIrreducible (irreducible_X_sub_C (M.e t)) →
        Q = M.specialPlace t := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact (M.existsUnique_place_above_root t).choose_spec.2

theorem ramificationIndex_specialPlace [CharZero C] (t : Fin (2 * g + 1)) :
    let _ := M.ratFuncAlgebra; Place.ramificationIdx (RatFunc C) (M.specialPlace t) = 2 := by
  intro _; have _ := M.isScalarTower_ratFunc
  have _ := M.finiteDimensional_ratFunc; have _ := M.isSeparable_ratFunc
  have hram : 1 < Place.ramificationIdx (RatFunc C) (M.specialPlace t) :=
    (Place.one_lt_ramificationIdx_iff_of_sq_eq two_ne_zero M.squarefree_poly
      M.adjoin_y_eq_top M.y_sq_ratFunc (M.specialPlace t)).mpr <|
        Or.inr ⟨Polynomial.X - Polynomial.C (M.e t), irreducible_X_sub_C (M.e t), by
          rw [poly_def]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ t),
          M.restrict_specialPlace t⟩
  have hle : Place.ramificationIdx (RatFunc C) (M.specialPlace t) ≤ 2 := by
    simpa [M.finrank_ratFunc] using
      Place.ramificationIdx_le_finrank (F := RatFunc C) (M.specialPlace t)
  omega

theorem specialPlace_injective [CharZero C] : Function.Injective M.specialPlace := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  intro t₁ t₂ h
  have hr := congrArg (fun P : Place C X.toScheme.functionField ↦ P.restrict C (RatFunc C)) h
  rw [M.restrict_specialPlace t₁, M.restrict_specialPlace t₂] at hr
  exact M.he (Place.adicOfIrreducible_X_sub_C_injective hr)

theorem specialPlace_ne_inftyPlace [CharZero C] (t : Fin (2 * g + 1)) :
    M.specialPlace t ≠ M.inftyPlace := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact fun h ↦ Place.adicOfIrreducible_ne_infty _ ((M.restrict_specialPlace t).symm.trans
    ((congrArg (fun P : Place C _ ↦ P.restrict C (RatFunc C)) h).trans M.restrict_inftyPlace))

theorem ord_specialPlace_x_sub_self [CharZero C] (t : Fin (2 * g + 1)) :
    (M.specialPlace t).ord (M.x - algebraMap C X.toScheme.functionField (M.e t)) = 2 := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  rw [M.x_sub_eq_algebraMap (M.e t), Place.ord_algebraMap_restrict C (RatFunc C),
    M.restrict_specialPlace t, M.ramificationIndex_specialPlace t,
    Place.ord_adicOfIrreducible_X_sub_C_self]; norm_num

theorem ord_specialPlace_x_sub_of_ne [CharZero C] (t : Fin (2 * g + 1)) {a : C}
    (ha : M.e t ≠ a) :
    (M.specialPlace t).ord (M.x - algebraMap C X.toScheme.functionField a) = 0 := by
  classical
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  have hna : ¬Associated (Polynomial.X - Polynomial.C (M.e t)) (Polynomial.X - Polynomial.C a) :=
    fun h ↦ ha (sub_eq_zero.mp (by
      simpa using Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (x := M.e t) h.dvd (by simp)))
  rw [M.x_sub_eq_algebraMap a, Place.ord_algebraMap_restrict C (RatFunc C),
    M.restrict_specialPlace t, M.ramificationIndex_specialPlace t,
    Place.ord_adicOfIrreducible_X_sub_C_of_not_associated _ hna, mul_zero]

/-- The uniformizer `y` at `M.specialPlace t` has order `1` (`NGADE.tex:214, 240`). -/
theorem ord_specialPlace_y [CharZero C] (t : Fin (2 * g + 1)) :
    (M.specialPlace t).ord M.y = 1 := by
  have h := congrArg (M.specialPlace t).ord M.hy_sq
  rw [Place.ord_pow,
    (M.specialPlace t).ord_prod Finset.univ fun s _ ↦ M.x_sub_ne_zero (M.e s),
    Finset.sum_eq_single t
      (fun s _ hs ↦ M.ord_specialPlace_x_sub_of_ne t fun heq ↦ hs (M.he heq).symm)
      (fun ht ↦ (ht (Finset.mem_univ t)).elim),
    M.ord_specialPlace_x_sub_self t] at h; omega

private theorem kord_P1_D_X_adic [IsAlgClosed C] [CharZero C] (a : C)
    (hxP1 : D C (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField
      ((p1Equiv (C := C)).symm RatFunc.X) ≠ 0) :
    kaehlerOrder (RegularProperCurveCat.projectiveLineCurve C).isFunctionField
      (isIntegrallyClosedIn_curve (RegularProperCurveCat.projectiveLineCurve C)) hxP1
      ((Place.adicOfIrreducible (irreducible_X_sub_C a)).map (p1Equiv (C := C)).symm) = 0 := by
  let P1 := RegularProperCurveCat.projectiveLineCurve C
  let xP1 : P1.toScheme.functionField := (p1Equiv (C := C)).symm RatFunc.X
  let Q : Place C P1.toScheme.functionField :=
    (Place.adicOfIrreducible (irreducible_X_sub_C a)).map (p1Equiv (C := C)).symm
  have hQ : Q.ord (xP1 - algebraMap C P1.toScheme.functionField a) = 1 := by
    simp only [Q, xP1, Place.ord_map, AlgEquiv.symm_symm, map_sub, AlgEquiv.apply_symm_apply,
      AlgEquiv.commutes]; exact Place.ord_adicOfIrreducible_X_sub_C_self a
  have hD : D C P1.toScheme.functionField xP1 =
      D C P1.toScheme.functionField (xP1 - algebraMap C P1.toScheme.functionField a) := by
    simp only [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [kaehlerOrder_congr P1.isFunctionField (isIntegrallyClosedIn_curve P1) hD hxP1
    (by rw [← hD]; exact hxP1) Q]
  exact kaehlerOrder_D_of_ord_eq_one P1.isFunctionField (isIntegrallyClosedIn_curve P1) hQ

private theorem kord_P1_D_X_infty [IsAlgClosed C] [CharZero C]
    (hxP1 : D C (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField
      ((p1Equiv (C := C)).symm RatFunc.X) ≠ 0) :
    kaehlerOrder (RegularProperCurveCat.projectiveLineCurve C).isFunctionField
      (isIntegrallyClosedIn_curve (RegularProperCurveCat.projectiveLineCurve C)) hxP1
      ((Place.infty C).map (p1Equiv (C := C)).symm) = -2 := by
  let P1 := RegularProperCurveCat.projectiveLineCurve C
  let xP1 : P1.toScheme.functionField := (p1Equiv (C := C)).symm RatFunc.X
  let Q : Place C P1.toScheme.functionField := (Place.infty C).map (p1Equiv (C := C)).symm
  have hx0 : xP1 ≠ 0 := fun h0 ↦
    hxP1 (by change D C P1.toScheme.functionField xP1 = 0; rw [h0, map_zero])
  have hQ : Q.ord xP1⁻¹ = 1 := by
    simp only [Q, xP1, Place.ord_map, AlgEquiv.symm_symm, map_inv₀, AlgEquiv.apply_symm_apply]
    exact Place.ord_infty_inv_X
  have hD0 := congrArg (D C P1.toScheme.functionField) (mul_inv_cancel₀ hx0)
  rw [Derivation.leibniz, ← map_one (algebraMap C P1.toScheme.functionField),
    Derivation.map_algebraMap] at hD0
  have hDx : D C P1.toScheme.functionField xP1 =
      -(xP1 ^ 2) • D C P1.toScheme.functionField xP1⁻¹ := by
    have h1 := congrArg (fun ω ↦ xP1 • ω) hD0
    rw [smul_zero, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hx0, one_smul, add_comm,
      add_eq_zero_iff_eq_neg] at h1; simpa [sq, neg_smul] using h1
  rw [kaehlerOrder_eq_ord_add_of_smul_D P1.isFunctionField (isIntegrallyClosedIn_curve P1) hxP1
    hDx Q, kaehlerOrder_D_of_ord_eq_one P1.isFunctionField (isIntegrallyClosedIn_curve P1) hQ,
    add_zero, Place.ord_neg, Place.ord_pow]
  simp only [Q, xP1, Place.ord_map, AlgEquiv.symm_symm, AlgEquiv.apply_symm_apply, Place.ord_infty,
    RatFunc.intDegree_X]; norm_num

private theorem kord_Dx_eq_of_restrict [IsAlgClosed C] [CharZero C]
    (P : Place C X.toScheme.functionField) (Q₀ : Place C (RatFunc C)) (q : ℤ)
    (hres : let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
      have _ := M.isIntegral_ratFunc; P.restrict C (RatFunc C) = Q₀)
    (hk : ∀ hxP1 : D C (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField
        ((p1Equiv (C := C)).symm RatFunc.X) ≠ 0,
      kaehlerOrder (RegularProperCurveCat.projectiveLineCurve C).isFunctionField
        (isIntegrallyClosedIn_curve (RegularProperCurveCat.projectiveLineCurve C)) hxP1
        (Q₀.map (p1Equiv (C := C)).symm) = q) :
    let _ := M.ratFuncAlgebra
    kord M.D_x_ne_zero P + 1 = (Place.ramificationIdx (RatFunc C) P : ℤ) * (q + 1) := by
  intro _
  let P1 := RegularProperCurveCat.projectiveLineCurve C
  let xP1 : P1.toScheme.functionField := (p1Equiv (C := C)).symm RatFunc.X
  have hxP1 : D C P1.toScheme.functionField xP1 ≠ 0 := fun h0 ↦
    M.D_x_ne_zero (by rw [← M.pullbackDifferential_projX_D, h0, pullbackDifferential_zero])
  let _ := M.projX.functionFieldAlgebra; have _ := M.projX.isScalarTower_functionField
  have _ := M.projX.finiteDimensional_functionField
  have _ := (RegularProperCurveCat.Hom.IsSeparable.of_charZero M.projX).algebra_isSeparable
  have hmap := kaehlerOrder_map_add_one_of_charZero P1.isFunctionField X.isFunctionField
    (isIntegrallyClosedIn_curve P1) (isIntegrallyClosedIn_curve X) hxP1 P
  have hcongr : KaehlerDifferential.map C C P1.toScheme.functionField X.toScheme.functionField
      (D C P1.toScheme.functionField xP1) = D C X.toScheme.functionField M.x := by
    rw [← pullbackDifferential_eq_map M.projX]; exact M.pullbackDifferential_projX_D
  have hres' : P.restrict C P1.toScheme.functionField = Q₀.map (p1Equiv (C := C)).symm := by
    rw [← restrictPlace_def, M.restrictPlace_projX, hres]
  rw [kord_def, kaehlerOrder_congr X.isFunctionField (isIntegrallyClosedIn_curve X) hcongr.symm
    M.D_x_ne_zero (by rw [hcongr]; exact M.D_x_ne_zero) P, hmap, hres', ← ramificationIndex_def,
    M.ramificationIndex_projX, hk hxP1]

/-- `ord_∞(dx) = -3` (`e = 2`, `ord_∞(dx_{ℙ¹}) = -2`). -/
theorem kord_Dx_inftyPlace [IsAlgClosed C] [CharZero C] :
    kord M.D_x_ne_zero M.inftyPlace = -3 := by
  let _ := M.ratFuncAlgebra
  have h : kord M.D_x_ne_zero M.inftyPlace + 1 =
      (Place.ramificationIdx (RatFunc C) M.inftyPlace : ℤ) * (-2 + 1) :=
    M.kord_Dx_eq_of_restrict M.inftyPlace (Place.infty C) (-2) M.restrict_inftyPlace
      fun hxP1 ↦ kord_P1_D_X_infty hxP1
  rw [M.ramificationIndex_inftyPlace] at h; omega

/-- `ord_{T_t}(dx) = 1` at every finite branch place `T_t = (e_t, 0)`. -/
theorem kord_Dx_specialPlace [IsAlgClosed C] [CharZero C] (t : Fin (2 * g + 1)) :
    kord M.D_x_ne_zero (M.specialPlace t) = 1 := by
  let _ := M.ratFuncAlgebra
  have h : kord M.D_x_ne_zero (M.specialPlace t) + 1 =
      (Place.ramificationIdx (RatFunc C) (M.specialPlace t) : ℤ) * (0 + 1) :=
    M.kord_Dx_eq_of_restrict (M.specialPlace t)
      (Place.adicOfIrreducible (irreducible_X_sub_C (M.e t))) 0 (M.restrict_specialPlace t)
      fun hxP1 ↦ kord_P1_D_X_adic (M.e t) hxP1
  rw [M.ramificationIndex_specialPlace t] at h; omega

/-- `ord_P(dx) = 0` at every place `P` where `x - a` is a uniformizer. -/
theorem kord_Dx_of_ord_x_sub_eq_one [IsAlgClosed C] [CharZero C]
    {P : Place C X.toScheme.functionField} {a : C}
    (hP : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) :
    kord M.D_x_ne_zero P = 0 := by
  have hD : D C X.toScheme.functionField M.x =
      D C X.toScheme.functionField (M.x - algebraMap C X.toScheme.functionField a) := by
    simp only [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [kord_def, kaehlerOrder_congr X.isFunctionField (isIntegrallyClosedIn_curve X) hD
    M.D_x_ne_zero (by rw [← hD]; exact M.D_x_ne_zero) P]
  exact kaehlerOrder_D_of_ord_eq_one X.isFunctionField (isIntegrallyClosedIn_curve X) hP

private def involutionRatFunc :
    let _ := M.ratFuncAlgebra; X.toScheme.functionField ≃ₐ[RatFunc C] X.toScheme.functionField :=
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  (exists_algEquiv_apply_eq_neg_of_sq_eq M.finrank_ratFunc M.adjoin_y_eq_top M.y_sq_ratFunc).choose

/-- The hyperelliptic involution `σ : C(X) ≃ₐ[C] C(X)` sending `x ↦ x` and `y ↦ -y`. -/
def involution : X.toScheme.functionField ≃ₐ[C] X.toScheme.functionField :=
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  M.involutionRatFunc.restrictScalars C

@[simp]
theorem involution_x : M.involution M.x = M.x := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  rw [← algebraMap_ratFuncAlgebraOfTranscendental_X M.hx, involution,
    AlgEquiv.coe_restrictScalars, AlgEquiv.commutes]

@[simp]
theorem involution_y : M.involution M.y = -M.y := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  rw [involution, AlgEquiv.coe_restrictScalars, involutionRatFunc]
  exact (exists_algEquiv_apply_eq_neg_of_sq_eq M.finrank_ratFunc M.adjoin_y_eq_top
    M.y_sq_ratFunc).choose_spec

theorem involution_involution (z : X.toScheme.functionField) :
    M.involution (M.involution z) = z := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have _ : Algebra.IsQuadraticExtension (RatFunc C) X.toScheme.functionField := ⟨M.finrank_ratFunc⟩
  change (M.involutionRatFunc * M.involutionRatFunc) z = z
  rw [Algebra.IsQuadraticExtension.algEquiv_mul_self _ _ M.involutionRatFunc, AlgEquiv.one_apply]

@[simp]
theorem involution_symm : M.involution.symm = M.involution := by
  ext z; exact M.involution.injective (by simp [M.involution_involution])

private theorem involutionRatFunc_ne_one [CharZero C] :
    let _ := M.ratFuncAlgebra; M.involutionRatFunc ≠ 1 := by
  intro _ h1
  have hy : M.involution M.y = M.y := by
    change M.involutionRatFunc M.y = M.y; rw [h1, AlgEquiv.one_apply]
  rw [M.involution_y] at hy
  have h20 : (2 : X.toScheme.functionField) ≠ 0 := by
    rw [← map_ofNat (algebraMap C X.toScheme.functionField) 2]
    exact (_root_.map_ne_zero _).mpr two_ne_zero
  exact M.y_ne_zero ((mul_eq_zero.mp (by linear_combination -hy : (2 : _) * M.y = 0)).resolve_left
    h20)

/-- The hyperelliptic conjugate `σ(P)` of a place `P` on `X`. -/
def conjugatePlace (P : Place C X.toScheme.functionField) : Place C X.toScheme.functionField :=
  P.map M.involution

theorem conjugatePlace_def (P : Place C X.toScheme.functionField) :
    M.conjugatePlace P = P.map M.involution := by rw [conjugatePlace]

@[simp]
theorem conjugatePlace_conjugatePlace (P : Place C X.toScheme.functionField) :
    M.conjugatePlace (M.conjugatePlace P) = P := by
  rw [conjugatePlace_def, conjugatePlace_def, Place.map_map,
    show M.involution.trans M.involution = AlgEquiv.refl by ext z; exact M.involution_involution z,
    Place.map_refl]

theorem ord_conjugatePlace (P : Place C X.toScheme.functionField) (z : X.toScheme.functionField) :
    (M.conjugatePlace P).ord z = P.ord (M.involution z) := by
  rw [conjugatePlace_def, Place.ord_map, M.involution_symm]

@[grind =]
theorem ord_conjugatePlace_x_sub (P : Place C X.toScheme.functionField) (a : C) :
    (M.conjugatePlace P).ord (M.x - algebraMap C X.toScheme.functionField a) =
      P.ord (M.x - algebraMap C X.toScheme.functionField a) := by
  rw [M.ord_conjugatePlace, map_sub, M.involution_x, AlgEquiv.commutes]

@[simp]
theorem ord_conjugatePlace_y (P : Place C X.toScheme.functionField) :
    (M.conjugatePlace P).ord M.y = P.ord M.y := by
  rw [M.ord_conjugatePlace, M.involution_y, Place.ord_neg]

private theorem restrict_conjugatePlace (P : Place C X.toScheme.functionField) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    (M.conjugatePlace P).restrict C (RatFunc C) = P.restrict C (RatFunc C) := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact Place.restrict_smul M.involutionRatFunc P

@[simp]
theorem conjugatePlace_inftyPlace : M.conjugatePlace M.inftyPlace = M.inftyPlace := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact M.eq_inftyPlace_of_restrict_eq_infty _
    ((M.restrict_conjugatePlace M.inftyPlace).trans M.restrict_inftyPlace)

@[simp]
theorem conjugatePlace_specialPlace [CharZero C] (t : Fin (2 * g + 1)) :
    M.conjugatePlace (M.specialPlace t) = M.specialPlace t := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  exact M.eq_specialPlace_of_restrict_eq t _
    ((M.restrict_conjugatePlace _).trans (M.restrict_specialPlace t))

private theorem eq_or_eq_conjugatePlace_of_restrict_eq [CharZero C]
    {P Q : Place C X.toScheme.functionField}
    (h : let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
      have _ := M.isIntegral_ratFunc; Q.restrict C (RatFunc C) = P.restrict C (RatFunc C)) :
    Q = P ∨ Q = M.conjugatePlace P := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have _ := M.finiteDimensional_ratFunc; have _ := M.isIntegral_ratFunc
  have _ : Algebra.IsQuadraticExtension (RatFunc C) X.toScheme.functionField := ⟨M.finrank_ratFunc⟩
  have _ := Algebra.IsQuadraticExtension.isGalois_of_algEquiv_ne_one (RatFunc C)
    X.toScheme.functionField M.involutionRatFunc_ne_one
  obtain ⟨τ, rfl⟩ := Place.exists_smul_eq_of_restrict_eq h.symm
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq (RatFunc C) X.toScheme.functionField
    M.involutionRatFunc_ne_one τ with rfl | rfl
  · exact Or.inl (one_smul _ P)
  · exact Or.inr rfl

private theorem restrict_eq_adic_of_ord_x_sub_pos {P : Place C X.toScheme.functionField} {a : C}
    (hP : 0 < P.ord (M.x - algebraMap C X.toScheme.functionField a)) :
    let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
    P.restrict C (RatFunc C) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
  intro _ _ _
  rw [M.x_sub_eq_algebraMap a, ← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    Place.ord_algebraMap_restrict C (RatFunc C)] at hP
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (P.restrict C (RatFunc C)) with
    hinf | ⟨q, hq, hqeq⟩
  · rw [hinf, Place.ord_infty, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_sub_C] at hP
    have hpos := Place.ramificationIdx_pos (RatFunc C) P; nlinarith
  · rw [hqeq] at hP ⊢
    have hm : 0 < (multiplicity q (Polynomial.X - Polynomial.C a) : ℤ) := by
      rw [Place.ord_adicOfIrreducible_algebraMap] at hP
      have hpos := Place.ramificationIdx_pos (RatFunc C) P; nlinarith
    obtain ⟨u, hu⟩ : q ∣ Polynomial.X - Polynomial.C a :=
      (multiplicity_ne_zero (.of_not_isUnit hq.not_isUnit (Polynomial.X_sub_C_ne_zero a))).mp
        (by exact_mod_cast ne_of_gt hm)
    have hu_u := ((Polynomial.irreducible_X_sub_C a).isUnit_or_isUnit hu).resolve_left
      hq.not_isUnit
    exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq (irreducible_X_sub_C a)).mpr
      ⟨hu_u.unit, by simpa using hu.symm⟩

/-- Above any non-branch value `a ∈ C` (`b ^ 2 = ∏ t, (a - M.e t)` with `b ≠ 0`), there is an
ordinary pair of distinct places `P` and `M.conjugatePlace P` exhausting the fiber above `x = a`,
both having uniformizer `x - a` (`ord = 1`) and `y ≡ ±b`. -/
theorem exists_ordinaryPair [CharZero C] {a b : C} (hb : b ≠ 0)
    (hab : b ^ 2 = ∏ t : Fin (2 * g + 1), (a - M.e t)) :
    ∃ P : Place C X.toScheme.functionField,
      M.conjugatePlace P ≠ P ∧
      P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      (M.conjugatePlace P).ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
      0 < P.ord (M.y - algebraMap C X.toScheme.functionField b) ∧
      0 < (M.conjugatePlace P).ord (M.y + algebraMap C X.toScheme.functionField b) ∧
      P.ord M.y = 0 ∧
      (∀ Q : Place C X.toScheme.functionField,
        0 < Q.ord (M.x - algebraMap C X.toScheme.functionField a) →
          Q = P ∨ Q = M.conjugatePlace P) := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc
  have _ := M.finiteDimensional_ratFunc; have _ := M.isIntegral_ratFunc
  have hab' : b ^ 2 = M.poly.eval a := hab.trans (M.eval_poly a).symm
  obtain ⟨P, hPQ, -, hram, -, hPD⟩ := Place.exists_ord_sub_pos_of_sq_eq two_ne_zero
    M.squarefree_poly M.odd_natDegree_poly.pos M.adjoin_y_eq_top M.y_sq_ratFunc hb hab'
  have hxa1 : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 := by
    rw [M.x_sub_eq_algebraMap a, Place.ord_algebraMap_restrict C (RatFunc C), hPQ, hram,
      Place.ord_adicOfIrreducible_X_sub_C_self]; norm_num
  have hPD' : 0 < (M.conjugatePlace P).ord (M.y + algebraMap C X.toScheme.functionField b) := by
    rw [M.ord_conjugatePlace, map_add, M.involution_y, AlgEquiv.commutes,
      show -M.y + algebraMap C _ b = -(M.y - algebraMap C _ b) by ring, Place.ord_neg]; exact hPD
  have hne : M.conjugatePlace P ≠ P := fun heq ↦ by
    rw [heq] at hPD'
    have hdiff : (M.y + algebraMap C X.toScheme.functionField b) +
        -(M.y - algebraMap C X.toScheme.functionField b) =
        algebraMap C X.toScheme.functionField (2 * b) := by simp only [map_mul, map_ofNat]; ring
    have hmin := P.min_ord_le_ord_add (f := M.y + algebraMap C _ b)
      (g := -(M.y - algebraMap C _ b)) (hdiff ▸ (_root_.map_ne_zero _).mpr
        (mul_ne_zero two_ne_zero hb))
    rw [Place.ord_neg, hdiff, P.ord_algebraMap] at hmin; have := lt_min hPD' hPD; omega
  have hy0 : P.ord M.y = 0 := by
    have hfa : ¬Polynomial.X - Polynomial.C a ∣ M.poly := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← hab']; exact pow_ne_zero 2 hb
    have h := congrArg P.ord M.y_sq_ratFunc
    rw [Place.ord_pow, Place.ord_algebraMap_eq_of_restrict_eq (irreducible_X_sub_C a) hPQ,
      multiplicity_eq_zero_of_not_dvd hfa] at h; push_cast at h; omega
  refine ⟨P, hne, hxa1, (M.ord_conjugatePlace_x_sub P a).trans hxa1, hPD, hPD', hy0, fun Q hQ ↦ ?_⟩
  exact M.eq_or_eq_conjugatePlace_of_restrict_eq
    ((M.restrict_eq_adic_of_ord_x_sub_pos hQ).trans hPQ.symm)

/-- Exhaustive trichotomy of places on `X`: every place is `M.inftyPlace`, a branch place
`M.specialPlace t`, or an ordinary unramified place above some `a ∉ range M.e`. -/
theorem place_trichotomy [IsAlgClosed C] [CharZero C] (P : Place C X.toScheme.functionField) :
    P = M.inftyPlace ∨ (∃ t, P = M.specialPlace t) ∨
      ∃ a : C, (∀ t, a ≠ M.e t) ∧
        P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1 ∧
        P.ord M.y = 0 ∧ M.conjugatePlace P ≠ P := by
  let _ := M.ratFuncAlgebra; have _ := M.isScalarTower_ratFunc; have _ := M.isIntegral_ratFunc
  have hdegQ : (P.restrict C (RatFunc C)).degree = 1 := by
    have hm := Place.degree_eq_degree_restrict_mul_relativeDegree (k := C) (F := RatFunc C)
      (P' := P)
    rw [placeDegree_eq_one X P] at hm; exact Nat.eq_one_of_mul_eq_one_right hm.symm
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hdegQ with hinf | ⟨a, ha⟩
  · exact Or.inl (M.eq_inftyPlace_of_restrict_eq_infty P hinf)
  · by_cases hmem : ∃ t, a = M.e t
    · obtain ⟨t, rfl⟩ := hmem; exact Or.inr (Or.inl ⟨t, M.eq_specialPlace_of_restrict_eq t P ha⟩)
    · push Not at hmem
      have hprod_ne : ∏ t : Fin (2 * g + 1), (a - M.e t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t _ ↦ sub_ne_zero.mpr (hmem t)
      obtain ⟨b, hb_sq⟩ := IsAlgClosed.exists_pow_nat_eq (∏ t, (a - M.e t)) two_pos
      have hb0 : b ≠ 0 := fun hb0 ↦ hprod_ne (by rw [← hb_sq, hb0, zero_pow two_ne_zero])
      obtain ⟨P₀, hne, hord1, hord1', -, -, hy0, hfib⟩ := M.exists_ordinaryPair hb0 hb_sq
      have hPa : 0 < P.ord (M.x - algebraMap C X.toScheme.functionField a) := by
        rw [M.x_sub_eq_algebraMap a, Place.ord_algebraMap_restrict C (RatFunc C), ha,
          Place.ord_adicOfIrreducible_X_sub_C_self, mul_one]
        exact_mod_cast Place.ramificationIdx_pos (RatFunc C) P
      rcases hfib P hPa with rfl | rfl
      · exact Or.inr (Or.inr ⟨a, hmem, hord1, hy0, hne⟩)
      · refine Or.inr (Or.inr ⟨a, hmem, hord1', (M.ord_conjugatePlace_y P₀).trans hy0, ?_⟩)
        rw [M.conjugatePlace_conjugatePlace]; exact hne.symm

end OddModel

end OddModelCore

section OddModelExistence

variable {C : Type*} [Field C] [IsAlgClosed C] [CharZero C]

private theorem exists_roots_of_squarefree {f : C[X]} (hf : Squarefree f) :
    ∃ (c₀ : C) (r : Fin f.natDegree → C),
      c₀ ≠ 0 ∧ Function.Injective r ∧
        f = Polynomial.C c₀ * ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (r i)) := by
  classical
  have hnd : f.roots.Nodup := Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hf)
  have hcard : f.roots.toFinset.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  let equiv := f.roots.toFinset.equivFinOfCardEq hcard
  refine ⟨f.leadingCoeff, fun i ↦ (equiv.symm i).1, Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero,
    fun i j hij ↦ equiv.symm.injective (Subtype.ext hij), ?_⟩
  have hmap : ∏ i : Fin f.natDegree, (Polynomial.X - Polynomial.C (equiv.symm i).1) =
      (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Equiv.prod_comp equiv.symm fun x : f.roots.toFinset ↦ Polynomial.X - Polynomial.C x.1,
      Finset.prod_coe_sort f.roots.toFinset fun a ↦ Polynomial.X - Polynomial.C a,
      Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  exact hmap ▸ (IsAlgClosed.splits f).eq_prod_roots

private theorem exists_oddModel_of_sq_eq_aeval {X : RegularProperCurveCat C} {g : ℕ} (hg : 1 ≤ g)
    {x y : X.toScheme.functionField} (hx : Transcendental C x) {f : C[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1 ∨ f.natDegree = 2 * g + 2)
    (hy : y ^ 2 = Polynomial.aeval x f) (hgen : C⟮x⟯⟮y⟯ = ⊤) :
    Nonempty (OddModel X g) := by
  obtain ⟨c₀, r, hc₀, hr_inj, hf_eq⟩ := exists_roots_of_squarefree hf
  rcases hdeg with hd1 | hd2
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c₀ two_pos
    have hs0 : s ≠ 0 := fun h0 ↦ hc₀ (by rw [← hs, h0, zero_pow two_ne_zero])
    let r' : Fin (2 * g + 1) → C := r ∘ finCongr hd1.symm
    have hy' : y ^ 2 = algebraMap C X.toScheme.functionField c₀ *
        ∏ t : Fin (2 * g + 1), (x - algebraMap C X.toScheme.functionField (r' t)) := by
      rw [hy, hf_eq, map_mul, Polynomial.aeval_C, map_prod, ← Equiv.prod_comp (finCongr hd1.symm)]
      congr 1; exact Finset.prod_congr rfl fun t _ ↦ by simp [r']
    refine ⟨⟨x, algebraMap C X.toScheme.functionField s⁻¹ * y, r', hg, hx,
      hr_inj.comp (finCongr hd1.symm).injective, ?_, ?_⟩⟩
    · rw [mul_pow, hy', ← mul_assoc, ← map_pow, ← map_mul, inv_pow, hs,
        inv_mul_cancel₀ hc₀, map_one, one_mul]
    · have hsmul : algebraMap C X.toScheme.functionField s⁻¹ * y =
          y * algebraMap C⟮x⟯ X.toScheme.functionField (algebraMap C C⟮x⟯ s⁻¹) := by
        rw [mul_comm]; rfl
      rw [hsmul, IntermediateField.adjoin_simple_mul_algebraMap y (algebraMap C C⟮x⟯ s⁻¹)
        ((_root_.map_ne_zero _).mpr (inv_ne_zero hs0)), hgen]
  · let r' : Fin (2 * g + 2) → C := r ∘ finCongr hd2.symm
    have hr'_inj : Function.Injective r' := hr_inj.comp (finCongr hd2.symm).injective
    let r₀ := r' 0
    have hx0 : x - algebraMap C X.toScheme.functionField r₀ ≠ 0 :=
      fun h ↦ hx ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap r₀)
    let x₁ := (x - algebraMap C X.toScheme.functionField r₀)⁻¹
    have hx₁ : Transcendental C x₁ := fun halg ↦ hx (by
      have halg' : IsAlgebraic C (x - algebraMap C X.toScheme.functionField r₀) := by
        simpa [x₁] using halg.inv
      simpa using halg'.add (isAlgebraic_algebraMap r₀))
    have hadj_x : C⟮x₁⟯ = C⟮x⟯ := by
      have hsub : x - algebraMap C X.toScheme.functionField r₀ =
          x + algebraMap C X.toScheme.functionField (-r₀) := by rw [map_neg, sub_eq_add_neg]
      rw [TauCeti.IntermediateField.adjoin_simple_inv, hsub,
        IntermediateField.adjoin_simple_add_algebraMap]
    let e : Fin (2 * g + 1) → C := fun t ↦ (r' t.succ - r₀)⁻¹
    let c₁ := c₀ * ∏ t : Fin (2 * g + 1), (r₀ - r' t.succ)
    have hc₁ : c₁ ≠ 0 := mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.mpr fun t _ ↦
      sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero t (hr'_inj h.symm))
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq c₁ two_pos
    have hs0 : s ≠ 0 := fun h0 ↦ hc₁ (by rw [← hs, h0, zero_pow two_ne_zero])
    let u := algebraMap C X.toScheme.functionField s⁻¹ *
      (x - algebraMap C X.toScheme.functionField r₀)⁻¹ ^ (g + 1)
    have hu0 : u ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr (inv_ne_zero hs0))
      (pow_ne_zero _ (inv_ne_zero hx0))
    have hy' : y ^ 2 = algebraMap C X.toScheme.functionField c₀ *
        ((x - algebraMap C X.toScheme.functionField r₀) *
          ∏ t : Fin (2 * g + 1), (x - algebraMap C X.toScheme.functionField (r' t.succ))) := by
      rw [hy, hf_eq, map_mul, Polynomial.aeval_C, map_prod,
        ← Equiv.prod_comp (finCongr hd2.symm), Fin.prod_univ_succ]; congr 1; simp [r₀, r']
    have hfac : ∀ t : Fin (2 * g + 1),
        x - algebraMap C X.toScheme.functionField (r' t.succ) =
          algebraMap C X.toScheme.functionField (r₀ - r' t.succ) *
            (x - algebraMap C X.toScheme.functionField r₀) * (x₁ - algebraMap C _ (e t)) := by
      intro t
      have hne : r₀ - r' t.succ ≠ 0 := sub_ne_zero.mpr fun h ↦ Fin.succ_ne_zero t (hr'_inj h.symm)
      have hne'' : algebraMap C X.toScheme.functionField (r' t.succ) -
          algebraMap C X.toScheme.functionField r₀ ≠ 0 := by
        rw [← map_sub]; exact (_root_.map_ne_zero _).mpr (neg_ne_zero.mp (by simpa using hne))
      simp only [x₁, e, map_inv₀, map_sub]; field_simp [hx0, hne'']; ring
    refine ⟨⟨x₁, u * y, e, hg, hx₁,
      fun t₁ t₂ h ↦ Fin.succ_injective _ (hr'_inj (sub_left_inj.mp (inv_injective h))), ?_, ?_⟩⟩
    · have hu2 : u ^ 2 = algebraMap C X.toScheme.functionField (s ^ 2)⁻¹ *
          (x - algebraMap C X.toScheme.functionField r₀)⁻¹ ^ (2 * g + 2) := by
        simp only [u, mul_pow, ← pow_mul, ← map_pow, inv_pow]
        rw [show (g + 1) * 2 = 2 * g + 2 by ring]
      have hprod : ∏ t : Fin (2 * g + 1), (x - algebraMap C X.toScheme.functionField (r' t.succ)) =
          (∏ t : Fin (2 * g + 1), algebraMap C X.toScheme.functionField (r₀ - r' t.succ)) *
            ((x - algebraMap C X.toScheme.functionField r₀) ^ (2 * g + 1) *
              ∏ t : Fin (2 * g + 1), (x₁ - algebraMap C X.toScheme.functionField (e t))) := by
        simp only [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]; ring
      calc (u * y) ^ 2 = u ^ 2 * y ^ 2 := mul_pow u y 2
        _ = (algebraMap C X.toScheme.functionField (s ^ 2)⁻¹ *
              algebraMap C X.toScheme.functionField c₁) *
              (((x - algebraMap C X.toScheme.functionField r₀)⁻¹ ^ (2 * g + 2) *
                (x - algebraMap C X.toScheme.functionField r₀) ^ (2 * g + 2)) *
                ∏ t : Fin (2 * g + 1), (x₁ - algebraMap C X.toScheme.functionField (e t))) := by
          rw [hu2, hy', hprod, pow_succ' (x - algebraMap C _ r₀)]
          simp only [c₁, map_mul, map_prod]; ring
        _ = ∏ t : Fin (2 * g + 1), (x₁ - algebraMap C X.toScheme.functionField (e t)) := by
          rw [hs, ← map_mul, inv_mul_cancel₀ hc₁, map_one, one_mul, ← mul_pow,
            inv_mul_cancel₀ hx0, one_pow, one_mul]
    · have hu_mem : u ∈ C⟮x₁⟯ := by
        rw [hadj_x]
        refine C⟮x⟯.mul_mem (C⟮x⟯.algebraMap_mem _) (pow_mem (inv_mem (C⟮x⟯.sub_mem
          (IntermediateField.mem_adjoin_simple_self C x) (C⟮x⟯.algebraMap_mem r₀))) _)
      rw [show u * y = y * algebraMap C⟮x₁⟯ X.toScheme.functionField ⟨u, hu_mem⟩ from mul_comm u y,
        IntermediateField.adjoin_simple_mul_algebraMap y ⟨u, hu_mem⟩ (Subtype.coe_ne_coe.mp hu0),
        hadj_x, hgen]

/-- Every elliptic curve `X` over `[IsAlgClosed C] [CharZero C]` admits an odd-degree model
`y ^ 2 = (x - e₁)(x - e₂)(x - e₃)` with `g = 1` (`NGADE.tex:203`). -/
theorem exists_oddModel_of_isEllipticCurve {X : RegularProperCurveCat C} (hX : IsEllipticCurve X) :
    Nonempty (OddModel X 1) := by
  have hg1 : TauCeti.genus C X.toScheme.functionField = 1 := by
    rw [← X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)]
    exact (isEllipticCurve_iff_genus_eq_one X).mp hX
  have hEll := isEllipticFunctionField_of_genus_eq_one X.isFunctionField hg1
  obtain ⟨P, W, x, y, hP1, hNF, hW⟩ :=
    hEll.exists_isWeierstrassCoordinates_isCharNeTwoNF X.isFunctionField
      (isIntegrallyClosedIn_curve X) two_ne_zero
  let p : C[X] := Polynomial.X ^ 3 + Polynomial.C W.a₂ * Polynomial.X ^ 2 +
    Polynomial.C W.a₄ * Polynomial.X + Polynomial.C W.a₆
  have hsq : Squarefree p :=
    hW.squarefree_of_isCharNeTwoNF X.isFunctionField hP1 (by rw [hg1]; exact one_ne_zero)
  have hdeg : p.natDegree = 2 * 1 + 1 := by simp only [p]; compute_degree!
  have heq : y ^ 2 = Polynomial.aeval x p := by
    have hwe := (WeierstrassCurve.Affine.equation_iff x y).mp hW.equation
    simp only [WeierstrassCurve.Affine.baseChange_a₁, WeierstrassCurve.Affine.baseChange_a₂,
      WeierstrassCurve.Affine.baseChange_a₃, WeierstrassCurve.Affine.baseChange_a₄,
      WeierstrassCurve.Affine.baseChange_a₆, WeierstrassCurve.a₁_of_isCharNeTwoNF,
      WeierstrassCurve.a₃_of_isCharNeTwoNF, map_zero, zero_mul, add_zero] at hwe
    simp only [p, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    linear_combination hwe
  have hgen : C⟮x⟯⟮y⟯ = ⊤ := by
    have hxy := hW.adjoin_eq_top X.isFunctionField hP1
    have h1 := IntermediateField.adjoin_simple_adjoin_simple C x y
    rw [hxy] at h1
    exact IntermediateField.restrictScalars_injective C
      (h1.trans IntermediateField.restrictScalars_top.symm)
  exact exists_oddModel_of_sq_eq_aeval le_rfl hW.transcendental_x hsq (Or.inl hdeg) heq hgen

/-- Every hyperelliptic curve `X` over `[IsAlgClosed C] [CharZero C]` admits an odd-degree model
`y ^ 2 = (x - e₁) ⋯ (x - e_{2g+1})` (`NGADE.tex:203`). -/
theorem exists_oddModel_of_isHyperellipticCurve {X : RegularProperCurveCat C}
    (hX : IsHyperellipticCurve X) : Nonempty (OddModel X (X.toScheme.genus C)) := by
  have hHyp : IsHyperellipticFunctionField C X.toScheme.functionField :=
    (isHyperellipticCurve_iff X).mp hX
  obtain ⟨x, f, y, hx, hf, hdeg, hy, hgen⟩ :=
    hHyp.exists_squarefree_sq_eq_aeval two_ne_zero (isIntegrallyClosedIn_curve X)
  have hg_eq : X.toScheme.genus C = TauCeti.genus C X.toScheme.functionField :=
    X.genus_toScheme_eq_genus_functionField (isIntegrallyClosedIn_curve X)
  have hg1 : 1 ≤ X.toScheme.genus C := by have := hHyp.two_le_genus; omega
  rw [← hg_eq] at hdeg
  exact exists_oddModel_of_sq_eq_aeval hg1 hx hf hdeg hy hgen

end OddModelExistence

section CurveConstruction

universe u

variable {C : Type u} [Field C]

private def hyperellipticPoly {g : ℕ} (e : Fin (2 * g + 1) → C) : (RatFunc C)[X] :=
  Polynomial.X ^ 2 - Polynomial.C (algebraMap C[X] (RatFunc C)
    (∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (e t))))

private theorem natDegree_prod_X_sub_C {n : ℕ} (e : Fin n → C) :
    (∏ t : Fin n, (Polynomial.X - Polynomial.C (e t))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic Finset.univ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp

private theorem irreducible_hyperellipticPoly {g : ℕ} (e : Fin (2 * g + 1) → C) :
    Irreducible (hyperellipticPoly e) := by
  rw [hyperellipticPoly]
  refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
  have hord := congrArg (Place.infty C).ord hb
  rw [Place.ord_pow, Place.ord_infty, Place.ord_infty, RatFunc.intDegree_polynomial,
    natDegree_prod_X_sub_C] at hord
  omega

private scoped instance instFactIrreducibleHyperellipticPoly {g : ℕ} (e : Fin (2 * g + 1) → C) :
    Fact (Irreducible (hyperellipticPoly e)) := ⟨irreducible_hyperellipticPoly e⟩

private abbrev HyperellipticFieldOfRoots {g : ℕ} (e : Fin (2 * g + 1) → C) : Type u :=
  AdjoinRoot (hyperellipticPoly e)

private theorem hyperellipticRootY_sq_ratFunc {g : ℕ} (e : Fin (2 * g + 1) → C) :
    (AdjoinRoot.root (hyperellipticPoly e)) ^ 2 =
      algebraMap (RatFunc C) (HyperellipticFieldOfRoots e) (algebraMap C[X] (RatFunc C)
        (∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (e t)))) := by
  have hroot := root_X_pow_sub_C_pow 2 (algebraMap C[X] (RatFunc C)
    (∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (e t))))
  rw [← hyperellipticPoly] at hroot
  simpa only [AdjoinRoot.algebraMap_eq] using hroot

private scoped instance instFiniteDimensionalHyperellipticFieldOfRoots {g : ℕ}
    (e : Fin (2 * g + 1) → C) :
    FiniteDimensional (RatFunc C) (HyperellipticFieldOfRoots e) := by
  have hodd : Odd (∏ t : Fin (2 * g + 1), (Polynomial.X - Polynomial.C (e t))).natDegree :=
    ⟨g, by rw [natDegree_prod_X_sub_C]⟩
  have hfr := finrank_ratFunc_eq_two_of_sq_eq_of_odd hodd
    (IntermediateField.adjoin_root_eq_top (hyperellipticPoly e)) (hyperellipticRootY_sq_ratFunc e)
  exact Module.finite_of_finrank_pos (by rw [hfr]; exact Nat.zero_lt_two)

private theorem isFunctionField_hyperellipticFieldOfRoots {g : ℕ} (e : Fin (2 * g + 1) → C) :
    IsFunctionField C (HyperellipticFieldOfRoots e) :=
  isFunctionField_iff_functionField.mpr inferInstance

private def hyperellipticRootX {g : ℕ} (e : Fin (2 * g + 1) → C) :
    HyperellipticFieldOfRoots e :=
  algebraMap (RatFunc C) (HyperellipticFieldOfRoots e) RatFunc.X

private theorem transcendental_hyperellipticRootX {g : ℕ} (e : Fin (2 * g + 1) → C) :
    Transcendental C (hyperellipticRootX e) :=
  (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc C) (HyperellipticFieldOfRoots e))).mpr
      RatFunc.transcendental_X

private theorem hyperellipticRootY_sq {g : ℕ} (e : Fin (2 * g + 1) → C) :
    (AdjoinRoot.root (hyperellipticPoly e)) ^ 2 =
      ∏ t : Fin (2 * g + 1),
        (hyperellipticRootX e - algebraMap C (HyperellipticFieldOfRoots e) (e t)) := by
  rw [hyperellipticRootY_sq_ratFunc, map_prod, map_prod]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
    map_sub, ← IsScalarTower.algebraMap_apply C (RatFunc C) (HyperellipticFieldOfRoots e),
    hyperellipticRootX]

/-- The regular proper curve over `C` defined by `y ^ 2 = ∏ t : Fin (2 * g + 1), (x - e t)`
for distinct branch roots `e` and `1 ≤ g`. -/
def curveOfOddRoots {g : ℕ} (_hg : 1 ≤ g) {e : Fin (2 * g + 1) → C}
    (_he : Function.Injective e) : RegularProperCurveCat C where
  toScheme := twoChartModel (isFunctionField_hyperellipticFieldOfRoots e)
    (transcendental_hyperellipticRootX e).ne_zero
  over := inferInstance
  isCurveOver := twoChartModel.isCurveOver (transcendental_hyperellipticRootX e)
  isDiscreteValuationRing_stalk := fun _ ↦ inferInstance

/-- The canonical odd-degree model on `curveOfOddRoots hg he`. -/
def oddModelOfOddRoots {g : ℕ} (hg : 1 ≤ g) {e : Fin (2 * g + 1) → C}
    (he : Function.Injective e) : OddModel (curveOfOddRoots hg he) g := by
  let φ : HyperellipticFieldOfRoots e ≃ₐ[C] (curveOfOddRoots hg he).toScheme.functionField :=
    (twoChartModel.functionFieldEquiv (hF := isFunctionField_hyperellipticFieldOfRoots e)
      (hx := (transcendental_hyperellipticRootX e).ne_zero)
      (transcendental_hyperellipticRootX e)).symm
  refine ⟨φ (hyperellipticRootX e), φ (AdjoinRoot.root (hyperellipticPoly e)), e, hg, ?_, he,
    ?_, ?_⟩
  · exact fun h ↦ transcendental_hyperellipticRootX e (by simpa using h.algHom φ.symm.toAlgHom)
  · rw [← map_pow, hyperellipticRootY_sq, map_prod]
    exact Finset.prod_congr rfl fun t _ ↦ by simp [AlgEquiv.commutes]
  · refine SetLike.ext fun z ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    set K := C⟮φ (hyperellipticRootX e)⟯⟮φ (AdjoinRoot.root (hyperellipticPoly e))⟯
    have hxK : φ (hyperellipticRootX e) ∈ K :=
      IntermediateField.algebraMap_mem K
        ⟨φ (hyperellipticRootX e), IntermediateField.mem_adjoin_simple_self _ _⟩
    have hpoly : ∀ p : C[X],
        φ (algebraMap (RatFunc C) (HyperellipticFieldOfRoots e)
          (algebraMap C[X] (RatFunc C) p)) ∈ K := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add _ _ h₁ h₂ => simp only [map_add]; exact add_mem h₁ h₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, map_mul, map_pow,
          ← IsScalarTower.algebraMap_apply C (RatFunc C) (HyperellipticFieldOfRoots e),
          ← hyperellipticRootX, map_mul, map_pow, AlgEquiv.commutes]
        exact mul_mem (K.algebraMap_mem a) (pow_mem hxK n)
    obtain ⟨w, rfl⟩ := φ.surjective z
    induction w using AdjoinRoot.induction_on with
    | ih q =>
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum]
      refine sum_mem fun k _ ↦ ?_
      rw [map_mul, map_pow, ← RatFunc.num_div_denom (q.coeff k), map_div₀, map_div₀]
      exact mul_mem (div_mem (hpoly _) (hpoly _))
        (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)

theorem genus_curveOfOddRoots [IsAlgClosed C] [CharZero C] {g : ℕ} (hg : 1 ≤ g)
    {e : Fin (2 * g + 1) → C} (he : Function.Injective e) :
    (curveOfOddRoots hg he).toScheme.genus C = g :=
  (oddModelOfOddRoots hg he).genus_eq

theorem isEllipticCurve_curveOfOddRoots [IsAlgClosed C] [CharZero C]
    {e : Fin 3 → C} (he : Function.Injective e) :
    IsEllipticCurve (curveOfOddRoots (le_rfl : 1 ≤ 1) he) :=
  (oddModelOfOddRoots le_rfl he).isEllipticCurve rfl

theorem isHyperellipticCurve_curveOfOddRoots [CharZero C] {g : ℕ} (hg2 : 2 ≤ g)
    {e : Fin (2 * g + 1) → C} (he : Function.Injective e) :
    IsHyperellipticCurve (curveOfOddRoots (by omega : 1 ≤ g) he) :=
  (oddModelOfOddRoots (by omega : 1 ≤ g) he).isHyperellipticCurve hg2

/-- Branch roots `0, 2, -2` of `E₀ : y ^ 2 = x ^ 3 - 4 x` (`NGADE.tex:455`). -/
def exampleEllipticRoots : Fin 3 → C := ![0, 2, -2]

theorem exampleEllipticRoots_injective [CharZero C] :
    Function.Injective (exampleEllipticRoots (C := C)) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [exampleEllipticRoots] at h ⊢ <;> norm_num at h

/-- The elliptic curve `E₀ : y ^ 2 = x ^ 3 - 4 x` (`NGADE.tex:455`). -/
def exampleEllipticCurve [CharZero C] : RegularProperCurveCat C :=
  curveOfOddRoots le_rfl exampleEllipticRoots_injective

theorem isEllipticCurve_exampleEllipticCurve [IsAlgClosed C] [CharZero C] :
    IsEllipticCurve (exampleEllipticCurve (C := C)) :=
  isEllipticCurve_curveOfOddRoots exampleEllipticRoots_injective

/-- Branch roots `0, -1, -2, 2, 3` of `H₀ : y ^ 2 = x(x+1)(x+2)(x-2)(x-3)` (`NGADE.tex:463`). -/
def exampleHyperellipticRoots : Fin 5 → C := ![0, -1, -2, 2, 3]

theorem exampleHyperellipticRoots_injective [CharZero C] :
    Function.Injective (exampleHyperellipticRoots (C := C)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [exampleHyperellipticRoots] at h ⊢ <;> norm_num at h

/-- The genus-2 hyperelliptic curve `H₀ : y ^ 2 = x(x+1)(x+2)(x-2)(x-3)` (`NGADE.tex:463`). -/
def exampleHyperellipticCurve [CharZero C] : RegularProperCurveCat C :=
  curveOfOddRoots (by omega : 1 ≤ 2) exampleHyperellipticRoots_injective

theorem isHyperellipticCurve_exampleHyperellipticCurve [CharZero C] :
    IsHyperellipticCurve (exampleHyperellipticCurve (C := C)) :=
  isHyperellipticCurve_curveOfOddRoots le_rfl exampleHyperellipticRoots_injective

end CurveConstruction

section DivisorAndParity
variable {C : Type*} [Field C] {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
namespace OddModel

private theorem kord_smul [IsAlgClosed C] [CharZero C] {f : X.toScheme.functionField} (hf : f ≠ 0)
    {ω : Ω[X.toScheme.functionField⁄C]} (hω : ω ≠ 0) (P : Place C X.toScheme.functionField) :
    kord (smul_ne_zero hf hω) P = P.ord f + kord hω P := by
  let uf : X.toScheme.functionFieldˣ := Units.mk0 f hf
  have hcongr := kdiv_congr (show f • ω = uf • ω from rfl) (smul_ne_zero hf hω)
    (smul_ne_zero uf.ne_zero hω)
  rw [← coeff_kdiv, hcongr, kdiv_smul hω uf, WeilDivisor.coeff_add,
    Divisor.coeff_principal, coeff_kdiv]; rfl

/-- The rational function coefficient of the meromorphic `1`-form in `\ref{1-form-elliptic}`
and `\ref{1-form-H}` (`NGADE.tex:217, 250`). -/
def meromorphicCoeff {r n m : ℕ} (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C)
    (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    X.toScheme.functionField :=
  (∏ i : Fin r, (M.x - algebraMap C X.toScheme.functionField (xP i)) ^ (u i)) *
    (∏ j : Fin n, (M.x - algebraMap C X.toScheme.functionField (xR j)))⁻¹ *
    (∏ s : Fin m, (M.x - algebraMap C X.toScheme.functionField (xS s)) ^ (w s))⁻¹ *
    (∏ t : Fin (2 * g + 1), (M.x - algebraMap C X.toScheme.functionField (M.e t)) ^ (k t)) *
    M.y ^ l

/-- The class of meromorphic `1`-forms on `X` defined in `\ref{1-form-elliptic}` and
`\ref{1-form-H}` (`NGADE.tex:217, 250`). -/
def meromorphicForm {r n m : ℕ} (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C)
    (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    Ω[X.toScheme.functionField⁄C] :=
  M.meromorphicCoeff xP u xR xS w k l • D C X.toScheme.functionField M.x

theorem meromorphicForm_def {r n m : ℕ} (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C)
    (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    M.meromorphicForm xP u xR xS w k l =
      M.meromorphicCoeff xP u xR xS w k l • D C X.toScheme.functionField M.x := by
  rw [meromorphicForm]

theorem meromorphicCoeff_ne_zero {r n m : ℕ} (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C)
    (xS : Fin m → C) (w : Fin m → ℕ) (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    M.meromorphicCoeff xP u xR xS w k l ≠ 0 := by
  rw [meromorphicCoeff]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_)
    (zpow_ne_zero l M.y_ne_zero)
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _)
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ M.x_sub_ne_zero _)
  · exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _))
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (M.x_sub_ne_zero _)

theorem meromorphicForm_ne_zero [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    M.meromorphicForm xP u xR xS w k l ≠ 0 := by
  rw [meromorphicForm_def]
  exact smul_ne_zero (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero

/-- Order of `M.meromorphicCoeff` at a place `P` of `X`. -/
theorem ord_meromorphicCoeff (P : Place C X.toScheme.functionField) {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    P.ord (M.meromorphicCoeff xP u xR xS w k l) =
      (∑ i : Fin r, (u i : ℤ) * P.ord (M.x - algebraMap C _ (xP i))) -
      (∑ j : Fin n, P.ord (M.x - algebraMap C _ (xR j))) -
      (∑ s : Fin m, (w s : ℤ) * P.ord (M.x - algebraMap C _ (xS s))) +
      (∑ t : Fin (2 * g + 1), k t * P.ord (M.x - algebraMap C _ (M.e t))) + l * P.ord M.y := by
  have h1 : ∏ i : Fin r, (M.x - algebraMap C _ (xP i)) ^ u i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _)
  have h2 : ∏ j : Fin n, (M.x - algebraMap C _ (xR j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ M.x_sub_ne_zero _
  have h3 : ∏ s : Fin m, (M.x - algebraMap C _ (xS s)) ^ w s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _)
  have h4 : ∏ t : Fin (2 * g + 1), (M.x - algebraMap C _ (M.e t)) ^ k t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (M.x_sub_ne_zero _)
  rw [meromorphicCoeff,
    P.ord_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (inv_ne_zero h2)) (inv_ne_zero h3)) h4)
      (zpow_ne_zero l M.y_ne_zero),
    P.ord_mul (mul_ne_zero (mul_ne_zero h1 (inv_ne_zero h2)) (inv_ne_zero h3)) h4,
    P.ord_mul (mul_ne_zero h1 (inv_ne_zero h2)) (inv_ne_zero h3),
    P.ord_mul h1 (inv_ne_zero h2), Place.ord_inv, Place.ord_inv, Place.ord_zpow,
    P.ord_prod _ fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _),
    P.ord_prod _ fun _ _ ↦ M.x_sub_ne_zero _,
    P.ord_prod _ fun _ _ ↦ pow_ne_zero _ (M.x_sub_ne_zero _),
    P.ord_prod _ fun _ _ ↦ zpow_ne_zero _ (M.x_sub_ne_zero _)]
  simp only [Place.ord_pow, Place.ord_zpow]; ring

/-- Order of `M.meromorphicForm` at `∞` (`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_inftyPlace [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) M.inftyPlace =
      2 * (n : ℤ) + ∑ s : Fin m, 2 * (w s : ℤ) - ∑ i : Fin r, 2 * (u i : ℤ) -
        ∑ t : Fin (2 * g + 1), 2 * k t - l * (2 * (g : ℤ) + 1) - 3 := by
  have hsmul := kord_smul (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero M.inftyPlace
  change kord (M.meromorphicForm_ne_zero xP u xR xS w k l) M.inftyPlace = _ at hsmul
  rw [hsmul, M.ord_meromorphicCoeff, M.kord_Dx_inftyPlace, M.ord_inftyPlace_y]
  simp only [M.ord_inftyPlace_x_sub, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]; ring

/-- Order of `M.meromorphicForm` at `∞` in the elliptic case `g = 1` (`\ref{1-form-elliptic}`,
`NGADE.tex:220`). -/
theorem kord_meromorphicForm_elliptic_inftyPlace [IsAlgClosed C] [CharZero C]
    (M₁ : OddModel X 1) {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin 3 → ℤ) (l : ℤ) :
    kord (M₁.meromorphicForm_ne_zero xP u xR xS w k l) M₁.inftyPlace =
      2 * (n : ℤ) + ∑ s : Fin m, 2 * (w s : ℤ) - ∑ i : Fin r, 2 * (u i : ℤ) -
        ∑ t : Fin 3, 2 * k t - 3 * l - 3 := by
  rw [M₁.kord_meromorphicForm_inftyPlace]; push_cast; ring

/-- Order of `M.meromorphicForm` at a finite branch place `T_t = (e_t, 0)` equals
`2 * k t + l + 1` (`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_specialPlace [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) (t : Fin (2 * g + 1))
    (hxP : ∀ i, M.e t ≠ xP i) (hxR : ∀ j, M.e t ≠ xR j) (hxS : ∀ s, M.e t ≠ xS s) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.specialPlace t) = 2 * k t + l + 1 := by
  have hsmul :=
    kord_smul (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero (M.specialPlace t)
  change kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.specialPlace t) = _ at hsmul
  rw [hsmul, M.ord_meromorphicCoeff, M.kord_Dx_specialPlace t, M.ord_specialPlace_y]
  simp only [M.ord_specialPlace_x_sub_of_ne t (hxP _), M.ord_specialPlace_x_sub_of_ne t (hxR _),
    M.ord_specialPlace_x_sub_of_ne t (hxS _), mul_zero, Finset.sum_const_zero]
  rw [Finset.sum_eq_single t
    (fun s _ hs ↦ by rw [M.ord_specialPlace_x_sub_of_ne t fun h ↦ hs (M.he h).symm, mul_zero])
    (fun ht ↦ (ht (Finset.mem_univ t)).elim), M.ord_specialPlace_x_sub_self t]; ring

private theorem ord_x_sub_eq_zero_of_ord_one {P : Place C X.toScheme.functionField} {a b : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hba : b ≠ a) :
    P.ord (M.x - algebraMap C X.toScheme.functionField b) = 0 := by
  have h := P.ord_add_eq_min_of_ord_ne (M.x_sub_ne_zero a)
    ((_root_.map_ne_zero _).mpr (sub_ne_zero.mpr hba.symm)) (by rw [hPa, P.ord_algebraMap]; decide)
  rw [show (M.x - algebraMap C _ a) + algebraMap C _ (a - b) = M.x - algebraMap C _ b by
    simp only [map_sub]; ring, hPa, P.ord_algebraMap] at h; omega

private theorem sum_ord_x_sub_eq_of_injective {d : ℕ} {v : Fin d → C} (hv : Function.Injective v)
    {P : Place C X.toScheme.functionField} {a : C} {i₀ : Fin d}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hi₀ : v i₀ = a)
    (c : Fin d → ℤ) :
    ∑ i : Fin d, c i * P.ord (M.x - algebraMap C X.toScheme.functionField (v i)) = c i₀ := by
  rw [Finset.sum_eq_single i₀
    (fun i _ hi ↦ by rw [M.ord_x_sub_eq_zero_of_ord_one hPa (hi₀ ▸ hv.ne hi), mul_zero])
    (fun h ↦ (h (Finset.mem_univ _)).elim), hi₀, hPa, mul_one]

/-- Order of `M.meromorphicForm` at any ordinary place `P` above `a` where `x - a` is a
uniformizer and `a` avoids the finite branch roots `M.e` (`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_ordinary_eq [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0)
    (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P =
      (∑ i : Fin r, (u i : ℤ) * P.ord (M.x - algebraMap C X.toScheme.functionField (xP i))) -
      (∑ j : Fin n, P.ord (M.x - algebraMap C X.toScheme.functionField (xR j))) -
      (∑ s : Fin m, (w s : ℤ) * P.ord (M.x - algebraMap C X.toScheme.functionField (xS s))) := by
  have hsmul := kord_smul (M.meromorphicCoeff_ne_zero xP u xR xS w k l) M.D_x_ne_zero P
  change kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = _ at hsmul
  rw [hsmul, M.ord_meromorphicCoeff, M.kord_Dx_of_ord_x_sub_eq_one hPa, hy0]
  simp only [M.ord_x_sub_eq_zero_of_ord_one hPa (he _), mul_zero, Finset.sum_const_zero, add_zero]

/-- Order of `M.meromorphicForm` at an ordinary place `P` above `a` where `x - a` is a
uniformizer and `a` avoids all poles and branch roots (`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_ordinary [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0)
    (hxR : ∀ j, xR j ≠ a) (hxS : ∀ s, xS s ≠ a) (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P =
      ∑ i : Fin r, (u i : ℤ) * P.ord (M.x - algebraMap C X.toScheme.functionField (xP i)) := by
  rw [M.kord_meromorphicForm_ordinary_eq xP u xR xS w k l hPa hy0 he]
  simp only [M.ord_x_sub_eq_zero_of_ord_one hPa (hxR _),
    M.ord_x_sub_eq_zero_of_ord_one hPa (hxS _), mul_zero, Finset.sum_const_zero, sub_zero]

/-- Order of `M.meromorphicForm` at an ordinary zero `P` above `xP i₀ = a` (`NGADE.tex:220,
254`). -/
theorem kord_meromorphicForm_ordinary_zero [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    {i₀ : Fin r} (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hy0 : P.ord M.y = 0) (hxP : Function.Injective xP) (hi₀ : xP i₀ = a)
    (hxR : ∀ j, xR j ≠ a) (hxS : ∀ s, xS s ≠ a) (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = (u i₀ : ℤ) := by
  rw [M.kord_meromorphicForm_ordinary xP u xR xS w k l hPa hy0 hxR hxS he,
    M.sum_ord_x_sub_eq_of_injective hxP hPa hi₀ fun i ↦ (u i : ℤ)]

/-- Order of `M.meromorphicForm` at an ordinary simple pole `P` above `xR j₀ = a`
(`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_ordinary_simplePole [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    {j₀ : Fin n} (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hy0 : P.ord M.y = 0) (hxP : ∀ i, xP i ≠ a) (hxR : Function.Injective xR) (hj₀ : xR j₀ = a)
    (hxS : ∀ s, xS s ≠ a) (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = -1 := by
  rw [M.kord_meromorphicForm_ordinary_eq xP u xR xS w k l hPa hy0 he]
  have hR := M.sum_ord_x_sub_eq_of_injective hxR hPa hj₀ (fun _ ↦ 1)
  simp only [one_mul] at hR
  simp only [M.ord_x_sub_eq_zero_of_ord_one hPa (hxP _),
    M.ord_x_sub_eq_zero_of_ord_one hPa (hxS _), mul_zero, Finset.sum_const_zero, hR, sub_zero,
    zero_sub]

/-- Order of `M.meromorphicForm` at an ordinary higher pole `P` above `xS s₀ = a`
(`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_ordinary_higherPole [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    {s₀ : Fin m} (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hy0 : P.ord M.y = 0) (hxP : ∀ i, xP i ≠ a) (hxR : ∀ j, xR j ≠ a)
    (hxS : Function.Injective xS) (hs₀ : xS s₀ = a) (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = -(w s₀ : ℤ) := by
  rw [M.kord_meromorphicForm_ordinary_eq xP u xR xS w k l hPa hy0 he]
  simp only [M.ord_x_sub_eq_zero_of_ord_one hPa (hxP _),
    M.ord_x_sub_eq_zero_of_ord_one hPa (hxR _), mul_zero, Finset.sum_const_zero, sub_zero,
    zero_sub, M.sum_ord_x_sub_eq_of_injective hxS hPa hs₀ fun s ↦ (w s : ℤ)]

/-- Order of `M.meromorphicForm` at an ordinary place `P` above `a` outside the support of zeros,
poles, and branch points (`NGADE.tex:220, 254`). -/
theorem kord_meromorphicForm_ordinary_ne [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) (l : ℤ) {P : Place C X.toScheme.functionField} {a : C}
    (hPa : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1) (hy0 : P.ord M.y = 0)
    (hxP : ∀ i, xP i ≠ a) (hxR : ∀ j, xR j ≠ a) (hxS : ∀ s, xS s ≠ a) (he : ∀ t, M.e t ≠ a) :
    kord (M.meromorphicForm_ne_zero xP u xR xS w k l) P = 0 := by
  rw [M.kord_meromorphicForm_ordinary xP u xR xS w k l hPa hy0 hxR hxS he]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [M.ord_x_sub_eq_zero_of_ord_one hPa (hxP i), mul_zero]

/-- If `l` is even, `M.meromorphicForm` is pulled back from `ℙ¹_C` along `M.projX` and is
therefore an old `1`-form (`NGADE.tex:257`). -/
theorem isOld_meromorphicForm_of_even [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) {l : ℤ} (hl : Even l) :
    IsOld (M.meromorphicForm xP u xR xS w k l) := by
  obtain ⟨q, rfl⟩ := hl; let _ := M.ratFuncAlgebra
  let xP1 : (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField :=
    (p1Equiv (C := C)).symm RatFunc.X
  let cP1 (a : C) : (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField :=
    xP1 - algebraMap C _ a
  have hcP1 : ∀ a : C, M.ratFuncAlgHom (cP1 a) =
      M.x - algebraMap C X.toScheme.functionField a := fun a ↦ by
    simp only [cP1, xP1, map_sub, AlgHom.commutes]
    rw [M.ratFuncAlgHom_apply_symm, algebraMap_ratFuncAlgebraOfTranscendental_X]
  let coeffP1 : (RegularProperCurveCat.projectiveLineCurve C).toScheme.functionField :=
    (∏ i : Fin r, cP1 (xP i) ^ (u i)) * (∏ j : Fin n, cP1 (xR j))⁻¹ *
      (∏ s : Fin m, cP1 (xS s) ^ (w s))⁻¹ * (∏ t : Fin (2 * g + 1), cP1 (M.e t) ^ (k t)) *
      (∏ t : Fin (2 * g + 1), cP1 (M.e t)) ^ q
  have hpb : pullbackDifferential M.projX (coeffP1 • D C _ xP1) =
      M.meromorphicForm xP u xR xS w k (q + q) := by
    rw [pullbackDifferential_smul, M.pullbackDifferential_projX_D, meromorphicForm_def,
      meromorphicCoeff]
    congr 1; rw [projX_def, RegularProperCurveCat.functionFieldAlgHom_homOfAlgHom]
    have hyq : M.y ^ (q + q) = (∏ t : Fin (2 * g + 1),
        (M.x - algebraMap C X.toScheme.functionField (M.e t))) ^ q := by
      rw [← two_mul, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, M.hy_sq]
    simp only [coeffP1, map_mul, map_inv₀, map_pow, map_zpow₀, map_prod, hcP1, hyq]
  exact (isOld_iff _).mpr ⟨RegularProperCurveCat.projectiveLineCurve C, M.projX,
    coeffP1 • D C _ xP1, M.projX_degree.ge, fun h0 ↦ M.meromorphicForm_ne_zero xP u xR xS w k
      (q + q) (by rw [← hpb, h0, pullbackDifferential_zero]), hpb⟩

/-- If `l` is odd, `M.meromorphicForm` has even order at every finite branch place `T_t`
(`NGADE.tex:257`). -/
theorem even_kord_meromorphicForm_specialPlace_of_odd [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) {l : ℤ} (hl : Odd l) (t : Fin (2 * g + 1))
    (hxP : ∀ i, M.e t ≠ xP i) (hxR : ∀ j, M.e t ≠ xR j) (hxS : ∀ s, M.e t ≠ xS s) :
    Even (kord (M.meromorphicForm_ne_zero xP u xR xS w k l) (M.specialPlace t)) := by
  rw [M.kord_meromorphicForm_specialPlace xP u xR xS w k l t hxP hxR hxS]
  obtain ⟨q, rfl⟩ := hl; exact ⟨k t + q + 1, by ring⟩

/-- If `l` is odd, `M.meromorphicForm` has even order at `∞` (`NGADE.tex:257`). -/
theorem even_kord_meromorphicForm_inftyPlace_of_odd [IsAlgClosed C] [CharZero C] {r n m : ℕ}
    (xP : Fin r → C) (u : Fin r → ℕ) (xR : Fin n → C) (xS : Fin m → C) (w : Fin m → ℕ)
    (k : Fin (2 * g + 1) → ℤ) {l : ℤ} (hl : Odd l) :
    Even (kord (M.meromorphicForm_ne_zero xP u xR xS w k l) M.inftyPlace) := by
  rw [M.kord_meromorphicForm_inftyPlace]; obtain ⟨q, rfl⟩ := hl
  refine ⟨(n : ℤ) + ∑ s : Fin m, (w s : ℤ) - ∑ i : Fin r, (u i : ℤ) -
    ∑ t : Fin (2 * g + 1), k t - q * (2 * (g : ℤ) + 1) - (g : ℤ) - 2, ?_⟩
  simp only [← Finset.mul_sum]; ring

end OddModel
end DivisorAndParity

section OrdinaryPoleResidues
variable {C : Type*} [Field C] {X : RegularProperCurveCat C} {g : ℕ} (M : OddModel X g)
namespace OddModel

private theorem ord_y_eq_zero_of_ord_y_sub_pos {P : Place C X.toScheme.functionField} {b : C}
    (hb : b ≠ 0) (hyb : 0 < P.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    P.ord M.y = 0 := by
  by_contra h0
  have hne : P.ord M.y ≠ P.ord (-algebraMap C X.toScheme.functionField b) := by
    rw [Place.ord_neg, P.ord_algebraMap]; exact h0
  have heq := P.ord_add_eq_min_of_ord_ne M.y_ne_zero
    (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hb)) hne
  rw [← sub_eq_add_neg, Place.ord_neg, P.ord_algebraMap] at heq; omega

/-- Residue of `(c / (x - a)) * (dx / y)` at an ordinary place `P = (a, b)` (`b ≠ 0`) equals
`c * b⁻¹` (`NGADE.tex:562, 566`). -/
theorem kres_const_div_x_sub_mul_inv_y [IsAlgClosed C] [CharZero C]
    {P : Place C X.toScheme.functionField} {a b : C} (c : C)
    (hb : b ≠ 0) (ht : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hyb : 0 < P.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres P ((algebraMap C X.toScheme.functionField c /
      (M.x - algebraMap C X.toScheme.functionField a) * M.y⁻¹) •
      D C X.toScheme.functionField M.x) = c * b⁻¹ := by
  have hP := placeDegree_eq_one X P
  let t := M.x - algebraMap C X.toScheme.functionField a
  have hD : D C X.toScheme.functionField M.x = D C X.toScheme.functionField t := by
    simp only [t, map_sub, Derivation.map_algebraMap, sub_zero]
  rw [kres_def, hD, P.kaehlerResidueOfPerfectField_smul_D hP ht X.isFunctionField]
  have hy0 : P.ord M.y = 0 := M.ord_y_eq_zero_of_ord_y_sub_pos hb hyb
  have hdiff : algebraMap C X.toScheme.functionField c / t * M.y⁻¹ -
      (c * b⁻¹) • t⁻¹ ∈ P.integers := by
    rw [Algebra.smul_def]
    by_cases hc : c = 0
    · simp [hc, P.integers.zero_mem]
    · rw [Place.mem_integers_iff_ord_nonneg]
      have hid : algebraMap C X.toScheme.functionField c / t * M.y⁻¹ -
          algebraMap C X.toScheme.functionField (c * b⁻¹) * t⁻¹ =
          -(algebraMap C X.toScheme.functionField (c * b⁻¹) * M.y⁻¹ *
            (M.y - algebraMap C X.toScheme.functionField b) * t⁻¹) := by
        have hb0 : algebraMap C X.toScheme.functionField b ≠ 0 := (_root_.map_ne_zero _).mpr hb
        simp only [map_mul, map_inv₀, div_eq_mul_inv]
        field_simp [M.y_ne_zero, hb0, M.x_sub_ne_zero a]; ring
      have hyb0 : M.y - algebraMap C X.toScheme.functionField b ≠ 0 :=
        fun h ↦ by rw [h, Place.ord_zero] at hyb; exact lt_irrefl 0 hyb
      have hc0 : algebraMap C X.toScheme.functionField (c * b⁻¹) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (mul_ne_zero hc (inv_ne_zero hb))
      have hcy0 := mul_ne_zero hc0 (inv_ne_zero M.y_ne_zero)
      rw [hid, Place.ord_neg, P.ord_mul (mul_ne_zero hcy0 hyb0) (inv_ne_zero (M.x_sub_ne_zero a)),
        P.ord_mul hcy0 hyb0, P.ord_mul hc0 (inv_ne_zero M.y_ne_zero),
        P.ord_algebraMap, Place.ord_inv, Place.ord_inv, hy0, ht]; omega
  rw [P.residue_eq_of_sub_mem_integers hP ht hdiff, map_smul,
    P.residue_inv_uniformizer hP ht, smul_eq_mul, mul_one]

/-- At the hyperelliptic conjugate `M.conjugatePlace P = (a, -b)`, the residue of
`(c / (x - a)) * (dx / y)` is `- (c * b⁻¹)`. -/
theorem kres_conjugatePlace_const_div_x_sub_mul_inv_y [IsAlgClosed C] [CharZero C]
    {P : Place C X.toScheme.functionField} {a b : C} (c : C)
    (hb : b ≠ 0) (ht : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hyb : 0 < P.ord (M.y - algebraMap C X.toScheme.functionField b)) :
    kres (M.conjugatePlace P) ((algebraMap C X.toScheme.functionField c /
      (M.x - algebraMap C X.toScheme.functionField a) * M.y⁻¹) •
      D C X.toScheme.functionField M.x) = -(c * b⁻¹) := by
  have hyb' : 0 < (M.conjugatePlace P).ord (M.y - algebraMap C X.toScheme.functionField (-b)) := by
    rw [M.ord_conjugatePlace, map_sub, M.involution_y, AlgEquiv.commutes, map_neg,
      show -M.y - -algebraMap C _ b = -(M.y - algebraMap C _ b) by ring, Place.ord_neg]; exact hyb
  rw [M.kres_const_div_x_sub_mul_inv_y c (neg_ne_zero.mpr hb)
    ((M.ord_conjugatePlace_x_sub P a).trans ht) hyb', inv_neg, mul_neg]

/-- Any regular function `f` at an ordinary place `P = (a, b)` (`b ≠ 0`, `0 ≤ P.ord f`) gives
zero residue for `f * (dx / y)` (`NGADE.tex:562, 566`). -/
theorem kres_regular_mul_inv_y [IsAlgClosed C] [CharZero C]
    {P : Place C X.toScheme.functionField} {a b : C} {f : X.toScheme.functionField}
    (hb : b ≠ 0) (ht : P.ord (M.x - algebraMap C X.toScheme.functionField a) = 1)
    (hyb : 0 < P.ord (M.y - algebraMap C X.toScheme.functionField b)) (hf : 0 ≤ P.ord f) :
    kres P ((f * M.y⁻¹) • D C X.toScheme.functionField M.x) = 0 := by
  have hP := placeDegree_eq_one X P
  rw [kres_def, show D C X.toScheme.functionField M.x =
      D C X.toScheme.functionField (M.x - algebraMap C X.toScheme.functionField a) by
    simp only [map_sub, Derivation.map_algebraMap, sub_zero],
    P.kaehlerResidueOfPerfectField_smul_D hP ht X.isFunctionField]
  refine P.residue_eq_zero_of_mem_integers hP ht ?_
  by_cases hf0 : f = 0
  · simp [hf0, P.integers.zero_mem]
  · rw [Place.mem_integers_iff_ord_nonneg, P.ord_mul hf0 (inv_ne_zero M.y_ne_zero),
      Place.ord_inv, M.ord_y_eq_zero_of_ord_y_sub_pos hb hyb]; omega

end OddModel
end OrdinaryPoleResidues
end Papers.arxiv_2408_00302
