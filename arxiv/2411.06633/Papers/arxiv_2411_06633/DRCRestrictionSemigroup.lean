module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Matthias Fresacher, P.A. Azeef
   Muhammed, Timothy Stokes, "Categorical representation of DRC-semigroups", arXiv:2411.06633,
   https://arxiv.org/abs/2411.06633, DOI: https://doi.org/10.1016/j.jalgebra.2025.11.006.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.RegularStar
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Papers.arxiv_2411_06633.EhresmannSemigroup

/-!
# DRC-Restriction Semigroups and Subclass Hierarchy

Formalization of `\label{subsect:rest}` (`DRCRestrictionSemigroup`) and Figure 1 from `DRC.tex`:
restriction to projections,
equivalence with coinciding `leql` and `leqr` orders (Die--Wang), full-subcategory embedding and
equivalence `DRCRCat ≌ OrderedCPCCat`, down-set projection-algebra isomorphisms `vtMapPAEquiv`
and `vdMapPAEquiv`, repaired `(G1b)`-type identities, $b$-linked pairs (`IsRestrLinkedPair`),
simplifications `\eqref{eq:pbsebf}` and `\eqref{eq:easier}`, double-restriction collapse, the
4-element non-symmetric witness `NonSymmDRCRest`, and the `RestrictionSemigroup` /
`RegularStarSemigroup` / `InverseSemigroup` hierarchy with strict separation witnesses.

## Main declarations

- **DRC-restriction semigroups and categorical correspondence**: `DRCRestrictionSemigroup`,
  `DRCRestrictionSemigroup.ext`, `DRCRestrictionSemigroup.ext_of_drc`,
  `DRCRestrictionSemigroup.instMulOpposite`, `drcRestriction_iff_proj`,
  `drcRestriction_iff_leql_iff_leqr`, `IsDRCRestriction`, `drcrProperty`, `DRCRCat`,
  `drcrToDRCFunctor`, `IsOrderedCPC`, `orderedCPCProperty`, `OrderedCPCCat`,
  `drcrEquivOrderedCPC`.
- **Down-set morphisms, `(G1b)`, linked pairs, and restrictions**: `proj_mul_eq_mul_vtMap`,
  `mul_proj_eq_vdMap_mul`, `leftRestrict_eq_rightRestrict_vtMap`,
  `rightRestrict_eq_leftRestrict_vdMap`, `iicProjAlg`, `vtMap_vdMap_inv`, `vdMap_vtMap_inv`,
  `vtMapPAEquiv`, `vdMapPAEquiv`, `drcr_de_thMap_eq`, `drcr_th_deMap_eq`,
  `drcr_thMap_deMap_eq`, `drcr_deMap_thMap_eq`, `IsRestrLinkedPair`,
  `drcr_isRestrLinkedPair_projE_projFFinal`, `drcr_projE_linked`, `drcr_projE1_linked`,
  `drcr_projE2_linked`, `drcr_projF1_linked`, `drcr_projF2_linked`, `drcr_projFFinal_linked`,
  `drcr_lamMor_linked`, `drcr_rhoMor_linked`,
  `drcr_projE1_of_linked`, `drcr_projE2_of_linked`, `drcr_projF1_of_linked`,
  `drcr_projF2_of_linked`, `drcr_rightRestrict_leftRestrict_eq`,
  `drcr_leftRestrict_rightRestrict_eq`.
- **Non-symmetric witness and erratum counterexample**: `NonSymmDRCRest`,
  `NonSymmDRCRest.instDRCRestrictionSemigroup`, `NonSymmDRCRest.non_symmetric_projAlg`,
  `NonSymmDRCRest.thMap_three_ne_deMap`, `NonSymmDRCRest.vtMap_three_ne_vdMap`,
  `NonSymmDRCRest.literal_G1b_counterexample`.
- **Subclass hierarchy and separations**: `RestrictionSemigroup`, `regularStarToDRCRestriction`,
  `regularStarToDRCRestriction_projSet`, `inverseToRestriction`,
  `inverseToRestriction_projSet`, `RectBandTwo.instRegularStarSemigroup`,
  `RectBandTwo.instDRCRestrictionSemigroup`, `RectBandTwo.regularStar_not_ehresmann`,
  `ThreeElemEhresmann.ehresmann_not_drcRestriction`,
  `NonSymmDRCRest.drcRestriction_not_ehresmann_not_regular`, `multNatRestrictionSemigroup`,
  `multNat_restriction_not_regular`.

## Source correspondence

- `DRC.tex`:
  - Figure 1 (`\label{fig:sgps}`, lines 538–569): `RestrictionSemigroup`,
    `regularStarToDRCRestriction`, `inverseToRestriction`, and separation witnesses.
  - Subsection `\label{subsect:rest}` (lines 3376–3388): `DRCRestrictionSemigroup`,
    `drcRestriction_iff_proj`, `drcRestriction_iff_leql_iff_leqr`, `DRCRCat`, `OrderedCPCCat`,
    `drcrEquivOrderedCPC`, `vtMapPAEquiv`, `vdMapPAEquiv`, `drcr_de_thMap_eq`,
    `drcr_th_deMap_eq`, `IsRestrLinkedPair`, `\eqref{eq:pbsebf}`, `\eqref{eq:easier}`,
    double-restriction collapse, and `NonSymmDRCRest`.

## Formalization Notes

- In `DRC.tex`, Subsection `\label{subsect:rest}` (line 3387)
  states that every DRC-restriction semigroup satisfies `\eqref{eq:G1b}` (line 3170:
  `\theta_{p\Theta_a} = \Delta_a\theta_p\Theta_a`, i.e.,
  `th (thMap a p) t = thMap a (th p (deMap a t))`), referencing the symmetric regular-$*$
  identity. In a non-symmetric DRC-restriction semigroup, the literal `\theta`/`\theta` form
  fails (`NonSymmDRCRest.literal_G1b_counterexample` at `a = 1`, `p = 1`, `t = 2`: `0 ≠ 1`),
  and the valid laws are the repaired identities `de (thMap a p) t = thMap a (de p (deMap a t))`
  (`drcr_de_thMap_eq`) and `th (deMap a q) t = deMap a (th q (thMap a t))` (`drcr_th_deMap_eq`).
- All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open ProjectionAlgebra (th de)

universe u v

/-! ### 1. DRC-restriction semigroups and `DRCRCat ≌ OrderedCPCCat` -/

/-- A DRC-restriction semigroup (Die--Wang): a DRC-semigroup satisfying the left and right
restriction commutation laws `d (a * b) * a = a * d (r a * b)` and
`a * r (b * a) = r (b * d a) * a`. -/
class DRCRestrictionSemigroup (S : Type u) extends DRCSemigroup S where
  /-- Left restriction commutation law `d (a * b) * a = a * d (r a * b)`. -/
  d_mul_left_comm : ∀ a b : S, d (a * b) * a = a * d (r a * b)
  /-- Right restriction commutation law `a * r (b * a) = r (b * d a) * a`. -/
  mul_r_right_comm : ∀ a b : S, a * r (b * a) = r (b * d a) * a

namespace DRCRestrictionSemigroup

/-- Extensionality for `DRCRestrictionSemigroup` structures on the same carrier `S`. -/
@[ext] theorem ext {S : Type u} {r₁ r₂ : DRCRestrictionSemigroup S}
    (hmul : ∀ a b : S, r₁.mul a b = r₂.mul a b)
    (hd : ∀ a : S, r₁.d a = r₂.d a) (hr : ∀ a : S, r₁.r a = r₂.r a) : r₁ = r₂ := by
  have hdrc : r₁.toDRCSemigroup = r₂.toDRCSemigroup := DRCSemigroup.ext hmul hd hr
  cases r₁; cases r₂; dsimp only at hdrc; subst hdrc; rfl

/-- Extensionality for `DRCRestrictionSemigroup` structures sharing a given `DRCSemigroup`
instance. -/
theorem ext_of_drc {S : Type u} [drc : DRCSemigroup S] {r₁ r₂ : DRCRestrictionSemigroup S}
    (h₁ : r₁.toDRCSemigroup = drc := by rfl) (h₂ : r₂.toDRCSemigroup = drc := by rfl) :
    r₁ = r₂ := by
  have hdrc : r₁.toDRCSemigroup = r₂.toDRCSemigroup := h₁.trans h₂.symm
  cases r₁; cases r₂; dsimp only at hdrc; subst hdrc; rfl

/-- Opposite DRC-restriction semigroup structure on `Sᵐᵒᵖ`. -/
instance instMulOpposite {S : Type u} [DRCRestrictionSemigroup S] :
    DRCRestrictionSemigroup Sᵐᵒᵖ where
  d_mul_left_comm x y := MulOpposite.unop_injective (by
    change x.unop * DRCSemigroup.r (y.unop * x.unop) =
      DRCSemigroup.r (y.unop * DRCSemigroup.d x.unop) * x.unop
    exact mul_r_right_comm x.unop y.unop)
  mul_r_right_comm x y := MulOpposite.unop_injective (by
    change DRCSemigroup.d (x.unop * y.unop) * x.unop =
      x.unop * DRCSemigroup.d (DRCSemigroup.r x.unop * y.unop)
    exact d_mul_left_comm x.unop y.unop)

end DRCRestrictionSemigroup

section DRCRCharacterizations

variable {S : Type u} [DRCSemigroup S]

/-- In any DRC-semigroup, the DRC-restriction laws hold for all `a b : S` iff they hold for
all `a : S` and `p ∈ projSet S`. -/
theorem drcRestriction_iff_proj :
    (∀ a b : S,
      DRCSemigroup.d (a * b) * a = a * DRCSemigroup.d (DRCSemigroup.r a * b) ∧
      a * DRCSemigroup.r (b * a) = DRCSemigroup.r (b * DRCSemigroup.d a) * a) ↔
    (∀ (a : S) {p : S}, p ∈ projSet S →
      DRCSemigroup.d (a * p) * a = a * DRCSemigroup.d (DRCSemigroup.r a * p) ∧
      a * DRCSemigroup.r (p * a) = DRCSemigroup.r (p * DRCSemigroup.d a) * a) := by
  refine ⟨fun h a p _ ↦ h a p, fun h a b ↦ ⟨?_, ?_⟩⟩
  · calc DRCSemigroup.d (a * b) * a
        = DRCSemigroup.d (a * DRCSemigroup.d b) * a := by rw [DRCSemigroup.d_mul_eq]
      _ = a * DRCSemigroup.d (DRCSemigroup.r a * DRCSemigroup.d b) :=
          (h a (d_mem_projSet b)).1
      _ = a * DRCSemigroup.d (DRCSemigroup.r a * b) := by rw [← DRCSemigroup.d_mul_eq]
  · calc a * DRCSemigroup.r (b * a)
        = a * DRCSemigroup.r (DRCSemigroup.r b * a) := by rw [DRCSemigroup.r_mul_eq]
      _ = DRCSemigroup.r (DRCSemigroup.r b * DRCSemigroup.d a) * a :=
          (h a (r_mem_projSet b)).2
      _ = DRCSemigroup.r (b * DRCSemigroup.d a) * a := by rw [← DRCSemigroup.r_mul_eq]

/-- Die--Wang characterization: a DRC-semigroup satisfies the DRC-restriction laws if and only if
`leql` and `leqr` coincide on `catOfDRC S`. -/
theorem drcRestriction_iff_leql_iff_leqr :
    (∀ a b : S,
      DRCSemigroup.d (a * b) * a = a * DRCSemigroup.d (DRCSemigroup.r a * b) ∧
      a * DRCSemigroup.r (b * a) = DRCSemigroup.r (b * DRCSemigroup.d a) * a) ↔
    (∀ a b : S,
      @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b ↔
      @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b) := by
  let _ := catOfDRC S
  constructor
  · intro h x y
    constructor
    · intro hxy
      obtain ⟨hdx, hx⟩ := catOfDRC_leql_iff.mp hxy
      have hr : projLE (DRCSemigroup.r x) (DRCSemigroup.r y) :=
        catOfDRC_obj_le_iff.mp (show SmallAlgCat.ranObj x ≤ SmallAlgCat.ranObj y from
          LeftOrderedCat.ran_mono_left hxy)
      have hdx_mul : DRCSemigroup.d x * DRCSemigroup.d y = DRCSemigroup.d x :=
        ((projLE_iff_mul_left (d_mem_projSet x) (d_mem_projSet y)).mp hdx).symm
      have hx_mul : x = y * DRCSemigroup.r x := by
        calc x = DRCSemigroup.d x * y := hx
          _ = DRCSemigroup.r (DRCSemigroup.d x * DRCSemigroup.d y) * y := by
              rw [hdx_mul, DRCSemigroup.r_d]
          _ = y * DRCSemigroup.r (DRCSemigroup.d x * y) :=
              ((h y (DRCSemigroup.d x)).2).symm
          _ = y * DRCSemigroup.r x := by rw [← hx]
      exact catOfDRC_leqr_iff.mpr ⟨hr, hx_mul⟩
    · intro hxy
      obtain ⟨hrx, hx⟩ := catOfDRC_leqr_iff.mp hxy
      have hd : projLE (DRCSemigroup.d x) (DRCSemigroup.d y) :=
        catOfDRC_obj_le_iff.mp
          ((obj_le_iff_leqr (p := SmallAlgCat.domObj x) (q := SmallAlgCat.domObj y)).mpr
            (RightOrderedCat.dom_mono_right hxy))
      have hrx_mul : DRCSemigroup.r y * DRCSemigroup.r x = DRCSemigroup.r x :=
        ((projLE_iff_mul_right (r_mem_projSet x) (r_mem_projSet y)).mp hrx).symm
      have hx_mul : x = DRCSemigroup.d x * y := by
        calc x = y * DRCSemigroup.r x := hx
          _ = y * DRCSemigroup.d (DRCSemigroup.r y * DRCSemigroup.r x) := by
              rw [hrx_mul, DRCSemigroup.d_r]
          _ = DRCSemigroup.d (y * DRCSemigroup.r x) * y :=
              ((h y (DRCSemigroup.r x)).1).symm
          _ = DRCSemigroup.d x * y := by rw [← hx]
      exact catOfDRC_leql_iff.mpr ⟨hd, hx_mul⟩
  · intro h a b
    constructor
    · set q := DRCSemigroup.d (DRCSemigroup.r a * b)
      have hq : q ∈ projSet S := d_mem_projSet _
      have hq_le : projLE q (DRCSemigroup.r a) := by
        refine (projLE_iff_mul_right hq (r_mem_projSet a)).mpr ?_
        calc q = DRCSemigroup.d (DRCSemigroup.r a) * DRCSemigroup.d (DRCSemigroup.r a * b) :=
              d_mul_eq_d_left (DRCSemigroup.r a) b
          _ = DRCSemigroup.r a * q := by rw [DRCSemigroup.d_r]
      have hleqr : RightOrderedCat.leqr (a * q) a :=
        catOfDRC_leqr_iff_exists.mpr ⟨q, hq, hq_le, rfl⟩
      have hleql := (h (a * q) a).mpr hleqr
      have hd_aq : DRCSemigroup.d (a * q) = DRCSemigroup.d (a * b) := by
        calc DRCSemigroup.d (a * q)
            = DRCSemigroup.d (a * (DRCSemigroup.r a * b)) := (DRCSemigroup.d_mul_eq a _).symm
          _ = DRCSemigroup.d ((a * DRCSemigroup.r a) * b) := by rw [mul_assoc]
          _ = DRCSemigroup.d (a * b) := by rw [DRCSemigroup.mul_r]
      exact (hd_aq ▸ (catOfDRC_leql_iff.mp hleql).2).symm
    · set p := DRCSemigroup.r (b * DRCSemigroup.d a)
      have hp : p ∈ projSet S := r_mem_projSet _
      have hp_le : projLE p (DRCSemigroup.d a) := by
        refine (projLE_iff_mul_left hp (d_mem_projSet a)).mpr ?_
        calc p = DRCSemigroup.r (b * DRCSemigroup.d a) * DRCSemigroup.r (DRCSemigroup.d a) :=
              r_mul_eq_r_right b (DRCSemigroup.d a)
          _ = p * DRCSemigroup.d a := by rw [DRCSemigroup.r_d]
      have hleql : LeftOrderedCat.leql (p * a) a :=
        catOfDRC_leql_iff_exists.mpr ⟨p, hp, hp_le, rfl⟩
      have hleqr := (h (p * a) a).mp hleql
      have hr_pa : DRCSemigroup.r (p * a) = DRCSemigroup.r (b * a) := by
        calc DRCSemigroup.r (p * a)
            = DRCSemigroup.r ((b * DRCSemigroup.d a) * a) := (DRCSemigroup.r_mul_eq _ a).symm
          _ = DRCSemigroup.r (b * (DRCSemigroup.d a * a)) := by rw [mul_assoc]
          _ = DRCSemigroup.r (b * a) := by rw [DRCSemigroup.d_mul]
      exact (hr_pa ▸ (catOfDRC_leqr_iff.mp hleqr).2).symm

end DRCRCharacterizations

/-- Predicate expressing that a DRC-semigroup satisfies the DRC-restriction laws. -/
def IsDRCRestriction (S : Type u) [DRCSemigroup S] : Prop :=
  ∀ a b : S,
    DRCSemigroup.d (a * b) * a = a * DRCSemigroup.d (DRCSemigroup.r a * b) ∧
    a * DRCSemigroup.r (b * a) = DRCSemigroup.r (b * DRCSemigroup.d a) * a

/-- Object property on `DRCCat` picking out the DRC-restriction semigroups. -/
def drcrProperty : ObjectProperty DRCCat.{u} := fun S ↦ IsDRCRestriction S

/-- The full subcategory `DRCRCat` of `DRCCat` consisting of DRC-restriction semigroups. -/
abbrev DRCRCat : Type (u + 1) := drcrProperty.{u}.FullSubcategory

/-- Bundle a `DRCRestrictionSemigroup` carrier as an object of `DRCRCat`. -/
abbrev DRCRCat.of (S : Type u) [DRCRestrictionSemigroup S] : DRCRCat.{u} :=
  ⟨DRCCat.of S, fun a b ↦
    ⟨DRCRestrictionSemigroup.d_mul_left_comm a b,
     DRCRestrictionSemigroup.mul_r_right_comm a b⟩⟩

/-- Canonical `DRCRestrictionSemigroup` structure on an object of `DRCRCat`. -/
@[instance_reducible]
def DRCRCat.toDRCRestriction (S : DRCRCat.{u}) : DRCRestrictionSemigroup S.obj where
  d_mul_left_comm a b := (S.property a b).1
  mul_r_right_comm a b := (S.property a b).2

/-- Full and faithful inclusion functor `DRCRCat.{u} ⥤ DRCCat.{u}`. -/
abbrev drcrToDRCFunctor : DRCRCat.{u} ⥤ DRCCat.{u} := drcrProperty.{u}.ι

/-- Full-and-faithful witness for `drcrToDRCFunctor : DRCRCat.{u} ⥤ DRCCat.{u}`. -/
noncomputable def drcrToDRCFunctorFullyFaithful : drcrToDRCFunctor.{u}.FullyFaithful :=
  Functor.FullyFaithful.ofFullyFaithful drcrToDRCFunctor.{u}

/-- Predicate expressing that the left and right orders of a chained projection category
coincide. -/
def IsOrderedCPC (C : Type u) [ChainedProjCat C] : Prop :=
  ∀ a b : C, LeftOrderedCat.leql a b ↔ RightOrderedCat.leqr a b

/-- Object property on `CPCCat` picking out ordered chained projection categories (those whose
`leql` and `leqr` orders coincide). -/
def orderedCPCProperty : ObjectProperty CPCCat.{u} := fun C ↦ IsOrderedCPC C

/-- The full subcategory `OrderedCPCCat` of `CPCCat` consisting of chained projection categories
whose `leql` and `leqr` orders coincide. -/
abbrev OrderedCPCCat : Type (u + 1) := orderedCPCProperty.{u}.FullSubcategory

/-- `orderedCPCProperty` is closed under isomorphisms in `CPCCat`. -/
instance instIsClosedUnderIsoOrderedCPC :
    orderedCPCProperty.{u}.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX a b := by
    have hinv_hom : ∀ y : Y,
        e.hom.hom.toBiorderedHom (e.inv.hom.toBiorderedHom y) = y := fun y ↦ by
      have h : (e.inv ≫ e.hom).hom = (𝟙 Y : Y ⟶ Y).hom := congrArg CPCCat.Hom.hom e.inv_hom_id
      exact congrArg (fun f : CPCHom Y Y ↦ f y) h
    constructor
    · intro hab
      have h1 := e.inv.hom.toBiorderedHom.map_leql' hab
      have h2 := (hX _ _).mp h1
      have h3 := e.hom.hom.toBiorderedHom.map_leqr' h2
      rwa [hinv_hom a, hinv_hom b] at h3
    · intro hab
      have h1 := e.inv.hom.toBiorderedHom.map_leqr' hab
      have h2 := (hX _ _).mpr h1
      have h3 := e.hom.hom.toBiorderedHom.map_leql' h2
      rwa [hinv_hom a, hinv_hom b] at h3

/-- Categorical equivalence between `DRCRCat.{u}` and `OrderedCPCCat.{u}` obtained by
restricting `drcEquivCPC`. -/
noncomputable def drcrEquivOrderedCPC : DRCRCat.{u} ≌ OrderedCPCCat.{u} :=
  drcEquivCPC.{u}.congrFullSubcategory (by
    ext S
    change (∀ a b : S, @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b ↔
      @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b) ↔ IsDRCRestriction S
    exact (drcRestriction_iff_leql_iff_leqr (S := S)).symm)

/-! ### 2. Down-set projection-algebra isomorphisms, `(G1b)`, linked pairs, and restrictions -/

section DRCRSimplifications

variable {S : Type u} [DRCRestrictionSemigroup S]

/-- In a DRC-restriction semigroup, `p * a = a * (vtMap a p)` for `p ≤ domObj a`. -/
theorem proj_mul_eq_mul_vtMap (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a)) :
    p.1.1 * a = a * (@vtMap S (catOfDRC S) a p).1.1 := by
  let _ := catOfDRC S
  have hp_mul : p.1.1 * DRCSemigroup.d a = p.1.1 :=
    ((projLE_iff_mul_left p.1.2 (d_mem_projSet a)).mp (catOfDRC_obj_le_iff.mp p.2)).symm
  rw [drcWeakProjCat_vtMap_val]
  calc p.1.1 * a = DRCSemigroup.r (p.1.1 * DRCSemigroup.d a) * a := by
        rw [hp_mul, Proj.r_eq p.1]
    _ = a * DRCSemigroup.r (p.1.1 * a) := (DRCRestrictionSemigroup.mul_r_right_comm a p.1.1).symm

/-- In a DRC-restriction semigroup, `a * q = (vdMap a q) * a` for `q ≤ ranObj a`. -/
theorem mul_proj_eq_vdMap_mul (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a)) :
    a * q.1.1 = (@vdMap S (catOfDRC S) a q).1.1 * a := by
  let _ := catOfDRC S
  have hq_mul : DRCSemigroup.r a * q.1.1 = q.1.1 :=
    ((projLE_iff_mul_right q.1.2 (r_mem_projSet a)).mp (catOfDRC_obj_le_iff.mp q.2)).symm
  rw [drcWeakProjCat_vdMap_val]
  calc a * q.1.1 = a * DRCSemigroup.d (DRCSemigroup.r a * q.1.1) := by
        rw [hq_mul, Proj.d_eq q.1]
    _ = DRCSemigroup.d (a * q.1.1) * a := (DRCRestrictionSemigroup.d_mul_left_comm a q.1.1).symm

/-- Left restriction equals right restriction at `vtMap a p` in a DRC-restriction semigroup. -/
theorem leftRestrict_eq_rightRestrict_vtMap (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a)) :
    let _ := catOfDRC S
    leftRestrict p.1 a (obj_le_iff_leql.mp (Set.mem_Iic.mp p.2)) =
      rightRestrict a (vtMap a p).1 (obj_le_iff_leqr.mp (Set.mem_Iic.mp (vtMap a p).2)) := by
  let _ := catOfDRC S
  dsimp only
  exact (catOfDRC_leftRestrict _).trans
    ((proj_mul_eq_mul_vtMap a p).trans (catOfDRC_rightRestrict _).symm)

/-- Right restriction equals left restriction at `vdMap a q` in a DRC-restriction semigroup. -/
theorem rightRestrict_eq_leftRestrict_vdMap (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a)) :
    let _ := catOfDRC S
    rightRestrict a q.1 (obj_le_iff_leqr.mp (Set.mem_Iic.mp q.2)) =
      leftRestrict (vdMap a q).1 a (obj_le_iff_leql.mp (Set.mem_Iic.mp (vdMap a q).2)) := by
  let _ := catOfDRC S
  dsimp only
  exact (catOfDRC_rightRestrict _).trans
    ((mul_proj_eq_vdMap_mul a q).trans (catOfDRC_leftRestrict _).symm)

/-- Left inverse identity `vdMap a (vtMap a p) = p` in a DRC-restriction semigroup (Die--Wang). -/
@[simp, grind =] theorem vdMap_vtMap_inv (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a)) :
    @vdMap S (catOfDRC S) a (@vtMap S (catOfDRC S) a p) = p := by
  let _ := catOfDRC S
  apply Subtype.ext; apply SmallAlgCat.Obj.ext
  exact (congrArg (fun z ↦ (SmallAlgCat.domObj z).1)
    (leftRestrict_eq_rightRestrict_vtMap a p).symm).trans
      (congrArg Subtype.val (leftRestrict_domObj _))

/-- Right inverse identity `vtMap a (vdMap a q) = q` in a DRC-restriction semigroup (Die--Wang). -/
@[simp, grind =] theorem vtMap_vdMap_inv (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a)) :
    @vtMap S (catOfDRC S) a (@vdMap S (catOfDRC S) a q) = q := by
  let _ := catOfDRC S
  apply Subtype.ext; apply SmallAlgCat.Obj.ext
  exact (congrArg (fun z ↦ (SmallAlgCat.ranObj z).1)
    (rightRestrict_eq_leftRestrict_vdMap a q).symm).trans
      (congrArg Subtype.val (rightRestrict_ranObj _))

/-- Projection algebra structure on a principal down-set `Set.Iic r` in any weak projection
category. Marked `@[instance_reducible] def` to avoid global instance pollution. -/
@[instance_reducible]
def iicProjAlg {C : Type u} [WeakProjCat C] (r : SmallAlgCat.Obj C) :
    ProjectionAlgebra (Set.Iic r) where
  th p q := ⟨th p.1 q.1, Set.mem_Iic.mpr
    (le_trans ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE p.1 q.1)) (Set.mem_Iic.mp p.2))⟩
  de p q := ⟨de p.1 q.1, Set.mem_Iic.mpr
    (le_trans ((WeakProjCat.obj_le_iff_paLE _ _).mpr (de_paLE p.1 q.1)) (Set.mem_Iic.mp p.2))⟩
  th_self p := Subtype.ext (ProjectionAlgebra.th_self p.1)
  th_th_self p q := Subtype.ext (ProjectionAlgebra.th_th_self p.1 q.1)
  th_th_th p q t := Subtype.ext (ProjectionAlgebra.th_th_th p.1 q.1 t.1)
  de_th p t := Subtype.ext (ProjectionAlgebra.de_th p.1 t.1)
  th_th_de p q t := Subtype.ext (ProjectionAlgebra.th_th_de p.1 q.1 t.1)
  de_self p := Subtype.ext (ProjectionAlgebra.de_self p.1)
  de_de_self p q := Subtype.ext (ProjectionAlgebra.de_de_self p.1 q.1)
  de_de_de p q t := Subtype.ext (ProjectionAlgebra.de_de_de p.1 q.1 t.1)
  th_de p t := Subtype.ext (ProjectionAlgebra.th_de p.1 t.1)
  de_de_th p q t := Subtype.ext (ProjectionAlgebra.de_de_th p.1 q.1 t.1)

/-- `vtMap a` preserves `th` on `(domObj a)↓` in a DRC-restriction semigroup (Die--Wang). -/
theorem vtMap_map_th (a : S)
    (p q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a)) :
    let _ := drcChainedProjCat S
    let _ := iicProjAlg (SmallAlgCat.domObj a)
    let _ := iicProjAlg (SmallAlgCat.ranObj a)
    vtMap a (th p q) = th (vtMap a p) (vtMap a q) := by
  let _ := drcChainedProjCat S
  let _ := iicProjAlg (SmallAlgCat.domObj a)
  let _ := iicProjAlg (SmallAlgCat.ranObj a)
  dsimp only
  apply Subtype.ext; apply Proj.ext
  rw [drcWeakProjCat_vtMap_val]
  change DRCSemigroup.r ((drcTheta p.1 q.1).1 * a) =
    (drcTheta (vtMap a p).1 (vtMap a q).1).1
  rw [drcTheta_val, drcTheta_val, drcWeakProjCat_vtMap_val (a := a) (p := q)]
  calc DRCSemigroup.r (DRCSemigroup.r (q.1.1 * p.1.1) * a)
      = DRCSemigroup.r ((q.1.1 * p.1.1) * a) := (DRCSemigroup.r_mul_eq _ a).symm
    _ = DRCSemigroup.r (q.1.1 * (p.1.1 * a)) := by rw [mul_assoc]
    _ = DRCSemigroup.r (q.1.1 * (a * (vtMap a p).1.1)) := by
        rw [proj_mul_eq_mul_vtMap a p]
    _ = DRCSemigroup.r ((q.1.1 * a) * (vtMap a p).1.1) := by rw [mul_assoc]
    _ = DRCSemigroup.r (DRCSemigroup.r (q.1.1 * a) * (vtMap a p).1.1) :=
        DRCSemigroup.r_mul_eq _ _

/-- `vdMap a` preserves `de` on `(ranObj a)↓` in a DRC-restriction semigroup (Die--Wang). -/
theorem vdMap_map_de (a : S)
    (p q : @Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
      (@instPartialOrderObj S (catOfDRC S)).toPreorder
      (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a)) :
    let _ := drcChainedProjCat S
    let _ := iicProjAlg (SmallAlgCat.domObj a)
    let _ := iicProjAlg (SmallAlgCat.ranObj a)
    vdMap a (de p q) = de (vdMap a p) (vdMap a q) := by
  let _ := drcChainedProjCat S
  let _ := iicProjAlg (SmallAlgCat.domObj a)
  let _ := iicProjAlg (SmallAlgCat.ranObj a)
  dsimp only
  apply Subtype.ext; apply Proj.ext
  rw [drcWeakProjCat_vdMap_val]
  change DRCSemigroup.d (a * (drcDelta p.1 q.1).1) =
    (drcDelta (vdMap a p).1 (vdMap a q).1).1
  rw [drcDelta_val, drcDelta_val]
  have hq_mul : (vdMap a q).1.1 * DRCSemigroup.d a = (vdMap a q).1.1 :=
    ((projLE_iff_mul_left (vdMap a q).1.2 (d_mem_projSet a)).mp
      (catOfDRC_obj_le_iff.mp (Set.mem_Iic.mp (vdMap a q).2))).symm
  calc DRCSemigroup.d (a * DRCSemigroup.d (p.1.1 * q.1.1))
      = DRCSemigroup.d (a * (p.1.1 * q.1.1)) := (DRCSemigroup.d_mul_eq a _).symm
    _ = DRCSemigroup.d ((a * p.1.1) * q.1.1) := by rw [mul_assoc]
    _ = DRCSemigroup.d (((vdMap a p).1.1 * a) * q.1.1) := by
        rw [mul_proj_eq_vdMap_mul a p]
    _ = DRCSemigroup.d ((vdMap a p).1.1 * (a * q.1.1)) := by rw [mul_assoc]
    _ = DRCSemigroup.d ((vdMap a p).1.1 * ((vdMap a q).1.1 * a)) := by
        rw [mul_proj_eq_vdMap_mul a q]
    _ = DRCSemigroup.d (((vdMap a p).1.1 * (vdMap a q).1.1) * a) := by rw [mul_assoc]
    _ = DRCSemigroup.d (((vdMap a p).1.1 * (vdMap a q).1.1) * DRCSemigroup.d a) :=
        DRCSemigroup.d_mul_eq _ a
    _ = DRCSemigroup.d ((vdMap a p).1.1 * ((vdMap a q).1.1 * DRCSemigroup.d a)) := by
        rw [mul_assoc]
    _ = DRCSemigroup.d ((vdMap a p).1.1 * (vdMap a q).1.1) := by rw [hq_mul]

/-- Projection-algebra isomorphism `vtMapPAEquiv a : (domObj a)↓ ≃ (ranObj a)↓` induced by
`vtMap a` and `vdMap a` in a DRC-restriction semigroup (Die--Wang). -/
noncomputable def vtMapPAEquiv (a : S) :
    let _ := drcChainedProjCat S
    @PAEquiv
      (@Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
        (@instPartialOrderObj S (catOfDRC S)).toPreorder
        (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a))
      (@Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
        (@instPartialOrderObj S (catOfDRC S)).toPreorder
        (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a))
      (iicProjAlg (SmallAlgCat.domObj a)) (iicProjAlg (SmallAlgCat.ranObj a)) :=
  let _ := drcChainedProjCat S
  let _ := iicProjAlg (SmallAlgCat.domObj a)
  let _ := iicProjAlg (SmallAlgCat.ranObj a)
  { toFun := vtMap a
    invFun := vdMap a
    left_inv := vdMap_vtMap_inv a
    right_inv := vtMap_vdMap_inv a
    map_th' := vtMap_map_th a
    map_de' := fun p q ↦ by
      change vtMap a (de p q) = de (vtMap a p) (vtMap a q)
      have hvd : vdMap a (vtMap a (de p q)) = vdMap a (de (vtMap a p) (vtMap a q)) := by
        have hde := vdMap_map_de a (vtMap a p) (vtMap a q)
        dsimp only at hde
        rw [vdMap_vtMap_inv, hde, vdMap_vtMap_inv, vdMap_vtMap_inv]
      calc vtMap a (de p q)
          = vtMap a (vdMap a (vtMap a (de p q))) := by rw [vdMap_vtMap_inv]
        _ = vtMap a (vdMap a (de (vtMap a p) (vtMap a q))) := congrArg (vtMap a) hvd
        _ = de (vtMap a p) (vtMap a q) := vtMap_vdMap_inv a _ }

/-- Inverse projection-algebra isomorphism `vdMapPAEquiv a : (ranObj a)↓ ≃ (domObj a)↓`
(Die--Wang). -/
noncomputable def vdMapPAEquiv (a : S) :
    let _ := drcChainedProjCat S
    @PAEquiv
      (@Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
        (@instPartialOrderObj S (catOfDRC S)).toPreorder
        (@SmallAlgCat.ranObj S (catOfDRC S).toSmallAlgCat a))
      (@Set.Iic (@SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat)
        (@instPartialOrderObj S (catOfDRC S)).toPreorder
        (@SmallAlgCat.domObj S (catOfDRC S).toSmallAlgCat a))
      (iicProjAlg (SmallAlgCat.ranObj a)) (iicProjAlg (SmallAlgCat.domObj a)) :=
  let _ := drcChainedProjCat S
  let _ := iicProjAlg (SmallAlgCat.domObj a)
  let _ := iicProjAlg (SmallAlgCat.ranObj a)
  (vtMapPAEquiv a).invEquiv

/-- Intertwining identity for `de` and `thMap` in a DRC-restriction semigroup:
$t\delta_{p\Theta_a} = (t\Delta_a\delta_p)\Theta_a$. -/
theorem drcr_de_thMap_eq (a : S) (p t : Proj S) :
    let _ := drcChainedProjCat S
    de (thMap a p) t = thMap a (de p (deMap a t)) := by
  let _ := drcChainedProjCat S
  apply Proj.ext
  rw [drcProjAlg_de, drcDelta_val, drcWeakProjCat_thMap_val, drcWeakProjCat_thMap_val,
    drcProjAlg_de, drcDelta_val, drcWeakProjCat_deMap_val]
  calc DRCSemigroup.d (DRCSemigroup.r (p.1 * a) * t.1)
      = DRCSemigroup.r (DRCSemigroup.d (DRCSemigroup.r (p.1 * a) * t.1)) :=
          (DRCSemigroup.r_d _).symm
    _ = DRCSemigroup.r (DRCSemigroup.r (p.1 * a) *
          DRCSemigroup.d (DRCSemigroup.r (p.1 * a) * t.1)) := by
          rw [← (d_proj_mul (r_mem_projSet (p.1 * a)) t.1).1]
    _ = DRCSemigroup.r ((p.1 * a) * DRCSemigroup.d (DRCSemigroup.r (p.1 * a) * t.1)) :=
          (DRCSemigroup.r_mul_eq (p.1 * a) _).symm
    _ = DRCSemigroup.r (DRCSemigroup.d ((p.1 * a) * t.1) * (p.1 * a)) := by
          rw [← DRCRestrictionSemigroup.d_mul_left_comm (p.1 * a) t.1]
    _ = DRCSemigroup.r ((DRCSemigroup.d (p.1 * (a * t.1)) * p.1) * a) := by
          simp only [mul_assoc]
    _ = DRCSemigroup.r (DRCSemigroup.d (p.1 * (a * t.1)) * a) := by
          rw [← (d_proj_mul p.2 (a * t.1)).2]
    _ = DRCSemigroup.r (DRCSemigroup.d (p.1 * DRCSemigroup.d (a * t.1)) * a) := by
          rw [DRCSemigroup.d_mul_eq]

/-- Dual intertwining identity for `th` and `deMap` in a DRC-restriction semigroup:
$t\theta_{q\Delta_a} = (t\Theta_a\theta_q)\Delta_a$. -/
theorem drcr_th_deMap_eq (a : S) (q t : Proj S) :
    let _ := drcChainedProjCat S
    th (deMap a q) t = deMap a (th q (thMap a t)) := by
  let _ := drcChainedProjCat S
  apply Proj.ext
  rw [drcProjAlg_th, drcTheta_val, drcWeakProjCat_deMap_val, drcWeakProjCat_deMap_val,
    drcProjAlg_th, drcTheta_val, drcWeakProjCat_thMap_val]
  calc DRCSemigroup.r (t.1 * DRCSemigroup.d (a * q.1))
      = DRCSemigroup.d (DRCSemigroup.r (t.1 * DRCSemigroup.d (a * q.1))) :=
          (DRCSemigroup.d_r _).symm
    _ = DRCSemigroup.d (DRCSemigroup.r (t.1 * DRCSemigroup.d (a * q.1)) *
          DRCSemigroup.d (a * q.1)) := by
          rw [← (r_mul_proj (d_mem_projSet (a * q.1)) t.1).2]
    _ = DRCSemigroup.d (DRCSemigroup.r (t.1 * DRCSemigroup.d (a * q.1)) * (a * q.1)) :=
          (DRCSemigroup.d_mul_eq _ (a * q.1)).symm
    _ = DRCSemigroup.d ((a * q.1) * DRCSemigroup.r (t.1 * (a * q.1))) := by
          rw [← DRCRestrictionSemigroup.mul_r_right_comm (a * q.1) t.1]
    _ = DRCSemigroup.d (a * (q.1 * DRCSemigroup.r (t.1 * (a * q.1)))) := by
          simp only [mul_assoc]
    _ = DRCSemigroup.d (a * DRCSemigroup.r (t.1 * (a * q.1))) := by
          rw [← mul_assoc t.1 a q.1, ← (r_mul_proj q.2 (t.1 * a)).1, mul_assoc t.1 a q.1]
    _ = DRCSemigroup.d (a * DRCSemigroup.r (DRCSemigroup.r (t.1 * a) * q.1)) := by
          rw [← mul_assoc t.1 a q.1, DRCSemigroup.r_mul_eq]

/-- Composition identity `thMap a (deMap a t) = de (ranObj a) t` in a DRC-restriction
semigroup. -/
theorem drcr_thMap_deMap_eq (a : S) (t : Proj S) :
    let _ := drcChainedProjCat S
    thMap a (deMap a t) = de (SmallAlgCat.ranObj a) t := by
  let _ := drcChainedProjCat S
  dsimp only
  have h := drcr_de_thMap_eq a (SmallAlgCat.domObj a) t
  dsimp only at h
  have h1 : thMap a (SmallAlgCat.domObj a) = SmallAlgCat.ranObj a := by
    apply Proj.ext
    rw [drcWeakProjCat_thMap_val, SmallAlgCat.domObj_val, SmallAlgCat.ranObj_val,
      catOfDRC_dom, catOfDRC_ran, DRCSemigroup.d_mul]
  rw [h1, de_domObj_deMap] at h
  exact h.symm

/-- Dual composition identity `deMap a (thMap a t) = th (domObj a) t` in a DRC-restriction
semigroup. -/
theorem drcr_deMap_thMap_eq (a : S) (t : Proj S) :
    let _ := drcChainedProjCat S
    deMap a (thMap a t) = th (SmallAlgCat.domObj a) t := by
  let _ := drcChainedProjCat S
  dsimp only
  have h := drcr_th_deMap_eq a (SmallAlgCat.ranObj a) t
  dsimp only at h
  have h1 : deMap a (SmallAlgCat.ranObj a) = SmallAlgCat.domObj a := by
    apply Proj.ext
    rw [drcWeakProjCat_deMap_val, SmallAlgCat.ranObj_val, SmallAlgCat.domObj_val,
      catOfDRC_ran, catOfDRC_dom, DRCSemigroup.mul_r]
  rw [h1, th_ranObj_thMap] at h
  exact h.symm

/-- A pair of projections `(e, f)` is `$b$-linked` if $e\Theta_b\theta_f = f$ and
$f\Delta_b\delta_e = e$. -/
def IsRestrLinkedPair {C : Type u} [WeakProjCat C]
    (b : C) (e f : SmallAlgCat.Obj C) : Prop :=
  th f (thMap b e) = f ∧ de e (deMap b f) = e

/-- Simp characterization of `IsRestrLinkedPair`. -/
@[simp, grind =] lemma isRestrLinkedPair_iff {C : Type u} [WeakProjCat C]
    {b : C} {e f : SmallAlgCat.Obj C} :
    IsRestrLinkedPair b e f ↔ th f (thMap b e) = f ∧ de e (deMap b f) = e := Iff.rfl

/-- For any `p, b, s` in a DRC-restriction semigroup, `(projE p b s, projFFinal p b s)` is
`b`-linked. -/
theorem drcr_isRestrLinkedPair_projE_projFFinal (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    IsRestrLinkedPair b (projE p b s) (projFFinal p b s) := by
  let _ := drcChainedProjCat S
  dsimp only
  have hth : thMap b (projE p b s) = projF1 p b s := by
    rw [projE_def, ← drcr_de_thMap_eq b p s, projF1_def]
  have hde : deMap b (projFFinal p b s) = projE2 p b s := by
    rw [projFFinal_def, ← drcr_th_deMap_eq b s p, projE2_def]
  refine ⟨?_, ?_⟩
  · rw [hth]
    exact (projF_iff.mp (projF_projF1_projFFinal p b s)).2.symm
  · rw [hde]
    exact (projF_iff.mp (projF_projE_projE2 p b s)).1.symm

/-- Simplified formula for `projF1` on a `b`-linked pair `(e, f)`:
$f_1(e, b, f) = e\Theta_b$. -/
theorem drcr_projF1_of_linked {b : S} {e f : Proj S}
    (h : @IsRestrLinkedPair S (drcChainedProjCat S).toWeakProjCat b e f) :
    let _ := drcChainedProjCat S
    projF1 e b f = thMap b e := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [projF1_def, drcr_de_thMap_eq b e f, h.2]

/-- Simplified formula for `projE2` on a `b`-linked pair `(e, f)`:
$e_2(e, b, f) = f\Delta_b$. -/
theorem drcr_projE2_of_linked {b : S} {e f : Proj S}
    (h : @IsRestrLinkedPair S (drcChainedProjCat S).toWeakProjCat b e f) :
    let _ := drcChainedProjCat S
    projE2 e b f = deMap b f := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [projE2_def, drcr_th_deMap_eq b f e, h.1]

private lemma leftRestrict_congr_drcr {C : Type u} [LeftOrderedCat C]
    {p₁ p₂ : SmallAlgCat.Obj C} {a₁ a₂ : C} (hp : p₁ = p₂) (ha : a₁ = a₂)
    (h₁ : LeftOrderedCat.leql p₁.1 (SmallAlgCat.dom a₁))
    (h₂ : LeftOrderedCat.leql p₂.1 (SmallAlgCat.dom a₂)) :
    leftRestrict p₁ a₁ h₁ = leftRestrict p₂ a₂ h₂ := by
  subst hp ha; rfl

private lemma rightRestrict_congr_drcr {C : Type u} [RightOrderedCat C]
    {a₁ a₂ : C} {q₁ q₂ : SmallAlgCat.Obj C} (ha : a₁ = a₂) (hq : q₁ = q₂)
    (h₁ : RightOrderedCat.leqr q₁.1 (SmallAlgCat.ran a₁))
    (h₂ : RightOrderedCat.leqr q₂.1 (SmallAlgCat.ran a₂)) :
    rightRestrict a₁ q₁ h₁ = rightRestrict a₂ q₂ h₂ := by
  subst ha hq; rfl

/-- Simplified formula for `projE1` on a `b`-linked pair `(e, f)`:
$e_1(e, b, f) = e\theta_{\mathbf{d}(b)}$. -/
theorem drcr_projE1_of_linked {b : S} {e f : Proj S}
    (h : @IsRestrLinkedPair S (drcChainedProjCat S).toWeakProjCat b e f) :
    let _ := drcChainedProjCat S
    projE1 e b f = th (SmallAlgCat.domObj b) e := by
  let _ := drcChainedProjCat S
  dsimp only
  set b' := leftRestrict (th (SmallAlgCat.domObj b) e) b (leql_th_domObj e b)
  have hf1 : projF1 e b f = SmallAlgCat.ranObj b' := by
    rw [drcr_projF1_of_linked h, ranObj_leftRestrict_th_domObj]
  have hrr : rightRestrict b' (projF1 e b f) (leqr_projF1_ran_leftRestrict e b f) = b' := by
    have hrefl : RightOrderedCat.leqr (SmallAlgCat.ranObj b').1 (SmallAlgCat.ran b') :=
      RightOrderedCat.leqr_refl _
    exact (rightRestrict_congr_drcr rfl hf1 (leqr_projF1_ran_leftRestrict e b f) hrefl).trans
      (rightRestrict_self b' hrefl)
  rw [projE1_eq_domObj_rightRestrict_leftRestrict e b f, hrr, leftRestrict_domObj]

/-- Simplified formula for `projF2` on a `b`-linked pair `(e, f)`:
$f_2(e, b, f) = f\delta_{\mathbf{r}(b)}$. -/
theorem drcr_projF2_of_linked {b : S} {e f : Proj S}
    (h : @IsRestrLinkedPair S (drcChainedProjCat S).toWeakProjCat b e f) :
    let _ := drcChainedProjCat S
    projF2 e b f = de (SmallAlgCat.ranObj b) f := by
  let _ := drcChainedProjCat S
  dsimp only
  set b'' := rightRestrict b (de (SmallAlgCat.ranObj b) f) (leqr_de_ranObj b f)
  have he2 : projE2 e b f = SmallAlgCat.domObj b'' := by
    rw [drcr_projE2_of_linked h, domObj_rightRestrict_de_ranObj]
  have hlr : leftRestrict (projE2 e b f) b'' (leql_projE2_dom_rightRestrict e b f) = b'' := by
    have hrefl : LeftOrderedCat.leql (SmallAlgCat.domObj b'').1 (SmallAlgCat.dom b'') :=
      LeftOrderedCat.leql_refl _
    exact (leftRestrict_congr_drcr he2 rfl (leql_projE2_dom_rightRestrict e b f) hrefl).trans
      (leftRestrict_self b'' hrefl)
  rw [projF2_eq_ranObj_leftRestrict_rightRestrict e b f, hlr, rightRestrict_ranObj]

private lemma drcr_leql_iff_leqr {a b : S} :
    @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b ↔
      @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b :=
  (drcRestriction_iff_leql_iff_leqr (S := S)).mp
    (fun x y ↦ ⟨DRCRestrictionSemigroup.d_mul_left_comm x y,
      DRCRestrictionSemigroup.mul_r_right_comm x y⟩) a b

/-- Idempotence of `projE` on the `b`-linked pair `(projE p b s, projFFinal p b s)`:
$e(e(p, b, s), b, f(p, b, s)) = e(p, b, s)$. -/
theorem drcr_projE_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projE (projE p b s) b (projFFinal p b s) = projE p b s :=
  (drcr_isRestrLinkedPair_projE_projFFinal p b s).2

/-- Idempotence of `projFFinal` on the `b`-linked pair `(projE p b s, projFFinal p b s)`:
$f(e(p, b, s), b, f(p, b, s)) = f(p, b, s)$. -/
theorem drcr_projFFinal_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projFFinal (projE p b s) b (projFFinal p b s) = projFFinal p b s :=
  (drcr_isRestrLinkedPair_projE_projFFinal p b s).1

/-- Invariance of `projF1` when `(p, s)` is replaced by `(projE p b s, projFFinal p b s)`:
$f_1(e(p, b, s), b, f(p, b, s)) = f_1(p, b, s)$. -/
theorem drcr_projF1_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projF1 (projE p b s) b (projFFinal p b s) = projF1 p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [drcr_projF1_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
    projE_def, ← drcr_de_thMap_eq b p s, projF1_def]

/-- Invariance of `projE2` when `(p, s)` is replaced by `(projE p b s, projFFinal p b s)`:
$e_2(e(p, b, s), b, f(p, b, s)) = e_2(p, b, s)$. -/
theorem drcr_projE2_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projE2 (projE p b s) b (projFFinal p b s) = projE2 p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  rw [drcr_projE2_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
    projFFinal_def, ← drcr_th_deMap_eq b s p, projE2_def]

/-- Invariance of `projE1` when `(p, s)` is replaced by `(projE p b s, projFFinal p b s)`:
$e_1(e(p, b, s), b, f(p, b, s)) = e_1(p, b, s)$. -/
theorem drcr_projE1_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projE1 (projE p b s) b (projFFinal p b s) = projE1 p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  set e := projE p b s
  set f := projFFinal p b s
  set b0 := leftRestrict (th (SmallAlgCat.domObj b) p) b (leql_th_domObj p b)
  set u := rightRestrict b0 (projF1 p b s) (leqr_projF1_ran_leftRestrict p b s)
  set v := leftRestrict (th (SmallAlgCat.domObj b) e) b (leql_th_domObj e b)
  have hu_leqr : RightOrderedCat.leqr u b :=
    RightOrderedCat.leqr_trans (rightRestrict_leqr _)
      (drcr_leql_iff_leqr.mp (leftRestrict_leql _))
  have hv_leqr : RightOrderedCat.leqr v b := drcr_leql_iff_leqr.mp (leftRestrict_leql _)
  have hv_ran : SmallAlgCat.ran v = (projF1 p b s).1 := by
    rw [← SmallAlgCat.ranObj_val, ranObj_leftRestrict_th_domObj,
      ← drcr_projF1_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
      drcr_projF1_linked p b s]
  have hu_ran : SmallAlgCat.ran u = (projF1 p b s).1 := rightRestrict_ran _
  have huv : u = v :=
    (rightRestrict_unique (hu_ran ▸ RightOrderedCat.ran_mono_right hu_leqr) hu_leqr hu_ran).trans
      (rightRestrict_unique (hu_ran ▸ RightOrderedCat.ran_mono_right hu_leqr) hv_leqr hv_ran).symm
  rw [drcr_projE1_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
    projE1_eq_domObj_rightRestrict_leftRestrict p b s]
  exact (leftRestrict_domObj (leql_th_domObj e b)).symm.trans (congrArg SmallAlgCat.domObj huv).symm

/-- Invariance of `projF2` when `(p, s)` is replaced by `(projE p b s, projFFinal p b s)`:
$f_2(e(p, b, s), b, f(p, b, s)) = f_2(p, b, s)$. -/
theorem drcr_projF2_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    projF2 (projE p b s) b (projFFinal p b s) = projF2 p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  set e := projE p b s
  set f := projFFinal p b s
  set b0 := rightRestrict b (de (SmallAlgCat.ranObj b) s) (leqr_de_ranObj b s)
  set u := leftRestrict (projE2 p b s) b0 (leql_projE2_dom_rightRestrict p b s)
  set v := rightRestrict b (de (SmallAlgCat.ranObj b) f) (leqr_de_ranObj b f)
  have hu_leql : LeftOrderedCat.leql u b :=
    LeftOrderedCat.leql_trans (leftRestrict_leql _)
      (drcr_leql_iff_leqr.mpr (rightRestrict_leqr _))
  have hv_leql : LeftOrderedCat.leql v b := drcr_leql_iff_leqr.mpr (rightRestrict_leqr _)
  have hv_dom : SmallAlgCat.dom v = (projE2 p b s).1 := by
    rw [← SmallAlgCat.domObj_val, domObj_rightRestrict_de_ranObj,
      ← drcr_projE2_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
      drcr_projE2_linked p b s]
  have hu_dom : SmallAlgCat.dom u = (projE2 p b s).1 := leftRestrict_dom _
  have huv : u = v :=
    (leftRestrict_unique (hu_dom ▸ LeftOrderedCat.dom_mono_left hu_leql) hu_leql hu_dom).trans
      (leftRestrict_unique (hu_dom ▸ LeftOrderedCat.dom_mono_left hu_leql) hv_leql hv_dom).symm
  rw [drcr_projF2_of_linked (drcr_isRestrLinkedPair_projE_projFFinal p b s),
    projF2_eq_ranObj_leftRestrict_rightRestrict p b s]
  exact (rightRestrict_ranObj (leqr_de_ranObj b f)).symm.trans
    (congrArg SmallAlgCat.ranObj huv).symm

/-- Reduction of `lamMor p b s` to the `b`-linked pair `(projE p b s, projFFinal p b s)`:
$\lambda(e(p, b, s), b, f(p, b, s)) = \lambda(p, b, s)$. -/
theorem drcr_lamMor_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    lamMor (projE p b s) b (projFFinal p b s) = lamMor p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  change @lamMor S (drcWeakChainedProjCat S) (projE p b s) b (projFFinal p b s) =
    @lamMor S (drcWeakChainedProjCat S) p b s
  rw [drc_lamMor_eq, drc_lamMor_eq,
    show @projE S (drcWeakChainedProjCat S).toWeakProjCat (projE p b s) b (projFFinal p b s) =
      @projE S (drcWeakChainedProjCat S).toWeakProjCat p b s from drcr_projE_linked p b s,
    show @projFFinal S (drcWeakChainedProjCat S).toWeakProjCat (projE p b s) b
      (projFFinal p b s) = @projFFinal S (drcWeakChainedProjCat S).toWeakProjCat p b s from
      drcr_projFFinal_linked p b s]

/-- Reduction of `rhoMor p b s` to the `b`-linked pair `(projE p b s, projFFinal p b s)`:
$\rho(e(p, b, s), b, f(p, b, s)) = \rho(p, b, s)$. -/
theorem drcr_rhoMor_linked (p : Proj S) (b : S) (s : Proj S) :
    let _ := drcChainedProjCat S
    rhoMor (projE p b s) b (projFFinal p b s) = rhoMor p b s := by
  let _ := drcChainedProjCat S
  dsimp only
  change @rhoMor S (drcWeakChainedProjCat S) (projE p b s) b (projFFinal p b s) =
    @rhoMor S (drcWeakChainedProjCat S) p b s
  rw [drc_rhoMor_eq, drc_rhoMor_eq,
    show @projE S (drcWeakChainedProjCat S).toWeakProjCat (projE p b s) b (projFFinal p b s) =
      @projE S (drcWeakChainedProjCat S).toWeakProjCat p b s from drcr_projE_linked p b s,
    show @projFFinal S (drcWeakChainedProjCat S).toWeakProjCat (projE p b s) b
      (projFFinal p b s) = @projFFinal S (drcWeakChainedProjCat S).toWeakProjCat p b s from
      drcr_projFFinal_linked p b s]

/-- Right-order range bound `q ≤ᵣ ran a` inherited from `q ≤ᵣ ran (leftRestrict p a hp)` in a
DRC-restriction semigroup. -/
lemma drcr_leqr_of_leqr_leftRestrict {a : S} {p q : Proj S}
    (hp : @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat a))
    (hq : @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat
        (@leftRestrict S (catOfDRC S).toLeftOrderedCat p a hp))) :
    @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a) :=
  let _ := catOfDRC S
  RightOrderedCat.leqr_trans hq
    (RightOrderedCat.ran_mono_right (drcr_leql_iff_leqr.mp (leftRestrict_leql hp)))

/-- First double-restriction collapse in a DRC-restriction semigroup:
$({}_p\downharpoonleft a)\downharpoonright_q = a\downharpoonright_q$. -/
theorem drcr_rightRestrict_leftRestrict_eq {a : S} {p q : Proj S}
    (hp : @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat a))
    (hq : @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat
        (@leftRestrict S (catOfDRC S).toLeftOrderedCat p a hp))) :
    let _ := catOfDRC S
    rightRestrict (leftRestrict p a hp) q hq =
      rightRestrict a q (drcr_leqr_of_leqr_leftRestrict hp hq) := by
  let _ := catOfDRC S
  dsimp only
  exact rightRestrict_unique (drcr_leqr_of_leqr_leftRestrict hp hq)
    (RightOrderedCat.leqr_trans (rightRestrict_leqr hq)
      (drcr_leql_iff_leqr.mp (leftRestrict_leql hp)))
    (rightRestrict_ran hq)

/-- Left-order domain bound `p ≤ₗ dom a` inherited from `p ≤ₗ dom (rightRestrict a q hq)` in a
DRC-restriction semigroup. -/
lemma drcr_leql_of_leql_rightRestrict {a : S} {p q : Proj S}
    (hq : @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a))
    (hp : @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat
        (@rightRestrict S (catOfDRC S).toRightOrderedCat a q hq))) :
    @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat a) :=
  let _ := catOfDRC S
  LeftOrderedCat.leql_trans hp
    (LeftOrderedCat.dom_mono_left (drcr_leql_iff_leqr.mpr (rightRestrict_leqr hq)))

/-- Second double-restriction collapse in a DRC-restriction semigroup:
${}_p\downharpoonleft (a\downharpoonright_q) = {}_p\downharpoonleft a$. -/
theorem drcr_leftRestrict_rightRestrict_eq {a : S} {p q : Proj S}
    (hq : @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a))
    (hp : @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat
        (@rightRestrict S (catOfDRC S).toRightOrderedCat a q hq))) :
    let _ := catOfDRC S
    leftRestrict p (rightRestrict a q hq) hp =
      leftRestrict p a (drcr_leql_of_leql_rightRestrict hq hp) := by
  let _ := catOfDRC S
  dsimp only
  exact leftRestrict_unique (drcr_leql_of_leql_rightRestrict hq hp)
    (LeftOrderedCat.leql_trans (leftRestrict_leql hp)
      (drcr_leql_iff_leqr.mpr (rightRestrict_leqr hq)))
    (leftRestrict_dom hp)

end DRCRSimplifications

/-! ### 3. Explicit 4-element non-symmetric `DRCRestrictionSemigroup` witness (`NonSymmDRCRest`) -/

/-- Explicit 4-element DRC-restriction semigroup (`Fin 4` with multiplication table
`[[0, 0, 0, 0], [0, 1, 3, 3], [0, 0, 2, 0], [0, 0, 3, 0]]`, `d = ![0, 1, 2, 1]`,
`r = ![0, 1, 2, 2]`), which is non-Ehresmann, non-regular, has a non-symmetric projection
algebra, and falsifies the literal symmetric identity
`th (thMap a p) t = thMap a (th p (deMap a t))`. -/
@[ext] structure NonSymmDRCRest : Type where
  /-- Underlying element of `Fin 4`. -/
  val : Fin 4
  deriving DecidableEq

namespace NonSymmDRCRest

/-- `NonSymmDRCRest` is nontrivial. -/
instance instNontrivial : Nontrivial NonSymmDRCRest := ⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩

/-- Multiplication table on `Fin 4` for `NonSymmDRCRest`. -/
def mulFun : Fin 4 → Fin 4 → Fin 4
  | 1, 1 => 1
  | 1, 2 => 3
  | 1, 3 => 3
  | 2, 2 => 2
  | 3, 2 => 3
  | _, _ => 0

/-- Domain operation on `Fin 4` for `NonSymmDRCRest`. -/
def dFun : Fin 4 → Fin 4
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | _ => 0

/-- Range operation on `Fin 4` for `NonSymmDRCRest`. -/
def rFun : Fin 4 → Fin 4
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | _ => 0

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

/-- `DRCRestrictionSemigroup` structure on `NonSymmDRCRest`. -/
instance instDRCRestrictionSemigroup : DRCRestrictionSemigroup NonSymmDRCRest where
  mul a b := ⟨mulFun a.val b.val⟩
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    revert a b c
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases ?_ ?_ ?_ ?_ <;>
      refine fin4_cases rfl rfl rfl rfl
  d a := ⟨dFun a.val⟩
  r a := ⟨rFun a.val⟩
  d_mul a := by
    rcases a with ⟨a⟩; revert a; refine fin4_cases rfl rfl rfl rfl
  mul_r a := by
    rcases a with ⟨a⟩; revert a; refine fin4_cases rfl rfl rfl rfl
  d_mul_eq a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl
  r_mul_eq a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl
  d_mul_sandwich a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl
  r_mul_sandwich a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl
  r_d a := by
    rcases a with ⟨a⟩; revert a; refine fin4_cases rfl rfl rfl rfl
  d_r a := by
    rcases a with ⟨a⟩; revert a; refine fin4_cases rfl rfl rfl rfl
  d_mul_left_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl
  mul_r_right_comm a b := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; revert a b
    refine fin4_cases ?_ ?_ ?_ ?_ <;> refine fin4_cases rfl rfl rfl rfl

/-- Projection `⟨1⟩` in `NonSymmDRCRest`. -/
abbrev p1 : Proj NonSymmDRCRest := ⟨⟨1⟩, rfl⟩

/-- Projection `⟨2⟩` in `NonSymmDRCRest`. -/
abbrev p2 : Proj NonSymmDRCRest := ⟨⟨2⟩, rfl⟩

/-- `drcProjAlg NonSymmDRCRest` is non-symmetric: `drcTheta p1 p2 ≠ drcDelta p1 p2`. -/
theorem non_symmetric_projAlg : drcTheta p1 p2 ≠ drcDelta p1 p2 := by
  intro h
  have hv := congrArg (fun x : Proj NonSymmDRCRest ↦ x.1.val) h
  exact absurd hv (by decide)

/-- In `drcChainedProjCat NonSymmDRCRest`, `thMap ⟨3⟩` is not equal to `deMap b` for any `b`. -/
theorem thMap_three_ne_deMap (b : NonSymmDRCRest) :
    let _ := drcChainedProjCat NonSymmDRCRest
    thMap (⟨3⟩ : NonSymmDRCRest) ≠ deMap b := by
  let _ := drcChainedProjCat NonSymmDRCRest
  dsimp only
  intro h
  have hv := congrArg (fun x : Proj NonSymmDRCRest ↦ x.1.val) (congrFun h p1)
  rw [drcWeakProjCat_thMap_val, drcWeakProjCat_deMap_val] at hv
  clear h
  rcases b with ⟨b⟩
  revert b hv
  exact fin4_cases (by decide) (by decide) (by decide) (by decide)

/-- In `catOfDRC NonSymmDRCRest`, `vtMap ⟨3⟩` disagrees with `vdMap b` for every `b` whose range
equals `domObj ⟨3⟩` (`ranObj b = domObj ⟨3⟩`). -/
theorem vtMap_three_ne_vdMap (b : NonSymmDRCRest)
    (hb : @SmallAlgCat.ranObj NonSymmDRCRest (catOfDRC NonSymmDRCRest).toSmallAlgCat b =
      @SmallAlgCat.domObj NonSymmDRCRest (catOfDRC NonSymmDRCRest).toSmallAlgCat ⟨3⟩) :
    let _ := catOfDRC NonSymmDRCRest
    ∃ (p : @Set.Iic (@SmallAlgCat.Obj NonSymmDRCRest (catOfDRC NonSymmDRCRest).toSmallAlgCat)
      (@instPartialOrderObj NonSymmDRCRest (catOfDRC NonSymmDRCRest)).toPreorder
      (@SmallAlgCat.domObj NonSymmDRCRest (catOfDRC NonSymmDRCRest).toSmallAlgCat ⟨3⟩)),
      (vtMap (⟨3⟩ : NonSymmDRCRest) p).1 ≠
        (vdMap b ⟨p.1, Set.mem_Iic.mpr (le_of_le_of_eq (Set.mem_Iic.mp p.2) hb.symm)⟩).1 := by
  let _ := catOfDRC NonSymmDRCRest
  dsimp only
  have hrv : rFun b.val = 1 := congrArg (fun x : Proj NonSymmDRCRest ↦ x.1.val) hb
  have hbv_val : ∀ x : Fin 4, rFun x = 1 → x = 1 :=
    fin4_cases (fun h ↦ absurd h (by decide)) (fun _ ↦ rfl)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
  have hbv : b = ⟨1⟩ := NonSymmDRCRest.ext (hbv_val b.val hrv)
  subst hbv
  have hp1 : p1 ≤ SmallAlgCat.domObj (⟨3⟩ : NonSymmDRCRest) :=
    catOfDRC_obj_le_iff.mpr ⟨rfl, rfl, rfl⟩
  refine ⟨⟨p1, Set.mem_Iic.mpr hp1⟩, fun h ↦ ?_⟩
  have hv := congrArg (fun x : Proj NonSymmDRCRest ↦ x.1.val) h
  rw [drcWeakProjCat_vtMap_val, drcWeakProjCat_vdMap_val] at hv
  change (DRCSemigroup.r ((⟨1⟩ : NonSymmDRCRest) * ⟨3⟩)).val =
    (DRCSemigroup.d ((⟨1⟩ : NonSymmDRCRest) * ⟨1⟩)).val at hv
  exact absurd hv (by decide)

/-- Counterexample in `NonSymmDRCRest` to the literal symmetric identity
`th (thMap a p) t = thMap a (th p (deMap a t))` at `a = ⟨1⟩`, `p = ⟨1⟩`, `t = ⟨2⟩`. -/
theorem literal_G1b_counterexample :
    let _ := drcChainedProjCat NonSymmDRCRest
    th (thMap (⟨1⟩ : NonSymmDRCRest) p1) p2 ≠
      thMap (⟨1⟩ : NonSymmDRCRest) (th p1 (deMap (⟨1⟩ : NonSymmDRCRest) p2)) := by
  let _ := drcChainedProjCat NonSymmDRCRest
  dsimp only
  intro h
  have hv := congrArg (fun x : Proj NonSymmDRCRest ↦ x.1.val) h
  rw [drcProjAlg_th, drcTheta_val, drcWeakProjCat_thMap_val, drcWeakProjCat_thMap_val,
    drcProjAlg_th, drcTheta_val, drcWeakProjCat_deMap_val] at hv
  exact absurd hv (by decide)

end NonSymmDRCRest

/-! ### 4. Figure 1 subclass hierarchy and separation witnesses -/

/-- A restriction semigroup: simultaneously an Ehresmann semigroup and a DRC-restriction
semigroup (commutative projections together with restriction commutation). -/
class RestrictionSemigroup (S : Type u) extends EhresmannSemigroup S, DRCRestrictionSemigroup S

namespace RestrictionSemigroup

/-- Extensionality for `RestrictionSemigroup` structures on the same carrier `S`. -/
@[ext] theorem ext {S : Type u} {r₁ r₂ : RestrictionSemigroup S}
    (hmul : ∀ a b : S, r₁.mul a b = r₂.mul a b)
    (hd : ∀ a : S, r₁.d a = r₂.d a) (hr : ∀ a : S, r₁.r a = r₂.r a) : r₁ = r₂ := by
  have he : r₁.toEhresmannSemigroup = r₂.toEhresmannSemigroup := EhresmannSemigroup.ext hmul hd hr
  cases r₁; cases r₂; dsimp only at he; subst he; rfl

/-- Extensionality for `RestrictionSemigroup` structures sharing a given `DRCSemigroup`
instance. -/
theorem ext_of_drc {S : Type u} [drc : DRCSemigroup S] {r₁ r₂ : RestrictionSemigroup S}
    (h₁ : r₁.toDRCSemigroup = drc := by rfl) (h₂ : r₂.toDRCSemigroup = drc := by rfl) :
    r₁ = r₂ := by
  have he : r₁.toEhresmannSemigroup = r₂.toEhresmannSemigroup :=
    EhresmannSemigroup.ext_of_drc (drc := drc) h₁ h₂
  cases r₁; cases r₂; dsimp only at he; subst he; rfl

/-- Opposite restriction semigroup structure on `Sᵐᵒᵖ`. -/
instance instMulOpposite {S : Type u} [RestrictionSemigroup S] : RestrictionSemigroup Sᵐᵒᵖ where
  d_mul_left_comm := DRCRestrictionSemigroup.d_mul_left_comm
  mul_r_right_comm := DRCRestrictionSemigroup.mul_r_right_comm

end RestrictionSemigroup

/-- Every `RegularStarSemigroup` canonically yields a `DRCRestrictionSemigroup` via
`d a = a * star a` and `r a = star a * a`. Marked `@[instance_reducible] def` rather than a
global `instance` to avoid typeclass diamonds with other `DRCSemigroup` structures. -/
@[instance_reducible]
def regularStarToDRCRestriction (S : Type u) [RegularStarSemigroup S] :
    DRCRestrictionSemigroup S where
  d a := a * star a
  r a := star a * a
  d_mul a := RegularStarSemigroup.mul_star_mul_self a
  mul_r a := by rw [← mul_assoc, RegularStarSemigroup.mul_star_mul_self a]
  d_mul_eq a b := by
    calc (a * b) * star (a * b) = a * (b * star b) * star a := by
          rw [star_mul]; simp only [mul_assoc]
      _ = a * ((b * star b) * (b * star b)) * star a := by
          have h := RegularStarSemigroup.mul_star_mul_self b
          calc a * (b * star b) * star a = a * ((b * star b * b) * star b) * star a := by rw [h]
            _ = a * ((b * star b) * (b * star b)) * star a := by simp only [mul_assoc]
      _ = (a * (b * star b)) * star (a * (b * star b)) := by
          rw [star_mul, star_mul, star_star]; simp only [mul_assoc]
  r_mul_eq a b := by
    calc star (a * b) * (a * b) = star b * ((star a * a) * b) := by
          rw [star_mul]; simp only [mul_assoc]
      _ = star b * ((star a * a) * (star a * a) * b) := by
          have h := RegularStarSemigroup.star_mul_self_mul_star a
          calc star b * (star a * a * b) = star b * ((star a * a * star a) * a * b) := by rw [h]
            _ = star b * ((star a * a) * (star a * a) * b) := by simp only [mul_assoc]
      _ = star ((star a * a) * b) * ((star a * a) * b) := by
          rw [star_mul, star_mul, star_star]; simp only [mul_assoc]
  d_mul_sandwich a b := by
    calc (a * b) * star (a * b)
        = (a * star a * a) * (b * star b) * (star a * a * star a) := by
          rw [RegularStarSemigroup.mul_star_mul_self a,
            RegularStarSemigroup.star_mul_self_mul_star a, star_mul]
          simp only [mul_assoc]
      _ = (a * star a) * ((a * b) * star (a * b)) * (a * star a) := by
          rw [star_mul]; simp only [mul_assoc]
  r_mul_sandwich a b := by
    calc star (a * b) * (a * b)
        = (star b * b * star b) * (star a * a) * (b * star b * b) := by
          rw [RegularStarSemigroup.star_mul_self_mul_star b,
            RegularStarSemigroup.mul_star_mul_self b, star_mul]
          simp only [mul_assoc]
      _ = (star b * b) * (star (a * b) * (a * b)) * (star b * b) := by
          rw [star_mul]; simp only [mul_assoc]
  r_d a := by
    calc star (a * star a) * (a * star a) = (a * star a * a) * star a := by
          rw [star_mul, star_star]; simp only [mul_assoc]
      _ = a * star a := by rw [RegularStarSemigroup.mul_star_mul_self a]
  d_r a := by
    calc (star a * a) * star (star a * a) = (star a * a * star a) * a := by
          rw [star_mul, star_star]; simp only [mul_assoc]
      _ = star a * a := by rw [RegularStarSemigroup.star_mul_self_mul_star a]
  d_mul_left_comm a b := by
    calc ((a * b) * star (a * b)) * a = a * (b * star b) * (star a * a) := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (a * star a * a) * (b * star b) * (star a * a) := by
          rw [RegularStarSemigroup.mul_star_mul_self a]
      _ = a * (((star a * a) * b) * star ((star a * a) * b)) := by
          rw [star_mul, star_mul, star_star]; simp only [mul_assoc]
  mul_r_right_comm a b := by
    calc a * (star (b * a) * (b * a)) = (a * star a) * (star b * b) * a := by
          rw [star_mul]; simp only [mul_assoc]
      _ = (a * star a) * (star b * b) * (a * star a * a) := by
          rw [RegularStarSemigroup.mul_star_mul_self a]
      _ = (star (b * (a * star a)) * (b * (a * star a))) * a := by
          rw [star_mul, star_mul, star_star]; simp only [mul_assoc]

/-- In `regularStarToDRCRestriction S`, `projSet S` coincides with
`RegularStarSemigroup.projections S`. -/
theorem regularStarToDRCRestriction_projSet (S : Type u) [RegularStarSemigroup S] :
    @projSet S (regularStarToDRCRestriction S).toDRCSemigroup =
      RegularStarSemigroup.projections S := by
  ext p
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun ⟨hpp, hsp⟩ ↦ ?_⟩
  · have hd : p * star p = p := hp
    calc p * p = (p * star p) * p := by rw [hd]
      _ = p := RegularStarSemigroup.mul_star_mul_self p
  · have hd : p * star p = p := hp
    calc star p = star (p * star p) := congrArg star hd.symm
      _ = p * star p := by rw [star_mul, star_star]
      _ = p := hd
  · change p * star p = p
    rw [hsp, hpp]

/-- Every `InverseSemigroup` canonically yields a `RestrictionSemigroup`, sharing
`regularStarToDRCRestriction S` definitionally. Marked `@[instance_reducible] def` to avoid
typeclass diamonds. -/
@[instance_reducible]
def inverseToRestriction (S : Type u) [InverseSemigroup S] : RestrictionSemigroup S :=
  let _ := InverseSemigroup.instRegularStarSemigroup S
  { regularStarToDRCRestriction S with
    d_mul_d_comm := fun a b ↦
      InverseSemigroup.comm_of_idempotent
        (InverseSemigroup.mul_star_self_mem_idempotents a)
        (InverseSemigroup.mul_star_self_mem_idempotents b) }

/-- In `inverseToRestriction S`, `projSet S` coincides with `InverseSemigroup.idempotents S`. -/
theorem inverseToRestriction_projSet (S : Type u) [InverseSemigroup S] :
    @projSet S (inverseToRestriction S).toDRCSemigroup = InverseSemigroup.idempotents S := by
  rw [show (inverseToRestriction S).toDRCSemigroup =
    (@regularStarToDRCRestriction S (InverseSemigroup.instRegularStarSemigroup S)).toDRCSemigroup
    from rfl, regularStarToDRCRestriction_projSet]
  ext e
  exact ⟨fun he ↦ he.1, fun he ↦ ⟨he, InverseSemigroup.star_eq_self_of_mem_idempotents he⟩⟩

namespace RectBandTwo

/-- Regular $*$-semigroup structure on `RectBandTwo` with `(i, j)* = (j, i)`. Marked
`@[instance_reducible] def` so `regularStarToDRCRestriction` shares `RectBandTwo.instDRCSemigroup`
definitionally. -/
@[instance_reducible]
def instRegularStarSemigroup : RegularStarSemigroup RectBandTwo where
  mul a b := ⟨a.fst, b.snd⟩
  mul_assoc _ _ _ := rfl
  star a := ⟨a.snd, a.fst⟩
  star_involutive _ := rfl
  star_mul _ _ := rfl
  mul_star_mul_self _ := rfl

/-- DRC-restriction semigroup structure on `RectBandTwo` extending `RectBandTwo.instDRCSemigroup`
definitionally. -/
@[instance_reducible]
def instDRCRestrictionSemigroup : DRCRestrictionSemigroup RectBandTwo where
  toDRCSemigroup := RectBandTwo.instDRCSemigroup
  d_mul_left_comm _ _ := rfl
  mul_r_right_comm _ _ := rfl

/-- `RectBandTwo` is a `RegularStarSemigroup` whose induced `DRCRestrictionSemigroup` shares
`RectBandTwo.instDRCSemigroup` definitionally, yet it does not admit an `EhresmannSemigroup`
structure extending `RectBandTwo.instDRCSemigroup`. -/
theorem regularStar_not_ehresmann :
    (@regularStarToDRCRestriction RectBandTwo instRegularStarSemigroup).toDRCSemigroup =
      RectBandTwo.instDRCSemigroup ∧
    instDRCRestrictionSemigroup.toDRCSemigroup = RectBandTwo.instDRCSemigroup ∧
    ¬ ∃ e : EhresmannSemigroup RectBandTwo, e.toDRCSemigroup = RectBandTwo.instDRCSemigroup := by
  refine ⟨DRCSemigroup.ext (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl), rfl, ?_⟩
  rintro ⟨e, he⟩
  obtain ⟨p, hp, q, hq, hpq⟩ := RectBandTwo.exists_proj_not_commute
  cases e with
  | mk hcomm =>
    dsimp only at he
    subst he
    have hpc : DRCSemigroup.d p = p := hp
    have hqc : DRCSemigroup.d q = q := hq
    have hpqc := hcomm p q
    rw [hpc, hqc] at hpqc
    exact hpq hpqc

end RectBandTwo

namespace ThreeElemEhresmann

/-- `ThreeElemEhresmann` is an `EhresmannSemigroup`, yet it does not admit a
`DRCRestrictionSemigroup` structure extending its `DRCSemigroup`. -/
theorem ehresmann_not_drcRestriction :
    ¬ ∃ r : DRCRestrictionSemigroup ThreeElemEhresmann,
      r.toDRCSemigroup = ThreeElemEhresmann.instEhresmannSemigroup.toDRCSemigroup := by
  rintro ⟨r, hr⟩
  cases r with
  | mk h1 h2 =>
    dsimp only at hr
    subst hr
    have hiff := (@drcRestriction_iff_leql_iff_leqr ThreeElemEhresmann
      ThreeElemEhresmann.instEhresmannSemigroup.toDRCSemigroup).mp
        (fun x y ↦ ⟨h1 x y, h2 x y⟩)
    obtain ⟨_, hleql, hnleqr⟩ := ThreeElemEhresmann.exists_leql_not_leqr
    exact hnleqr ((hiff e a).mp hleql)

end ThreeElemEhresmann

namespace NonSymmDRCRest

/-- `NonSymmDRCRest` is a nontrivial `DRCRestrictionSemigroup`, yet admits no
`EhresmannSemigroup` structure extending its `DRCSemigroup` and is not regular (element `⟨3⟩`
has no von Neumann inverse). -/
theorem drcRestriction_not_ehresmann_not_regular :
    Nontrivial NonSymmDRCRest ∧
    (¬ ∃ e : EhresmannSemigroup NonSymmDRCRest,
      e.toDRCSemigroup = instDRCRestrictionSemigroup.toDRCSemigroup) ∧
    ¬ Semigroup.IsRegular NonSymmDRCRest := by
  refine ⟨instNontrivial, ?_, ?_⟩
  · rintro ⟨e, he⟩
    cases e with
    | mk hcomm =>
      dsimp only at he
      subst he
      have h12 : (⟨1⟩ : NonSymmDRCRest) * ⟨2⟩ = ⟨2⟩ * ⟨1⟩ := hcomm ⟨1⟩ ⟨2⟩
      exact absurd (congrArg NonSymmDRCRest.val h12) (by decide)
  · intro hreg
    obtain ⟨x, hx⟩ := hreg (⟨3⟩ : NonSymmDRCRest)
    rw [isInnerInverse_iff] at hx
    rcases x with ⟨x⟩
    revert x hx
    exact fin4_cases (by decide) (by decide) (by decide) (by decide)

end NonSymmDRCRest

/-- Restriction semigroup structure on `Multiplicative ℕ` with `d _ = 1` and `r _ = 1`.
Marked `@[instance_reducible] def` to avoid global instance pollution. -/
@[instance_reducible]
def multNatRestrictionSemigroup : RestrictionSemigroup (Multiplicative ℕ) where
  d _ := 1
  r _ := 1
  d_mul a := one_mul a
  mul_r a := mul_one a
  d_mul_eq _ _ := rfl
  r_mul_eq _ _ := rfl
  d_mul_sandwich _ _ := (one_mul (1 : Multiplicative ℕ)).symm
  r_mul_sandwich _ _ := (one_mul (1 : Multiplicative ℕ)).symm
  r_d _ := rfl
  d_r _ := rfl
  d_mul_d_comm _ _ := rfl
  d_mul_left_comm a _ := (one_mul a).trans (mul_one a).symm
  mul_r_right_comm a _ := (mul_one a).trans (one_mul a).symm

/-- `Multiplicative ℕ` is a nontrivial `RestrictionSemigroup` (under
`multNatRestrictionSemigroup`) that is not regular (`Semigroup.IsRegular`), hence neither a
`RegularStarSemigroup` nor an `InverseSemigroup`. -/
theorem multNat_restriction_not_regular :
    Nontrivial (Multiplicative ℕ) ∧
    ¬ @Semigroup.IsRegular (Multiplicative ℕ) multNatRestrictionSemigroup.toSemigroup := by
  refine ⟨inferInstance, fun hreg ↦ ?_⟩
  obtain ⟨x, hx⟩ := hreg (Multiplicative.ofAdd (1 : ℕ))
  change Multiplicative.ofAdd 1 * x * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 1 at hx
  have hadd := congrArg Multiplicative.toAdd hx
  simp only [toAdd_mul, toAdd_ofAdd] at hadd
  omega

end Papers.arxiv_2411_06633
