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

public import Mathlib.CategoryTheory.Groupoid
public import Papers.arxiv_2411_06633.StarSemigroups

/-!
# Chained Projection Categories of Regular $*$- and $*$-Regular Semigroups

Formalization of Section 9.4 of `DRC.tex`: the groupoid structure on
the chained projection category of a $*$-regular semigroup with $a^{-1} = a^+$, equality of the
orders $\le_l$ and $\le_r$ for regular $*$-semigroups versus separation in $M_2(\mathbb{R})$,
the down-set order isomorphisms `starRegVtOrderIso` and `starRegVdOrderIso` satisfying
$\vartheta_{a^+} = \vartheta_a^{-1}$, $\vartheta_{a^*} = \delta_a$, and $\Theta_{a^*} = \Delta_a$,
projection-algebra preservation and `\eqref{eq:G1b}` for regular $*$-semigroups with
$2 \times 2$ counterexamples for general $*$-regular semigroups, $b$-linked pairs `IsLinkedPair`,
simplifications `\eqref{eq:pbsebf}` and `\eqref{eq:easier}`, double-to-single restriction
identities, and $3 \times 3$ matrix counterexamples to linked-pair invariance of $e_1$ and $f_1$.

## Main declarations

- **Groupoid structure**: `starReg_dom_mpInv`, `starReg_ran_mpInv`, `starReg_dom_star`,
  `starReg_ran_star`, `starReg_comp_mpInv`, `starReg_mpInv_comp`, `starRegGroupoid`,
  `starReg_isGroupoid`, `starReg_categoryTheory_inv_val`.
- **Biordered orders**: `regularStar_leql_iff_leqr`, `matrix_finTwo_leql_ne_leqr`.
- **Down-set maps and symmetries**: `starReg_vtMap_val`, `starReg_thMap_val`,
  `starReg_vdMap_val`, `starReg_deMap_val`, `regularStar_thMap_val`, `regularStar_deMap_val`,
  `matrix_remPqp_thMap_ne`, `starReg_vtMap_mpInv_vtMap`, `starReg_vdMap_mpInv_vdMap`,
  `starReg_vtMap_bijective`, `starReg_vdMap_bijective`, `starRegVtOrderIso`,
  `starRegVdOrderIso`, `starReg_vdMap_eq_vtMap_star`, `starReg_vtMap_eq_vdMap_star`,
  `starReg_thMap_star`, `starReg_deMap_star`, `regularStar_leftRestrict_eq_rightRestrict`,
  `matrix_remAb_leftRestrict_ne_rightRestrict`.
- **Functoriality of $\vartheta_a, \delta_a$ and `\eqref{eq:G1b}`**: `regularStar_vtMap_map_th`,
  `regularStar_vtMap_map_de`, `regularStar_vdMap_map_th`, `regularStar_vdMap_map_de`,
  `regularStar_G1b`, `matrix_remG1_vtMap_not_hom`, `matrix_remG1_thMap_not_hom`,
  `matrix_remG1_not_G1b`.
- **Linked pairs and restrictions**: `IsLinkedPair`, `regularStar_isLinkedPair_projE_projFFinal`,
  `regularStar_projE1_of_linked`, `regularStar_projE2_of_linked`,
  `regularStar_projF1_of_linked`, `regularStar_projF2_of_linked`,
  `regularStar_projE_linked`, `regularStar_projE1_linked`, `regularStar_projE2_linked`,
  `regularStar_projF1_linked`, `regularStar_projF2_linked`, `regularStar_projFFinal_linked`,
  `regularStar_lamMor_linked`, `regularStar_rhoMor_linked`,
  `regularStar_rightRestrict_eq_leftRestrict`, `regularStar_rightRestrict_leftRestrict`,
  `regularStar_leftRestrict_rightRestrict`, `matrix_remAb_rightRestrict_leftRestrict_ne`,
  `bpsProjP`, `bpsProjS`, `bpsLinkedE`, `bpsLinkedF`, `matrix_bps_e_eq`, `matrix_bps_f_eq`,
  `matrix_bps_ei_fi_eq`, `matrix_bps_ebf_e2_f2_eq`, `matrix_bps_ebf_e1_ne`,
  `matrix_bps_ebf_f1_ne`.

## Source correspondence

- `DRC.tex`, Section 9.4 (`\label{subsect:CPC*}`,
  lines 3061--3263):
  - Groupoid structure and domain/range laws (lines 3065--3091): `starReg_dom_mpInv` through
    `starReg_categoryTheory_inv_val`
  - Orders $\le_l$ and $\le_r$ and `\label{rem:abpqe}` (lines 3095--3114):
    `regularStar_leql_iff_leqr`, `matrix_finTwo_leql_ne_leqr`
  - Formulas `\eqref{eq:Rpa*}` and `\label{prop:*3}` (lines 3122--3165): `starReg_vtMap_val`
    through `matrix_remAb_leftRestrict_ne_rightRestrict`
  - `\label{rem:G1}` and `\eqref{eq:G1b}` (lines 3167--3173): `regularStar_vtMap_map_th` through
    `matrix_remG1_not_G1b`
  - Linked pairs `\eqref{eq:lp}`, `\eqref{eq:pbsebf}`, `\eqref{eq:easier}`, double
    restrictions, and $3 \times 3$ counterexamples `\eqref{eq:bps}`--`\eqref{eq:e1f1}`
    (lines 3179--3250): `IsLinkedPair` through `matrix_bps_ebf_f1_ne`

## Formalization Notes

- None in Section 9.4. All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory
open Matrix
open ProjectionAlgebra (th de)

universe u v

/-- Object order `p ≤ domObj a` in `catOfDRC (starRegToDRC S)` implies `leql p.1 (dom a)`. -/
lemma starReg_leql_dom_of_le {S : Type u} [StarRegularSemigroup S]
    {p : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat} {a : S}
    (hp : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE p
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    @LeftOrderedCat.leql S (@catOfDRC S (starRegToDRC S)).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a) :=
  let _ := starRegToDRC S; let _ := catOfDRC S; obj_le_iff_leql.mp hp

/-- Object order `q ≤ ranObj a` in `catOfDRC (starRegToDRC S)` implies `leqr q.1 (ran a)`. -/
lemma starReg_leqr_ran_of_le {S : Type u} [StarRegularSemigroup S]
    {q : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat} {a : S}
    (hq : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE q
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    @RightOrderedCat.leqr S (@catOfDRC S (starRegToDRC S)).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a) :=
  let _ := starRegToDRC S; let _ := catOfDRC S; obj_le_iff_leqr.mp hq

/-- Transitivity helper: `q ≤ ranObj (leftRestrict p a _)` implies `leqr q.1 (ran a)`. -/
lemma starReg_leqr_ran_of_le_leftRestrict {S : Type u} [StarRegularSemigroup S]
    {p q : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat} {a : S}
    (hp : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE p
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
    (hq : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE q
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (@leftRestrict S (@catOfDRC S (starRegToDRC S)).toLeftOrderedCat p a
          (starReg_leql_dom_of_le hp)))) :
    @RightOrderedCat.leqr S (@catOfDRC S (starRegToDRC S)).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a) := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have hran : SmallAlgCat.ranObj (leftRestrict p a (starReg_leql_dom_of_le hp)) ≤
      SmallAlgCat.ranObj a :=
    obj_le_iff_leql.mpr (leftRestrict_ran_leql (starReg_leql_dom_of_le hp))
  exact obj_le_iff_leqr.mp (hq.trans hran)

/-- Transitivity helper: `r ≤ domObj (rightRestrict a s _)` implies `leql r.1 (dom a)`. -/
lemma starReg_leql_dom_of_le_rightRestrict {S : Type u} [StarRegularSemigroup S]
    {r s : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat} {a : S}
    (hs : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE s
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
    (hr : @LE.le _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toLE r
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (@rightRestrict S (@catOfDRC S (starRegToDRC S)).toRightOrderedCat a s
          (starReg_leqr_ran_of_le hs)))) :
    @LeftOrderedCat.leql S (@catOfDRC S (starRegToDRC S)).toLeftOrderedCat r.1
      (@SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a) := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have hdom : SmallAlgCat.domObj (rightRestrict a s (starReg_leqr_ran_of_le hs)) ≤
      SmallAlgCat.domObj a :=
    obj_le_iff_leqr.mpr (rightRestrict_dom_leqr (starReg_leqr_ran_of_le hs))
  exact obj_le_iff_leql.mp (hr.trans hdom)

/-- Membership in `projSet` of `starRegToDRC` for symmetric idempotent real matrices. -/
lemma realMatrix_mem_projSet {n : Type u} [Fintype n] {M : Matrix n n ℝ}
    (h1 : M * M = M) (h2 : Mᵀ = M) :
    M ∈ @projSet (Matrix n n ℝ) (starRegToDRC (Matrix n n ℝ)) :=
  mem_projSet_starReg_iff_star.mpr
    ⟨h1, (Matrix.conjTranspose_eq_transpose_of_trivial _).trans h2⟩

/-! ### 1. Groupoid structure on the category of a $*$-regular semigroup -/

section StarRegGroupoid

variable {S : Type u} [StarRegularSemigroup S]

private lemma starReg_dom (a : S) :
    @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a =
      a * StarRegularSemigroup.mpInv a := rfl

private lemma starReg_ran (a : S) :
    @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a =
      StarRegularSemigroup.mpInv a * a := rfl

/-- Domain of `mpInv a` equals range of `a`. -/
theorem starReg_dom_mpInv (a : S) :
    @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) =
      @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := by
  simp only [starReg_dom, starReg_ran, StarRegularSemigroup.mpInv_mpInv]

/-- Range of `mpInv a` equals domain of `a`. -/
theorem starReg_ran_mpInv (a : S) :
    @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) =
      @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := by
  simp only [starReg_dom, starReg_ran, StarRegularSemigroup.mpInv_mpInv]

/-- Domain object of `mpInv a` equals range object of `a`. -/
theorem starReg_domObj_mpInv (a : S) :
    @SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) =
      @SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a :=
  let _ := (@catOfDRC S (starRegToDRC S)).toSmallAlgCat; SmallAlgCat.Obj.ext (starReg_dom_mpInv a)

/-- Range object of `mpInv a` equals domain object of `a`. -/
theorem starReg_ranObj_mpInv (a : S) :
    @SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) =
      @SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a :=
  let _ := (@catOfDRC S (starRegToDRC S)).toSmallAlgCat; SmallAlgCat.Obj.ext (starReg_ran_mpInv a)

/-- Domain of `star a` equals range of `a`. -/
theorem starReg_dom_star (a : S) :
    @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat (star a) =
      @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := by
  rw [starReg_dom, starReg_ran, StarRegularSemigroup.mpInv_star, ← star_mul,
    StarRegularSemigroup.star_mpInv_mul]

/-- Range of `star a` equals domain of `a`. -/
theorem starReg_ran_star (a : S) :
    @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat (star a) =
      @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := by
  rw [starReg_dom, starReg_ran, StarRegularSemigroup.mpInv_star, ← star_mul,
    StarRegularSemigroup.star_mul_mpInv]

/-- Domain object of `star a` equals range object of `a`. -/
theorem starReg_domObj_star (a : S) :
    @SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat (star a) =
      @SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a :=
  let _ := (@catOfDRC S (starRegToDRC S)).toSmallAlgCat; SmallAlgCat.Obj.ext (starReg_dom_star a)

/-- Range object of `star a` equals domain object of `a`. -/
theorem starReg_ranObj_star (a : S) :
    @SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat (star a) =
      @SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a :=
  let _ := (@catOfDRC S (starRegToDRC S)).toSmallAlgCat; SmallAlgCat.Obj.ext (starReg_ran_star a)

/-- Right inverse law in `catOfDRC (starRegToDRC S)`: `a ∘ a⁺ = dom a`. -/
theorem starReg_comp_mpInv (a : S)
    (h : @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a =
      @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a)) :
    @SmallAlgCat.comp S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a
        (StarRegularSemigroup.mpInv a) h =
      @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := rfl

/-- Left inverse law in `catOfDRC (starRegToDRC S)`: `a⁺ ∘ a = ran a`. -/
theorem starReg_mpInv_comp (a : S)
    (h : @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) =
      @SmallAlgCat.dom S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a) :
    @SmallAlgCat.comp S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
        (StarRegularSemigroup.mpInv a) a h =
      @SmallAlgCat.ran S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a := rfl

variable (S) in
/-- The groupoid structure on `SmallAlgCat.Obj S` (for `catOfDRC (starRegToDRC S)`) in which
every morphism `a` has inverse `mpInv a`. Marked `@[instance_reducible]` rather than a global
`instance` because `SmallAlgCat.toCategory` is explicit. -/
@[instance_reducible]
def starRegGroupoid :
    Groupoid (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat) :=
  let _ := (@catOfDRC S (starRegToDRC S)).toSmallAlgCat
  { toCategory := SmallAlgCat.toCategory S
    inv {p q} f := ⟨StarRegularSemigroup.mpInv f.1,
      by rw [starReg_domObj_mpInv, f.2.2], by rw [starReg_ranObj_mpInv, f.2.1]⟩
    inv_comp {p q} f := Subtype.ext <| by
      change StarRegularSemigroup.mpInv f.1 * f.1 = q.1
      rw [← starReg_ran, ← SmallAlgCat.ranObj_val, f.2.2]
    comp_inv {p q} f := Subtype.ext <| by
      change f.1 * StarRegularSemigroup.mpInv f.1 = p.1
      rw [← starReg_dom, ← SmallAlgCat.domObj_val, f.2.1] }

/-- In `starRegGroupoid S`, `Groupoid.inv f` has underlying element `mpInv f.1`. -/
theorem starRegGroupoid_inv_val
    {p q : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat}
    (f : @Quiver.Hom _
      (@SmallAlgCat.toCategory S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat).toQuiver p q) :
    (@Groupoid.inv _ (starRegGroupoid S) p q f).1 = StarRegularSemigroup.mpInv f.1 := rfl

variable (S) in
/-- Every morphism in `SmallAlgCat.toCategory S` (for `starRegToDRC S`) is an isomorphism. -/
theorem starReg_isGroupoid :
    @CategoryTheory.IsGroupoid
      (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@SmallAlgCat.toCategory S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat) :=
  let _ := starRegGroupoid S; inferInstance

/-- In `starRegGroupoid S`, `CategoryTheory.inv f` has underlying element `mpInv f.1`. -/
theorem starReg_categoryTheory_inv_val
    {p q : @SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat}
    (f : @Quiver.Hom _
      (@SmallAlgCat.toCategory S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat).toQuiver p q) :
    (@CategoryTheory.inv _
      (@SmallAlgCat.toCategory S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat) p q f
      (@IsIso.of_groupoid _ (starRegGroupoid S) p q f)).1 = StarRegularSemigroup.mpInv f.1 := by
  let _ := starRegGroupoid S; rw [← Groupoid.inv_eq_inv]; rfl

end StarRegGroupoid

/-! ### 2. Comparison of the orders $\le_l$ and $\le_r$ -/

section OrderComparison

/-- In a `RegularStarSemigroup`, the left order `leql` and right order `leqr` coincide. -/
theorem regularStar_leql_iff_leqr {S : Type u} [RegularStarSemigroup S] (a b : S) :
    @LeftOrderedCat.leql S (@catOfDRC S (starRegToDRC S)).toLeftOrderedCat a b ↔
      @RightOrderedCat.leqr S (@catOfDRC S (starRegToDRC S)).toRightOrderedCat a b := by
  let _ := starRegToDRC S
  constructor
  · intro h
    obtain ⟨hp_le, ha⟩ := catOfDRC_leql_iff.mp h
    have hpd : a * star a = b * star b * (a * star a) :=
      (projLE_iff_mul_right (d_mem_projSet a) (d_mem_projSet b)).mp hp_le
    have ha' : a = (a * star a) * b := ha
    have hq_le : projLE (DRCSemigroup.r a) (DRCSemigroup.r b) := by
      rw [ha']; exact ⟨r_mem_projSet _, r_mem_projSet _, DRCSemigroup.r_mul_sandwich _ _⟩
    refine catOfDRC_leqr_iff.mpr ⟨hq_le, ?_⟩
    change a = b * (star a * a)
    calc a = (a * star a) * a := (RegularStarSemigroup.mul_star_mul_self a).symm
      _ = (b * star b * (a * star a)) * a := by rw [← hpd]
      _ = b * star ((a * star a) * b) * a := by
          simp only [star_mul, star_star, mul_assoc]
      _ = b * (star a * a) := by rw [← ha', mul_assoc]
  · intro h
    obtain ⟨hq_le, ha⟩ := catOfDRC_leqr_iff.mp h
    have hqr : star a * a = (star a * a) * (star b * b) :=
      (projLE_iff_mul_left (r_mem_projSet a) (r_mem_projSet b)).mp hq_le
    have ha' : a = b * (star a * a) := ha
    have hp_le : projLE (DRCSemigroup.d a) (DRCSemigroup.d b) := by
      rw [ha']; exact ⟨d_mem_projSet _, d_mem_projSet _, DRCSemigroup.d_mul_sandwich _ _⟩
    refine catOfDRC_leql_iff.mpr ⟨hp_le, ?_⟩
    change a = (a * star a) * b
    calc a = a * star a * a := (RegularStarSemigroup.mul_star_mul_self a).symm
      _ = a * ((star a * a) * (star b * b)) := by rw [mul_assoc, ← hqr]
      _ = (a * star (b * (star a * a))) * b := by
          simp only [star_mul, star_star, mul_assoc]
      _ = (a * star a) * b := by rw [← ha']

/-- Concrete `2 × 2` real matrix witness showing `leql` and `leqr` differ in general $*$-regular
semigroups: `leql remAbA remAbB` holds while `¬ leqr remAbA remAbB`. -/
theorem matrix_finTwo_leql_ne_leqr :
    let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
    @LeftOrderedCat.leql _ (catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)).toLeftOrderedCat
        remAbA remAbB ∧
      ¬ @RightOrderedCat.leqr _ (catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)).toRightOrderedCat
        remAbA remAbB := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨?_, fun h ↦ ?_⟩
  · have hpmem : remAbP ∈ projSet (Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← matD_remAb_a, ← starRegToDRC_matrix_d_eq_matD]; exact d_mem_projSet remAbA
    have h1mem : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ projSet (Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← matD_remAb_b, ← starRegToDRC_matrix_d_eq_matD]; exact d_mem_projSet remAbB
    refine catOfDRC_leql_iff.mpr ⟨?_, ?_⟩
    · rw [starRegToDRC_matrix_d_eq_matD, starRegToDRC_matrix_d_eq_matD,
        matD_remAb_a, matD_remAb_b]
      exact (projLE_iff_mul_left hpmem h1mem).mpr remAb_projections.2.2.2.1.symm
    · rw [starRegToDRC_matrix_d_eq_matD, matD_remAb_a]; exact remAb_p_mul_b.symm
  · have ha := (catOfDRC_leqr_iff.mp h).2
    rw [starRegToDRC_matrix_r_eq_matR, matR_remAb_a] at ha
    exact remAb_b_mul_q_ne ha.symm

end OrderComparison

/-! ### 3. Down-set maps and symmetries -/

section DownSetMapsAndPropStar3

variable {S : Type u} [StarRegularSemigroup S]

/-- Formula for `vtMap` in a $*$-regular semigroup: $(p\vartheta_a) = (pa)^+ a$. -/
theorem starReg_vtMap_val (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vtMap S (@catOfDRC S (starRegToDRC S)) a p).1.1 =
      StarRegularSemigroup.mpInv (p.1.1 * a) * a := by
  let _ := starRegToDRC S
  rw [drcWeakProjCat_vtMap_val, starRegToDRC_r, ← mul_assoc, ← mpInv_proj_mul p.1.2 a]

/-- Formula for `thMap` in a $*$-regular semigroup: $(p\Theta_a) = (pa)^+ a$. -/
theorem starReg_thMap_val (a : S) (p : @Proj S (starRegToDRC S)) :
    (@thMap S (@drcWeakProjCat S (starRegToDRC S)) a p).1 =
      StarRegularSemigroup.mpInv (p.1 * a) * a := by
  let _ := starRegToDRC S
  rw [drcWeakProjCat_thMap_val, starRegToDRC_r, ← mul_assoc, ← mpInv_proj_mul p.2 a]

/-- Formula for `vdMap` in a $*$-regular semigroup: $(q\delta_a) = a (aq)^+$. -/
theorem starReg_vdMap_val (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vdMap S (@catOfDRC S (starRegToDRC S)) a q).1.1 =
      a * StarRegularSemigroup.mpInv (a * q.1.1) := by
  let _ := starRegToDRC S
  rw [drcWeakProjCat_vdMap_val, starRegToDRC_d, mul_assoc, ← mpInv_mul_proj q.1.2 a]

/-- Formula for `deMap` in a $*$-regular semigroup: $(q\Delta_a) = a (aq)^+$. -/
theorem starReg_deMap_val (a : S) (q : @Proj S (starRegToDRC S)) :
    (@deMap S (@drcWeakProjCat S (starRegToDRC S)) a q).1 =
      a * StarRegularSemigroup.mpInv (a * q.1) := by
  let _ := starRegToDRC S
  rw [drcWeakProjCat_deMap_val, starRegToDRC_d, mul_assoc, ← mpInv_mul_proj q.2 a]

/-- In a `RegularStarSemigroup`, `thMap a p` reduces to $a^* p a$. -/
theorem regularStar_thMap_val {R : Type u} [RegularStarSemigroup R]
    (a : R) (p : @Proj R (starRegToDRC R)) :
    (@thMap R (@drcWeakProjCat R (starRegToDRC R)) a p).1 = star a * p.1 * a := by
  rw [starReg_thMap_val, mpInv_eq_star_of_regularStar, star_mul,
    (mem_projSet_starReg_iff_star.mp p.2).2]

/-- In a `RegularStarSemigroup`, `deMap a q` reduces to $a q a^*$. -/
theorem regularStar_deMap_val {R : Type u} [RegularStarSemigroup R]
    (a : R) (q : @Proj R (starRegToDRC R)) :
    (@deMap R (@drcWeakProjCat R (starRegToDRC R)) a q).1 = a * q.1 * star a := by
  rw [starReg_deMap_val, mpInv_eq_star_of_regularStar, star_mul,
    (mem_projSet_starReg_iff_star.mp q.2).2, mul_assoc]

/-- Concrete `2 × 2` real matrix witness showing `thMap p q ≠ star p * q * p`. -/
theorem matrix_remPqp_thMap_ne :
    let p : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remPqpP, realMatrix_mem_projSet remPqp_p_proj.1 remPqp_p_proj.2⟩
    let q : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remPqpQ, realMatrix_mem_projSet remPqp_q_proj.1 remPqp_q_proj.2⟩
    (@thMap (Matrix (Fin 2) (Fin 2) ℝ) (@drcWeakProjCat _ (starRegToDRC _)) p.1 q).1 ≠
      star p.1 * q.1 * p.1 := by
  intro p q
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
  let _ := drcWeakProjCat (Matrix (Fin 2) (Fin 2) ℝ)
  have h1 : (@thMap (Matrix (Fin 2) (Fin 2) ℝ) (drcWeakProjCat _) p.1 q).1 =
      (@drcTheta _ (starRegToDRC _) p q).1 := by rw [drcWeakProjCat_thMap_val, drcTheta_val]
  have hp : star p.1 = p.1 := (mem_projSet_starReg_iff_star.mp p.2).2
  rw [h1, hp, matrix_drcTheta_eq_projThetaMat]
  exact projThetaMat_remPqp_ne

private lemma vtMap_congr_arg {C : Type u} [BiorderedCat C] {a b : C} (hab : a = b)
    (p : Set.Iic (SmallAlgCat.domObj a)) (q : Set.Iic (SmallAlgCat.domObj b))
    (hpq : p.1 = q.1) : (vtMap a p).1 = (vtMap b q).1 := by
  subst hab; exact congrArg (fun x ↦ (vtMap a x).1) (Subtype.ext hpq)

private lemma vdMap_congr_arg {C : Type u} [BiorderedCat C] {a b : C} (hab : a = b)
    (p : Set.Iic (SmallAlgCat.ranObj a)) (q : Set.Iic (SmallAlgCat.ranObj b))
    (hpq : p.1 = q.1) : (vdMap a p).1 = (vdMap b q).1 := by
  subst hab; exact congrArg (fun x ↦ (vdMap a x).1) (Subtype.ext hpq)

/-- Left-right inverse law for `vtMap`: `vtMap (mpInv a) (vtMap a p) = p`. -/
theorem starReg_vtMap_mpInv_vtMap (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vtMap S (@catOfDRC S (starRegToDRC S)) (StarRegularSemigroup.mpInv a)
      ⟨(@vtMap S (@catOfDRC S (starRegToDRC S)) a p).1,
        Set.mem_Iic.mpr (le_of_le_of_eq (@vtMap S (@catOfDRC S (starRegToDRC S)) a p).2
          (starReg_domObj_mpInv a).symm)⟩).1 = p.1 := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have hpa : LeftOrderedCat.leql p.1.1 (SmallAlgCat.dom a) := obj_le_iff_leql.mp p.2
  have hq : LeftOrderedCat.leql (SmallAlgCat.ranObj (leftRestrict p.1 a hpa)).1
      (SmallAlgCat.dom (StarRegularSemigroup.mpInv a)) := by
    rw [starReg_dom_mpInv]; exact obj_le_iff_leql.mp (@vtMap S (catOfDRC S) a p).2
  have hpab : LeftOrderedCat.leql p.1.1
      (SmallAlgCat.dom (SmallAlgCat.comp a (StarRegularSemigroup.mpInv a)
        (starReg_dom_mpInv a).symm)) := by
    rw [starReg_comp_mpInv, SmallAlgCat.dom_dom]; exact hpa
  have hcomp := leftRestrict_comp hpa (starReg_dom_mpInv a).symm hq hpab
  have hleft : leftRestrict p.1
      (SmallAlgCat.comp a (StarRegularSemigroup.mpInv a) (starReg_dom_mpInv a).symm) hpab =
      p.1.1 := by
    refine (leftRestrict_unique hpab ?_ p.1.2).symm
    rw [starReg_comp_mpInv]; exact hpa
  rw [hleft] at hcomp
  have hran := congrArg SmallAlgCat.ranObj hcomp
  rw [SmallAlgCat.ranObj_coe_obj, SmallAlgCat.ranObj_comp] at hran
  exact hran.symm

/-- Left-right inverse law for `vdMap`: `vdMap (mpInv a) (vdMap a q) = q`. -/
theorem starReg_vdMap_mpInv_vdMap (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vdMap S (@catOfDRC S (starRegToDRC S)) (StarRegularSemigroup.mpInv a)
      ⟨(@vdMap S (@catOfDRC S (starRegToDRC S)) a q).1,
        Set.mem_Iic.mpr (le_of_le_of_eq (@vdMap S (@catOfDRC S (starRegToDRC S)) a q).2
          (starReg_ranObj_mpInv a).symm)⟩).1 = q.1 := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have hqa : RightOrderedCat.leqr q.1.1 (SmallAlgCat.ran a) := obj_le_iff_leqr.mp q.2
  have hp : RightOrderedCat.leqr (SmallAlgCat.domObj (rightRestrict a q.1 hqa)).1
      (SmallAlgCat.ran (StarRegularSemigroup.mpInv a)) := by
    rw [starReg_ran_mpInv]; exact obj_le_iff_leqr.mp (@vdMap S (catOfDRC S) a q).2
  have hqba : RightOrderedCat.leqr q.1.1
      (SmallAlgCat.ran (SmallAlgCat.comp (StarRegularSemigroup.mpInv a) a
        (starReg_ran_mpInv a))) := by
    rw [starReg_mpInv_comp, SmallAlgCat.ran_ran]; exact hqa
  have hcomp := rightRestrict_comp hqa (starReg_ran_mpInv a) hp hqba
  have hright : rightRestrict
      (SmallAlgCat.comp (StarRegularSemigroup.mpInv a) a (starReg_ran_mpInv a)) q.1 hqba =
      q.1.1 := by
    refine (rightRestrict_unique hqba ?_ (SmallAlgCat.Obj.ran_eq q.1)).symm
    rw [starReg_mpInv_comp]; exact hqa
  rw [hright] at hcomp
  have hdom := congrArg SmallAlgCat.domObj hcomp
  rw [SmallAlgCat.domObj_coe_obj, SmallAlgCat.domObj_comp] at hdom
  exact hdom.symm

/-- Order isomorphism $\vartheta_a : \mathbf{d}(a)^\downarrow \simeq_o \mathbf{r}(a)^\downarrow$
with explicit inverse $\vartheta_{a^+}$. -/
@[instance_reducible]
noncomputable def starRegVtOrderIso (a : S) :
    @OrderIso
      (@Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
        (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
        (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
      (@Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
        (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
        (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
      (@Subtype.partialOrder _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))) _).toLE
      (@Subtype.partialOrder _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))) _).toLE :=
  let _ := starRegToDRC S; let _ := catOfDRC S
  { toFun := vtMap a
    invFun q :=
      let q' : Set.Iic (SmallAlgCat.domObj (StarRegularSemigroup.mpInv a)) :=
        ⟨q.1, Set.mem_Iic.mpr (le_of_le_of_eq q.2 (starReg_domObj_mpInv a).symm)⟩
      ⟨(vtMap (StarRegularSemigroup.mpInv a) q').1,
        Set.mem_Iic.mpr (le_of_le_of_eq (vtMap (StarRegularSemigroup.mpInv a) q').2
          (starReg_ranObj_mpInv a))⟩
    left_inv p := Subtype.ext (starReg_vtMap_mpInv_vtMap a p)
    right_inv q := Subtype.ext <| by
      let q' : Set.Iic (SmallAlgCat.domObj (StarRegularSemigroup.mpInv a)) :=
        ⟨q.1, Set.mem_Iic.mpr (le_of_le_of_eq q.2 (starReg_domObj_mpInv a).symm)⟩
      have h := starReg_vtMap_mpInv_vtMap (StarRegularSemigroup.mpInv a) q'
      exact (vtMap_congr_arg (StarRegularSemigroup.mpInv_mpInv a) _ _ rfl).symm.trans h
    map_rel_iff' {p₁ p₂} := by
      refine ⟨fun h ↦ ?_, fun h ↦ vtMap_mono a h⟩
      let q₁ : Set.Iic (SmallAlgCat.domObj (StarRegularSemigroup.mpInv a)) :=
        ⟨(vtMap a p₁).1, Set.mem_Iic.mpr (le_of_le_of_eq (vtMap a p₁).2
          (starReg_domObj_mpInv a).symm)⟩
      let q₂ : Set.Iic (SmallAlgCat.domObj (StarRegularSemigroup.mpInv a)) :=
        ⟨(vtMap a p₂).1, Set.mem_Iic.mpr (le_of_le_of_eq (vtMap a p₂).2
          (starReg_domObj_mpInv a).symm)⟩
      have hm : (vtMap (StarRegularSemigroup.mpInv a) q₁).1 ≤
          (vtMap (StarRegularSemigroup.mpInv a) q₂).1 :=
        vtMap_mono (StarRegularSemigroup.mpInv a) h
      rwa [starReg_vtMap_mpInv_vtMap a p₁, starReg_vtMap_mpInv_vtMap a p₂] at hm }

/-- Order isomorphism $\delta_a : \mathbf{r}(a)^\downarrow \simeq_o \mathbf{d}(a)^\downarrow$
with explicit inverse $\delta_{a^+}$. -/
@[instance_reducible]
noncomputable def starRegVdOrderIso (a : S) :
    @OrderIso
      (@Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
        (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
        (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
      (@Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
        (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
        (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a))
      (@Subtype.partialOrder _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))) _).toLE
      (@Subtype.partialOrder _ (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))) _).toLE :=
  let _ := starRegToDRC S; let _ := catOfDRC S
  { toFun := vdMap a
    invFun p :=
      let p' : Set.Iic (SmallAlgCat.ranObj (StarRegularSemigroup.mpInv a)) :=
        ⟨p.1, Set.mem_Iic.mpr (le_of_le_of_eq p.2 (starReg_ranObj_mpInv a).symm)⟩
      ⟨(vdMap (StarRegularSemigroup.mpInv a) p').1,
        Set.mem_Iic.mpr (le_of_le_of_eq (vdMap (StarRegularSemigroup.mpInv a) p').2
          (starReg_domObj_mpInv a))⟩
    left_inv q := Subtype.ext (starReg_vdMap_mpInv_vdMap a q)
    right_inv p := Subtype.ext <| by
      let p' : Set.Iic (SmallAlgCat.ranObj (StarRegularSemigroup.mpInv a)) :=
        ⟨p.1, Set.mem_Iic.mpr (le_of_le_of_eq p.2 (starReg_ranObj_mpInv a).symm)⟩
      have h := starReg_vdMap_mpInv_vdMap (StarRegularSemigroup.mpInv a) p'
      exact (vdMap_congr_arg (StarRegularSemigroup.mpInv_mpInv a) _ _ rfl).symm.trans h
    map_rel_iff' {q₁ q₂} := by
      refine ⟨fun h ↦ ?_, fun h ↦ vdMap_mono a h⟩
      let p₁ : Set.Iic (SmallAlgCat.ranObj (StarRegularSemigroup.mpInv a)) :=
        ⟨(vdMap a q₁).1, Set.mem_Iic.mpr (le_of_le_of_eq (vdMap a q₁).2
          (starReg_ranObj_mpInv a).symm)⟩
      let p₂ : Set.Iic (SmallAlgCat.ranObj (StarRegularSemigroup.mpInv a)) :=
        ⟨(vdMap a q₂).1, Set.mem_Iic.mpr (le_of_le_of_eq (vdMap a q₂).2
          (starReg_ranObj_mpInv a).symm)⟩
      have hm : (vdMap (StarRegularSemigroup.mpInv a) p₁).1 ≤
          (vdMap (StarRegularSemigroup.mpInv a) p₂).1 :=
        vdMap_mono (StarRegularSemigroup.mpInv a) h
      rwa [starReg_vdMap_mpInv_vdMap a q₁, starReg_vdMap_mpInv_vdMap a q₂] at hm }

/-- Bijectivity of `vtMap a` on `Set.Iic (domObj a)`. -/
theorem starReg_vtMap_bijective (a : S) :
    Function.Bijective (@vtMap S (@catOfDRC S (starRegToDRC S)) a) := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have h : ⇑(starRegVtOrderIso a) = @vtMap S (catOfDRC S) a := rfl
  exact h ▸ (starRegVtOrderIso a).bijective

/-- Bijectivity of `vdMap a` on `Set.Iic (ranObj a)`. -/
theorem starReg_vdMap_bijective (a : S) :
    Function.Bijective (@vdMap S (@catOfDRC S (starRegToDRC S)) a) := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  have h : ⇑(starRegVdOrderIso a) = @vdMap S (catOfDRC S) a := rfl
  exact h ▸ (starRegVdOrderIso a).bijective

/-- Involutory symmetry between `vdMap` and `vtMap`: $\delta_a = \vartheta_{a^*}$. -/
theorem starReg_vdMap_eq_vtMap_star (a : S)
    (q : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.ranObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vdMap S (@catOfDRC S (starRegToDRC S)) a q).1 =
      (@vtMap S (@catOfDRC S (starRegToDRC S)) (star a)
        ⟨q.1, Set.mem_Iic.mpr (le_of_le_of_eq q.2 (starReg_domObj_star a).symm)⟩).1 := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  apply SmallAlgCat.Obj.ext
  have hq : star q.1.1 = q.1.1 := (mem_projSet_starReg_iff_star.mp q.1.2).2
  have hvd : star (@vdMap S (catOfDRC S) a q).1.1 = (@vdMap S (catOfDRC S) a q).1.1 :=
    (mem_projSet_starReg_iff_star.mp (@vdMap S (catOfDRC S) a q).1.2).2
  rw [← hvd, starReg_vdMap_val, starReg_vtMap_val]
  calc star (a * StarRegularSemigroup.mpInv (a * q.1.1))
      = star (StarRegularSemigroup.mpInv (a * q.1.1)) * star a := star_mul _ _
    _ = StarRegularSemigroup.mpInv (star (a * q.1.1)) * star a := by
        rw [StarRegularSemigroup.mpInv_star]
    _ = StarRegularSemigroup.mpInv (q.1.1 * star a) * star a := by rw [star_mul, hq]

/-- Involutory symmetry between `vtMap` and `vdMap`: $\vartheta_a = \delta_{a^*}$. -/
theorem starReg_vtMap_eq_vdMap_star (a : S)
    (p : @Set.Iic (@SmallAlgCat.Obj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat)
      (@instPartialOrderObj S (@catOfDRC S (starRegToDRC S))).toPreorder
      (@SmallAlgCat.domObj S (@catOfDRC S (starRegToDRC S)).toSmallAlgCat a)) :
    (@vtMap S (@catOfDRC S (starRegToDRC S)) a p).1 =
      (@vdMap S (@catOfDRC S (starRegToDRC S)) (star a)
        ⟨p.1, Set.mem_Iic.mpr (le_of_le_of_eq p.2 (starReg_ranObj_star a).symm)⟩).1 := by
  let _ := starRegToDRC S; let _ := catOfDRC S
  apply SmallAlgCat.Obj.ext
  have hp : star p.1.1 = p.1.1 := (mem_projSet_starReg_iff_star.mp p.1.2).2
  have hvt : star (@vtMap S (catOfDRC S) a p).1.1 = (@vtMap S (catOfDRC S) a p).1.1 :=
    (mem_projSet_starReg_iff_star.mp (@vtMap S (catOfDRC S) a p).1.2).2
  rw [← hvt, starReg_vtMap_val, starReg_vdMap_val]
  calc star (StarRegularSemigroup.mpInv (p.1.1 * a) * a)
      = star a * star (StarRegularSemigroup.mpInv (p.1.1 * a)) := star_mul _ _
    _ = star a * StarRegularSemigroup.mpInv (star (p.1.1 * a)) := by
        rw [StarRegularSemigroup.mpInv_star]
    _ = star a * StarRegularSemigroup.mpInv (star a * p.1.1) := by rw [star_mul, hp]

/-- Involutory symmetry between `thMap` and `deMap`: $\Theta_{a^*} = \Delta_a$. -/
theorem starReg_thMap_star (a : S) :
    @thMap S (@drcWeakProjCat S (starRegToDRC S)) (star a) =
      @deMap S (@drcWeakProjCat S (starRegToDRC S)) a := by
  let _ := starRegToDRC S; let _ := drcWeakProjCat S
  funext p; apply Proj.ext
  have hp : star p.1 = p.1 := (mem_projSet_starReg_iff_star.mp p.2).2
  have hde : star (@deMap S (drcWeakProjCat S) a p).1 = (@deMap S (drcWeakProjCat S) a p).1 :=
    (mem_projSet_starReg_iff_star.mp (@deMap S (drcWeakProjCat S) a p).2).2
  rw [starReg_thMap_val, ← hde, starReg_deMap_val]; symm
  calc star (a * StarRegularSemigroup.mpInv (a * p.1))
      = star (StarRegularSemigroup.mpInv (a * p.1)) * star a := star_mul _ _
    _ = StarRegularSemigroup.mpInv (star (a * p.1)) * star a := by
        rw [StarRegularSemigroup.mpInv_star]
    _ = StarRegularSemigroup.mpInv (p.1 * star a) * star a := by rw [star_mul, hp]

/-- Involutory symmetry between `deMap` and `thMap`: $\Delta_{a^*} = \Theta_a$. -/
theorem starReg_deMap_star (a : S) :
    @deMap S (@drcWeakProjCat S (starRegToDRC S)) (star a) =
      @thMap S (@drcWeakProjCat S (starRegToDRC S)) a := by
  simpa only [star_star] using (starReg_thMap_star (star a)).symm

/-- In a `RegularStarSemigroup`, left and right restrictions match along $\vartheta_a$:
${}_p\downharpoonleft a = a\downharpoonright_{p\vartheta_a}$. -/
theorem regularStar_leftRestrict_eq_rightRestrict {R : Type u} [RegularStarSemigroup R]
    (a : R) {p : @SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat}
    (hp : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE p
      (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    @leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat p a
        (starReg_leql_dom_of_le hp) =
      @rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat a
        (@vtMap R (@catOfDRC R (starRegToDRC R)) a ⟨p, hp⟩).1
        (starReg_leqr_ran_of_le (@vtMap R (@catOfDRC R (starRegToDRC R)) a ⟨p, hp⟩).2) := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  rw [catOfDRC_leftRestrict, catOfDRC_rightRestrict, vtMap_val_eq_thMap, regularStar_thMap_val]
  have hmul : p.1 = (a * star a) * p.1 := by
    have hp' := (catOfDRC_obj_le_iff_mul_right (S := R)
      (p := p) (q := SmallAlgCat.domObj a)).mp hp
    rwa [SmallAlgCat.domObj_val, catOfDRC_dom, starRegToDRC_d,
      mpInv_eq_star_of_regularStar] at hp'
  calc p.1 * a = ((a * star a) * p.1) * a := by rw [← hmul]
    _ = a * (star a * p.1 * a) := by simp only [mul_assoc]

/-- Concrete `2 × 2` real matrix counterexample:
${}_p\downharpoonleft b \ne b\downharpoonright_{p\vartheta_b}$. -/
theorem matrix_remAb_leftRestrict_ne_rightRestrict :
    let p : @SmallAlgCat.Obj (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat :=
      ⟨remAbP, realMatrix_mem_projSet remAb_projections.1.1 remAb_projections.1.2⟩
    have hp : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE p
        (@SmallAlgCat.domObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat remAbB) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.domObj_val, catOfDRC_dom,
        starRegToDRC_matrix_d_eq_matD, matD_remAb_b]
      exact remAb_projections.2.2.2.1.symm
    let q := (@vtMap (Matrix (Fin 2) (Fin 2) ℝ)
      (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))
      remAbB ⟨p, hp⟩).1
    q.1 = remAbQ ∧
      @leftRestrict (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toLeftOrderedCat p remAbB
          (starReg_leql_dom_of_le hp) ≠
        @rightRestrict (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toRightOrderedCat remAbB q
          (starReg_leqr_ran_of_le (@vtMap (Matrix (Fin 2) (Fin 2) ℝ)
            (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))
            remAbB ⟨p, hp⟩).2) := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
  intro p hp q
  have hq : q.1 = remAbQ := by
    change (@vtMap _ (catOfDRC _) remAbB ⟨p, hp⟩).1.1 = remAbQ
    rw [drcWeakProjCat_vtMap_val, starRegToDRC_matrix_r_eq_matR]
    exact remAb_restrict_ne.1.symm
  refine ⟨hq, ?_⟩
  rw [catOfDRC_leftRestrict, catOfDRC_rightRestrict, hq]
  exact remAb_restrict_ne.2

end DownSetMapsAndPropStar3

/-! ### 4. Projection-algebra morphisms and global conjugation law -/

section G1LawsAndCounterexamples

section RegularStarG1

variable {R : Type u} [RegularStarSemigroup R]

/-- In a `RegularStarSemigroup`, `vtMap a` preserves `th`. -/
theorem regularStar_vtMap_map_th (a : R)
    (p q : @Set.Iic (@SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat)
      (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toPreorder
      (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    (@vtMap R (@catOfDRC R (starRegToDRC R)) a
      ⟨@th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) q.1 p.1,
        Set.mem_Iic.mpr (le_trans
          ((@WeakProjCat.obj_le_iff_paLE R (@drcWeakProjCat R (starRegToDRC R)) _ _).mpr
            (@th_paLE _ (@drcProjAlg R (starRegToDRC R)) q.1 p.1)) q.2)⟩).1 =
      @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@vtMap R (@catOfDRC R (starRegToDRC R)) a q).1
        (@vtMap R (@catOfDRC R (starRegToDRC R)) a p).1 := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  apply Proj.ext
  have hp_mul : p.1.1 * (a * star a) = p.1.1 := by
    have h := (catOfDRC_obj_le_iff_mul_left (S := R) (p := p.1) (q := SmallAlgCat.domObj a)).mp p.2
    simpa only [SmallAlgCat.domObj_val, catOfDRC_dom, starRegToDRC_d,
      mpInv_eq_star_of_regularStar] using h.symm
  have hq_mul : q.1.1 * (a * star a) = q.1.1 := by
    have h := (catOfDRC_obj_le_iff_mul_left (S := R) (p := q.1) (q := SmallAlgCat.domObj a)).mp q.2
    simpa only [SmallAlgCat.domObj_val, catOfDRC_dom, starRegToDRC_d,
      mpInv_eq_star_of_regularStar] using h.symm
  rw [vtMap_val_eq_thMap, regularStar_thMap_val]
  change star a * (th q.1 p.1).1 * a = _
  rw [drcProjAlg_th, (regularStar_drcTheta_val q.1 p.1).1, drcProjAlg_th,
    (regularStar_drcTheta_val (vtMap a q).1 (vtMap a p).1).1,
    vtMap_val_eq_thMap, vtMap_val_eq_thMap, regularStar_thMap_val, regularStar_thMap_val]
  calc star a * (q.1.1 * p.1.1 * q.1.1) * a
      = star a * ((q.1.1 * (a * star a)) * (p.1.1 * (a * star a)) * q.1.1) * a := by
        rw [hq_mul, hp_mul]
    _ = (star a * q.1.1 * a) * (star a * p.1.1 * a) * (star a * q.1.1 * a) := by
        simp only [mul_assoc]

/-- In a `RegularStarSemigroup`, `vtMap a` preserves `de`. -/
theorem regularStar_vtMap_map_de (a : R)
    (p q : @Set.Iic (@SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat)
      (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toPreorder
      (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    (@vtMap R (@catOfDRC R (starRegToDRC R)) a
      ⟨@de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) q.1 p.1,
        Set.mem_Iic.mpr (le_trans
          ((@WeakProjCat.obj_le_iff_paLE R (@drcWeakProjCat R (starRegToDRC R)) _ _).mpr
            (@de_paLE _ (@drcProjAlg R (starRegToDRC R)) q.1 p.1)) q.2)⟩).1 =
      @de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@vtMap R (@catOfDRC R (starRegToDRC R)) a q).1
        (@vtMap R (@catOfDRC R (starRegToDRC R)) a p).1 := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  simpa only [drcProjAlg_th, drcProjAlg_de, starReg_drcTheta_eq_drcDelta] using
    regularStar_vtMap_map_th a p q

/-- In a `RegularStarSemigroup`, `vdMap a` preserves `th`. -/
theorem regularStar_vdMap_map_th (a : R)
    (p q : @Set.Iic (@SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat)
      (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toPreorder
      (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    (@vdMap R (@catOfDRC R (starRegToDRC R)) a
      ⟨@th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) q.1 p.1,
        Set.mem_Iic.mpr (le_trans
          ((@WeakProjCat.obj_le_iff_paLE R (@drcWeakProjCat R (starRegToDRC R)) _ _).mpr
            (@th_paLE _ (@drcProjAlg R (starRegToDRC R)) q.1 p.1)) q.2)⟩).1 =
      @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@vdMap R (@catOfDRC R (starRegToDRC R)) a q).1
        (@vdMap R (@catOfDRC R (starRegToDRC R)) a p).1 := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  let p' : Set.Iic (SmallAlgCat.domObj (star a)) :=
    ⟨p.1, Set.mem_Iic.mpr (le_of_le_of_eq p.2 (starReg_domObj_star a).symm)⟩
  let q' : Set.Iic (SmallAlgCat.domObj (star a)) :=
    ⟨q.1, Set.mem_Iic.mpr (le_of_le_of_eq q.2 (starReg_domObj_star a).symm)⟩
  have h := regularStar_vtMap_map_th (star a) p' q'
  have hL : (@vdMap R (catOfDRC R) a
      ⟨th q.1 p.1, Set.mem_Iic.mpr (le_trans
        ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE q.1 p.1)) q.2)⟩).1 =
      (@vtMap R (catOfDRC R) (star a)
        ⟨th q'.1 p'.1, Set.mem_Iic.mpr (le_trans
          ((WeakProjCat.obj_le_iff_paLE _ _).mpr (th_paLE q'.1 p'.1)) q'.2)⟩).1 :=
    starReg_vdMap_eq_vtMap_star a _
  rw [hL, h, ← starReg_vdMap_eq_vtMap_star a q, ← starReg_vdMap_eq_vtMap_star a p]

/-- In a `RegularStarSemigroup`, `vdMap a` preserves `de`. -/
theorem regularStar_vdMap_map_de (a : R)
    (p q : @Set.Iic (@SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat)
      (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toPreorder
      (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    (@vdMap R (@catOfDRC R (starRegToDRC R)) a
      ⟨@de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) q.1 p.1,
        Set.mem_Iic.mpr (le_trans
          ((@WeakProjCat.obj_le_iff_paLE R (@drcWeakProjCat R (starRegToDRC R)) _ _).mpr
            (@de_paLE _ (@drcProjAlg R (starRegToDRC R)) q.1 p.1)) q.2)⟩).1 =
      @de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@vdMap R (@catOfDRC R (starRegToDRC R)) a q).1
        (@vdMap R (@catOfDRC R (starRegToDRC R)) a p).1 := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  simpa only [drcProjAlg_th, drcProjAlg_de, starReg_drcTheta_eq_drcDelta] using
    regularStar_vdMap_map_th a p q

/-- Global projection conjugation identity in any `RegularStarSemigroup`:
$\theta_{p\Theta_a} = \Delta_a \theta_p \Theta_a = \Theta_{a^*} \theta_p \Theta_a$. -/
theorem regularStar_G1b (a : R) (p t : @Proj R (starRegToDRC R)) :
    @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@thMap R (@drcWeakProjCat R (starRegToDRC R)) a p) t =
      @thMap R (@drcWeakProjCat R (starRegToDRC R)) a
        (@th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) p
          (@deMap R (@drcWeakProjCat R (starRegToDRC R)) a t)) ∧
      @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
          (@thMap R (@drcWeakProjCat R (starRegToDRC R)) a p) t =
        @thMap R (@drcWeakProjCat R (starRegToDRC R)) a
          (@th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) p
            (@thMap R (@drcWeakProjCat R (starRegToDRC R)) (star a) t)) := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  have h1 : th (thMap a p) t = thMap a (th p (deMap a t)) := Proj.ext <| by
    rw [drcProjAlg_th, (regularStar_drcTheta_val (thMap a p) t).1, regularStar_thMap_val,
      regularStar_thMap_val, drcProjAlg_th, (regularStar_drcTheta_val p (deMap a t)).1,
      regularStar_deMap_val]
    simp only [mul_assoc]
  exact ⟨h1, by rwa [starReg_thMap_star a]⟩

end RegularStarG1

/-- Concrete `2 × 2` real matrix counterexample: `vtMap remG1A` is not a projection-algebra
homomorphism on `Set.Iic (domObj remG1A)`. -/
theorem matrix_remG1_vtMap_not_hom :
    let p₀ : @SmallAlgCat.Obj (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat :=
      ⟨remG1P, realMatrix_mem_projSet remG1_projections.1.1 remG1_projections.1.2⟩
    let q₀ : @SmallAlgCat.Obj (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat :=
      ⟨remG1Q, realMatrix_mem_projSet remG1_projections.2.1.1 remG1_projections.2.1.2⟩
    have hp : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE p₀
        (@SmallAlgCat.domObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat remG1A) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.domObj_val, catOfDRC_dom,
        starRegToDRC_matrix_d_eq_matD]
      exact remG1_projections.2.2.1.symm
    have hq : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE q₀
        (@SmallAlgCat.domObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat remG1A) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.domObj_val, catOfDRC_dom,
        starRegToDRC_matrix_d_eq_matD]
      exact remG1_projections.2.2.2.symm
    (@vtMap _ (@catOfDRC _ (starRegToDRC _)) remG1A
      ⟨@th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _)) q₀ p₀,
        Set.mem_Iic.mpr (le_trans
          ((@WeakProjCat.obj_le_iff_paLE _ (@drcWeakProjCat _ (starRegToDRC _)) _ _).mpr
            (@th_paLE _ (@drcProjAlg _ (starRegToDRC _)) q₀ p₀)) hq)⟩).1 ≠
      @th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _))
        (@vtMap _ (@catOfDRC _ (starRegToDRC _)) remG1A ⟨q₀, hq⟩).1
        (@vtMap _ (@catOfDRC _ (starRegToDRC _)) remG1A ⟨p₀, hp⟩).1 := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
  let _ := drcWeakProjCat (Matrix (Fin 2) (Fin 2) ℝ)
  intro p₀ q₀ hp hq h; have hv := congrArg Subtype.val h
  rw [vtMap_val_eq_thMap, vtMap_val_eq_thMap, vtMap_val_eq_thMap] at hv
  simp only [drcWeakProjCat_thMap_val, drcProjAlg_th, drcTheta_val,
    starRegToDRC_matrix_r_eq_matR] at hv
  exact remG1_theta_not_hom hv

/-- Concrete `2 × 2` real matrix counterexample: `thMap remG1A` is not a projection-algebra
homomorphism. -/
theorem matrix_remG1_thMap_not_hom :
    let p₀ : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remG1P, realMatrix_mem_projSet remG1_projections.1.1 remG1_projections.1.2⟩
    let q₀ : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remG1Q, realMatrix_mem_projSet remG1_projections.2.1.1 remG1_projections.2.1.2⟩
    @thMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A
        (@th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _)) q₀ p₀) ≠
      @th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _))
        (@thMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A q₀)
        (@thMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A p₀) := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
  let _ := drcWeakProjCat (Matrix (Fin 2) (Fin 2) ℝ)
  intro p₀ q₀ h; have hv := congrArg Subtype.val h
  simp only [drcWeakProjCat_thMap_val, drcProjAlg_th, drcTheta_val,
    starRegToDRC_matrix_r_eq_matR] at hv
  exact remG1_theta_not_hom hv

/-- Concrete `2 × 2` real matrix counterexample:
$\theta_{p\Theta_a} \ne \Delta_a \theta_p \Theta_a$ at `p = 1`, `t = remG1P`, `a = remG1A`. -/
theorem matrix_remG1_not_G1b :
    let p₁ : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨(1 : Matrix (Fin 2) (Fin 2) ℝ),
        realMatrix_mem_projSet (Matrix.mul_one 1) Matrix.transpose_one⟩
    let t₀ : @Proj (Matrix (Fin 2) (Fin 2) ℝ) (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)) :=
      ⟨remG1P, realMatrix_mem_projSet remG1_projections.1.1 remG1_projections.1.2⟩
    @th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _))
        (@thMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A p₁) t₀ ≠
      @thMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A
        (@th (@Proj _ (starRegToDRC _)) (@drcProjAlg _ (starRegToDRC _)) p₁
          (@deMap _ (@drcWeakProjCat _ (starRegToDRC _)) remG1A t₀)) := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)
  let _ := drcWeakProjCat (Matrix (Fin 2) (Fin 2) ℝ)
  intro p₁ t₀ h; have hv := congrArg Subtype.val h
  simp only [drcProjAlg_th, matrix_drcTheta_eq_projThetaMat, drcWeakProjCat_thMap_val,
    drcWeakProjCat_deMap_val, starRegToDRC_matrix_r_eq_matR,
    starRegToDRC_matrix_d_eq_matD] at hv
  exact remG1_G1b_ne hv

end G1LawsAndCounterexamples

/-! ### 5. Linked pairs, simplifications, and `3 × 3` matrix counterexamples -/

section LinkedPairs

/-- A *$b$-linked pair* `(e, f)` in a weak projection category `C`:
$e\Theta_b\theta_f = f$ and $f\Delta_b\delta_e = e$. -/
def IsLinkedPair {C : Type u} [WeakProjCat C] (b : C) (e f : SmallAlgCat.Obj C) : Prop :=
  th f (thMap b e) = f ∧ de e (deMap b f) = e

/-- Definitional unfolding of `IsLinkedPair`. -/
lemma isLinkedPair_def {C : Type u} [WeakProjCat C] (b : C) (e f : SmallAlgCat.Obj C) :
    IsLinkedPair b e f = (th f (thMap b e) = f ∧ de e (deMap b f) = e) := rfl

/-- Simp characterization of `IsLinkedPair`. -/
@[simp, grind =] theorem isLinkedPair_iff {C : Type u} [WeakProjCat C] (b : C)
    (e f : SmallAlgCat.Obj C) :
    IsLinkedPair b e f ↔ th f (thMap b e) = f ∧ de e (deMap b f) = e := Iff.rfl

/-- In a $*$-regular semigroup, `IsLinkedPair b e f` simplifies to
$e\Theta_b\theta_f = f$ and $f\Theta_{b^*}\theta_e = e$. -/
theorem starReg_isLinkedPair_iff_th {S : Type u} [StarRegularSemigroup S]
    (b : S) (e f : @Proj S (starRegToDRC S)) :
    @IsLinkedPair S (@drcWeakProjCat S (starRegToDRC S)) b e f ↔
      @th (@Proj S (starRegToDRC S)) (@drcProjAlg S (starRegToDRC S)) f
          (@thMap S (@drcWeakProjCat S (starRegToDRC S)) b e) = f ∧
        @th (@Proj S (starRegToDRC S)) (@drcProjAlg S (starRegToDRC S)) e
          (@thMap S (@drcWeakProjCat S (starRegToDRC S)) (star b) f) = e := by
  let _ := starRegToDRC S; let _ := drcWeakProjCat S
  rw [isLinkedPair_iff, drcProjAlg_de, ← starReg_drcTheta_eq_drcDelta, ← drcProjAlg_th,
    starReg_thMap_star b]

section RegularStarLinkedPairs

variable {R : Type u} [RegularStarSemigroup R]

private lemma regularStar_th_eq_de (p q : @Proj R (starRegToDRC R)) :
    @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) p q =
      @de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R)) p q := by
  let _ := starRegToDRC R; let _ := drcProjAlg R
  rw [drcProjAlg_th, drcProjAlg_de, starReg_drcTheta_eq_drcDelta]

/-- For arbitrary projections `p, s` and morphism `b` in a `RegularStarSemigroup`,
`(projE p b s, projFFinal p b s)` is a $b$-linked pair. -/
theorem regularStar_isLinkedPair_projE_projFFinal (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @IsLinkedPair R (@drcWeakProjCat R (starRegToDRC R)) b
      (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s)
      (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  set e := projE p b s; set f := projFFinal p b s
  have hp_mul : p.1 * p.1 = p.1 := (mem_projSet_starReg_iff_star.mp p.2).1
  have hs_mul : s.1 * s.1 = s.1 := (mem_projSet_starReg_iff_star.mp s.2).1
  have hf_mul : f.1 * f.1 = f.1 := (mem_projSet_starReg_iff_star.mp f.2).1
  have he_mul : e.1 * e.1 = e.1 := (mem_projSet_starReg_iff_star.mp e.2).1
  have he_val : e.1 = p.1 * b * s.1 * star b * p.1 := by
    change (projE p b s).1 = _
    rw [projE_def, drcProjAlg_de, ← starReg_drcTheta_eq_drcDelta,
      (regularStar_drcTheta_val p (deMap b s)).1, regularStar_deMap_val]
    simp only [mul_assoc]
  have hf_val : f.1 = s.1 * star b * p.1 * b * s.1 := by
    change (projFFinal p b s).1 = _
    rw [projFFinal_def, drcProjAlg_th, (regularStar_drcTheta_val s (thMap b p)).1,
      regularStar_thMap_val]
    simp only [mul_assoc]
  have hmid_f : s.1 * (star b * e.1 * b) * s.1 = f.1 := by
    calc s.1 * (star b * e.1 * b) * s.1
        = (s.1 * star b * p.1 * b) * s.1 * (star b * p.1 * b * s.1) := by
          rw [he_val]; simp only [mul_assoc]
      _ = (s.1 * star b * p.1 * b) * (s.1 * s.1) * (star b * p.1 * b * s.1) := by rw [hs_mul]
      _ = f.1 * f.1 := by rw [hf_val]; simp only [mul_assoc]
      _ = f.1 := hf_mul
  have hmid_e : p.1 * (b * f.1 * star b) * p.1 = e.1 := by
    calc p.1 * (b * f.1 * star b) * p.1
        = (p.1 * b * s.1 * star b) * p.1 * (b * s.1 * star b * p.1) := by
          rw [hf_val]; simp only [mul_assoc]
      _ = (p.1 * b * s.1 * star b) * (p.1 * p.1) * (b * s.1 * star b * p.1) := by rw [hp_mul]
      _ = e.1 * e.1 := by rw [he_val]; simp only [mul_assoc]
      _ = e.1 := he_mul
  refine ⟨Proj.ext ?_, Proj.ext ?_⟩
  · rw [drcProjAlg_th, (regularStar_drcTheta_val f (thMap b e)).1, regularStar_thMap_val]
    have hfs : f.1 * s.1 = f.1 := by rw [hf_val, mul_assoc, hs_mul]
    have hsf : s.1 * f.1 = f.1 := by rw [hf_val]; simp only [← mul_assoc, hs_mul]
    calc f.1 * (star b * e.1 * b) * f.1
        = (f.1 * s.1) * (star b * e.1 * b) * (s.1 * f.1) := by rw [hfs, hsf]
      _ = f.1 * (s.1 * (star b * e.1 * b) * s.1) * f.1 := by simp only [mul_assoc]
      _ = f.1 := by rw [hmid_f, hf_mul, hf_mul]
  · rw [drcProjAlg_de, ← starReg_drcTheta_eq_drcDelta,
      (regularStar_drcTheta_val e (deMap b f)).1, regularStar_deMap_val]
    have hep : e.1 * p.1 = e.1 := by rw [he_val, mul_assoc, hp_mul]
    have hpe : p.1 * e.1 = e.1 := by rw [he_val]; simp only [← mul_assoc, hp_mul]
    calc e.1 * (b * f.1 * star b) * e.1
        = (e.1 * p.1) * (b * f.1 * star b) * (p.1 * e.1) := by rw [hep, hpe]
      _ = e.1 * (p.1 * (b * f.1 * star b) * p.1) * e.1 := by simp only [mul_assoc]
      _ = e.1 := by rw [hmid_e, he_mul, he_mul]

/-- Formula for `projE1` on any $b$-linked pair `(e, f)`: $e_1(e, b, f) = e\theta_{\mathbf{d}(b)}$.
-/
theorem regularStar_projE1_of_linked {b : R} {e f : @Proj R (starRegToDRC R)}
    (h : @IsLinkedPair R (@drcWeakProjCat R (starRegToDRC R)) b e f) :
    @projE1 R (@drcWeakProjCat R (starRegToDRC R)) e b f =
      @th (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat b) e := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R; let _ := regularStarImaokaProjAlg R
  have h1 : projE1 e b f = th (th (SmallAlgCat.domObj b) e) (deMap b f) := by
    rw [projE1_def, ← regularStar_th_eq_de]
  calc projE1 e b f = th (th (SmallAlgCat.domObj b) e) (deMap b f) := h1
    _ = th (SmallAlgCat.domObj b) (th e (th (SmallAlgCat.domObj b) (deMap b f))) :=
        (ImaokaProjAlg.th_th_th_eq (SmallAlgCat.domObj b) e (deMap b f)).symm
    _ = th (SmallAlgCat.domObj b) (th e (de (SmallAlgCat.domObj b) (deMap b f))) := by
        rw [regularStar_th_eq_de (SmallAlgCat.domObj b) (deMap b f)]
    _ = th (SmallAlgCat.domObj b) (th e (deMap b f)) := by rw [de_domObj_deMap]
    _ = th (SmallAlgCat.domObj b) (de e (deMap b f)) := by rw [regularStar_th_eq_de e (deMap b f)]
    _ = th (SmallAlgCat.domObj b) e := by rw [h.2]

/-- Formula for `projE2` on any $b$-linked pair `(e, f)`: $e_2(e, b, f) = f\Delta_b$. -/
theorem regularStar_projE2_of_linked {b : R} {e f : @Proj R (starRegToDRC R)}
    (h : @IsLinkedPair R (@drcWeakProjCat R (starRegToDRC R)) b e f) :
    @projE2 R (@drcWeakProjCat R (starRegToDRC R)) e b f =
      @deMap R (@drcWeakProjCat R (starRegToDRC R)) b f := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  calc projE2 e b f = th (deMap b f) e := rfl
    _ = th (thMap (star b) f) e := by rw [← starReg_thMap_star b]
    _ = thMap (star b) (th f (thMap (star (star b)) e)) := (regularStar_G1b (star b) f e).2
    _ = thMap (star b) (th f (thMap b e)) := by rw [star_star]
    _ = thMap (star b) f := by rw [h.1]
    _ = deMap b f := starReg_thMap_star b ▸ rfl

/-- Formula for `projF1` on any $b$-linked pair `(e, f)`: $f_1(e, b, f) = e\Theta_b$. -/
theorem regularStar_projF1_of_linked {b : R} {e f : @Proj R (starRegToDRC R)}
    (h : @IsLinkedPair R (@drcWeakProjCat R (starRegToDRC R)) b e f) :
    @projF1 R (@drcWeakProjCat R (starRegToDRC R)) e b f =
      @thMap R (@drcWeakProjCat R (starRegToDRC R)) b e := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  calc projF1 e b f = de (thMap b e) f := rfl
    _ = th (thMap b e) f := (regularStar_th_eq_de (thMap b e) f).symm
    _ = thMap b (th e (deMap b f)) := (regularStar_G1b b e f).1
    _ = thMap b (de e (deMap b f)) := by rw [regularStar_th_eq_de e (deMap b f)]
    _ = thMap b e := by rw [h.2]

/-- Formula for `projF2` on any $b$-linked pair `(e, f)`: $f_2(e, b, f) = f\delta_{\mathbf{r}(b)}$.
-/
theorem regularStar_projF2_of_linked {b : R} {e f : @Proj R (starRegToDRC R)}
    (h : @IsLinkedPair R (@drcWeakProjCat R (starRegToDRC R)) b e f) :
    @projF2 R (@drcWeakProjCat R (starRegToDRC R)) e b f =
      @de (@Proj R (starRegToDRC R)) (@drcProjAlg R (starRegToDRC R))
        (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat b) f := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R; let _ := regularStarImaokaProjAlg R
  have h1 : projF2 e b f = th (th (SmallAlgCat.ranObj b) f) (thMap b e) := by
    rw [projF2_def, ← regularStar_th_eq_de]
  calc projF2 e b f = th (th (SmallAlgCat.ranObj b) f) (thMap b e) := h1
    _ = th (SmallAlgCat.ranObj b) (th f (th (SmallAlgCat.ranObj b) (thMap b e))) :=
        (ImaokaProjAlg.th_th_th_eq (SmallAlgCat.ranObj b) f (thMap b e)).symm
    _ = th (SmallAlgCat.ranObj b) (th f (thMap b e)) := by rw [th_ranObj_thMap]
    _ = th (SmallAlgCat.ranObj b) f := by rw [h.1]
    _ = de (SmallAlgCat.ranObj b) f := regularStar_th_eq_de (SmallAlgCat.ranObj b) f

/-- Linked-pair invariance of `projE`: $e(e, b, f) = e$. -/
theorem regularStar_projE_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projE R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projE R (@drcWeakProjCat R (starRegToDRC R)) p b s :=
  (regularStar_isLinkedPair_projE_projFFinal p b s).2

/-- Linked-pair invariance of `projE1`: $e_1(e, b, f) = e_1(p, b, s)$. -/
theorem regularStar_projE1_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projE1 R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projE1 R (@drcWeakProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R; let _ := regularStarImaokaProjAlg R
  rw [regularStar_projE1_of_linked (regularStar_isLinkedPair_projE_projFFinal p b s),
    projE_def, projE1_def, ← regularStar_th_eq_de, ← regularStar_th_eq_de]
  calc th (SmallAlgCat.domObj b) (th p (deMap b s))
      = th (SmallAlgCat.domObj b) (th p (de (SmallAlgCat.domObj b) (deMap b s))) := by
        rw [de_domObj_deMap]
    _ = th (SmallAlgCat.domObj b) (th p (th (SmallAlgCat.domObj b) (deMap b s))) := by
        rw [regularStar_th_eq_de (SmallAlgCat.domObj b) (deMap b s)]
    _ = th (th (SmallAlgCat.domObj b) p) (deMap b s) :=
        ImaokaProjAlg.th_th_th_eq (SmallAlgCat.domObj b) p (deMap b s)

/-- Linked-pair invariance of `projE2`: $e_2(e, b, f) = e_2(p, b, s)$. -/
theorem regularStar_projE2_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projE2 R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projE2 R (@drcWeakProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  rw [regularStar_projE2_of_linked (regularStar_isLinkedPair_projE_projFFinal p b s),
    projFFinal_def, projE2_def, ← starReg_thMap_star b]
  calc thMap (star b) (th s (thMap b p))
      = thMap (star b) (th s (deMap (star b) p)) := by rw [starReg_deMap_star b]
    _ = th (thMap (star b) s) p := ((regularStar_G1b (star b) s p).1).symm

/-- Linked-pair invariance of `projF1`: $f_1(e, b, f) = f_1(p, b, s)$. -/
theorem regularStar_projF1_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projF1 R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projF1 R (@drcWeakProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  rw [regularStar_projF1_of_linked (regularStar_isLinkedPair_projE_projFFinal p b s),
    projE_def, projF1_def, ← regularStar_th_eq_de, ← regularStar_th_eq_de]
  exact ((regularStar_G1b b p s).1).symm

/-- Linked-pair invariance of `projF2`: $f_2(e, b, f) = f_2(p, b, s)$. -/
theorem regularStar_projF2_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projF2 R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projF2 R (@drcWeakProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R; let _ := regularStarImaokaProjAlg R
  rw [regularStar_projF2_of_linked (regularStar_isLinkedPair_projE_projFFinal p b s),
    projFFinal_def, projF2_def, ← regularStar_th_eq_de, ← regularStar_th_eq_de]
  calc th (SmallAlgCat.ranObj b) (th s (thMap b p))
      = th (SmallAlgCat.ranObj b) (th s (th (SmallAlgCat.ranObj b) (thMap b p))) := by
        rw [th_ranObj_thMap]
    _ = th (th (SmallAlgCat.ranObj b) s) (thMap b p) :=
        ImaokaProjAlg.th_th_th_eq (SmallAlgCat.ranObj b) s (thMap b p)

/-- Linked-pair invariance of `projFFinal`: $f(e, b, f) = f$. -/
theorem regularStar_projFFinal_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @projFFinal R (@drcWeakProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s :=
  (regularStar_isLinkedPair_projE_projFFinal p b s).1

/-- Linked-pair invariance of `lamMor`: $\lambda(e, b, f) = \lambda(p, b, s)$. -/
theorem regularStar_lamMor_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @lamMor R (@drcWeakChainedProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @lamMor R (@drcWeakChainedProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakChainedProjCat R
  rw [drc_lamMor_eq, drc_lamMor_eq, regularStar_projE_linked, regularStar_projFFinal_linked]

/-- Linked-pair invariance of `rhoMor`: $\rho(e, b, f) = \rho(p, b, s)$. -/
theorem regularStar_rhoMor_linked (p : @Proj R (starRegToDRC R)) (b : R)
    (s : @Proj R (starRegToDRC R)) :
    @rhoMor R (@drcWeakChainedProjCat R (starRegToDRC R))
        (@projE R (@drcWeakProjCat R (starRegToDRC R)) p b s) b
        (@projFFinal R (@drcWeakProjCat R (starRegToDRC R)) p b s) =
      @rhoMor R (@drcWeakChainedProjCat R (starRegToDRC R)) p b s := by
  let _ := starRegToDRC R; let _ := drcWeakChainedProjCat R
  rw [drc_rhoMor_eq, drc_rhoMor_eq, regularStar_projE_linked, regularStar_projFFinal_linked]

/-- In a `RegularStarSemigroup`, right restrictions agree with left restrictions along $\delta_a$:
$a\downharpoonright_q = {}_{q\delta_a}\downharpoonleft a$. -/
theorem regularStar_rightRestrict_eq_leftRestrict (a : R)
    {q : @SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat}
    (hq : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE q
      (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a)) :
    @rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat a q
        (starReg_leqr_ran_of_le hq) =
      @leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat
        (@vdMap R (@catOfDRC R (starRegToDRC R)) a ⟨q, hq⟩).1 a
        (starReg_leql_dom_of_le (@vdMap R (@catOfDRC R (starRegToDRC R)) a ⟨q, hq⟩).2) := by
  let _ := starRegToDRC R; let _ := drcWeakProjCat R
  have hmul : q.1 = q.1 * (star a * a) := by
    have hq' := (catOfDRC_obj_le_iff_mul_left (S := R)
      (p := q) (q := SmallAlgCat.ranObj a)).mp hq
    rwa [SmallAlgCat.ranObj_val, catOfDRC_ran, starRegToDRC_r,
      mpInv_eq_star_of_regularStar] at hq'
  rw [catOfDRC_rightRestrict, catOfDRC_leftRestrict, vdMap_val_eq_deMap, regularStar_deMap_val]
  calc a * q.1 = a * (q.1 * (star a * a)) := by rw [← hmul]
    _ = (a * q.1 * star a) * a := by simp only [mul_assoc]

/-- Double-to-single restriction identity (left then right) in a `RegularStarSemigroup`:
$({}_p\downharpoonleft a)\downharpoonright_q = a\downharpoonright_q$. -/
theorem regularStar_rightRestrict_leftRestrict (a : R)
    {p q : @SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat}
    (hp : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE p
      (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a))
    (hq : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE q
      (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat
        (@leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat p a
          (starReg_leql_dom_of_le hp)))) :
    @rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat
        (@leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat p a
          (starReg_leql_dom_of_le hp)) q (starReg_leqr_ran_of_le hq) =
      @rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat a q
        (starReg_leqr_ran_of_le_leftRestrict hp hq) := by
  let _ := starRegToDRC R; let _ := catOfDRC R
  have hq' : q ≤ (vtMap a ⟨p, hp⟩).1 := by simpa only [vtMap_val] using hq
  have hmul : q.1 = (vtMap a ⟨p, hp⟩).1.1 * q.1 :=
    (catOfDRC_obj_le_iff_mul_right (S := R) (p := q) (q := (vtMap a ⟨p, hp⟩).1)).mp hq'
  rw [catOfDRC_rightRestrict, catOfDRC_rightRestrict,
    regularStar_leftRestrict_eq_rightRestrict a hp, catOfDRC_rightRestrict, mul_assoc, ← hmul]

/-- Double-to-single restriction identity (right then left) in a `RegularStarSemigroup`:
${}_r\downharpoonleft (a\downharpoonright_s) = {}_r\downharpoonleft a$. -/
theorem regularStar_leftRestrict_rightRestrict (a : R)
    {r s : @SmallAlgCat.Obj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat}
    (hs : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE s
      (@SmallAlgCat.ranObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat a))
    (hr : @LE.le _ (@instPartialOrderObj R (@catOfDRC R (starRegToDRC R))).toLE r
      (@SmallAlgCat.domObj R (@catOfDRC R (starRegToDRC R)).toSmallAlgCat
        (@rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat a s
          (starReg_leqr_ran_of_le hs)))) :
    @leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat r
        (@rightRestrict R (@catOfDRC R (starRegToDRC R)).toRightOrderedCat a s
          (starReg_leqr_ran_of_le hs)) (starReg_leql_dom_of_le hr) =
      @leftRestrict R (@catOfDRC R (starRegToDRC R)).toLeftOrderedCat r a
        (starReg_leql_dom_of_le_rightRestrict hs hr) := by
  let _ := starRegToDRC R; let _ := catOfDRC R
  have hr' : r ≤ (vdMap a ⟨s, hs⟩).1 := by simpa only [vdMap_val] using hr
  have hmul : r.1 = r.1 * (vdMap a ⟨s, hs⟩).1.1 :=
    (catOfDRC_obj_le_iff_mul_left (S := R) (p := r) (q := (vdMap a ⟨s, hs⟩).1)).mp hr'
  rw [catOfDRC_leftRestrict, catOfDRC_leftRestrict, regularStar_rightRestrict_eq_leftRestrict a hs,
    catOfDRC_leftRestrict, ← mul_assoc, ← hmul]

end RegularStarLinkedPairs

/-- Failure of double-to-single restriction in `Matrix (Fin 2) (Fin 2) ℝ`:
$({}_p\downharpoonleft b)\downharpoonright_q \ne b\downharpoonright_q$ on `remAbP`, `remAbB`,
`remAbQ`. -/
theorem matrix_remAb_rightRestrict_leftRestrict_ne :
    let p : @SmallAlgCat.Obj (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat :=
      ⟨remAbP, realMatrix_mem_projSet remAb_projections.1.1 remAb_projections.1.2⟩
    let q : @SmallAlgCat.Obj (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat :=
      ⟨remAbQ, realMatrix_mem_projSet remAb_projections.2.1.1 remAb_projections.2.1.2⟩
    have hp : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE p
        (@SmallAlgCat.domObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat remAbB) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.domObj_val, catOfDRC_dom,
        starRegToDRC_matrix_d_eq_matD, matD_remAb_b]
      exact remAb_projections.2.2.2.1.symm
    have hq_lr : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE q
        (@SmallAlgCat.ranObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat
          (@leftRestrict (Matrix (Fin 2) (Fin 2) ℝ)
            (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
              (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toLeftOrderedCat p remAbB
            (starReg_leql_dom_of_le hp))) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.ranObj_val, catOfDRC_ran,
        catOfDRC_leftRestrict, starRegToDRC_matrix_r_eq_matR, remAb_p_mul_b, matR_remAb_a]
      exact remAb_projections.2.1.1.symm
    have hq_b : @LE.le _ (@instPartialOrderObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ)))).toLE q
        (@SmallAlgCat.ranObj (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toSmallAlgCat remAbB) := by
      let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
      rw [catOfDRC_obj_le_iff_mul_left, SmallAlgCat.ranObj_val, catOfDRC_ran,
        starRegToDRC_matrix_r_eq_matR, matR_remAb_b]
      exact remAb_projections.2.2.2.2.symm
    @rightRestrict (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toRightOrderedCat
        (@leftRestrict (Matrix (Fin 2) (Fin 2) ℝ)
          (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
            (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toLeftOrderedCat p remAbB
          (starReg_leql_dom_of_le hp)) q (starReg_leqr_ran_of_le hq_lr) ≠
      @rightRestrict (Matrix (Fin 2) (Fin 2) ℝ)
        (@catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
          (starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ))).toRightOrderedCat remAbB q
        (starReg_leqr_ran_of_le hq_b) := by
  let _ := starRegToDRC (Matrix (Fin 2) (Fin 2) ℝ); let _ := catOfDRC (Matrix (Fin 2) (Fin 2) ℝ)
  intro p q hp hq_lr hq_b h
  rw [catOfDRC_rightRestrict, catOfDRC_leftRestrict, catOfDRC_rightRestrict] at h
  change (remAbP * remAbB) * remAbQ = remAbB * remAbQ at h
  have h1 : (remAbP * remAbB) * remAbQ = remAbA := by
    rw [remAb_p_mul_b, ← matR_remAb_a, ← starRegToDRC_matrix_r_eq_matR]
    exact DRCSemigroup.mul_r remAbA
  rw [h1] at h
  exact remAb_b_mul_q_ne h.symm

section MatrixLinkedBridges

variable {n : Type u} {R : Type v}
  [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [Fintype n]

private lemma matrix_projE_eq_matE
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projE (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matE p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projE_def, drcProjAlg_de, matrix_drcDelta_eq_projDeltaMat, drcWeakProjCat_deMap_val,
    starRegToDRC_matrix_d_eq_matD, matE_def]
private lemma matrix_projE1_eq_matE1
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projE1 (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matE1 p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projE1_def, drcProjAlg_de, matrix_drcDelta_eq_projDeltaMat, drcWeakProjCat_deMap_val,
    starRegToDRC_matrix_d_eq_matD, drcProjAlg_th, matrix_drcTheta_eq_projThetaMat,
    SmallAlgCat.domObj_val, catOfDRC_dom, starRegToDRC_matrix_d_eq_matD, matE1_def]
private lemma matrix_projE2_eq_matE2
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projE2 (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matE2 p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projE2_def, drcProjAlg_th, matrix_drcTheta_eq_projThetaMat, drcWeakProjCat_deMap_val,
    starRegToDRC_matrix_d_eq_matD, matE2_def]
private lemma matrix_projFFinal_eq_matF
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projFFinal (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matF p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projFFinal_def, drcProjAlg_th, matrix_drcTheta_eq_projThetaMat, drcWeakProjCat_thMap_val,
    starRegToDRC_matrix_r_eq_matR, matF_def]
private lemma matrix_projF1_eq_matF1
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projF1 (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matF1 p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projF1_def, drcProjAlg_de, matrix_drcDelta_eq_projDeltaMat, drcWeakProjCat_thMap_val,
    starRegToDRC_matrix_r_eq_matR, matF1_def]
private lemma matrix_projF2_eq_matF2
    (p : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) (b : Matrix n n R)
    (s : @Proj (Matrix n n R) (starRegToDRC (Matrix n n R))) :
    (@projF2 (Matrix n n R) (@drcWeakProjCat (Matrix n n R) (starRegToDRC (Matrix n n R)))
      p b s).1 = matF2 p.1 b s.1 := by
  let _ := starRegToDRC (Matrix n n R); let _ := drcWeakProjCat (Matrix n n R)
  rw [projF2_def, drcProjAlg_th, matrix_drcTheta_eq_projThetaMat, drcWeakProjCat_thMap_val,
    starRegToDRC_matrix_r_eq_matR, drcProjAlg_de, matrix_drcDelta_eq_projDeltaMat,
    SmallAlgCat.ranObj_val, catOfDRC_ran, starRegToDRC_matrix_r_eq_matR, matF2_def]

end MatrixLinkedBridges

/-- Projection `bpsP` bundled in `Proj (Matrix (Fin 3) (Fin 3) ℝ)`. -/
noncomputable def bpsProjP :
    @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
  ⟨bpsP, realMatrix_mem_projSet bps_projections.1.1 bps_projections.1.2⟩

/-- Projection `bpsS` bundled in `Proj (Matrix (Fin 3) (Fin 3) ℝ)`. -/
noncomputable def bpsProjS :
    @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
  ⟨bpsS, realMatrix_mem_projSet bps_projections.2.1 bps_projections.2.2⟩

@[simp] private lemma bpsProjP_val : bpsProjP.1 = bpsP := rfl
@[simp] private lemma bpsProjS_val : bpsProjS.1 = bpsS := rfl

/-- Associated projection `projE bpsProjP bpsB bpsProjS` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def bpsLinkedE :
    @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
  @projE (Matrix (Fin 3) (Fin 3) ℝ)
    (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
    bpsProjP bpsB bpsProjS

/-- Associated projection `projFFinal bpsProjP bpsB bpsProjS` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
noncomputable def bpsLinkedF :
    @Proj (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)) :=
  @projFFinal (Matrix (Fin 3) (Fin 3) ℝ)
    (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
    bpsProjP bpsB bpsProjS

/-- Exact evaluation `bpsLinkedE.1 = bpsE` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_bps_e_eq : bpsLinkedE.1 = bpsE :=
  (matrix_projE_eq_matE bpsProjP bpsB bpsProjS).trans bps_e_eq

/-- Exact evaluation `bpsLinkedF.1 = bpsS` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_bps_f_eq : bpsLinkedF.1 = bpsS :=
  (matrix_projFFinal_eq_matF bpsProjP bpsB bpsProjS).trans bps_f_eq

/-- Exact evaluation of `projE1`, `projE2`, `projF1`, `projF2` at `(bpsProjP, bpsB, bpsProjS)`
in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_bps_ei_fi_eq :
    (@projE1 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS).1 = bpsS ∧
      (@projE2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS).1 = bpsS ∧
      (@projF1 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS).1 = bpsS ∧
      (@projF2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS).1 = bpsS := by
  simp only [matrix_projE1_eq_matE1, matrix_projE2_eq_matE2, matrix_projF1_eq_matF1,
    matrix_projF2_eq_matF2, bpsProjP_val, bpsProjS_val]
  exact bps_ei_fi_eq

/-- Invariance of `projE2` and `projF2` on `(bpsLinkedE, bpsLinkedF)` in `Matrix (Fin 3) (Fin 3) ℝ`.
-/
theorem matrix_bps_ebf_e2_f2_eq :
    @projE2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsLinkedE bpsB bpsLinkedF =
      @projE2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS ∧
    @projF2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsLinkedE bpsB bpsLinkedF =
      @projF2 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsProjP bpsB bpsProjS := by
  let _ := starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)
  have h2 := bps_ebf_e2_f2_eq; rw [bps_f_eq] at h2
  refine ⟨Proj.ext ?_, Proj.ext ?_⟩
  · rw [matrix_projE2_eq_matE2, matrix_projE2_eq_matE2, matrix_bps_e_eq, matrix_bps_f_eq,
      bpsProjP_val, bpsProjS_val]
    exact h2.1
  · rw [matrix_projF2_eq_matF2, matrix_projF2_eq_matF2, matrix_bps_e_eq, matrix_bps_f_eq,
      bpsProjP_val, bpsProjS_val]
    exact h2.2

/-- Non-invariance of `projE1` on `(bpsLinkedE, bpsLinkedF)` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_bps_ebf_e1_ne :
    (@projE1 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsLinkedE bpsB bpsLinkedF).1 = bpsE1 ∧
      @projE1 (Matrix (Fin 3) (Fin 3) ℝ)
          (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
          bpsLinkedE bpsB bpsLinkedF ≠
        @projE1 (Matrix (Fin 3) (Fin 3) ℝ)
          (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
          bpsProjP bpsB bpsProjS := by
  have he1 := bps_ebf_e1_ne; rw [bps_f_eq] at he1
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [matrix_projE1_eq_matE1, matrix_bps_e_eq, matrix_bps_f_eq]; exact he1.1
  · have hv := congrArg Subtype.val h
    rw [matrix_projE1_eq_matE1, matrix_projE1_eq_matE1, matrix_bps_e_eq, matrix_bps_f_eq,
      bpsProjP_val, bpsProjS_val] at hv
    exact he1.2 hv

/-- Non-invariance of `projF1` on `(bpsLinkedE, bpsLinkedF)` in `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix_bps_ebf_f1_ne :
    (@projF1 (Matrix (Fin 3) (Fin 3) ℝ)
        (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
        bpsLinkedE bpsB bpsLinkedF).1 = bpsF1 ∧
      @projF1 (Matrix (Fin 3) (Fin 3) ℝ)
          (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
          bpsLinkedE bpsB bpsLinkedF ≠
        @projF1 (Matrix (Fin 3) (Fin 3) ℝ)
          (@drcWeakProjCat (Matrix (Fin 3) (Fin 3) ℝ) (starRegToDRC (Matrix (Fin 3) (Fin 3) ℝ)))
          bpsProjP bpsB bpsProjS := by
  have hf1 := bps_ebf_f1_ne; rw [bps_f_eq] at hf1
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [matrix_projF1_eq_matF1, matrix_bps_e_eq, matrix_bps_f_eq]; exact hf1.1
  · have hv := congrArg Subtype.val h
    rw [matrix_projF1_eq_matF1, matrix_projF1_eq_matF1, matrix_bps_e_eq, matrix_bps_f_eq,
      bpsProjP_val, bpsProjS_val] at hv
    exact hf1.2 hv

end LinkedPairs

end Papers.arxiv_2411_06633
