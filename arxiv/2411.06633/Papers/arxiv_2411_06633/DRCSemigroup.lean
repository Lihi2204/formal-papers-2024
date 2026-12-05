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

public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2411_06633.BiorderedCategory

/-!
# DRC-Semigroups

Formalization of DRC-semigroups, their opposite duality, the category `DRCCat`, projections and
their natural partial order `projLE`, projection-algebra maps `drcTheta` / `drcDelta` satisfying
`(PS1)`–`(PS2)`, the biordered category `catOfDRC S`, the functor `cFunctor : DRCCat ⥤ BCCat`,
and the concrete non-Ehresmann rectangular band witness `RectBandTwo`.

## Main declarations

- **Axioms and duality**: `DRCSemigroup`, `DRCSemigroup.ext`,
  `DRCSemigroup.ext_of_semigroup`, `DRCSemigroup.d_d`,
  `DRCSemigroup.r_r`, `DRCSemigroup.r_d'`, `DRCSemigroup.d_r'`,
  `DRCSemigroup.instMulOpposite`.
- **Morphisms and category `DRCCat`**: `DRCHom`, `DRCEquiv`,
  `DRCCat`, `DRCCat.of`, `DRCCat.Hom`,
  `DRCCat.isoMk`.
- **Projections and partial order**: `projSet`, `Proj`,
  `projSet_eq_range_d`, `projSet_eq_range_r`,
  `mem_projSet_iff`, `d_mul_eq_d_left`, `d_mul_eq_d_right`,
  `r_mul_eq_r_left`, `r_mul_eq_r_right`, `DRCSemigroup.ofDRC3'`,
  `drc3_iff_drc3'`, `d_proj_mul`,
  `r_mul_proj`, `projLE`, `projLE_tfae`,
  `projLE_iff_mul_left`, `projLE_iff_mul_right`,
  `projLE_iff_mul_both`, `projPartialOrder`, `d_le_of_mul_eq`,
  `r_le_of_mul_eq`, `IsDRSemigroup`, `IsDRSemigroup.unique_ops`,
  `DRCSemigroup.ofDRSemigroup`, `projSet_ofDRSemigroup`,
  `isDRSemigroup_projSet`, `drcSemigroup_iff_isDRSemigroup`.
- **Projection operations `(PS1)`–`(PS2)`**: `drcTheta`, `drcDelta`,
  `drcTheta_self`, `drcTheta_drcTheta_self`,
  `drcTheta_drcTheta_drcTheta`, `drcTheta_comp_drcTheta_drcTheta`,
  `drcDelta_drcTheta`, `drcDelta_comp_drcTheta`,
  `drcTheta_drcTheta_drcDelta`, `drcTheta_comp_drcTheta_drcDelta`,
  `drcDelta_self`, `drcDelta_drcDelta_self`,
  `drcDelta_drcDelta_drcDelta`, `drcDelta_comp_drcDelta_drcDelta`,
  `drcTheta_drcDelta`, `drcTheta_comp_drcDelta`,
  `drcDelta_drcDelta_drcTheta`, `drcDelta_comp_drcDelta_drcTheta`.
- **Biordered category and functor**: `d_mul_of_r_eq_d`, `r_mul_of_r_eq_d`,
  `smallAlgCat`, `catOfDRC`, `catOfDRC_dom`,
  `catOfDRC_ran`, `catOfDRC_comp`, `catOfDRC_obj_le_iff`,
  `catOfDRC_leql_iff`, `catOfDRC_leqr_iff`,
  `catOfDRC_leftRestrict`, `catOfDRC_rightRestrict`, `cHom`,
  `cFunctor`.
- **Witness**: `RectBandTwo`, `RectBandTwo.exists_proj_not_commute`.

## Source correspondence

- `DRC.tex`, Section 3 (`\label{sect:DRC}`, lines 730–981):
  - `\label{defn:DRC}` (lines 741–760): `DRCSemigroup`, `DRCHom`, `DRCEquiv`, `DRCCat`
  - Opposite duality (line 764): `DRCSemigroup.instMulOpposite`
  - `(DRC5)` (lines 774–783): `d_d`, `r_r`, `r_d'`, `d_r'`
  - Projections (lines 795–807): `projSet`, `Proj`, `projSet_eq_range_d`, `projSet_eq_range_r`,
    `mem_projSet_iff`
  - `(DRC3')` and `\label{lem:Dpa}` (lines 809–824): `d_mul_eq_d_left`, `d_mul_eq_d_right`,
    `r_mul_eq_r_left`, `r_mul_eq_r_right`, `DRCSemigroup.ofDRC3'`, `drc3_iff_drc3'`,
    `d_proj_mul`, `r_mul_proj`
  - `\eqref{eq:leqPS}`, Corollary 3.6, and Remark 3.7 (lines 827–845): `projLE`, `projLE_tfae`,
    `projLE_iff_mul_both`, `projLE_iff_mul_left`, `projLE_iff_mul_right`, `projPartialOrder`,
    `d_le_of_mul_eq`, `r_le_of_mul_eq`, `IsDRSemigroup`, `DRCSemigroup.ofDRSemigroup`,
    `drcSemigroup_iff_isDRSemigroup`
  - `\label{lem:PS}`, `\label{PS1}`–`\label{PS2}` (lines 849–889): `drcTheta`, `drcDelta` and
    their `(PS1)`–`(PS2)` identities
  - `\label{lem:Dab}` (lines 904–910): `d_mul_of_r_eq_d`, `r_mul_of_r_eq_d`
  - `\label{defn:CS}`, `\label{prop:CS}` (lines 915–947): `smallAlgCat`, `catOfDRC` and API
  - `\label{prop:Cfunc}` (lines 953–980): `cHom`, `cFunctor`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_06633

open CategoryTheory

universe u v w

/-! ### 1. DRC-semigroups, `(DRC5)`, and opposite duality -/

/-- A DRC-semigroup: a semigroup `S` equipped with unary domain/range operations `d` and `r`
satisfying axioms (DRC1)–(DRC4). -/
class DRCSemigroup (S : Type u) extends Semigroup S where
  /-- Unary domain projection operation. -/ d : S → S
  /-- Unary range projection operation. -/ r : S → S
  /-- Left domain identity law `d a * a = a`. -/ d_mul : ∀ a : S, d a * a = a
  /-- Right range identity law `a * r a = a`. -/ mul_r : ∀ a : S, a * r a = a
  /-- Left congruence law `d (a * b) = d (a * d b)`. -/
  d_mul_eq : ∀ a b : S, d (a * b) = d (a * d b)
  /-- Right congruence law `r (a * b) = r (r a * b)`. -/
  r_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)
  /-- Sandwich law for `d`. -/
  d_mul_sandwich : ∀ a b : S, d (a * b) = d a * d (a * b) * d a
  /-- Sandwich law for `r`. -/
  r_mul_sandwich : ∀ a b : S, r (a * b) = r b * r (a * b) * r b
  /-- Compatibility `r (d a) = d a`. -/ r_d : ∀ a : S, r (d a) = d a
  /-- Compatibility `d (r a) = r a`. -/ d_r : ∀ a : S, d (r a) = r a

namespace DRCSemigroup

private lemma semigroup_ext {S : Type u} {sg₁ sg₂ : Semigroup S}
    (h : ∀ a b : S, sg₁.mul a b = sg₂.mul a b) : sg₁ = sg₂ := by
  cases sg₁; cases sg₂; rename_i m₁ _ m₂ _; cases m₁; cases m₂
  congr; funext a b; exact h a b

/-- Extensionality for `DRCSemigroup` structures on the same carrier `S`. -/
@[ext] theorem ext {S : Type u} {s₁ s₂ : DRCSemigroup S}
    (hmul : ∀ a b : S, s₁.mul a b = s₂.mul a b)
    (hd : ∀ a : S, s₁.d a = s₂.d a) (hr : ∀ a : S, s₁.r a = s₂.r a) : s₁ = s₂ := by
  have hsg : s₁.toSemigroup = s₂.toSemigroup := semigroup_ext hmul
  have hd' : s₁.d = s₂.d := funext hd
  have hr' : s₁.r = s₂.r := funext hr
  cases s₁; cases s₂; dsimp only at hsg hd' hr'; subst hsg hd' hr'; rfl

/-- Extensionality for `DRCSemigroup` structures sharing a given `Semigroup` instance. -/
theorem ext_of_semigroup {S : Type u} [sg : Semigroup S] {s₁ s₂ : DRCSemigroup S}
    (hd : ∀ a : S, s₁.d a = s₂.d a) (hr : ∀ a : S, s₁.r a = s₂.r a)
    (h₁ : s₁.toSemigroup = sg := by rfl) (h₂ : s₂.toSemigroup = sg := by rfl) :
    s₁ = s₂ :=
  ext (fun a b ↦ congrArg (fun (x : Semigroup S) ↦ x.mul a b) (h₁.trans h₂.symm)) hd hr

section Laws
variable {S : Type u} [DRCSemigroup S]
/-- Idempotence of `d` (DRC5). -/
@[simp, grind =] theorem d_d (a : S) : d (d a) = d a := by rw [← r_d a, d_r, r_d]
/-- Idempotence of `r` (DRC5). -/
@[simp, grind =] theorem r_r (a : S) : r (r a) = r a := by rw [← d_r a, r_d, d_r]
/-- Simp normal form for `r (d a)` (DRC4). -/
@[simp, grind =] theorem r_d' (a : S) : r (d a) = d a := r_d a
/-- Simp normal form for `d (r a)` (DRC4). -/
@[simp, grind =] theorem d_r' (a : S) : d (r a) = r a := d_r a
end Laws

/-- Opposite DRC-semigroup structure on `Sᵐᵒᵖ` obtained by reversing multiplication and swapping
`d` and `r`. -/
instance instMulOpposite {S : Type u} [DRCSemigroup S] : DRCSemigroup Sᵐᵒᵖ where
  d x := MulOpposite.op (r x.unop)
  r x := MulOpposite.op (d x.unop)
  d_mul x := MulOpposite.unop_injective (mul_r x.unop)
  mul_r x := MulOpposite.unop_injective (d_mul x.unop)
  d_mul_eq x y := MulOpposite.unop_injective (r_mul_eq y.unop x.unop)
  r_mul_eq x y := MulOpposite.unop_injective (d_mul_eq y.unop x.unop)
  d_mul_sandwich x y :=
    MulOpposite.unop_injective (by simpa [mul_assoc] using r_mul_sandwich y.unop x.unop)
  r_mul_sandwich x y :=
    MulOpposite.unop_injective (by simpa [mul_assoc] using d_mul_sandwich y.unop x.unop)
  r_d x := MulOpposite.unop_injective (d_r x.unop)
  d_r x := MulOpposite.unop_injective (r_d x.unop)

@[simp, grind =] theorem d_op {S : Type u} [DRCSemigroup S] (a : S) :
    d (MulOpposite.op a) = MulOpposite.op (r a) := rfl
@[simp, grind =] theorem r_op {S : Type u} [DRCSemigroup S] (a : S) :
    r (MulOpposite.op a) = MulOpposite.op (d a) := rfl

end DRCSemigroup

/-! ### 2. DRC-morphisms, equivalences, and the category `DRCCat` -/

/-- A morphism of DRC-semigroups preserving multiplication, `d`, and `r`. -/
structure DRCHom (S : Type u) (T : Type v) [DRCSemigroup S] [DRCSemigroup T] where
  /-- Underlying function on elements. -/ toFun : S → T
  /-- Preservation of multiplication. -/
  map_mul : ∀ a b : S, toFun (a * b) = toFun a * toFun b
  /-- Preservation of `d`. -/
  map_d : ∀ a : S, toFun (DRCSemigroup.d a) = DRCSemigroup.d (toFun a)
  /-- Preservation of `r`. -/
  map_r : ∀ a : S, toFun (DRCSemigroup.r a) = DRCSemigroup.r (toFun a)

namespace DRCHom
/-- Identity DRC-morphism on `S`. -/
def id (S : Type u) [DRCSemigroup S] : DRCHom S S where
  toFun a := a; map_mul _ _ := rfl; map_d _ := rfl; map_r _ := rfl

section HomAPI
variable {S : Type u} {T : Type v} {U : Type w}
  [DRCSemigroup S] [DRCSemigroup T] [DRCSemigroup U]
/-- `FunLike` instance for `DRCHom`. -/
instance instFunLike : FunLike (DRCHom S T) S T where
  coe := DRCHom.toFun
  coe_injective f g h := by cases f; cases g; congr
@[ext] lemma ext {f g : DRCHom S T} (h : ∀ a : S, f a = g a) : f = g := DFunLike.ext f g h
@[simp] lemma toFun_eq_coe (f : DRCHom S T) : f.toFun = f := rfl
@[simp, grind =] lemma map_mul' (f : DRCHom S T) (a b : S) :
    f (a * b) = f a * f b := f.map_mul a b
@[simp, grind =] lemma map_d' (f : DRCHom S T) (a : S) :
    f (DRCSemigroup.d a) = DRCSemigroup.d (f a) := f.map_d a
@[simp, grind =] lemma map_r' (f : DRCHom S T) (a : S) :
    f (DRCSemigroup.r a) = DRCSemigroup.r (f a) := f.map_r a
/-- Composition of DRC-morphisms `g ∘ f`. -/
def comp (g : DRCHom T U) (f : DRCHom S T) : DRCHom S U where
  toFun a := g (f a)
  map_mul a b := by rw [f.map_mul', g.map_mul']
  map_d a := by rw [f.map_d', g.map_d']
  map_r a := by rw [f.map_r', g.map_r']
@[simp, grind =] lemma id_apply (a : S) : id S a = a := rfl
@[simp, grind =] lemma comp_apply (g : DRCHom T U) (f : DRCHom S T) (a : S) :
    comp g f a = g (f a) := rfl
@[simp] lemma id_comp (f : DRCHom S T) : comp (id T) f = f := rfl
@[simp] lemma comp_id (f : DRCHom S T) : comp f (id S) = f := rfl
@[simp] lemma comp_assoc {V : Type*} [DRCSemigroup V] (h : DRCHom U V)
    (g : DRCHom T U) (f : DRCHom S T) : comp h (comp g f) = comp (comp h g) f := rfl
end HomAPI
end DRCHom

/-- An isomorphism of DRC-semigroups. -/
structure DRCEquiv (S : Type u) (T : Type v) [DRCSemigroup S] [DRCSemigroup T]
    extends S ≃ T where
  /-- Preservation of multiplication. -/
  map_mul' : ∀ a b : S, toEquiv (a * b) = toEquiv a * toEquiv b
  /-- Preservation of `d`. -/
  map_d' : ∀ a : S, toEquiv (DRCSemigroup.d a) = DRCSemigroup.d (toEquiv a)
  /-- Preservation of `r`. -/
  map_r' : ∀ a : S, toEquiv (DRCSemigroup.r a) = DRCSemigroup.r (toEquiv a)

namespace DRCEquiv
variable {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
/-- `EquivLike` instance for `DRCEquiv`. -/
instance instEquivLike : EquivLike (DRCEquiv S T) S T where
  coe e := e.toEquiv; inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv; right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁
@[ext] lemma ext {e₁ e₂ : DRCEquiv S T} (h : ∀ a : S, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h
/-- Underlying DRC-morphism of a `DRCEquiv`. -/
def toDRCHom (e : DRCEquiv S T) : DRCHom S T where
  toFun := e; map_mul := e.map_mul'; map_d := e.map_d'; map_r := e.map_r'
@[simp, grind =] lemma toDRCHom_apply (e : DRCEquiv S T) (a : S) : e.toDRCHom a = e a := rfl
/-- The inverse of a DRC-semigroup isomorphism. -/
def invEquiv (e : DRCEquiv S T) : DRCEquiv T S where
  toEquiv := e.toEquiv.symm
  map_mul' y₁ y₂ := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_mul', e.toEquiv.apply_symm_apply,
      e.toEquiv.apply_symm_apply])
  map_d' y := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_d', e.toEquiv.apply_symm_apply])
  map_r' y := e.toEquiv.injective (by
    rw [e.toEquiv.apply_symm_apply, e.map_r', e.toEquiv.apply_symm_apply])
@[simp, grind =] lemma apply_invEquiv_apply (e : DRCEquiv S T) (b : T) :
    e (e.invEquiv b) = b := e.toEquiv.apply_symm_apply b
@[simp, grind =] lemma invEquiv_apply_apply (e : DRCEquiv S T) (a : S) :
    e.invEquiv (e a) = a := e.toEquiv.symm_apply_apply a
end DRCEquiv

/-- The large concrete category `DRCCat` of DRC-semigroups and DRC-morphisms. -/
structure DRCCat : Type (u + 1) where
  /-- Underlying DRC-semigroup carrier type. -/ carrier : Type u
  /-- DRC-semigroup structure on `carrier`. -/ [str : DRCSemigroup carrier]
attribute [instance] DRCCat.str

namespace DRCCat
/-- Coercion from `DRCCat` to `Type u`. -/
instance instCoeSort : CoeSort DRCCat.{u} (Type u) := ⟨DRCCat.carrier⟩
attribute [coe] DRCCat.carrier
/-- Bundle a type equipped with a `DRCSemigroup` instance into an object of `DRCCat`. -/
abbrev of (S : Type u) [DRCSemigroup S] : DRCCat.{u} := ⟨S⟩
@[simp] lemma coe_of (S : Type u) [DRCSemigroup S] : (of S : Type u) = S := rfl
/-- Morphisms in `DRCCat.{u}` wrapping `DRCHom`. -/
@[ext] structure Hom (S T : DRCCat.{u}) : Type u where
  /-- Underlying DRC-morphism. -/ hom' : DRCHom S T
/-- `Category` instance on `DRCCat`. -/
instance instCategory : Category DRCCat.{u} where
  Hom S T := Hom S T; id S := ⟨DRCHom.id S⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
/-- `ConcreteCategory` instance on `DRCCat`. -/
instance instConcreteCategory : ConcreteCategory DRCCat.{u} (DRCHom · ·) where
  hom := Hom.hom'; ofHom := Hom.mk
/-- Extract the underlying `DRCHom` from a morphism in `DRCCat`. -/
abbrev Hom.hom {S T : DRCCat.{u}} (f : Hom S T) : DRCHom S T :=
  ConcreteCategory.hom (C := DRCCat.{u}) f
/-- Bundle a `DRCHom` as a morphism in `DRCCat`. -/
abbrev ofHom {S T : Type u} [DRCSemigroup S] [DRCSemigroup T] (f : DRCHom S T) :
    of S ⟶ of T := ConcreteCategory.ofHom (C := DRCCat.{u}) f
@[ext] lemma ext {S T : DRCCat.{u}} {f g : S ⟶ T} (w : ∀ a : S, f a = g a) : f = g :=
  ConcreteCategory.hom_ext _ _ w
@[ext] lemma hom_ext {S T : DRCCat.{u}} {f g : S ⟶ T} (hf : f.hom = g.hom) : f = g := Hom.ext hf
@[simp, grind =] lemma hom_id {S : DRCCat.{u}} : (𝟙 S : S ⟶ S).hom = DRCHom.id S := rfl
@[simp, grind =] lemma hom_comp {S T U : DRCCat.{u}} (f : S ⟶ T) (g : T ⟶ U) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
@[simp, grind =] lemma hom_ofHom {S T : Type u} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) : (ofHom f).hom = f := rfl
@[simp, grind =] lemma ofHom_hom {S T : DRCCat.{u}} (f : S ⟶ T) : ofHom f.hom = f := rfl
/-- Construct an isomorphism in `DRCCat.{u}` from a `DRCEquiv`. -/
def isoMk {S T : DRCCat.{u}} (e : DRCEquiv S T) : S ≅ T where
  hom := ⟨e.toDRCHom⟩; inv := ⟨e.invEquiv.toDRCHom⟩
  hom_inv_id := ext fun a ↦ e.invEquiv_apply_apply a
  inv_hom_id := ext fun b ↦ e.apply_invEquiv_apply b
@[simp, grind =] lemma isoMk_hom {S T : DRCCat.{u}} (e : DRCEquiv S T) :
    (isoMk e).hom = ⟨e.toDRCHom⟩ := rfl
@[simp, grind =] lemma isoMk_inv {S T : DRCCat.{u}} (e : DRCEquiv S T) :
    (isoMk e).inv = ⟨e.invEquiv.toDRCHom⟩ := rfl
end DRCCat

/-! ### 3. Projections, `(DRC3')`, `lem:Dpa`, and the natural partial order -/

/-- The set of projections of a DRC-semigroup `S`. -/
def projSet (S : Type u) [DRCSemigroup S] : Set S := {p : S | DRCSemigroup.d p = p}
/-- Definitional unfolding of `projSet`. -/
lemma projSet_def (S : Type u) [DRCSemigroup S] :
    projSet S = {p : S | DRCSemigroup.d p = p} := rfl
/-- The subtype of projections of a DRC-semigroup `S`. -/
abbrev Proj (S : Type u) [DRCSemigroup S] : Type u := {p : S // DRCSemigroup.d p = p}
/-- Definitional unfolding of `Proj`. -/
lemma proj_def (S : Type u) [DRCSemigroup S] :
    Proj S = {p : S // DRCSemigroup.d p = p} := rfl
/-- `projSet S` equals the range of `DRCSemigroup.d`. -/
theorem projSet_eq_range_d (S : Type u) [DRCSemigroup S] :
    projSet S = Set.range (DRCSemigroup.d : S → S) := by
  ext p; exact ⟨fun hp ↦ ⟨p, hp⟩, fun ⟨a, ha⟩ ↦ ha ▸ DRCSemigroup.d_d a⟩
/-- `projSet S` equals the range of `DRCSemigroup.r`. -/
theorem projSet_eq_range_r (S : Type u) [DRCSemigroup S] :
    projSet S = Set.range (DRCSemigroup.r : S → S) := by
  ext p
  exact ⟨fun hp ↦ ⟨p, by rw [← hp, DRCSemigroup.r_d, hp]⟩, fun ⟨a, ha⟩ ↦ ha ▸ DRCSemigroup.d_r a⟩

section Projections
variable {S : Type u} [DRCSemigroup S]
/-- Characterization of projections as idempotent fixed points of `d` and `r`. -/
theorem mem_projSet_iff {p : S} :
    p ∈ projSet S ↔ p * p = p ∧ DRCSemigroup.d p = p ∧ DRCSemigroup.r p = p :=
  ⟨fun hp ↦ ⟨by calc p * p = DRCSemigroup.d p * p := by rw [hp]
      _ = p := DRCSemigroup.d_mul p, hp, by rw [← hp, DRCSemigroup.r_d, hp]⟩, fun h ↦ h.2.1⟩
lemma mem_projSet_iff_d_eq {p : S} : p ∈ projSet S ↔ DRCSemigroup.d p = p := Iff.rfl
lemma mem_projSet_iff_r_eq {p : S} : p ∈ projSet S ↔ DRCSemigroup.r p = p :=
  ⟨fun hp ↦ (mem_projSet_iff.mp hp).2.2,
   fun hp ↦ by rw [mem_projSet_iff_d_eq, ← hp, DRCSemigroup.d_r]⟩
@[simp, grind .] lemma d_mem_projSet (a : S) : DRCSemigroup.d a ∈ projSet S := DRCSemigroup.d_d a
@[simp, grind .] lemma r_mem_projSet (a : S) : DRCSemigroup.r a ∈ projSet S := DRCSemigroup.d_r a

/-- Coercion from `Proj S` to `S`. -/
instance instCoeProj : Coe (Proj S) S := ⟨Subtype.val⟩
@[ext] lemma Proj.ext {p q : Proj S} (h : p.1 = q.1) : p = q := Subtype.ext h
@[simp, grind =] lemma Proj.d_eq (p : Proj S) : DRCSemigroup.d p.1 = p.1 := p.2
@[simp, grind =] lemma Proj.r_eq (p : Proj S) : DRCSemigroup.r p.1 = p.1 :=
  (mem_projSet_iff.mp p.2).2.2
@[simp, grind =] lemma Proj.mul_self (p : Proj S) : p.1 * p.1 = p.1 :=
  (mem_projSet_iff.mp p.2).1

/-- Left absorption form of (DRC3') for `d`. -/
theorem d_mul_eq_d_left (a b : S) :
    DRCSemigroup.d (a * b) = DRCSemigroup.d a * DRCSemigroup.d (a * b) := by
  have hd := (mem_projSet_iff.mp (d_mem_projSet a)).1
  calc DRCSemigroup.d (a * b)
      = DRCSemigroup.d a * DRCSemigroup.d (a * b) * DRCSemigroup.d a :=
        DRCSemigroup.d_mul_sandwich a b
    _ = (DRCSemigroup.d a * DRCSemigroup.d a) * DRCSemigroup.d (a * b) * DRCSemigroup.d a := by
        rw [hd]
    _ = DRCSemigroup.d a * (DRCSemigroup.d a * DRCSemigroup.d (a * b) * DRCSemigroup.d a) := by
        simp only [mul_assoc]
    _ = DRCSemigroup.d a * DRCSemigroup.d (a * b) := by rw [← DRCSemigroup.d_mul_sandwich]

/-- Right absorption form of (DRC3') for `d`. -/
theorem d_mul_eq_d_right (a b : S) :
    DRCSemigroup.d (a * b) = DRCSemigroup.d (a * b) * DRCSemigroup.d a := by
  have hd := (mem_projSet_iff.mp (d_mem_projSet a)).1
  calc DRCSemigroup.d (a * b)
      = DRCSemigroup.d a * DRCSemigroup.d (a * b) * DRCSemigroup.d a :=
        DRCSemigroup.d_mul_sandwich a b
    _ = DRCSemigroup.d a * DRCSemigroup.d (a * b) * (DRCSemigroup.d a * DRCSemigroup.d a) := by
        rw [hd]
    _ = (DRCSemigroup.d a * DRCSemigroup.d (a * b) * DRCSemigroup.d a) * DRCSemigroup.d a := by
        simp only [mul_assoc]
    _ = DRCSemigroup.d (a * b) * DRCSemigroup.d a := by rw [← DRCSemigroup.d_mul_sandwich]

/-- Left absorption form of (DRC3') for `r`. -/
theorem r_mul_eq_r_left (a b : S) :
    DRCSemigroup.r (a * b) = DRCSemigroup.r b * DRCSemigroup.r (a * b) := by
  have hr := (mem_projSet_iff.mp (r_mem_projSet b)).1
  calc DRCSemigroup.r (a * b)
      = DRCSemigroup.r b * DRCSemigroup.r (a * b) * DRCSemigroup.r b :=
        DRCSemigroup.r_mul_sandwich a b
    _ = (DRCSemigroup.r b * DRCSemigroup.r b) * DRCSemigroup.r (a * b) * DRCSemigroup.r b := by
        rw [hr]
    _ = DRCSemigroup.r b * (DRCSemigroup.r b * DRCSemigroup.r (a * b) * DRCSemigroup.r b) := by
        simp only [mul_assoc]
    _ = DRCSemigroup.r b * DRCSemigroup.r (a * b) := by rw [← DRCSemigroup.r_mul_sandwich]

/-- Right absorption form of (DRC3') for `r`. -/
theorem r_mul_eq_r_right (a b : S) :
    DRCSemigroup.r (a * b) = DRCSemigroup.r (a * b) * DRCSemigroup.r b := by
  have hr := (mem_projSet_iff.mp (r_mem_projSet b)).1
  calc DRCSemigroup.r (a * b)
      = DRCSemigroup.r b * DRCSemigroup.r (a * b) * DRCSemigroup.r b :=
        DRCSemigroup.r_mul_sandwich a b
    _ = DRCSemigroup.r b * DRCSemigroup.r (a * b) * (DRCSemigroup.r b * DRCSemigroup.r b) := by
        rw [hr]
    _ = (DRCSemigroup.r b * DRCSemigroup.r (a * b) * DRCSemigroup.r b) * DRCSemigroup.r b := by
        simp only [mul_assoc]
    _ = DRCSemigroup.r (a * b) * DRCSemigroup.r b := by rw [← DRCSemigroup.r_mul_sandwich]

/-- Two-sided absorption of a projection `p` into `d (p * a)`. -/
theorem d_proj_mul {p : S} (hp : p ∈ projSet S) (a : S) :
    DRCSemigroup.d (p * a) = p * DRCSemigroup.d (p * a) ∧
      DRCSemigroup.d (p * a) = DRCSemigroup.d (p * a) * p :=
  ⟨by calc DRCSemigroup.d (p * a) = DRCSemigroup.d p * DRCSemigroup.d (p * a) := d_mul_eq_d_left p a
      _ = p * DRCSemigroup.d (p * a) := by rw [hp],
   by calc DRCSemigroup.d (p * a)
        = DRCSemigroup.d (p * a) * DRCSemigroup.d p := d_mul_eq_d_right p a
      _ = DRCSemigroup.d (p * a) * p := by rw [hp]⟩

/-- Two-sided absorption of a projection `p` into `r (a * p)`. -/
theorem r_mul_proj {p : S} (hp : p ∈ projSet S) (a : S) :
    DRCSemigroup.r (a * p) = p * DRCSemigroup.r (a * p) ∧
      DRCSemigroup.r (a * p) = DRCSemigroup.r (a * p) * p :=
  have hrp : DRCSemigroup.r p = p := mem_projSet_iff_r_eq.mp hp
  ⟨by calc DRCSemigroup.r (a * p) = DRCSemigroup.r p * DRCSemigroup.r (a * p) := r_mul_eq_r_left a p
      _ = p * DRCSemigroup.r (a * p) := by rw [hrp],
   by calc DRCSemigroup.r (a * p)
        = DRCSemigroup.r (a * p) * DRCSemigroup.r p := r_mul_eq_r_right a p
      _ = DRCSemigroup.r (a * p) * p := by rw [hrp]⟩

/-- The natural partial order on projections: `p ∈ projSet S`, `q ∈ projSet S`, and
`p = q * p * q`. -/
def projLE (p q : S) : Prop := p ∈ projSet S ∧ q ∈ projSet S ∧ p = q * p * q
/-- Definitional unfolding of `projLE`. -/
lemma projLE_def (p q : S) :
    projLE p q ↔ p ∈ projSet S ∧ q ∈ projSet S ∧ p = q * p * q := Iff.rfl

/-- Characterization of `projLE` as `p = p * q`. -/
theorem projLE_iff_mul_left {p q : S} (hp : p ∈ projSet S) (hq : q ∈ projSet S) :
    projLE p q ↔ p = p * q := by
  have hqq : q * q = q := (mem_projSet_iff.mp hq).1
  constructor
  · rintro ⟨_, _, hpq⟩
    calc p = q * p * q := hpq
      _ = q * p * (q * q) := by rw [hqq]
      _ = (q * p * q) * q := (mul_assoc _ _ _).symm
      _ = p * q := by rw [← hpq]
  · intro hpq
    have hqp : p = q * p := by
      calc p = DRCSemigroup.r p := (mem_projSet_iff.mp hp).2.2.symm
        _ = DRCSemigroup.r (p * q) := by rw [← hpq]
        _ = q * DRCSemigroup.r (p * q) := (r_mul_proj hq p).1
        _ = q * DRCSemigroup.r p := by rw [← hpq]
        _ = q * p := by rw [(mem_projSet_iff.mp hp).2.2]
    exact ⟨hp, hq, by calc p = p * q := hpq
      _ = (q * p) * q := by rw [← hqp]⟩

/-- Characterization of `projLE` as `p = q * p`. -/
theorem projLE_iff_mul_right {p q : S} (hp : p ∈ projSet S) (hq : q ∈ projSet S) :
    projLE p q ↔ p = q * p := by
  have hqq : q * q = q := (mem_projSet_iff.mp hq).1
  constructor
  · rintro ⟨_, _, hpq⟩
    calc p = q * p * q := hpq
      _ = (q * q) * p * q := by rw [hqq]
      _ = q * (q * p * q) := by simp only [mul_assoc]
      _ = q * p := by rw [← hpq]
  · intro hqp
    have hpq : p = p * q := by
      calc p = DRCSemigroup.d p := hp.symm
        _ = DRCSemigroup.d (q * p) := by rw [← hqp]
        _ = DRCSemigroup.d (q * p) * q := (d_proj_mul hq p).2
        _ = DRCSemigroup.d p * q := by rw [← hqp]
        _ = p * q := by rw [hp]
    exact ⟨hp, hq, by calc p = p * q := hpq
      _ = (q * p) * q := by rw [← hqp]⟩

/-- Characterization of `projLE` as `p = p * q ∧ p = q * p`. -/
theorem projLE_iff_mul_both {p q : S} (hp : p ∈ projSet S) (hq : q ∈ projSet S) :
    projLE p q ↔ p = p * q ∧ p = q * p :=
  ⟨fun h ↦ ⟨(projLE_iff_mul_left hp hq).mp h, (projLE_iff_mul_right hp hq).mp h⟩,
   fun h ↦ (projLE_iff_mul_left hp hq).mpr h.1⟩

/-- Five-way equivalence for the natural partial order on projections. -/
theorem projLE_tfae {p q : S} (hp : p ∈ projSet S) (hq : q ∈ projSet S) :
    List.TFAE [projLE p q, p = q * p * q, p = p * q ∧ p = q * p, p = p * q, p = q * p] := by
  refine List.tfae_of_forall (b := projLE p q) fun x hx ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ ⟨hp, hq, h⟩, fun h ↦ h.2.2⟩
  · exact (projLE_iff_mul_both hp hq).symm
  · exact (projLE_iff_mul_left hp hq).symm
  · exact (projLE_iff_mul_right hp hq).symm

/-- Reflexivity of `projLE` on projections. -/
lemma projLE_refl {p : S} (hp : p ∈ projSet S) : projLE p p :=
  (projLE_iff_mul_left hp hp).mpr (mem_projSet_iff.mp hp).1.symm
/-- Antisymmetry of `projLE`. -/
lemma projLE_antisymm {p q : S} (hpq : projLE p q) (hqp : projLE q p) : p = q :=
  ((projLE_iff_mul_right hpq.1 hpq.2.1).mp hpq).trans
    ((projLE_iff_mul_left hqp.1 hqp.2.1).mp hqp).symm
/-- Transitivity of `projLE`. -/
lemma projLE_trans {p q r : S} (hpq : projLE p q) (hqr : projLE q r) : projLE p r := by
  have h1 := (projLE_iff_mul_left hpq.1 hpq.2.1).mp hpq
  have h2 := (projLE_iff_mul_left hqr.1 hqr.2.1).mp hqr
  refine (projLE_iff_mul_left hpq.1 hqr.2.1).mpr ?_
  calc p = p * q := h1
    _ = p * (q * r) := by rw [← h2]
    _ = (p * q) * r := (mul_assoc _ _ _).symm
    _ = p * r := by rw [← h1]

/-- Minimality of `d a` among projections `p` satisfying `p * a = a`. -/
theorem d_le_of_mul_eq {a p : S} (hp : p ∈ projSet S) (hpa : p * a = a) :
    projLE (DRCSemigroup.d a) p := by
  refine (projLE_iff_mul_right (d_mem_projSet a) hp).mpr ?_
  calc DRCSemigroup.d a = DRCSemigroup.d (p * a) := by rw [hpa]
    _ = p * DRCSemigroup.d (p * a) := (d_proj_mul hp a).1
    _ = p * DRCSemigroup.d a := by rw [hpa]

/-- Minimality of `r a` among projections `q` satisfying `a * q = a`. -/
theorem r_le_of_mul_eq {a q : S} (hq : q ∈ projSet S) (haq : a * q = a) :
    projLE (DRCSemigroup.r a) q := by
  refine (projLE_iff_mul_left (r_mem_projSet a) hq).mpr ?_
  calc DRCSemigroup.r a = DRCSemigroup.r (a * q) := by rw [haq]
    _ = DRCSemigroup.r (a * q) * q := (r_mul_proj hq a).2
    _ = DRCSemigroup.r a * q := by rw [haq]
end Projections

/-- Natural partial order on `Proj S` induced by `projLE`. -/
@[instance_reducible]
def projPartialOrder (S : Type u) [DRCSemigroup S] : PartialOrder (Proj S) where
  le p q := projLE p.1 q.1
  le_refl p := projLE_refl p.2
  le_trans _ _ _ := projLE_trans
  le_antisymm _ _ hpq hqp := Proj.ext (projLE_antisymm hpq hqp)

/-! #### Equivalence with `(DRC3')` and Stokes' DR-semigroups (Remark 3.7) -/

/-- Construct a `DRCSemigroup S` from axioms `(DRC1)`, `(DRC2)`, `(DRC3')`, and `(DRC4)`
(`DRC.tex` lines 809–813). -/
@[instance_reducible]
def DRCSemigroup.ofDRC3' {S : Type u} [Semigroup S] (d r : S → S)
    (hd_mul : ∀ a : S, d a * a = a)
    (hmul_r : ∀ a : S, a * r a = a)
    (hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b))
    (hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b))
    (hd_left : ∀ a b : S, d (a * b) = d a * d (a * b))
    (hd_right : ∀ a b : S, d (a * b) = d (a * b) * d a)
    (hr_left : ∀ a b : S, r (a * b) = r b * r (a * b))
    (hr_right : ∀ a b : S, r (a * b) = r (a * b) * r b)
    (hr_d : ∀ a : S, r (d a) = d a)
    (hd_r : ∀ a : S, d (r a) = r a) : DRCSemigroup S where
  d := d
  r := r
  d_mul := hd_mul
  mul_r := hmul_r
  d_mul_eq := hd_mul_eq
  r_mul_eq := hr_mul_eq
  d_mul_sandwich a b := by
    calc d (a * b) = d (a * b) * d a := hd_right a b
      _ = (d a * d (a * b)) * d a := by rw [← hd_left a b]
  r_mul_sandwich a b := by
    calc r (a * b) = r (a * b) * r b := hr_right a b
      _ = (r b * r (a * b)) * r b := by rw [← hr_left a b]
  r_d := hr_d
  d_r := hd_r

/-- Domain projection `d` of `DRCSemigroup.ofDRC3'`. -/
lemma DRCSemigroup.ofDRC3'_d {S : Type u} [Semigroup S] {d r : S → S}
    {hd_mul : ∀ a : S, d a * a = a}
    {hmul_r : ∀ a : S, a * r a = a}
    {hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b)}
    {hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)}
    {hd_left : ∀ a b : S, d (a * b) = d a * d (a * b)}
    {hd_right : ∀ a b : S, d (a * b) = d (a * b) * d a}
    {hr_left : ∀ a b : S, r (a * b) = r b * r (a * b)}
    {hr_right : ∀ a b : S, r (a * b) = r (a * b) * r b}
    {hr_d : ∀ a : S, r (d a) = d a}
    {hd_r : ∀ a : S, d (r a) = r a} (a : S) :
    (DRCSemigroup.ofDRC3' d r hd_mul hmul_r hd_mul_eq hr_mul_eq
      hd_left hd_right hr_left hr_right hr_d hd_r).d a = d a := rfl

/-- Range projection `r` of `DRCSemigroup.ofDRC3'`. -/
lemma DRCSemigroup.ofDRC3'_r {S : Type u} [Semigroup S] {d r : S → S}
    {hd_mul : ∀ a : S, d a * a = a}
    {hmul_r : ∀ a : S, a * r a = a}
    {hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b)}
    {hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)}
    {hd_left : ∀ a b : S, d (a * b) = d a * d (a * b)}
    {hd_right : ∀ a b : S, d (a * b) = d (a * b) * d a}
    {hr_left : ∀ a b : S, r (a * b) = r b * r (a * b)}
    {hr_right : ∀ a b : S, r (a * b) = r (a * b) * r b}
    {hr_d : ∀ a : S, r (d a) = d a}
    {hd_r : ∀ a : S, d (r a) = r a} (a : S) :
    (DRCSemigroup.ofDRC3' d r hd_mul hmul_r hd_mul_eq hr_mul_eq
      hd_left hd_right hr_left hr_right hr_d hd_r).r a = r a := rfl

/-- Round-trip identity showing `DRCSemigroup.ofDRC3'` recovers any `DRCSemigroup` instance. -/
@[simp] theorem DRCSemigroup.ofDRC3'_self {S : Type u} [inst : DRCSemigroup S] :
    DRCSemigroup.ofDRC3' DRCSemigroup.d DRCSemigroup.r
      DRCSemigroup.d_mul DRCSemigroup.mul_r
      DRCSemigroup.d_mul_eq DRCSemigroup.r_mul_eq
      d_mul_eq_d_left d_mul_eq_d_right r_mul_eq_r_left r_mul_eq_r_right
      DRCSemigroup.r_d DRCSemigroup.d_r = inst :=
  DRCSemigroup.ext_of_semigroup (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Equivalence of `(DRC3)` with `(DRC3')` in the presence of `(DRC1)` and `(DRC4)`
(`DRC.tex` lines 809–813). -/
theorem drc3_iff_drc3' {S : Type u} [Semigroup S] (d r : S → S)
    (hd_mul : ∀ a : S, d a * a = a) (hmul_r : ∀ a : S, a * r a = a)
    (hr_d : ∀ a : S, r (d a) = d a) (hd_r : ∀ a : S, d (r a) = r a) :
    ((∀ a b : S, d (a * b) = d a * d (a * b) * d a) ∧
        (∀ a b : S, r (a * b) = r b * r (a * b) * r b)) ↔
      ((∀ a b : S, d (a * b) = d a * d (a * b) ∧ d (a * b) = d (a * b) * d a) ∧
        (∀ a b : S, r (a * b) = r b * r (a * b) ∧ r (a * b) = r (a * b) * r b)) := by
  constructor
  · rintro ⟨hd_sand, hr_sand⟩
    have hd2 : ∀ a : S, d a * d a = d a := fun a ↦ by
      have hdd : d (d a) = d a := by rw [← hr_d a, hd_r, hr_d]
      simpa [hdd] using hd_mul (d a)
    have hr2 : ∀ b : S, r b * r b = r b := fun b ↦ by
      have hrr : r (r b) = r b := by rw [← hd_r b, hr_d, hd_r]
      simpa [hrr] using hmul_r (r b)
    refine ⟨fun a b ↦ ⟨?_, ?_⟩, fun a b ↦ ⟨?_, ?_⟩⟩
    · calc d (a * b) = d a * d (a * b) * d a := hd_sand a b
        _ = (d a * d a) * d (a * b) * d a := by rw [hd2 a]
        _ = d a * (d a * d (a * b) * d a) := by simp only [mul_assoc]
        _ = d a * d (a * b) := by rw [← hd_sand a b]
    · calc d (a * b) = d a * d (a * b) * d a := hd_sand a b
        _ = d a * d (a * b) * (d a * d a) := by rw [hd2 a]
        _ = (d a * d (a * b) * d a) * d a := by simp only [mul_assoc]
        _ = d (a * b) * d a := by rw [← hd_sand a b]
    · calc r (a * b) = r b * r (a * b) * r b := hr_sand a b
        _ = (r b * r b) * r (a * b) * r b := by rw [hr2 b]
        _ = r b * (r b * r (a * b) * r b) := by simp only [mul_assoc]
        _ = r b * r (a * b) := by rw [← hr_sand a b]
    · calc r (a * b) = r b * r (a * b) * r b := hr_sand a b
        _ = r b * r (a * b) * (r b * r b) := by rw [hr2 b]
        _ = (r b * r (a * b) * r b) * r b := by simp only [mul_assoc]
        _ = r (a * b) * r b := by rw [← hr_sand a b]
  · rintro ⟨hd', hr'⟩
    exact ⟨fun a b ↦ by rw [← (hd' a b).1, ← (hd' a b).2],
           fun a b ↦ by rw [← (hr' a b).1, ← (hr' a b).2]⟩

/-- Stokes' DR-semigroup specification (Remark 3.7, `DRC.tex` lines 843–845): `P` is a subset of
idempotents of `S` and `d a, r a ∈ P` are the smallest elements of `P` under the natural partial
order on idempotents (`e = f * e * f`, equivalently `e = e * f ∧ e = f * e`) satisfying
`d a * a = a` and `a * r a = a`. -/
def IsDRSemigroup {S : Type u} [Semigroup S] (P : Set S) (d r : S → S) : Prop :=
  (∀ p ∈ P, p * p = p) ∧
  (∀ a : S, d a ∈ P) ∧
  (∀ a : S, r a ∈ P) ∧
  (∀ a : S, d a * a = a) ∧
  (∀ a : S, a * r a = a) ∧
  (∀ a p : S, p ∈ P → p * a = a → d a = p * d a * p) ∧
  (∀ a q : S, q ∈ P → a * q = a → r a = q * r a * q)

/-- Definitional unfolding of `IsDRSemigroup`. -/
lemma isDRSemigroup_def {S : Type u} [Semigroup S] (P : Set S) (d r : S → S) :
    IsDRSemigroup P d r ↔
      (∀ p ∈ P, p * p = p) ∧
      (∀ a : S, d a ∈ P) ∧
      (∀ a : S, r a ∈ P) ∧
      (∀ a : S, d a * a = a) ∧
      (∀ a : S, a * r a = a) ∧
      (∀ a p : S, p ∈ P → p * a = a → d a = p * d a * p) ∧
      (∀ a q : S, q ∈ P → a * q = a → r a = q * r a * q) := Iff.rfl

/-- In a DR-semigroup `(S, P, d, r)`, `d` fixes every distinguished idempotent `p ∈ P`. -/
theorem IsDRSemigroup.d_eq_of_mem {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    (hdr : IsDRSemigroup P d r) {p : S} (hp : p ∈ P) : d p = p := by
  rcases hdr with ⟨hP, _, _, hd_mul, _, hd_min, _⟩
  have h1 : d p = p * d p * p := hd_min p p hp (hP p hp)
  calc d p = p * d p * p := h1
    _ = p * d p * (p * p) := by rw [hP p hp]
    _ = (p * d p * p) * p := (mul_assoc _ _ _).symm
    _ = d p * p := by rw [← h1]
    _ = p := hd_mul p

/-- In a DR-semigroup `(S, P, d, r)`, `r` fixes every distinguished idempotent `p ∈ P`. -/
theorem IsDRSemigroup.r_eq_of_mem {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    (hdr : IsDRSemigroup P d r) {p : S} (hp : p ∈ P) : r p = p := by
  rcases hdr with ⟨hP, _, _, _, hmul_r, _, hr_min⟩
  have h1 : r p = p * r p * p := hr_min p p hp (hP p hp)
  calc r p = p * r p * p := h1
    _ = (p * p) * r p * p := by rw [hP p hp]
    _ = p * (p * r p * p) := by simp only [mul_assoc]
    _ = p * r p := by rw [← h1]
    _ = p := hmul_r p

/-- In a DR-semigroup `(S, P, d, r)`, the image of `d` is `P`. -/
theorem IsDRSemigroup.range_d_eq {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    (hdr : IsDRSemigroup P d r) : Set.range d = P := by
  ext p; constructor
  · rintro ⟨a, rfl⟩; exact hdr.2.1 a
  · intro hp; exact ⟨p, hdr.d_eq_of_mem hp⟩

/-- In a DR-semigroup `(S, P, d, r)`, the image of `r` is `P`. -/
theorem IsDRSemigroup.range_r_eq {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    (hdr : IsDRSemigroup P d r) : Set.range r = P := by
  ext p; constructor
  · rintro ⟨a, rfl⟩; exact hdr.2.2.1 a
  · intro hp; exact ⟨p, hdr.r_eq_of_mem hp⟩

/-- In a DR-semigroup, the distinguished idempotent set `P` uniquely determines `d` and `r`
(Remark 3.7, `DRC.tex` lines 843–845). -/
theorem IsDRSemigroup.unique_ops {S : Type u} [Semigroup S] {P : Set S}
    {d₁ r₁ d₂ r₂ : S → S} (h₁ : IsDRSemigroup P d₁ r₁) (h₂ : IsDRSemigroup P d₂ r₂) :
    d₁ = d₂ ∧ r₁ = r₂ := by
  rcases h₁ with ⟨hP, hd₁_mem, hr₁_mem, hd₁_mul, hmul_r₁, hd₁_min, hr₁_min⟩
  rcases h₂ with ⟨_, hd₂_mem, hr₂_mem, hd₂_mul, hmul_r₂, hd₂_min, hr₂_min⟩
  constructor
  · funext a
    have h12 : d₁ a = d₂ a * d₁ a * d₂ a := hd₁_min a (d₂ a) (hd₂_mem a) (hd₂_mul a)
    have h21 : d₂ a = d₁ a * d₂ a * d₁ a := hd₂_min a (d₁ a) (hd₁_mem a) (hd₁_mul a)
    have h_mr : d₁ a = d₁ a * d₂ a := by
      calc d₁ a = d₂ a * d₁ a * d₂ a := h12
        _ = d₂ a * d₁ a * (d₂ a * d₂ a) := by rw [hP (d₂ a) (hd₂_mem a)]
        _ = (d₂ a * d₁ a * d₂ a) * d₂ a := (mul_assoc _ _ _).symm
        _ = d₁ a * d₂ a := by rw [← h12]
    have h_ml : d₂ a = d₁ a * d₂ a := by
      calc d₂ a = d₁ a * d₂ a * d₁ a := h21
        _ = (d₁ a * d₁ a) * d₂ a * d₁ a := by rw [hP (d₁ a) (hd₁_mem a)]
        _ = d₁ a * (d₁ a * d₂ a * d₁ a) := by simp only [mul_assoc]
        _ = d₁ a * d₂ a := by rw [← h21]
    exact h_mr.trans h_ml.symm
  · funext a
    have h12 : r₁ a = r₂ a * r₁ a * r₂ a := hr₁_min a (r₂ a) (hr₂_mem a) (hmul_r₂ a)
    have h21 : r₂ a = r₁ a * r₂ a * r₁ a := hr₂_min a (r₁ a) (hr₁_mem a) (hmul_r₁ a)
    have h_mr : r₁ a = r₁ a * r₂ a := by
      calc r₁ a = r₂ a * r₁ a * r₂ a := h12
        _ = r₂ a * r₁ a * (r₂ a * r₂ a) := by rw [hP (r₂ a) (hr₂_mem a)]
        _ = (r₂ a * r₁ a * r₂ a) * r₂ a := (mul_assoc _ _ _).symm
        _ = r₁ a * r₂ a := by rw [← h12]
    have h_ml : r₂ a = r₁ a * r₂ a := by
      calc r₂ a = r₁ a * r₂ a * r₁ a := h21
        _ = (r₁ a * r₁ a) * r₂ a * r₁ a := by rw [hP (r₁ a) (hr₁_mem a)]
        _ = r₁ a * (r₁ a * r₂ a * r₁ a) := by simp only [mul_assoc]
        _ = r₁ a * r₂ a := by rw [← h21]
    exact h_mr.trans h_ml.symm

/-- Construct a `DRCSemigroup S` from a DR-semigroup `(S, P, d, r)` satisfying the congruence
conditions `(DRC2)` (Remark 3.7, `DRC.tex` lines 843–845). -/
@[instance_reducible]
def DRCSemigroup.ofDRSemigroup {S : Type u} [Semigroup S] (P : Set S) (d r : S → S)
    (hdr : IsDRSemigroup P d r)
    (hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b))
    (hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)) : DRCSemigroup S where
  d := d
  r := r
  d_mul := hdr.2.2.2.1
  mul_r := hdr.2.2.2.2.1
  d_mul_eq := hd_mul_eq
  r_mul_eq := hr_mul_eq
  d_mul_sandwich a b :=
    hdr.2.2.2.2.2.1 (a * b) (d a) (hdr.2.1 a) (by rw [← mul_assoc, hdr.2.2.2.1 a])
  r_mul_sandwich a b :=
    hdr.2.2.2.2.2.2 (a * b) (r b) (hdr.2.2.1 b) (by rw [mul_assoc, hdr.2.2.2.2.1 b])
  r_d a := hdr.r_eq_of_mem (hdr.2.1 a)
  d_r a := hdr.d_eq_of_mem (hdr.2.2.1 a)

/-- Domain projection `d` of `DRCSemigroup.ofDRSemigroup`. -/
lemma DRCSemigroup.ofDRSemigroup_d {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    {hdr : IsDRSemigroup P d r}
    {hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b)}
    {hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)} (a : S) :
    (DRCSemigroup.ofDRSemigroup P d r hdr hd_mul_eq hr_mul_eq).d a = d a := rfl

/-- Range projection `r` of `DRCSemigroup.ofDRSemigroup`. -/
lemma DRCSemigroup.ofDRSemigroup_r {S : Type u} [Semigroup S] {P : Set S} {d r : S → S}
    {hdr : IsDRSemigroup P d r}
    {hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b)}
    {hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)} (a : S) :
    (DRCSemigroup.ofDRSemigroup P d r hdr hd_mul_eq hr_mul_eq).r a = r a := rfl

/-- The projection set of `DRCSemigroup.ofDRSemigroup P d r ...` coincides with `P`. -/
theorem projSet_ofDRSemigroup {S : Type u} [Semigroup S] (P : Set S) (d r : S → S)
    (hdr : IsDRSemigroup P d r)
    (hd_mul_eq : ∀ a b : S, d (a * b) = d (a * d b))
    (hr_mul_eq : ∀ a b : S, r (a * b) = r (r a * b)) :
    @projSet S (DRCSemigroup.ofDRSemigroup P d r hdr hd_mul_eq hr_mul_eq) = P := by
  rw [@projSet_eq_range_d S (DRCSemigroup.ofDRSemigroup P d r hdr hd_mul_eq hr_mul_eq)]
  exact hdr.range_d_eq

/-- Every `DRCSemigroup S` is a DR-semigroup with distinguished idempotent set `projSet S`. -/
theorem isDRSemigroup_projSet (S : Type u) [DRCSemigroup S] :
    IsDRSemigroup (projSet S) DRCSemigroup.d DRCSemigroup.r :=
  ⟨fun _ hp ↦ (mem_projSet_iff.mp hp).1, d_mem_projSet, r_mem_projSet,
   DRCSemigroup.d_mul, DRCSemigroup.mul_r,
   fun _ _ hp hpa ↦ (d_le_of_mul_eq hp hpa).2.2,
   fun _ _ hq haq ↦ (r_le_of_mul_eq hq haq).2.2⟩

/-- Round-trip identity showing `DRCSemigroup.ofDRSemigroup` applied to `projSet S` recovers the
original `DRCSemigroup` structure. -/
@[simp] theorem DRCSemigroup.ofDRSemigroup_projSet {S : Type u} [inst : DRCSemigroup S] :
    DRCSemigroup.ofDRSemigroup (projSet S) DRCSemigroup.d DRCSemigroup.r
      (isDRSemigroup_projSet S) DRCSemigroup.d_mul_eq DRCSemigroup.r_mul_eq = inst :=
  DRCSemigroup.ext_of_semigroup (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Bidirectional equivalence of Remark 3.7 (`DRC.tex` lines 843–845): DRC-semigroups are
precisely the DR-semigroups satisfying the congruence conditions `(DRC2)`. -/
theorem drcSemigroup_iff_isDRSemigroup {S : Type u} [sg : Semigroup S] (d r : S → S) :
    (∃ inst : DRCSemigroup S, inst.toSemigroup = sg ∧ inst.d = d ∧ inst.r = r) ↔
      ∃ P : Set S, IsDRSemigroup P d r ∧
        (∀ a b : S, d (a * b) = d (a * d b)) ∧
        (∀ a b : S, r (a * b) = r (r a * b)) := by
  constructor
  · rintro ⟨inst, hsg, rfl, rfl⟩
    subst hsg
    exact ⟨@projSet S inst, @isDRSemigroup_projSet S inst, inst.d_mul_eq, inst.r_mul_eq⟩
  · rintro ⟨P, hdr, hd_eq, hr_eq⟩
    exact ⟨DRCSemigroup.ofDRSemigroup P d r hdr hd_eq hr_eq, rfl, rfl, rfl⟩

/-! ### 4. Projection operations `drcTheta`, `drcDelta`, and `(PS1)`–`(PS2)` (`lem:PS`) -/

section ProjectionMaps
variable {S : Type u} [DRCSemigroup S]

/-- Right action $q\theta_p = R(qp)$ on projections of a DRC-semigroup. -/
def drcTheta (p q : Proj S) : Proj S := ⟨DRCSemigroup.r (q.1 * p.1), r_mem_projSet _⟩
/-- Left action $q\delta_p = D(pq)$ on projections of a DRC-semigroup. -/
def drcDelta (p q : Proj S) : Proj S := ⟨DRCSemigroup.d (p.1 * q.1), d_mem_projSet _⟩
/-- Definitional unfolding of `drcTheta`. -/
lemma drcTheta_def (p q : Proj S) :
    drcTheta p q = ⟨DRCSemigroup.r (q.1 * p.1), r_mem_projSet _⟩ := rfl
/-- Definitional unfolding of `drcDelta`. -/
lemma drcDelta_def (p q : Proj S) :
    drcDelta p q = ⟨DRCSemigroup.d (p.1 * q.1), d_mem_projSet _⟩ := rfl
@[simp, grind =] lemma drcTheta_val (p q : Proj S) :
    (drcTheta p q).1 = DRCSemigroup.r (q.1 * p.1) := rfl
@[simp, grind =] lemma drcDelta_val (p q : Proj S) :
    (drcDelta p q).1 = DRCSemigroup.d (p.1 * q.1) := rfl

/-- `(PS1)` first law: $p\theta_p = p$. -/
theorem drcTheta_self (p : Proj S) : drcTheta p p = p := Proj.ext (by simp)
/-- `(PS1)` second law: $p\theta_{q\theta_p} = q\theta_p$. -/
theorem drcTheta_drcTheta_self (p q : Proj S) : drcTheta (drcTheta p q) p = drcTheta p q := by
  apply Proj.ext; simp only [drcTheta_val]
  rw [← (r_mul_proj p.2 q.1).1, DRCSemigroup.r_r]
/-- `(PS1)` third law (pointwise): $t\theta_q\theta_{q\theta_p} = t\theta_q\theta_p$. -/
theorem drcTheta_drcTheta_drcTheta (p q t : Proj S) :
    drcTheta (drcTheta p q) (drcTheta q t) = drcTheta p (drcTheta q t) := by
  apply Proj.ext; simp only [drcTheta_val]
  calc DRCSemigroup.r (DRCSemigroup.r (t.1 * q.1) * DRCSemigroup.r (q.1 * p.1))
      = DRCSemigroup.r (t.1 * q.1 * DRCSemigroup.r (q.1 * p.1)) :=
        (DRCSemigroup.r_mul_eq _ _).symm
    _ = DRCSemigroup.r (t.1 * q.1 * (p.1 * DRCSemigroup.r (q.1 * p.1))) := by
        rw [← (r_mul_proj p.2 q.1).1]
    _ = DRCSemigroup.r (t.1 * ((q.1 * p.1) * DRCSemigroup.r (q.1 * p.1))) := by
        simp only [mul_assoc]
    _ = DRCSemigroup.r (t.1 * (q.1 * p.1)) := by rw [DRCSemigroup.mul_r]
    _ = DRCSemigroup.r (DRCSemigroup.r (t.1 * q.1) * p.1) := by
        rw [← mul_assoc, DRCSemigroup.r_mul_eq]
/-- `(PS1)` third law (composition): $\theta_q \theta_{q\theta_p} = \theta_q \theta_p$. -/
theorem drcTheta_comp_drcTheta_drcTheta (p q : Proj S) :
    drcTheta (drcTheta p q) ∘ drcTheta q = drcTheta p ∘ drcTheta q :=
  funext (drcTheta_drcTheta_drcTheta p q)
/-- `(PS1)` fourth law (pointwise): $t\theta_p\delta_p = t\theta_p$. -/
theorem drcDelta_drcTheta (p t : Proj S) : drcDelta p (drcTheta p t) = drcTheta p t := by
  apply Proj.ext; simp only [drcDelta_val, drcTheta_val]
  rw [← (r_mul_proj p.2 t.1).1, DRCSemigroup.d_r]
/-- `(PS1)` fourth law (composition): $\theta_p \delta_p = \theta_p$. -/
theorem drcDelta_comp_drcTheta (p : Proj S) : drcDelta p ∘ drcTheta p = drcTheta p :=
  funext (drcDelta_drcTheta p)
/-- `(PS1)` fifth law (pointwise): $t\theta_{p\delta_q}\theta_p = t\theta_q\theta_p$. -/
theorem drcTheta_drcTheta_drcDelta (p q t : Proj S) :
    drcTheta p (drcTheta (drcDelta q p) t) = drcTheta p (drcTheta q t) := by
  apply Proj.ext; simp only [drcTheta_val, drcDelta_val]
  calc DRCSemigroup.r (DRCSemigroup.r (t.1 * DRCSemigroup.d (q.1 * p.1)) * p.1)
      = DRCSemigroup.r (t.1 * DRCSemigroup.d (q.1 * p.1) * p.1) :=
        (DRCSemigroup.r_mul_eq _ _).symm
    _ = DRCSemigroup.r (t.1 * (DRCSemigroup.d (q.1 * p.1) * p.1)) := by rw [mul_assoc]
    _ = DRCSemigroup.r (t.1 * ((DRCSemigroup.d (q.1 * p.1) * q.1) * p.1)) := by
        rw [← (d_proj_mul q.2 p.1).2]
    _ = DRCSemigroup.r (t.1 * (DRCSemigroup.d (q.1 * p.1) * (q.1 * p.1))) := by
        rw [mul_assoc (DRCSemigroup.d (q.1 * p.1))]
    _ = DRCSemigroup.r (t.1 * (q.1 * p.1)) := by rw [DRCSemigroup.d_mul]
    _ = DRCSemigroup.r (DRCSemigroup.r (t.1 * q.1) * p.1) := by
        rw [← mul_assoc, DRCSemigroup.r_mul_eq]
/-- `(PS1)` fifth law (composition): $\theta_{p\delta_q} \theta_p = \theta_q \theta_p$. -/
theorem drcTheta_comp_drcTheta_drcDelta (p q : Proj S) :
    drcTheta p ∘ drcTheta (drcDelta q p) = drcTheta p ∘ drcTheta q :=
  funext (drcTheta_drcTheta_drcDelta p q)

/-- `(PS2)` first law: $p\delta_p = p$. -/
theorem drcDelta_self (p : Proj S) : drcDelta p p = p := Proj.ext (by simp)
/-- `(PS2)` second law: $p\delta_{q\delta_p} = q\delta_p$. -/
theorem drcDelta_drcDelta_self (p q : Proj S) : drcDelta (drcDelta p q) p = drcDelta p q := by
  apply Proj.ext; simp only [drcDelta_val]
  rw [← (d_proj_mul p.2 q.1).2, DRCSemigroup.d_d]
/-- `(PS2)` third law (pointwise): $t\delta_q\delta_{q\delta_p} = t\delta_q\delta_p$. -/
theorem drcDelta_drcDelta_drcDelta (p q t : Proj S) :
    drcDelta (drcDelta p q) (drcDelta q t) = drcDelta p (drcDelta q t) := by
  apply Proj.ext; simp only [drcDelta_val]
  calc DRCSemigroup.d (DRCSemigroup.d (p.1 * q.1) * DRCSemigroup.d (q.1 * t.1))
      = DRCSemigroup.d (DRCSemigroup.d (p.1 * q.1) * (q.1 * t.1)) :=
        (DRCSemigroup.d_mul_eq _ _).symm
    _ = DRCSemigroup.d ((DRCSemigroup.d (p.1 * q.1) * p.1) * (q.1 * t.1)) := by
        rw [← (d_proj_mul p.2 q.1).2]
    _ = DRCSemigroup.d (DRCSemigroup.d (p.1 * q.1) * (p.1 * q.1) * t.1) := by
        simp only [mul_assoc]
    _ = DRCSemigroup.d (p.1 * (q.1 * t.1)) := by rw [DRCSemigroup.d_mul, mul_assoc]
    _ = DRCSemigroup.d (p.1 * DRCSemigroup.d (q.1 * t.1)) := DRCSemigroup.d_mul_eq _ _
/-- `(PS2)` third law (composition): $\delta_q \delta_{q\delta_p} = \delta_q \delta_p$. -/
theorem drcDelta_comp_drcDelta_drcDelta (p q : Proj S) :
    drcDelta (drcDelta p q) ∘ drcDelta q = drcDelta p ∘ drcDelta q :=
  funext (drcDelta_drcDelta_drcDelta p q)
/-- `(PS2)` fourth law (pointwise): $t\delta_p\theta_p = t\delta_p$. -/
theorem drcTheta_drcDelta (p t : Proj S) : drcTheta p (drcDelta p t) = drcDelta p t := by
  apply Proj.ext; simp only [drcTheta_val, drcDelta_val]
  rw [← (d_proj_mul p.2 t.1).2, DRCSemigroup.r_d]
/-- `(PS2)` fourth law (composition): $\delta_p \theta_p = \delta_p$. -/
theorem drcTheta_comp_drcDelta (p : Proj S) : drcTheta p ∘ drcDelta p = drcDelta p :=
  funext (drcTheta_drcDelta p)
/-- `(PS2)` fifth law (pointwise): $t\delta_{p\theta_q}\delta_p = t\delta_q\delta_p$. -/
theorem drcDelta_drcDelta_drcTheta (p q t : Proj S) :
    drcDelta p (drcDelta (drcTheta q p) t) = drcDelta p (drcDelta q t) := by
  apply Proj.ext; simp only [drcDelta_val, drcTheta_val]
  calc DRCSemigroup.d (p.1 * DRCSemigroup.d (DRCSemigroup.r (p.1 * q.1) * t.1))
      = DRCSemigroup.d (p.1 * (DRCSemigroup.r (p.1 * q.1) * t.1)) :=
        (DRCSemigroup.d_mul_eq _ _).symm
    _ = DRCSemigroup.d (p.1 * ((q.1 * DRCSemigroup.r (p.1 * q.1)) * t.1)) := by
        rw [← (r_mul_proj q.2 p.1).1]
    _ = DRCSemigroup.d (((p.1 * q.1) * DRCSemigroup.r (p.1 * q.1)) * t.1) := by
        simp only [mul_assoc]
    _ = DRCSemigroup.d (p.1 * (q.1 * t.1)) := by rw [DRCSemigroup.mul_r, mul_assoc]
    _ = DRCSemigroup.d (p.1 * DRCSemigroup.d (q.1 * t.1)) := DRCSemigroup.d_mul_eq _ _
/-- `(PS2)` fifth law (composition): $\delta_{p\theta_q} \delta_p = \delta_q \delta_p$. -/
theorem drcDelta_comp_drcDelta_drcTheta (p q : Proj S) :
    drcDelta p ∘ drcDelta (drcTheta q p) = drcDelta p ∘ drcDelta q :=
  funext (drcDelta_drcDelta_drcTheta p q)

end ProjectionMaps

/-! ### 5. Biordered category `catOfDRC` (`defn:CS`, `prop:CS`) and functor `cFunctor` -/

section LemDab
variable {S : Type u} [DRCSemigroup S]
/-- Domain of a composable product (`lem:Dab`): `r a = d b → d (a * b) = d a`. -/
theorem d_mul_of_r_eq_d {a b : S} (h : DRCSemigroup.r a = DRCSemigroup.d b) :
    DRCSemigroup.d (a * b) = DRCSemigroup.d a := by
  rw [DRCSemigroup.d_mul_eq, ← h, DRCSemigroup.mul_r]
/-- Range of a composable product (`lem:Dab`): `r a = d b → r (a * b) = r b`. -/
theorem r_mul_of_r_eq_d {a b : S} (h : DRCSemigroup.r a = DRCSemigroup.d b) :
    DRCSemigroup.r (a * b) = DRCSemigroup.r b := by
  rw [DRCSemigroup.r_mul_eq, h, DRCSemigroup.d_mul]
end LemDab

/-- Single-sorted small category structure on a DRC-semigroup `S`. -/
@[instance_reducible]
def smallAlgCat (S : Type u) [DRCSemigroup S] : SmallAlgCat S where
  dom := DRCSemigroup.d; ran := DRCSemigroup.r; comp a b _ := a * b
  dom_comp h := d_mul_of_r_eq_d h; ran_comp h := r_mul_of_r_eq_d h
  dom_dom := DRCSemigroup.d_d; ran_dom := DRCSemigroup.r_d
  dom_ran := DRCSemigroup.d_r; ran_ran := DRCSemigroup.r_r
  dom_comp_self := DRCSemigroup.d_mul; comp_ran_self := DRCSemigroup.mul_r
  comp_assoc _ _ := mul_assoc _ _ _

/-- Biordered category structure `C(S)` associated to a DRC-semigroup `S` (`prop:CS`). -/
@[instance_reducible]
def catOfDRC (S : Type u) [DRCSemigroup S] : BiorderedCat S :=
  @BiorderedCat.ofRestrictions S (smallAlgCat S) (projPartialOrder S)
    (fun p a _ ↦ p.1 * a) (fun a q _ ↦ a * q.1)
    (fun {p a} h ↦ by
      have hp : p.1 = p.1 * DRCSemigroup.d a := (projLE_iff_mul_left p.2 (d_mem_projSet a)).mp h
      refine ⟨?_, ⟨r_mem_projSet _, r_mem_projSet _, DRCSemigroup.r_mul_sandwich _ _⟩⟩
      change DRCSemigroup.d (p.1 * a) = p.1; rw [DRCSemigroup.d_mul_eq, ← hp]; exact p.2)
    (fun {a q} h ↦ by
      have hq : q.1 = DRCSemigroup.r a * q.1 := (projLE_iff_mul_right q.2 (r_mem_projSet a)).mp h
      refine ⟨?_, ⟨d_mem_projSet _, d_mem_projSet _, DRCSemigroup.d_mul_sandwich _ _⟩⟩
      change DRCSemigroup.r (a * q.1) = q.1; rw [DRCSemigroup.r_mul_eq, ← hq]
      exact (mem_projSet_iff.mp q.2).2.2)
    (fun a ↦ DRCSemigroup.d_mul a) (fun a ↦ DRCSemigroup.mul_r a)
    (fun {p q a} hpq _ ↦ by
      have hp := (projLE_iff_mul_left p.2 q.2).mp hpq
      change p.1 * (q.1 * a) = p.1 * a; rw [← mul_assoc, ← hp])
    (fun {a r s} hrs _ ↦ by
      have hr := (projLE_iff_mul_right r.2 s.2).mp hrs
      change (a * s.1) * r.1 = a * r.1; rw [mul_assoc, ← hr])
    (fun {p a b} _ _ ↦ by
      change p.1 * (a * b) = (p.1 * a) * (DRCSemigroup.r (p.1 * a) * b)
      rw [← mul_assoc (p.1 * a), DRCSemigroup.mul_r, mul_assoc])
    (fun {a b r} _ _ ↦ by
      change (a * b) * r.1 = (a * DRCSemigroup.d (b * r.1)) * (b * r.1)
      calc (a * b) * r.1 = a * (b * r.1) := mul_assoc _ _ _
        _ = a * (DRCSemigroup.d (b * r.1) * (b * r.1)) := by rw [DRCSemigroup.d_mul]
        _ = (a * DRCSemigroup.d (b * r.1)) * (b * r.1) := (mul_assoc _ _ _).symm)
    (fun {p q} h ↦ by
      rw [show @SmallAlgCat.domObj S (smallAlgCat S) q.1 = q from Subtype.ext q.2] at h
      exact ((projLE_iff_mul_left p.2 q.2).mp h).symm)
    (fun {p q} h ↦ by
      rw [show @SmallAlgCat.ranObj S (smallAlgCat S) q.1 = q from
        Subtype.ext (mem_projSet_iff.mp q.2).2.2] at h
      exact ((projLE_iff_mul_right p.2 q.2).mp h).symm)

section CategoryAPI
variable {S : Type u} [DRCSemigroup S]
@[simp, grind =] lemma catOfDRC_dom (a : S) :
    @SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat a = DRCSemigroup.d a := rfl
@[simp, grind =] lemma catOfDRC_ran (a : S) :
    @SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a = DRCSemigroup.r a := rfl
@[simp, grind =] lemma catOfDRC_comp (a b : S)
    (h : @SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a =
      @SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat b) :
    @SmallAlgCat.comp S (catOfDRC S).toSmallAlgCat a b h = a * b := rfl

/-- Object order in `catOfDRC S` coincides with `projLE`. -/
theorem catOfDRC_obj_le_iff
    {p q : @SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat} :
    @LE.le _ (@instPartialOrderObj S (catOfDRC S)).toLE p q ↔ projLE p.1 q.1 := by
  let _ := catOfDRC S
  constructor
  · rintro ⟨h, _⟩; rwa [SmallAlgCat.domObj_coe_obj, SmallAlgCat.domObj_coe_obj] at h
  · intro hpq; refine ⟨?_, ?_⟩
    · rw [SmallAlgCat.domObj_coe_obj, SmallAlgCat.domObj_coe_obj]; exact hpq
    · change p.1 = (SmallAlgCat.domObj p.1).1 * q.1
      rw [SmallAlgCat.domObj_coe_obj]; exact (projLE_iff_mul_left p.2 q.2).mp hpq

/-- Object order in `catOfDRC S` in terms of `p = p * q`. -/
theorem catOfDRC_obj_le_iff_mul_left
    {p q : @SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat} :
    @LE.le _ (@instPartialOrderObj S (catOfDRC S)).toLE p q ↔ p.1 = p.1 * q.1 :=
  catOfDRC_obj_le_iff.trans (projLE_iff_mul_left p.2 q.2)

/-- Object order in `catOfDRC S` in terms of `p = q * p`. -/
theorem catOfDRC_obj_le_iff_mul_right
    {p q : @SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat} :
    @LE.le _ (@instPartialOrderObj S (catOfDRC S)).toLE p q ↔ p.1 = q.1 * p.1 :=
  catOfDRC_obj_le_iff.trans (projLE_iff_mul_right p.2 q.2)

/-- Left order `leql` in `catOfDRC S`. -/
theorem catOfDRC_leql_iff {a b : S} :
    @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b ↔
      projLE (DRCSemigroup.d a) (DRCSemigroup.d b) ∧ a = DRCSemigroup.d a * b := by
  let _ := catOfDRC S
  refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun ⟨h, ha⟩ ↦ ⟨?_, ha⟩⟩
  · change projLE (SmallAlgCat.domObj a).1 (SmallAlgCat.domObj b).1 at h
    rw [SmallAlgCat.domObj_val, SmallAlgCat.domObj_val, catOfDRC_dom, catOfDRC_dom] at h
    exact ⟨h, ha⟩
  · change projLE (SmallAlgCat.domObj a).1 (SmallAlgCat.domObj b).1
    rw [SmallAlgCat.domObj_val, SmallAlgCat.domObj_val, catOfDRC_dom, catOfDRC_dom]; exact h

/-- Left order `leql` in `catOfDRC S` as existential left multiplication by a projection. -/
theorem catOfDRC_leql_iff_exists {a b : S} :
    @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat a b ↔
      ∃ p ∈ projSet S, projLE p (DRCSemigroup.d b) ∧ a = p * b := by
  constructor
  · intro hab; obtain ⟨h, ha⟩ := catOfDRC_leql_iff.mp hab
    exact ⟨DRCSemigroup.d a, d_mem_projSet a, h, ha⟩
  · rintro ⟨p, hp, hpb, rfl⟩
    have hpd := (projLE_iff_mul_left hp (d_mem_projSet b)).mp hpb
    have hda : DRCSemigroup.d (p * b) = p := by rw [DRCSemigroup.d_mul_eq, ← hpd, hp]
    exact catOfDRC_leql_iff.mpr ⟨by rw [hda]; exact hpb, by rw [hda]⟩

/-- Right order `leqr` in `catOfDRC S`. -/
theorem catOfDRC_leqr_iff {a b : S} :
    @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b ↔
      projLE (DRCSemigroup.r a) (DRCSemigroup.r b) ∧ a = b * DRCSemigroup.r a := by
  let _ := catOfDRC S
  refine ⟨fun ⟨h, ha⟩ ↦ ?_, fun ⟨h, ha⟩ ↦ ⟨?_, ha⟩⟩
  · change projLE (SmallAlgCat.ranObj a).1 (SmallAlgCat.ranObj b).1 at h
    rw [SmallAlgCat.ranObj_val, SmallAlgCat.ranObj_val, catOfDRC_ran, catOfDRC_ran] at h
    exact ⟨h, ha⟩
  · change projLE (SmallAlgCat.ranObj a).1 (SmallAlgCat.ranObj b).1
    rw [SmallAlgCat.ranObj_val, SmallAlgCat.ranObj_val, catOfDRC_ran, catOfDRC_ran]; exact h

/-- Right order `leqr` in `catOfDRC S` as existential right multiplication by a projection. -/
theorem catOfDRC_leqr_iff_exists {a b : S} :
    @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat a b ↔
      ∃ q ∈ projSet S, projLE q (DRCSemigroup.r b) ∧ a = b * q := by
  constructor
  · intro hab; obtain ⟨h, ha⟩ := catOfDRC_leqr_iff.mp hab
    exact ⟨DRCSemigroup.r a, r_mem_projSet a, h, ha⟩
  · rintro ⟨q, hq, hqb, rfl⟩
    have hqd := (projLE_iff_mul_right hq (r_mem_projSet b)).mp hqb
    have hra : DRCSemigroup.r (b * q) = q := by
      rw [DRCSemigroup.r_mul_eq, ← hqd]; exact mem_projSet_iff_r_eq.mp hq
    exact catOfDRC_leqr_iff.mpr ⟨by rw [hra]; exact hqb, by rw [hra]⟩

/-- Left restriction in `catOfDRC S` is left multiplication `p * a`. -/
@[simp, grind =] theorem catOfDRC_leftRestrict
    {p : @SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat} {a : S}
    (hpa : @LeftOrderedCat.leql S (catOfDRC S).toLeftOrderedCat p.1
      (@SmallAlgCat.dom S (catOfDRC S).toSmallAlgCat a)) :
    @leftRestrict S (catOfDRC S).toLeftOrderedCat p a hpa = p.1 * a := by
  let _ := catOfDRC S
  have hpda : projLE p.1 (DRCSemigroup.d a) := by
    have h := (catOfDRC_leql_iff.mp hpa).1
    simpa [catOfDRC_dom, show DRCSemigroup.d p.1 = p.1 from p.2] using h
  have hd : DRCSemigroup.d (p.1 * a) = p.1 := by
    rw [DRCSemigroup.d_mul_eq, ← (projLE_iff_mul_left p.2 (d_mem_projSet a)).mp hpda,
      show DRCSemigroup.d p.1 = p.1 from p.2]
  refine (leftRestrict_unique hpa ?_ (by rw [catOfDRC_dom]; exact hd)).symm
  exact catOfDRC_leql_iff.mpr ⟨by rw [hd]; exact hpda, by rw [hd]⟩

/-- Right restriction in `catOfDRC S` is right multiplication `a * q`. -/
@[simp, grind =] theorem catOfDRC_rightRestrict
    {a : S} {q : @SmallAlgCat.Obj S (catOfDRC S).toSmallAlgCat}
    (hqa : @RightOrderedCat.leqr S (catOfDRC S).toRightOrderedCat q.1
      (@SmallAlgCat.ran S (catOfDRC S).toSmallAlgCat a)) :
    @rightRestrict S (catOfDRC S).toRightOrderedCat a q hqa = a * q.1 := by
  let _ := catOfDRC S
  have hqra : projLE q.1 (DRCSemigroup.r a) := by
    have h := (catOfDRC_leqr_iff.mp hqa).1
    simpa [catOfDRC_ran, (mem_projSet_iff.mp q.2).2.2] using h
  have hr : DRCSemigroup.r (a * q.1) = q.1 := by
    rw [DRCSemigroup.r_mul_eq, ← (projLE_iff_mul_right q.2 (r_mem_projSet a)).mp hqra]
    exact (mem_projSet_iff.mp q.2).2.2
  refine (rightRestrict_unique hqa ?_ (by rw [catOfDRC_ran]; exact hr)).symm
  exact catOfDRC_leqr_iff.mpr ⟨by rw [hr]; exact hqra, by rw [hr]⟩
end CategoryAPI

section FunctorConstruction
/-- Biordered morphism `C(f)` between `catOfDRC S` and `catOfDRC T` induced by a DRC-morphism
`f`. -/
def cHom {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T] (f : DRCHom S T) :
    @BiorderedHom S T (catOfDRC S) (catOfDRC T) :=
  let _ := catOfDRC S
  let _ := catOfDRC T
  { toFun := f, map_dom := f.map_d, map_ran := f.map_r, map_comp := fun _ ↦ f.map_mul _ _
    map_leql := fun {a b} hab ↦ by
      obtain ⟨hpd, ha⟩ := catOfDRC_leql_iff.mp hab
      have hmul := (projLE_iff_mul_left (d_mem_projSet a) (d_mem_projSet b)).mp hpd
      refine catOfDRC_leql_iff.mpr ⟨(projLE_iff_mul_left (d_mem_projSet (f a))
        (d_mem_projSet (f b))).mpr ?_, ?_⟩
      · calc DRCSemigroup.d (f a) = f (DRCSemigroup.d a) := (f.map_d' a).symm
          _ = f (DRCSemigroup.d a * DRCSemigroup.d b) := congrArg f hmul
          _ = DRCSemigroup.d (f a) * DRCSemigroup.d (f b) := by rw [f.map_mul', f.map_d', f.map_d']
      · calc f a = f (DRCSemigroup.d a * b) := congrArg f ha
          _ = DRCSemigroup.d (f a) * f b := by rw [f.map_mul', f.map_d']
    map_leqr := fun {a b} hab ↦ by
      obtain ⟨hpr, ha⟩ := catOfDRC_leqr_iff.mp hab
      have hmul := (projLE_iff_mul_right (r_mem_projSet a) (r_mem_projSet b)).mp hpr
      refine catOfDRC_leqr_iff.mpr ⟨(projLE_iff_mul_right (r_mem_projSet (f a))
        (r_mem_projSet (f b))).mpr ?_, ?_⟩
      · calc DRCSemigroup.r (f a) = f (DRCSemigroup.r a) := (f.map_r' a).symm
          _ = f (DRCSemigroup.r b * DRCSemigroup.r a) := congrArg f hmul
          _ = DRCSemigroup.r (f b) * DRCSemigroup.r (f a) := by rw [f.map_mul', f.map_r', f.map_r']
      · calc f a = f (b * DRCSemigroup.r a) := congrArg f ha
          _ = f b * DRCSemigroup.r (f a) := by rw [f.map_mul', f.map_r'] }

@[simp, grind =] lemma cHom_apply {S : Type u} {T : Type v} [DRCSemigroup S] [DRCSemigroup T]
    (f : DRCHom S T) (a : S) : cHom f a = f a := rfl

/-- The functor `DRCCat.{u} ⥤ BCCat.{u}` sending `S` to `catOfDRC S` (`prop:Cfunc`). -/
def cFunctor : DRCCat.{u} ⥤ BCCat.{u} where
  obj S := @BCCat.of S.carrier (catOfDRC S.carrier)
  map {S T} f := @BCCat.ofHom S.carrier T.carrier (catOfDRC S.carrier) (catOfDRC T.carrier)
    (cHom f.hom)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The underlying carrier of `cFunctor.obj S` is `S`. -/
lemma cFunctor_obj_carrier (S : DRCCat.{u}) :
    (cFunctor.obj S : Type u) = S := rfl
@[simp, grind =] lemma cFunctor_map_apply {S T : DRCCat.{u}} (f : S ⟶ T) (a : S) :
    (cFunctor.map f) a = f a := rfl
end FunctorConstruction

/-! ### 6. Concrete nontrivial non-Ehresmann DRC-semigroup witness -/

/-- The `2 × 2` rectangular band `Fin 2 × Fin 2` with multiplication `(i, j) * (k, l) = (i, l)`,
`d (i, j) = (i, i)`, and `r (i, j) = (j, j)`. -/
@[ext] structure RectBandTwo : Type where
  /-- First coordinate. -/ fst : Fin 2
  /-- Second coordinate. -/ snd : Fin 2
  deriving DecidableEq

namespace RectBandTwo
/-- `RectBandTwo` is nontrivial. -/
instance instNontrivial : Nontrivial RectBandTwo := ⟨⟨⟨0, 0⟩, ⟨1, 1⟩, by decide⟩⟩
/-- Rectangular band DRC-semigroup structure on `RectBandTwo`. -/
instance instDRCSemigroup : DRCSemigroup RectBandTwo where
  mul a b := ⟨a.fst, b.snd⟩; mul_assoc _ _ _ := rfl
  d a := ⟨a.fst, a.fst⟩; r a := ⟨a.snd, a.snd⟩
  d_mul _ := rfl; mul_r _ := rfl; d_mul_eq _ _ := rfl; r_mul_eq _ _ := rfl
  d_mul_sandwich _ _ := rfl; r_mul_sandwich _ _ := rfl; r_d _ := rfl; d_r _ := rfl
/-- `RectBandTwo` is a non-Ehresmann DRC-semigroup: its projections do not commute. -/
theorem exists_proj_not_commute :
    ∃ p ∈ projSet RectBandTwo, ∃ q ∈ projSet RectBandTwo, p * q ≠ q * p :=
  ⟨⟨0, 0⟩, rfl, ⟨1, 1⟩, rfl, by decide⟩
end RectBandTwo

end Papers.arxiv_2411_06633
