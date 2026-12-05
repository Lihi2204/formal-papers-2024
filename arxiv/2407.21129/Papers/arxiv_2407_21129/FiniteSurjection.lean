module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Paré, "Taut functors and the
   difference operator", arXiv:2407.21129, https://arxiv.org/abs/2407.21129, DOI:
   https://doi.org/10.70930/tac/6c9naj3e. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Set.Card
public import TauCeti.CategoryTheory.FiniteBijection

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Skeletal Category of Finite Cardinals and Surjections, and Soft Species

This module develops the skeletal category `FiniteSurjection` of all finite
cardinals `n : ℕ` (including `0`) with surjective maps `Fin n → Fin m` as morphisms, its canonical
inclusions from `TauCeti.FiniteBijection` and into `Type u`, the functor category
`SoftSpecies` of soft species, and finite-cardinal image-factorization,
monic-factorization uniqueness, proper-monomorphism, and finite-pullback tools for the Newton
summation calculus of taut endofunctors in `arXiv:2407.21129` (Section 5).

## Main declarations

- `FiniteSurjection`, `FiniteSurjection.Hom`,
  `FiniteSurjection.homMk`, `FiniteSurjection.equivEquivIso`,
  `FiniteSurjection.isIso_iff_bijective`,
  `FiniteSurjection.skeletal`, `FiniteSurjection.hom_zero_iff`:
  the small skeletal category of all finite cardinals and surjective maps, with characterizations
  of isomorphisms and morphisms into and out of `mk 0`.
- `FiniteSurjection.ofBijection`, `FiniteSurjection.toType`,
  `FiniteSurjection.toTypeObjEquiv`,
  `FiniteSurjection.ofBijectionCompToType`: the faithful, isomorphism-reflecting
  inclusions `FiniteBijection ⥤ FiniteSurjection` and `FiniteSurjection ⥤ Type u`.
- `FiniteSurjection.imageObj`, `FiniteSurjection.imageEquiv`,
  `FiniteSurjection.imageSurj`, `FiniteSurjection.imageIncl`,
  `FiniteSurjection.imageFactor`,
  `FiniteSurjection.equivFinOfInjective`,
  `FiniteSurjection.existsUnique_bijection_of_injective_range_eq`: canonical
  epi-mono image factorization through finite cardinals and bijection uniqueness for monic
  presentations with equal range.
- `FiniteSurjection.properMonoFactor`,
  `FiniteSurjection.preimage_ne_univ_of_surjective`: proper-subset factorization of
  non-bijective monomorphisms and preservation of proper subsets under preimage along surjections.
- `FiniteSurjection.pullbackObj`, `FiniteSurjection.pullbackEquiv`,
  `FiniteSurjection.pullbackIncl`, `FiniteSurjection.pullbackLift`,
  `FiniteSurjection.pullbackFin`,
  `FiniteSurjection.bijective_pullbackIncl_iff_range_subset`: finite-cardinal
  pullback of an injective map `Fin n.len → X` along an injection `Y → X`, its categorical
  `IsPullback` property in `Type u`, and bijectivity criterion in terms of range inclusion.
- `SoftSpecies`, `SoftSpecies.const`,
  `SoftSpecies.unit`, `SoftSpecies.inclusion`: the category
  `FiniteSurjection ⥤ Type u` of soft species together with constant and inclusion witnesses.

## Source correspondence

- `Section5.tex` (`arXiv:2407.21129`, Section 5):
  - Category $\mathbf{Surj}$ of finite cardinals and surjections, inclusion
    $I : \mathbf{Bij} \rightarrowtail \mathbf{Surj}$, and inclusion
    $J : \mathbf{Surj} \rightarrowtail \mathbf{Set}$: `FiniteSurjection`,
    `FiniteSurjection.skeletal`, `FiniteSurjection.hom_zero_iff`,
    `FiniteSurjection.ofBijection`, `FiniteSurjection.toType`.
  - `\label{Prop-FunSurj}` (proper-mono stability under pullback along surjections):
    `FiniteSurjection.properMonoFactor`,
    `FiniteSurjection.preimage_ne_univ_of_surjective`.
  - `\label{Def-Soft}` (soft species $G : \mathbf{Surj} \to \mathbf{Set}$):
    `SoftSpecies`, `SoftSpecies.const`,
    `SoftSpecies.unit`, `SoftSpecies.inclusion`.
  - `\label{Prop-GTilde}` and Newton summation theorem (finite-cardinal image factorization,
    uniqueness of monic presentations up to bijection, and finite pullback along monomorphisms):
    `FiniteSurjection.imageFactor`,
    `FiniteSurjection.equivFinOfInjective`,
    `FiniteSurjection.existsUnique_bijection_of_injective_range_eq`,
    `FiniteSurjection.pullbackFin`,
    `FiniteSurjection.bijective_pullbackIncl_iff_range_subset`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_21129

open CategoryTheory

universe u v

/-- The small skeletal category of finite cardinals (including `0`), where an object `mk n`
represents the standard finite set `Fin n` and morphisms `n ⟶ m` are surjective functions
`Fin n.len → Fin m.len`. -/
@[ext]
structure FiniteSurjection : Type where
  /-- The object representing the finite cardinal `Fin len`. -/
  mk ::
  /-- The natural-number cardinality of the standard finite set represented by an object. -/
  len : ℕ
deriving DecidableEq

namespace FiniteSurjection

@[simp, grind =]
lemma mk_len (n : FiniteSurjection) : mk n.len = n := rfl

/-- `FiniteSurjection` is inhabited by the empty finite cardinal `mk 0`. -/
instance instInhabited : Inhabited FiniteSurjection := ⟨mk 0⟩

/-- Equivalence between objects of `FiniteSurjection` and natural numbers `ℕ`. -/
@[simps]
def equivNat : FiniteSurjection ≃ ℕ where
  toFun := len
  invFun := mk
  left_inv := mk_len
  right_inv _ := rfl

/-- A morphism `n ⟶ m` in `FiniteSurjection` is a surjective function `Fin n.len → Fin m.len`,
represented as a `Subtype`. -/
def Hom (n m : FiniteSurjection) : Type :=
  { f : Fin n.len → Fin m.len // Function.Surjective f }

/-- Definitional unfolding of `FiniteSurjection.Hom`. -/
lemma hom_def (n m : FiniteSurjection) :
    Hom n m = { f : Fin n.len → Fin m.len // Function.Surjective f } := rfl

/-- Small category structure on `FiniteSurjection` with surjective maps as morphisms and function
composition (`f ≫ g` acts as `g ∘ f`). -/
instance instSmallCategory : SmallCategory FiniteSurjection where
  Hom := Hom
  id _ := ⟨id, Function.surjective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩

/-- Function coercion and extensionality interface for morphisms in `FiniteSurjection`. -/
instance instDFunLikeHom (n m : FiniteSurjection) :
    DFunLike (n ⟶ m) (Fin n.len) (fun _ ↦ Fin m.len) where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext h

/-- Decidable equality on morphisms in `FiniteSurjection`. -/
instance instDecidableEqHom (n m : FiniteSurjection) : DecidableEq (n ⟶ m) :=
  fun f g ↦ decidable_of_iff ((f : Fin n.len → Fin m.len) = g) DFunLike.coe_fn_eq

/-- Finiteness of hom-sets in `FiniteSurjection`. -/
instance instFintypeHom (n m : FiniteSurjection) : Fintype (n ⟶ m) :=
  inferInstanceAs (Fintype { f : Fin n.len → Fin m.len // Function.Surjective f })

section Morphisms

variable {n m k : FiniteSurjection}

/-- Constructs a morphism in `FiniteSurjection` from a map `f : Fin n.len → Fin m.len` and a proof
that `f` is surjective. -/
def homMk (f : Fin n.len → Fin m.len) (hf : Function.Surjective f) : n ⟶ m :=
  ⟨f, hf⟩

/-- Definitional unfolding of `FiniteSurjection.homMk`. -/
lemma homMk_def (f : Fin n.len → Fin m.len) (hf : Function.Surjective f) :
    homMk f hf = ⟨f, hf⟩ := rfl

/-- Two morphisms in `FiniteSurjection` are equal if they agree on every element of `Fin n.len`. -/
@[ext]
lemma hom_ext {f g : n ⟶ m} (h : ∀ i : Fin n.len, f i = g i) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
lemma homMk_apply (f : Fin n.len → Fin m.len) (hf : Function.Surjective f) (i : Fin n.len) :
    homMk f hf i = f i := rfl

@[simp]
lemma coe_homMk (f : Fin n.len → Fin m.len) (hf : Function.Surjective f) :
    (homMk f hf : Fin n.len → Fin m.len) = f := rfl

@[simp, grind =]
lemma id_apply (n : FiniteSurjection) (i : Fin n.len) : (𝟙 n : n ⟶ n) i = i := rfl

@[simp]
lemma coe_id (n : FiniteSurjection) : ((𝟙 n : n ⟶ n) : Fin n.len → Fin n.len) = id := rfl

@[simp, grind =]
lemma comp_apply (f : n ⟶ m) (g : m ⟶ k) (i : Fin n.len) : (f ≫ g) i = g (f i) := rfl

@[simp]
lemma coe_comp (f : n ⟶ m) (g : m ⟶ k) :
    ((f ≫ g : n ⟶ k) : Fin n.len → Fin k.len) = g ∘ f := rfl

/-- Every morphism in `FiniteSurjection` is a surjective function on standard finite sets. -/
theorem surjective (f : n ⟶ m) : Function.Surjective f := f.2

/-- If a morphism `n ⟶ m` exists in `FiniteSurjection`, then `m.len ≤ n.len`. -/
lemma len_le_of_hom (f : n ⟶ m) : m.len ≤ n.len := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f (surjective f)

/-- Every morphism in `FiniteSurjection` is an epimorphism. -/
instance instEpiHom (f : n ⟶ m) : Epi f where
  left_cancellation _ _ hgh :=
    hom_ext fun j ↦ by
      obtain ⟨i, rfl⟩ := surjective f j
      exact DFunLike.congr_fun hgh i

/-- Equivalence between bijections `Fin n.len ≃ Fin m.len` and isomorphisms `n ≅ m` in
`FiniteSurjection`. -/
@[simps]
def equivEquivIso : (Fin n.len ≃ Fin m.len) ≃ (n ≅ m) where
  toFun e :=
    { hom := homMk e e.surjective
      inv := homMk e.symm e.symm.surjective
      hom_inv_id := hom_ext fun i ↦ e.symm_apply_apply i
      inv_hom_id := hom_ext fun j ↦ e.apply_symm_apply j }
  invFun i :=
    { toFun := i.hom
      invFun := i.inv
      left_inv := fun x ↦ DFunLike.congr_fun i.hom_inv_id x
      right_inv := fun y ↦ DFunLike.congr_fun i.inv_hom_id y }
  left_inv _ := Equiv.ext fun _ ↦ rfl
  right_inv _ := Iso.ext (hom_ext fun _ ↦ rfl)

/-- Evaluation of `(equivEquivIso e).hom` at `i` is `e i`. -/
@[simp, grind =]
lemma equivEquivIso_hom_apply (e : Fin n.len ≃ Fin m.len) (i : Fin n.len) :
    (equivEquivIso e).hom i = e i := rfl

/-- Evaluation of `(equivEquivIso e).inv` at `j` is `e.symm j`. -/
@[simp, grind =]
lemma equivEquivIso_inv_apply (e : Fin n.len ≃ Fin m.len) (j : Fin m.len) :
    (equivEquivIso e).inv j = e.symm j := rfl

/-- A morphism in `FiniteSurjection` is an isomorphism if and only if its underlying function is
bijective. -/
theorem isIso_iff_bijective (f : n ⟶ m) : IsIso f ↔ Function.Bijective f := by
  refine ⟨fun _ ↦ (equivEquivIso.symm (asIso f)).bijective, fun hf ↦ ?_⟩
  let e := Equiv.ofBijective f hf
  exact ⟨⟨homMk e.symm e.symm.surjective,
    hom_ext fun i ↦ e.symm_apply_apply i,
    hom_ext fun j ↦ e.apply_symm_apply j⟩⟩

/-- An endomorphism in `FiniteSurjection` is automatically bijective. -/
lemma bijective_of_end (f : n ⟶ n) : Function.Bijective f :=
  (Fintype.bijective_iff_surjective_and_card f).mpr ⟨surjective f, rfl⟩

/-- Every endomorphism in `FiniteSurjection` is an isomorphism. -/
instance instIsIsoEnd (f : n ⟶ n) : IsIso f :=
  (isIso_iff_bijective f).mpr (bijective_of_end f)

/-- A morphism `f : n ⟶ m` in `FiniteSurjection` between objects of equal cardinality is
bijective. -/
lemma bijective_of_len_eq (f : n ⟶ m) (h : n.len = m.len) : Function.Bijective f :=
  (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨surjective f, by simp only [Fintype.card_fin, h]⟩

/-- `FiniteSurjection` is skeletal: any two isomorphic objects have equal cardinalities and are
therefore equal. -/
theorem skeletal : Skeletal FiniteSurjection := fun _ _ ⟨e⟩ ↦
  FiniteSurjection.ext (Fin.equiv_iff_eq.mp ⟨equivEquivIso.symm e⟩)

/-- Two objects of `FiniteSurjection` are isomorphic if and only if they are equal. -/
@[simp]
lemma nonempty_iso_iff_eq : Nonempty (n ≅ m) ↔ n = m :=
  ⟨fun h ↦ skeletal h, fun h ↦ h ▸ ⟨Iso.refl n⟩⟩

/-- There is at most one morphism out of `mk 0` in `FiniteSurjection`. -/
instance instSubsingletonHomFromZero (m : FiniteSurjection) : Subsingleton (mk 0 ⟶ m) where
  allEq _ _ := hom_ext fun i ↦ Fin.elim0 i

/-- There is at most one morphism into `mk 0` in `FiniteSurjection`. -/
instance instSubsingletonHomToZero (n : FiniteSurjection) : Subsingleton (n ⟶ mk 0) where
  allEq f _ := hom_ext fun i ↦ Fin.elim0 (f i)

/-- The unique endomorphism of `mk 0` in `FiniteSurjection` is `𝟙 (mk 0)`. -/
instance instUniqueEndZero : Unique (mk 0 ⟶ mk 0) where
  default := 𝟙 (mk 0)
  uniq _ := Subsingleton.elim _ _

/-- A morphism `n ⟶ mk 0` exists in `FiniteSurjection` if and only if `n = mk 0`. -/
@[simp]
theorem hom_to_zero_iff (n : FiniteSurjection) : Nonempty (n ⟶ mk 0) ↔ n = mk 0 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, ?_⟩
  · cases hn : n.len with
    | zero => exact FiniteSurjection.ext hn
    | succ k => exact Fin.elim0 (f ⟨0, hn ▸ Nat.zero_lt_succ k⟩)
  · rintro rfl
    exact ⟨𝟙 (mk 0)⟩

/-- A morphism `mk 0 ⟶ m` exists in `FiniteSurjection` if and only if `m = mk 0`. -/
@[simp]
theorem hom_from_zero_iff (m : FiniteSurjection) : Nonempty (mk 0 ⟶ m) ↔ m = mk 0 := by
  refine ⟨fun ⟨f⟩ ↦ ?_, ?_⟩
  · cases hm : m.len with
    | zero => exact FiniteSurjection.ext hm
    | succ k =>
      obtain ⟨i, _⟩ := surjective f ⟨0, hm ▸ Nat.zero_lt_succ k⟩
      exact Fin.elim0 i
  · rintro rfl
    exact ⟨𝟙 (mk 0)⟩

/-- Combined characterization of morphisms into and out of `mk 0` in `FiniteSurjection`: a
morphism into `mk 0` exists iff the domain is `mk 0`, and a morphism out of `mk 0` exists iff the
codomain is `mk 0`. -/
theorem hom_zero_iff (n m : FiniteSurjection) :
    (Nonempty (n ⟶ mk 0) ↔ n = mk 0) ∧ (Nonempty (mk 0 ⟶ m) ↔ m = mk 0) :=
  ⟨hom_to_zero_iff n, hom_from_zero_iff m⟩

/-- A morphism `n ⟶ m` exists in `FiniteSurjection` if and only if `(n = mk 0 ↔ m = mk 0)` and
`m.len ≤ n.len`. -/
theorem nonempty_hom_iff (n m : FiniteSurjection) :
    Nonempty (n ⟶ m) ↔ (n = mk 0 ↔ m = mk 0) ∧ m.len ≤ n.len := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun hn ↦ ?_, fun hm ↦ ?_⟩, len_le_of_hom f⟩
    · subst hn
      exact (hom_from_zero_iff m).mp ⟨f⟩
    · subst hm
      exact (hom_to_zero_iff n).mp ⟨f⟩
  · rintro ⟨h0, hle⟩
    cases hm : m.len with
    | zero =>
      have hm0 : m = mk 0 := FiniteSurjection.ext hm
      have hn0 : n = mk 0 := h0.mpr hm0
      subst hm0 hn0
      exact ⟨𝟙 (mk 0)⟩
    | succ k =>
      have hpos : 0 < m.len := hm ▸ Nat.zero_lt_succ k
      let z : Fin m.len := ⟨0, hpos⟩
      let f : Fin n.len → Fin m.len := fun i ↦
        if hi : i.1 < m.len then ⟨i.1, hi⟩ else z
      refine ⟨homMk f fun j ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, ?_⟩⟩
      exact dite_eq_left j.2

end Morphisms

section InclusionFunctors

/-- Canonical inclusion functor `I : Bij ⥤ Surj` sending `FiniteBijection.mk n` to `mk n` and a
bijection `e` to the surjection `homMk e.toEquiv e.toEquiv.surjective`. -/
def ofBijection : TauCeti.FiniteBijection ⥤ FiniteSurjection where
  obj n := mk n.len
  map e := homMk e.toEquiv e.toEquiv.surjective

/-- Definitional unfolding of `FiniteSurjection.ofBijection` on objects. -/
lemma ofBijection_obj (n : TauCeti.FiniteBijection) : ofBijection.obj n = mk n.len := rfl

/-- Length of `ofBijection.obj n` equals `n.len`. -/
lemma ofBijection_obj_len (n : TauCeti.FiniteBijection) : (ofBijection.obj n).len = n.len := rfl

/-- Evaluation of `ofBijection.map e` at `i : Fin n.len` is `e.toEquiv i`. -/
@[simp, grind =]
lemma ofBijection_map_apply {n m : TauCeti.FiniteBijection} (e : n ⟶ m) (i : Fin n.len) :
    ofBijection.map e i = e.toEquiv i := rfl

/-- `ofBijection` is injective (and in fact bijective) on objects. -/
theorem bijective_ofBijection_obj : Function.Bijective ofBijection.obj :=
  ⟨fun _ _ h ↦ TauCeti.FiniteBijection.ext (congrArg len h),
   fun n ↦ ⟨TauCeti.FiniteBijection.mk n.len, rfl⟩⟩

/-- `FiniteSurjection.ofBijection` is faithful. -/
instance instFaithfulOfBijection : ofBijection.Faithful where
  map_injective h := TauCeti.FiniteBijection.hom_ext fun i ↦ DFunLike.congr_fun h i

/-- `FiniteSurjection.ofBijection` reflects isomorphisms (since `FiniteBijection` is a groupoid). -/
instance instReflectsIsomorphismsOfBijection : ofBijection.ReflectsIsomorphisms where
  reflects _ _ := inferInstance

/-- Every morphism in `FiniteBijection` is sent to an isomorphism by `ofBijection`. -/
instance instIsIsoOfBijectionMap {n m : TauCeti.FiniteBijection} (e : n ⟶ m) :
    IsIso (ofBijection.map e) :=
  inferInstance

/-- Equivalence between bijections `n ⟶ m` in `FiniteBijection` and isomorphisms
`ofBijection.obj n ≅ ofBijection.obj m` in `FiniteSurjection`. -/
@[simps]
def ofBijectionHomEquivIso {n m : TauCeti.FiniteBijection} :
    (n ⟶ m) ≃ (ofBijection.obj n ≅ ofBijection.obj m) where
  toFun e := equivEquivIso e.toEquiv
  invFun i := ⟨equivEquivIso.symm i⟩
  left_inv _ := TauCeti.FiniteBijection.hom_ext fun _ ↦ rfl
  right_inv _ := Iso.ext (hom_ext fun _ ↦ rfl)

/-- Canonical inclusion functor `J : Surj ⥤ Type u` sending `n : FiniteSurjection` to
`ULift.{u} (Fin n.len)` and `f : n ⟶ m` to the universe-lifted surjection. -/
def toType : FiniteSurjection ⥤ Type u where
  obj n := ULift.{u} (Fin n.len)
  map f := ↾fun x ↦ ULift.up (f x.down)

/-- Object action of `FiniteSurjection.toType` sends `n` to `ULift.{u} (Fin n.len)`. -/
lemma toType_obj (n : FiniteSurjection) : toType.{u}.obj n = ULift.{u} (Fin n.len) := rfl

/-- Evaluation of `(toType.map f) (ULift.up i)` is `ULift.up (f i)`. -/
@[simp, grind =]
lemma toType_map_up {n m : FiniteSurjection} (f : n ⟶ m) (i : Fin n.len) :
    toType.{u}.map f (ULift.up i) = ULift.up (f i) := rfl

/-- Down-projection of `(toType.map f) x` equals `f x.down`. -/
@[simp, grind =]
lemma down_toType_map {n m : FiniteSurjection} (f : n ⟶ m) (x : toType.{u}.obj n) :
    (toType.{u}.map f x).down = f x.down := rfl

/-- Canonical equivalence `toType.obj n ≃ Fin n.len` unwrapping `ULift`. -/
@[simps!]
def toTypeObjEquiv (n : FiniteSurjection) : toType.{u}.obj n ≃ Fin n.len :=
  Equiv.ulift

/-- Naturality of `toTypeObjEquiv` with respect to morphisms in `FiniteSurjection`. -/
@[simp, grind =]
lemma toTypeObjEquiv_apply_map {n m : FiniteSurjection} (f : n ⟶ m) (x : toType.{u}.obj n) :
    toTypeObjEquiv m (toType.{u}.map f x) = f (toTypeObjEquiv n x) := rfl

/-- Compatibility of `(toTypeObjEquiv _).symm` with `toType.map`. -/
@[simp, grind =]
lemma toType_map_toTypeObjEquiv_symm {n m : FiniteSurjection} (f : n ⟶ m) (i : Fin n.len) :
    toType.{u}.map f ((toTypeObjEquiv n).symm i) = (toTypeObjEquiv m).symm (f i) := rfl

/-- `FiniteSurjection.toType` is faithful. -/
instance instFaithfulToType : toType.{u}.Faithful where
  map_injective h := hom_ext fun i ↦ congrArg ULift.down (types_congr_hom h (ULift.up i))

/-- `FiniteSurjection.toType` preserves epimorphisms: every morphism in `FiniteSurjection` maps to a
surjective morphism (epimorphism) in `Type u`. -/
instance instPreservesEpimorphismsToType : toType.{u}.PreservesEpimorphisms where
  preserves f _ := (epi_iff_surjective (toType.{u}.map f)).mpr fun ⟨j⟩ ↦
    let ⟨i, hi⟩ := surjective f j
    ⟨ULift.up i, congrArg ULift.up hi⟩

/-- `FiniteSurjection.toType` reflects isomorphisms: if `toType.map f` is bijective in `Type u`,
then `f` is bijective and hence an isomorphism in `FiniteSurjection`. -/
instance instReflectsIsomorphismsToType : toType.{u}.ReflectsIsomorphisms where
  reflects {n m} f hf := by
    rw [isIso_iff_bijective]
    have hbij : Function.Bijective (toType.{u}.map f) :=
      (CategoryTheory.isIso_iff_bijective (toType.{u}.map f)).mp hf
    refine ⟨fun i₁ i₂ h ↦ ?_, surjective f⟩
    exact congrArg ULift.down (hbij.1 (congrArg ULift.up h))

/-- Composite inclusion `Bij ⥤ Surj ⥤ Type u` used to compare Joyal species with soft species. -/
def ofBijectionCompToType : TauCeti.FiniteBijection ⥤ Type u :=
  ofBijection ⋙ toType.{u}

/-- Definitional unfolding of `ofBijectionCompToType`. -/
lemma ofBijectionCompToType_def :
    ofBijectionCompToType.{u} = ofBijection ⋙ toType.{u} := rfl

/-- Object action of `ofBijectionCompToType` sends `n` to `ULift.{u} (Fin n.len)`. -/
lemma ofBijectionCompToType_obj (n : TauCeti.FiniteBijection) :
    ofBijectionCompToType.{u}.obj n = ULift.{u} (Fin n.len) := rfl

/-- Morphism action of `ofBijectionCompToType` on `ULift.up i`. -/
@[simp, grind =]
lemma ofBijectionCompToType_map_up {n m : TauCeti.FiniteBijection} (e : n ⟶ m) (i : Fin n.len) :
    ofBijectionCompToType.{u}.map e (ULift.up i) = ULift.up (e.toEquiv i) := rfl

end InclusionFunctors

section ImageFactorization

variable {n m : FiniteSurjection} {X : Type u}

/-- The finite cardinal `mk (Set.range f).ncard` representing the image of a map
`f : Fin n.len → X`. -/
noncomputable def imageObj (f : Fin n.len → X) : FiniteSurjection :=
  mk (Set.range f).ncard

/-- Definitional unfolding of `FiniteSurjection.imageObj`. -/
lemma imageObj_def (f : Fin n.len → X) : imageObj f = mk (Set.range f).ncard := rfl

/-- Length of `imageObj f` is `(Set.range f).ncard`. -/
lemma imageObj_len (f : Fin n.len → X) : (imageObj f).len = (Set.range f).ncard := rfl

/-- The cardinality of the image `imageObj f` is bounded above by `n.len`. -/
lemma imageObj_len_le (f : Fin n.len → X) : (imageObj f).len ≤ n.len := by
  rw [imageObj_len, ← Set.image_univ]
  exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (by simp)

/-- Noncomputable bijection between the standard finite set `Fin (imageObj f).len` and the range
subtype `Set.range f`. -/
noncomputable def imageEquiv (f : Fin n.len → X) :
    Fin (imageObj f).len ≃ Set.range f := by
  have hfin : Finite (Set.range f) :=
    Finite.of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  let inst : Fintype (Set.range f) := Fintype.ofFinite (Set.range f)
  exact (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard (Set.range f))).symm

/-- Canonical surjective morphism `n ⟶ imageObj f` in `FiniteSurjection` sending `i` to the index
of `f i` in `Set.range f`. -/
noncomputable def imageSurj (f : Fin n.len → X) : n ⟶ imageObj f :=
  homMk (fun i ↦ (imageEquiv f).symm ⟨f i, Set.mem_range_self i⟩) fun j ↦ by
    obtain ⟨i, hi⟩ := (imageEquiv f j).2
    refine ⟨i, (imageEquiv f).injective ?_⟩
    rw [(imageEquiv f).apply_symm_apply]
    exact Subtype.ext hi

/-- Canonical injective inclusion `Fin (imageObj f).len → X` enumerating `Set.range f`. -/
noncomputable def imageIncl (f : Fin n.len → X) : Fin (imageObj f).len → X :=
  fun j ↦ (imageEquiv f j).1

/-- `imageIncl f` is injective. -/
theorem injective_imageIncl (f : Fin n.len → X) : Function.Injective (imageIncl f) :=
  Subtype.val_injective.comp (imageEquiv f).injective

/-- Pointwise factorization `imageIncl f (imageSurj f i) = f i`. -/
@[simp, grind =]
theorem imageIncl_imageSurj_apply (f : Fin n.len → X) (i : Fin n.len) :
    imageIncl f (imageSurj f i) = f i := by
  change ((imageEquiv f) ((imageEquiv f).symm ⟨f i, Set.mem_range_self i⟩)).1 = f i
  rw [(imageEquiv f).apply_symm_apply]

/-- Functional factorization `imageIncl f ∘ imageSurj f = f`. -/
@[simp]
theorem imageIncl_comp_imageSurj (f : Fin n.len → X) :
    imageIncl f ∘ imageSurj f = f :=
  funext (imageIncl_imageSurj_apply f)

/-- The range of `imageIncl f` equals `Set.range f`. -/
@[simp, grind =]
theorem range_imageIncl (f : Fin n.len → X) : Set.range (imageIncl f) = Set.range f := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact (imageEquiv f j).2
  · rintro hx
    exact ⟨(imageEquiv f).symm ⟨x, hx⟩,
      congrArg Subtype.val ((imageEquiv f).apply_symm_apply ⟨x, hx⟩)⟩

/-- `imageSurj f` is an isomorphism in `FiniteSurjection` if and only if `f` is injective. -/
theorem isIso_imageSurj_iff_injective (f : Fin n.len → X) :
    IsIso (imageSurj f) ↔ Function.Injective f := by
  rw [isIso_iff_bijective]
  refine ⟨fun hbij i₁ i₂ hf ↦ hbij.1 ?_,
    fun hinj ↦ ⟨fun i₁ i₂ hs ↦ ?_, surjective (imageSurj f)⟩⟩
  · have h₁ := imageIncl_imageSurj_apply f i₁
    have h₂ := imageIncl_imageSurj_apply f i₂
    exact (injective_imageIncl f) (by rw [h₁, h₂, hf])
  · have h₁ := imageIncl_imageSurj_apply f i₁
    have h₂ := imageIncl_imageSurj_apply f i₂
    exact hinj (by rw [← h₁, ← h₂, hs])

/-- Bundled epi-mono image factorization of any map `f : Fin n.len → X` through the finite cardinal
`imageObj f = mk (Set.range f).ncard`, producing a surjection `surj : n ⟶ imageObj f` and an
injection `incl : Fin (imageObj f).len → X` with `incl ∘ surj = f`. -/
theorem imageFactor (f : Fin n.len → X) :
    ∃ (m : FiniteSurjection) (surj : n ⟶ m) (incl : Fin m.len → X),
      m = imageObj f ∧ Function.Injective incl ∧ incl ∘ surj = f ∧
        Set.range incl = Set.range f :=
  ⟨imageObj f, imageSurj f, imageIncl f, rfl, injective_imageIncl f,
    imageIncl_comp_imageSurj f, range_imageIncl f⟩

/-- If `f : Fin n.len → X` and `g : Fin m.len → X` are injective with equal range, then
`n = m` in `FiniteSurjection`. -/
theorem eq_of_injective_of_range_eq {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) : n = m := by
  apply FiniteSurjection.ext
  have hn : (Set.range f).ncard = n.len := by
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hm : (Set.range g).ncard = m.len := by
    rw [Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← hn, ← hm, hrange]

/-- Canonical bijection `Fin n.len ≃ Fin m.len` intertwining two injective maps
`f : Fin n.len → X` and `g : Fin m.len → X` with equal range (`g ∘ e = f`). -/
noncomputable def equivFinOfInjective {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) : Fin n.len ≃ Fin m.len :=
  ((Equiv.ofInjective f hf).trans (Set.equivOfEq hrange)).trans (Equiv.ofInjective g hg).symm

/-- `equivFinOfInjective` intertwines `f` and `g` pointwise: `g (e i) = f i`. -/
theorem apply_equivFinOfInjective {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) (i : Fin n.len) :
    g (equivFinOfInjective hf hg hrange i) = f i := by
  dsimp [equivFinOfInjective]
  exact Equiv.apply_ofInjective_symm hg ⟨f i, hrange ▸ ⟨i, rfl⟩⟩

/-- Functional identity `g ∘ equivFinOfInjective hf hg hrange = f`. -/
theorem comp_equivFinOfInjective {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) :
    g ∘ equivFinOfInjective hf hg hrange = f :=
  funext (apply_equivFinOfInjective hf hg hrange)

/-- Inverse intertwining identity `f ((equivFinOfInjective hf hg hrange).symm j) = g j`. -/
theorem apply_equivFinOfInjective_symm {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hrange : Set.range f = Set.range g) (j : Fin m.len) :
    f ((equivFinOfInjective hf hg hrange).symm j) = g j := by
  let e := equivFinOfInjective hf hg hrange
  have h := apply_equivFinOfInjective hf hg hrange (e.symm j)
  rw [e.apply_symm_apply] at h
  exact h.symm

/-- Uniqueness of monic factorization: for injective `f : Fin n.len → X` and `g : Fin m.len → X`,
their ranges agree if and only if there exists a unique bijection `σ : Fin n.len ≃ Fin m.len`
satisfying `g ∘ σ = f` (and in that case `n = m`). -/
theorem existsUnique_bijection_of_injective_range_eq {f : Fin n.len → X} {g : Fin m.len → X}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Set.range f = Set.range g ↔ ∃! σ : Fin n.len ≃ Fin m.len, g ∘ σ = f := by
  constructor
  · intro hrange
    refine ⟨equivFinOfInjective hf hg hrange, comp_equivFinOfInjective hf hg hrange, ?_⟩
    intro σ hσ
    refine Equiv.ext fun i ↦ hg ?_
    exact (congrFun hσ i).trans (apply_equivFinOfInjective hf hg hrange i).symm
  · rintro ⟨σ, rfl, -⟩
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]

/-- Functorial lift between image factorizations: given `f : Fin n.len → X`, `g : Fin m.len → X`,
and a surjection `σ : n ⟶ m` with `g ∘ σ = f`, there is a unique bijection
`imageObj f ≅ imageObj g` compatible with the image surjections and inclusions. -/
theorem existsUnique_iso_imageObj_of_comp_eq {f : Fin n.len → X} {g : Fin m.len → X}
    (σ : n ⟶ m) (hfg : g ∘ σ = f) :
    imageObj f = imageObj g ∧
      ∃! e : imageObj f ≅ imageObj g,
        imageSurj f ≫ e.hom = σ ≫ imageSurj g ∧ imageIncl g ∘ e.hom = imageIncl f := by
  have hrange : Set.range (imageIncl f) = Set.range (imageIncl g) := by
    rw [range_imageIncl, range_imageIncl, ← hfg, Set.range_comp,
      (surjective σ).range_eq, Set.image_univ]
  have heq : imageObj f = imageObj g :=
    eq_of_injective_of_range_eq (injective_imageIncl f) (injective_imageIncl g) hrange
  refine ⟨heq, ?_⟩
  let eqv := equivFinOfInjective (injective_imageIncl f) (injective_imageIncl g) hrange
  let iso : imageObj f ≅ imageObj g := equivEquivIso eqv
  have hincl : imageIncl g ∘ iso.hom = imageIncl f :=
    funext fun j ↦
      apply_equivFinOfInjective (injective_imageIncl f) (injective_imageIncl g) hrange j
  have hcomm : imageSurj f ≫ iso.hom = σ ≫ imageSurj g :=
    hom_ext fun i ↦ injective_imageIncl g <|
      calc
        imageIncl g ((imageSurj f ≫ iso.hom) i)
            = (imageIncl g ∘ iso.hom) (imageSurj f i) := rfl
        _ = imageIncl f (imageSurj f i) := congrFun hincl (imageSurj f i)
        _ = f i := imageIncl_imageSurj_apply f i
        _ = g (σ i) := (congrFun hfg i).symm
        _ = imageIncl g ((σ ≫ imageSurj g) i) := (imageIncl_imageSurj_apply g (σ i)).symm
  refine ⟨iso, ⟨hcomm, hincl⟩, fun iso' ⟨_, hincl'⟩ ↦ Iso.ext (hom_ext fun j ↦ ?_)⟩
  exact injective_imageIncl g ((congrFun hincl' j).trans (congrFun hincl j).symm)

end ImageFactorization

section ProperMonoAndPullback

/-- A proper monomorphism `i : Y → X` (an injection that is not bijective) factors through its
range `A₀ = Set.range i`, which is a proper subset `A₀ ≠ Set.univ` of `X`, via a bijection
`Y ≃ A₀` followed by `Subtype.val : A₀ → X`. -/
theorem properMonoFactor {X : Type u} {Y : Type v} {i : Y → X}
    (hi : Function.Injective i) (hnotbij : ¬ Function.Bijective i) :
    ∃ (A₀ : Set X) (e : Y ≃ A₀),
      A₀ ≠ Set.univ ∧ (∀ y : Y, (e y : X) = i y) := by
  refine ⟨Set.range i, Equiv.ofInjective i hi, ?_, fun _ ↦ rfl⟩
  intro huniv
  exact hnotbij ⟨hi, Set.range_eq_univ.mp huniv⟩

/-- For a finite cardinal `n` and an injective map `i : Fin m.len → Fin n.len`, `i` fails to be
bijective if and only if `m.len < n.len` (equivalently `Set.range i ≠ Set.univ`). -/
theorem injective_not_bijective_fin_iff {n m : FiniteSurjection} (i : Fin m.len → Fin n.len)
    (hi : Function.Injective i) :
    ¬ Function.Bijective i ↔ m.len < n.len ∧ Set.range i ≠ Set.univ := by
  have hle : m.len ≤ n.len := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective i hi
  have hbij : Function.Bijective i ↔ m.len = n.len := by
    simpa only [Fintype.card_fin] using Fintype.bijective_iff_injective_and_card i
      |>.trans (and_iff_right hi)
  have huniv : Set.range i = Set.univ ↔ Function.Bijective i :=
    Set.range_eq_univ.trans ⟨fun hs ↦ ⟨hi, hs⟩, And.right⟩
  constructor
  · intro hnb
    exact ⟨lt_of_le_of_ne hle (mt hbij.mpr hnb), mt huniv.mp hnb⟩
  · rintro ⟨_, hne⟩
    exact mt huniv.mpr hne

/-- Preimage along a surjective map preserves proper subsets: if `f : α → β` is surjective and
`A₀ ≠ Set.univ`, then `f ⁻¹' A₀ ≠ Set.univ`. -/
theorem preimage_ne_univ_of_surjective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Surjective f) {A₀ : Set β} (hA₀ : A₀ ≠ Set.univ) :
    f ⁻¹' A₀ ≠ Set.univ := by
  intro hpre
  apply hA₀
  rw [← hf.image_preimage A₀, hpre, Set.image_univ, hf.range_eq]

/-- Specialization to morphisms in `FiniteSurjection`: pulling back a proper subset
`A₀ ≠ Set.univ` of `Fin n.len` along a surjection `f : m ⟶ n` yields a proper subset of
`Fin m.len`. -/
theorem preimage_ne_univ_of_hom {m n : FiniteSurjection} (f : m ⟶ n)
    {A₀ : Set (Fin n.len)} (hA₀ : A₀ ≠ Set.univ) :
    f ⁻¹' A₀ ≠ Set.univ :=
  preimage_ne_univ_of_surjective (surjective f) hA₀

/-- Finite cardinal representing the pullback `{ i : Fin n.len // g i ∈ Set.range φ }` of
`g : Fin n.len → X` along `φ : Y → X`. -/
noncomputable def pullbackObj {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) : FiniteSurjection :=
  mk (g ⁻¹' Set.range φ).ncard

/-- Definitional unfolding of `FiniteSurjection.pullbackObj`. -/
lemma pullbackObj_def {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    pullbackObj g φ = mk (g ⁻¹' Set.range φ).ncard := rfl

/-- Length of `pullbackObj g φ` equals `(g ⁻¹' Set.range φ).ncard`. -/
lemma pullbackObj_len {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    (pullbackObj g φ).len = (g ⁻¹' Set.range φ).ncard := rfl

/-- Bijection between `Fin (pullbackObj g φ).len` and the subtype
`{ i : Fin n.len // g i ∈ Set.range φ }`. -/
noncomputable def pullbackEquiv {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    Fin (pullbackObj g φ).len ≃ { i : Fin n.len // g i ∈ Set.range φ } := by
  let S : Set (Fin n.len) := g ⁻¹' Set.range φ
  let inst : Fintype S := (Set.toFinite S).fintype
  exact (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm

/-- Canonical injective inclusion `ψ : Fin (pullbackObj g φ).len → Fin n.len` from the finite
pullback into `Fin n.len`. -/
noncomputable def pullbackIncl {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    Fin (pullbackObj g φ).len → Fin n.len :=
  fun k ↦ (pullbackEquiv g φ k).1

/-- `pullbackIncl g φ` is injective. -/
theorem injective_pullbackIncl {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    Function.Injective (pullbackIncl g φ) :=
  Subtype.val_injective.comp (pullbackEquiv g φ).injective

/-- The range of `pullbackIncl g φ` is `g ⁻¹' Set.range φ`. -/
@[simp, grind =]
theorem range_pullbackIncl {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    Set.range (pullbackIncl g φ) = g ⁻¹' Set.range φ := by
  ext i
  constructor
  · rintro ⟨k, rfl⟩
    exact (pullbackEquiv g φ k).2
  · intro hi
    exact ⟨(pullbackEquiv g φ).symm ⟨i, hi⟩,
      congrArg Subtype.val ((pullbackEquiv g φ).apply_symm_apply ⟨i, hi⟩)⟩

/-- Canonical map `f : Fin (pullbackObj g φ).len → Y` lifting `g ∘ pullbackIncl g φ` across an
injection `φ : Y → X`. -/
noncomputable def pullbackLift {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) {φ : Y → X} (hφ : Function.Injective φ) :
    Fin (pullbackObj g φ).len → Y :=
  fun k ↦ (Equiv.ofInjective φ hφ).symm ⟨g (pullbackIncl g φ k), (pullbackEquiv g φ k).2⟩

/-- Commutation `φ (pullbackLift g hφ k) = g (pullbackIncl g φ k)`. -/
theorem apply_pullbackLift {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) {φ : Y → X} (hφ : Function.Injective φ)
    (k : Fin (pullbackObj g φ).len) :
    φ (pullbackLift g hφ k) = g (pullbackIncl g φ k) :=
  Equiv.apply_ofInjective_symm hφ ⟨g (pullbackIncl g φ k), (pullbackEquiv g φ k).2⟩

/-- Functional square commutation `φ ∘ pullbackLift g hφ = g ∘ pullbackIncl g φ`. -/
theorem comp_pullbackLift {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) {φ : Y → X} (hφ : Function.Injective φ) :
    φ ∘ pullbackLift g hφ = g ∘ pullbackIncl g φ :=
  funext (apply_pullbackLift g hφ)

/-- When `g` is also injective, `pullbackLift g hφ` is injective. -/
theorem injective_pullbackLift {n : FiniteSurjection} {X : Type u} {Y : Type v}
    {g : Fin n.len → X} (hg : Function.Injective g) {φ : Y → X} (hφ : Function.Injective φ) :
    Function.Injective (pullbackLift g hφ) := by
  intro k₁ k₂ hk
  have hval : φ (pullbackLift g hφ k₁) = φ (pullbackLift g hφ k₂) := congrArg φ hk
  rw [apply_pullbackLift g hφ, apply_pullbackLift g hφ] at hval
  exact injective_pullbackIncl g φ (hg hval)

/-- Bijectivity criterion for `pullbackIncl`: the pullback inclusion
`ψ : Fin (pullbackObj g φ).len → Fin n.len` is bijective if and only if
`Set.range g ⊆ Set.range φ`. -/
theorem bijective_pullbackIncl_iff_range_subset {n : FiniteSurjection} {X : Type u} {Y : Type v}
    (g : Fin n.len → X) (φ : Y → X) :
    Function.Bijective (pullbackIncl g φ) ↔ Set.range g ⊆ Set.range φ := by
  refine ⟨fun hbij ↦ ?_, fun hsub ↦ ⟨injective_pullbackIncl g φ, fun i ↦ ?_⟩⟩
  · rw [Set.range_subset_iff]
    intro i
    have hi : i ∈ Set.range (pullbackIncl g φ) := hbij.2 i
    rwa [range_pullbackIncl, Set.mem_preimage] at hi
  · have hi : i ∈ Set.range (pullbackIncl g φ) := by
      rw [range_pullbackIncl, Set.mem_preimage]
      exact hsub (Set.mem_range_self i)
    exact hi

/-- Categorical pullback square in `Type u` constructed from `pullbackObj g φ` via `toType`: for
any `g : Fin n.len → X` and injective `φ : Y → X` (with `X, Y : Type u`), the square of universe
lifted finite sets `toType.obj (pullbackObj g φ)` over `toType.obj n` and `Y` is a pullback in
`Type u`. -/
theorem isPullback_pullbackFin {n : FiniteSurjection} {X Y : Type u}
    (g : Fin n.len → X) {φ : Y → X} (hφ : Function.Injective φ) :
    IsPullback
      (↾fun x : toType.{u}.obj (pullbackObj g φ) ↦ ULift.up (pullbackIncl g φ x.down))
      (↾fun x : toType.{u}.obj (pullbackObj g φ) ↦ pullbackLift g hφ x.down)
      (↾fun i : toType.{u}.obj n ↦ g i.down)
      (↾φ) := by
  let fst : toType.{u}.obj (pullbackObj g φ) ⟶ toType.{u}.obj n :=
    ↾fun x ↦ ULift.up (pullbackIncl g φ x.down)
  let snd : toType.{u}.obj (pullbackObj g φ) ⟶ Y :=
    ↾fun x ↦ pullbackLift g hφ x.down
  let gHom : toType.{u}.obj n ⟶ X := ↾fun i ↦ g i.down
  let φHom : Y ⟶ X := ↾φ
  have w : fst ≫ gHom = snd ≫ φHom := by
    ext ⟨k⟩
    exact (apply_pullbackLift g hφ k).symm
  let c : Limits.PullbackCone gHom φHom := Limits.PullbackCone.mk fst snd w
  refine IsPullback.of_isLimit (c := c) ((Limits.PullbackCone.isLimitEquivBijective c).symm ?_)
  constructor
  · rintro ⟨k₁⟩ ⟨k₂⟩ hk
    have h₁ : pullbackIncl g φ k₁ = pullbackIncl g φ k₂ :=
      congrArg (fun p ↦ p.1.1.down) hk
    exact congrArg ULift.up (injective_pullbackIncl g φ h₁)
  · rintro ⟨⟨⟨i⟩, y⟩, hiy⟩
    change g i = φ y at hiy
    have hi : i ∈ g ⁻¹' Set.range φ := ⟨y, hiy.symm⟩
    let k : Fin (pullbackObj g φ).len := (pullbackEquiv g φ).symm ⟨i, hi⟩
    have hk_incl : pullbackIncl g φ k = i :=
      congrArg Subtype.val ((pullbackEquiv g φ).apply_symm_apply ⟨i, hi⟩)
    have hk_lift : pullbackLift g hφ k = y := by
      apply hφ
      rw [apply_pullbackLift g hφ, hk_incl, hiy]
    refine ⟨ULift.up k, Subtype.ext (Prod.ext ?_ hk_lift)⟩
    exact congrArg ULift.up hk_incl

/-- Finite-cardinal pullback theorem: given `g : Fin n.len → X` injective and
`φ : Y → X` injective in `Type u`, the preimage `{ i : Fin n.len // g i ∈ Set.range φ }` is in
bijection with `Fin m.len` for `m = pullbackObj g φ`, equipped with injective maps
`ψ : Fin m.len → Fin n.len` and `f : Fin m.len → Y` forming a categorical `IsPullback` square in
`Type u` such that `ψ` is bijective iff `Set.range g ⊆ Set.range φ`. -/
theorem pullbackFin {n : FiniteSurjection} {X Y : Type u}
    {g : Fin n.len → X} (hg : Function.Injective g)
    {φ : Y → X} (hφ : Function.Injective φ) :
    ∃ (m : FiniteSurjection)
      (e : Fin m.len ≃ { i : Fin n.len // g i ∈ Set.range φ })
      (ψ : Fin m.len → Fin n.len) (f : Fin m.len → Y),
      (∀ k : Fin m.len, (e k).1 = ψ k) ∧
      Function.Injective ψ ∧
      Function.Injective f ∧
      φ ∘ f = g ∘ ψ ∧
      IsPullback
        (↾fun x : toType.{u}.obj m ↦ ULift.up (ψ x.down))
        (↾fun x : toType.{u}.obj m ↦ f x.down)
        (↾fun i : toType.{u}.obj n ↦ g i.down)
        (↾φ) ∧
      (Function.Bijective ψ ↔ Set.range g ⊆ Set.range φ) :=
  ⟨pullbackObj g φ, pullbackEquiv g φ, pullbackIncl g φ, pullbackLift g hφ,
    fun _ ↦ rfl, injective_pullbackIncl g φ, injective_pullbackLift hg hφ,
    comp_pullbackLift g hφ, isPullback_pullbackFin g hφ,
    bijective_pullbackIncl_iff_range_subset g φ⟩

/-- Pullback of a proper subset along a surjection in `FiniteSurjection` produces a proper
monomorphism on standard finite sets: given `f : m ⟶ n` surjective and an injective non-bijective
map `j : Fin n₀.len → Fin n.len`, its finite-cardinal pullback `ψ : Fin m₀.len → Fin m.len` along
`f` is injective and non-bijective. -/
theorem not_bijective_pullbackIncl_of_surjective {m n n₀ : FiniteSurjection}
    (f : m ⟶ n) {j : Fin n₀.len → Fin n.len}
    (hj : Function.Injective j) (hnotbij : ¬ Function.Bijective j) :
    ¬ Function.Bijective (pullbackIncl (f : Fin m.len → Fin n.len) j) := by
  intro hbij
  have huniv : Set.range (pullbackIncl (f : Fin m.len → Fin n.len) j) = Set.univ :=
    hbij.surjective.range_eq
  rw [range_pullbackIncl] at huniv
  have hne : Set.range j ≠ Set.univ := ((injective_not_bijective_fin_iff j hj).mp hnotbij).2
  exact preimage_ne_univ_of_hom f hne huniv

end ProperMonoAndPullback

end FiniteSurjection

section SoftSpecies

/-- A *soft species* is a functor from the skeletal category `FiniteSurjection` of finite cardinals
and surjections to `Type u`. -/
abbrev SoftSpecies : Type (u + 1) :=
  FiniteSurjection ⥤ Type u

namespace SoftSpecies

/-- The constant soft species taking every finite cardinal `n` to a fixed set `A : Type u`. -/
abbrev const (A : Type u) : SoftSpecies.{u} :=
  (Functor.const FiniteSurjection).obj A

/-- The terminal one-point soft species sending every finite cardinal to `PUnit.{u + 1}`. -/
abbrev unit : SoftSpecies.{u} :=
  const PUnit.{u + 1}

/-- The canonical inclusion soft species `FiniteSurjection.toType` sending `mk n` to
`ULift.{u} (Fin n)`. -/
abbrev inclusion : SoftSpecies.{u} :=
  FiniteSurjection.toType.{u}

/-- `SoftSpecies` is inhabited by the terminal constant soft species `SoftSpecies.unit`. -/
instance instInhabited : Inhabited SoftSpecies.{u} := ⟨unit⟩

/-- Non-vacuity witness: `SoftSpecies.inclusion` takes `mk 0` to an empty type whereas
`SoftSpecies.unit` takes `mk 0` to a nonempty type, hence `SoftSpecies.{u}` is `Nontrivial`. -/
instance instNontrivial : Nontrivial SoftSpecies.{u} where
  exists_pair_ne := ⟨unit, inclusion, fun h ↦ by
    have hobj : unit.{u}.obj (.mk 0) = inclusion.{u}.obj (.mk 0) := congrArg (·.obj (.mk 0)) h
    have hempty : IsEmpty (inclusion.{u}.obj (.mk 0)) := Equiv.ulift.isEmpty
    exact hempty.false (hobj ▸ PUnit.unit)⟩

end SoftSpecies

end SoftSpecies

end Papers.arxiv_2407_21129
