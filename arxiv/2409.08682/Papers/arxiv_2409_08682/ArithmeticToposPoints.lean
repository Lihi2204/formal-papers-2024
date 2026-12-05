module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Sites.Point.Category
public import PaperLib.Algebra.MVAlgebra.DeltaEquivalence
public import Papers.arxiv_2409_08682.LBisemiring
public import Papers.arxiv_2409_08682.GeometricClasses

/-!
# Points of the Arithmetic Topos $\widehat{\mathbb{N}^\times}$

Formalizes Section 4 (`arXiv:2409.08682v1`, `main.tex:435-438, 539-556, 587-605`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): `ArithmeticSite`, `ArithmeticPoint`,
`IsFlatAction`, `FlactCat`, `NonzeroSubgroupQCat`, `flactEquivNonzeroSubgroupQ` (Lemma 4.1),
`NonzeroPerfQCat`, `nonzeroSubgroupQEquivNonzeroPerfQ`, `pointOpEquivNonzeroSubgroupQ` (Thm 4.4),
`pointOpEquivNonzeroPerfQ` (Cor 4.1), `PtQ`, `thetaPtFunctor`, `thetaFlactFunctor` (Cor 4.2). -/

public section
universe w
namespace Papers.arxiv_2409_08682
open CategoryTheory MVAlgebra

/-! ### Section 1: The Arithmetic Topos $\widehat{\mathbb{N}^\times}$ and Flat Actions -/
section ToposAndFlact
/-- Single-object site `SingleObj PNat` associated with the multiplicative monoid `ℕ+`. -/
abbrev ArithmeticSite : Type := CategoryTheory.SingleObj PNat
/-- Presheaf category `(SingleObj PNat)ᵒᵖ ⥤ Type w` modeling $\widehat{\mathbb{N}^\times}$. -/
abbrev ArithmeticPresheaf : Type (w + 1) := ArithmeticSiteᵒᵖ ⥤ Type w
/-- Category of points of the arithmetic topos $\widehat{\mathbb{N}^\times}$. -/
abbrev ArithmeticPoint : Type (w + 1) :=
  GrothendieckTopology.Point.{w} (⊥ : GrothendieckTopology ArithmeticSite)
/-- Flatness predicate for an action `F : SingleObj PNat ⥤ Type w`. -/
@[expose] def IsFlatAction (F : SingleObj PNat ⥤ Type w) : Prop :=
  Nonempty (F.obj (SingleObj.star PNat)) ∧
    (∀ y z : F.obj (SingleObj.star PNat), ∃ (m n : PNat) (w : F.obj (SingleObj.star PNat)),
      F.map m w = y ∧ F.map n w = z) ∧
    (∀ (m n : PNat) (y w : F.obj (SingleObj.star PNat)), F.map m y = w → F.map n y = w →
      ∃ (p : PNat) (z : F.obj (SingleObj.star PNat)), m * p = n * p ∧ F.map p z = y)
theorem isFlatAction_def (F : SingleObj PNat ⥤ Type w) :
    IsFlatAction F = (Nonempty (F.obj (SingleObj.star PNat)) ∧
      (∀ y z : F.obj (SingleObj.star PNat), ∃ (m n : PNat) (w : F.obj (SingleObj.star PNat)),
        F.map m w = y ∧ F.map n w = z) ∧
      (∀ (m n : PNat) (y w : F.obj (SingleObj.star PNat)), F.map m y = w → F.map n y = w →
        ∃ (p : PNat) (z : F.obj (SingleObj.star PNat)), m * p = n * p ∧ F.map p z = y)) := rfl
theorem isFlatAction_iff_isCofiltered (F : SingleObj PNat ⥤ Type w) :
    IsFlatAction F ↔ IsCofiltered F.Elements := by
  refine ⟨fun ⟨hne, h2, h3⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact {
      cone_objs := fun e₁ e₂ ↦ by obtain ⟨m, n, u, hm, hn⟩ := h2 e₁.val e₂.val; exact
        ⟨Functor.elementsMk F _ u, Functor.Elements.homMk m hm,
          Functor.Elements.homMk n hn, trivial⟩
      cone_maps := fun {e₁ e₂} f g ↦ by
        obtain ⟨p, z, hp, hz⟩ := h3 f.hom g.hom e₁.val e₂.val f.map_val g.map_val
        exact ⟨Functor.elementsMk F _ z, Functor.Elements.homMk p hz,
          Functor.Elements.hom_ext <| by
            simp only [Functor.Elements.comp_hom, SingleObj.comp_as_mul]; exact hp⟩
      nonempty := ⟨Functor.elementsMk F _ hne.some⟩ }
  · refine ⟨⟨h.nonempty.some.val⟩, fun y z ↦ ?_, fun m n y w hm hn ↦ ?_⟩
    · let e₁ := Functor.elementsMk F _ y; let e₂ := Functor.elementsMk F _ z
      exact ⟨(IsCofiltered.minToLeft e₁ e₂).hom, (IsCofiltered.minToRight e₁ e₂).hom,
        (IsCofiltered.min e₁ e₂).val, (IsCofiltered.minToLeft e₁ e₂).map_val,
        (IsCofiltered.minToRight e₁ e₂).map_val⟩
    · let fm : Functor.elementsMk F _ y ⟶ Functor.elementsMk F _ w := Functor.Elements.homMk m hm
      let fn : Functor.elementsMk F _ y ⟶ Functor.elementsMk F _ w := Functor.Elements.homMk n hn
      have heq := congrArg Functor.Elements.Hom.hom (IsCofiltered.eq_condition fm fn)
      simp only [Functor.Elements.comp_hom, SingleObj.comp_as_mul] at heq
      exact ⟨_, _, heq, (IsCofiltered.eqHom fm fn).map_val⟩
/-- Category `Flact(ℕ+)` of flat actions `SingleObj PNat ⥤ Type w`. -/
structure FlactCat : Type (w + 1) where
  /-- Construct an object. -/ of ::
  /-- Action functor. -/ functor : SingleObj PNat ⥤ Type w
  /-- Flatness witness. -/ isFlat : IsFlatAction functor
namespace FlactCat
/-- Morphisms in `FlactCat`. -/
@[ext] structure Hom (X Y : FlactCat.{w}) where
  /-- Construct a morphism. -/ mk ::
  /-- Natural transformation. -/ hom' : X.functor ⟶ Y.functor
instance instCategory : Category.{w} FlactCat.{w} where
  Hom := Hom; id X := ⟨𝟙 X.functor⟩; comp f g := ⟨f.hom' ≫ g.hom'⟩
/-- Unwrap underlying natural transformation. -/ abbrev Hom.hom {X Y : FlactCat.{w}}
    (f : X ⟶ Y) : X.functor ⟶ Y.functor := f.hom'
/-- Lift natural transformation. -/ abbrev ofHom {X Y : FlactCat.{w}}
    (f : X.functor ⟶ Y.functor) : X ⟶ Y := ⟨f⟩
@[ext] theorem ext {X Y : FlactCat.{w}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h
@[simp] theorem hom_ofHom {X Y : FlactCat.{w}} (f : X.functor ⟶ Y.functor) :
    (ofHom f).hom = f := rfl
@[simp] theorem id_hom (X : FlactCat.{w}) : Hom.hom (𝟙 X) = 𝟙 X.functor := rfl
@[simp] theorem comp_hom {X Y Z : FlactCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl
end FlactCat
/-- Equivalence between `ArithmeticPoint.{w}` and `FlactCat.{w}ᵒᵖ`. -/
def pointBotEquivFlactOp : ArithmeticPoint.{w} ≌ FlactCat.{w}ᵒᵖ where
  functor := {
    obj := fun Φ ↦ Opposite.op ⟨Φ.fiber,
      (isFlatAction_iff_isCofiltered Φ.fiber).mpr Φ.isCofiltered⟩
    map := fun f ↦ Quiver.Hom.op (FlactCat.ofHom f.hom)
    map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  inverse := {
    obj := fun X ↦
      { fiber := X.unop.functor, initiallySmall := initiallySmall_of_essentiallySmall _,
        isCofiltered := (isFlatAction_iff_isCofiltered X.unop.functor).mp X.unop.isFlat
        jointly_surjective := fun {U} R hR x ↦ by
          obtain rfl : R = ⊤ := (by simpa using hR)
          exact ⟨U, 𝟙 U, by simp, x, by simp⟩ }
    map := fun f ↦ ⟨f.unop.hom⟩, map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    GrothendieckTopology.Point.hom_ext (by simp)
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    Quiver.Hom.unop_inj (FlactCat.ext (by simp))
  functor_unitIso_comp _ := Quiver.Hom.unop_inj (FlactCat.ext (by simp))
/-- Equivalence between `ArithmeticPoint.{w}ᵒᵖ` and `FlactCat.{w}`. -/
def pointOpEquivFlact : ArithmeticPoint.{w}ᵒᵖ ≌ FlactCat.{w} :=
  pointBotEquivFlactOp.op.trans (opOpEquivalence FlactCat.{w})

end ToposAndFlact

/-! ### Section 2: Category $Ab^{\mathbb{Q}}$ of Nontrivial Subgroups of $\mathbb{Q}$ -/
section NonzeroSubgroupQ
/-- Strictly increasing additive group homomorphisms `f : H₁ →+ H₂` between subgroups of `ℚ`. -/
@[ext] structure NonzeroSubgroupQHom (H₁ H₂ : AddSubgroup ℚ) where
  /-- Additive group hom. -/ toAddMonoidHom : H₁ →+ H₂
  /-- Strict monotonicity. -/ strictMono : StrictMono toAddMonoidHom
namespace NonzeroSubgroupQHom
instance instFunLike (H₁ H₂ : AddSubgroup ℚ) : FunLike (NonzeroSubgroupQHom H₁ H₂) H₁ H₂ where
  coe f := f.toAddMonoidHom
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
instance instAddMonoidHomClass (H₁ H₂ : AddSubgroup ℚ) :
    AddMonoidHomClass (NonzeroSubgroupQHom H₁ H₂) H₁ H₂ where
  map_add f := f.toAddMonoidHom.map_add'; map_zero f := f.toAddMonoidHom.map_zero'
@[simp, grind =] theorem toAddMonoidHom_apply {H₁ H₂ : AddSubgroup ℚ}
    (f : NonzeroSubgroupQHom H₁ H₂) (x : H₁) : f.toAddMonoidHom x = f x := rfl
/-- Identity morphism. -/ @[expose] def id (H : AddSubgroup ℚ) :
    NonzeroSubgroupQHom H H := ⟨AddMonoidHom.id H, strictMono_id⟩
@[simp, grind =] theorem id_apply {H : AddSubgroup ℚ} (x : H) : id H x = x := rfl
/-- Composition of morphisms. -/ @[expose] def comp {H₁ H₂ H₃ : AddSubgroup ℚ}
    (g : NonzeroSubgroupQHom H₂ H₃) (f : NonzeroSubgroupQHom H₁ H₂) : NonzeroSubgroupQHom H₁ H₃ :=
  ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, g.strictMono.comp f.strictMono⟩
@[simp, grind =] theorem comp_apply {H₁ H₂ H₃ : AddSubgroup ℚ} (g : NonzeroSubgroupQHom H₂ H₃)
    (f : NonzeroSubgroupQHom H₁ H₂) (x : H₁) : g.comp f x = g (f x) := rfl
theorem map_pos {H₁ H₂ : AddSubgroup ℚ} (f : NonzeroSubgroupQHom H₁ H₂) {x : H₁}
    (hx : (0 : ℚ) < (x : ℚ)) : (0 : ℚ) < (f x : ℚ) := by
  simpa using Subtype.coe_lt_coe.mpr (f.strictMono (show (0 : H₁) < x from hx))
theorem rat_linear_of_ne_zero {H₁ H₂ : AddSubgroup ℚ} (f : H₁ →+ H₂) {x₀ : H₁}
    (hx₀ : (x₀ : ℚ) ≠ 0) (x : H₁) : (f x : ℚ) = ((f x₀ : ℚ) / (x₀ : ℚ)) * (x : ℚ) := by
  let r : ℚ := (x : ℚ) / (x₀ : ℚ)
  have hq : (r.den : ℚ) * (x : ℚ) = (r.num : ℚ) * (x₀ : ℚ) := by
    rw [← div_mul_cancel₀ (x : ℚ) hx₀, ← mul_assoc, mul_comm (r.den : ℚ), Rat.mul_den_eq_num]
  have hx : r.den • x = r.num • x₀ := Subtype.ext <| by
    simpa [AddSubmonoidClass.coe_nsmul, AddSubgroupClass.coe_zsmul] using hq
  have hf : (r.den : ℚ) * (f x : ℚ) = (r.num : ℚ) * (f x₀ : ℚ) := by
    simpa [map_nsmul, map_zsmul, AddSubmonoidClass.coe_nsmul, AddSubgroupClass.coe_zsmul,
      nsmul_eq_mul, zsmul_eq_mul] using congrArg (fun z : H₂ ↦ (z : ℚ)) (congrArg f hx)
  field_simp [hx₀]; exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr r.den_nz)
    (by rw [← mul_assoc, hf, mul_right_comm, ← hq]; ring)
private lemma exists_pos_of_nontrivial (H : AddSubgroup ℚ) [Nontrivial H] :
    ∃ x₀ : H, (0 : ℚ) < (x₀ : ℚ) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne H; rcases lt_trichotomy ((a : ℚ) - b) 0 with h | h | h
  exacts [⟨b - a, sub_pos.mpr (sub_neg.mp h)⟩,
    absurd (Subtype.ext (sub_eq_zero.mp h)) hab, ⟨a - b, h⟩]
private noncomputable def posWitness (H : AddSubgroup ℚ) [Nontrivial H] :
    { x₀ : H // (0 : ℚ) < (x₀ : ℚ) } := ⟨_, (exists_pos_of_nontrivial H).choose_spec⟩
theorem strictMono_iff_monotone_ne_zero {H₁ H₂ : AddSubgroup ℚ} [Nontrivial H₁]
    (f : H₁ →+ H₂) : StrictMono f ↔ Monotone f ∧ f ≠ 0 := by
  refine ⟨fun hs ↦ ⟨hs.monotone, fun h0 ↦ lt_irrefl (0 : H₂) ?_⟩, fun ⟨hm, hne⟩ a b hab ↦ ?_⟩
  · have hlt := hs (show (0 : H₁) < (posWitness H₁).1 from (posWitness H₁).2); rwa [h0] at hlt
  · obtain ⟨y, hy⟩ : ∃ y : H₁, f y ≠ 0 := by by_contra! h; exact hne (AddMonoidHom.ext h)
    have hy0 : (y : ℚ) ≠ 0 :=
      fun h ↦ hy (Subtype.ext (h.trans (ZeroMemClass.coe_zero H₁).symm) ▸ map_zero f)
    have hc : 0 < (f y : ℚ) / (y : ℚ) := lt_of_le_of_ne (by
      rcases lt_or_gt_of_ne hy0 with h | h
      · have hle : f y ≤ 0 := map_zero f ▸ hm (show y ≤ 0 from h.le)
        exact div_nonneg_of_nonpos (show (f y : ℚ) ≤ 0 from hle) h.le
      · have hle : 0 ≤ f y := map_zero f ▸ hm (show 0 ≤ y from h.le)
        exact div_nonneg (show 0 ≤ (f y : ℚ) from hle) h.le)
      (div_ne_zero (fun h ↦ hy (Subtype.ext h)) hy0).symm
    refine Subtype.coe_lt_coe.mp ?_; change ((f a : H₂) : ℚ) < ((f b : H₂) : ℚ)
    rw [rat_linear_of_ne_zero f hy0 a, rat_linear_of_ne_zero f hy0 b]
    exact mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr hab) hc
/-- Construct `NonzeroSubgroupQHom` by scaling with `c > 0`. -/
@[expose] def ofScale (H₁ H₂ : AddSubgroup ℚ) (c : ℚ) (hc : 0 < c)
    (hmem : ∀ x ∈ H₁, c * x ∈ H₂) : NonzeroSubgroupQHom H₁ H₂ where
  toAddMonoidHom := {
    toFun := fun x ↦ ⟨c * (x : ℚ), hmem x x.2⟩, map_zero' := Subtype.ext (mul_zero c),
    map_add' := fun x y ↦ Subtype.ext (mul_add c (x : ℚ) (y : ℚ)) }
  strictMono := fun _ _ h ↦
    Subtype.coe_lt_coe.mp (mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.mpr h) hc)
@[simp, grind =] theorem ofScale_apply {H₁ H₂ : AddSubgroup ℚ} (c : ℚ) (hc : 0 < c)
    (hmem : ∀ x ∈ H₁, c * x ∈ H₂) (x : H₁) : (ofScale H₁ H₂ c hc hmem x : ℚ) = c * (x : ℚ) := rfl
/-- Bijection between `NonzeroSubgroupQHom H₁ H₂` and positive rational scalars. -/
noncomputable def equivPosScale (H₁ H₂ : AddSubgroup ℚ) [Nontrivial H₁] :
    NonzeroSubgroupQHom H₁ H₂ ≃ { c : ℚ // 0 < c ∧ ∀ x ∈ H₁, c * x ∈ H₂ } where
  toFun f := ⟨(f (posWitness H₁).1 : ℚ) / ((posWitness H₁).1 : ℚ),
    div_pos (f.map_pos (posWitness H₁).2) (posWitness H₁).2, fun q hq ↦
    (rat_linear_of_ne_zero f.toAddMonoidHom (posWitness H₁).2.ne' ⟨q, hq⟩) ▸ (f ⟨q, hq⟩).2⟩
  invFun c := ofScale H₁ H₂ c.1 c.2.1 c.2.2
  left_inv f := DFunLike.ext _ _ fun x ↦
    Subtype.ext (rat_linear_of_ne_zero f.toAddMonoidHom (posWitness H₁).2.ne' x).symm
  right_inv c := Subtype.ext (mul_div_cancel_right₀ c.1 (posWitness H₁).2.ne')
end NonzeroSubgroupQHom
/-- Category `Ab^ℚ` of nontrivial additive subgroups of `ℚ` with strictly increasing homs. -/
structure NonzeroSubgroupQCat : Type where
  /-- Construct an object. -/ of ::
  /-- Underlying subgroup of `ℚ`. -/ subgroup : AddSubgroup ℚ
  /-- Nontriviality witness. -/ nontrivial : Nontrivial subgroup
namespace NonzeroSubgroupQCat
instance instCoeSort : CoeSort NonzeroSubgroupQCat Type := ⟨fun H ↦ H.subgroup⟩
instance instNontrivial (H : NonzeroSubgroupQCat) : Nontrivial H := H.nontrivial
/-- Morphisms in `NonzeroSubgroupQCat`. -/
@[ext] structure Hom (X Y : NonzeroSubgroupQCat) where
  /-- Construct a morphism. -/ mk ::
  /-- Underlying `NonzeroSubgroupQHom`. -/ hom' : NonzeroSubgroupQHom X.subgroup Y.subgroup
instance instSmallCategory : SmallCategory NonzeroSubgroupQCat where
  Hom := Hom; id X := ⟨NonzeroSubgroupQHom.id X.subgroup⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
instance instConcreteCategory : ConcreteCategory NonzeroSubgroupQCat
    (fun X Y ↦ NonzeroSubgroupQHom X.subgroup Y.subgroup) where hom f := f.hom'; ofHom f := ⟨f⟩
/-- Unwrap `NonzeroSubgroupQHom`. -/ abbrev Hom.hom {X Y : NonzeroSubgroupQCat} (f : X ⟶ Y) :
    NonzeroSubgroupQHom X.subgroup Y.subgroup := f.hom'
/-- Lift `NonzeroSubgroupQHom`. -/ abbrev ofHom {X Y : NonzeroSubgroupQCat}
    (f : NonzeroSubgroupQHom X.subgroup Y.subgroup) : X ⟶ Y := ⟨f⟩
@[ext] theorem ext {X Y : NonzeroSubgroupQCat} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) :
    f = g := Hom.ext (DFunLike.ext _ _ h)
@[simp] theorem hom_ofHom {X Y : NonzeroSubgroupQCat}
    (f : NonzeroSubgroupQHom X.subgroup Y.subgroup) : (ofHom f).hom = f := rfl
@[simp] theorem id_hom (X : NonzeroSubgroupQCat) :
    Hom.hom (𝟙 X) = NonzeroSubgroupQHom.id X.subgroup := rfl
@[simp] theorem comp_hom {X Y Z : NonzeroSubgroupQCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
end NonzeroSubgroupQCat

end NonzeroSubgroupQ

/-! ### Section 3: Lemma 4.1 — Equivalence `Flact(ℕ+) ≌ Ab^ℚ` -/
section Lemma41
private abbrev star : ArithmeticSite := SingleObj.star PNat
private abbrev StarObj (F : FlactCat.{0}) : Type := F.functor.obj star
/-- Chosen basepoint `x₀ : F.obj (SingleObj.star PNat)` of `F : FlactCat.{0}`. -/
noncomputable def flactBase (F : FlactCat.{0}) : F.functor.obj (SingleObj.star PNat) :=
  Classical.choice F.isFlat.1
private lemma flact_map_one (F : FlactCat.{0}) (x : StarObj F) :
    F.functor.map (X := star) (Y := star) (1 : PNat) x = x :=
  congrArg (fun φ ↦ φ x) (F.functor.map_id star)
private lemma flact_map_mul (F : FlactCat.{0}) (m n : PNat) (x : StarObj F) :
    F.functor.map (X := star) (Y := star) (m * n) x =
      F.functor.map (X := star) (Y := star) m (F.functor.map (X := star) (Y := star) n x) := by
  rw [← SingleObj.comp_as_mul PNat n m, F.functor.map_comp, types_comp_apply]
private lemma flact_ratio_unique (F : FlactCat.{0}) {x y w₁ w₂ : StarObj F} {m₁ n₁ m₂ n₂ : PNat}
    (hm₁ : F.functor.map m₁ w₁ = x) (hn₁ : F.functor.map n₁ w₁ = y)
    (hm₂ : F.functor.map m₂ w₂ = x) (hn₂ : F.functor.map n₂ w₂ = y) : m₁ * n₂ = m₂ * n₁ := by
  obtain ⟨a, b, u, ha, hb⟩ := F.isFlat.2.1 w₁ w₂
  obtain ⟨_, _, hp, _⟩ := F.isFlat.2.2 (m₁ * a) (m₂ * b) u x
    (by rw [flact_map_mul, ha, hm₁]) (by rw [flact_map_mul, hb, hm₂])
  obtain ⟨_, _, hq, _⟩ := F.isFlat.2.2 (n₁ * a) (n₂ * b) u y
    (by rw [flact_map_mul, ha, hn₁]) (by rw [flact_map_mul, hb, hn₂])
  exact mul_right_cancel (b := a * b) <| by rw [mul_mul_mul_comm, mul_right_cancel hp,
    ← mul_right_cancel hq, mul_mul_mul_comm, mul_comm b a]
/-- Rational coordinate `flactToRat F x` relative to `flactBase F`. -/
noncomputable def flactToRat (F : FlactCat.{0}) (x : F.functor.obj (SingleObj.star PNat)) : ℚ :=
  let h := F.isFlat.2.1 x (flactBase F); (h.choose : ℚ) / (h.choose_spec.choose : ℚ)
theorem flactToRat_eq_div (F : FlactCat.{0}) {x w : F.functor.obj (SingleObj.star PNat)}
    {m n : PNat} (hm : F.functor.map m w = x) (hn : F.functor.map n w = flactBase F) :
    flactToRat F x = (m : ℚ) / (n : ℚ) := by
  let h := F.isFlat.2.1 x (flactBase F)
  have hmn := flact_ratio_unique F h.choose_spec.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.choose_spec.2 hm hn
  change (h.choose : ℚ) / (h.choose_spec.choose : ℚ) = (m : ℚ) / (n : ℚ)
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr h.choose_spec.choose.pos.ne')
    (Nat.cast_ne_zero.mpr n.pos.ne')]; exact_mod_cast congrArg PNat.val hmn
theorem flactToRat_pos (F : FlactCat.{0}) (x : F.functor.obj (SingleObj.star PNat)) :
    0 < flactToRat F x := by
  obtain ⟨m, n, _, hm, hn⟩ := F.isFlat.2.1 x (flactBase F); rw [flactToRat_eq_div F hm hn]
  exact div_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr n.pos)
@[simp] theorem flactToRat_base (F : FlactCat.{0}) : flactToRat F (flactBase F) = 1 := by
  simpa using flactToRat_eq_div F (flact_map_one F (flactBase F)) (flact_map_one F (flactBase F))
theorem flactToRat_injective (F : FlactCat.{0}) : Function.Injective (flactToRat F) := by
  intro x y hxy
  obtain ⟨m₁, n₁, w₁, hm₁, hn₁⟩ := F.isFlat.2.1 x (flactBase F)
  obtain ⟨m₂, n₂, w₂, hm₂, hn₂⟩ := F.isFlat.2.1 y (flactBase F)
  obtain ⟨a, b, u, ha, hb⟩ := F.isFlat.2.1 w₁ w₂
  obtain ⟨_, _, hp, _⟩ := F.isFlat.2.2 (n₁ * a) (n₂ * b) u (flactBase F)
    (by rw [flact_map_mul, ha, hn₁]) (by rw [flact_map_mul, hb, hn₂])
  rw [flactToRat_eq_div F hm₁ hn₁, flactToRat_eq_div F hm₂ hn₂, div_eq_div_iff
    (Nat.cast_ne_zero.mpr n₁.pos.ne') (Nat.cast_ne_zero.mpr n₂.pos.ne')] at hxy
  have hmn : m₁ * n₂ = m₂ * n₁ := PNat.coe_inj.mp (by exact_mod_cast hxy)
  have hmab : m₁ * a = m₂ * b := mul_right_cancel (b := n₂) <| by
    rw [mul_right_comm, hmn, mul_assoc, mul_right_cancel hp, mul_comm n₂ b, ← mul_assoc]
  rw [← hm₁, ← ha, ← flact_map_mul, hmab, flact_map_mul, hb, hm₂]
theorem flactToRat_map (F : FlactCat.{0}) (m : PNat) (x : F.functor.obj (SingleObj.star PNat)) :
    flactToRat F (F.functor.map m x) = (m : ℚ) * flactToRat F x := by
  obtain ⟨a, b, w, ha, hb⟩ := F.isFlat.2.1 x (flactBase F)
  rw [flactToRat_eq_div F (m := m * a) (n := b) (by rw [flact_map_mul, ha]) hb,
    flactToRat_eq_div F ha hb]; push_cast [PNat.mul_coe]; ring
/-- Canonical addition `y + z := (m + n) • w` on a flat action `F : FlactCat.{0}`. -/
noncomputable def flactAdd (F : FlactCat.{0}) (y z : F.functor.obj (SingleObj.star PNat)) :
    F.functor.obj (SingleObj.star PNat) :=
  let h := F.isFlat.2.1 y z
  F.functor.map (h.choose + h.choose_spec.choose) h.choose_spec.choose_spec.choose
theorem flactToRat_flactAdd (F : FlactCat.{0}) (y z : F.functor.obj (SingleObj.star PNat)) :
    flactToRat F (flactAdd F y z) = flactToRat F y + flactToRat F z := by
  let h := F.isFlat.2.1 y z; have hs := h.choose_spec.choose_spec.choose_spec
  have hy := flactToRat_map F h.choose h.choose_spec.choose_spec.choose
  have hz := flactToRat_map F h.choose_spec.choose h.choose_spec.choose_spec.choose
  rw [hs.1] at hy; rw [hs.2] at hz; rw [flactAdd, flactToRat_map, hy, hz]
  push_cast [PNat.add_coe]; ring
theorem flactAdd_eq (F : FlactCat.{0}) {y z w : F.functor.obj (SingleObj.star PNat)}
    {m n : PNat} (hm : F.functor.map m w = y) (hn : F.functor.map n w = z) :
    flactAdd F y z = F.functor.map (m + n) w := flactToRat_injective F <| by
  rw [flactToRat_flactAdd, ← hm, ← hn, flactToRat_map, flactToRat_map, flactToRat_map]
  push_cast [PNat.add_coe]; ring
private lemma flactToRat_sub_mem (F : FlactCat.{0}) (x y : StarObj F) :
    flactToRat F x - flactToRat F y = 0 ∨ (∃ z, flactToRat F x - flactToRat F y =
      flactToRat F z) ∨ (∃ z, flactToRat F x - flactToRat F y = -flactToRat F z) := by
  obtain ⟨m, n, w, rfl, rfl⟩ := F.isFlat.2.1 x y
  have hd {a b : PNat} (h : (a : ℕ) < b) : ∃ z, flactToRat F (F.functor.map b w) -
      flactToRat F (F.functor.map a w) = flactToRat F z := by
    let k : PNat := ⟨(b : ℕ) - a, Nat.sub_pos_of_lt h⟩
    refine ⟨F.functor.map (X := star) (Y := star) k w, ?_⟩
    rw [flactToRat_map F b w, flactToRat_map F a w, flactToRat_map F k w, show (k : ℚ) =
      (b : ℚ) - a from by change (((b : ℕ) - a : ℕ) : ℚ) = _; exact Nat.cast_sub h.le]; ring
  rcases lt_trichotomy (m : ℕ) n with h | h | h
  exacts [Or.inr (Or.inr ((hd h).elim fun z hz ↦ ⟨z, by linarith⟩)),
    Or.inl (by rw [PNat.coe_inj.mp h, sub_self]), Or.inr (Or.inl (hd h))]
/-- Additive subgroup of `ℚ` generated by `flactToRat F`. -/
noncomputable def ratSubgroupOfFlact (F : FlactCat.{0}) : AddSubgroup ℚ where
  carrier := { q : ℚ | q = 0 ∨ (∃ x, q = flactToRat F x) ∨ (∃ x, q = -flactToRat F x) }
  zero_mem' := Or.inl rfl
  neg_mem' {q} hq := by rcases hq with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> simp
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · simpa using hb
    · rcases hb with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inr (Or.inl ⟨x, add_zero _⟩),
        Or.inr (Or.inl ⟨flactAdd F x y, (flactToRat_flactAdd F x y).symm⟩),
        (by rw [← sub_eq_add_neg]; exact flactToRat_sub_mem F x y)]
    · rcases hb with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inr (Or.inr ⟨x, add_zero _⟩),
        (by rw [neg_add_eq_sub]; exact flactToRat_sub_mem F y x),
        Or.inr (Or.inr ⟨flactAdd F x y, (by rw [flactToRat_flactAdd]; ring)⟩)]
theorem mem_ratSubgroupOfFlact_pos_iff (F : FlactCat.{0}) {q : ℚ} :
    q ∈ ratSubgroupOfFlact F ∧ 0 < q ↔ ∃ x, flactToRat F x = q := by
  refine ⟨fun ⟨hq, hpos⟩ ↦ ?_, fun ⟨x, hx⟩ ↦
    ⟨Or.inr (Or.inl ⟨x, hx.symm⟩), hx ▸ flactToRat_pos F x⟩⟩
  rcases hq with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
  exacts [absurd hpos (lt_irrefl 0), ⟨x, rfl⟩,
    absurd hpos (not_lt_of_gt (neg_lt_zero.mpr (flactToRat_pos F x)))]
private lemma nontrivial_ratSubgroupOfFlact (F : FlactCat.{0}) :
    Nontrivial (ratSubgroupOfFlact F) :=
  ⟨⟨⟨1, Or.inr (Or.inl ⟨flactBase F, (flactToRat_base F).symm⟩)⟩, 0,
    fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩
theorem flactToRat_natTrans_apply {F₁ F₂ : FlactCat.{0}} (φ : F₁ ⟶ F₂)
    (x : F₁.functor.obj (SingleObj.star PNat)) :
    flactToRat F₂ (φ.hom.app (SingleObj.star PNat) x) =
      flactToRat F₂ (φ.hom.app (SingleObj.star PNat) (flactBase F₁)) * flactToRat F₁ x := by
  obtain ⟨m, n, w, hm, hn⟩ := F₁.isFlat.2.1 x (flactBase F₁)
  let y₀ := φ.hom.app star (flactBase F₁)
  obtain ⟨a, b, u, ha, hb⟩ := F₂.isFlat.2.1 y₀ _; obtain ⟨c, d, v, hc, hd⟩ := F₂.isFlat.2.1 _ u
  have hnat (k : PNat) {z : StarObj F₁} (hk : F₁.functor.map k w = z) :
      F₂.functor.map (k * c) v = φ.hom.app star z := by
    rw [flact_map_mul, hc, ← ConcreteCategory.comp_apply,
      ← φ.hom.naturality (k : star ⟶ star), ConcreteCategory.comp_apply, hk]
  obtain ⟨_, _, hp, _⟩ := F₂.isFlat.2.2 (n * c) (a * d) v y₀
    (hnat n hn) (by rw [flact_map_mul, hd, ha])
  rw [flactToRat_eq_div F₂ (hnat m hm) (by rw [flact_map_mul, hd, hb]),
    flactToRat_eq_div F₂ ha hb, flactToRat_eq_div F₁ hm hn]
  have hq : (n : ℚ) * c = a * d := by exact_mod_cast congrArg PNat.val (mul_right_cancel hp)
  push_cast [PNat.mul_coe]; field_simp [n.pos.ne', b.pos.ne', d.pos.ne']
  rw [mul_comm (c : ℚ) n, hq, mul_comm]
/-- Forward functor `FlactCat.{0} ⥤ NonzeroSubgroupQCat`. -/
noncomputable def flactToNonzeroSubgroupQ : FlactCat.{0} ⥤ NonzeroSubgroupQCat where
  obj F := ⟨ratSubgroupOfFlact F, nontrivial_ratSubgroupOfFlact F⟩
  map {F₁ F₂} φ := NonzeroSubgroupQCat.ofHom (NonzeroSubgroupQHom.ofScale _ _
      (flactToRat F₂ (φ.hom.app star (flactBase F₁))) (flactToRat_pos F₂ _) fun q hq ↦ by
    rcases hq with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · rw [mul_zero]; exact (ratSubgroupOfFlact F₂).zero_mem
    · rw [← flactToRat_natTrans_apply φ x]; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · rw [mul_neg, ← flactToRat_natTrans_apply φ x]; exact Or.inr (Or.inr ⟨_, rfl⟩))
  map_id F := NonzeroSubgroupQCat.ext fun q ↦ Subtype.ext <| by
    change flactToRat F (flactBase F) * (q : ℚ) = (q : ℚ); rw [flactToRat_base, one_mul]
  map_comp {F₁ F₂ F₃} φ ψ := NonzeroSubgroupQCat.ext fun q ↦ Subtype.ext <| by
    change flactToRat F₃ (ψ.hom.app star (φ.hom.app star (flactBase F₁))) * (q : ℚ) =
      flactToRat F₃ (ψ.hom.app star (flactBase F₂)) *
        (flactToRat F₂ (φ.hom.app star (flactBase F₁)) * (q : ℚ))
    rw [flactToRat_natTrans_apply ψ (φ.hom.app star (flactBase F₁)), mul_assoc]
/-- Positive cone `{ q : H.subgroup // 0 < (q : ℚ) }` of a nontrivial subgroup `H ≤ ℚ`. -/
abbrev PosSubgroup (H : NonzeroSubgroupQCat) : Type := { q : H.subgroup // (0 : ℚ) < (q : ℚ) }
/-- Multiplicative action `SingleObj PNat ⥤ Type` on `PosSubgroup H` (`n • q = (n : ℕ) • q`). -/
@[expose] def posSubgroupAction (H : NonzeroSubgroupQCat) : SingleObj PNat ⥤ Type where
  obj _ := PosSubgroup H
  map {X Y} (m : X ⟶ Y) := TypeCat.ofHom fun q : PosSubgroup H ↦ ⟨((m : PNat) : ℕ) • q.1, by
    simpa [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using
      mul_pos (Nat.cast_pos.mpr (m : PNat).pos) q.2⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun q : PosSubgroup H ↦ Subtype.ext <| by
    simp only [types_id_apply]; exact one_nsmul q.1
  map_comp {X Y Z} (m : X ⟶ Y) (n : Y ⟶ Z) := ConcreteCategory.hom_ext _ _
    fun q : PosSubgroup H ↦ Subtype.ext <| by
      simp only [types_comp_apply]
      change (((m ≫ n : PNat) : ℕ) • q.1 : H.subgroup) =
        ((n : PNat) : ℕ) • (((m : PNat) : ℕ) • q.1)
      rw [SingleObj.comp_as_mul PNat m n, PNat.mul_coe, mul_comm, mul_nsmul]
private lemma posSubgroup_nsmul_coe (H : NonzeroSubgroupQCat) (m : PNat) (q : PosSubgroup H) :
    (((posSubgroupAction H).map (X := star) (Y := star) m q).1 : ℚ) = (m : ℚ) * (q.1 : ℚ) := by
  change (((m : ℕ) • q.1 : H.subgroup) : ℚ) = _; simp [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
private lemma posSubgroup_nsmul_eq {H : NonzeroSubgroupQCat} {m : PNat} {w y : PosSubgroup H}
    (h : ((m : ℕ) : ℚ) * (w.1 : ℚ) = (y.1 : ℚ)) :
    (posSubgroupAction H).map (X := star) (Y := star) m w = y := Subtype.ext <| Subtype.ext <| by
  change (((m : ℕ) • w.1 : H.subgroup) : ℚ) = _
  simpa [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using h
theorem isFlatAction_posSubgroup (H : NonzeroSubgroupQCat) :
    IsFlatAction (posSubgroupAction H) := by
  refine ⟨(NonzeroSubgroupQHom.exists_pos_of_nontrivial H.subgroup).elim fun x₀ hx₀ ↦
      ⟨⟨x₀, hx₀⟩⟩, fun (y z : PosSubgroup H) ↦ ?_, fun m n (y w : PosSubgroup H) hm hn ↦ ?_⟩
  · let r : ℚ := (y.1 : ℚ) / (z.1 : ℚ); let a := r.num.natAbs; let b := r.den
    have hnp : 0 < r.num := Rat.num_pos.mpr (div_pos y.2 z.2)
    have ha : 0 < a := Int.natAbs_pos.mpr hnp.ne'; have hb : 0 < b := r.den_nz.bot_lt
    let u := Nat.gcdA a b; let v := Nat.gcdB a b
    have hbez : (u : ℚ) * a + (v : ℚ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab a b; rw [r.reduced, Nat.cast_one] at h
      exact_mod_cast (by linarith : (u : ℤ) * a + v * b = 1)
    have hcr : (b : ℚ) * (y.1 : ℚ) = (a : ℚ) * (z.1 : ℚ) := by
      rw [← Int.cast_natCast a, show (a : ℤ) = r.num from Int.natAbs_of_nonneg hnp.le, show
        (b : ℚ) * y.1 = b * (r * z.1) by simp [r, div_mul_cancel₀ _ z.2.ne'], ← mul_assoc,
        mul_comm (b : ℚ) r, Rat.mul_den_eq_num]
    let w₀ : H.subgroup := u • y.1 + v • z.1
    have hbw : (b : ℚ) * (w₀ : ℚ) = (z.1 : ℚ) := by
      simp only [w₀, AddSubgroup.coe_add, AddSubgroupClass.coe_zsmul, zsmul_eq_mul]
      rw [mul_add, mul_left_comm (b : ℚ) (u : ℚ), hcr, show (u : ℚ) * ((a : ℚ) * z.1) +
        b * (v * z.1) = ((u : ℚ) * a + v * b) * z.1 by ring, hbez, one_mul]
    have haw : (a : ℚ) * (w₀ : ℚ) = (y.1 : ℚ) := mul_left_cancel₀ (Nat.cast_pos.mpr hb).ne' <|
      by rw [mul_left_comm, hbw, hcr]
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨w₀, (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hb)).mp
      (hbw.symm ▸ z.2)⟩, posSubgroup_nsmul_eq haw, posSubgroup_nsmul_eq hbw⟩
  · have hk (k : PNat) (hk : (posSubgroupAction H).map k y = w) : (k : ℚ) * y.1 = w.1 :=
      (posSubgroup_nsmul_coe H k y).symm.trans (congrArg (fun q : PosSubgroup H ↦ (q.1 : ℚ)) hk)
    obtain rfl : m = n := PNat.coe_inj.mp (by
      exact_mod_cast mul_right_cancel₀ y.2.ne' ((hk m hm).trans (hk n hn).symm))
    exact ⟨1, y, rfl, Subtype.ext (one_nsmul y.1)⟩
/-- Inverse functor `NonzeroSubgroupQCat ⥤ FlactCat.{0}`. -/
@[expose] def nonzeroSubgroupQToFlact : NonzeroSubgroupQCat ⥤ FlactCat.{0} where
  obj H := ⟨posSubgroupAction H, isFlatAction_posSubgroup H⟩
  map {X Y} f := FlactCat.ofHom {
    app := fun _ ↦ TypeCat.ofHom fun q : PosSubgroup X ↦ ⟨f.hom q.1, f.hom.map_pos q.2⟩
    naturality := fun _ _ m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ Subtype.ext <| by
      simp only [types_comp_apply]; exact map_nsmul f.hom ((m : PNat) : ℕ) q.1 }
  map_id _ := FlactCat.ext (by ext _ q; rfl)
  map_comp _ _ := FlactCat.ext (by ext _ q; rfl)
private noncomputable def posSubgroupBase (H : NonzeroSubgroupQCat) : PosSubgroup H :=
  flactBase (nonzeroSubgroupQToFlact.obj H)
private lemma flactToRat_posSubgroupAction (H : NonzeroSubgroupQCat) (q : PosSubgroup H) :
    flactToRat (nonzeroSubgroupQToFlact.obj H) q = (q.1 : ℚ) / ((posSubgroupBase H).1 : ℚ) := by
  let F := nonzeroSubgroupQToFlact.obj H
  obtain ⟨m, n, (w : PosSubgroup H), hm, hn⟩ := F.isFlat.2.1 q (posSubgroupBase H)
  have hk (k : PNat) {z : PosSubgroup H} (hk : F.functor.map k w = z) : (k : ℚ) * w.1 = z.1 :=
    (posSubgroup_nsmul_coe H k w).symm.trans (congrArg (fun u : PosSubgroup H ↦ (u.1 : ℚ)) hk)
  rw [flactToRat_eq_div F hm hn, ← hk m hm, ← hk n hn]
  field_simp [w.2.ne', (Nat.cast_pos.mpr n.pos).ne']
private lemma ratSubgroupOfFlact_posSubgroup_mem_iff (H : NonzeroSubgroupQCat) (r : ℚ) :
    r ∈ ratSubgroupOfFlact (nonzeroSubgroupQToFlact.obj H) ↔
      r * ((posSubgroupBase H).1 : ℚ) ∈ H.subgroup := by
  refine ⟨fun hr ↦ ?_, fun hmem ↦ ?_⟩
  · rcases hr with rfl | ⟨(q : PosSubgroup H), rfl⟩ | ⟨(q : PosSubgroup H), rfl⟩
    · rw [zero_mul]; exact H.subgroup.zero_mem
    · rw [flactToRat_posSubgroupAction, div_mul_cancel₀ _ (posSubgroupBase H).2.ne']; exact q.1.2
    · rw [neg_mul, flactToRat_posSubgroupAction, div_mul_cancel₀ _ (posSubgroupBase H).2.ne']
      exact H.subgroup.neg_mem q.1.2
  · rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · exact Or.inr (Or.inr ⟨⟨⟨-(r * ((posSubgroupBase H).1 : ℚ)), H.subgroup.neg_mem hmem⟩,
        neg_pos.mpr (mul_neg_of_neg_of_pos hneg (posSubgroupBase H).2)⟩,
        by rw [flactToRat_posSubgroupAction]; field_simp [(posSubgroupBase H).2.ne']⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨⟨⟨r * ((posSubgroupBase H).1 : ℚ), hmem⟩, mul_pos hpos
        (posSubgroupBase H).2⟩,
        by rw [flactToRat_posSubgroupAction]; field_simp [(posSubgroupBase H).2.ne']⟩)
private noncomputable def flactUnitFwdMap (F : FlactCat.{0}) (x : StarObj F) :
    PosSubgroup (flactToNonzeroSubgroupQ.obj F) :=
  ⟨⟨flactToRat F x, Or.inr (Or.inl ⟨x, rfl⟩)⟩, flactToRat_pos F x⟩
private noncomputable def flactUnitBwdMap (F : FlactCat.{0})
    (q : PosSubgroup (flactToNonzeroSubgroupQ.obj F)) : StarObj F :=
  ((mem_ratSubgroupOfFlact_pos_iff F).mp ⟨q.1.2, q.2⟩).choose
private lemma flactToRat_flactUnitBwdMap (F : FlactCat.{0})
    (q : PosSubgroup (flactToNonzeroSubgroupQ.obj F)) :
    flactToRat F (flactUnitBwdMap F q) = (q.1 : ℚ) :=
  ((mem_ratSubgroupOfFlact_pos_iff F).mp ⟨q.1.2, q.2⟩).choose_spec

/-- **Lemma 4.1 (`arXiv:2409.08682v1`, `main.tex:600-601`)**: Equivalence `Flact(ℕ+) ≌ Ab^ℚ`. -/
noncomputable def flactEquivNonzeroSubgroupQ : FlactCat.{0} ≌ NonzeroSubgroupQCat where
  functor := flactToNonzeroSubgroupQ
  inverse := nonzeroSubgroupQToFlact
  unitIso := NatIso.ofComponents (fun F ↦
      ⟨FlactCat.ofHom {
          app := fun _ ↦ TypeCat.ofHom (flactUnitFwdMap F)
          naturality := fun X Y m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
            cases X; cases Y; simp only [types_comp_apply]; refine Subtype.ext <| Subtype.ext ?_
            change flactToRat F (F.functor.map m x) =
              (((posSubgroupAction _).map m (flactUnitFwdMap F x)).1 : ℚ)
            rw [flactToRat_map, posSubgroup_nsmul_coe]; rfl },
        FlactCat.ofHom {
          app := fun _ ↦ TypeCat.ofHom (flactUnitBwdMap F)
          naturality := fun X Y m ↦ ConcreteCategory.hom_ext _ _ fun q ↦ by
            cases X; cases Y; simp only [types_comp_apply]; refine (flactToRat_injective F ?_).symm
            let mq : PosSubgroup (flactToNonzeroSubgroupQ.obj F) :=
              (nonzeroSubgroupQToFlact.obj (flactToNonzeroSubgroupQ.obj F)).functor.map m q
            change flactToRat F (F.functor.map (m : PNat) (flactUnitBwdMap F q)) =
              flactToRat F (flactUnitBwdMap F mq)
            rw [flactToRat_map, flactToRat_flactUnitBwdMap F q, flactToRat_flactUnitBwdMap F mq]
            exact (posSubgroup_nsmul_coe _ m q).symm },
        FlactCat.ext <| NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          flactToRat_injective F (flactToRat_flactUnitBwdMap F (flactUnitFwdMap F x)),
        FlactCat.ext <| NatTrans.ext <| funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun q ↦
          Subtype.ext (Subtype.ext (flactToRat_flactUnitBwdMap F q))⟩)
    (fun {F₁ F₂} φ ↦ FlactCat.ext <| NatTrans.ext <| funext fun X ↦ by
      cases X; exact ConcreteCategory.hom_ext _ _ fun y ↦
        Subtype.ext <| Subtype.ext <| flactToRat_natTrans_apply φ y)
  counitIso := NatIso.ofComponents (fun H ↦
      ⟨NonzeroSubgroupQCat.ofHom (NonzeroSubgroupQHom.ofScale _ _ ((posSubgroupBase H).1 : ℚ)
          (posSubgroupBase H).2 fun r hr ↦ mul_comm r ((posSubgroupBase H).1 : ℚ) ▸
            (ratSubgroupOfFlact_posSubgroup_mem_iff H r).mp hr),
        NonzeroSubgroupQCat.ofHom (NonzeroSubgroupQHom.ofScale _ _ ((posSubgroupBase H).1 : ℚ)⁻¹
          (inv_pos.mpr (posSubgroupBase H).2) fun y hy ↦
            (ratSubgroupOfFlact_posSubgroup_mem_iff H _).mpr <| by
              rw [mul_right_comm, inv_mul_cancel₀ (posSubgroupBase H).2.ne', one_mul]; exact hy),
        NonzeroSubgroupQCat.ext fun r ↦ Subtype.ext
          (inv_mul_cancel_left₀ (posSubgroupBase H).2.ne' (r : ℚ)),
        NonzeroSubgroupQCat.ext fun y ↦ Subtype.ext
          (mul_inv_cancel_left₀ (posSubgroupBase H).2.ne' (y : ℚ))⟩)
    (fun {H₁ H₂} f ↦ NonzeroSubgroupQCat.ext fun r ↦ Subtype.ext <| by
      dsimp only [flactToNonzeroSubgroupQ, nonzeroSubgroupQToFlact] at r ⊢
      let y₀ : PosSubgroup H₂ := ⟨f.hom (posSubgroupBase H₁).1,
        f.hom.map_pos (posSubgroupBase H₁).2⟩
      change ((posSubgroupBase H₂).1 : ℚ) * (flactToRat (nonzeroSubgroupQToFlact.obj H₂) y₀ * r) =
        (f.hom ⟨((posSubgroupBase H₁).1 : ℚ) * r, mul_comm (r : ℚ) _ ▸
          (ratSubgroupOfFlact_posSubgroup_mem_iff H₁ r).mp r.2⟩ : ℚ)
      rw [flactToRat_posSubgroupAction, ← NonzeroSubgroupQHom.toAddMonoidHom_apply,
        NonzeroSubgroupQHom.rat_linear_of_ne_zero f.hom.toAddMonoidHom
          (posSubgroupBase H₁).2.ne']
      simp only [y₀, NonzeroSubgroupQHom.toAddMonoidHom_apply]
      field_simp [(posSubgroupBase H₁).2.ne', (posSubgroupBase H₂).2.ne'])
  functor_unitIso_comp F := NonzeroSubgroupQCat.ext fun r ↦ Subtype.ext <| by
    dsimp only [flactToNonzeroSubgroupQ, nonzeroSubgroupQToFlact]
    change ((posSubgroupBase (flactToNonzeroSubgroupQ.obj F)).1 : ℚ) *
        (flactToRat (nonzeroSubgroupQToFlact.obj (flactToNonzeroSubgroupQ.obj F))
          (flactUnitFwdMap F (flactBase F)) * (r : ℚ)) = (r : ℚ)
    rw [flactToRat_posSubgroupAction]; simp only [flactUnitFwdMap, flactToRat_base]
    field_simp [(posSubgroupBase (flactToNonzeroSubgroupQ.obj F)).2.ne']
end Lemma41

/-! ### Section 4: Theorem 4.4 and Corollaries 4.1–4.2 — $Perf^{\mathbb{Q}}$ and $\Theta_{pt}$ -/
section Theorem44AndCorollaries
/-- Canonical MV-algebra `Delta H` attached to `H : AddSubgroup ℚ`. -/
abbrev RatSubgroupDelta (H : AddSubgroup ℚ) : Type :=
  @MVAlgebra.Delta H _ _ (isOrderedAddMonoidRatSubgroup H)

/-- Strict-on-radical MV-homomorphisms between `Delta H₁` and `Delta H₂`. -/
@[ext] structure NonzeroPerfQHom (H₁ H₂ : AddSubgroup ℚ) where
  /-- Underlying MV-hom. -/ toMVHom : MVHom (RatSubgroupDelta H₁) (RatSubgroupDelta H₂)
  /-- Strict on nonzero radical. -/ strictOnRadical : ∀ x ∈ MVAlgebra.radical
    (RatSubgroupDelta H₁), x ≠ MVAlgebra.mvZero → toMVHom x ≠ MVAlgebra.mvZero
namespace NonzeroPerfQHom
instance instFunLike (H₁ H₂ : AddSubgroup ℚ) :
    FunLike (NonzeroPerfQHom H₁ H₂) (RatSubgroupDelta H₁) (RatSubgroupDelta H₂) where
  coe φ := φ.toMVHom
  coe_injective φ₁ φ₂ h := by cases φ₁; cases φ₂; congr; exact DFunLike.coe_injective h
@[simp, grind =] theorem toMVHom_apply {H₁ H₂ : AddSubgroup ℚ} (φ : NonzeroPerfQHom H₁ H₂)
    (x : RatSubgroupDelta H₁) : φ.toMVHom x = φ x := rfl
/-- Identity morphism. -/ @[expose] def id (H : AddSubgroup ℚ) : NonzeroPerfQHom H H :=
  ⟨MVHom.id _, fun _ _ hx ↦ hx⟩
@[simp, grind =] theorem id_apply {H : AddSubgroup ℚ} (x : RatSubgroupDelta H) : id H x = x := rfl
/-- Composition of morphisms. -/ @[expose] def comp {H₁ H₂ H₃ : AddSubgroup ℚ}
    (ψ : NonzeroPerfQHom H₂ H₃) (φ : NonzeroPerfQHom H₁ H₂) : NonzeroPerfQHom H₁ H₃ where
  toMVHom := ψ.toMVHom.comp φ.toMVHom
  strictOnRadical x hx hne := by
    let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
    refine ψ.strictOnRadical (φ.toMVHom x) ?_ (φ.strictOnRadical x hx hne)
    rw [MVAlgebra.Delta.isPerfect.isInVC.mem_radical_iff_mvMul_self_eq_zero] at hx ⊢
    rw [← φ.toMVHom.map_mvMul, hx, φ.toMVHom.map_mvZero]
@[simp, grind =] theorem comp_apply {H₁ H₂ H₃ : AddSubgroup ℚ} (ψ : NonzeroPerfQHom H₂ H₃)
    (φ : NonzeroPerfQHom H₁ H₂) (x : RatSubgroupDelta H₁) : ψ.comp φ x = ψ (φ x) := rfl
end NonzeroPerfQHom
/-- Category `Perf^ℚ` of nontrivial subgroups `H ≤ ℚ` with strict-on-radical MV-homs. -/
structure NonzeroPerfQCat : Type where
  /-- Construct an object. -/ of ::
  /-- Underlying subgroup of `ℚ`. -/ subgroup : AddSubgroup ℚ
  /-- Nontriviality witness. -/ nontrivial : Nontrivial subgroup
namespace NonzeroPerfQCat
instance instCoeSort : CoeSort NonzeroPerfQCat Type := ⟨fun H ↦ RatSubgroupDelta H.subgroup⟩
instance instNontrivial (H : NonzeroPerfQCat) : Nontrivial H.subgroup := H.nontrivial
/-- Morphisms in `NonzeroPerfQCat`. -/
@[ext] structure Hom (X Y : NonzeroPerfQCat) where
  /-- Construct a morphism. -/ mk ::
  /-- Underlying `NonzeroPerfQHom`. -/ hom' : NonzeroPerfQHom X.subgroup Y.subgroup
instance instSmallCategory : SmallCategory NonzeroPerfQCat where
  Hom := Hom; id X := ⟨NonzeroPerfQHom.id X.subgroup⟩; comp f g := ⟨g.hom'.comp f.hom'⟩
instance instConcreteCategory : ConcreteCategory NonzeroPerfQCat
    (fun X Y ↦ NonzeroPerfQHom X.subgroup Y.subgroup) where hom f := f.hom'; ofHom f := ⟨f⟩
/-- Unwrap `NonzeroPerfQHom`. -/ abbrev Hom.hom {X Y : NonzeroPerfQCat} (f : X ⟶ Y) :
    NonzeroPerfQHom X.subgroup Y.subgroup := f.hom'
/-- Lift `NonzeroPerfQHom`. -/ abbrev ofHom {X Y : NonzeroPerfQCat}
    (f : NonzeroPerfQHom X.subgroup Y.subgroup) : X ⟶ Y := ⟨f⟩
@[ext] theorem ext {X Y : NonzeroPerfQCat} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) :
    f = g := Hom.ext (DFunLike.ext _ _ h)
@[simp] theorem hom_ofHom {X Y : NonzeroPerfQCat} (f : NonzeroPerfQHom X.subgroup Y.subgroup) :
    (ofHom f).hom = f := rfl
@[simp] theorem id_hom (X : NonzeroPerfQCat) : Hom.hom (𝟙 X) = NonzeroPerfQHom.id X.subgroup := rfl
@[simp] theorem comp_hom {X Y Z : NonzeroPerfQCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl
end NonzeroPerfQCat

private def latticeHomOfNonzeroSubgroupQHom {H₁ H₂ : AddSubgroup ℚ}
    (f : NonzeroSubgroupQHom H₁ H₂) : LatticeAddMonoidHom H₁ H₂ :=
  ⟨f.toAddMonoidHom, f.strictMono.monotone.map_sup, f.strictMono.monotone.map_inf⟩
private def deltaMapRat {H₁ H₂ : AddSubgroup ℚ} (g : LatticeAddMonoidHom H₁ H₂) :
    MVHom (RatSubgroupDelta H₁) (RatSubgroupDelta H₂) :=
  let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
  MVAlgebra.Delta.map g
private noncomputable def latticeHomOfDeltaMVHom {H₁ H₂ : AddSubgroup ℚ}
    (φ : MVHom (RatSubgroupDelta H₁) (RatSubgroupDelta H₂)) : LatticeAddMonoidHom H₁ H₂ :=
  let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
  (MVAlgebra.deltaUnitOrderIso (Order.AbelianLGroupCat.of H₂)).symm.toLatticeAddMonoidHom.comp
    ((MVAlgebra.deltaInvMap (PerfectCat.ofHom (X := PerfectCat.of (Delta H₁) Delta.isPerfect)
      (Y := PerfectCat.of (Delta H₂) Delta.isPerfect) φ)).hom.comp
      (MVAlgebra.deltaUnitOrderIso (Order.AbelianLGroupCat.of H₁)).toLatticeAddMonoidHom)
private lemma latticeHomOfDeltaMVHom_delta_map {H₁ H₂ : AddSubgroup ℚ}
    (g : LatticeAddMonoidHom H₁ H₂) : latticeHomOfDeltaMVHom (deltaMapRat g) = g := by
  let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
  ext x; change ((MVAlgebra.deltaUnitOrderIso (Order.AbelianLGroupCat.of H₂)).symm
    (MVAlgebra.deltaInvMap (MVAlgebra.deltaFunctor.map (Order.AbelianLGroupCat.ofHom g))
      (MVAlgebra.deltaUnitOrderIso (Order.AbelianLGroupCat.of H₁) x)) : ℚ) = (g x : ℚ)
  rw [← MVAlgebra.deltaUnitOrderIso_naturality (Order.AbelianLGroupCat.ofHom g) x,
    OrderAddMonoidIso.symm_apply_apply]; rfl
private lemma delta_map_latticeHomOfDeltaMVHom {H₁ H₂ : AddSubgroup ℚ}
    (φ : MVHom (RatSubgroupDelta H₁) (RatSubgroupDelta H₂)) :
    deltaMapRat (latticeHomOfDeltaMVHom φ) = φ := by
  let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
  let G₁ := Order.AbelianLGroupCat.of H₁; let G₂ := Order.AbelianLGroupCat.of H₂
  let g := Order.AbelianLGroupCat.ofHom (latticeHomOfDeltaMVHom φ)
  let φP : PerfectCat.of (Delta H₁) Delta.isPerfect ⟶ PerfectCat.of (Delta H₂) Delta.isPerfect :=
    PerfectCat.ofHom φ
  have hinv : MVAlgebra.deltaInvFunctor.map (MVAlgebra.deltaFunctor.map g) =
      MVAlgebra.deltaInvFunctor.map φP :=
    Order.AbelianLGroupCat.ext fun k ↦ by
      obtain ⟨x, rfl⟩ := (MVAlgebra.deltaUnitOrderIso G₁).surjective k
      change MVAlgebra.deltaInvMap (MVAlgebra.deltaFunctor.map g) (MVAlgebra.deltaUnitOrderIso G₁ x)
        = MVAlgebra.deltaInvMap φP (MVAlgebra.deltaUnitOrderIso G₁ x)
      rw [← MVAlgebra.deltaUnitOrderIso_naturality g x]
      exact OrderAddMonoidIso.apply_symm_apply (MVAlgebra.deltaUnitOrderIso G₂) _
  have : MVAlgebra.deltaInvFunctor.IsEquivalence :=
    MVAlgebra.abelianLGroupEquivPerfectCat.isEquivalence_inverse
  exact congrArg PerfectCat.Hom.hom (MVAlgebra.deltaInvFunctor.map_injective hinv)
private def nonzeroSubgroupQToPerfHom {H₁ H₂ : AddSubgroup ℚ}
    (f : NonzeroSubgroupQHom H₁ H₂) : NonzeroPerfQHom H₁ H₂ where
  toMVHom := deltaMapRat (latticeHomOfNonzeroSubgroupQHom f)
  strictOnRadical x hx hne h0 := by
    let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
    have hfx : f.toAddMonoidHom x.snd = 0 := by simpa [deltaMapRat, MVAlgebra.Delta.map_snd,
      latticeHomOfNonzeroSubgroupQHom] using congrArg MVAlgebra.Delta.snd h0
    exact hne (MVAlgebra.Delta.ext_coords (MVAlgebra.Delta.mem_radical_iff.mp hx)
      (f.strictMono.injective (hfx.trans (map_zero f.toAddMonoidHom).symm)))
private noncomputable def perfToNonzeroSubgroupQHom {H₁ H₂ : AddSubgroup ℚ}
    (φ : NonzeroPerfQHom H₁ H₂) : NonzeroSubgroupQHom H₁ H₂ where
  toAddMonoidHom := (latticeHomOfDeltaMVHom φ.toMVHom).toAddMonoidHom
  strictMono := fun a b hab ↦ by
    let _ := isOrderedAddMonoidRatSubgroup H₁; let _ := isOrderedAddMonoidRatSubgroup H₂
    let g := latticeHomOfDeltaMVHom φ.toMVHom; have hpos : 0 < b - a := sub_pos.mpr hab
    let x : RatSubgroupDelta H₁ := MVAlgebra.Delta.ofZero hpos.le
    have hφ := φ.strictOnRadical x (MVAlgebra.Delta.mem_radical_iff.mpr rfl)
      fun h ↦ hpos.ne' (congrArg MVAlgebra.Delta.snd h)
    rw [← delta_map_latticeHomOfDeltaMVHom φ.toMVHom] at hφ
    have hne : g (b - a) ≠ 0 :=
      fun h ↦ hφ (MVAlgebra.Delta.ext_coords (MVAlgebra.Delta.map_fst g x) h)
    have hle : g 0 ≤ g (b - a) := by rw [← inf_eq_left, ← map_inf g, inf_eq_left.mpr hpos.le]
    simpa [map_sub, sub_pos] using lt_of_le_of_ne ((map_zero g) ▸ hle) hne.symm

/-- Equivalence `Ab^ℚ ≌ Perf^ℚ` restricted from Di Nola–Lettieri equivalence. -/
noncomputable def nonzeroSubgroupQEquivNonzeroPerfQ : NonzeroSubgroupQCat ≌ NonzeroPerfQCat where
  functor := {
    obj := fun H ↦ ⟨H.subgroup, H.nontrivial⟩
    map := fun f ↦ NonzeroPerfQCat.ofHom (nonzeroSubgroupQToPerfHom f.hom)
    map_id := fun {X} ↦ NonzeroPerfQCat.ext fun _ ↦
      let _ := isOrderedAddMonoidRatSubgroup X.subgroup; MVAlgebra.Delta.ext_coords rfl rfl
    map_comp := fun {X _ Z} _ _ ↦ NonzeroPerfQCat.ext fun _ ↦ by
      let _ := isOrderedAddMonoidRatSubgroup X.subgroup
      let _ := isOrderedAddMonoidRatSubgroup Z.subgroup
      exact MVAlgebra.Delta.ext_coords rfl rfl }
  inverse := {
    obj := fun H ↦ ⟨H.subgroup, H.nontrivial⟩
    map := fun φ ↦ NonzeroSubgroupQCat.ofHom (perfToNonzeroSubgroupQHom φ.hom)
    map_id := fun {X} ↦ NonzeroSubgroupQCat.ext fun x ↦ by
      let _ := isOrderedAddMonoidRatSubgroup X.subgroup
      have h := latticeHomOfDeltaMVHom_delta_map (LatticeAddMonoidHom.id X.subgroup)
      rw [show deltaMapRat (LatticeAddMonoidHom.id X.subgroup) = MVHom.id _ from
        MVAlgebra.Delta.map_id] at h; exact congrArg (fun g ↦ g x) h
    map_comp := fun {X Y Z} φ ψ ↦ NonzeroSubgroupQCat.ext fun x ↦ by
      let _ := isOrderedAddMonoidRatSubgroup X.subgroup
      let _ := isOrderedAddMonoidRatSubgroup Z.subgroup
      let g₁ := latticeHomOfDeltaMVHom φ.hom.toMVHom
      let g₂ := latticeHomOfDeltaMVHom ψ.hom.toMVHom
      have hrhs : ψ.hom.toMVHom.comp φ.hom.toMVHom = deltaMapRat (g₂.comp g₁) := by
        rw [← delta_map_latticeHomOfDeltaMVHom φ.hom.toMVHom,
          ← delta_map_latticeHomOfDeltaMVHom ψ.hom.toMVHom]
        exact MVHom.ext fun _ ↦ MVAlgebra.Delta.ext_coords rfl rfl
      have hcomp := latticeHomOfDeltaMVHom_delta_map (g₂.comp g₁)
      rw [← hrhs] at hcomp; exact congrArg (fun g ↦ g x) hcomp }
  unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ NonzeroSubgroupQCat.ext fun x ↦
    (congrArg (fun g ↦ g x) (latticeHomOfDeltaMVHom_delta_map
      (latticeHomOfNonzeroSubgroupQHom f.hom))).symm
  counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ NonzeroPerfQCat.ext fun x ↦ by
    have hl : latticeHomOfNonzeroSubgroupQHom (perfToNonzeroSubgroupQHom φ.hom) =
        latticeHomOfDeltaMVHom φ.hom.toMVHom := LatticeAddMonoidHom.ext fun _ ↦ rfl
    change deltaMapRat (latticeHomOfNonzeroSubgroupQHom (perfToNonzeroSubgroupQHom φ.hom)) x =
      φ.hom x; rw [hl, delta_map_latticeHomOfDeltaMVHom]; rfl
  functor_unitIso_comp _ := NonzeroPerfQCat.ext fun _ ↦ rfl

/-- **Theorem 4.4**: Equivalence `ArithmeticPoint.{0}ᵒᵖ ≌ NonzeroSubgroupQCat` (`Ab^ℚ`). -/
noncomputable def pointOpEquivNonzeroSubgroupQ : ArithmeticPoint.{0}ᵒᵖ ≌ NonzeroSubgroupQCat :=
  pointOpEquivFlact.trans flactEquivNonzeroSubgroupQ
/-- **Theorem 4.4 (`Point` orientation)**: `ArithmeticPoint.{0} ≌ NonzeroSubgroupQCatᵒᵖ`. -/
noncomputable def pointEquivNonzeroSubgroupQOp : ArithmeticPoint.{0} ≌ NonzeroSubgroupQCatᵒᵖ :=
  pointBotEquivFlactOp.trans flactEquivNonzeroSubgroupQ.op
/-- **Corollary 4.1**: Equivalence `ArithmeticPoint.{0}ᵒᵖ ≌ NonzeroPerfQCat` (`Perf^ℚ`). -/
noncomputable def pointOpEquivNonzeroPerfQ : ArithmeticPoint.{0}ᵒᵖ ≌ NonzeroPerfQCat :=
  pointOpEquivNonzeroSubgroupQ.trans nonzeroSubgroupQEquivNonzeroPerfQ
/-- **Corollary 4.1 (`Point` orientation)**: `ArithmeticPoint.{0} ≌ NonzeroPerfQCatᵒᵖ`. -/
noncomputable def pointEquivNonzeroPerfQOp : ArithmeticPoint.{0} ≌ NonzeroPerfQCatᵒᵖ :=
  pointEquivNonzeroSubgroupQOp.trans nonzeroSubgroupQEquivNonzeroPerfQ.op
/-- Canonical equivalence functor `Pt_ℚ : ArithmeticPoint.{0}ᵒᵖ ⥤ NonzeroSubgroupQCat`. -/
noncomputable def PtQ : ArithmeticPoint.{0}ᵒᵖ ⥤ NonzeroSubgroupQCat :=
  pointOpEquivNonzeroSubgroupQ.functor
private def nonzeroPerfQToVCCat : NonzeroPerfQCat ⥤ MVAlgebra.VCCat.{0} where
  obj H := @MVAlgebra.VCCat.of (RatSubgroupDelta H.subgroup) _
    (@MVAlgebra.Delta.isPerfect H.subgroup _ _ (isOrderedAddMonoidRatSubgroup H.subgroup)).isInVC
  map φ := MVAlgebra.VCCat.ofHom φ.hom.toMVHom
  map_id _ := MVAlgebra.VCCat.ext fun _ ↦ rfl; map_comp _ _ := MVAlgebra.VCCat.ext fun _ ↦ rfl
/-- **Corollary 4.2**: Functor `Θ_{pt} : ArithmeticPoint.{0}ᵒᵖ ⥤ LBisemiringCat.{0}`. -/
noncomputable def thetaPtFunctor : ArithmeticPoint.{0}ᵒᵖ ⥤ LBisemiringCat.{0} :=
  PtQ ⋙ nonzeroSubgroupQEquivNonzeroPerfQ.functor ⋙ nonzeroPerfQToVCCat ⋙ thetaFunctor
/-- Companion functor `FlactCat.{0} ⥤ LBisemiringCat.{0}` factoring `thetaPtFunctor`. -/
noncomputable def thetaFlactFunctor : FlactCat.{0} ⥤ LBisemiringCat.{0} :=
  flactEquivNonzeroSubgroupQ.functor ⋙ nonzeroSubgroupQEquivNonzeroPerfQ.functor ⋙
    nonzeroPerfQToVCCat ⋙ thetaFunctor
theorem thetaPtFunctor_obj_eq (Φ : ArithmeticPoint.{0}ᵒᵖ) : thetaPtFunctor.obj Φ =
    @LBisemiringCat.of (ThetaSub (RatSubgroupDelta (PtQ.obj Φ).subgroup)) (thetaLBisemiring
      (@MVAlgebra.Delta.isPerfect (PtQ.obj Φ).subgroup _ _
        (isOrderedAddMonoidRatSubgroup (PtQ.obj Φ).subgroup)).isInVC) := by
  dsimp [thetaPtFunctor, nonzeroSubgroupQEquivNonzeroPerfQ, nonzeroPerfQToVCCat]; rfl
theorem pointOpEquivFlact_comp_thetaFlactFunctor :
    pointOpEquivFlact.functor ⋙ thetaFlactFunctor = thetaPtFunctor := by
  dsimp only [thetaPtFunctor, thetaFlactFunctor, PtQ, pointOpEquivNonzeroSubgroupQ]; rfl
/-- Concrete witness of `NonzeroSubgroupQCat`: `ℤ ≤ ℚ`. -/
def intNonzeroSubgroupQ : NonzeroSubgroupQCat :=
  ⟨(Int.castAddHom ℚ).range, ⟨⟨⟨1, 1, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩⟩
/-- Concrete witness of `NonzeroSubgroupQCat`: `ℚ ≤ ℚ`. -/
def ratNonzeroSubgroupQ : NonzeroSubgroupQCat :=
  ⟨⊤, ⟨⟨⟨1, trivial⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩⟩
/-- Concrete witness of `FlactCat.{0}` corresponding to `ℚ`. -/
def ratFlact : FlactCat.{0} := nonzeroSubgroupQToFlact.obj ratNonzeroSubgroupQ
/-- Concrete witness of `ArithmeticPoint.{0}` corresponding to `ℚ`. -/
def ratArithmeticPoint : ArithmeticPoint.{0} := (pointOpEquivFlact.inverse.obj ratFlact).unop
end Theorem44AndCorollaries
end Papers.arxiv_2409_08682
