module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13480.Basic

/-!
# Conditional Homomorphisms, Isomorphisms, and Subalgebras

This module formalizes bundled conditional algebra homomorphisms (`ConditionalHom`), isomorphisms
(`ConditionalEquiv`), the upward-closure complex-algebra equivalence
(`TFrame.ComplexAlgebra.upwardClosureEquiv`), and conditional subalgebras
(`ConditionalSubalgebra`), including their complete lattice and closure-operator API.

## Main declarations

- `Papers.arxiv_2404_13480.ConditionalHomClass`, `ConditionalHom`, `ConditionalEquiv`: bundled
  homomorphisms and isomorphisms of conditional algebras.
- `TFrame.ComplexAlgebra.upwardClosureEquiv`: bundled conditional isomorphism between
  `TFrame.ComplexAlgebra (TFrame.upwardClosure T)` and `TFrame.ComplexAlgebra T`.
- `ConditionalSubalgebra`, `ConditionalSubalgebra.instCompleteLattice`,
  `ConditionalSubalgebra.closure`, `ConditionalSubalgebra.gi`,
  `ConditionalSubalgebra.map`, `ConditionalSubalgebra.comap`: conditional subalgebras and their
  complete lattice, Galois insertion, and morphism transfer operations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27):

- Section 4, Lemma 4.4:
  `TFrame.ComplexAlgebra.upwardClosureEquiv`.
- Section 6, Definition 6.1 (`\label{homomor}`, lines 1106–1112): `ConditionalHomClass`,
  `ConditionalHom`, `ConditionalEquiv`.
- Section 7 (lines 1260–1304): `ConditionalSubalgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Conditional homomorphisms and isomorphisms -/

section Morphisms

open scoped ConditionalAlgebra

/-- `ConditionalHomClass F A B` asserts that `F` is a type of bounded lattice (hence Boolean
algebra) homomorphisms preserving `ConditionalAlgebra.condi`. -/
class ConditionalHomClass (F A B : Type*) [ConditionalAlgebra A] [ConditionalAlgebra B]
    [FunLike F A B] : Prop extends BoundedLatticeHomClass F A B where
  /-- A conditional homomorphism preserves `▷`. -/
  map_condi (f : F) (a b : A) : f (a ▷ b) = f a ▷ f b

attribute [simp, grind =] ConditionalHomClass.map_condi

/-- Bundled conditional algebra homomorphisms from `A` to `B`, i.e., bounded lattice (Boolean)
homomorphisms preserving `▷`. -/
structure ConditionalHom (A B : Type*) [ConditionalAlgebra A] [ConditionalAlgebra B]
    extends BoundedLatticeHom A B where
  /-- A conditional homomorphism preserves `▷`. -/
  map_condi' : ∀ a b : A, toFun (a ▷ b) = toFun a ▷ toFun b

namespace ConditionalHom

variable {A B C D : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B]
  [ConditionalAlgebra C] [ConditionalAlgebra D]

/-- `FunLike` instance for bundled conditional algebra homomorphisms. -/
instance instFunLike : FunLike (ConditionalHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `ConditionalHomClass` instance for bundled conditional algebra homomorphisms. -/
instance instConditionalHomClass : ConditionalHomClass (ConditionalHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_condi f := f.map_condi'

@[simp, grind =] lemma toFun_eq_coe (f : ConditionalHom A B) : f.toFun = f := rfl
@[simp, grind =] lemma coe_toBoundedLatticeHom (f : ConditionalHom A B) :
    ⇑f.toBoundedLatticeHom = f := rfl
@[simp, grind =] lemma coe_mk (f : BoundedLatticeHom A B) (hf) :
    ⇑(ConditionalHom.mk f hf) = f := rfl
@[ext] theorem ext {f g : ConditionalHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[grind =] protected lemma map_condi (f : ConditionalHom A B) (a b : A) :
    f (a ▷ b) = f a ▷ f b := ConditionalHomClass.map_condi f a b
@[grind =] protected lemma map_compl (f : ConditionalHom A B) (a : A) :
    f aᶜ = (f a)ᶜ := _root_.map_compl f a
@[grind =] protected lemma map_himp (f : ConditionalHom A B) (a b : A) :
    f (a ⇨ b) = f a ⇨ f b := HeytingHomClass.map_himp f a b
@[grind =] protected lemma map_sdiff (f : ConditionalHom A B) (a b : A) :
    f (a \ b) = f a \ f b := CoheytingHomClass.map_sdiff f a b

variable (A) in
/-- The identity conditional homomorphism on a conditional algebra `A`. -/
protected def id : ConditionalHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_condi' _ _ := rfl

/-- Default `Inhabited` instance on endomorphisms `ConditionalHom A A`. -/
instance instInhabited : Inhabited (ConditionalHom A A) := ⟨ConditionalHom.id A⟩

@[simp, grind =] lemma coe_id : ⇑(ConditionalHom.id A) = _root_.id := rfl
@[simp, grind =] lemma id_apply (a : A) : ConditionalHom.id A a = a := rfl

/-- Composition of conditional homomorphisms. -/
def comp (g : ConditionalHom B C) (f : ConditionalHom A B) : ConditionalHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_condi' a b := by simp

@[simp, grind =] lemma coe_comp (g : ConditionalHom B C) (f : ConditionalHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl
@[simp, grind =] lemma comp_apply (g : ConditionalHom B C) (f : ConditionalHom A B) (a : A) :
    g.comp f a = g (f a) := rfl
@[simp, grind =] lemma comp_assoc (h : ConditionalHom C D) (g : ConditionalHom B C)
    (f : ConditionalHom A B) : (h.comp g).comp f = h.comp (g.comp f) := rfl
@[simp, grind =] lemma comp_id (f : ConditionalHom A B) :
    f.comp (ConditionalHom.id A) = f := rfl
@[simp, grind =] lemma id_comp (f : ConditionalHom A B) :
    (ConditionalHom.id B).comp f = f := rfl

end ConditionalHom

/-- Bundled conditional algebra isomorphisms from `A` to `B`, extending order isomorphisms `A ≃o B`
with preservation of `▷`. -/
structure ConditionalEquiv (A B : Type*) [ConditionalAlgebra A] [ConditionalAlgebra B]
    extends A ≃o B where
  /-- A conditional isomorphism preserves `▷`. -/
  map_condi' : ∀ a b : A, toFun (a ▷ b) = toFun a ▷ toFun b

namespace ConditionalEquiv

variable {A B C : Type*} [ConditionalAlgebra A] [ConditionalAlgebra B] [ConditionalAlgebra C]

/-- Forgetting `map_condi'` from `ConditionalEquiv A B` to `A ≃o B` is injective. -/
lemma toRelIso_injective : Function.Injective (toRelIso : ConditionalEquiv A B → (A ≃o B))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `FunLike` instance for conditional isomorphisms. -/
instance instFunLike : FunLike (ConditionalEquiv A B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

/-- `EquivLike` instance for conditional isomorphisms. -/
instance instEquivLike : EquivLike (ConditionalEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

/-- `OrderIsoClass` instance for conditional isomorphisms. -/
instance instOrderIsoClass : OrderIsoClass (ConditionalEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- `ConditionalHomClass` instance for conditional isomorphisms. -/
instance instConditionalHomClass : ConditionalHomClass (ConditionalEquiv A B) A B where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_condi e := e.map_condi'

@[simp, grind =] lemma coe_toRelIso (e : ConditionalEquiv A B) : ⇑e.toRelIso = e := rfl
@[simp, grind =] lemma coe_mk (e : A ≃o B) (he) : ⇑(ConditionalEquiv.mk e he) = e := rfl
@[ext] theorem ext {e₁ e₂ : ConditionalEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Reinterpret a conditional isomorphism as a bundled `ConditionalHom`. -/
def toConditionalHom (e : ConditionalEquiv A B) : ConditionalHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_condi' := ConditionalHomClass.map_condi e

@[simp, grind =] lemma coe_toConditionalHom (e : ConditionalEquiv A B) :
    ⇑e.toConditionalHom = e := rfl
@[simp, grind =] lemma toConditionalHom_apply (e : ConditionalEquiv A B) (a : A) :
    e.toConditionalHom a = e a := rfl

variable (A) in
/-- The identity conditional isomorphism on a conditional algebra `A`. -/
protected def refl : ConditionalEquiv A A where
  toRelIso := OrderIso.refl A
  map_condi' _ _ := rfl

/-- Default `Inhabited` instance on automorphisms `ConditionalEquiv A A`. -/
instance instInhabited : Inhabited (ConditionalEquiv A A) := ⟨ConditionalEquiv.refl A⟩

@[simp, grind =] lemma coe_refl : ⇑(ConditionalEquiv.refl A) = _root_.id := rfl
@[simp, grind =] lemma refl_apply (a : A) : ConditionalEquiv.refl A a = a := rfl

/-- Inverse of a conditional isomorphism. -/
protected def symm (e : ConditionalEquiv A B) : ConditionalEquiv B A where
  toRelIso := e.toRelIso.symm
  map_condi' b₁ b₂ := e.toRelIso.injective <| by
    change e.toFun (e.invFun (b₁ ▷ b₂)) = e.toFun (e.invFun b₁ ▷ e.invFun b₂)
    rw [e.map_condi', e.right_inv, e.right_inv, e.right_inv]

@[simp, grind =] lemma coe_toRelIso_symm (e : ConditionalEquiv A B) :
    ⇑e.toRelIso.symm = e.symm := rfl
@[simp, grind =] lemma symm_apply_apply (e : ConditionalEquiv A B) (a : A) :
    e.symm (e a) = a := e.toRelIso.symm_apply_apply a
@[simp, grind =] lemma apply_symm_apply (e : ConditionalEquiv A B) (b : B) :
    e (e.symm b) = b := e.toRelIso.apply_symm_apply b
@[simp, grind =] lemma symm_symm (e : ConditionalEquiv A B) : e.symm.symm = e := rfl
@[simp, grind =] lemma symm_refl :
    (ConditionalEquiv.refl A).symm = ConditionalEquiv.refl A := rfl

/-- Composition of conditional isomorphisms. -/
protected def trans (e₁ : ConditionalEquiv A B) (e₂ : ConditionalEquiv B C) :
    ConditionalEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_condi' a b := by
    change e₂ (e₁ (a ▷ b)) = e₂ (e₁ a) ▷ e₂ (e₁ b)
    rw [ConditionalHomClass.map_condi, ConditionalHomClass.map_condi]

@[simp, grind =] lemma coe_trans (e₁ : ConditionalEquiv A B) (e₂ : ConditionalEquiv B C) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl
@[simp, grind =] lemma trans_apply (e₁ : ConditionalEquiv A B) (e₂ : ConditionalEquiv B C)
    (a : A) : e₁.trans e₂ a = e₂ (e₁ a) := rfl
@[simp, grind =] lemma refl_trans (e : ConditionalEquiv A B) :
    (ConditionalEquiv.refl A).trans e = e := rfl
@[simp, grind =] lemma trans_refl (e : ConditionalEquiv A B) :
    e.trans (ConditionalEquiv.refl B) = e := rfl
@[simp, grind =] lemma symm_trans_apply (e₁ : ConditionalEquiv A B) (e₂ : ConditionalEquiv B C)
    (c : C) : (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := rfl

/-- Any bijective conditional homomorphism upgrades to a conditional isomorphism. -/
noncomputable def ofBijective (f : ConditionalHom A B) (hf : Function.Bijective f) :
    ConditionalEquiv A B where
  toEquiv := Equiv.ofBijective f hf
  map_rel_iff' {a b} := by
    change f a ≤ f b ↔ a ≤ b
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← map_inf, hf.injective.eq_iff]
  map_condi' := f.map_condi

@[simp, grind =] lemma coe_ofBijective (f : ConditionalHom A B) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = f := rfl
lemma ofBijective_apply (f : ConditionalHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := rfl

end ConditionalEquiv

end Morphisms

/-- Bundled conditional isomorphism identifying `TFrame.ComplexAlgebra (TFrame.upwardClosure T)`
with `TFrame.ComplexAlgebra T`. -/
def TFrame.ComplexAlgebra.upwardClosureEquiv {X : Type*} (T : X → Set X → X → Prop) :
    ConditionalEquiv (TFrame.ComplexAlgebra (TFrame.upwardClosure T))
      (TFrame.ComplexAlgebra T) where
  toRelIso := OrderIso.refl (Set X)
  map_condi' U V := TFrame.fullTCondi_upwardClosure T U V

@[simp, grind =]
lemma TFrame.ComplexAlgebra.coe_upwardClosureEquiv {X : Type*} (T : X → Set X → X → Prop) :
    ⇑(TFrame.ComplexAlgebra.upwardClosureEquiv T) = _root_.id := rfl

/-! ### Conditional subalgebras -/

section Subalgebras

open scoped ConditionalAlgebra

variable (A : Type*) [ConditionalAlgebra A]

/-- A conditional subalgebra of a conditional algebra `A` is a Boolean subalgebra of `A` whose
carrier is closed under `▷`. -/
structure ConditionalSubalgebra extends BooleanSubalgebra A where
  /-- The carrier of a conditional subalgebra is closed under `▷`. -/
  condi_mem' : ∀ {a b : A}, a ∈ carrier → b ∈ carrier → a ▷ b ∈ carrier

namespace ConditionalSubalgebra

variable {A} {B : Type*} [ConditionalAlgebra B]

/-- `SetLike` instance on `ConditionalSubalgebra A`. -/
instance instSetLike : SetLike (ConditionalSubalgebra A) A where
  coe L := L.carrier
  coe_injective L M h := by
    obtain ⟨L, _⟩ := L
    obtain ⟨M, _⟩ := M
    congr
    exact SetLike.coe_injective h

/-- Partial order on `ConditionalSubalgebra A` by set inclusion. -/
instance instPartialOrder : PartialOrder (ConditionalSubalgebra A) :=
  .ofSetLike (ConditionalSubalgebra A)

@[ext] lemma ext {L M : ConditionalSubalgebra A} (h : ∀ a, a ∈ L ↔ a ∈ M) : L = M :=
  SetLike.ext h
lemma coe_inj {L M : ConditionalSubalgebra A} : (L : Set A) = M ↔ L = M := SetLike.coe_set_eq
@[simp] lemma coe_toBooleanSubalgebra (L : ConditionalSubalgebra A) :
    (L.toBooleanSubalgebra : Set A) = L := rfl
@[simp] lemma mem_toBooleanSubalgebra {L : ConditionalSubalgebra A} {a : A} :
    a ∈ L.toBooleanSubalgebra ↔ a ∈ L := Iff.rfl

/-- Forgetting `condi_mem'` from `ConditionalSubalgebra A` to `BooleanSubalgebra A` is injective. -/
theorem toBooleanSubalgebra_injective :
    Function.Injective (toBooleanSubalgebra : ConditionalSubalgebra A → BooleanSubalgebra A) :=
  fun _ _ h ↦ coe_inj.mp (congrArg ((↑) : BooleanSubalgebra A → Set A) h)

lemma mem_carrier {L : ConditionalSubalgebra A} {a : A} : a ∈ L.carrier ↔ a ∈ L := Iff.rfl

/-- Construct a `ConditionalSubalgebra A` from a `BooleanSubalgebra A` closed under `▷`. -/
def ofBooleanSubalgebra (L : BooleanSubalgebra A)
    (hcondi : ∀ {a b : A}, a ∈ L → b ∈ L → a ▷ b ∈ L) : ConditionalSubalgebra A where
  toBooleanSubalgebra := L
  condi_mem' := hcondi

@[simp] lemma coe_ofBooleanSubalgebra (L : BooleanSubalgebra A)
    (hcondi : ∀ {a b : A}, a ∈ L → b ∈ L → a ▷ b ∈ L) :
    (ofBooleanSubalgebra L hcondi : Set A) = L := rfl
@[simp] lemma mem_ofBooleanSubalgebra {L : BooleanSubalgebra A}
    {hcondi : ∀ {a b : A}, a ∈ L → b ∈ L → a ▷ b ∈ L} {a : A} :
    a ∈ ofBooleanSubalgebra L hcondi ↔ a ∈ L := Iff.rfl

lemma condi_mem {L : ConditionalSubalgebra A} {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    a ▷ b ∈ L := L.condi_mem' ha hb
lemma compl_mem {L : ConditionalSubalgebra A} {a : A} (ha : a ∈ L) : aᶜ ∈ L :=
  L.toBooleanSubalgebra.compl_mem ha
@[simp] lemma compl_mem_iff {L : ConditionalSubalgebra A} {a : A} : aᶜ ∈ L ↔ a ∈ L :=
  L.toBooleanSubalgebra.compl_mem_iff
@[simp] lemma bot_mem (L : ConditionalSubalgebra A) : (⊥ : A) ∈ L :=
  L.toBooleanSubalgebra.bot_mem
@[simp] lemma top_mem (L : ConditionalSubalgebra A) : (⊤ : A) ∈ L :=
  L.toBooleanSubalgebra.top_mem
lemma sup_mem {L : ConditionalSubalgebra A} {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    a ⊔ b ∈ L := L.toBooleanSubalgebra.sup_mem ha hb
lemma inf_mem {L : ConditionalSubalgebra A} {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    a ⊓ b ∈ L := L.toBooleanSubalgebra.inf_mem ha hb
lemma sdiff_mem {L : ConditionalSubalgebra A} {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    a \ b ∈ L := L.toBooleanSubalgebra.sdiff_mem ha hb
lemma himp_mem {L : ConditionalSubalgebra A} {a b : A} (ha : a ∈ L) (hb : b ∈ L) :
    a ⇨ b ∈ L := L.toBooleanSubalgebra.himp_mem ha hb

/-- Copy of a conditional subalgebra with a new `carrier` equal to the old one. -/
protected def copy (L : ConditionalSubalgebra A) (s : Set A) (hs : s = L) :
    ConditionalSubalgebra A where
  toBooleanSubalgebra := L.toBooleanSubalgebra.copy s hs
  condi_mem' := hs.symm ▸ L.condi_mem'

@[simp, norm_cast] lemma coe_copy (L : ConditionalSubalgebra A) (s : Set A) (hs : s = L) :
    (L.copy s hs : Set A) = s := rfl
lemma copy_eq (L : ConditionalSubalgebra A) (s : Set A) (hs : s = L) :
    L.copy s hs = L := coe_inj.mp hs

/-- Bottom element `⊥` on a conditional subalgebra `L`. -/
instance instBotCoe (L : ConditionalSubalgebra A) : Bot L where bot := ⟨⊥, L.bot_mem⟩
/-- Top element `⊤` on a conditional subalgebra `L`. -/
instance instTopCoe (L : ConditionalSubalgebra A) : Top L where top := ⟨⊤, L.top_mem⟩
/-- Binary join `⊔` on a conditional subalgebra `L`. -/
instance instSupCoe (L : ConditionalSubalgebra A) : Max L where
  max a b := ⟨a ⊔ b, L.sup_mem a.2 b.2⟩
/-- Binary meet `⊓` on a conditional subalgebra `L`. -/
instance instInfCoe (L : ConditionalSubalgebra A) : Min L where
  min a b := ⟨a ⊓ b, L.inf_mem a.2 b.2⟩
/-- Boolean complement `ᶜ` on a conditional subalgebra `L`. -/
instance instComplCoe (L : ConditionalSubalgebra A) : Compl L where
  compl a := ⟨aᶜ, L.compl_mem a.2⟩
/-- Boolean set-difference `\` on a conditional subalgebra `L`. -/
instance instSDiffCoe (L : ConditionalSubalgebra A) : SDiff L where
  sdiff a b := ⟨a \ b, L.sdiff_mem a.2 b.2⟩
/-- Heyting implication `⇨` on a conditional subalgebra `L`. -/
instance instHImpCoe (L : ConditionalSubalgebra A) : HImp L where
  himp a b := ⟨a ⇨ b, L.himp_mem a.2 b.2⟩

@[simp, norm_cast] lemma val_bot (L : ConditionalSubalgebra A) : ((⊥ : L) : A) = ⊥ := rfl
@[simp, norm_cast] lemma val_top (L : ConditionalSubalgebra A) : ((⊤ : L) : A) = ⊤ := rfl
@[simp, norm_cast] lemma val_sup {L : ConditionalSubalgebra A} (a b : L) :
    ((a ⊔ b : L) : A) = (a : A) ⊔ b := rfl
@[simp, norm_cast] lemma val_inf {L : ConditionalSubalgebra A} (a b : L) :
    ((a ⊓ b : L) : A) = (a : A) ⊓ b := rfl
@[simp, norm_cast] lemma val_compl {L : ConditionalSubalgebra A} (a : L) :
    ((aᶜ : L) : A) = (a : A)ᶜ := rfl
@[simp, norm_cast] lemma val_sdiff {L : ConditionalSubalgebra A} (a b : L) :
    ((a \ b : L) : A) = (a : A) \ b := rfl
@[simp, norm_cast] lemma val_himp {L : ConditionalSubalgebra A} (a b : L) :
    ((a ⇨ b : L) : A) = (a : A) ⇨ b := rfl

/-- Induced partial order on a conditional subalgebra `L`. -/
instance instPartialOrderCoe (L : ConditionalSubalgebra A) : PartialOrder L :=
  PartialOrder.lift _ Subtype.coe_injective

/-- Induced `BooleanAlgebra` structure on a conditional subalgebra `L`. -/
instance instBooleanAlgebraCoe (L : ConditionalSubalgebra A) : BooleanAlgebra L :=
  Subtype.coe_injective.booleanAlgebra _ .rfl .rfl val_sup val_inf (val_top L) (val_bot L)
    val_compl val_sdiff val_himp

/-- Induced `ConditionalAlgebra` structure on a conditional subalgebra `L`. -/
instance instConditionalAlgebraCoe (L : ConditionalSubalgebra A) : ConditionalAlgebra L where
  condi a b := ⟨a ▷ b, L.condi_mem a.2 b.2⟩
  condi_top a := Subtype.ext (ConditionalAlgebra.condi_top (a : A))
  condi_inf a b c := Subtype.ext (ConditionalAlgebra.condi_inf (a : A) b c)
  sup_condi_le a b c := ConditionalAlgebra.sup_condi_le (a : A) b c

@[simp, norm_cast] lemma val_condi {L : ConditionalSubalgebra A} (a b : L) :
    ((a ▷ b : L) : A) = (a : A) ▷ b := rfl

/-- Canonical injective conditional homomorphism `subtype : ConditionalHom L A`. -/
def subtype (L : ConditionalSubalgebra A) : ConditionalHom L A where
  toFun := ((↑) : L → A)
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_condi' _ _ := rfl

@[simp, norm_cast] lemma coe_subtype (L : ConditionalSubalgebra A) :
    ⇑L.subtype = ((↑) : L → A) := rfl
lemma subtype_apply (L : ConditionalSubalgebra A) (a : L) : L.subtype a = a := rfl

/-- The canonical subtype inclusion `ConditionalSubalgebra.subtype` is injective. -/
theorem subtype_injective (L : ConditionalSubalgebra A) : Function.Injective L.subtype :=
  Subtype.coe_injective

/-- Inclusion conditional homomorphism between nested conditional subalgebras `L ≤ M`. -/
def inclusion {L M : ConditionalSubalgebra A} (h : L ≤ M) : ConditionalHom L M where
  toFun := Set.inclusion h
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_condi' _ _ := rfl

@[simp, norm_cast] lemma coe_inclusion {L M : ConditionalSubalgebra A} (h : L ≤ M) (a : L) :
    (inclusion h a : A) = a := rfl

/-- The inclusion homomorphism between nested conditional subalgebras is injective. -/
theorem inclusion_injective {L M : ConditionalSubalgebra A} (h : L ≤ M) :
    Function.Injective (inclusion h) := Set.inclusion_injective h

@[simp] lemma inclusion_rfl (L : ConditionalSubalgebra A) :
    inclusion (le_refl L) = ConditionalHom.id L := rfl
@[simp] lemma subtype_comp_inclusion {L M : ConditionalSubalgebra A} (h : L ≤ M) :
    M.subtype.comp (inclusion h) = L.subtype := rfl

/-- Top conditional subalgebra `⊤` consisting of the whole carrier `Set.univ`. -/
instance instTop : Top (ConditionalSubalgebra A) where
  top :=
    { toBooleanSubalgebra := ⊤
      condi_mem' _ _ := trivial }

/-- Intersection of two conditional subalgebras. -/
instance instInf : Min (ConditionalSubalgebra A) where
  min L M :=
    { toBooleanSubalgebra := L.toBooleanSubalgebra ⊓ M.toBooleanSubalgebra
      condi_mem' ha hb := ⟨L.condi_mem ha.1 hb.1, M.condi_mem ha.2 hb.2⟩ }

/-- Infimum of an arbitrary family of conditional subalgebras given by carrier intersection. -/
instance instInfSet : InfSet (ConditionalSubalgebra A) where
  sInf S :=
    { carrier := ⋂ L ∈ S, (L : Set A)
      supClosed' := supClosed_iInter fun L ↦ supClosed_iInter fun _ ↦ L.supClosed'
      infClosed' := infClosed_iInter fun L ↦ infClosed_iInter fun _ ↦ L.infClosed'
      bot_mem' := Set.mem_iInter₂.mpr fun L _ ↦ L.bot_mem
      compl_mem' ha := Set.mem_iInter₂.mpr fun L hL ↦
        L.compl_mem (Set.mem_iInter₂.mp ha L hL)
      condi_mem' ha hb := Set.mem_iInter₂.mpr fun L hL ↦
        L.condi_mem (Set.mem_iInter₂.mp ha L hL) (Set.mem_iInter₂.mp hb L hL) }

/-- Least conditional subalgebra `⊥`, defined as the intersection of all conditional subalgebras. -/
instance instBot : Bot (ConditionalSubalgebra A) where bot := sInf Set.univ
/-- Default inhabited witness `⊥` for `ConditionalSubalgebra A`. -/
instance instInhabited : Inhabited (ConditionalSubalgebra A) := ⟨⊥⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : ConditionalSubalgebra A) : Set A) = Set.univ := rfl
@[simp, norm_cast] lemma coe_inf (L M : ConditionalSubalgebra A) :
    ((L ⊓ M : ConditionalSubalgebra A) : Set A) = (L : Set A) ∩ M := rfl
@[simp, norm_cast] lemma coe_sInf (S : Set (ConditionalSubalgebra A)) :
    ((sInf S : ConditionalSubalgebra A) : Set A) = ⋂ L ∈ S, (L : Set A) := rfl
@[simp, norm_cast] lemma coe_iInf {ι : Sort*} (f : ι → ConditionalSubalgebra A) :
    ((⨅ i, f i : ConditionalSubalgebra A) : Set A) = ⋂ i, (f i : Set A) := by simp [iInf]

@[simp] lemma mem_top (a : A) : a ∈ (⊤ : ConditionalSubalgebra A) := trivial
@[simp] lemma mem_inf {L M : ConditionalSubalgebra A} {a : A} :
    a ∈ L ⊓ M ↔ a ∈ L ∧ a ∈ M := Iff.rfl
@[simp] lemma mem_sInf {S : Set (ConditionalSubalgebra A)} {a : A} :
    a ∈ sInf S ↔ ∀ L ∈ S, a ∈ L := by
  rw [← SetLike.mem_coe, coe_sInf, Set.mem_iInter₂]; rfl
@[simp] lemma mem_iInf {ι : Sort*} {f : ι → ConditionalSubalgebra A} {a : A} :
    a ∈ ⨅ i, f i ↔ ∀ i, a ∈ f i := by
  rw [← SetLike.mem_coe, coe_iInf, Set.mem_iInter]; rfl

/-- Complete lattice structure on `ConditionalSubalgebra A`. -/
instance instCompleteLattice : CompleteLattice (ConditionalSubalgebra A) where
  bot := ⊥
  bot_le _ := sInf_le (Set.mem_univ _)
  top := ⊤
  le_top _ _ _ := trivial
  inf := (· ⊓ ·)
  le_inf _ _ _ h₁ h₂ _ ha := ⟨h₁ ha, h₂ ha⟩
  inf_le_left _ _ _ := And.left
  inf_le_right _ _ _ := And.right
  __ := completeLatticeOfInf (ConditionalSubalgebra A)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf

/-- The smallest conditional subalgebra of `A` containing a subset `s : Set A`. -/
def closure (s : Set A) : ConditionalSubalgebra A := sInf {L : ConditionalSubalgebra A | s ⊆ L}

/-- Definitional unfolding of `ConditionalSubalgebra.closure`. -/
lemma closure_def (s : Set A) : closure s = sInf {L : ConditionalSubalgebra A | s ⊆ L} := rfl
lemma mem_closure {s : Set A} {a : A} :
    a ∈ closure s ↔ ∀ ⦃L : ConditionalSubalgebra A⦄, s ⊆ L → a ∈ L := mem_sInf
@[simp] lemma subset_closure (s : Set A) : s ⊆ closure s :=
  fun _ hx ↦ mem_closure.mpr fun _ hL ↦ hL hx
lemma mem_closure_of_mem {s : Set A} {a : A} (ha : a ∈ s) : a ∈ closure s :=
  subset_closure s ha
@[simp] lemma closure_le {s : Set A} {L : ConditionalSubalgebra A} : closure s ≤ L ↔ s ⊆ L :=
  ⟨(subset_closure s).trans, fun h ↦ sInf_le h⟩
lemma closure_mono {s t : Set A} (hst : s ⊆ t) : closure s ≤ closure t :=
  closure_le.mpr (hst.trans (subset_closure t))
@[simp] lemma closure_coe (L : ConditionalSubalgebra A) : closure (L : Set A) = L :=
  le_antisymm (closure_le.mpr Set.Subset.rfl) (subset_closure (L : Set A))
@[simp] lemma closure_empty : closure (∅ : Set A) = ⊥ :=
  le_antisymm (closure_le.mpr (Set.empty_subset _)) bot_le

/-- Galois insertion between `ConditionalSubalgebra.closure` and coercion to `Set A`. -/
def gi : GaloisInsertion (@closure A _) (↑) where
  choice s hs := (closure s).copy s (Set.Subset.antisymm hs (subset_closure s)).symm
  gc _ _ := closure_le
  le_l_u L := subset_closure (L : Set A)
  choice_eq s hs := copy_eq (closure s) s (Set.Subset.antisymm hs (subset_closure s)).symm

/-- Preimage of a conditional subalgebra along a `ConditionalHom`. -/
def comap (f : ConditionalHom A B) (M : ConditionalSubalgebra B) : ConditionalSubalgebra A where
  toBooleanSubalgebra := M.toBooleanSubalgebra.comap f.toBoundedLatticeHom
  condi_mem' {a b} ha hb := by
    change f (a ▷ b) ∈ M
    rw [ConditionalHomClass.map_condi]
    exact M.condi_mem ha hb

@[simp, norm_cast] lemma coe_comap (f : ConditionalHom A B) (M : ConditionalSubalgebra B) :
    (M.comap f : Set A) = f ⁻¹' M := rfl
@[simp] lemma mem_comap {f : ConditionalHom A B} {M : ConditionalSubalgebra B} {a : A} :
    a ∈ M.comap f ↔ f a ∈ M := Iff.rfl
@[simp] lemma comap_id (L : ConditionalSubalgebra A) : L.comap (ConditionalHom.id A) = L := rfl
@[simp] lemma comap_comap {C : Type*} [ConditionalAlgebra C] (N : ConditionalSubalgebra C)
    (g : ConditionalHom B C) (f : ConditionalHom A B) :
    (N.comap g).comap f = N.comap (g.comp f) := rfl

/-- Direct image of a conditional subalgebra along a `ConditionalHom`. -/
def map (f : ConditionalHom A B) (L : ConditionalSubalgebra A) : ConditionalSubalgebra B where
  toBooleanSubalgebra := L.toBooleanSubalgebra.map f.toBoundedLatticeHom
  condi_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a ▷ b, L.condi_mem ha hb, ConditionalHomClass.map_condi f a b⟩

@[simp, norm_cast] lemma coe_map (f : ConditionalHom A B) (L : ConditionalSubalgebra A) :
    (L.map f : Set B) = f '' L := rfl
@[simp] lemma mem_map {f : ConditionalHom A B} {L : ConditionalSubalgebra A} {b : B} :
    b ∈ L.map f ↔ ∃ a ∈ L, f a = b := Iff.rfl
@[simp] lemma map_id (L : ConditionalSubalgebra A) : L.map (ConditionalHom.id A) = L :=
  coe_inj.mp (Set.image_id _)
@[simp] lemma map_map {C : Type*} [ConditionalAlgebra C] (g : ConditionalHom B C)
    (f : ConditionalHom A B) (L : ConditionalSubalgebra A) :
    (L.map f).map g = L.map (g.comp f) := coe_inj.mp (Set.image_image _ _ _)

lemma gc_map_comap (f : ConditionalHom A B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ Set.image_subset_iff

end ConditionalSubalgebra

end Subalgebras

end Papers.arxiv_2404_13480
