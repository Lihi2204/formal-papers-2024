module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Akbar Tabatabai, "On Geometric
   Implications", arXiv:2405.04625 (arXiv:2405.04625v1), https://arxiv.org/abs/2405.04625, DOI:
   https://doi.org/10.1007/s11225-023-10094-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.LatticeIntervals

/-!
# Implications, Strong Algebras, and Weakly Boolean Characterizations

This module develops the algebraic theory of implications on bounded distributive lattices,
strong algebras and their homomorphisms and embeddings, standard and transfer constructions of
implications, open, closed, and weakly Boolean implications, the interval Boolean algebra
characterization of weakly Boolean implications, and lifting of implications and weakly Boolean
implications along bounded distributive lattice homomorphisms (`arXiv:2405.04625v1`) under
standard Lean axioms.

## Main declarations

- **Implications and strong algebras**:
  - `Order.IsImplication`, `Order.isImplication_iff_eq_top_of_le_and_trans`: definition of an
    implication on a bounded distributive lattice and its two-axiom characterization.
  - `Order.IsMeetInternalizing`, `Order.IsJoinInternalizing`, `Order.impNeg`: meet-internalizing
    and join-internalizing predicates and implication-induced negation `a ↦ imp a ⊥`.
  - `Order.StrongAlgebra`, `Order.StrongAlgebra.neg`: bundled strong algebras `(A, →)` and their
    equational and order calculus.
  - `Order.StrongAlgebraHom`, `Order.StrongAlgebraEmbedding`: bounded lattice homomorphisms and
    order embeddings preserving implication.
- **Canonical examples and transfer of implications**:
  - `Order.trivialImplication`, `Order.StrongAlgebra.trivial`: constant-`⊤` implication.
  - `Order.isImplication_himp`, `Order.StrongAlgebra.ofHeyting`: Heyting implication `⇨`.
  - `Order.booleanImplication`, `Order.StrongAlgebra.ofBoolean`: classical implication `aᶜ ⊔ b`.
  - `Order.transferImplication`, `Order.StrongAlgebra.transfer`: pullback-pushforward transfer
    `g (impB (f a) (f b))` along a monotone map `f` and finite-meet-preserving map `g`.
- **Open, closed, and weakly Boolean implications**:
  - `Order.IsOpenImplication`, `Order.IsClosedImplication`, `Order.IsWeaklyBooleanImplication`,
    `Order.StrongAlgebra.IsOpen`, `Order.StrongAlgebra.IsClosed`,
    `Order.StrongAlgebra.IsWeaklyBoolean`: open, closed, and weakly Boolean predicates.
  - `Order.StrongAlgebra.isWeaklyBoolean_iff_sequent`: classical right-implication sequent rule
    characterization `c ⊓ a ≤ b ⊔ d → c ≤ imp a b ⊔ d`.
  - `Order.StrongAlgebra.isOpen_iff_le_imp_inf`, `Order.StrongAlgebra.le_imp_of_isOpen`,
    `Order.StrongAlgebra.inf_neg_top_eq_inf_neg_of_isOpen`,
    `Order.StrongAlgebra.isClosed_iff_imp_sup_sup_eq_top`,
    `Order.StrongAlgebra.sup_neg_eq_top_of_isClosed`,
    `Order.StrongAlgebra.le_neg_sup_of_inf_le_of_isClosed`: equational characterizations and
    identities for open and closed strong algebras.
  - `Order.StrongAlgebra.isClosed_ofHeyting_iff`, `Order.booleanCoreImplication`,
    `Order.StrongAlgebra.ofBooleanCore`: Boolean characterization of closed Heyting implications
    and the core-relativized Boolean family `aᶜ ⊔ b ⊔ m`.
  - `Order.StrongAlgebra.isOpen_transfer`, `Order.StrongAlgebra.isClosed_transfer`,
    `Order.StrongAlgebra.isOpen_transfer_of_galoisConnection`,
    `Order.StrongAlgebra.isClosed_transfer_of_galoisConnection`: preservation of openness and
    closedness under implication transfer and adjunctions.
- **Interval Boolean algebra characterization and lifting**:
  - `Order.StrongAlgebra.imp_eq_neg_sup`, `Order.StrongAlgebra.isCompl_icc_neg`,
    `Order.StrongAlgebra.complementedLattice_icc_neg_top`,
    `Order.StrongAlgebra.booleanAlgebraIccNegTop`,
    `Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq`: structure and uniqueness of weakly
    Boolean strong algebras via complements in `Set.Icc (SA.neg ⊤) ⊤`.
  - `Order.iccCompl`, `Order.StrongAlgebra.ofIcc`,
    `Order.StrongAlgebra.isWeaklyBoolean_iff_exists_eq_ofBooleanCore`: converse construction from a
    complemented upper interval `Set.Icc m ⊤` and classification over Boolean algebras.
  - `Order.StrongAlgebra.liftOfLeftInverse`, `Order.StrongAlgebra.liftOfLeftInverseHom`,
    `Order.StrongAlgebra.exists_lift_of_leftInverse`,
    `Order.StrongAlgebra.existsUnique_wbi_lift_of_surjective`,
    `Order.StrongAlgebra.existsUnique_wbi_lift_of_booleanAlgebra`: lifting implications along
    retractable morphisms and unique lifting of weakly Boolean implications along surjective
    morphisms or into Boolean algebras.

## Source correspondence

- `main.tex` (`arXiv:2405.04625v1`):
  - Section 1, Definition 1.1: `Order.IsImplication`,
    `Order.IsMeetInternalizing`, `Order.IsJoinInternalizing`, `Order.impNeg`,
    `Order.StrongAlgebra`, `Order.StrongAlgebraHom`, `Order.StrongAlgebraEmbedding`.
  - Section 1, Remark 1.2:
    `Order.isImplication_iff_eq_top_of_le_and_trans`.
  - Section 1, Example 1.3: `Order.trivialImplication`,
    `Order.StrongAlgebra.trivial`, `Order.isImplication_himp`, `Order.StrongAlgebra.ofHeyting`,
    `Order.booleanImplication`, `Order.StrongAlgebra.ofBoolean`, `Order.transferImplication`,
    `Order.StrongAlgebra.transfer`.
  - Section 3, Definition 3.1: `Order.IsOpenImplication`,
    `Order.IsClosedImplication`, `Order.IsWeaklyBooleanImplication`, `Order.StrongAlgebra.IsOpen`,
    `Order.StrongAlgebra.IsClosed`, `Order.StrongAlgebra.IsWeaklyBoolean`.
  - Section 3, Remark 3.2:
    `Order.StrongAlgebra.isWeaklyBoolean_iff_sequent`.
  - Section 3, Lemma 3.3:
    `Order.StrongAlgebra.isOpen_iff_le_imp_inf`, `Order.StrongAlgebra.le_imp_of_isOpen`,
    `Order.StrongAlgebra.inf_neg_top_eq_inf_neg_of_isOpen`,
    `Order.StrongAlgebra.isClosed_iff_imp_sup_sup_eq_top`,
    `Order.StrongAlgebra.sup_neg_eq_top_of_isClosed`,
    `Order.StrongAlgebra.le_neg_sup_of_inf_le_of_isClosed`.
  - Section 3, Example 3.4: `Order.StrongAlgebra.isWeaklyBoolean_trivial`,
    `Order.StrongAlgebra.isOpen_ofHeyting`, `Order.StrongAlgebra.isClosed_ofHeyting_iff`,
    `Order.booleanCoreImplication`, `Order.StrongAlgebra.ofBooleanCore`,
    `Order.StrongAlgebra.isWeaklyBoolean_ofBooleanCore`.
  - Section 3, Theorem 3.10 and Remark 3.11:
    `Order.StrongAlgebra.isOpen_transfer`, `Order.StrongAlgebra.isClosed_transfer`,
    `Order.StrongAlgebra.isOpen_transfer_of_galoisConnection`,
    `Order.StrongAlgebra.isClosed_transfer_of_galoisConnection`.
  - Section 3, Theorem 3.12 and Remark 3.13:
    `Order.StrongAlgebra.imp_eq_neg_sup`, `Order.StrongAlgebra.neg_top_le_neg`,
    `Order.StrongAlgebra.isCompl_icc_neg`, `Order.StrongAlgebra.complementedLattice_icc_neg_top`,
    `Order.StrongAlgebra.booleanAlgebraIccNegTop`,
    `Order.StrongAlgebra.eq_of_isWeaklyBoolean_of_neg_top_eq`, `Order.iccCompl`,
    `Order.StrongAlgebra.ofIcc`, `Order.StrongAlgebra.isWeaklyBoolean_ofIcc`,
    `Order.StrongAlgebra.isWeaklyBoolean_iff_exists_eq_ofBooleanCore`.
  - Section 4, Lemma 4.1: `Order.StrongAlgebra.exists_lift_of_leftInverse`,
    `Order.StrongAlgebra.existsUnique_wbi_lift_of_surjective`,
    `Order.StrongAlgebra.existsUnique_wbi_lift_of_booleanAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_04625

/-- Every closed interval `Set.Icc a b` in a distributive lattice inherits a distributive lattice
structure from the ambient lattice. -/
scoped instance instDistribLatticeIcc {α : Type*} [DistribLattice α] {a b : α} :
    DistribLattice (Set.Icc a b) where
  le_sup_inf _ _ _ := le_sup_inf

/-- Any element `a` of an order with top satisfies `Fact (a ≤ ⊤)`, enabling `BoundedOrder`
synthesis on upper-closed intervals `Set.Icc a ⊤`. -/
scoped instance instFactLeTop {α : Type*} [LE α] [OrderTop α] (a : α) :
    Fact (a ≤ ⊤) := ⟨le_top⟩

namespace Order

/-! ### Section 1: Implications, Strong Algebras, and Morphisms -/

section Defs

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- A binary operation `imp` on a bounded distributive lattice `A` is an *implication* if it is
antitone in its first argument, monotone in its second argument, internally reflexive
(`imp a a = ⊤`), and internally transitive (`imp a b ⊓ imp b c ≤ imp a c`). -/
def IsImplication (imp : A → A → A) : Prop :=
  (∀ b : A, Antitone (fun a ↦ imp a b)) ∧ (∀ a : A, Monotone (fun b ↦ imp a b)) ∧
    (∀ a : A, imp a a = ⊤) ∧ (∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c)

/-- Definitional equality for `Order.IsImplication`. -/
theorem isImplication_def (imp : A → A → A) :
    IsImplication imp = ((∀ b : A, Antitone (fun a ↦ imp a b)) ∧
      (∀ a : A, Monotone (fun b ↦ imp a b)) ∧ (∀ a : A, imp a a = ⊤) ∧
      (∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c)) := rfl

@[simp, grind =] theorem isImplication_iff {imp : A → A → A} :
    IsImplication imp ↔ (∀ b : A, Antitone (fun a ↦ imp a b)) ∧
      (∀ a : A, Monotone (fun b ↦ imp a b)) ∧ (∀ a : A, imp a a = ⊤) ∧
      (∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c) := Iff.rfl

/-- Equivalent two-axiom characterization of implications: `imp` is an implication on `A` if and
only if `a ≤ b` implies `imp a b = ⊤` and `imp` is internally transitive. -/
theorem isImplication_iff_eq_top_of_le_and_trans {imp : A → A → A} :
    IsImplication imp ↔
      (∀ a b : A, a ≤ b → imp a b = ⊤) ∧ (∀ a b c : A, imp a b ⊓ imp b c ≤ imp a c) := by
  refine ⟨fun ⟨_, hmono, hrefl, htrans⟩ ↦ ⟨fun a b hab ↦ top_unique ?_, htrans⟩,
    fun ⟨htop, htrans⟩ ↦
      ⟨fun b a₁ a₂ ha ↦ ?_, fun a b₁ b₂ hb ↦ ?_, fun a ↦ htop a a le_rfl, htrans⟩⟩
  · exact hrefl a ▸ hmono a hab
  · simpa [htop a₁ a₂ ha] using htrans a₁ a₂ b
  · simpa [htop b₁ b₂ hb] using htrans a b₁ b₂

end Defs

/-- A binary operation `imp` is *meet-internalizing* if it distributes over binary meets in its
second argument: `imp a (b ⊓ c) = imp a b ⊓ imp a c`. -/
def IsMeetInternalizing {A : Type*} [SemilatticeInf A] (imp : A → A → A) : Prop :=
  ∀ a b c : A, imp a (b ⊓ c) = imp a b ⊓ imp a c

/-- Definitional equality for `Order.IsMeetInternalizing`. -/
theorem isMeetInternalizing_def {A : Type*} [SemilatticeInf A] (imp : A → A → A) :
    IsMeetInternalizing imp = ∀ a b c : A, imp a (b ⊓ c) = imp a b ⊓ imp a c := rfl

@[simp, grind =] theorem isMeetInternalizing_iff {A : Type*} [SemilatticeInf A]
    {imp : A → A → A} :
    IsMeetInternalizing imp ↔ ∀ a b c : A, imp a (b ⊓ c) = imp a b ⊓ imp a c := Iff.rfl

/-- A binary operation `imp` is *join-internalizing* if binary joins in its first argument become
meets: `imp (a ⊔ b) c = imp a c ⊓ imp b c`. -/
def IsJoinInternalizing {A : Type*} [Lattice A] (imp : A → A → A) : Prop :=
  ∀ a b c : A, imp (a ⊔ b) c = imp a c ⊓ imp b c

/-- Definitional equality for `Order.IsJoinInternalizing`. -/
theorem isJoinInternalizing_def {A : Type*} [Lattice A] (imp : A → A → A) :
    IsJoinInternalizing imp = ∀ a b c : A, imp (a ⊔ b) c = imp a c ⊓ imp b c := rfl

@[simp, grind =] theorem isJoinInternalizing_iff {A : Type*} [Lattice A] {imp : A → A → A} :
    IsJoinInternalizing imp ↔ ∀ a b c : A, imp (a ⊔ b) c = imp a c ⊓ imp b c := Iff.rfl

/-- The negation operation `¬a = imp a ⊥` associated with a binary operation `imp` on a type with
bottom element `⊥`. -/
def impNeg {A : Type*} [Bot A] (imp : A → A → A) (a : A) : A := imp a ⊥

/-- Definitional equality for `Order.impNeg`. -/
theorem impNeg_def {A : Type*} [Bot A] (imp : A → A → A) : impNeg imp = fun a ↦ imp a ⊥ := rfl

@[simp, grind =] theorem impNeg_apply {A : Type*} [Bot A] (imp : A → A → A) (a : A) :
    impNeg imp a = imp a ⊥ := rfl

/-- A *strong algebra* over a bounded distributive lattice `A` equips `A` with an implication
operator `imp : A → A → A`. -/
@[ext]
structure StrongAlgebra (A : Type*) [DistribLattice A] [BoundedOrder A] where
  /-- The binary implication operation on `A`. -/
  imp : A → A → A
  /-- Proof that `imp` satisfies the axioms of an implication. -/
  isImplication : IsImplication imp

namespace StrongAlgebra

section Basic

variable {A : Type*} [DistribLattice A] [BoundedOrder A] (SA : StrongAlgebra A)

/-- The implication-induced negation `¬a = SA.imp a ⊥` of a strong algebra `SA`. -/
def neg (a : A) : A := SA.imp a ⊥

/-- `StrongAlgebra.neg` coincides with `Order.impNeg SA.imp`. -/
theorem neg_def : SA.neg = impNeg SA.imp := rfl

@[grind =] theorem neg_apply (a : A) : SA.neg a = SA.imp a ⊥ := rfl

/-- A strong algebra implication is antitone in its first argument. -/
theorem antitone_left (b : A) : Antitone (fun a ↦ SA.imp a b) := SA.isImplication.1 b

/-- A strong algebra implication is monotone in its second argument. -/
theorem monotone_right (a : A) : Monotone (fun b ↦ SA.imp a b) := SA.isImplication.2.1 a

/-- Joint monotonicity/antitonicity of `SA.imp`: contravariant on the left, covariant on the
right. -/
theorem imp_mono {a₁ a₂ b₁ b₂ : A} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    SA.imp a₁ b₁ ≤ SA.imp a₂ b₂ :=
  (SA.antitone_left b₁ ha).trans (SA.monotone_right a₂ hb)

@[simp, grind =] theorem imp_self (a : A) : SA.imp a a = ⊤ := SA.isImplication.2.2.1 a

/-- Internal transitivity `SA.imp a b ⊓ SA.imp b c ≤ SA.imp a c`. -/
theorem imp_trans (a b c : A) : SA.imp a b ⊓ SA.imp b c ≤ SA.imp a c :=
  SA.isImplication.2.2.2 a b c

/-- Order-reflection into top: if `a ≤ b`, then `SA.imp a b = ⊤`. -/
theorem imp_eq_top_of_le {a b : A} (h : a ≤ b) : SA.imp a b = ⊤ :=
  (isImplication_iff_eq_top_of_le_and_trans.mp SA.isImplication).1 a b h

@[simp, grind =] theorem imp_top (a : A) : SA.imp a ⊤ = ⊤ := SA.imp_eq_top_of_le le_top

@[simp, grind =] theorem bot_imp (b : A) : SA.imp ⊥ b = ⊤ := SA.imp_eq_top_of_le bot_le

@[simp, grind =] theorem neg_bot : SA.neg ⊥ = ⊤ := SA.bot_imp ⊥

/-- Implication-induced negation `SA.neg` is antitone. -/
theorem antitone_neg : Antitone SA.neg := SA.antitone_left ⊥

/-- In every strong algebra, `SA.neg ⊤ ≤ SA.neg a` for all `a`. -/
theorem neg_top_le_neg (a : A) : SA.neg ⊤ ≤ SA.neg a := SA.antitone_neg le_top

end Basic

end StrongAlgebra

/-! ### Strong Algebra Homomorphisms and Embeddings -/

/-- A *strong algebra homomorphism* between strong algebras `SA` and `SB` is a bounded lattice
homomorphism preserving the implication operation. -/
structure StrongAlgebraHom {A B : Type*} [DistribLattice A] [BoundedOrder A]
    [DistribLattice B] [BoundedOrder B] (SA : StrongAlgebra A) (SB : StrongAlgebra B)
    extends BoundedLatticeHom A B where
  /-- Preservation of the binary implication operation. -/
  protected map_imp' : ∀ a b : A, toFun (SA.imp a b) = SB.imp (toFun a) (toFun b)

namespace StrongAlgebraHom

section Basic

variable {A B C D : Type*} [DistribLattice A] [BoundedOrder A]
  [DistribLattice B] [BoundedOrder B] [DistribLattice C] [BoundedOrder C]
  [DistribLattice D] [BoundedOrder D]
  {SA : StrongAlgebra A} {SB : StrongAlgebra B} {SC : StrongAlgebra C} {SD : StrongAlgebra D}

/-- `FunLike` instance coercing a `StrongAlgebraHom` to its underlying function. -/
instance instFunLike : FunLike (StrongAlgebraHom SA SB) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩ := g
    congr

/-- `BoundedLatticeHomClass` instance for `StrongAlgebraHom`. -/
instance instBoundedLatticeHomClass : BoundedLatticeHomClass (StrongAlgebraHom SA SB) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

@[simp] theorem coe_toBoundedLatticeHom (f : StrongAlgebraHom SA SB) :
    ⇑f.toBoundedLatticeHom = f := rfl

@[simp] theorem coe_mk (f : BoundedLatticeHom A B) (hf) :
    ⇑(StrongAlgebraHom.mk (SA := SA) (SB := SB) f hf) = f := rfl

@[ext] theorem ext {f g : StrongAlgebraHom SA SB} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_imp (f : StrongAlgebraHom SA SB) (a b : A) :
    f (SA.imp a b) = SB.imp (f a) (f b) := f.map_imp' a b

@[simp, grind =] theorem map_neg (f : StrongAlgebraHom SA SB) (a : A) :
    f (SA.neg a) = SB.neg (f a) := by
  rw [StrongAlgebra.neg_apply, StrongAlgebra.neg_apply, f.map_imp, map_bot]

/-- The identity strong algebra homomorphism on `SA`. -/
protected def id (SA : StrongAlgebra A) : StrongAlgebraHom SA SA where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_imp' _ _ := rfl

/-- `Inhabited` instance on endomorphisms `StrongAlgebraHom SA SA` via `StrongAlgebraHom.id`. -/
instance instInhabited : Inhabited (StrongAlgebraHom SA SA) := ⟨StrongAlgebraHom.id SA⟩

@[simp] theorem coe_id (SA : StrongAlgebra A) : ⇑(StrongAlgebraHom.id SA) = _root_.id := rfl

@[grind =] theorem id_apply (SA : StrongAlgebra A) (a : A) : StrongAlgebraHom.id SA a = a := rfl

/-- Composition of strong algebra homomorphisms `f : SB → SC` and `g : SA → SB`. -/
def comp (f : StrongAlgebraHom SB SC) (g : StrongAlgebraHom SA SB) : StrongAlgebraHom SA SC where
  toBoundedLatticeHom := f.toBoundedLatticeHom.comp g.toBoundedLatticeHom
  map_imp' a b := by simp

@[simp] theorem coe_comp (f : StrongAlgebraHom SB SC) (g : StrongAlgebraHom SA SB) :
    ⇑(f.comp g) = f ∘ g := rfl

@[simp, grind =] theorem comp_apply (f : StrongAlgebraHom SB SC) (g : StrongAlgebraHom SA SB)
    (a : A) : (f.comp g) a = f (g a) := rfl

@[simp] theorem comp_assoc (f : StrongAlgebraHom SC SD) (g : StrongAlgebraHom SB SC)
    (h : StrongAlgebraHom SA SB) : (f.comp g).comp h = f.comp (g.comp h) := rfl

@[simp] theorem comp_id (f : StrongAlgebraHom SA SB) : f.comp (StrongAlgebraHom.id SA) = f := rfl

@[simp] theorem id_comp (f : StrongAlgebraHom SA SB) : (StrongAlgebraHom.id SB).comp f = f := rfl

end Basic

end StrongAlgebraHom

/-- A *strong algebra embedding* from `SA` into `SB` is a strong algebra homomorphism that is also
an order embedding (`f a ≤ f b ↔ a ≤ b`). -/
structure StrongAlgebraEmbedding {A B : Type*} [DistribLattice A] [BoundedOrder A]
    [DistribLattice B] [BoundedOrder B] (SA : StrongAlgebra A) (SB : StrongAlgebra B)
    extends StrongAlgebraHom SA SB where
  /-- Order-embedding property: `toFun a ≤ toFun b ↔ a ≤ b`. -/
  protected map_le_map_iff' : ∀ {a b : A}, toFun a ≤ toFun b ↔ a ≤ b

namespace StrongAlgebraEmbedding

section Basic

variable {A B C D : Type*} [DistribLattice A] [BoundedOrder A]
  [DistribLattice B] [BoundedOrder B] [DistribLattice C] [BoundedOrder C]
  [DistribLattice D] [BoundedOrder D]
  {SA : StrongAlgebra A} {SB : StrongAlgebra B} {SC : StrongAlgebra C} {SD : StrongAlgebra D}

/-- `FunLike` instance coercing a `StrongAlgebraEmbedding` to its underlying function. -/
instance instFunLike : FunLike (StrongAlgebraEmbedding SA SB) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    congr
    exact DFunLike.coe_injective h

/-- `BoundedLatticeHomClass` instance for `StrongAlgebraEmbedding`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (StrongAlgebraEmbedding SA SB) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

@[simp] theorem coe_toStrongAlgebraHom (f : StrongAlgebraEmbedding SA SB) :
    ⇑f.toStrongAlgebraHom = f := rfl

@[simp] theorem coe_mk (f : StrongAlgebraHom SA SB) (hf) :
    ⇑(StrongAlgebraEmbedding.mk f hf) = f := rfl

@[ext] theorem ext {f g : StrongAlgebraEmbedding SA SB} (h : ∀ a : A, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp, grind =] theorem map_le_map_iff (f : StrongAlgebraEmbedding SA SB) {a b : A} :
    f a ≤ f b ↔ a ≤ b := f.map_le_map_iff'

@[simp, grind =] theorem map_lt_map_iff (f : StrongAlgebraEmbedding SA SB) {a b : A} :
    f a < f b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, f.map_le_map_iff, f.map_le_map_iff]

/-- Every strong algebra embedding is injective. -/
theorem injective (f : StrongAlgebraEmbedding SA SB) : Function.Injective f :=
  fun _ _ h ↦ le_antisymm (f.map_le_map_iff.mp h.le) (f.map_le_map_iff.mp h.ge)

@[simp, grind =] theorem map_eq_map_iff (f : StrongAlgebraEmbedding SA SB) {a b : A} :
    f a = f b ↔ a = b := f.injective.eq_iff

@[simp, grind =] theorem map_imp (f : StrongAlgebraEmbedding SA SB) (a b : A) :
    f (SA.imp a b) = SB.imp (f a) (f b) := f.map_imp' a b

@[simp, grind =] theorem map_neg (f : StrongAlgebraEmbedding SA SB) (a : A) :
    f (SA.neg a) = SB.neg (f a) := f.toStrongAlgebraHom.map_neg a

/-- View a `StrongAlgebraEmbedding` as an `OrderEmbedding` (`A ↪o B`). -/
def toOrderEmbedding (f : StrongAlgebraEmbedding SA SB) : A ↪o B :=
  ⟨⟨f, f.injective⟩, f.map_le_map_iff⟩

@[simp] theorem coe_toOrderEmbedding (f : StrongAlgebraEmbedding SA SB) :
    ⇑f.toOrderEmbedding = f := rfl

/-- The identity strong algebra embedding on `SA`. -/
protected def id (SA : StrongAlgebra A) : StrongAlgebraEmbedding SA SA where
  toStrongAlgebraHom := StrongAlgebraHom.id SA
  map_le_map_iff' := Iff.rfl

/-- `Inhabited` instance on `StrongAlgebraEmbedding SA SA` via `StrongAlgebraEmbedding.id`. -/
instance instInhabited : Inhabited (StrongAlgebraEmbedding SA SA) := ⟨StrongAlgebraEmbedding.id SA⟩

@[simp] theorem coe_id (SA : StrongAlgebra A) : ⇑(StrongAlgebraEmbedding.id SA) = _root_.id := rfl

@[grind =] theorem id_apply (SA : StrongAlgebra A) (a : A) :
    StrongAlgebraEmbedding.id SA a = a := rfl

/-- Composition of strong algebra embeddings `f : SB → SC` and `g : SA → SB`. -/
def comp (f : StrongAlgebraEmbedding SB SC) (g : StrongAlgebraEmbedding SA SB) :
    StrongAlgebraEmbedding SA SC where
  toStrongAlgebraHom := f.toStrongAlgebraHom.comp g.toStrongAlgebraHom
  map_le_map_iff' := by simp

@[simp] theorem coe_comp (f : StrongAlgebraEmbedding SB SC) (g : StrongAlgebraEmbedding SA SB) :
    ⇑(f.comp g) = f ∘ g := rfl

@[simp, grind =] theorem comp_apply (f : StrongAlgebraEmbedding SB SC)
    (g : StrongAlgebraEmbedding SA SB) (a : A) : (f.comp g) a = f (g a) := rfl

@[simp] theorem comp_assoc (f : StrongAlgebraEmbedding SC SD) (g : StrongAlgebraEmbedding SB SC)
    (h : StrongAlgebraEmbedding SA SB) : (f.comp g).comp h = f.comp (g.comp h) := rfl

@[simp] theorem comp_id (f : StrongAlgebraEmbedding SA SB) :
    f.comp (StrongAlgebraEmbedding.id SA) = f := rfl

@[simp] theorem id_comp (f : StrongAlgebraEmbedding SA SB) :
    (StrongAlgebraEmbedding.id SB).comp f = f := rfl

end Basic

end StrongAlgebraEmbedding

/-! ### Canonical Examples and Transfer of Implications -/

/-- The *trivial implication* on a type with top element `⊤`, sending every pair `(a, b)` to `⊤`. -/
def trivialImplication (A : Type*) [Top A] : A → A → A := fun _ _ ↦ ⊤

/-- Definitional equality for `Order.trivialImplication`. -/
theorem trivialImplication_def (A : Type*) [Top A] : trivialImplication A = fun _ _ ↦ ⊤ := rfl

@[simp, grind =] theorem trivialImplication_apply {A : Type*} [Top A] (a b : A) :
    trivialImplication A a b = ⊤ := rfl

/-- The constant-`⊤` operation `trivialImplication A` is an implication on any bounded distributive
lattice `A`. -/
theorem isImplication_trivialImplication (A : Type*) [DistribLattice A] [BoundedOrder A] :
    IsImplication (trivialImplication A) :=
  isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_top⟩

/-- The Heyting implication `(· ⇨ ·)` on any `HeytingAlgebra` is an implication. -/
theorem isImplication_himp (A : Type*) [HeytingAlgebra A] :
    IsImplication ((· ⇨ ·) : A → A → A) := by
  refine isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun a b hab ↦ himp_eq_top_iff.mpr hab, ?_⟩
  intro a b c
  rw [le_himp_iff]
  calc
    ((a ⇨ b) ⊓ (b ⇨ c)) ⊓ a = (b ⇨ c) ⊓ ((a ⇨ b) ⊓ a) := by ac_rfl
    _ ≤ (b ⇨ c) ⊓ b := inf_le_inf_left _ himp_inf_le
    _ ≤ c := himp_inf_le

/-- The classical *Boolean implication* `(a, b) ↦ aᶜ ⊔ b` on a Boolean algebra `A`. -/
def booleanImplication (A : Type*) [BooleanAlgebra A] : A → A → A := fun a b ↦ aᶜ ⊔ b

/-- Definitional equality for `Order.booleanImplication`. -/
theorem booleanImplication_def (A : Type*) [BooleanAlgebra A] :
    booleanImplication A = fun a b ↦ aᶜ ⊔ b := rfl

@[simp, grind =] theorem booleanImplication_apply {A : Type*} [BooleanAlgebra A] (a b : A) :
    booleanImplication A a b = aᶜ ⊔ b := rfl

/-- The classical Boolean implication `aᶜ ⊔ b` is an implication on any `BooleanAlgebra`. -/
theorem isImplication_booleanImplication (A : Type*) [BooleanAlgebra A] :
    IsImplication (booleanImplication A) := by
  have heq : booleanImplication A = ((· ⇨ ·) : A → A → A) := by
    ext a b; rw [booleanImplication_apply, himp_eq, sup_comm]
  exact heq ▸ isImplication_himp A

/-- Pullback-pushforward transfer of a binary operation `impB : B → B → B` along maps `f : A → B`
and `g : B → A`, defined by `g (impB (f a) (f b))`. -/
def transferImplication {A B : Type*} (impB : B → B → B) (f : A → B) (g : B → A) (a b : A) : A :=
  g (impB (f a) (f b))

/-- Definitional equality for `Order.transferImplication`. -/
theorem transferImplication_def {A B : Type*} (impB : B → B → B) (f : A → B) (g : B → A) :
    transferImplication impB f g = fun a b ↦ g (impB (f a) (f b)) := rfl

@[simp, grind =] theorem transferImplication_apply {A B : Type*} (impB : B → B → B)
    (f : A → B) (g : B → A) (a b : A) :
    transferImplication impB f g a b = g (impB (f a) (f b)) := rfl

private lemma monotone_of_map_inf {A B : Type*} [SemilatticeInf A] [SemilatticeInf B] {g : B → A}
    (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) : Monotone g := by
  intro x y hxy
  have h : g x = g x ⊓ g y := by rw [← hg_inf, inf_eq_left.mpr hxy]
  exact h.trans_le inf_le_right

/-- If `impB` is an implication on `B`, `f : A → B` is monotone, and `g : B → A` preserves `⊤` and
binary meets, then `transferImplication impB f g` is an implication on `A`. -/
theorem isImplication_transferImplication {A B : Type*} [DistribLattice A] [BoundedOrder A]
    [DistribLattice B] [BoundedOrder B] {impB : B → B → B} (himpB : IsImplication impB)
    {f : A → B} (hf : Monotone f) {g : B → A} (hg_top : g ⊤ = ⊤)
    (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) :
    IsImplication (transferImplication impB f g) := by
  obtain ⟨htopB, htransB⟩ := isImplication_iff_eq_top_of_le_and_trans.mp himpB
  have hg_mono : Monotone g := monotone_of_map_inf hg_inf
  refine isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun a b hab ↦ ?_, fun a b c ↦ ?_⟩
  · rw [transferImplication_apply, htopB (f a) (f b) (hf hab), hg_top]
  · simp only [transferImplication_apply, ← hg_inf]
    exact hg_mono (htransB (f a) (f b) (f c))

namespace StrongAlgebra

/-- The trivial strong algebra on `A`, whose implication is constantly `⊤`. -/
def trivial (A : Type*) [DistribLattice A] [BoundedOrder A] : StrongAlgebra A where
  imp := trivialImplication A
  isImplication := isImplication_trivialImplication A

/-- Definitional equality for `StrongAlgebra.trivial`. -/
theorem trivial_def (A : Type*) [DistribLattice A] [BoundedOrder A] :
    trivial A = ⟨trivialImplication A, isImplication_trivialImplication A⟩ := rfl

@[simp, grind =] theorem trivial_imp {A : Type*} [DistribLattice A] [BoundedOrder A] (a b : A) :
    (trivial A).imp a b = ⊤ := rfl

@[simp, grind =] theorem trivial_neg {A : Type*} [DistribLattice A] [BoundedOrder A] (a : A) :
    (trivial A).neg a = ⊤ := rfl

/-- Every bounded distributive lattice `A` carries an inhabited `StrongAlgebra A` structure via
`StrongAlgebra.trivial A`. -/
instance instInhabited {A : Type*} [DistribLattice A] [BoundedOrder A] :
    Inhabited (StrongAlgebra A) := ⟨trivial A⟩

/-- The strong algebra on a Heyting algebra `A` given by Heyting implication `(· ⇨ ·)`. -/
def ofHeyting (A : Type*) [HeytingAlgebra A] : StrongAlgebra A where
  imp := (· ⇨ ·)
  isImplication := isImplication_himp A

/-- Definitional equality for `StrongAlgebra.ofHeyting`. -/
theorem ofHeyting_def (A : Type*) [HeytingAlgebra A] :
    ofHeyting A = ⟨(· ⇨ ·), isImplication_himp A⟩ := rfl

@[simp, grind =] theorem ofHeyting_imp {A : Type*} [HeytingAlgebra A] (a b : A) :
    (ofHeyting A).imp a b = a ⇨ b := rfl

@[simp, grind =] theorem ofHeyting_neg {A : Type*} [HeytingAlgebra A] (a : A) :
    (ofHeyting A).neg a = aᶜ := himp_bot a

/-- The strong algebra on a Boolean algebra `A` given by classical implication `aᶜ ⊔ b`. -/
def ofBoolean (A : Type*) [BooleanAlgebra A] : StrongAlgebra A where
  imp := booleanImplication A
  isImplication := isImplication_booleanImplication A

/-- Definitional equality for `StrongAlgebra.ofBoolean`. -/
theorem ofBoolean_def (A : Type*) [BooleanAlgebra A] :
    ofBoolean A = ⟨booleanImplication A, isImplication_booleanImplication A⟩ := rfl

@[simp, grind =] theorem ofBoolean_imp {A : Type*} [BooleanAlgebra A] (a b : A) :
    (ofBoolean A).imp a b = aᶜ ⊔ b := rfl

@[simp, grind =] theorem ofBoolean_neg {A : Type*} [BooleanAlgebra A] (a : A) :
    (ofBoolean A).neg a = aᶜ := sup_bot_eq aᶜ

/-- On a Boolean algebra, `StrongAlgebra.ofBoolean A` agrees with `StrongAlgebra.ofHeyting A`. -/
theorem ofBoolean_eq_ofHeyting (A : Type*) [BooleanAlgebra A] :
    ofBoolean A = ofHeyting A := by
  ext a b; rw [ofBoolean_imp, ofHeyting_imp, himp_eq, sup_comm]

section Transfer

variable {A B : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]

/-- Transfer a strong algebra structure `SB` on `B` to `A` along an order-preserving map
`f : A →o B` and a finite-meet-preserving map `g : B → A` via `g (SB.imp (f a) (f b))`. -/
def transfer (SB : StrongAlgebra B) (f : A →o B) (g : B → A)
    (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) : StrongAlgebra A where
  imp := transferImplication SB.imp f g
  isImplication := isImplication_transferImplication SB.isImplication f.monotone hg_top hg_inf

/-- Definitional equality for `StrongAlgebra.transfer`. -/
theorem transfer_def (SB : StrongAlgebra B) (f : A →o B) (g : B → A)
    (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) :
    SB.transfer f g hg_top hg_inf =
      ⟨transferImplication SB.imp f g,
        isImplication_transferImplication SB.isImplication f.monotone hg_top hg_inf⟩ := rfl

@[simp, grind =] theorem transfer_imp (SB : StrongAlgebra B) (f : A →o B) (g : B → A)
    (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) (a b : A) :
    (SB.transfer f g hg_top hg_inf).imp a b = g (SB.imp (f a) (f b)) := rfl

@[simp, grind =] theorem transfer_neg (SB : StrongAlgebra B) (f : A →o B) (g : B → A)
    (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y) (a : A) :
    (SB.transfer f g hg_top hg_inf).neg a = g (SB.imp (f a) (f ⊥)) := rfl

end Transfer

end StrongAlgebra

/-! ### Section 3: Open, Closed, and Weakly Boolean Implications -/

section OpenClosedDefs

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- An implication `imp` on `A` is *open* if `a ⊓ b ≤ c` implies `a ≤ imp b c` for all
`a, b, c : A`. -/
def IsOpenImplication (imp : A → A → A) : Prop :=
  IsImplication imp ∧ ∀ a b c : A, a ⊓ b ≤ c → a ≤ imp b c

/-- Definitional equality for `Order.IsOpenImplication`. -/
theorem isOpenImplication_def (imp : A → A → A) :
    IsOpenImplication imp = (IsImplication imp ∧ ∀ a b c : A, a ⊓ b ≤ c → a ≤ imp b c) := rfl

@[grind =] theorem isOpenImplication_iff {imp : A → A → A} :
    IsOpenImplication imp ↔ IsImplication imp ∧ ∀ a b c : A, a ⊓ b ≤ c → a ≤ imp b c := Iff.rfl

/-- An implication `imp` on `A` is *closed* if `a ≤ b ⊔ c` implies `imp a b ⊔ c = ⊤` for all
`a, b, c : A`. -/
def IsClosedImplication (imp : A → A → A) : Prop :=
  IsImplication imp ∧ ∀ a b c : A, a ≤ b ⊔ c → imp a b ⊔ c = ⊤

/-- Definitional equality for `Order.IsClosedImplication`. -/
theorem isClosedImplication_def (imp : A → A → A) :
    IsClosedImplication imp = (IsImplication imp ∧ ∀ a b c : A, a ≤ b ⊔ c → imp a b ⊔ c = ⊤) := rfl

@[grind =] theorem isClosedImplication_iff {imp : A → A → A} :
    IsClosedImplication imp ↔ IsImplication imp ∧ ∀ a b c : A, a ≤ b ⊔ c → imp a b ⊔ c = ⊤ :=
  Iff.rfl

/-- An implication `imp` on `A` is *weakly Boolean* if it is both open and closed. -/
def IsWeaklyBooleanImplication (imp : A → A → A) : Prop :=
  IsOpenImplication imp ∧ IsClosedImplication imp

/-- Definitional equality for `Order.IsWeaklyBooleanImplication`. -/
theorem isWeaklyBooleanImplication_def (imp : A → A → A) :
    IsWeaklyBooleanImplication imp = (IsOpenImplication imp ∧ IsClosedImplication imp) := rfl

@[grind =] theorem isWeaklyBooleanImplication_iff {imp : A → A → A} :
    IsWeaklyBooleanImplication imp ↔ IsOpenImplication imp ∧ IsClosedImplication imp := Iff.rfl

end OpenClosedDefs

namespace StrongAlgebra

section OpenClosed

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- A strong algebra `SA` is *open* if `a ⊓ b ≤ c` implies `a ≤ SA.imp b c` for all
`a, b, c : A`. -/
def IsOpen (SA : StrongAlgebra A) : Prop := ∀ a b c : A, a ⊓ b ≤ c → a ≤ SA.imp b c

/-- Definitional equality for `StrongAlgebra.IsOpen`. -/
theorem isOpen_def (SA : StrongAlgebra A) :
    SA.IsOpen = ∀ a b c : A, a ⊓ b ≤ c → a ≤ SA.imp b c := rfl

@[grind =] theorem isOpen_iff {SA : StrongAlgebra A} :
    SA.IsOpen ↔ ∀ a b c : A, a ⊓ b ≤ c → a ≤ SA.imp b c := Iff.rfl

@[simp, grind =] theorem isOpenImplication_imp_iff (SA : StrongAlgebra A) :
    IsOpenImplication SA.imp ↔ SA.IsOpen :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨SA.isImplication, h⟩⟩

/-- A strong algebra `SA` is *closed* if `a ≤ b ⊔ c` implies `SA.imp a b ⊔ c = ⊤` for all
`a, b, c : A`. -/
def IsClosed (SA : StrongAlgebra A) : Prop := ∀ a b c : A, a ≤ b ⊔ c → SA.imp a b ⊔ c = ⊤

/-- Definitional equality for `StrongAlgebra.IsClosed`. -/
theorem isClosed_def (SA : StrongAlgebra A) :
    SA.IsClosed = ∀ a b c : A, a ≤ b ⊔ c → SA.imp a b ⊔ c = ⊤ := rfl

@[grind =] theorem isClosed_iff {SA : StrongAlgebra A} :
    SA.IsClosed ↔ ∀ a b c : A, a ≤ b ⊔ c → SA.imp a b ⊔ c = ⊤ := Iff.rfl

@[simp, grind =] theorem isClosedImplication_imp_iff (SA : StrongAlgebra A) :
    IsClosedImplication SA.imp ↔ SA.IsClosed :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨SA.isImplication, h⟩⟩

/-- A strong algebra `SA` is *weakly Boolean* if it is both open and closed. -/
def IsWeaklyBoolean (SA : StrongAlgebra A) : Prop := SA.IsOpen ∧ SA.IsClosed

/-- Definitional equality for `StrongAlgebra.IsWeaklyBoolean`. -/
theorem isWeaklyBoolean_def (SA : StrongAlgebra A) :
    SA.IsWeaklyBoolean = (SA.IsOpen ∧ SA.IsClosed) := rfl

@[grind =] theorem isWeaklyBoolean_iff {SA : StrongAlgebra A} :
    SA.IsWeaklyBoolean ↔ SA.IsOpen ∧ SA.IsClosed := Iff.rfl

/-- Every weakly Boolean strong algebra is open. -/
theorem IsWeaklyBoolean.isOpen {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) : SA.IsOpen :=
  hSA.1

/-- Every weakly Boolean strong algebra is closed. -/
theorem IsWeaklyBoolean.isClosed {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) : SA.IsClosed :=
  hSA.2

@[simp, grind =] theorem isWeaklyBooleanImplication_imp_iff (SA : StrongAlgebra A) :
    IsWeaklyBooleanImplication SA.imp ↔ SA.IsWeaklyBoolean := by
  rw [isWeaklyBooleanImplication_iff, isWeaklyBoolean_iff, isOpenImplication_imp_iff,
    isClosedImplication_imp_iff]

/-- Sequent-rule characterization of weakly Boolean strong algebras: `SA` is weakly Boolean if and
only if `c ⊓ a ≤ b ⊔ d` implies `c ≤ SA.imp a b ⊔ d` for all `a, b, c, d : A`. -/
theorem isWeaklyBoolean_iff_sequent (SA : StrongAlgebra A) :
    SA.IsWeaklyBoolean ↔ ∀ a b c d : A, c ⊓ a ≤ b ⊔ d → c ≤ SA.imp a b ⊔ d := by
  refine ⟨fun ⟨hOpen, hClosed⟩ a b c d h ↦ ?_, fun hseq ↦ ⟨fun a b c h ↦ ?_, fun a b c h ↦ ?_⟩⟩
  · have ha_top : SA.imp a ⊥ ⊔ a = ⊤ := hClosed a ⊥ a (by simp)
    have hb_imp : b ≤ SA.imp a b := hOpen b a b inf_le_left
    have hneg_imp : SA.imp a ⊥ ≤ SA.imp a b := SA.monotone_right a bot_le
    calc
      c = c ⊓ (SA.imp a ⊥ ⊔ a) := by rw [ha_top, inf_top_eq]
      _ = (c ⊓ SA.imp a ⊥) ⊔ (c ⊓ a) := inf_sup_left c (SA.imp a ⊥) a
      _ ≤ SA.imp a b ⊔ (b ⊔ d) := sup_le_sup (inf_le_right.trans hneg_imp) h
      _ ≤ SA.imp a b ⊔ d := sup_le le_sup_left (sup_le_sup_right hb_imp d)
  · simpa using hseq b c a ⊥ (by simpa using h)
  · exact top_unique (hseq a b ⊤ c (by simpa using h))

/-- Single-inequality variety characterization of open strong algebras: `SA` is open if and only if
`a ≤ SA.imp b (a ⊓ b)` for all `a, b : A`. -/
theorem isOpen_iff_le_imp_inf (SA : StrongAlgebra A) :
    SA.IsOpen ↔ ∀ a b : A, a ≤ SA.imp b (a ⊓ b) :=
  ⟨fun h a b ↦ h a b (a ⊓ b) le_rfl, fun h a b _ habc ↦ (h a b).trans (SA.monotone_right b habc)⟩

/-- In an open strong algebra, `a ≤ SA.imp b a` for all `a, b : A`. -/
theorem le_imp_of_isOpen {SA : StrongAlgebra A} (hSA : SA.IsOpen) (a b : A) :
    a ≤ SA.imp b a := hSA a b a inf_le_left

/-- In an open strong algebra, `a ⊓ SA.neg ⊤ = a ⊓ SA.neg a` for all `a : A`. -/
theorem inf_neg_top_eq_inf_neg_of_isOpen {SA : StrongAlgebra A} (hSA : SA.IsOpen) (a : A) :
    a ⊓ SA.neg ⊤ = a ⊓ SA.neg a := by
  refine le_antisymm (inf_le_inf_left a (SA.neg_top_le_neg a)) (le_inf inf_le_left ?_)
  exact (inf_le_inf_right (SA.neg a) (SA.le_imp_of_isOpen hSA a ⊤)).trans (SA.imp_trans ⊤ a ⊥)

/-- Single-identity variety characterization of closed strong algebras: `SA` is closed if and only
if `SA.imp (a ⊔ b) a ⊔ b = ⊤` for all `a, b : A`. -/
theorem isClosed_iff_imp_sup_sup_eq_top (SA : StrongAlgebra A) :
    SA.IsClosed ↔ ∀ a b : A, SA.imp (a ⊔ b) a ⊔ b = ⊤ := by
  refine ⟨fun h a b ↦ h (a ⊔ b) a b le_rfl, fun h a b c habc ↦ top_unique ?_⟩
  rw [← h b c]
  exact sup_le_sup_right (SA.antitone_left b habc) c

/-- Law of excluded middle `b ⊔ SA.neg b = ⊤` in any closed strong algebra. -/
theorem sup_neg_eq_top_of_isClosed {SA : StrongAlgebra A} (hSA : SA.IsClosed) (b : A) :
    b ⊔ SA.neg b = ⊤ := by
  simpa [sup_comm, neg_apply] using (SA.isClosed_iff_imp_sup_sup_eq_top.mp hSA) ⊥ b

/-- In a closed strong algebra, `c ⊓ a ≤ b` implies `c ≤ SA.neg a ⊔ b`. -/
theorem le_neg_sup_of_inf_le_of_isClosed {SA : StrongAlgebra A} (hSA : SA.IsClosed)
    {a b c : A} (h : c ⊓ a ≤ b) : c ≤ SA.neg a ⊔ b := by
  calc
    c = c ⊓ (a ⊔ SA.neg a) := by rw [SA.sup_neg_eq_top_of_isClosed hSA a, inf_top_eq]
    _ = (c ⊓ a) ⊔ (c ⊓ SA.neg a) := inf_sup_left c a (SA.neg a)
    _ ≤ b ⊔ SA.neg a := sup_le_sup h inf_le_right
    _ = SA.neg a ⊔ b := sup_comm b (SA.neg a)

end OpenClosed

end StrongAlgebra

/-! ### Algebraic Examples of Open, Closed, and Weakly Boolean Implications -/

/-- The core-relativized Boolean implication `(a, b) ↦ aᶜ ⊔ b ⊔ m` on a Boolean algebra `B` with
fixed core `m : B`. -/
def booleanCoreImplication {B : Type*} [BooleanAlgebra B] (m : B) (a b : B) : B := aᶜ ⊔ b ⊔ m

/-- Definitional equality for `Order.booleanCoreImplication`. -/
theorem booleanCoreImplication_def {B : Type*} [BooleanAlgebra B] (m : B) :
    booleanCoreImplication m = fun a b ↦ aᶜ ⊔ b ⊔ m := rfl

@[simp, grind =] theorem booleanCoreImplication_apply {B : Type*} [BooleanAlgebra B]
    (m a b : B) : booleanCoreImplication m a b = aᶜ ⊔ b ⊔ m := rfl

/-- For any element `m` of a Boolean algebra `B`, `booleanCoreImplication m` is an implication. -/
theorem isImplication_booleanCoreImplication {B : Type*} [BooleanAlgebra B] (m : B) :
    IsImplication (booleanCoreImplication m) := by
  refine isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun a b hab ↦ top_unique ?_, fun a b c ↦ ?_⟩
  · calc
      ⊤ = aᶜ ⊔ a := compl_sup_eq_top.symm
      _ ≤ aᶜ ⊔ b := sup_le_sup_left hab aᶜ
      _ ≤ aᶜ ⊔ b ⊔ m := le_sup_left
  · simp only [booleanCoreImplication_apply, ← sup_inf_right]
    refine sup_le_sup_right ?_ m
    rw [inf_sup_left, inf_sup_right, inf_compl_eq_bot, sup_bot_eq]
    exact sup_le_sup inf_le_left inf_le_right

namespace StrongAlgebra

@[simp] theorem isOpen_trivial (A : Type*) [DistribLattice A] [BoundedOrder A] :
    (trivial A).IsOpen := fun _ _ _ _ ↦ le_top

@[simp] theorem isClosed_trivial (A : Type*) [DistribLattice A] [BoundedOrder A] :
    (trivial A).IsClosed := fun _ _ _ _ ↦ by simp

@[simp] theorem isWeaklyBoolean_trivial (A : Type*) [DistribLattice A] [BoundedOrder A] :
    (trivial A).IsWeaklyBoolean := ⟨isOpen_trivial A, isClosed_trivial A⟩

@[simp] theorem isOpen_ofHeyting (A : Type*) [HeytingAlgebra A] :
    (ofHeyting A).IsOpen := fun _ _ _ h ↦ le_himp_iff.mpr h

/-- The Heyting strong algebra on `A` is closed if and only if `A` is a complemented lattice
(i.e. Boolean). -/
theorem isClosed_ofHeyting_iff (A : Type*) [HeytingAlgebra A] :
    (ofHeyting A).IsClosed ↔ ComplementedLattice A := by
  refine ⟨fun hClosed ↦ ⟨fun a ↦ ?_⟩, fun hCompl ↦ ?_⟩
  · refine ⟨aᶜ, disjoint_compl_right, codisjoint_iff.mpr ?_⟩
    simpa using (ofHeyting A).sup_neg_eq_top_of_isClosed hClosed a
  · rw [isClosed_iff_imp_sup_sup_eq_top]
    intro a b
    obtain ⟨c, hc⟩ := @exists_isCompl A _ _ hCompl b
    refine top_unique ?_
    rw [← hc.sup_eq_top, sup_comm b c]
    refine sup_le_sup_right (le_himp_iff.mpr ?_) b
    rw [inf_sup_left, inf_comm c b, hc.inf_eq_bot, sup_bot_eq]
    exact inf_le_right

/-- The Heyting strong algebra on `A` is weakly Boolean if and only if `A` is a complemented
lattice. -/
theorem isWeaklyBoolean_ofHeyting_iff (A : Type*) [HeytingAlgebra A] :
    (ofHeyting A).IsWeaklyBoolean ↔ ComplementedLattice A := by
  rw [isWeaklyBoolean_iff, and_iff_right (isOpen_ofHeyting A), isClosed_ofHeyting_iff]

@[simp] theorem isOpen_ofBoolean (A : Type*) [BooleanAlgebra A] : (ofBoolean A).IsOpen := by
  rw [ofBoolean_eq_ofHeyting]; exact isOpen_ofHeyting A

@[simp] theorem isClosed_ofBoolean (A : Type*) [BooleanAlgebra A] : (ofBoolean A).IsClosed := by
  rw [ofBoolean_eq_ofHeyting, isClosed_ofHeyting_iff]; infer_instance

@[simp] theorem isWeaklyBoolean_ofBoolean (A : Type*) [BooleanAlgebra A] :
    (ofBoolean A).IsWeaklyBoolean := ⟨isOpen_ofBoolean A, isClosed_ofBoolean A⟩

section BooleanCore

variable {B : Type*} [BooleanAlgebra B]

/-- The strong algebra on a Boolean algebra `B` with core `m : B`, whose implication is
`(a, b) ↦ aᶜ ⊔ b ⊔ m`. -/
def ofBooleanCore (m : B) : StrongAlgebra B where
  imp := booleanCoreImplication m
  isImplication := isImplication_booleanCoreImplication m

/-- Definitional equality for `StrongAlgebra.ofBooleanCore`. -/
theorem ofBooleanCore_def (m : B) :
    ofBooleanCore m = ⟨booleanCoreImplication m, isImplication_booleanCoreImplication m⟩ := rfl

@[simp, grind =] theorem ofBooleanCore_imp (m a b : B) :
    (ofBooleanCore m).imp a b = aᶜ ⊔ b ⊔ m := rfl

@[simp, grind =] theorem ofBooleanCore_neg (m a : B) :
    (ofBooleanCore m).neg a = aᶜ ⊔ m := by simp [neg_apply]

/-- The core `m` of `ofBooleanCore m` is recovered as `(ofBooleanCore m).neg ⊤`. -/
@[grind =] theorem ofBooleanCore_neg_top (m : B) : (ofBooleanCore m).neg ⊤ = m := by simp

@[simp] theorem ofBooleanCore_bot :
    ofBooleanCore (⊥ : B) = ofBoolean B := by ext a b; simp

@[simp] theorem ofBooleanCore_top :
    ofBooleanCore (⊤ : B) = trivial B := by ext a b; simp

@[simp] theorem isOpen_ofBooleanCore (m : B) : (ofBooleanCore m).IsOpen := by
  rw [isOpen_iff_le_imp_inf]
  intro a b
  calc
    a ≤ bᶜ ⊔ a := le_sup_right
    _ = (bᶜ ⊔ a) ⊓ (bᶜ ⊔ b) := by rw [compl_sup_eq_top, inf_top_eq]
    _ = bᶜ ⊔ (a ⊓ b) := by rw [sup_inf_left]
    _ ≤ bᶜ ⊔ (a ⊓ b) ⊔ m := le_sup_left

@[simp] theorem isClosed_ofBooleanCore (m : B) : (ofBooleanCore m).IsClosed := by
  rw [isClosed_iff_imp_sup_sup_eq_top]
  intro a b
  refine top_unique ?_
  calc
    ⊤ = (a ⊔ b)ᶜ ⊔ (a ⊔ b) := compl_sup_eq_top.symm
    _ = ((a ⊔ b)ᶜ ⊔ a) ⊔ b := by ac_rfl
    _ ≤ ((a ⊔ b)ᶜ ⊔ a ⊔ m) ⊔ b := sup_le_sup_right le_sup_left b

@[simp] theorem isWeaklyBoolean_ofBooleanCore (m : B) :
    (ofBooleanCore m).IsWeaklyBoolean := ⟨isOpen_ofBooleanCore m, isClosed_ofBooleanCore m⟩

end BooleanCore

/-! ### Preservation of Openness and Closedness under Transfer -/

section TransferOpenClosed

variable {A B : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]

/-- If `SB` is open, `f` preserves binary meets, and `a ≤ g (f a)` for all `a`, then the
transferred strong algebra `SB.transfer f g hg_top hg_inf` is open. -/
theorem isOpen_transfer {SB : StrongAlgebra B} (hSB : SB.IsOpen)
    {f : A →o B} {g : B → A} (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y)
    (hf_inf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b) (hgf : ∀ a : A, a ≤ g (f a)) :
    (SB.transfer f g hg_top hg_inf).IsOpen := by
  rw [isOpen_iff_le_imp_inf]
  have hg_mono : Monotone g := monotone_of_map_inf hg_inf
  intro a b
  rw [transfer_imp, hf_inf]
  exact (hgf a).trans (hg_mono ((SB.isOpen_iff_le_imp_inf.mp hSB) (f a) (f b)))

/-- If `SB` is closed, `f` preserves binary joins, and `c ⊔ f a = ⊤` implies `g c ⊔ a = ⊤`, then
the transferred strong algebra `SB.transfer f g hg_top hg_inf` is closed. -/
theorem isClosed_transfer {SB : StrongAlgebra B} (hSB : SB.IsClosed)
    {f : A →o B} {g : B → A} (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y)
    (hf_sup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b)
    (hgc : ∀ a : A, ∀ c : B, c ⊔ f a = ⊤ → g c ⊔ a = ⊤) :
    (SB.transfer f g hg_top hg_inf).IsClosed := by
  rw [isClosed_iff_imp_sup_sup_eq_top]
  intro a b
  rw [transfer_imp]
  refine hgc b (SB.imp (f (a ⊔ b)) (f a)) ?_
  rw [hf_sup]
  exact (SB.isClosed_iff_imp_sup_sup_eq_top.mp hSB) (f a) (f b)

/-- Galois-connection specialization of open transfer: if `f ⊣ g` (`GaloisConnection f g`) and `f`
preserves binary meets, then `SB.transfer f g hg_top hg_inf` is open whenever `SB` is open. -/
theorem isOpen_transfer_of_galoisConnection {SB : StrongAlgebra B} (hSB : SB.IsOpen)
    {f : A →o B} {g : B → A} (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y)
    (hgc : GaloisConnection f g) (hf_inf : ∀ a b : A, f (a ⊓ b) = f a ⊓ f b) :
    (SB.transfer f g hg_top hg_inf).IsOpen :=
  SB.isOpen_transfer hSB hg_top hg_inf hf_inf hgc.le_u_l

/-- Galois-connection specialization of closed transfer: if `g ⊣ f` (`GaloisConnection g f`), `g`
preserves finite meets, and `f` preserves binary joins, then `SB.transfer f g hg_top hg_inf` is
closed whenever `SB` is closed. -/
theorem isClosed_transfer_of_galoisConnection {SB : StrongAlgebra B} (hSB : SB.IsClosed)
    {f : A →o B} {g : B → A} (hg_top : g ⊤ = ⊤) (hg_inf : ∀ x y : B, g (x ⊓ y) = g x ⊓ g y)
    (hgc : GaloisConnection g f) (hf_sup : ∀ a b : A, f (a ⊔ b) = f a ⊔ f b) :
    (SB.transfer f g hg_top hg_inf).IsClosed := by
  refine SB.isClosed_transfer hSB hg_top hg_inf hf_sup fun a c hc ↦ top_unique ?_
  have hg_sup : g (c ⊔ f a) ≤ g c ⊔ g (f a) :=
    (hgc (c ⊔ f a) (g c ⊔ g (f a))).mpr
      (sup_le ((hgc c (g c ⊔ g (f a))).mp le_sup_left)
        ((hgc (f a) (g c ⊔ g (f a))).mp le_sup_right))
  calc
    ⊤ = g ⊤ := hg_top.symm
    _ = g (c ⊔ f a) := by rw [hc]
    _ ≤ g c ⊔ g (f a) := hg_sup
    _ ≤ g c ⊔ a := sup_le_sup_left ((hgc (f a) a).mpr le_rfl) (g c)

end TransferOpenClosed

/-! ### Interval Boolean Algebra Characterization of Weakly Boolean Strong Algebras -/

section WeaklyBooleanForward

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- In any weakly Boolean strong algebra `SA`, the implication decomposes as
`SA.imp a b = SA.neg a ⊔ b`. -/
theorem imp_eq_neg_sup {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) (a b : A) :
    SA.imp a b = SA.neg a ⊔ b := by
  refine le_antisymm ?_ (sup_le (SA.monotone_right a bot_le) (SA.le_imp_of_isOpen hSA.1 b a))
  calc
    SA.imp a b = SA.imp a b ⊓ (b ⊔ SA.neg b) := by
      rw [SA.sup_neg_eq_top_of_isClosed hSA.2 b, inf_top_eq]
    _ = (SA.imp a b ⊓ b) ⊔ (SA.imp a b ⊓ SA.neg b) := inf_sup_left _ _ _
    _ ≤ b ⊔ SA.neg a := sup_le_sup inf_le_right (SA.imp_trans a b ⊥)
    _ = SA.neg a ⊔ b := sup_comm b (SA.neg a)

/-- In a weakly Boolean strong algebra `SA`, `SA.neg a` is the complement of `a ⊔ SA.neg ⊤` in the
upper interval `Set.Icc (SA.neg ⊤) ⊤`. -/
theorem isCompl_icc_neg {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) (a : A) :
    IsCompl (⟨a ⊔ SA.neg ⊤, le_sup_right, le_top⟩ : Set.Icc (SA.neg ⊤) ⊤)
      ⟨SA.neg a, SA.neg_top_le_neg a, le_top⟩ := by
  rw [Set.Icc.isCompl_iff]
  dsimp only
  refine ⟨?_, ?_⟩
  · calc
      (a ⊔ SA.neg ⊤) ⊓ SA.neg a = (a ⊓ SA.neg a) ⊔ (SA.neg ⊤ ⊓ SA.neg a) := inf_sup_right _ _ _
      _ = (a ⊓ SA.neg ⊤) ⊔ SA.neg ⊤ := by
        rw [← SA.inf_neg_top_eq_inf_neg_of_isOpen hSA.1 a, inf_eq_left.mpr (SA.neg_top_le_neg a)]
      _ = SA.neg ⊤ := sup_eq_right.mpr inf_le_right
  · calc
      (a ⊔ SA.neg ⊤) ⊔ SA.neg a = (a ⊔ SA.neg a) ⊔ SA.neg ⊤ := by ac_rfl
      _ = ⊤ := by rw [SA.sup_neg_eq_top_of_isClosed hSA.2 a, top_sup_eq]

/-- For a weakly Boolean strong algebra `SA`, the upper interval `Set.Icc (SA.neg ⊤) ⊤` is a
complemented lattice. -/
theorem complementedLattice_icc_neg_top {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) :
    ComplementedLattice (Set.Icc (SA.neg ⊤) ⊤) where
  exists_isCompl := fun ⟨x, hx_bot, hx_top⟩ ↦ by
    refine ⟨⟨SA.neg x, SA.neg_top_le_neg x, le_top⟩, ?_⟩
    have hx_eq : (⟨x, hx_bot, hx_top⟩ : Set.Icc (SA.neg ⊤) ⊤) =
        ⟨x ⊔ SA.neg ⊤, le_sup_right, le_top⟩ := Subtype.ext (sup_eq_left.mpr hx_bot).symm
    exact hx_eq ▸ SA.isCompl_icc_neg hSA x

/-- The canonical Boolean algebra structure on `Set.Icc (SA.neg ⊤) ⊤` induced by a weakly Boolean
strong algebra `SA`, with complement `x ↦ ⟨SA.neg x, ...⟩` extending the induced
`DistribLattice` and `BoundedOrder` on `Set.Icc (SA.neg ⊤) ⊤`. -/
@[instance_reducible]
def booleanAlgebraIccNegTop {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean) :
    BooleanAlgebra (Set.Icc (SA.neg ⊤) ⊤) where
  __ := (inferInstance : DistribLattice (Set.Icc (SA.neg ⊤) ⊤))
  __ := (inferInstance : BoundedOrder (Set.Icc (SA.neg ⊤) ⊤))
  compl x := ⟨SA.neg x.1, SA.neg_top_le_neg x.1, le_top⟩
  inf_compl_le_bot x := by
    have hx_eq : x = ⟨x.1 ⊔ SA.neg ⊤, le_sup_right, le_top⟩ :=
      Subtype.ext (sup_eq_left.mpr x.2.1).symm
    exact (hx_eq.symm ▸ SA.isCompl_icc_neg hSA x.1).disjoint.le_bot
  top_le_sup_compl x := by
    have hx_eq : x = ⟨x.1 ⊔ SA.neg ⊤, le_sup_right, le_top⟩ :=
      Subtype.ext (sup_eq_left.mpr x.2.1).symm
    exact (hx_eq.symm ▸ SA.isCompl_icc_neg hSA x.1).codisjoint.top_le

/-- A weakly Boolean strong algebra on `A` is uniquely determined by `SA.neg ⊤`: if `S₁` and `S₂`
are weakly Boolean with `S₁.neg ⊤ = S₂.neg ⊤`, then `S₁ = S₂`. -/
theorem eq_of_isWeaklyBoolean_of_neg_top_eq {S₁ S₂ : StrongAlgebra A}
    (h₁ : S₁.IsWeaklyBoolean) (h₂ : S₂.IsWeaklyBoolean) (hm : S₁.neg ⊤ = S₂.neg ⊤) :
    S₁ = S₂ := by
  ext a b
  rw [S₁.imp_eq_neg_sup h₁, S₂.imp_eq_neg_sup h₂]
  suffices hneg : S₁.neg a = S₂.neg a by rw [hneg]
  obtain ⟨hinf₁, hsup₁⟩ := Set.Icc.isCompl_iff.mp (S₁.isCompl_icc_neg h₁ a).symm
  obtain ⟨hinf₂, hsup₂⟩ := Set.Icc.isCompl_iff.mp (S₂.isCompl_icc_neg h₂ a).symm
  dsimp only at hinf₁ hsup₁ hinf₂ hsup₂
  rw [← hm] at hinf₂ hsup₂
  exact eq_of_inf_eq_sup_eq (hinf₁.trans hinf₂.symm) (hsup₁.trans hsup₂.symm)

/-- Two weakly Boolean strong algebras on `A` are equal if and only if they agree on `neg ⊤`. -/
theorem eq_iff_neg_top_eq_of_isWeaklyBoolean {S₁ S₂ : StrongAlgebra A}
    (h₁ : S₁.IsWeaklyBoolean) (h₂ : S₂.IsWeaklyBoolean) :
    S₁ = S₂ ↔ S₁.neg ⊤ = S₂.neg ⊤ :=
  ⟨fun h ↦ h ▸ rfl, eq_of_isWeaklyBoolean_of_neg_top_eq h₁ h₂⟩

end WeaklyBooleanForward

end StrongAlgebra

/-! ### Converse Construction from Complemented Upper Intervals `Set.Icc m ⊤` -/

section IccConverse

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- For `m : A` with `[ComplementedLattice (Set.Icc m (⊤ : A))]`, `iccCompl m a` is the unique
complement of `⟨a ⊔ m, le_sup_right, le_top⟩` in the upper interval `Set.Icc m (⊤ : A)`. -/
noncomputable def iccCompl (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    Set.Icc m (⊤ : A) :=
  Classical.choose (exists_isCompl (⟨a ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)))

/-- Definitional equality for `Order.iccCompl`. -/
theorem iccCompl_def (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    iccCompl m a =
      Classical.choose (exists_isCompl (⟨a ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A))) := rfl

/-- `iccCompl m a` is a complement of `⟨a ⊔ m, le_sup_right, le_top⟩` in `Set.Icc m (⊤ : A)`. -/
theorem isCompl_iccCompl (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    IsCompl (⟨a ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)) (iccCompl m a) :=
  Classical.choose_spec (exists_isCompl (⟨a ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)))

/-- Uniqueness of `iccCompl m a`: any complement `c` of `⟨a ⊔ m, le_sup_right, le_top⟩` in
`Set.Icc m (⊤ : A)` equals `iccCompl m a`. -/
theorem iccCompl_eq_of_isCompl {m : A} [ComplementedLattice (Set.Icc m (⊤ : A))] {a : A}
    {c : Set.Icc m (⊤ : A)}
    (hc : IsCompl (⟨a ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)) c) :
    iccCompl m a = c := by
  have h₀ := (isCompl_iccCompl m a).symm
  have hc' := hc.symm
  exact eq_of_inf_eq_sup_eq (h₀.inf_eq_bot.trans hc'.inf_eq_bot.symm)
    (h₀.sup_eq_top.trans hc'.sup_eq_top.symm)

@[simp, grind =] theorem iccCompl_top (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    iccCompl m ⊤ = ⊥ := by
  refine iccCompl_eq_of_isCompl ?_
  have htop : (⟨(⊤ : A) ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)) = ⊤ :=
    Subtype.ext (top_sup_eq m)
  exact htop.symm ▸ isCompl_top_bot

@[simp, grind =] theorem iccCompl_bot (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    iccCompl m ⊥ = ⊤ := by
  refine iccCompl_eq_of_isCompl ?_
  have hbot : (⟨(⊥ : A) ⊔ m, le_sup_right, le_top⟩ : Set.Icc m (⊤ : A)) = ⊥ :=
    Subtype.ext (bot_sup_eq m)
  exact hbot.symm ▸ isCompl_bot_top

/-- Every relative complement `iccCompl m a` lies above `m`. -/
theorem m_le_iccCompl (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    m ≤ (iccCompl m a : A) := (iccCompl m a).2.1

/-- For any `a : A`, `a ⊔ iccCompl m a = ⊤`. -/
theorem sup_iccCompl_eq_top (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    a ⊔ (iccCompl m a : A) = ⊤ := by
  have hsup := (Set.Icc.isCompl_iff.mp (isCompl_iccCompl m a)).2
  dsimp only at hsup
  calc
    a ⊔ (iccCompl m a : A) = a ⊔ (m ⊔ (iccCompl m a : A)) := by
      rw [sup_eq_right.mpr (m_le_iccCompl m a)]
    _ = (a ⊔ m) ⊔ (iccCompl m a : A) := (sup_assoc a m _).symm
    _ = ⊤ := hsup

/-- For any `a, b : A`, `b ⊓ iccCompl m b ≤ iccCompl m a`. -/
theorem inf_iccCompl_le (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (b a : A) :
    b ⊓ (iccCompl m b : A) ≤ (iccCompl m a : A) := by
  have hinf := (Set.Icc.isCompl_iff.mp (isCompl_iccCompl m b)).1
  dsimp only at hinf
  calc
    b ⊓ (iccCompl m b : A) ≤ (b ⊔ m) ⊓ (iccCompl m b : A) := inf_le_inf_right _ le_sup_left
    _ = m := hinf
    _ ≤ (iccCompl m a : A) := m_le_iccCompl m a

/-- The implication `(a, b) ↦ (iccCompl m a : A) ⊔ b` associated to a complemented upper interval
`Set.Icc m (⊤ : A)` satisfies `IsImplication`. -/
theorem isImplication_iccCompl_sup (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    IsImplication (fun a b : A ↦ (iccCompl m a : A) ⊔ b) := by
  refine isImplication_iff_eq_top_of_le_and_trans.mpr ⟨fun a b hab ↦ top_unique ?_, fun a b c ↦ ?_⟩
  · calc
      ⊤ = (iccCompl m a : A) ⊔ a := by rw [sup_comm, sup_iccCompl_eq_top]
      _ ≤ (iccCompl m a : A) ⊔ b := sup_le_sup_left hab _
  · calc
      ((iccCompl m a : A) ⊔ b) ⊓ ((iccCompl m b : A) ⊔ c) =
          (((iccCompl m a : A) ⊔ b) ⊓ (iccCompl m b : A)) ⊔
            (((iccCompl m a : A) ⊔ b) ⊓ c) := inf_sup_left _ _ _
      _ ≤ ((iccCompl m a : A) ⊔ (b ⊓ (iccCompl m b : A))) ⊔ c := by
        refine sup_le_sup ?_ inf_le_right
        rw [inf_sup_right]
        exact sup_le_sup_right inf_le_left _
      _ ≤ ((iccCompl m a : A) ⊔ (iccCompl m a : A)) ⊔ c :=
        sup_le_sup_right (sup_le_sup_left (inf_iccCompl_le m b a) _) c
      _ = (iccCompl m a : A) ⊔ c := by rw [sup_idem]

namespace StrongAlgebra

/-- Weakly Boolean strong algebra on `A` constructed from `m : A` whose upper interval
`Set.Icc m (⊤ : A)` is a complemented lattice, with `imp a b = (iccCompl m a : A) ⊔ b`. -/
noncomputable def ofIcc (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] : StrongAlgebra A where
  imp a b := (iccCompl m a : A) ⊔ b
  isImplication := isImplication_iccCompl_sup m

/-- Definitional equality for `StrongAlgebra.ofIcc`. -/
theorem ofIcc_def (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    ofIcc m = ⟨fun a b ↦ (iccCompl m a : A) ⊔ b, isImplication_iccCompl_sup m⟩ := rfl

@[simp, grind =] theorem ofIcc_imp (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a b : A) :
    (ofIcc m).imp a b = (iccCompl m a : A) ⊔ b := rfl

@[simp, grind =] theorem ofIcc_neg (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] (a : A) :
    (ofIcc m).neg a = iccCompl m a := sup_bot_eq (iccCompl m a : A)

/-- The core element `m` is recovered as `(StrongAlgebra.ofIcc m).neg ⊤ = m`. -/
@[grind =] theorem ofIcc_neg_top (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    (ofIcc m).neg ⊤ = m := by simp

@[simp] theorem isOpen_ofIcc (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    (ofIcc m).IsOpen := by
  rw [isOpen_iff_le_imp_inf]
  intro a b
  rw [ofIcc_imp, sup_inf_left, sup_comm (iccCompl m b : A) b, sup_iccCompl_eq_top, inf_top_eq]
  exact le_sup_right

@[simp] theorem isClosed_ofIcc (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    (ofIcc m).IsClosed := by
  rw [isClosed_iff_imp_sup_sup_eq_top]
  intro a b
  rw [ofIcc_imp, sup_assoc, sup_comm _ (a ⊔ b), sup_iccCompl_eq_top]

@[simp] theorem isWeaklyBoolean_ofIcc (m : A) [ComplementedLattice (Set.Icc m (⊤ : A))] :
    (ofIcc m).IsWeaklyBoolean := ⟨isOpen_ofIcc m, isClosed_ofIcc m⟩

/-- Complete bijective correspondence for weakly Boolean strong algebras: `SA` is weakly Boolean if
and only if there exists `m : A` with `Set.Icc m (⊤ : A)` complemented such that
`SA = StrongAlgebra.ofIcc m`. -/
theorem isWeaklyBoolean_iff_exists_ofIcc (SA : StrongAlgebra A) :
    SA.IsWeaklyBoolean ↔
      ∃ (m : A) (h : ComplementedLattice (Set.Icc m (⊤ : A))), SA = @ofIcc A _ _ m h := by
  refine ⟨fun hSA ↦ ⟨SA.neg ⊤, SA.complementedLattice_icc_neg_top hSA, ?_⟩, ?_⟩
  · let hc := SA.complementedLattice_icc_neg_top hSA
    exact eq_of_isWeaklyBoolean_of_neg_top_eq hSA (@isWeaklyBoolean_ofIcc A _ _ (SA.neg ⊤) hc)
      (@ofIcc_neg_top A _ _ (SA.neg ⊤) hc).symm
  · rintro ⟨m, hc, rfl⟩
    exact @isWeaklyBoolean_ofIcc A _ _ m hc

/-- Every weakly Boolean strong algebra `SA` over a Boolean algebra `B` equals
`StrongAlgebra.ofBooleanCore (SA.neg ⊤)`. -/
theorem eq_ofBooleanCore_neg_top {B : Type*} [BooleanAlgebra B] {SA : StrongAlgebra B}
    (hSA : SA.IsWeaklyBoolean) : SA = ofBooleanCore (SA.neg ⊤) :=
  eq_of_isWeaklyBoolean_of_neg_top_eq hSA (isWeaklyBoolean_ofBooleanCore (SA.neg ⊤))
    (ofBooleanCore_neg_top (SA.neg ⊤)).symm

/-- Classification of weakly Boolean strong algebras over a Boolean algebra `B`: `SA` is weakly
Boolean if and only if `SA = StrongAlgebra.ofBooleanCore m` for some `m : B`. -/
theorem isWeaklyBoolean_iff_exists_eq_ofBooleanCore {B : Type*} [BooleanAlgebra B]
    (SA : StrongAlgebra B) : SA.IsWeaklyBoolean ↔ ∃ m : B, SA = ofBooleanCore m :=
  ⟨fun hSA ↦ ⟨SA.neg ⊤, SA.eq_ofBooleanCore_neg_top hSA⟩,
    fun ⟨m, hm⟩ ↦ hm ▸ isWeaklyBoolean_ofBooleanCore m⟩

end StrongAlgebra

end IccConverse

/-! ### Section 4: Lifting Implications Along Bounded Lattice Homomorphisms -/

namespace StrongAlgebra

section Lifting

variable {A B : Type*} [DistribLattice A] [BoundedOrder A] [DistribLattice B] [BoundedOrder B]

/-- Push forward a strong algebra `SA` along `f : BoundedLatticeHom A B` and an order-preserving
map `g : B →o A` via `f (SA.imp (g c) (g d))`. -/
def liftOfLeftInverse (SA : StrongAlgebra A) (f : BoundedLatticeHom A B) (g : B →o A) :
    StrongAlgebra B :=
  SA.transfer g f (map_top f) (map_inf f)

@[simp, grind =] theorem liftOfLeftInverse_imp (SA : StrongAlgebra A) (f : BoundedLatticeHom A B)
    (g : B →o A) (c d : B) :
    (SA.liftOfLeftInverse f g).imp c d = f (SA.imp (g c) (g d)) := rfl

/-- Bundled `StrongAlgebraHom` from `SA` to `SA.liftOfLeftInverse f g` when `g` is a monotone left
inverse of `f`. -/
def liftOfLeftInverseHom (SA : StrongAlgebra A) (f : BoundedLatticeHom A B)
    {g : B →o A} (hgf : ∀ a : A, g (f a) = a) :
    StrongAlgebraHom SA (SA.liftOfLeftInverse f g) where
  toBoundedLatticeHom := f
  map_imp' a b := by simp [hgf]

@[simp] theorem coe_liftOfLeftInverseHom (SA : StrongAlgebra A) (f : BoundedLatticeHom A B)
    {g : B →o A} (hgf : ∀ a : A, g (f a) = a) :
    ⇑(SA.liftOfLeftInverseHom f hgf) = f := rfl

/-- If a bounded lattice homomorphism `f : BoundedLatticeHom A B` admits a monotone left inverse
`g : B →o A` (`∀ a, g (f a) = a`), then any strong algebra `SA` on `A` lifts to a strong algebra
`SB` on `B` making `f` preserve implication. -/
theorem exists_lift_of_leftInverse (SA : StrongAlgebra A) (f : BoundedLatticeHom A B)
    {g : B →o A} (hgf : ∀ a : A, g (f a) = a) :
    ∃ SB : StrongAlgebra B, ∀ a b : A, f (SA.imp a b) = SB.imp (f a) (f b) :=
  ⟨SA.liftOfLeftInverse f g, (SA.liftOfLeftInverseHom f hgf).map_imp⟩

/-- Bundled `StrongAlgebraHom` form of implication lifting along a bounded lattice homomorphism with
a monotone left inverse. -/
theorem exists_strongAlgebraHom_of_leftInverse (SA : StrongAlgebra A) (f : BoundedLatticeHom A B)
    {g : B →o A} (hgf : ∀ a : A, g (f a) = a) :
    ∃ (SB : StrongAlgebra B) (φ : StrongAlgebraHom SA SB), ⇑φ = f :=
  ⟨SA.liftOfLeftInverse f g, SA.liftOfLeftInverseHom f hgf, rfl⟩

private lemma isCompl_icc_map_neg {SA : StrongAlgebra A} (hSA : SA.IsWeaklyBoolean)
    (f : BoundedLatticeHom A B) (a : A) :
    IsCompl (⟨f a ⊔ f (SA.neg ⊤), le_sup_right, le_top⟩ : Set.Icc (f (SA.neg ⊤)) ⊤)
      ⟨f (SA.neg a), OrderHomClass.mono f (SA.neg_top_le_neg a), le_top⟩ := by
  obtain ⟨hinf, hsup⟩ := Set.Icc.isCompl_iff.mp (SA.isCompl_icc_neg hSA a)
  dsimp only at hinf hsup
  rw [Set.Icc.isCompl_iff]
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [← map_sup, ← map_inf, hinf]
  · rw [← map_sup, ← map_sup, hsup, map_top]

private lemma existsUnique_wbi_lift_of_complementedLattice_icc (SA : StrongAlgebra A)
    (hSA : SA.IsWeaklyBoolean) (f : BoundedLatticeHom A B)
    (hCompl : ComplementedLattice (Set.Icc (f (SA.neg ⊤)) (⊤ : B))) :
    ∃! SB : StrongAlgebra B,
      SB.IsWeaklyBoolean ∧ ∀ a b : A, f (SA.imp a b) = SB.imp (f a) (f b) := by
  let SB : StrongAlgebra B := @ofIcc B _ _ (f (SA.neg ⊤)) hCompl
  have hSB_wbi : SB.IsWeaklyBoolean := @isWeaklyBoolean_ofIcc B _ _ (f (SA.neg ⊤)) hCompl
  refine ⟨SB, ⟨hSB_wbi, fun a b ↦ ?_⟩, fun SB' ⟨hSB', hf'⟩ ↦ ?_⟩
  · have hc : @iccCompl B _ _ (f (SA.neg ⊤)) hCompl (f a) =
        ⟨f (SA.neg a), OrderHomClass.mono f (SA.neg_top_le_neg a), le_top⟩ :=
      @iccCompl_eq_of_isCompl B _ _ (f (SA.neg ⊤)) hCompl (f a) _ (isCompl_icc_map_neg hSA f a)
    rw [SA.imp_eq_neg_sup hSA a b, map_sup]
    exact congrArg (· ⊔ f b) (congrArg Subtype.val hc).symm
  · refine eq_of_isWeaklyBoolean_of_neg_top_eq hSB' hSB_wbi ?_
    calc
      SB'.neg ⊤ = SB'.imp (f ⊤) (f ⊥) := by rw [neg_apply, map_top, map_bot]
      _ = f (SA.neg ⊤) := (hf' ⊤ ⊥).symm
      _ = SB.neg ⊤ := (@ofIcc_neg_top B _ _ (f (SA.neg ⊤)) hCompl).symm

/-- Unique lifting of weakly Boolean implications along surjective bounded lattice homomorphisms: if
`SA` is weakly Boolean and `f : BoundedLatticeHom A B` is surjective, there is a unique weakly
Boolean strong algebra `SB` on `B` such that `f` preserves implication. -/
theorem existsUnique_wbi_lift_of_surjective (SA : StrongAlgebra A) (hSA : SA.IsWeaklyBoolean)
    {f : BoundedLatticeHom A B} (hf : Function.Surjective f) :
    ∃! SB : StrongAlgebra B,
      SB.IsWeaklyBoolean ∧ ∀ a b : A, f (SA.imp a b) = SB.imp (f a) (f b) := by
  refine existsUnique_wbi_lift_of_complementedLattice_icc SA hSA f ⟨fun ⟨c, hnc, hct⟩ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf c
  refine ⟨⟨f (SA.neg a), OrderHomClass.mono f (SA.neg_top_le_neg a), le_top⟩, ?_⟩
  have heq : (⟨f a, hnc, hct⟩ : Set.Icc (f (SA.neg ⊤)) ⊤) =
      ⟨f a ⊔ f (SA.neg ⊤), le_sup_right, le_top⟩ := Subtype.ext (sup_eq_left.mpr hnc).symm
  exact heq ▸ isCompl_icc_map_neg hSA f a

end Lifting

section LiftingBoolean

variable {A B : Type*} [DistribLattice A] [BoundedOrder A] [BooleanAlgebra B]

/-- Unique lifting of weakly Boolean implications into Boolean algebras: for any weakly Boolean
strong algebra `SA` on `A` and any bounded lattice homomorphism `f : BoundedLatticeHom A B` into a
Boolean algebra `B` (not necessarily surjective), there is a unique weakly Boolean strong algebra
`SB` on `B` such that `f` preserves implication. -/
theorem existsUnique_wbi_lift_of_booleanAlgebra (SA : StrongAlgebra A) (hSA : SA.IsWeaklyBoolean)
    (f : BoundedLatticeHom A B) :
    ∃! SB : StrongAlgebra B,
      SB.IsWeaklyBoolean ∧ ∀ a b : A, f (SA.imp a b) = SB.imp (f a) (f b) := by
  refine existsUnique_wbi_lift_of_complementedLattice_icc SA hSA f ⟨fun ⟨c, hnc, _⟩ ↦ ?_⟩
  refine ⟨⟨cᶜ ⊔ f (SA.neg ⊤), le_sup_right, le_top⟩, ?_⟩
  rw [Set.Icc.isCompl_iff]
  dsimp only
  refine ⟨?_, ?_⟩
  · calc
      c ⊓ (cᶜ ⊔ f (SA.neg ⊤)) = (c ⊓ cᶜ) ⊔ (c ⊓ f (SA.neg ⊤)) := inf_sup_left _ _ _
      _ = f (SA.neg ⊤) := by rw [inf_compl_eq_bot, bot_sup_eq, inf_eq_right.mpr hnc]
  · calc
      c ⊔ (cᶜ ⊔ f (SA.neg ⊤)) = (c ⊔ cᶜ) ⊔ f (SA.neg ⊤) := (sup_assoc _ _ _).symm
      _ = ⊤ := by rw [sup_compl_eq_top, top_sup_eq]

/-- Explicit core-Boolean strong algebra homomorphism from a weakly Boolean strong algebra `SA` into
`StrongAlgebra.ofBooleanCore (f (SA.neg ⊤))` for any `f : BoundedLatticeHom A B` into a Boolean
algebra `B`. -/
def ofBooleanCoreLiftHom (SA : StrongAlgebra A) (hSA : SA.IsWeaklyBoolean)
    (f : BoundedLatticeHom A B) : StrongAlgebraHom SA (ofBooleanCore (f (SA.neg ⊤))) where
  toBoundedLatticeHom := f
  map_imp' a b := by
    change f (SA.imp a b) = (ofBooleanCore (f (SA.neg ⊤))).imp (f a) (f b)
    obtain ⟨hinf₁, hsup₁⟩ := Set.Icc.isCompl_iff.mp (isCompl_icc_map_neg hSA f a).symm
    dsimp only at hinf₁ hsup₁
    have hinf₂ : ((f a)ᶜ ⊔ f (SA.neg ⊤)) ⊓ (f a ⊔ f (SA.neg ⊤)) = f (SA.neg ⊤) := by
      rw [← sup_inf_right, compl_inf_eq_bot, bot_sup_eq]
    have hsup₂ : ((f a)ᶜ ⊔ f (SA.neg ⊤)) ⊔ (f a ⊔ f (SA.neg ⊤)) = ⊤ := by
      calc
        ((f a)ᶜ ⊔ f (SA.neg ⊤)) ⊔ (f a ⊔ f (SA.neg ⊤)) = ((f a)ᶜ ⊔ f a) ⊔ f (SA.neg ⊤) := by ac_rfl
        _ = ⊤ := by rw [compl_sup_eq_top, top_sup_eq]
    have hneg : f (SA.neg a) = (f a)ᶜ ⊔ f (SA.neg ⊤) :=
      eq_of_inf_eq_sup_eq (hinf₁.trans hinf₂.symm) (hsup₁.trans hsup₂.symm)
    rw [SA.imp_eq_neg_sup hSA a b, map_sup, hneg, ofBooleanCore_imp]
    ac_rfl

@[simp] theorem coe_ofBooleanCoreLiftHom (SA : StrongAlgebra A) (hSA : SA.IsWeaklyBoolean)
    (f : BoundedLatticeHom A B) : ⇑(SA.ofBooleanCoreLiftHom hSA f) = f := rfl

end LiftingBoolean

end StrongAlgebra

end Order

end Papers.arxiv_2405_04625
