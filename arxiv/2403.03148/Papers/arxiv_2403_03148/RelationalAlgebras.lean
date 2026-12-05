module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v1), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Separation.Regular

import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Precontact, Contact, Proximity, Subordination, and Dual Precontact Algebras

This module formalizes Section 2.3 of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v1`), working over Mathlib's `BooleanAlgebra`, `DistribLattice`,
`TopologicalSpace`, and `PaperLib`'s `BooleanContactAlgebra.IsContactRelation` and
`TopologicalSpace.RegularCloseds.contact`.

## Main declarations

- `Papers.arxiv_2403_03148.IsPrecontactAlg`, `Papers.arxiv_2403_03148.IsContactAlg`,
  `Papers.arxiv_2403_03148.IsConnectedPrecontact`,
  `Papers.arxiv_2403_03148.isContactAlg_iff_isContactRelation`: precontact axioms `(C1)–(C8)`
  and equivalence with `BooleanContactAlgebra.IsContactRelation`.
- `Papers.arxiv_2403_03148.IsStrongProximityLattice`,
  `Papers.arxiv_2403_03148.isStrongProximityLattice_of_boundedLatticeHom`,
  `Papers.arxiv_2403_03148.isStrongProximityLattice_le`: strong proximity lattices `(P0)–(P5)`
  and bounded-lattice homomorphism models.
- `Papers.arxiv_2403_03148.IsSubordAlg`, `Papers.arxiv_2403_03148.IsCompingentAlg`,
  `Papers.arxiv_2403_03148.isCompingentAlg_regularCloseds`: subordination `(S1)–(S4)` and de
  Vries compingent `(S5)–(S8)` algebras on `RegularCloseds X` for `T4Space X`.
- `Papers.arxiv_2403_03148.IsDualPrecontactAlg`: dual precontact algebras `(D1)–(D8)`.
- `Papers.arxiv_2403_03148.subordToPrecontact`, `Papers.arxiv_2403_03148.precontactToSubord`,
  `Papers.arxiv_2403_03148.subordToDualPrecontact`,
  `Papers.arxiv_2403_03148.dualPrecontactToSubord`: mutual equivalences `S_▷, C^▷, S_◁, D^◁`.
- `Papers.arxiv_2403_03148.topSubord`, `Papers.arxiv_2403_03148.topPrecontact`,
  `Papers.arxiv_2403_03148.topDualPrecontact`,
  `Papers.arxiv_2403_03148.regularCloseds_contact_iff_topPrecontact`,
  `Papers.arxiv_2403_03148.lemma2_3`: topological spatial models `(S_X, C_X, D_X)` and Lemma 2.3.

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`), Section 2.3
  (`ssec:subordination related`): Definitions of precontact, contact, strong proximity,
  subordination, compingent, and dual precontact algebras, Boolean interdefinability, and
  unlabelled Lemma 2.3 (`manuscript.tex` lines 599–618).

## Formalization Notes

None.
-/

@[expose] public section

namespace BooleanContactAlgebra

variable {A : Type*} [BooleanAlgebra A]

/-- A contact relation on a Boolean algebra `A`. -/
class IsContactRelation (C : A → A → Prop) : Prop where
  /-- `⊥` is not in contact with any element. -/
  not_contact_bot_left : ∀ x : A, ¬ C ⊥ x
  /-- Every nonzero element is in contact with itself. -/
  contact_self_of_ne_bot : ∀ {x : A}, x ≠ ⊥ → C x x
  /-- Symmetry of contact. -/
  contact_symm : ∀ {x y : A}, C x y → C y x
  /-- Right monotonicity of contact. -/
  contact_mono_right : ∀ {x y z : A}, C x y → y ≤ z → C x z
  /-- Right distributivity over joins. -/
  contact_sup_right : ∀ {x y z : A}, C x (y ⊔ z) → C x y ∨ C x z

export IsContactRelation (contact_self_of_ne_bot contact_symm)

/-- Unpacking `IsContactRelation C` into its five defining axioms. -/
theorem isContactRelation_iff {C : A → A → Prop} :
    IsContactRelation C ↔
      (∀ x : A, ¬ C ⊥ x) ∧
      (∀ x : A, x ≠ ⊥ → C x x) ∧
      (∀ ⦃x y : A⦄, C x y → C y x) ∧
      (∀ x y z : A, C x y → y ≤ z → C x z) ∧
      (∀ x y z : A, C x (y ⊔ z) → C x y ∨ C x z) :=
  ⟨fun h ↦ ⟨h.not_contact_bot_left, fun _ hx ↦ h.contact_self_of_ne_bot hx,
      fun _ _ hxy ↦ h.contact_symm hxy, fun _ _ _ hxy hyz ↦ h.contact_mono_right hxy hyz,
      fun _ _ _ hxyz ↦ h.contact_sup_right hxyz⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, @h2, @h3, @h4, @h5⟩⟩

/-- Elements in contact are both nonzero. -/
theorem ne_bot_of_contact {C : A → A → Prop} [IsContactRelation C] {a b : A} (hab : C a b) :
    a ≠ ⊥ ∧ b ≠ ⊥ :=
  ⟨fun h ↦ IsContactRelation.not_contact_bot_left b (h ▸ hab),
   fun h ↦ IsContactRelation.not_contact_bot_left a (h ▸ contact_symm hab)⟩

/-- Contact distributes over finite joins in the right argument. -/
theorem contact_sup_right_iff {C : A → A → Prop} [IsContactRelation C] {a b c : A} :
    C a (b ⊔ c) ↔ C a b ∨ C a c :=
  ⟨IsContactRelation.contact_sup_right,
   fun h ↦ h.elim (fun hab ↦ IsContactRelation.contact_mono_right hab le_sup_left)
     (fun hac ↦ IsContactRelation.contact_mono_right hac le_sup_right)⟩

/-- Contact distributes over finite joins in the left argument. -/
theorem contact_sup_left_iff {C : A → A → Prop} [IsContactRelation C] {a b c : A} :
    C (a ⊔ b) c ↔ C a c ∨ C b c := by
  constructor
  · intro h
    exact (contact_sup_right_iff.mp (contact_symm h)).imp contact_symm contact_symm
  · intro h
    exact contact_symm (contact_sup_right_iff.mpr (h.imp contact_symm contact_symm))

/-- Connectedness axiom for a contact relation: `a ∉ {⊥, ⊤} → C a aᶜ`. -/
def SatisfiesConnectednessAxiom (C : A → A → Prop) : Prop :=
  ∀ a : A, a ≠ ⊥ → a ≠ ⊤ → C a aᶜ

/-- Overlap contact relation on a Boolean algebra `A`: `a ⊓ b ≠ ⊥`. -/
def overlapContact (A : Type*) [BooleanAlgebra A] (a b : A) : Prop :=
  a ⊓ b ≠ ⊥

/-- Characterization of `overlapContact`. -/
theorem overlapContact_iff {a b : A} : overlapContact A a b ↔ a ⊓ b ≠ ⊥ := Iff.rfl

end BooleanContactAlgebra

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- A subset `s : Set X` is regular closed if `closure (interior s) = s`. -/
def IsRegularClosed (s : Set X) : Prop :=
  closure (interior s) = s

/-- Characterization of `IsRegularClosed`. -/
theorem isRegularClosed_iff {s : Set X} : IsRegularClosed s ↔ closure (interior s) = s := Iff.rfl

/-- Every regular closed set is closed. -/
theorem IsRegularClosed.isClosed {s : Set X} (hs : IsRegularClosed s) : IsClosed s :=
  hs ▸ isClosed_closure

/-- The closure of an open set is regular closed. -/
theorem isRegularClosed_closure_of_isOpen {O : Set X} (hO : IsOpen O) :
    IsRegularClosed (closure O) := by
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans closure_closure.subset
  · exact closure_mono (interior_maximal subset_closure hO)

/-- The Boolean algebra of regular closed subsets of a topological space `X`. -/
structure RegularCloseds (X : Type*) [TopologicalSpace X] where
  /-- The underlying set of a regular closed subset. -/
  carrier : Set X
  /-- Witness that `carrier` is regular closed. -/
  isRegularClosed' : IsRegularClosed carrier

namespace RegularCloseds

instance : SetLike (RegularCloseds X) X where
  coe := RegularCloseds.carrier
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- Every element of `RegularCloseds X` is a closed set. -/
theorem isClosed (U : RegularCloseds X) : IsClosed (U : Set X) :=
  U.2.isClosed

/-- The union of two regular closed sets is regular closed. -/
theorem isRegularClosed_union {s t : Set X}
    (hs : IsRegularClosed s) (ht : IsRegularClosed t) : IsRegularClosed (s ∪ t) := by
  apply Set.Subset.antisymm
  · exact (closure_mono interior_subset).trans (hs.isClosed.union ht.isClosed).closure_eq.subset
  · calc
      s ∪ t = closure (interior s) ∪ closure (interior t) := by rw [hs, ht]
      _ = closure (interior s ∪ interior t) := closure_union.symm
      _ ⊆ closure (interior (s ∪ t)) :=
        closure_mono (Set.union_subset (interior_mono Set.subset_union_left)
          (interior_mono Set.subset_union_right))

instance : BooleanAlgebra (RegularCloseds X) where
  le U V := (U : Set X) ⊆ (V : Set X)
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := SetLike.ext' (Set.Subset.antisymm h1 h2)
  sup U V := ⟨(U : Set X) ∪ (V : Set X), isRegularClosed_union U.2 V.2⟩
  inf U V := ⟨closure (interior ((U : Set X) ∩ (V : Set X))),
    isRegularClosed_closure_of_isOpen isOpen_interior⟩
  bot := ⟨∅, by simp [IsRegularClosed]⟩
  top := ⟨Set.univ, by simp [IsRegularClosed]⟩
  compl U := ⟨closure (U : Set X)ᶜ, isRegularClosed_closure_of_isOpen U.isClosed.isOpen_compl⟩
  sdiff U V := ⟨closure (interior ((U : Set X) ∩ closure (V : Set X)ᶜ)),
    isRegularClosed_closure_of_isOpen isOpen_interior⟩
  himp U V := ⟨(V : Set X) ∪ closure (U : Set X)ᶜ,
    isRegularClosed_union V.2 (isRegularClosed_closure_of_isOpen U.isClosed.isOpen_compl)⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h1 h2 := Set.union_subset h1 h2
  inf_le_left U V := (closure_mono interior_subset).trans
    ((closure_mono Set.inter_subset_left).trans U.isClosed.closure_eq.subset)
  inf_le_right U V := (closure_mono interior_subset).trans
    ((closure_mono Set.inter_subset_right).trans V.isClosed.closure_eq.subset)
  le_inf W _ _ h1 h2 := by
    have hW : closure (interior (W : Set X)) = (W : Set X) := W.2
    calc
      (W : Set X) = closure (interior (W : Set X)) := hW.symm
      _ ⊆ closure (interior ((_ : Set X) ∩ _)) :=
        closure_mono (interior_mono (Set.subset_inter h1 h2))
  le_sup_inf U V W := by
    change closure (interior (((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W))) ⊆
      (U : Set X) ∪ closure (interior ((V : Set X) ∩ W))
    refine closure_minimal ?_ (U.isClosed.union isClosed_closure)
    intro x hx
    by_cases hxU : x ∈ (U : Set X)
    · exact Or.inl hxU
    · right
      have hG : IsOpen (interior (((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W)) ∩ (U : Set X)ᶜ) :=
        isOpen_interior.inter U.isClosed.isOpen_compl
      have hGsub : interior (((U : Set X) ∪ V) ∩ ((U : Set X) ∪ W)) ∩ (U : Set X)ᶜ ⊆
          (V : Set X) ∩ W := fun y ⟨hy, hyU⟩ ↦ by
        have hy' := interior_subset hy
        exact ⟨hy'.1.resolve_left hyU, hy'.2.resolve_left hyU⟩
      exact subset_closure (interior_maximal hGsub hG ⟨hx, hxU⟩)
  bot_le _ := Set.empty_subset _
  le_top _ := Set.subset_univ _
  inf_compl_le_bot U := by
    have hemp : interior ((U : Set X) ∩ closure (U : Set X)ᶜ) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hsub : interior ((U : Set X) ∩ closure (U : Set X)ᶜ) ⊆ (U : Set X) :=
        interior_subset.trans Set.inter_subset_left
      have hcl : x ∈ closure (U : Set X)ᶜ := (interior_subset hx).2
      obtain ⟨y, hyG, hyUc⟩ := mem_closure_iff.mp hcl _ isOpen_interior hx
      exact hyUc (hsub hyG)
    exact (by rw [hemp, closure_empty] :
      closure (interior ((U : Set X) ∩ closure (U : Set X)ᶜ)) ⊆ ∅)
  top_le_sup_compl U := by
    intro x _
    by_cases hx : x ∈ (U : Set X)
    · exact Or.inl hx
    · exact Or.inr (subset_closure hx)
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

instance : IsConcreteLE (RegularCloseds X) X where
  le_iff := .rfl

/-- Coercion of complement in `RegularCloseds X`. -/
@[simp] theorem coe_compl (U : RegularCloseds X) : ((Uᶜ : RegularCloseds X) : Set X) =
    closure (U : Set X)ᶜ := rfl

/-- A regular closed subset is nonempty iff it is not `⊥`. -/
theorem coe_nonempty {U : RegularCloseds X} : (U : Set X).Nonempty ↔ U ≠ ⊥ :=
  ⟨fun h hbot ↦ by
    rw [hbot] at h
    exact Set.not_nonempty_empty h,
   fun hne ↦ Set.nonempty_iff_ne_empty.mpr fun hemp ↦ hne (SetLike.ext' hemp)⟩

/-- Canonical topological contact relation on `RegularCloseds X`: `U ≍ V ↔ (U ∩ V).Nonempty`. -/
def contact (X : Type*) [TopologicalSpace X] (U V : RegularCloseds X) : Prop :=
  ((U : Set X) ∩ (V : Set X)).Nonempty

/-- Characterization of `RegularCloseds.contact`. -/
theorem contact_iff {U V : RegularCloseds X} :
    contact X U V ↔ ((U : Set X) ∩ (V : Set X)).Nonempty := Iff.rfl

/-- `RegularCloseds.contact X` is a Boolean contact relation. -/
theorem isContactRelation_contact (X : Type*) [TopologicalSpace X] :
    BooleanContactAlgebra.IsContactRelation (contact X) where
  not_contact_bot_left _ h := by
    simp only [contact_iff] at h
    exact Set.not_nonempty_empty (h.mono Set.inter_subset_left)
  contact_self_of_ne_bot {U} hU := by
    obtain ⟨x, hx⟩ := coe_nonempty.mpr hU
    exact ⟨x, hx, hx⟩
  contact_symm h := by simpa only [contact_iff, Set.inter_comm] using h
  contact_mono_right h hle := h.mono (Set.inter_subset_inter_right _ hle)
  contact_sup_right h := by
    simp only [contact_iff] at h ⊢
    change ((_ : Set X) ∩ (_ ∪ _)).Nonempty at h
    rwa [Set.inter_union_distrib_left, Set.union_nonempty] at h

end RegularCloseds

end TopologicalSpace

namespace Papers.arxiv_2403_03148

open BooleanContactAlgebra TopologicalSpace

/-! ### Precontact Algebras and Equivalence with `BooleanContactAlgebra` -/

section PrecontactAlgebras

variable {A : Type*} [BooleanAlgebra A]

/-- Precontact algebra axioms `(C1)–(C3)` on a Boolean algebra `A`. -/
structure IsPrecontactAlg (C : A → A → Prop) : Prop where
  /-- `(C1)`: `a ≍ b` implies `a ≠ ⊥ ∧ b ≠ ⊥`. -/
  ne_bot : ∀ {a b : A}, C a b → a ≠ ⊥ ∧ b ≠ ⊥
  /-- `(C2)`: `a ≍ (b ⊔ c) ↔ a ≍ b ∨ a ≍ c`. -/
  sup_right_iff : ∀ a b c : A, C a (b ⊔ c) ↔ C a b ∨ C a c
  /-- `(C3)`: `(a ⊔ b) ≍ c ↔ a ≍ c ∨ b ≍ c`. -/
  sup_left_iff : ∀ a b c : A, C (a ⊔ b) c ↔ C a c ∨ C b c

/-- Additional condition `(C4)`: `a ≠ ⊥ → a ≍ a`. -/
def PrecontactC4 (C : A → A → Prop) : Prop :=
  ∀ a : A, a ≠ ⊥ → C a a

/-- Additional condition `(C5)`: `a ≍ b → b ≍ a`. -/
def PrecontactC5 (C : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, C a b → C b a

/-- Subordination induced by a relation `C`: `a ≺_C b ↔ ¬ C a bᶜ`. -/
def precontactToSubord (C : A → A → Prop) (a b : A) : Prop :=
  ¬ C a bᶜ

/-- Additional condition `(C6)`: interpolation for `≺_C`. -/
def PrecontactC6 (C : A → A → Prop) : Prop :=
  ∀ ⦃a c : A⦄, precontactToSubord C a c →
    ∃ b : A, precontactToSubord C a b ∧ precontactToSubord C b c

/-- Additional condition `(C7)` (connectedness): `a ∉ {⊥, ⊤} → a ≍ aᶜ ∨ aᶜ ≍ a`. -/
def PrecontactC7 (C : A → A → Prop) : Prop :=
  ∀ a : A, a ≠ ⊥ → a ≠ ⊤ → C a aᶜ ∨ C aᶜ a

/-- Additional condition `(C8)`: `a ⊓ b ≠ ⊥ → a ≍ b` (overlap containment). -/
def PrecontactC8 (C : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, a ⊓ b ≠ ⊥ → C a b

/-- A contact algebra is a precontact algebra satisfying `(C4)` and `(C5)`. -/
structure IsContactAlg (C : A → A → Prop) : Prop extends IsPrecontactAlg C where
  /-- `(C4)`: reflexivity on nonzero elements. -/
  c4 : PrecontactC4 C
  /-- `(C5)`: symmetry. -/
  c5 : PrecontactC5 C

/-- A precontact algebra is connected if it satisfies `(C7)`. -/
def IsConnectedPrecontact (C : A → A → Prop) : Prop :=
  IsPrecontactAlg C ∧ PrecontactC7 C

/-- Monotonicity of a precontact relation in both arguments from `(C2)` and `(C3)`. -/
theorem IsPrecontactAlg.mono {C : A → A → Prop} (hC : IsPrecontactAlg C)
    {a a' b b' : A} (ha : a ≤ a') (hb : b ≤ b') (hab : C a b) : C a' b' := by
  have h1 : C a b' := by
    rw [← sup_eq_right.mpr hb, hC.sup_right_iff]
    exact Or.inl hab
  rw [← sup_eq_right.mpr ha, hC.sup_left_iff]
  exact Or.inl h1

/-- Equivalence between the paper's contact algebra `(C1)–(C5)` and `PaperLib`'s
`BooleanContactAlgebra.IsContactRelation`. -/
theorem isContactAlg_iff_isContactRelation {C : A → A → Prop} :
    IsContactAlg C ↔ IsContactRelation C := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine isContactRelation_iff.mpr ⟨fun x hx ↦ (h.ne_bot hx).1 rfl, h.c4, h.c5, ?_, ?_⟩
    · intro x y z hxy hyz
      exact h.toIsPrecontactAlg.mono le_rfl hyz hxy
    · intro x y z hxyz
      exact (h.sup_right_iff x y z).mp hxyz
  · let : IsContactRelation C := h
    refine ⟨⟨fun hab ↦ ne_bot_of_contact hab, fun _ _ _ ↦ contact_sup_right_iff,
      fun _ _ _ ↦ contact_sup_left_iff⟩, fun _ hx ↦ contact_self_of_ne_bot hx,
      fun _ _ hxy ↦ contact_symm hxy⟩

/-- Under `(C5)`, `(C7)` coincides with `BooleanContactAlgebra.SatisfiesConnectednessAxiom`. -/
theorem precontactC7_iff_satisfiesConnectednessAxiom {C : A → A → Prop} (h5 : PrecontactC5 C) :
    PrecontactC7 C ↔ SatisfiesConnectednessAxiom C :=
  ⟨fun h a ha hb ↦ (h a ha hb).elim id fun hc ↦ h5 hc,
   fun h a ha hb ↦ Or.inl (h a ha hb)⟩

/-- `(C8)` is equivalent to `overlapContact A ≤ C`. -/
theorem precontactC8_iff_overlapContact_le {C : A → A → Prop} :
    PrecontactC8 C ↔ overlapContact A ≤ C :=
  ⟨fun h _ _ hab ↦ h hab, fun h _ _ hab ↦ h _ _ hab⟩

end PrecontactAlgebras

/-! ### Strong Proximity Lattices, Subordination Algebras, and Dual Precontact Algebras -/

section SubordAndDual

/-- Strong proximity lattice `(P0)–(P5)` on a bounded distributive lattice `L`. -/
structure IsStrongProximityLattice {L : Type*} [DistribLattice L] [BoundedOrder L]
    (r : L → L → Prop) : Prop where
  /-- `(P0)`: `⊥ ≺ a` and `a ≺ ⊤`. -/
  p0 : ∀ a : L, r ⊥ a ∧ r a ⊤
  /-- `(P1)`: `r ∘ r = r` (dense transitivity). -/
  p1 : ∀ a c : L, (∃ b : L, r a b ∧ r b c) ↔ r a c
  /-- `(P2)`: `x ≺ a ∧ y ≺ a ↔ x ⊔ y ≺ a`. -/
  p2 : ∀ x y a : L, (r x a ∧ r y a) ↔ r (x ⊔ y) a
  /-- `(P3)`: `a ≺ x ∧ a ≺ y ↔ a ≺ x ⊓ y`. -/
  p3 : ∀ a x y : L, (r a x ∧ r a y) ↔ r a (x ⊓ y)
  /-- `(P4)`: `a ≺ x ⊔ y → ∃ x' y', x' ≺ x ∧ y' ≺ y ∧ a ≺ x' ⊔ y'`. -/
  p4 : ∀ ⦃a x y : L⦄, r a (x ⊔ y) → ∃ x' y' : L, r x' x ∧ r y' y ∧ r a (x' ⊔ y')
  /-- `(P5)`: `x ⊓ y ≺ a → ∃ x' y', x ≺ x' ∧ y ≺ y' ∧ x' ⊓ y' ≺ a`. -/
  p5 : ∀ ⦃x y a : L⦄, r (x ⊓ y) a → ∃ x' y' : L, r x x' ∧ r y y' ∧ r (x' ⊓ y') a

variable {A : Type*} [BooleanAlgebra A]

/-- Subordination algebra axioms `(S1)–(S4)` on a Boolean algebra `A`. -/
structure IsSubordAlg (r : A → A → Prop) : Prop where
  /-- `(S1)`: `⊥ ≺ ⊥` and `⊤ ≺ ⊤`. -/
  s1 : r ⊥ ⊥ ∧ r ⊤ ⊤
  /-- `(S2)`: `a ≺ b ∧ a ≺ c → a ≺ b ⊓ c`. -/
  s2 : ∀ ⦃a b c : A⦄, r a b → r a c → r a (b ⊓ c)
  /-- `(S3)`: `a ≺ c ∧ b ≺ c → a ⊔ b ≺ c`. -/
  s3 : ∀ ⦃a b c : A⦄, r a c → r b c → r (a ⊔ b) c
  /-- `(S4)`: `a ≤ b ∧ b ≺ c ∧ c ≤ d → a ≺ d`. -/
  s4 : ∀ ⦃a b c d : A⦄, a ≤ b → r b c → c ≤ d → r a d

/-- In any subordination algebra, `⊥ ≺ a` and `a ≺ ⊤` for all `a`. -/
theorem IsSubordAlg.bot_rel_and_rel_top {r : A → A → Prop} (hr : IsSubordAlg r) (a : A) :
    r ⊥ a ∧ r a ⊤ :=
  ⟨hr.s4 le_rfl hr.s1.1 bot_le, hr.s4 le_top hr.s1.2 le_rfl⟩

/-- Additional subordination conditions `(S5)–(S8)` defining a compingent algebra. -/
structure IsCompingentAlg (r : A → A → Prop) : Prop extends IsSubordAlg r where
  /-- `(S5)`: `a ≺ b → a ≤ b`. -/
  s5 : ∀ ⦃a b : A⦄, r a b → a ≤ b
  /-- `(S6)`: `a ≺ b → bᶜ ≺ aᶜ`. -/
  s6 : ∀ ⦃a b : A⦄, r a b → r bᶜ aᶜ
  /-- `(S7)`: `a ≺ b → ∃ c, a ≺ c ∧ c ≺ b`. -/
  s7 : ∀ ⦃a b : A⦄, r a b → ∃ c : A, r a c ∧ r c b
  /-- `(S8)`: `a ≠ ⊥ → ∃ b ≠ ⊥, b ≺ a`. -/
  s8 : ∀ ⦃a : A⦄, a ≠ ⊥ → ∃ b : A, b ≠ ⊥ ∧ r b a

/-- Dual precontact algebra axioms `(D1)–(D3)` on a Boolean algebra `A`. -/
structure IsDualPrecontactAlg (D : A → A → Prop) : Prop where
  /-- `(D1)`: `a ⌣ b` implies `a ≠ ⊤ ∧ b ≠ ⊤`. -/
  ne_top : ∀ {a b : A}, D a b → a ≠ ⊤ ∧ b ≠ ⊤
  /-- `(D2)`: `a ⌣ (b ⊓ c) ↔ a ⌣ b ∨ a ⌣ c`. -/
  inf_right_iff : ∀ a b c : A, D a (b ⊓ c) ↔ D a b ∨ D a c
  /-- `(D3)`: `(a ⊓ b) ⌣ c ↔ a ⌣ c ∨ b ⌣ c`. -/
  inf_left_iff : ∀ a b c : A, D (a ⊓ b) c ↔ D a c ∨ D b c

/-- Antitonicity of a dual precontact relation in both arguments from `(D2)` and `(D3)`. -/
theorem IsDualPrecontactAlg.anti {D : A → A → Prop} (hD : IsDualPrecontactAlg D)
    {a' a b' b : A} (ha : a' ≤ a) (hb : b' ≤ b) (hab : D a b) : D a' b' := by
  have h1 : D a' b := by
    rw [← inf_eq_left.mpr ha, hD.inf_left_iff]
    exact Or.inr hab
  rw [← inf_eq_left.mpr hb, hD.inf_right_iff]
  exact Or.inr h1

/-- Additional condition `(D4)`: `a ≠ ⊤ → a ⌣ a`. -/
def DualPrecontactD4 (D : A → A → Prop) : Prop :=
  ∀ a : A, a ≠ ⊤ → D a a

/-- Additional condition `(D5)`: `a ⌣ b → b ⌣ a`. -/
def DualPrecontactD5 (D : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, D a b → D b a

/-- Subordination induced by a dual precontact relation `D`: `a ≺_D b ↔ ¬ D aᶜ b`. -/
def dualPrecontactToSubord (D : A → A → Prop) (a b : A) : Prop :=
  ¬ D aᶜ b

/-- Additional condition `(D6)`: interpolation for `≺_D`. -/
def DualPrecontactD6 (D : A → A → Prop) : Prop :=
  ∀ ⦃a c : A⦄, dualPrecontactToSubord D a c →
    ∃ b : A, dualPrecontactToSubord D a b ∧ dualPrecontactToSubord D b c

/-- Additional condition `(D7)`: `a ∉ {⊥, ⊤} → a ⌣ aᶜ ∨ aᶜ ⌣ a`. -/
def DualPrecontactD7 (D : A → A → Prop) : Prop :=
  ∀ a : A, a ≠ ⊥ → a ≠ ⊤ → D a aᶜ ∨ D aᶜ a

/-- Additional condition `(D8)`: `a ⊔ b ≠ ⊤ → a ⌣ b`. -/
def DualPrecontactD8 (D : A → A → Prop) : Prop :=
  ∀ ⦃a b : A⦄, a ⊔ b ≠ ⊤ → D a b

/-- Precontact relation `S_▷` associated with `r`: `a ≍_r b ↔ ¬ r a bᶜ`. -/
def subordToPrecontact (r : A → A → Prop) (a b : A) : Prop :=
  ¬ r a bᶜ

/-- Dual precontact relation `S_◁` associated with `r`: `a ⌣_r b ↔ ¬ r aᶜ b`. -/
def subordToDualPrecontact (r : A → A → Prop) (a b : A) : Prop :=
  ¬ r aᶜ b

/-- `(S_▷)^▷ = S` and `(C^▷)_▷ = C`. -/
@[simp]
theorem precontactToSubord_subordToPrecontact (r : A → A → Prop) :
    precontactToSubord (subordToPrecontact r) = r := by
  ext a b; simp [precontactToSubord, subordToPrecontact]

@[simp]
theorem subordToPrecontact_precontactToSubord (C : A → A → Prop) :
    subordToPrecontact (precontactToSubord C) = C := by
  ext a b; simp [precontactToSubord, subordToPrecontact]

/-- `(S_◁)^◁ = S` and `(D^◁)_◁ = D`. -/
@[simp]
theorem dualPrecontactToSubord_subordToDualPrecontact (r : A → A → Prop) :
    dualPrecontactToSubord (subordToDualPrecontact r) = r := by
  ext a b; simp [dualPrecontactToSubord, subordToDualPrecontact]

@[simp]
theorem subordToDualPrecontact_dualPrecontactToSubord (D : A → A → Prop) :
    subordToDualPrecontact (dualPrecontactToSubord D) = D := by
  ext a b; simp [dualPrecontactToSubord, subordToDualPrecontact]

/-- Equivalence between subordination algebras `(S1)–(S4)` and precontact algebras `(C1)–(C3)`.
-/
theorem isSubordAlg_iff_isPrecontactAlg {r : A → A → Prop} :
    IsSubordAlg r ↔ IsPrecontactAlg (subordToPrecontact r) := by
  refine ⟨fun hr ↦ ?_, fun hC ↦ ?_⟩
  · refine ⟨fun {a b} hab ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · constructor
      · rintro rfl; exact hab (hr.bot_rel_and_rel_top bᶜ).1
      · rintro rfl; exact hab (by simpa using (hr.bot_rel_and_rel_top a).2)
    · simp only [subordToPrecontact, compl_sup]
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact h (hr.s2 hnot.1 hnot.2)
      · rintro (hb | hc) h
        · exact hb (hr.s4 le_rfl h inf_le_left)
        · exact hc (hr.s4 le_rfl h inf_le_right)
    · simp only [subordToPrecontact]
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact h (hr.s3 hnot.1 hnot.2)
      · rintro (ha | hb) h
        · exact ha (hr.s4 le_sup_left h le_rfl)
        · exact hb (hr.s4 le_sup_right h le_rfl)
  · refine ⟨⟨?_, ?_⟩, fun {a b c} h1 h2 ↦ ?_, fun {a b c} h1 h2 ↦ ?_,
        fun {a b c d} hab hbc hcd ↦ ?_⟩
    · by_contra hnot
      have hsub : subordToPrecontact r ⊥ ⊤ := by simpa [subordToPrecontact] using hnot
      exact (hC.ne_bot hsub).1 rfl
    · by_contra hnot
      have hsub : subordToPrecontact r ⊤ ⊥ := by simpa [subordToPrecontact] using hnot
      exact (hC.ne_bot hsub).2 rfl
    · by_contra hnot
      have hsub : subordToPrecontact r a (b ⊓ c)ᶜ := by simpa [subordToPrecontact] using hnot
      rw [compl_inf, hC.sup_right_iff] at hsub
      exact hsub.elim (fun ha ↦ ha (by simpa using h1)) (fun ha ↦ ha (by simpa using h2))
    · by_contra hnot
      have hsub : subordToPrecontact r (a ⊔ b) cᶜ := by simpa [subordToPrecontact] using hnot
      rw [hC.sup_left_iff] at hsub
      exact hsub.elim (fun hc ↦ hc (by simpa using h1)) (fun hc ↦ hc (by simpa using h2))
    · by_contra hnot
      have hsub : subordToPrecontact r a dᶜ := by simpa [subordToPrecontact] using hnot
      have hd : dᶜ ≤ cᶜ := compl_le_compl hcd
      have hbc' : ¬ subordToPrecontact r b cᶜ := by simpa [subordToPrecontact] using hbc
      exact hbc' (hC.mono hab hd hsub)

/-- Equivalence between precontact algebras and subordination algebras via `precontactToSubord`.
-/
theorem isPrecontactAlg_iff_isSubordAlg {C : A → A → Prop} :
    IsPrecontactAlg C ↔ IsSubordAlg (precontactToSubord C) := by
  have h := isSubordAlg_iff_isPrecontactAlg (r := precontactToSubord C)
  rw [subordToPrecontact_precontactToSubord] at h
  exact h.symm

/-- Equivalence between subordination algebras `(S1)–(S4)` and dual precontact algebras
`(D1)–(D3)`. -/
theorem isSubordAlg_iff_isDualPrecontactAlg {r : A → A → Prop} :
    IsSubordAlg r ↔ IsDualPrecontactAlg (subordToDualPrecontact r) := by
  refine ⟨fun hr ↦ ?_, fun hD ↦ ?_⟩
  · refine ⟨fun {a b} hab ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · constructor
      · rintro rfl; exact hab (by simpa using (hr.bot_rel_and_rel_top b).1)
      · rintro rfl; exact hab (hr.bot_rel_and_rel_top aᶜ).2
    · simp only [subordToDualPrecontact]
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact h (hr.s2 hnot.1 hnot.2)
      · rintro (hb | hc) h
        · exact hb (hr.s4 le_rfl h inf_le_left)
        · exact hc (hr.s4 le_rfl h inf_le_right)
    · simp only [subordToDualPrecontact, compl_inf]
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact h (hr.s3 hnot.1 hnot.2)
      · rintro (ha | hb) h
        · exact ha (hr.s4 le_sup_left h le_rfl)
        · exact hb (hr.s4 le_sup_right h le_rfl)
  · refine ⟨⟨?_, ?_⟩, fun {a b c} h1 h2 ↦ ?_, fun {a b c} h1 h2 ↦ ?_,
        fun {a b c d} hab hbc hcd ↦ ?_⟩
    · by_contra hnot
      have hsub : subordToDualPrecontact r ⊤ ⊥ := by simpa [subordToDualPrecontact] using hnot
      exact (hD.ne_top hsub).1 rfl
    · by_contra hnot
      have hsub : subordToDualPrecontact r ⊥ ⊤ := by simpa [subordToDualPrecontact] using hnot
      exact (hD.ne_top hsub).2 rfl
    · by_contra hnot
      have hsub : subordToDualPrecontact r aᶜ (b ⊓ c) := by
        simpa [subordToDualPrecontact] using hnot
      rw [hD.inf_right_iff] at hsub
      exact hsub.elim (fun hb ↦ hb (by simpa using h1)) (fun hc ↦ hc (by simpa using h2))
    · by_contra hnot
      have hsub : subordToDualPrecontact r (a ⊔ b)ᶜ c := by
        simpa [subordToDualPrecontact] using hnot
      rw [compl_sup, hD.inf_left_iff] at hsub
      exact hsub.elim (fun ha ↦ ha (by simpa using h1)) (fun hb ↦ hb (by simpa using h2))
    · by_contra hnot
      have hsub : subordToDualPrecontact r aᶜ d := by simpa [subordToDualPrecontact] using hnot
      have hbc' : ¬ subordToDualPrecontact r bᶜ c := by
        simpa [subordToDualPrecontact] using hbc
      exact hbc' (hD.anti (compl_le_compl hab) hcd hsub)

/-- Equivalence between dual precontact algebras and subordination algebras via
`dualPrecontactToSubord`. -/
theorem isDualPrecontactAlg_iff_isSubordAlg {D : A → A → Prop} :
    IsDualPrecontactAlg D ↔ IsSubordAlg (dualPrecontactToSubord D) := by
  have h := isSubordAlg_iff_isDualPrecontactAlg (r := dualPrecontactToSubord D)
  rw [subordToDualPrecontact_dualPrecontactToSubord] at h
  exact h.symm

end SubordAndDual

/-! ### Topological Spatial Models and Lemma 2.3 -/

section TopologicalModels

variable (X : Type*) [TopologicalSpace X]

/-- Well-inside subordination relation `S_X` on `Set X`: `y ≺_τ z ↔ closure y ⊆ z`. -/
def topSubord (y z : Set X) : Prop :=
  closure y ⊆ z

/-- Topological precontact relation `C_X` on `Set X`: `y ≍_τ z ↔ (closure y ∩ closure z).Nonempty`.
-/
def topPrecontact (y z : Set X) : Prop :=
  (closure y ∩ closure z).Nonempty

/-- Topological dual precontact relation `D_X` on `Set X`:
`y ⌣_τ z ↔ interior y ∪ interior z ≠ univ`. -/
def topDualPrecontact (y z : Set X) : Prop :=
  interior y ∪ interior z ≠ Set.univ

/-- `TopologicalSpace.RegularCloseds.contact X` is the restriction of `topPrecontact X` to
regular closed subsets. -/
theorem regularCloseds_contact_iff_topPrecontact (U V : RegularCloseds X) :
    RegularCloseds.contact X U V ↔ topPrecontact X (U : Set X) (V : Set X) := by
  rw [RegularCloseds.contact_iff, topPrecontact, U.isClosed.closure_eq, V.isClosed.closure_eq]

/-- `S_X = (P(X), ≺_τ)` is a subordination algebra satisfying `(S5)` and `(S7)`. -/
theorem isSubordAlg_topSubord : IsSubordAlg (topSubord X) where
  s1 := ⟨by simp [topSubord], by simp [topSubord]⟩
  s2 {_ _ _} h1 h2 := Set.subset_inter h1 h2
  s3 {_ _ _} h1 h2 := by
    dsimp only [topSubord] at h1 h2 ⊢
    rw [closure_union]
    exact Set.union_subset h1 h2
  s4 {_ _ _ _} hab hbc hcd := (closure_mono hab).trans (hbc.trans hcd)

/-- `S_X` satisfies `(S5)`: `closure y ⊆ z → y ⊆ z`. -/
theorem topSubord_s5 {y z : Set X} (h : topSubord X y z) : y ⊆ z :=
  subset_closure.trans h

/-- `S_X` satisfies `(S7)`: `closure y` interpolates between `y` and `z`. -/
theorem topSubord_s7 {y z : Set X} (h : topSubord X y z) :
    ∃ w : Set X, topSubord X y w ∧ topSubord X w z :=
  ⟨closure y, le_rfl, by simpa [topSubord] using h⟩

/-- If `X` is `T_1`, then `S_X` satisfies `(S8)`: every nonempty `z` has a nonempty `y ≺_τ z`. -/
theorem topSubord_s8 [T1Space X] {z : Set X} (hz : z ≠ ⊥) :
    ∃ y : Set X, y ≠ ⊥ ∧ topSubord X y z := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hz
  refine ⟨{x}, Set.singleton_ne_empty x, ?_⟩
  simpa [topSubord, isClosed_singleton.closure_eq] using hx

/-- `C_X = (P(X), ≍_τ)` is a contact algebra satisfying `(C1)–(C5)` and `(C8)`. -/
theorem isContactAlg_topPrecontact : IsContactAlg (topPrecontact X) where
  ne_bot {y z} h := by
    constructor <;> rintro rfl <;> simp [topPrecontact] at h
  sup_right_iff y z w := by
    simp only [topPrecontact, closure_union, Set.inter_union_distrib_left, Set.union_nonempty]
  sup_left_iff y z w := by
    simp only [topPrecontact, closure_union, Set.union_inter_distrib_right, Set.union_nonempty]
  c4 y hy := by
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hy
    exact ⟨x, subset_closure hx, subset_closure hx⟩
  c5 {_ _} h := by simpa only [topPrecontact, Set.inter_comm] using h

/-- `C_X` satisfies `(C8)` (overlap containment). -/
theorem topPrecontact_c8 : PrecontactC8 (topPrecontact X) := by
  intro y z hyz
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hyz
  exact ⟨x, subset_closure hx.1, subset_closure hx.2⟩

private theorem isClopen_eq_empty_or_eq_univ [PreconnectedSpace X] {s : Set X} (hs : IsClopen s) :
    s = ∅ ∨ s = Set.univ := by
  by_contra h
  push Not at h
  have hne1 : (Set.univ ∩ s).Nonempty := by
    rw [Set.univ_inter]
    exact h.1
  have hne2 : (Set.univ ∩ sᶜ).Nonempty := by
    rw [Set.univ_inter]
    by_contra hempty
    apply h.2
    exact Set.eq_univ_iff_forall.mpr fun x ↦ by_contra fun hx ↦ hempty ⟨x, hx⟩
  obtain ⟨x, -, hx1, hx2⟩ := PreconnectedSpace.isPreconnected_univ s sᶜ
    hs.isOpen hs.isClosed.isOpen_compl
    (fun x _ ↦ (Classical.em (x ∈ s)).elim Or.inl Or.inr) hne1 hne2
  exact hx2 hx1

omit [TopologicalSpace X] in
private theorem inter_eq_univ_iff {s t : Set X} :
    s ∩ t = Set.univ ↔ s = Set.univ ∧ t = Set.univ :=
  ⟨fun h ↦ ⟨Set.eq_univ_of_subset Set.inter_subset_left h,
      Set.eq_univ_of_subset Set.inter_subset_right h⟩,
   fun ⟨hs, ht⟩ ↦ by rw [hs, ht, Set.univ_inter]⟩

/-- If `X` is connected, `C_X` satisfies `(C7)`. -/
theorem topPrecontact_c7 [ConnectedSpace X] : PrecontactC7 (topPrecontact X) := by
  intro y hybot hytop
  left
  by_contra hdisj
  have heq : closure y ∩ closure yᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  have h1 : y ⊆ interior y := by
    have hsub : closure y ⊆ (closure yᶜ)ᶜ := Set.subset_compl_iff_disjoint_right.mpr
      (Set.disjoint_iff_inter_eq_empty.mpr heq)
    rw [← interior_eq_compl_closure_compl] at hsub
    exact subset_closure.trans hsub
  have hy_open : IsOpen y := interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset h1)
  have hy_closed : IsClosed y := by
    have hsub : closure y ⊆ y := by
      have hsub' : closure y ⊆ (closure yᶜ)ᶜ := Set.subset_compl_iff_disjoint_right.mpr
        (Set.disjoint_iff_inter_eq_empty.mpr heq)
      have hcompl : (closure yᶜ)ᶜ ⊆ y := by
        simpa using Set.compl_subset_compl.mpr (subset_closure (s := yᶜ))
      exact hsub'.trans hcompl
    exact closure_subset_iff_isClosed.mp hsub
  rcases isClopen_eq_empty_or_eq_univ X ⟨hy_closed, hy_open⟩ with rfl | rfl
  · exact hybot rfl
  · exact hytop rfl

/-- `D_X = (P(X), ⌣_τ)` is a dual precontact algebra satisfying `(D1)–(D5)` and `(D8)`. -/
theorem isDualPrecontactAlg_topDualPrecontact : IsDualPrecontactAlg (topDualPrecontact X) where
  ne_top {y z} h := by
    constructor <;> rintro rfl <;> simp [topDualPrecontact] at h
  inf_right_iff y z w := by
    simp only [topDualPrecontact, interior_inter, Set.union_inter_distrib_left, ne_eq,
      inter_eq_univ_iff, not_and_or]
  inf_left_iff y z w := by
    simp only [topDualPrecontact, interior_inter, Set.inter_union_distrib_right, ne_eq,
      inter_eq_univ_iff, not_and_or]

/-- `D_X` satisfies `(D4)`, `(D5)`, and `(D8)`. -/
theorem topDualPrecontact_d458 :
    DualPrecontactD4 (topDualPrecontact X) ∧
    DualPrecontactD5 (topDualPrecontact X) ∧
    DualPrecontactD8 (topDualPrecontact X) := by
  refine ⟨fun y hy htop ↦ hy ?_, fun {_ _} h heq ↦ h ?_, fun {y z} hyz htop ↦ hyz ?_⟩
  · rw [Set.union_self] at htop
    exact Set.eq_univ_of_subset interior_subset htop
  · rwa [Set.union_comm] at heq
  · exact Set.eq_univ_of_subset (Set.union_subset_union interior_subset interior_subset) htop

/-- If `X` is connected, `D_X` satisfies `(D7)`. -/
theorem topDualPrecontact_d7 [ConnectedSpace X] : DualPrecontactD7 (topDualPrecontact X) := by
  intro y hybot hytop
  left
  intro htop
  have hcov : interior y ∪ interior yᶜ = Set.univ := htop
  have hcl_compl : interior yᶜ = (closure y)ᶜ := by rw [interior_compl]
  have hy_closed : IsClosed y := by
    refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
    have hcov' := hcov
    rw [hcl_compl] at hcov'
    have hx' : x ∈ interior y ∪ (closure y)ᶜ := hcov' ▸ Set.mem_univ x
    rcases hx' with hin | hnc
    · exact interior_subset hin
    · exact absurd hx hnc
  have hy_open : IsOpen y := by
    refine interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset fun x hx ↦ ?_)
    have hx' : x ∈ interior y ∪ interior yᶜ := hcov ▸ Set.mem_univ x
    rcases hx' with hin | hinc
    · exact hin
    · exact absurd hx (interior_subset hinc)
  rcases isClopen_eq_empty_or_eq_univ X ⟨hy_closed, hy_open⟩ with rfl | rfl
  · exact hybot rfl
  · exact hytop rfl

/-- Lemma 2.3: Comparison of induced subordinations, precontacts, and dual precontacts on
`(S_X, C_X, D_X)`. -/
theorem lemma2_3 (y z : Set X) :
    (precontactToSubord (topPrecontact X) y z → topSubord X y z) ∧
    (dualPrecontactToSubord (topDualPrecontact X) y z → topSubord X y z) ∧
    (subordToPrecontact (topSubord X) y z → topPrecontact X y z) ∧
    (subordToDualPrecontact (topSubord X) y z → topDualPrecontact X y z) ∧
    (topPrecontact X y z ↔
      subordToPrecontact (dualPrecontactToSubord (topDualPrecontact X)) y z) ∧
    (topDualPrecontact X y z ↔
      subordToDualPrecontact (precontactToSubord (topPrecontact X)) y z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp only [precontactToSubord, topPrecontact, Set.not_nonempty_iff_eq_empty] at h
    have hsub : closure y ⊆ (closure zᶜ)ᶜ :=
      Set.subset_compl_iff_disjoint_right.mpr (Set.disjoint_iff_inter_eq_empty.mpr h)
    rw [← interior_compl, compl_compl] at hsub
    exact hsub.trans interior_subset
  · intro h
    simp only [dualPrecontactToSubord, topDualPrecontact, not_not] at h
    have hsub : closure y ⊆ interior z := by
      rw [← compl_compl y, closure_compl]
      intro x hx
      have hmem : x ∈ interior yᶜ ∪ interior z := h ▸ Set.mem_univ x
      exact hmem.resolve_left hx
    exact hsub.trans interior_subset
  · intro h
    simp only [subordToPrecontact, topSubord] at h
    obtain ⟨x, hxcl, hxnc⟩ := Set.not_subset.mp h
    rw [Set.mem_compl_iff, not_not] at hxnc
    exact ⟨x, hxcl, subset_closure hxnc⟩
  · intro h
    simp only [subordToDualPrecontact, topSubord] at h
    obtain ⟨x, hxcl, hxz⟩ := Set.not_subset.mp h
    intro huniv
    have hx : x ∈ interior y ∪ interior z := huniv ▸ Set.mem_univ x
    rcases hx with hyi | hzi
    · rw [closure_compl] at hxcl; exact hxcl hyi
    · exact hxz (interior_subset hzi)
  · simp only [subordToPrecontact, dualPrecontactToSubord, topDualPrecontact, topPrecontact,
      not_not, interior_compl]
    constructor
    · rintro ⟨x, hxy, hxz⟩ huniv
      have hmem : x ∈ (closure y)ᶜ ∪ (closure z)ᶜ := huniv ▸ Set.mem_univ x
      exact hmem.elim (fun h ↦ h hxy) (fun h ↦ h hxz)
    · intro hne
      by_contra hdisj
      apply hne
      ext x
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      exact hdisj ⟨x, hnot.1, hnot.2⟩
  · simp only [subordToDualPrecontact, precontactToSubord, topPrecontact, topDualPrecontact,
      not_not, closure_compl]
    constructor
    · intro hne
      by_contra hdisj
      apply hne
      ext x
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_contra hnot
      push Not at hnot
      exact hdisj ⟨x, hnot.1, hnot.2⟩
    · rintro ⟨x, hxy, hxz⟩ huniv
      have hmem : x ∈ interior y ∪ interior z := huniv ▸ Set.mem_univ x
      exact hmem.elim (fun h ↦ hxy h) (fun h ↦ hxz h)

end TopologicalModels

/-! ### Strong Proximity and De Vries Compingent Models -/

section ProximityAndCompingentModels

/-- Any bounded lattice homomorphism `f : BoundedLatticeHom L M` between bounded distributive
lattices induces a strong proximity lattice `x ≺ y ↔ f x ≤ f y` on `L`. -/
theorem isStrongProximityLattice_of_boundedLatticeHom {L M : Type*}
    [DistribLattice L] [BoundedOrder L] [DistribLattice M] [BoundedOrder M]
    (f : BoundedLatticeHom L M) :
    IsStrongProximityLattice (fun x y : L ↦ f x ≤ f y) where
  p0 a := ⟨by rw [map_bot]; exact bot_le, by rw [map_top]; exact le_top⟩
  p1 a c := ⟨fun ⟨_, hab, hbc⟩ ↦ hab.trans hbc, fun hac ↦ ⟨a, le_rfl, hac⟩⟩
  p2 x y a := by rw [map_sup, sup_le_iff]
  p3 a x y := by rw [map_inf, le_inf_iff]
  p4 {_ x y} h := ⟨x, y, le_rfl, le_rfl, h⟩
  p5 {x y _} h := ⟨x, y, le_rfl, le_rfl, h⟩

/-- On any bounded distributive lattice `L`, `(· ≤ ·)` forms a strong proximity lattice. -/
theorem isStrongProximityLattice_le (L : Type*) [DistribLattice L] [BoundedOrder L] :
    IsStrongProximityLattice ((· ≤ ·) : L → L → Prop) :=
  isStrongProximityLattice_of_boundedLatticeHom (BoundedLatticeHom.id L)

/-- Non-degenerate non-Boolean strong proximity lattice witness on `Fin 3 × Fin 3` whose
subordination relation is strictly distinct from `(· ≤ ·)`. -/
theorem exists_nontrivial_strongProximityLattice :
    ∃ r : Fin 3 × Fin 3 → Fin 3 × Fin 3 → Prop,
      IsStrongProximityLattice r ∧ r ≠ (· ≤ ·) := by
  let f : BoundedLatticeHom (Fin 3 × Fin 3) (Fin 3) :=
    { toFun := Prod.fst
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  refine ⟨fun u v ↦ f u ≤ f v, isStrongProximityLattice_of_boundedLatticeHom f, fun heq ↦ ?_⟩
  have hrel : f (0, 2) ≤ f (0, 0) := le_rfl
  have hle : ((0 : Fin 3), (2 : Fin 3)) ≤ (0, 0) :=
    (congr_fun (congr_fun heq (0, 2)) (0, 0)).mp hrel
  exact absurd hle.2 (by decide)

/-- On `RegularCloseds X`, `precontactToSubord (RegularCloseds.contact X) U V` holds iff
`(U : Set X) ⊆ interior (V : Set X)`. -/
theorem regularCloseds_subord_iff (X : Type*) [TopologicalSpace X] (U V : RegularCloseds X) :
    precontactToSubord (RegularCloseds.contact X) U V ↔
      (U : Set X) ⊆ interior (V : Set X) := by
  simp only [precontactToSubord, RegularCloseds.contact_iff, RegularCloseds.coe_compl,
    closure_compl]
  refine ⟨fun h x hxU ↦ ?_, fun h ⟨x, hxU, hxn⟩ ↦ hxn (h hxU)⟩
  by_contra hxn
  exact h ⟨x, hxU, hxn⟩

/-- De Vries's theorem: on any normal `T₁` space (`T4Space X`), the regular closed Boolean algebra
`RegularCloseds X` equipped with `precontactToSubord (RegularCloseds.contact X)` (`U ≺ V ↔ U ⊆
int(V)`) is a compingent algebra. -/
theorem isCompingentAlg_regularCloseds (X : Type*) [TopologicalSpace X] [T4Space X] :
    IsCompingentAlg (precontactToSubord (RegularCloseds.contact X)) where
  toIsSubordAlg := isPrecontactAlg_iff_isSubordAlg.mp
    (isContactAlg_iff_isContactRelation.mpr
      (RegularCloseds.isContactRelation_contact X)).toIsPrecontactAlg
  s5 {U V} h := SetLike.coe_subset_coe.mp
    (((regularCloseds_subord_iff X U V).mp h).trans interior_subset)
  s6 {U V} h := by
    intro hc
    rw [compl_compl] at hc
    exact h ((RegularCloseds.isContactRelation_contact X).contact_symm hc)
  s7 {U V} h := by
    have hsub : (U : Set X) ⊆ interior (V : Set X) := (regularCloseds_subord_iff X U V).mp h
    obtain ⟨O, hO, hUO, hclO⟩ := normal_exists_closure_subset U.2.isClosed isOpen_interior hsub
    let W : RegularCloseds X := ⟨closure O, isRegularClosed_closure_of_isOpen hO⟩
    refine ⟨W, (regularCloseds_subord_iff X U W).mpr (hUO.trans hO.subset_interior_closure),
      (regularCloseds_subord_iff X W V).mpr hclO⟩
  s8 {U} hU := by
    have hint : (interior (U : Set X)).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hrc : closure (interior (U : Set X)) = (U : Set X) := isRegularClosed_iff.mp U.2
      have hUemp : (U : Set X) = ∅ := by rw [← hrc, hemp, closure_empty]
      exact hU (SetLike.ext' hUemp)
    obtain ⟨x, hx⟩ := hint
    obtain ⟨O, hO, hxO, hclO⟩ := normal_exists_closure_subset isClosed_singleton isOpen_interior
      (Set.singleton_subset_iff.mpr hx)
    let W : RegularCloseds X := ⟨closure O, isRegularClosed_closure_of_isOpen hO⟩
    have hWne : W ≠ ⊥ := RegularCloseds.coe_nonempty.mp ⟨x, subset_closure (hxO rfl)⟩
    exact ⟨W, hWne, (regularCloseds_subord_iff X W U).mpr hclO⟩

/-- Non-degenerate de Vries compingent algebra witness on `RegularCloseds ℝ` whose compingent
relation is strictly stronger than `(· ≤ ·)`. -/
theorem isCompingentAlg_regularCloseds_real_nontrivial :
    IsCompingentAlg (precontactToSubord (RegularCloseds.contact ℝ)) ∧
    precontactToSubord (RegularCloseds.contact ℝ) ≠ (· ≤ ·) := by
  refine ⟨isCompingentAlg_regularCloseds ℝ, fun heq ↦ ?_⟩
  let U : RegularCloseds ℝ := ⟨Set.Icc (-1 : ℝ) 0, by
    rw [isRegularClosed_iff, interior_Icc, closure_Ioo (by norm_num)]⟩
  let V : RegularCloseds ℝ := ⟨Set.Icc (0 : ℝ) 1, by
    rw [isRegularClosed_iff, interior_Icc, closure_Ioo (by norm_num)]⟩
  have hUV_c : RegularCloseds.contact ℝ U V := ⟨0, ⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
  have hUV_no : U ⊓ V = ⊥ := by
    apply SetLike.ext'
    change closure (interior (Set.Icc (-1 : ℝ) 0 ∩ Set.Icc (0 : ℝ) 1)) = ∅
    have hinter : Set.Icc (-1 : ℝ) 0 ∩ Set.Icc (0 : ℝ) 1 = {0} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨_, h2⟩, ⟨h3, _⟩⟩
        exact le_antisymm h2 h3
      · rintro rfl
        exact ⟨⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩⟩
    rw [hinter, interior_singleton, closure_empty]
  have hle : U ≤ Vᶜ := le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hUV_no)
  have hsub : precontactToSubord (RegularCloseds.contact ℝ) U Vᶜ :=
    (congr_fun (congr_fun heq U) Vᶜ).mpr hle
  apply hsub
  rwa [compl_compl]

end ProximityAndCompingentModels

end Papers.arxiv_2403_03148
