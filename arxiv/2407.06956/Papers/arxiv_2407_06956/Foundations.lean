module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956v5,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Small.Defs

/-!
# Type-Theoretic Foundations for Predicative Domain Theory

Foundational definitions and preliminary lemmas from Section 2 of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, lines 597–797).

## Main declarations

- **Universes & basic finite types** (Sec. 2.1): `ZeroU`, `OneU`, `TwoU`, `universeLift`,
  `universeLiftEquiv`, `FinU`, `finUEquiv`.
- **Propositions, sets, and propositional truncation** (Sec. 2.2–2.4): `IsProp`, `IsSet`,
  `isProp_pi`, `propExt_iff`, `funExt_iff`, `PropTrunc`, `PropTrunc.mk`, `PropTrunc.isProp`,
  `PropTrunc.elim`, `PropTrunc.elim_mk`, `PropTrunc.rec`, `PropTrunc.map`, `ExistsTrunc`,
  `OrTrunc`, `IsConstMap`, `constantMapToSetFactorsThroughTruncation`
  (Lemma 2.1).
- **Size, `Omega`, powersets, set replacement, and impredicativity** (Sec. 2.5):
  `IsSmall` (`\issmall`), `Omega`, `Omega.eq_iff`, `Omega.zero`, `Omega.one`, `Powerset`
  (Definition 2.4), `Powerset.mem`, `Powerset.subset` (Definition 2.5),
  `Powerset.ext`, `TotalSpace` (Definition 2.6), `Powerset.empty`, `Powerset.singleton`,
  `Powerset.union`, `Powerset.iUnion`, `TypeImage`, `setReplacement`, `PropositionalResizing`,
  `omegaEquivProp`, `impredicativityOfResizing`, `HasAllUnions`, `IsIndexedUnionOp`,
  `hasAllUnionsOfResizing`, `resizing_of_hasAllUnions`, `classicalPropEquivZeroOrOne`,
  `omegaEquivTwoOfClassical`.

## Source correspondence

- Section 2 (lines 597–797):
  - Section 2.1 (ll. 610–633): `ZeroU`, `OneU`, `universeLift`,
    `universeLiftEquiv`.
  - Sec. 2.2–2.3 (ll. 634–671): `IsProp`, `IsSet`, `isProp_pi`, `propExt_iff`, `funExt_iff`.
  - Sec. 2.4 (ll. 672–725): `PropTrunc`, `PropTrunc.elim`, `ExistsTrunc`, `OrTrunc`,
    Lemma 2.1 ->
    `constantMapToSetFactorsThroughTruncation`.
  - Section 2.5 (ll. 726–797): `IsSmall`, `Omega`,
    Definition 2.4 -> `Powerset`, Definition 2.5 -> `Powerset.mem`,
    `Powerset.subset`, Definition 2.6 -> `TotalSpace`,
    `impredicativityOfResizing`, `hasAllUnionsOfResizing`, `resizing_of_hasAllUnions`,
    `omegaEquivTwoOfClassical`.
-/

namespace Papers.arxiv_2407_06956

public section

universe u v w t

/-! ### Basic universe-polymorphic finite types (Sec. 2.1) -/

/-- The empty type placed in an arbitrary universe `u`. -/
@[expose]
def ZeroU : Type u := PEmpty.{u + 1}

/-- The unit type placed in an arbitrary universe `u`. -/
@[expose]
def OneU : Type u := PUnit.{u + 1}

/-- The unique inhabitant of `OneU`. -/
@[expose]
def OneU.star : OneU.{u} := PUnit.unit

/-- Two-element type placed in an arbitrary universe `u`. -/
@[expose]
def TwoU : Type u := Bool × OneU.{u}

/-- The `0` element of `TwoU`. -/
@[expose]
def TwoU.zero : TwoU.{u} := (false, OneU.star)

/-- The `1` element of `TwoU`. -/
@[expose]
def TwoU.one : TwoU.{u} := (true, OneU.star)

/-- Eliminator from `ZeroU` into any sort. -/
@[expose]
def ZeroU.elim {α : Sort*} (z : ZeroU.{u}) : α := PEmpty.elim z

theorem OneU.eq_star (x : OneU.{u}) : x = OneU.star := rfl

@[simp] theorem TwoU.zero_ne_one : (TwoU.zero : TwoU.{u}) ≠ TwoU.one := by
  intro h
  have := congrArg Prod.fst h
  contradiction

/-- Helper case split on `TwoU`. -/
theorem TwoU.eq_zero_or_one (b : TwoU.{u}) : b = TwoU.zero ∨ b = TwoU.one := by
  rcases b with ⟨⟨⟩, ⟨⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Universe lifting map `x ↦ (x, ★)` into `X × OneU.{v}`, mirroring `(−) × 1_V` in Sec. 2.1. -/
@[expose]
def universeLift (X : Type u) : Type (max u v) := X × OneU.{v}

/-- Explicit equivalence witnessing `X ≃ universeLift.{u, v} X`. -/
@[expose]
def universeLiftEquiv (X : Type u) : X ≃ universeLift.{u, v} X where
  toFun x := (x, OneU.star)
  invFun p := p.1
  left_inv _ := rfl
  right_inv | (_, _) => rfl

@[simp] theorem universeLiftEquiv_apply (X : Type u) (x : X) :
    universeLiftEquiv.{u, v} X x = (x, OneU.star) := rfl

@[simp] theorem universeLiftEquiv_symm_apply (X : Type u) (p : universeLift.{u, v} X) :
    (universeLiftEquiv.{u, v} X).symm p = p.1 := rfl

/-- Standard finite type `Fin n` lifted to an arbitrary universe `u`. -/
@[expose]
def FinU (n : Nat) : Type u := Fin n × OneU.{u}

/-- Canonical equivalence `Fin n ≃ FinU.{u} n`. -/
@[expose]
def finUEquiv (n : Nat) : Fin n ≃ FinU.{u} n := universeLiftEquiv (Fin n)

/-! ### Propositions and sets (Sec. 2.2–2.3) -/

/-- A type (or sort) `X` is a proposition (subsingleton) if any two elements are equal. -/
@[expose]
def IsProp (X : Sort*) : Prop := ∀ x y : X, x = y

/-- A type `X` is a set (h-set) if all of its identity types are propositions. -/
@[expose]
def IsSet (X : Sort*) : Prop := ∀ x y : X, IsProp (x = y)

theorem isProp_iff {X : Sort*} : IsProp X ↔ ∀ x y : X, x = y := Iff.rfl

theorem isProp_subsingleton (X : Sort*) [Subsingleton X] : IsProp X :=
  fun x y ↦ Subsingleton.elim x y

theorem isSet_all (X : Sort*) : IsSet X := fun _ _ _ _ ↦ rfl

theorem isProp_pi {X : Sort*} {Y : X → Sort*} (hY : ∀ x, IsProp (Y x)) :
    IsProp ((x : X) → Y x) :=
  fun f g ↦ funext fun x ↦ hY x (f x) (g x)

theorem isProp_sigma {X : Type*} {Y : X → Type*} (hX : IsProp X) (hY : ∀ x, IsProp (Y x)) :
    IsProp (Σ x, Y x) := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
  obtain rfl : x₁ = x₂ := hX x₁ x₂
  simp [hY x₁ y₁ y₂]

theorem isProp_equiv_left {X : Type u} {Y : Type v} (e : X ≃ Y) (hY : IsProp Y) : IsProp X :=
  fun x₁ x₂ ↦ e.injective (hY (e x₁) (e x₂))

theorem isProp_equiv_right {X : Type u} {Y : Type v} (e : X ≃ Y) (hX : IsProp X) : IsProp Y :=
  isProp_equiv_left e.symm hX

theorem propExt_iff {P Q : Prop} : P = Q ↔ (P → Q) ∧ (Q → P) :=
  ⟨fun h ↦ ⟨fun hp ↦ h ▸ hp, fun hq ↦ h ▸ hq⟩, fun ⟨hpq, hqp⟩ ↦ propext ⟨hpq, hqp⟩⟩

theorem funExt_iff {X : Sort*} {Y : X → Sort*} {f g : (x : X) → Y x} :
    f = g ↔ ∀ x, f x = g x :=
  ⟨fun h x ↦ congrFun h x, funext⟩

theorem isProp_of_prop (P : Prop) : IsProp P := fun _ _ ↦ rfl

/-! ### Propositional truncation (Sec. 2.4) -/

/-- The propositional truncation `‖X‖` of a type `X : Type u`, living in the same universe `u`
via `Quot` on the trivial relation. -/
@[expose]
def PropTrunc (X : Type u) : Type u := Quot (fun _ _ : X ↦ True)

/-- Introduction map `|x| : PropTrunc X`. -/
@[expose]
def PropTrunc.mk {X : Type u} (x : X) : PropTrunc X := Quot.mk _ x

theorem PropTrunc.isProp (X : Type u) : IsProp (PropTrunc X) := by
  intro a b
  refine Quot.inductionOn a (fun _ ↦ ?_)
  refine Quot.inductionOn b (fun _ ↦ ?_)
  exact Quot.sound trivial

theorem PropTrunc.subsingleton (X : Type u) : Subsingleton (PropTrunc X) :=
  ⟨PropTrunc.isProp X⟩

/-- Universal elimination principle for `PropTrunc` into any proposition `P` in any universe. -/
@[expose]
def PropTrunc.elim {X : Type u} {P : Type v} (hP : IsProp P) (f : X → P) :
    PropTrunc X → P :=
  Quot.lift f (fun x y _ ↦ hP (f x) (f y))

@[simp] theorem PropTrunc.elim_mk {X : Type u} {P : Type v} (hP : IsProp P) (f : X → P)
    (x : X) : PropTrunc.elim hP f (PropTrunc.mk x) = f x := rfl

/-- Dependent eliminator for `PropTrunc` into a family of propositions. -/
theorem PropTrunc.ind {X : Type u} {P : PropTrunc X → Prop} (f : ∀ x : X, P (PropTrunc.mk x))
    (t : PropTrunc X) : P t :=
  Quot.inductionOn t f

/-- Elimination into a `Prop`-valued target. -/
theorem PropTrunc.rec {X : Type u} {P : Prop} (f : X → P) (t : PropTrunc X) : P :=
  Quot.lift f (fun _ _ _ ↦ rfl) t

/-- Equivalence between `Nonempty X` and inhabitation of `PropTrunc X`. -/
theorem propTrunc_iff_nonempty {X : Type u} : Nonempty (PropTrunc X) ↔ Nonempty X :=
  ⟨fun ⟨t⟩ ↦ Quot.inductionOn t (fun x ↦ ⟨x⟩), fun ⟨x⟩ ↦ ⟨PropTrunc.mk x⟩⟩

/-- Functorial action of `PropTrunc` on functions. -/
@[expose]
def PropTrunc.map {X : Type u} {Y : Type v} (f : X → Y) : PropTrunc X → PropTrunc Y :=
  PropTrunc.elim (PropTrunc.isProp Y) (fun x ↦ PropTrunc.mk (f x))

@[simp] theorem PropTrunc.map_mk {X : Type u} {Y : Type v} (f : X → Y) (x : X) :
    PropTrunc.map f (PropTrunc.mk x) = PropTrunc.mk (f x) := rfl

/-- Constructive existential quantification `∃ x : X, Y x := ‖Σ x : X, Y x‖` in Type `max u v`. -/
@[expose]
def ExistsTrunc (X : Type u) (Y : X → Type v) : Type (max u v) :=
  PropTrunc (Σ x : X, Y x)

theorem ExistsTrunc.isProp (X : Type u) (Y : X → Type v) : IsProp (ExistsTrunc X Y) :=
  PropTrunc.isProp _

/-- Introduction for `ExistsTrunc`. -/
@[expose]
def ExistsTrunc.mk {X : Type u} {Y : X → Type v} (x : X) (y : Y x) : ExistsTrunc X Y :=
  PropTrunc.mk ⟨x, y⟩

/-- Eliminator for `ExistsTrunc` into any proposition. -/
@[expose]
def ExistsTrunc.elim {X : Type u} {Y : X → Type v} {P : Type w} (hP : IsProp P)
    (f : ∀ x : X, Y x → P) : ExistsTrunc X Y → P :=
  PropTrunc.elim hP (fun p ↦ f p.1 p.2)

/-- Eliminator for `ExistsTrunc` into `Prop`. -/
theorem ExistsTrunc.rec {X : Type u} {Y : X → Type v} {P : Prop}
    (f : ∀ x : X, Y x → P) (t : ExistsTrunc X Y) : P :=
  PropTrunc.rec (fun p ↦ f p.1 p.2) t

/-- Constructive disjunction `P ∨ Q := ‖P ⊕ Q‖` in Type `max u v`. -/
@[expose]
def OrTrunc (P : Type u) (Q : Type v) : Type (max u v) :=
  PropTrunc (P ⊕ Q)

theorem OrTrunc.isProp (P : Type u) (Q : Type v) : IsProp (OrTrunc P Q) :=
  PropTrunc.isProp _

/-- Constructive characterization of a constant function (`∀ x y, f x = f y`). -/
@[expose]
def IsConstMap {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ x y : X, f x = f y

/-- Lemma 2.1 (Sec. 2.4, line 720):
Every constant map to a set (`Y` is automatically a set via `isSet_all Y`) factors uniquely
through the propositional truncation of its domain. -/
@[expose]
def constantMapToSetFactorsThroughTruncation
    {X : Type u} {Y : Type v}
    (f : X → Y) (hf : IsConstMap f) :
    Σ' (g : PropTrunc X → Y), (∀ x : X, g (PropTrunc.mk x) = f x) ∧
      ∀ g' : PropTrunc X → Y, (∀ x : X, g' (PropTrunc.mk x) = f x) → g' = g :=
  ⟨Quot.lift f (fun x y _ ↦ hf x y),
   fun _ ↦ rfl,
   fun _ hg' ↦ funext fun t ↦ Quot.inductionOn t hg'⟩

@[simp] theorem constant_map_factors_through_truncation_apply
    {X : Type u} {Y : Type v}
    (f : X → Y) (hf : IsConstMap f) (x : X) :
    (constantMapToSetFactorsThroughTruncation f hf).1 (PropTrunc.mk x) = f x :=
  rfl

/-! ### Size, `Omega`, powersets, and impredicativity (Sec. 2.5) -/

/-- A type `X : Type u` is `v`-small (`X is V-small`) if there exists `Y : Type v` with `Y ≃ X`. -/
@[expose]
def IsSmall (X : Type u) : Type (max u (v + 1)) :=
  Σ (Y : Type v), Y ≃ X

theorem isSmall_iff_mathlib_small {X : Type u} :
    Nonempty (IsSmall.{u, v} X) ↔ Small.{v} X := by
  constructor
  · rintro ⟨⟨Y, e⟩⟩
    exact Small.mk' e.symm
  · intro h
    have ⟨Y, ⟨e⟩⟩ := h.equiv_small
    exact ⟨⟨Y, e.symm⟩⟩

/-- Every type in universe `v` is `v`-small. -/
@[expose]
def IsSmall.self (X : Type v) : IsSmall.{v, v} X := ⟨X, Equiv.refl X⟩

/-- Transfer `IsSmall` across a type equivalence. -/
@[expose]
def IsSmall.ofEquiv {X : Type u} {Y : Type w} (e : X ≃ Y) (h : IsSmall.{w, v} Y) :
    IsSmall.{u, v} X :=
  ⟨h.1, h.2.trans e.symm⟩

/-- Lifting `IsSmall.{u, v}` to any larger universe `max v w`. -/
@[expose]
def IsSmall.lift {X : Type u} (h : IsSmall.{u, v} X) : IsSmall.{u, max v w} X :=
  ⟨universeLift.{v, w} h.1, (universeLiftEquiv h.1).symm.trans h.2⟩

/-- Product of small types is small. -/
@[expose]
def IsSmall.prod {X : Type u} {Y : Type w} (hX : IsSmall.{u, v} X) (hY : IsSmall.{w, v} Y) :
    IsSmall.{max u w, v} (X × Y) :=
  ⟨hX.1 × hY.1, Equiv.prodCongr hX.2 hY.2⟩

/-- Sum of small types is small. -/
@[expose]
def IsSmall.sum {X : Type u} {Y : Type w} (hX : IsSmall.{u, v} X) (hY : IsSmall.{w, v} Y) :
    IsSmall.{max u w, v} (X ⊕ Y) :=
  ⟨hX.1 ⊕ hY.1, Equiv.sumCongr hX.2 hY.2⟩

/-- Dependent sum of small types over a small index is small. -/
@[expose]
def IsSmall.sigma {X : Type u} {Y : X → Type w}
    (hX : IsSmall.{u, v} X) (hY : ∀ x, IsSmall.{w, v} (Y x)) :
    IsSmall.{max u w, v} (Σ x, Y x) :=
  ⟨Σ a : hX.1, (hY (hX.2 a)).1,
   Equiv.sigmaCongr hX.2 (fun a ↦ (hY (hX.2 a)).2)⟩

/-- Dependent product of small types over a small index is small. -/
@[expose]
def IsSmall.pi {X : Type u} {Y : X → Type w}
    (hX : IsSmall.{u, v} X) (hY : ∀ x, IsSmall.{w, v} (Y x)) :
    IsSmall.{max u w, v} ((x : X) → Y x) :=
  ⟨(a : hX.1) → (hY (hX.2 a)).1,
   Equiv.piCongr hX.2 (fun a ↦ (hY (hX.2 a)).2)⟩

/-- `PropTrunc X` is `v`-small whenever `X` is `v`-small. -/
@[expose]
def IsSmall.propTrunc {X : Type u} (hX : IsSmall.{u, v} X) : IsSmall.{u, v} (PropTrunc X) :=
  ⟨PropTrunc hX.1,
   { toFun := PropTrunc.map hX.2
     invFun := PropTrunc.map hX.2.symm
     left_inv := fun _ ↦ PropTrunc.isProp _ _ _
     right_inv := fun _ ↦ PropTrunc.isProp _ _ _ }⟩

/-- Raw representative pair `(P : Type v, isProp P)` for subsingletons in universe `v`. -/
structure OmegaRaw : Type (v + 1) where
  /-- Underlying `Type v` carrier of the proposition representative. -/
  carrier : Type v
  /-- Proof irrelevance showing `carrier` is a subsingleton. -/
  isProp : ∀ x y : carrier, x = y

/-- The type `Omega.{v}` of propositions (subsingletons) in universe `v`, quotiented by
logical equivalence so propositional extensionality (`Omega.ext`) holds without univalence. -/
@[expose]
def Omega : Type (v + 1) :=
  Quot (fun P Q : OmegaRaw.{v} ↦ Nonempty P.carrier ↔ Nonempty Q.carrier)

/-- Construct an element of `Omega.{v}` from a type `P : Type v` and a proof of `IsProp P`. -/
@[expose]
def Omega.mk {P : Type v} (hP : IsProp P) : Omega.{v} :=
  Quot.mk _ ⟨P, hP⟩

/-- Construct an element of `Omega.{v}` from any Lean `Prop`, placed in universe `v`. -/
@[expose]
def Omega.ofProp (P : Prop) : Omega.{v} :=
  Omega.mk (P := ULift.{v} (PLift P)) (fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl)

/-- Truth predicate of `p : Omega.{v}` in `Prop`. -/
@[expose]
def Omega.Holds (p : Omega.{v}) : Prop :=
  Quot.lift (fun (r : OmegaRaw.{v}) ↦ Nonempty r.carrier) (fun _ _ h ↦ propext h) p

/-- Canonical `Type v` subsingleton witness for `p : Omega.{v}` (`(p.Witness) ≃ PLift p.Holds`). -/
@[expose]
def Omega.Witness (p : Omega.{v}) : Type v := ULift.{v} (PLift p.Holds)

theorem Omega.Witness.isProp (p : Omega.{v}) : IsProp p.Witness :=
  fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl

/-- Construct `p.Witness` from `p.Holds`. -/
@[expose]
def Omega.witnessOfHolds {p : Omega.{v}} (hp : p.Holds) : p.Witness :=
  ULift.up (PLift.up hp)

/-- Extract `p.Holds` from `p.Witness`. -/
theorem Omega.holdsOfWitness {p : Omega.{v}} (w : p.Witness) : p.Holds :=
  w.down.down

@[simp] theorem Omega.holds_mk {P : Type v} (hP : IsProp P) :
    (Omega.mk hP).Holds ↔ Nonempty P := Iff.rfl

@[simp] theorem Omega.holds_ofProp (P : Prop) :
    (Omega.ofProp.{v} P).Holds ↔ P :=
  ⟨fun ⟨u⟩ ↦ u.down.down, fun h ↦ ⟨ULift.up (PLift.up h)⟩⟩

@[simp] theorem Omega.ofProp_holds (p : Omega.{v}) :
    Omega.ofProp.{v} p.Holds = p := by
  induction p using Quot.ind with
  | _ r =>
    apply Quot.sound
    exact ⟨fun ⟨u⟩ ↦ u.down.down, fun hr ↦ ⟨ULift.up (PLift.up hr)⟩⟩

@[ext]
theorem Omega.ext {p q : Omega.{v}} (h : p.Holds ↔ q.Holds) : p = q := by
  induction p using Quot.ind with
  | _ _ =>
    induction q using Quot.ind with
    | _ _ => exact Quot.sound h

theorem Omega.eq_iff {p q : Omega.{v}} : p = q ↔ (p.Holds ↔ q.Holds) :=
  ⟨fun h ↦ h ▸ Iff.rfl, Omega.ext⟩

/-- The false proposition `0_v : Omega.{v}`. -/
@[expose]
def Omega.zero : Omega.{v} := Omega.mk (P := ZeroU.{v}) (fun x _ ↦ ZeroU.elim x)

/-- The true proposition `1_v : Omega.{v}`. -/
@[expose]
def Omega.one : Omega.{v} := Omega.mk (P := OneU.{v}) (fun _ _ ↦ rfl)

/-- Constructive existential quantification into `Omega.{v}` for `X : Type v` and
`P : X → Omega.{v}`. -/
@[expose]
def Omega.exists {X : Type v} (P : X → Omega.{v}) : Omega.{v} :=
  Omega.mk (P := PropTrunc (Σ x : X, (P x).Witness)) (PropTrunc.isProp _)

@[simp] theorem Omega.holds_zero : ¬ (Omega.zero.{v}).Holds := by
  rintro ⟨x⟩; exact ZeroU.elim x

@[simp] theorem Omega.holds_one : (Omega.one.{v}).Holds ↔ True :=
  ⟨fun _ ↦ trivial, fun _ ↦ ⟨OneU.star⟩⟩

theorem Omega.holds_one_intro : (Omega.one.{v}).Holds := ⟨OneU.star⟩

@[simp] theorem Omega.holds_exists {X : Type v} (P : X → Omega.{v}) :
    (Omega.exists P).Holds ↔ ∃ x : X, (P x).Holds := by
  change (Omega.mk (P := PropTrunc (Σ x : X, (P x).Witness)) _).Holds ↔ _
  rw [Omega.holds_mk, propTrunc_iff_nonempty]
  constructor
  · rintro ⟨⟨x, wx⟩⟩; exact ⟨x, wx.down.down⟩
  · rintro ⟨x, hx⟩; exact ⟨⟨x, ULift.up (PLift.up hx)⟩⟩

theorem Omega.isSet : IsSet Omega.{v} := isSet_all _

/-- Definition 2.4 (Sec. 2.5, line 758):
The `v`-powerset `P_v(X) := X → Omega.{v}` of a type `X : Type u`. -/
@[expose]
def Powerset (X : Type u) : Type (max u (v + 1)) := X → Omega.{v}

/-- Apply a subset `A : Powerset.{u, v} X` at an element `x : X`. -/
@[expose]
def Powerset.eval {X : Type u} (A : Powerset.{u, v} X) (x : X) : Omega.{v} := A x

/-- Definition 2.5 (Sec. 2.5, line 764):
Membership `x ∈ A` for `x : X` and `A : Powerset.{u, v} X`, as the `Type v` subsingleton
witness `(A.eval x).Witness`. -/
@[expose]
def Powerset.mem {X : Type u} (x : X) (A : Powerset.{u, v} X) : Type v :=
  (A.eval x).Witness

theorem Powerset.mem_isProp {X : Type u} (x : X) (A : Powerset.{u, v} X) :
    IsProp (Powerset.mem x A) :=
  Omega.Witness.isProp (A.eval x)

theorem Powerset.mem_iff_holds {X : Type u} {x : X} {A : Powerset.{u, v} X} :
    Nonempty (Powerset.mem x A) ↔ (A.eval x).Holds :=
  ⟨fun ⟨w⟩ ↦ w.down.down, fun h ↦ ⟨ULift.up (PLift.up h)⟩⟩

/-- Subset inclusion `A ⊆ B` in `Type (max u v)`: `(x : X) → mem x A → mem x B`. -/
@[expose]
def Powerset.subset {X : Type u} (A B : Powerset.{u, v} X) : Type (max u v) :=
  (x : X) → Powerset.mem x A → Powerset.mem x B

theorem Powerset.subset_isProp {X : Type u} (A B : Powerset.{u, v} X) :
    IsProp (Powerset.subset A B) :=
  isProp_pi fun x ↦ isProp_pi fun _ ↦ Powerset.mem_isProp x B

theorem Powerset.subset_iff {X : Type u} {A B : Powerset.{u, v} X} :
    Nonempty (Powerset.subset A B) ↔ ∀ x : X, (A.eval x).Holds → (B.eval x).Holds := by
  constructor
  · intro ⟨h⟩ x hx
    exact (h x (Omega.witnessOfHolds hx)).down.down
  · intro h
    exact ⟨fun x hx ↦ Omega.witnessOfHolds (h x hx.down.down)⟩

/-- Subset extensionality from bilateral inclusion (Sec. 2.5, line 772). -/
theorem Powerset.ext {X : Type u} {A B : Powerset.{u, v} X}
    (hAB : Powerset.subset A B) (hBA : Powerset.subset B A) : A = B := by
  change (fun x ↦ A.eval x) = (fun x ↦ B.eval x)
  funext x
  exact Omega.ext ⟨fun h ↦ (hAB x (Omega.witnessOfHolds h)).down.down,
                   fun h ↦ (hBA x (Omega.witnessOfHolds h)).down.down⟩

theorem Powerset.eq_iff {X : Type u} {A B : Powerset.{u, v} X} :
    A = B ↔ ∀ x : X, (A.eval x).Holds ↔ (B.eval x).Holds := by
  constructor
  · rintro rfl _; exact Iff.rfl
  · intro h
    change (fun x ↦ A.eval x) = (fun x ↦ B.eval x)
    funext x
    exact Omega.ext (h x)

/-- Definition 2.6 (Sec. 2.5, line 775):
Total space `T(S) := Σ x : X, mem x S` of a `t`-valued subset `S : Powerset.{u, t} X`. -/
@[expose]
def TotalSpace {X : Type u} (S : Powerset.{u, t} X) : Type (max u t) :=
  Σ x : X, Powerset.mem x S

/-- The empty subset in `Powerset.{u, v} X`. -/
@[expose]
def Powerset.empty {X : Type u} : Powerset.{u, v} X := fun _ ↦ Omega.zero

/-- Singleton subset `{x}` in `Powerset.{u, v} X`. -/
@[expose]
def Powerset.singleton {X : Type u} (x : X) : Powerset.{u, v} X :=
  fun y ↦ Omega.ofProp (y = x)

/-- Binary union `A ∪ B` of two subsets in `Powerset.{u, v} X`. -/
@[expose]
def Powerset.union {X : Type u} (A B : Powerset.{u, v} X) : Powerset.{u, v} X :=
  fun x ↦ Omega.mk (P := OrTrunc (Powerset.mem x A) (Powerset.mem x B)) (OrTrunc.isProp _ _)

/-- Indexed union `⋃_{i : I} α i` of an `I : Type v` family in `Powerset.{u, v} X`. -/
@[expose]
def Powerset.iUnion {X : Type u} {I : Type v} (α : I → Powerset.{u, v} X) : Powerset.{u, v} X :=
  fun x ↦ Omega.mk (P := PropTrunc (Σ i : I, Powerset.mem x (α i))) (PropTrunc.isProp _)

theorem Powerset.eval_empty {X : Type u} (x : X) :
    (Powerset.empty.{u, v} (X := X)).eval x = Omega.zero := rfl

@[simp] theorem Powerset.mem_empty {X : Type u} (x : X) :
    ¬ ((Powerset.empty.{u, v} (X := X)).eval x).Holds :=
  Omega.holds_zero

@[simp] theorem Powerset.mem_singleton {X : Type u} (x y : X) :
    ((Powerset.singleton.{u, v} x).eval y).Holds ↔ y = x :=
  Omega.holds_ofProp (y = x)

@[simp] theorem Powerset.mem_union {X : Type u} (A B : Powerset.{u, v} X) (x : X) :
    ((Powerset.union A B).eval x).Holds ↔ (A.eval x).Holds ∨ (B.eval x).Holds := by
  change (Omega.mk (P := OrTrunc (Powerset.mem x A) (Powerset.mem x B)) _).Holds ↔ _
  rw [Omega.holds_mk]
  change Nonempty (PropTrunc (Powerset.mem x A ⊕ Powerset.mem x B)) ↔ _
  rw [propTrunc_iff_nonempty]
  constructor
  · rintro ⟨w | w⟩
    · exact Or.inl w.down.down
    · exact Or.inr w.down.down
  · rintro (h | h)
    · exact ⟨Sum.inl (Omega.witnessOfHolds h)⟩
    · exact ⟨Sum.inr (Omega.witnessOfHolds h)⟩

@[simp] theorem Powerset.mem_iUnion {X : Type u} {I : Type v} (α : I → Powerset.{u, v} X)
    (x : X) :
    ((Powerset.iUnion α).eval x).Holds ↔ ∃ i : I, ((α i).eval x).Holds := by
  change (Omega.mk (P := PropTrunc (Σ i : I, Powerset.mem x (α i))) _).Holds ↔ _
  rw [Omega.holds_mk, propTrunc_iff_nonempty]
  constructor
  · rintro ⟨⟨i, w⟩⟩; exact ⟨i, w.down.down⟩
  · rintro ⟨i, h⟩; exact ⟨⟨i, Omega.witnessOfHolds h⟩⟩

/-- Canonical set-theoretic image `Im(f) := Σ y : Y, ‖Σ x : X, f x = y‖` of `f : X → Y`. -/
@[expose]
def TypeImage {X : Type u} {Y : Type w} (f : X → Y) : Type (max u w) :=
  Σ y : Y, Quot (fun _ _ : {x : X // f x = y} ↦ True)

/-- Quotient-based equivalence `Quot (fun x₁ x₂ ↦ f x₁ = f x₂) ≃ TypeImage f`, yielding
set replacement into universe `u` from Lean's quotient types without choice or univalence. -/
@[expose]
def quotTypeImageEquiv {X : Type u} {Y : Type w} (f : X → Y) :
    Quot (fun x₁ x₂ : X ↦ f x₁ = f x₂) ≃ TypeImage f where
  toFun := Quot.lift (fun x ↦ ⟨f x, Quot.mk _ ⟨x, rfl⟩⟩) (by
    intro x₁ x₂ h
    have aux : ∀ y (h₁ : f x₁ = y) (h₂ : f x₂ = y),
        (⟨f x₁, Quot.mk (fun _ _ : {x : X // f x = f x₁} ↦ True) ⟨x₁, rfl⟩⟩ : TypeImage f) =
        ⟨y, Quot.mk (fun _ _ : {x : X // f x = y} ↦ True) ⟨x₂, h₂⟩⟩ := by
      intro y h₁ h₂
      subst h₁
      congr 1
      exact Quot.sound trivial
    exact aux (f x₂) h rfl)
  invFun p :=
    Quot.lift (fun x ↦ Quot.mk _ x.1) (fun x₁ x₂ _ ↦ Quot.sound (x₁.2.trans x₂.2.symm)) p.2
  left_inv q := by
    induction q using Quot.ind with
    | _ x => rfl
  right_inv p := by
    rcases p with ⟨y, t⟩
    induction t using Quot.ind with
    | _ x =>
      rcases x with ⟨x, hxy⟩
      subst hxy
      rfl

/-- Set replacement (Section 7.3): the image `TypeImage f` of a map
from a `v`-small type `X` into any type `Y` is `v`-small (`IsSmall.{max u w, v} (TypeImage f)`). -/
@[expose]
def setReplacement {X : Type u} {Y : Type w} (hX : IsSmall.{u, v} X) (f : X → Y) :
    IsSmall.{max u w, v} (TypeImage f) :=
  let f' : hX.1 → Y := f ∘ hX.2
  let e : Quot (fun a₁ a₂ : hX.1 ↦ f' a₁ = f' a₂) ≃ TypeImage f :=
    { toFun := Quot.lift (fun a ↦ ⟨f' a, Quot.mk _ ⟨hX.2 a, rfl⟩⟩) (by
        intro a₁ a₂ h
        have aux : ∀ y (h₁ : f' a₁ = y) (h₂ : f' a₂ = y),
            (⟨f' a₁, Quot.mk (fun _ _ : {x : X // f x = f' a₁} ↦ True) ⟨hX.2 a₁, rfl⟩⟩ :
              TypeImage f) =
            ⟨y, Quot.mk (fun _ _ : {x : X // f x = y} ↦ True) ⟨hX.2 a₂, h₂⟩⟩ := by
          intro y h₁ h₂
          subst h₁
          congr 1
          exact Quot.sound trivial
        exact aux (f' a₂) h rfl)
      invFun p :=
        Quot.lift (fun x ↦ Quot.mk _ (hX.2.symm x.1)) (by
          intro x₁ x₂ _
          apply Quot.sound
          change f (hX.2 (hX.2.symm x₁.1)) = f (hX.2 (hX.2.symm x₂.1))
          simp only [Equiv.apply_symm_apply]
          exact x₁.2.trans x₂.2.symm) p.2
      left_inv q := by
        induction q using Quot.ind with
        | _ a =>
          dsimp
          simp only [Equiv.symm_apply_apply]
      right_inv p := by
        rcases p with ⟨y, t⟩
        induction t using Quot.ind with
        | _ x =>
          rcases x with ⟨x, hxy⟩
          have hfx : f' (hX.2.symm x) = y := by
            change f (hX.2 (hX.2.symm x)) = y
            simpa using hxy
          have aux : ∀ z (h₁ : f' (hX.2.symm x) = z) (h₂ : f x = z),
              (⟨f' (hX.2.symm x),
                Quot.mk (fun _ _ : {x' : X // f x' = f' (hX.2.symm x)} ↦ True)
                  ⟨hX.2 (hX.2.symm x), rfl⟩⟩ : TypeImage f) =
              ⟨z, Quot.mk (fun _ _ : {x' : X // f x' = z} ↦ True) ⟨x, h₂⟩⟩ := by
            intro z h₁ h₂
            subst h₁
            congr 1
            exact Quot.sound trivial
          exact aux y hfx hxy }
  ⟨Quot (fun a₁ a₂ : hX.1 ↦ f' a₁ = f' a₂), e⟩

/-- Propositional impredicativity of universe `v`: `Omega.{v}` is `v`-small (Sec. 2.5, line 782). -/
@[expose]
def PropositionalImpredicativity : Type (v + 1) :=
  IsSmall.{v + 1, v} Omega.{v}

/-- Propositional resizing: every proposition `P : Type u` is `v`-small (Sec. 2.5, ll. 784–785,
and Sec. 7.2, ll. 3093–3095). -/
@[expose]
def PropositionalResizing : Prop :=
  ∀ (P : Type u), IsProp P → Nonempty (IsSmall.{u, v} P)

/-- Every `Type u` proposition resizes to `Type v` in Lean 4 CIC because `Prop` is impredicative
(`ULift.{v} (PLift (Nonempty P)) ≃ P`). -/
theorem propositionalResizing_in_lean : PropositionalResizing.{u, v} :=
  fun P hP ↦
    ⟨⟨ULift.{v} (PLift (Nonempty P)),
      { toFun := fun u ↦ Classical.choice u.down.down
        invFun := fun x ↦ ULift.up (PLift.up ⟨x⟩)
        left_inv := fun ⟨⟨_⟩⟩ ↦ rfl
        right_inv := fun _ ↦ hP _ _ }⟩⟩

/-- In Lean 4 CIC, `Omega.{v}` is canonically equivalent to `Prop : Type 0`. -/
@[expose]
noncomputable def omegaEquivProp : Omega.{v} ≃ Prop where
  toFun p := p.Holds
  invFun P := Omega.ofProp P
  left_inv p := Omega.ofProp_holds p
  right_inv P := propext (Omega.holds_ofProp P)

/-- Since `Prop : Type 0` lives in `Type 0`, `Omega.{v}` is `v`-small in Lean 4 CIC for every
universe `v` (`ULift.{v, 0} Prop ≃ Omega.{v}`). -/
@[expose]
noncomputable def impredicativityOfResizing : PropositionalImpredicativity.{v} :=
  ⟨ULift.{v, 0} Prop,
   { toFun := fun u ↦ Omega.ofProp u.down
     invFun := fun p ↦ ULift.up p.Holds
     left_inv := fun ⟨P⟩ ↦ congrArg ULift.up (propext (Omega.holds_ofProp P))
     right_inv := fun p ↦ Omega.ofProp_holds p }⟩

/-- Arbitrary unions of subsets indexed by `I : Type u` in `Powerset.{w, v} X`. -/
@[expose]
def HasAllUnions.{w', u', v'} (X : Type w') (I : Type u') : Type (max u' w' (v' + 1)) :=
  (I → Powerset.{w', v'} X) → Powerset.{w', v'} X

/-- Predicate asserting that `uOp : HasAllUnions X I` computes the indexed union of subsets. -/
@[expose]
def IsIndexedUnionOp {X : Type w} {I : Type u} (uOp : HasAllUnions.{w, u, v} X I) : Prop :=
  ∀ (α : I → Powerset.{w, v} X) (x : X),
    ((uOp α).eval x).Holds ↔ ∃ i : I, ((α i).eval x).Holds

/-- Propositional resizing yields unions of arbitrary subsets (Sec. 2.5, ll. 787–789). -/
@[expose]
noncomputable def hasAllUnionsOfResizing {X : Type w}
    (hr : PropositionalResizing.{max u v, v}) (I : Type u) :
    Σ' (uOp : HasAllUnions.{w, u, v} X I), PLift (IsIndexedUnionOp uOp) :=
  ⟨fun α x ↦
    let P := PropTrunc (Σ i : I, Powerset.mem x (α i))
    let sP := Classical.choice (hr P (PropTrunc.isProp _))
    Omega.mk (P := sP.1) (isProp_equiv_left sP.2 (PropTrunc.isProp _)),
   PLift.up (fun α x ↦ by
     let sP :=
       Classical.choice (hr (PropTrunc (Σ i : I, Powerset.mem x (α i))) (PropTrunc.isProp _))
     change (Omega.mk (P := sP.1) _).Holds ↔ _
     rw [Omega.holds_mk]
     constructor
     · rintro ⟨y⟩
       exact PropTrunc.rec (fun p ↦ ⟨p.1, Omega.holdsOfWitness p.2⟩) (sP.2 y)
     · rintro ⟨i, hi⟩
       exact ⟨sP.2.symm (PropTrunc.mk ⟨i, Omega.witnessOfHolds hi⟩)⟩)⟩

/-- Having arbitrary unions for `OneU.{u}` implies propositional resizing `u -> v` (Sec. 2.5,
ll. 787–789). -/
theorem resizing_of_hasAllUnions
    (hu : (I : Type u) → Σ' (uOp : HasAllUnions.{u, u, v} OneU.{u} I),
      PLift (IsIndexedUnionOp uOp)) :
    PropositionalResizing.{u, v} :=
  fun P hP ↦
    let α : P → Powerset.{u, v} OneU.{u} := fun _ _ ↦ Omega.one
    let uP := ((hu P).1 α).eval OneU.star
    ⟨⟨uP.Witness,
      { toFun := fun w ↦ by
          have h1 : (((hu P).1 α).eval OneU.star).Holds := Omega.holdsOfWitness w
          rw [(hu P).2.down α OneU.star] at h1
          exact Classical.choose h1
        invFun := fun p ↦
          Omega.witnessOfHolds (((hu P).2.down α OneU.star).mpr ⟨p, Omega.holds_one_intro⟩)
        left_inv := fun _ ↦ Omega.Witness.isProp _ _ _
        right_inv := fun _ ↦ hP _ _ }⟩⟩

/-- Under `Classical` (`LEM`), any proposition `P : Type u` is equivalent to `ZeroU.{0}` or
`OneU.{0}` (Sec. 2.5, ll. 791–796). -/
@[expose]
noncomputable def classicalPropEquivZeroOrOne {P : Type u} (hP : IsProp P) :
    (P ≃ ZeroU.{0}) ⊕ (P ≃ OneU.{0}) := by
  classical
  by_cases h : Nonempty P
  · refine Sum.inr ⟨fun _ ↦ OneU.star, fun _ ↦ Classical.choice h, fun _ ↦ hP _ _, fun _ ↦ rfl⟩
  · refine Sum.inl ⟨fun p ↦ False.elim (h ⟨p⟩), fun z ↦ ZeroU.elim z,
      fun p ↦ False.elim (h ⟨p⟩), fun z ↦ ZeroU.elim z⟩

/-- Under `Classical` (`LEM`), `Omega.{v}` is equivalent to `TwoU.{0}` (Sec. 2.5, ll. 791–796). -/
@[expose]
noncomputable def omegaEquivTwoOfClassical : Omega.{v} ≃ TwoU.{0} := by
  classical
  refine
    { toFun := fun p ↦ if _ : p.Holds then TwoU.one else TwoU.zero
      invFun := fun b ↦ if b = TwoU.one then Omega.one else Omega.zero
      left_inv := fun p ↦ ?_
      right_inv := fun b ↦ ?_ }
  · by_cases hp : p.Holds
    · change (if (if _ : p.Holds then TwoU.one else TwoU.zero) = TwoU.one
        then Omega.one else Omega.zero) = p
      rw [dite_eq_left hp, ite_eq_left (rfl : TwoU.one = TwoU.one)]
      ext
      exact ⟨fun _ ↦ hp, fun _ ↦ Omega.holds_one_intro⟩
    · change (if (if _ : p.Holds then TwoU.one else TwoU.zero) = TwoU.one
        then Omega.one else Omega.zero) = p
      rw [dite_eq_right hp, ite_eq_right TwoU.zero_ne_one]
      ext
      exact ⟨fun h ↦ False.elim (Omega.holds_zero h), fun h ↦ False.elim (hp h)⟩
  · rcases TwoU.eq_zero_or_one b with rfl | rfl
    · change (if _ : (if TwoU.zero = TwoU.one then Omega.one else Omega.zero).Holds
        then TwoU.one else TwoU.zero) = TwoU.zero
      rw [ite_eq_right TwoU.zero_ne_one]
      exact dite_eq_right Omega.holds_zero
    · change (if _ : (if TwoU.one = TwoU.one then Omega.one else Omega.zero).Holds
        then TwoU.one else TwoU.zero) = TwoU.one
      rw [ite_eq_left (rfl : TwoU.one = TwoU.one)]
      exact dite_eq_left Omega.holds_one_intro

end
end Papers.arxiv_2407_06956
