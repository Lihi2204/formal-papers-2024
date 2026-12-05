module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Quot
public import Mathlib.Logic.Equiv.Basic

/-!
# Foundations: Propositions, Truncations, Universe Smallness, and Powersets

Formalizes Section 2 (`sec:foundations`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.IsProp`, `Papers.arxiv_2407_06952.IsSet`: proposition and set
  truncation levels in type theory, with Kraus et al. Lemma 3.11 (`isSet_of_weaklyConstEndo`)
  and Theorem 5.4 (`truncRecOfConst`, factoring weakly constant maps into sets through `Trunc`).
- `Papers.arxiv_2407_06952.IsSmall`: $\mathcal{U}$-smallness of a type
  ($\Sigma_{Y : \mathcal{U}} Y \simeq X$).
- `Papers.arxiv_2407_06952.PropU`: the type $\Omega_{\mathcal{U}}$ of propositions at universe
  level `u` (living in `Type (u + 1)`), with its `Type u` carrier `PropU.Carrier` and
  extensionality characterization `PropU.eq_iff`.
- `Papers.arxiv_2407_06952.Powerset`, `Papers.arxiv_2407_06952.Powerset.Mem`,
  `Papers.arxiv_2407_06952.Powerset.Subset`, `Papers.arxiv_2407_06952.Powerset.ext_iff`:
  $\mathcal{V}$-powersets $\mathcal{P}_{\mathcal{V}}(X)$, membership, inclusion, and subset
  extensionality.

## Source correspondence

- `part-1.tex`, Section 2:
  - Section 2.2: `IsProp`, `IsSet`
  - Section 2.4: `truncRecOfConst`, `truncRecOfConst_mk`, `isSet_of_weaklyConstEndo`
  - Definition 2.1: `IsSmall`
  - Definition 2.2: `PropU`, `PropU.Carrier`
  - Definitions 2.3–2.4: `Powerset`, `Powerset.Mem`, `Powerset.Subset`, `Powerset.ext_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe u v w

/-! ### Propositions, Sets, and Propositional Truncation -/

/-- A type `X` is a proposition (subsingleton) if any two of its elements are equal. -/
def IsProp (X : Sort u) : Prop :=
  ∀ x y : X, x = y

/-- Characterization of `IsProp X` in terms of `Subsingleton X`. -/
theorem isProp_iff_subsingleton {X : Sort u} : IsProp X ↔ Subsingleton X :=
  ⟨fun h ↦ ⟨h⟩, fun ⟨h⟩ ↦ h⟩

/-- A type `X` is a set (0-truncated) if all of its identity types `x = y` are propositions. -/
def IsSet (X : Sort u) : Prop :=
  ∀ x y : X, IsProp (x = y)

/-- Every Lean type is a set. -/
theorem isSet_of_type (X : Sort u) : IsSet X :=
  fun _ _ _ _ ↦ rfl

private theorem eq_symm_trans_of_weaklyConst {X : Type u}
    (f : ∀ x y : X, x = y → x = y) {x y : X} (p : x = y) :
    p = (f x x rfl).symm.trans (f x y p) := by
  cases p
  simp

/-- Kraus et al. Lemma 3.11: a type admitting a family of weakly constant endomaps on its
identity types is a set. -/
theorem isSet_of_weaklyConstEndo {X : Type u}
    (f : ∀ x y : X, x = y → x = y)
    (hf : ∀ x y : X, ∀ p q : x = y, f x y p = f x y q) :
    IsSet X := by
  intro x y p q
  rw [eq_symm_trans_of_weaklyConst f p, eq_symm_trans_of_weaklyConst f q, hf x y p q]

/-- Kraus et al. Theorem 5.4: any weakly constant function from `X` into a set `Y` factors
through the propositional truncation `Trunc X`. -/
def truncRecOfConst {X : Type u} {Y : Type v} (_ : IsSet Y)
    (f : X → Y) (hf : ∀ x₁ x₂ : X, f x₁ = f x₂) : Trunc X → Y :=
  Trunc.lift f hf

/-- Computation rule for `truncRecOfConst` on `Trunc.mk x`. -/
@[simp, grind =]
theorem truncRecOfConst_mk {X : Type u} {Y : Type v} (hY : IsSet Y)
    (f : X → Y) (hf : ∀ x₁ x₂ : X, f x₁ = f x₂) (x : X) :
    truncRecOfConst hY f hf (Trunc.mk x) = f x :=
  rfl

/-! ### Universe Smallness and Type of Propositions -/

/-- A type `X` in universe `v` is `u`-small if there exists a type `Y` in universe `u`
equivalent to `X`. -/
def IsSmall (X : Type v) : Type (max (u + 1) v) :=
  Σ Y : Type u, Y ≃ X

/-- Any type in universe `u` is `u`-small. -/
def IsSmall.self (X : Type u) : IsSmall.{u} X :=
  ⟨X, Equiv.refl X⟩

/-- Smallness is preserved under equivalence of targets. -/
def IsSmall.ofEquiv {X : Type v} {Y : Type w}
    (e : X ≃ Y) (h : IsSmall.{u} X) : IsSmall.{u} Y :=
  ⟨h.1, h.2.trans e⟩

/-- Lifting a type from `Type v` to `Type (max u v)` witnesses `(max u v)`-smallness. -/
def IsSmall.ulift (X : Type v) : IsSmall.{max u v} X :=
  ⟨ULift.{u} X, Equiv.ulift⟩

/-- The type of propositions at universe level `u` (corresponding to $\Omega_{\mathcal{U}}$ in
`Type (u + 1)`). -/
@[ext]
structure PropU : Type (u + 1) where
  /-- The underlying proposition. -/
  holds : Prop

namespace PropU

/-- Unfolding lemma for `PropU` equality via propositional extensionality. -/
theorem eq_iff {P Q : PropU.{u}} : P = Q ↔ (P.holds ↔ Q.holds) :=
  ⟨fun h ↦ h ▸ Iff.rfl, fun h ↦ PropU.ext (propext h)⟩

/-- The `Type u` carrier associated to `P : PropU.{u}`. -/
abbrev Carrier (P : PropU.{u}) : Type u :=
  ULift.{u} (PLift P.holds)

instance instSubsingletonCarrier (P : PropU.{u}) : Subsingleton P.Carrier :=
  ⟨fun ⟨⟨_⟩⟩ ⟨⟨_⟩⟩ ↦ rfl⟩

/-- `PropU.Carrier P` satisfies `IsProp`. -/
theorem isProp_carrier (P : PropU.{u}) : IsProp P.Carrier :=
  fun a b ↦ Subsingleton.elim a b

/-- Construct a `PropU.{u}` from a `Type u`. -/
def ofType (A : Type u) : PropU.{u} :=
  ⟨Nonempty A⟩

/-- When `A : Type u` is a subsingleton, `(PropU.ofType A).Carrier` is equivalent to `A`. -/
noncomputable def ofSubsingletonEquiv (A : Type u) [Subsingleton A] :
    (ofType A).Carrier ≃ A where
  toFun h := Classical.choice h.down.down
  invFun a := ⟨⟨⟨a⟩⟩⟩
  left_inv a := Subsingleton.elim _ a
  right_inv a := Subsingleton.elim _ a

/-- Lift a proposition from `PropU.{u}` to `PropU.{max u v}`. -/
def lift (P : PropU.{u}) : PropU.{max u v} :=
  ⟨P.holds⟩

@[simp]
theorem lift_holds (P : PropU.{u}) : (P.lift.{u, v}).holds ↔ P.holds :=
  Iff.rfl

/-- The false proposition in `PropU.{u}`. -/
def bot : PropU.{u} :=
  ⟨False⟩

@[simp]
theorem bot_holds : (bot.{u}).holds ↔ False :=
  Iff.rfl

/-- The true proposition in `PropU.{u}`. -/
def top : PropU.{u} :=
  ⟨True⟩

@[simp]
theorem top_holds : (top.{u}).holds ↔ True :=
  Iff.rfl

/-- Implication of two propositions in `PropU.{u}`. -/
def imp (P Q : PropU.{u}) : PropU.{u} :=
  ⟨P.holds → Q.holds⟩

@[simp]
theorem imp_holds (P Q : PropU.{u}) : (P.imp Q).holds ↔ (P.holds → Q.holds) :=
  Iff.rfl

end PropU

/-! ### Powersets -/

/-- The `v`-powerset of a type `X : Type u`, defined as `X → PropU.{v}` in
`Type (max u (v + 1))`. -/
def Powerset (X : Type u) : Type (max u (v + 1)) :=
  X → PropU.{v}

namespace Powerset

/-- Membership `x ∈ A` for `x : X` and `A : Powerset.{u, v} X`. -/
def Mem {X : Type u} (x : X) (A : Powerset.{u, v} X) : Prop :=
  (A x).holds

/-- Inclusion `A ⊆ B` for `A, B : Powerset.{u, v} X`. -/
def Subset {X : Type u} (A B : Powerset.{u, v} X) : Prop :=
  ∀ x : X, Mem x A → Mem x B

/-- Two `v`-subsets of `X` are equal if and only if they mutually include each other. -/
theorem ext_iff {X : Type u} (A B : Powerset.{u, v} X) :
    A = B ↔ Subset A B ∧ Subset B A := by
  constructor
  · rintro rfl
    exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  · rintro ⟨hAB, hBA⟩
    funext x
    exact PropU.ext (propext ⟨hAB x, hBA x⟩)

end Powerset

end Papers.arxiv_2407_06952
