module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.BasicDomainTheory

/-!
# The Ind-Completion of a Preorder and Left Adjoints to Suprema (Section 5)

Formalization of the ind-completion of a preorder, directed completeness of the ind-completion,
monotonicity of the directed supremum map, left-adjunct families, and left adjoints to `⊔` from
Section 5 (`\label{sec:ind-completion}`) of Tom de Jong and Martín Hötzel Escardó,
*Continuous and algebraic domains in univalent foundations*
(`submission.tex`, lines 2008–2124).

The definition of approximating families, the coincidence lemma
(`\label{approximate-adjunct-coincidence}`), and the characterization of left adjoints via
approximating families (`\label{left-adjoint-characterisation}`, lines 2092–2163) rely on the
way-below relation from Section 4 (`\label{def:way-below}`) and are left to a downstream module
importing both Section 4 and this module.

## Main declarations

- **Directedness, suprema, and monotonicity on preorders**: `IsUpperBoundPreorder`,
  `IsSupremumPreorder`, `isSupremumPreorder_isProp`, `isSupremumPreorder_equiv`,
  `IsSemidirectedPreorder`, `IsDirectedPreorder`, `isDirectedPreorder_iff`,
  `isUpperBoundPreorder_toPreorder_iff`, `isSupremumPreorder_toPreorder_iff`,
  `isSemidirectedPreorder_toPreorder_iff`, `isDirectedPreorder_toPreorder_iff`,
  `IsDirectedCompletePreorder`, `IsMonotonePreorder`, `IsOrderReflectingPreorder`.
- **The `v`-ind-completion and `Exceeds`** (Sec. 5, ll. 2022–2067): `IndFam`
  (`\label{def:exceeds}`), `IndFam.isDirectedPreorder`, `IndFam.isDirected`, `IndFam.ofDirected`,
  `IndFam.singleton`, `Exceeds`, `exceeds_refl`, `exceeds_trans`, `indPreorder`
  (`\label{ind-completion-is-directed-complete}` (i)), `indPreorder_le_iff`, `indSup`,
  `indSup_isDirected`, `indSup_isSupremum`, `indCompletion_isDirectedComplete`
  (`\label{ind-completion-is-directed-complete}` (ii)).
- **The supremum map and left adjoints** (Sec. 5, ll. 2069–2124): `indSupMap`,
  `indSupMap_isSupremum`, `le_indSupMap`, `indSupMap_le`, `indSupMap_singleton`,
  `indSupMap_monotone` (`\label{sup-map-is-monotone}`), `IsLeftAdjunct`, `IsLeftAdjunct.sup_eq`,
  `IsLeftAdjointPreorder`, `isLeftAdjointPreorder_of_iff`, `IsLeftAdjointToSup`,
  `isLeftAdjointToSup_isProp`, `leftAdjoint_exceeds_iff`, `leftAdjoint_monotone`
  (`\label{left-adjoint-monotone}`), `isLeftAdjointToSup_iff_isLeftAdjunct`
  (`\label{left-adjoint-in-terms-of-left-adjunct-to}`), `IsLeftAdjointToSup.monotone`,
  `IsLeftAdjointToSup.orderReflecting`, `IsLeftAdjointToSup.sup_eq`.
- **Concrete domain witnesses**: `omegaDCPO_leftAdjoint`,
  `omegaDCPO_leftAdjoint_isLeftAdjointToSup`, `indPreorder_not_antisymmetric`.

## Source correspondence

- Section 5 (`\label{sec:ind-completion}`, lines 2008–2124):
  - `\label{def:exceeds}` (ll. 2022–2030) -> `IndFam`, `Exceeds`.
  - `\label{ind-completion-is-directed-complete}` (i) (ll. 2032–2034) -> `indPreorder`.
  - `\label{ind-completion-is-directed-complete}` (ii) (ll. 2035–2067) ->
    `IsDirectedCompletePreorder`, `indSup`, `indSup_isSupremum`, `indCompletion_isDirectedComplete`.
  - `\label{sup-map-is-monotone}` (ll. 2069–2081) -> `indSupMap`, `indSupMap_monotone`.
  - Left-adjunct definition (ii) (ll. 2098–2100) -> `IsLeftAdjunct`.
  - `\label{left-adjoint-in-terms-of-left-adjunct-to}` (ll. 2106–2113) ->
    `IsLeftAdjointPreorder`, `IsLeftAdjointToSup`, `isLeftAdjointToSup_iff_isLeftAdjunct`.
  - `\label{left-adjoint-monotone}` (ll. 2115–2124) -> `leftAdjoint_monotone`.
-/

namespace Papers.arxiv_2407_06956

@[expose] public section

universe v u t u' t'

/-! ### Directedness, suprema, and monotonicity on preorders -/

/-- Upper bound predicate for a family `α : I → P.carrier` in a preorder `P`. -/
def IsUpperBoundPreorder (P : Preorder.{u, t}) {I : Type*} (α : I → P.carrier)
    (x : P.carrier) : Prop :=
  ∀ i : I, P.Le (α i) x

/-- Supremum (least upper bound) predicate for a family `α : I → P.carrier` in a preorder `P`. -/
def IsSupremumPreorder (P : Preorder.{u, t}) {I : Type*} (α : I → P.carrier)
    (x : P.carrier) : Prop :=
  IsUpperBoundPreorder P α x ∧ ∀ y : P.carrier, IsUpperBoundPreorder P α y → P.Le x y

/-- Being a supremum in a preorder is a proposition. -/
theorem isSupremumPreorder_isProp (P : Preorder.{u, t}) {I : Type*} (α : I → P.carrier)
    (x : P.carrier) : IsProp (IsSupremumPreorder P α x) :=
  isProp_of_prop _

/-- Any two suprema of a family in a preorder are mutually order-equivalent. -/
theorem isSupremumPreorder_equiv (P : Preorder.{u, t}) {I : Type*} {α : I → P.carrier}
    {x y : P.carrier} (hx : IsSupremumPreorder P α x) (hy : IsSupremumPreorder P α y) :
    P.Le x y ∧ P.Le y x :=
  ⟨hx.2 y hy.1, hy.2 x hx.1⟩

/-- A family `α : I → P.carrier` in a preorder `P` is semidirected if any two indices admit a
common upper bound in the family. -/
def IsSemidirectedPreorder (P : Preorder.{u, t}) {I : Type*} (α : I → P.carrier) : Prop :=
  ∀ i j : I, ∃ k : I, P.Le (α i) (α k) ∧ P.Le (α j) (α k)

/-- A family `α : I → P.carrier` in a preorder `P` is directed if it is semidirected and its
index type is inhabited (`PropTrunc I`). -/
def IsDirectedPreorder (P : Preorder.{u, t}) {I : Type*} (α : I → P.carrier) : Prop :=
  Nonempty (PropTrunc I) ∧ IsSemidirectedPreorder P α

/-- Characterization of `IsDirectedPreorder` in terms of `Nonempty I` and
`IsSemidirectedPreorder`. -/
theorem isDirectedPreorder_iff (P : Preorder.{u, t}) {I : Type*} {α : I → P.carrier} :
    IsDirectedPreorder P α ↔ Nonempty I ∧ IsSemidirectedPreorder P α := by
  rw [IsDirectedPreorder, propTrunc_iff_nonempty]

/-- Equivalence between `IsUpperBoundPreorder P.toPreorder` and `IsUpperBound P` for a poset. -/
theorem isUpperBoundPreorder_toPreorder_iff (P : Poset.{u, t}) {I : Type*}
    {α : I → P.carrier} {x : P.carrier} :
    IsUpperBoundPreorder P.toPreorder α x ↔ IsUpperBound P α x :=
  Iff.rfl

/-- Equivalence between `IsSupremumPreorder P.toPreorder` and `IsSupremum P` for a poset. -/
theorem isSupremumPreorder_toPreorder_iff (P : Poset.{u, t}) {I : Type*}
    {α : I → P.carrier} {x : P.carrier} :
    IsSupremumPreorder P.toPreorder α x ↔ IsSupremum P α x :=
  Iff.rfl

/-- Equivalence between `IsSemidirectedPreorder P.toPreorder` and `IsSemidirected P` for a
poset. -/
theorem isSemidirectedPreorder_toPreorder_iff (P : Poset.{u, t}) {I : Type*}
    {α : I → P.carrier} :
    IsSemidirectedPreorder P.toPreorder α ↔ IsSemidirected P α :=
  Iff.rfl

/-- Equivalence between `IsDirectedPreorder P.toPreorder` and `IsDirected P` for a poset. -/
theorem isDirectedPreorder_toPreorder_iff (P : Poset.{u, t}) {I : Type*} {α : I → P.carrier} :
    IsDirectedPreorder P.toPreorder α ↔ IsDirected P α := by
  rw [isDirectedPreorder_iff, isDirected_iff]
  exact Iff.rfl

/-- A preorder `P` is `v`-directed complete if every `Type v`-indexed directed family in `P`
admits a supremum in `P`. -/
def IsDirectedCompletePreorder.{lv, lu, lt} (P : Preorder.{lu, lt}) : Prop :=
  ∀ {I : Type lv} (α : I → P.carrier), IsDirectedPreorder P α →
    ∃ x : P.carrier, IsSupremumPreorder P α x

/-- A function `f : P.carrier → Q.carrier` between preorders is monotone if it preserves the
order. -/
def IsMonotonePreorder (P : Preorder.{u, t}) (Q : Preorder.{u', t'})
    (f : P.carrier → Q.carrier) : Prop :=
  ∀ x y : P.carrier, P.Le x y → Q.Le (f x) (f y)

/-- A function `f : P.carrier → Q.carrier` between preorders is order-reflecting if
`Q.Le (f x) (f y)` implies `P.Le x y`. -/
def IsOrderReflectingPreorder (P : Preorder.{u, t}) (Q : Preorder.{u', t'})
    (f : P.carrier → Q.carrier) : Prop :=
  ∀ x y : P.carrier, Q.Le (f x) (f y) → P.Le x y

/-! ### The `v`-ind-completion and `Exceeds` (Sec. 5, ll. 2022–2067) -/

/-- Definition `\label{def:exceeds}` (Sec. 5, ll. 2022–2026): the `v`-ind-completion `Ind_v(X)`
of a preorder `X`, consisting of `Type v`-indexed directed families in `X`. -/
structure IndFam.{lv, lu, lt} (X : Preorder.{lu, lt}) : Type (max (lv + 1) lu) where
  /-- Indexing type in universe `lv`. -/
  idx : Type lv
  /-- Underlying `idx`-indexed family in `X`. -/
  family : idx → X.carrier
  /-- Proof that `family` is directed in `X`. -/
  directed : PLift (IsDirectedPreorder X family)

/-- Extract the `IsDirectedPreorder` witness of an `IndFam`. -/
theorem IndFam.isDirectedPreorder {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X) :
    IsDirectedPreorder X α.family :=
  α.directed.down

/-- Every element of `IndFam.{v} P.toPreorder` for a poset `P` is a directed family in `P`. -/
theorem IndFam.isDirected {P : Poset.{u, t}} (α : IndFam.{v} P.toPreorder) :
    IsDirected P α.family :=
  (isDirectedPreorder_toPreorder_iff P).mp α.directed.down

/-- Package a `Type v`-indexed directed family in a poset `P` as an element of `IndFam`. -/
def IndFam.ofDirected {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier)
    (h : IsDirected P α) : IndFam.{v} P.toPreorder where
  idx := I
  family := α
  directed := PLift.up ((isDirectedPreorder_toPreorder_iff P).mpr h)

@[simp] theorem IndFam.ofDirected_idx {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier)
    (h : IsDirected P α) : (IndFam.ofDirected α h).idx = I :=
  rfl

@[simp] theorem IndFam.ofDirected_family {P : Poset.{u, t}} {I : Type v} (α : I → P.carrier)
    (h : IsDirected P α) (i : I) : (IndFam.ofDirected α h).family i = α i :=
  rfl

/-- The constant singleton directed family `OneU.{v} → X.carrier` at `x : X.carrier`. -/
def IndFam.singleton.{lv, lu, lt} (X : Preorder.{lu, lt}) (x : X.carrier) : IndFam.{lv} X where
  idx := OneU.{lv}
  family := fun _ ↦ x
  directed := PLift.up ((isDirectedPreorder_iff X).mpr
    ⟨⟨OneU.star⟩, fun _ _ ↦ ⟨OneU.star, X.le_refl x, X.le_refl x⟩⟩)

@[simp] theorem IndFam.singleton_idx (X : Preorder.{u, t}) (x : X.carrier) :
    (IndFam.singleton.{v} X x).idx = OneU.{v} :=
  rfl

@[simp] theorem IndFam.singleton_family (X : Preorder.{u, t}) (x : X.carrier) (u : OneU.{v}) :
    (IndFam.singleton.{v} X x).family u = x :=
  rfl

/-- Definition `\label{def:exceeds}` (Sec. 5, ll. 2027–2030): `β` exceeds `α` (`α ≲ β`) if
every member of `α` is bounded above by some member of `β`. -/
def Exceeds {X : Preorder.{u, t}} (α β : IndFam.{v, u, t} X) : Prop :=
  ∀ i : α.idx, ∃ j : β.idx, X.Le (α.family i) (β.family j)

/-- Unfolding characterization of `Exceeds`. -/
theorem exceeds_iff {X : Preorder.{u, t}} {α β : IndFam.{v, u, t} X} :
    Exceeds α β ↔ ∀ i : α.idx, ∃ j : β.idx, X.Le (α.family i) (β.family j) :=
  Iff.rfl

/-- Reflexivity of `Exceeds` (`\label{ind-completion-is-directed-complete}` (i)). -/
theorem exceeds_refl {X : Preorder.{u, t}} (α : IndFam.{v, u, t} X) : Exceeds α α :=
  fun i ↦ ⟨i, X.le_refl (α.family i)⟩

/-- Transitivity of `Exceeds` (`\label{ind-completion-is-directed-complete}` (i)). -/
theorem exceeds_trans {X : Preorder.{u, t}} {α β γ : IndFam.{v, u, t} X}
    (hab : Exceeds α β) (hbc : Exceeds β γ) : Exceeds α γ := by
  intro i
  rcases hab i with ⟨j, hij⟩
  rcases hbc j with ⟨k, hjk⟩
  exact ⟨k, X.le_trans hij hjk⟩

/-- Lemma `\label{ind-completion-is-directed-complete}` (i) (Sec. 5, l. 2034): the `Exceeds`
relation makes the `v`-ind-completion of a preorder `X` into a preorder. -/
def indPreorder.{lv, lu, lt} (X : Preorder.{lu, lt}) :
    Preorder.{max (lv + 1) lu, max lv lt} where
  carrier := IndFam.{lv, lu, lt} X
  le α β := Omega.ofProp.{max lv lt} (Exceeds α β)
  leRefl α := Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr (exceeds_refl α))
  leTrans _ _ _ hab hbc := Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr
    (exceeds_trans
      ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hab))
      ((Omega.holds_ofProp _).mp (Omega.holdsOfWitness hbc))))

@[simp] theorem indPreorder_le_iff {X : Preorder.{u, t}} (α β : IndFam.{v, u, t} X) :
    (indPreorder.{v} X).Le α β ↔ Exceeds α β :=
  Omega.holds_ofProp _

/-- Directedness of the flattened family `(i, j) ↦ (α i).family j` for a directed family `α`
in `indPreorder.{v} X` (`\label{ind-completion-is-directed-complete}` (ii), ll. 2049–2066). -/
theorem indSup_isDirected {X : Preorder.{u, t}} {I : Type v} (α : I → IndFam.{v, u, t} X)
    (h : IsDirectedPreorder (indPreorder.{v} X) α) :
    IsDirectedPreorder X (fun (p : Σ i : I, (α i).idx) ↦ (α p.1).family p.2) := by
  rcases (isDirectedPreorder_iff (indPreorder.{v} X)).mp h with ⟨⟨i₀⟩, hsemi⟩
  rw [isDirectedPreorder_iff]
  rcases (isDirectedPreorder_iff X).mp (α i₀).isDirectedPreorder with ⟨⟨j₀⟩, _⟩
  refine ⟨⟨⟨i₀, j₀⟩⟩, ?_⟩
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  rcases hsemi i₁ i₂ with ⟨i, hi₁, hi₂⟩
  have hex₁ : Exceeds (α i₁) (α i) := (indPreorder_le_iff (α i₁) (α i)).mp hi₁
  have hex₂ : Exceeds (α i₂) (α i) := (indPreorder_le_iff (α i₂) (α i)).mp hi₂
  rcases hex₁ j₁ with ⟨j₁', hj₁'⟩
  rcases hex₂ j₂ with ⟨j₂', hj₂'⟩
  rcases ((isDirectedPreorder_iff X).mp (α i).isDirectedPreorder).2 j₁' j₂' with ⟨j, hk₁, hk₂⟩
  exact ⟨⟨i, j⟩, X.le_trans hj₁' hk₁, X.le_trans hj₂' hk₂⟩

/-- Concrete supremum `α̂ : (Σ i : I, (α i).idx) → X` of a `Type v`-indexed directed family
`α` in `indPreorder.{v} X` (Sec. 5, ll. 2045–2047). -/
def indSup {X : Preorder.{u, t}} {I : Type v} (α : I → IndFam.{v, u, t} X)
    (h : IsDirectedPreorder (indPreorder.{v} X) α) : IndFam.{v, u, t} X where
  idx := Σ i : I, (α i).idx
  family p := (α p.1).family p.2
  directed := PLift.up (indSup_isDirected α h)

@[simp] theorem indSup_idx {X : Preorder.{u, t}} {I : Type v} (α : I → IndFam.{v, u, t} X)
    (h : IsDirectedPreorder (indPreorder.{v} X) α) :
    (indSup α h).idx = Σ i : I, (α i).idx :=
  rfl

@[simp] theorem indSup_family {X : Preorder.{u, t}} {I : Type v} (α : I → IndFam.{v, u, t} X)
    (h : IsDirectedPreorder (indPreorder.{v} X) α) (p : Σ i : I, (α i).idx) :
    (indSup α h).family p = (α p.1).family p.2 :=
  rfl

/-- `indSup α h` is a supremum of `α` in `indPreorder.{v} X`
(`\label{ind-completion-is-directed-complete}` (ii), ll. 2047–2049). -/
theorem indSup_isSupremum {X : Preorder.{u, t}} {I : Type v} (α : I → IndFam.{v, u, t} X)
    (h : IsDirectedPreorder (indPreorder.{v} X) α) :
    IsSupremumPreorder (indPreorder.{v} X) α (indSup α h) := by
  refine ⟨fun i ↦ (indPreorder_le_iff _ _).mpr ?_, fun β hβ ↦ (indPreorder_le_iff _ _).mpr ?_⟩
  · intro j
    exact ⟨⟨i, j⟩, X.le_refl ((α i).family j)⟩
  · rintro ⟨i, j⟩
    exact (indPreorder_le_iff (α i) β).mp (hβ i) j

/-- Lemma `\label{ind-completion-is-directed-complete}` (ii) (Sec. 5, ll. 2035–2036):
the `v`-ind-completion `indPreorder.{v} X` of any preorder `X` is `v`-directed complete. -/
theorem indCompletion_isDirectedComplete.{lv, lu, lt} (X : Preorder.{lu, lt}) :
    IsDirectedCompletePreorder.{lv} (indPreorder.{lv} X) :=
  fun α h ↦ ⟨indSup α h, indSup_isSupremum α h⟩

/-! ### The supremum map `⊔ : Ind(D) → D` and left adjoints (Sec. 5, ll. 2069–2124) -/

/-- Directed supremum map `⊔ : Ind_v(D) → D` on the `v`-ind-completion of a `v`-dcpo `D`
(`\label{sup-map-is-monotone}`, ll. 2070–2071). -/
def indSupMap (D : DCPO.{v, u, t}) (α : IndFam.{v} D.toPoset.toPreorder) : D.carrier :=
  D.sup α.family α.isDirected

/-- `indSupMap D α` is the supremum of `α.family` in `D`. -/
theorem indSupMap_isSupremum (D : DCPO.{v, u, t}) (α : IndFam.{v} D.toPoset.toPreorder) :
    IsSupremum D.toPoset α.family (indSupMap D α) :=
  D.isSup_sup α.family α.isDirected

/-- Each element `α.family i` lies below `indSupMap D α`. -/
theorem le_indSupMap (D : DCPO.{v, u, t}) (α : IndFam.{v} D.toPoset.toPreorder) (i : α.idx) :
    D.Le (α.family i) (indSupMap D α) :=
  D.le_sup α.family α.isDirected i

/-- `indSupMap D α` is bounded above by any upper bound of `α.family`. -/
theorem indSupMap_le (D : DCPO.{v, u, t}) {α : IndFam.{v} D.toPoset.toPreorder} {y : D.carrier}
    (hy : IsUpperBound D.toPoset α.family y) : D.Le (indSupMap D α) y :=
  D.sup_le α.isDirected hy

/-- The supremum of the singleton family at `x` equals `x`. -/
@[simp] theorem indSupMap_singleton (D : DCPO.{v, u, t}) (x : D.carrier) :
    indSupMap D (IndFam.singleton.{v} D.toPoset.toPreorder x) = x := by
  refine isSupremum_unique D.toPoset (indSupMap_isSupremum D _) ⟨?_, ?_⟩
  · intro _
    exact D.le_refl x
  · intro y hy
    exact hy OneU.star

/-- Lemma `\label{sup-map-is-monotone}` (Sec. 5, ll. 2069–2081): taking directed suprema defines
a monotone map `indSupMap D : Ind_v(D) → D`. -/
theorem indSupMap_monotone (D : DCPO.{v, u, t}) :
    IsMonotonePreorder (indPreorder.{v} D.toPoset.toPreorder) D.toPoset.toPreorder
      (indSupMap D) := by
  intro α β hab
  have hex : Exceeds α β := (indPreorder_le_iff α β).mp hab
  refine indSupMap_le D fun i ↦ ?_
  rcases hex i with ⟨j, hij⟩
  exact D.le_trans hij (le_indSupMap D β j)

/-- Left-adjunct relation (Sec. 5, ll. 2098–2100): a `Type v`-indexed directed family `α` in
a `v`-dcpo `D` is left adjunct to `x : D.carrier` if `Exceeds α β ↔ D.Le x (indSupMap D β)`
for every `β : IndFam.{v} D.toPoset.toPreorder`. -/
def IsLeftAdjunct (D : DCPO.{v, u, t}) (x : D.carrier)
    (α : IndFam.{v} D.toPoset.toPreorder) : Prop :=
  ∀ β : IndFam.{v} D.toPoset.toPreorder, Exceeds α β ↔ D.Le x (indSupMap D β)

/-- Any family left adjunct to `x` has supremum `x` (Sec. 5, ll. 2121–2122, 2145–2151). -/
theorem IsLeftAdjunct.sup_eq {D : DCPO.{v, u, t}} {x : D.carrier}
    {α : IndFam.{v} D.toPoset.toPreorder} (h : IsLeftAdjunct D x α) :
    indSupMap D α = x := by
  have h1 : D.Le x (indSupMap D α) := (h α).mp (exceeds_refl α)
  have hsing : D.Le x (indSupMap D (IndFam.singleton.{v} D.toPoset.toPreorder x)) := by
    rw [indSupMap_singleton]
    exact D.le_refl x
  have hex : Exceeds α (IndFam.singleton.{v} D.toPoset.toPreorder x) :=
    (h (IndFam.singleton.{v} D.toPoset.toPreorder x)).mpr hsing
  have h2 : D.Le (indSupMap D α) x := indSupMap_le D fun i ↦ by
    rcases hex i with ⟨_, hi⟩
    exact hi
  exact D.le_antisymm h2 h1

/-- A map `L : P.carrier → Q.carrier` between preorders is a left adjoint to
`R : Q.carrier → P.carrier` if `L` and `R` are monotone and `Q.Le (L x) y ↔ P.Le x (R y)` for all
`x : P.carrier` and `y : Q.carrier`. -/
def IsLeftAdjointPreorder (P : Preorder.{u, t}) (Q : Preorder.{u', t'})
    (L : P.carrier → Q.carrier) (R : Q.carrier → P.carrier) : Prop :=
  IsMonotonePreorder P Q L ∧ IsMonotonePreorder Q P R ∧
    ∀ (x : P.carrier) (y : Q.carrier), Q.Le (L x) y ↔ P.Le x (R y)

/-- In any preorder adjunction equivalence `Q.Le (L x) y ↔ P.Le x (R y)`, both `L` and `R` are
automatically monotone. -/
theorem isLeftAdjointPreorder_of_iff {P : Preorder.{u, t}} {Q : Preorder.{u', t'}}
    {L : P.carrier → Q.carrier} {R : Q.carrier → P.carrier}
    (h : ∀ (x : P.carrier) (y : Q.carrier), Q.Le (L x) y ↔ P.Le x (R y)) :
    IsLeftAdjointPreorder P Q L R :=
  ⟨fun x₁ x₂ hx ↦ (h x₁ (L x₂)).mpr (P.le_trans hx ((h x₂ (L x₂)).mp (Q.le_refl (L x₂)))),
   fun y₁ y₂ hy ↦ (h (R y₁) y₂).mp (Q.le_trans ((h (R y₁) y₁).mpr (P.le_refl (R y₁))) hy),
   h⟩

/-- Predicate expressing that `L : D.carrier → IndFam.{v} D.toPoset.toPreorder` is a left
adjoint to `indSupMap D : Ind_v(D) → D`. -/
def IsLeftAdjointToSup (D : DCPO.{v, u, t})
    (L : D.carrier → IndFam.{v} D.toPoset.toPreorder) : Prop :=
  IsLeftAdjointPreorder D.toPoset.toPreorder (indPreorder.{v} D.toPoset.toPreorder)
    L (indSupMap D)

/-- Being a left adjoint to `indSupMap D` is a proposition. -/
theorem isLeftAdjointToSup_isProp (D : DCPO.{v, u, t})
    (L : D.carrier → IndFam.{v} D.toPoset.toPreorder) :
    IsProp (IsLeftAdjointToSup D L) :=
  isProp_of_prop _

/-- If `L x` is left adjunct to `x` for all `x`, then `Exceeds (L x) (L y) ↔ D.Le x y`. -/
theorem leftAdjoint_exceeds_iff {D : DCPO.{v, u, t}}
    {L : D.carrier → IndFam.{v} D.toPoset.toPreorder}
    (hL : ∀ x : D.carrier, IsLeftAdjunct D x (L x)) (x y : D.carrier) :
    Exceeds (L x) (L y) ↔ D.Le x y := by
  rw [hL x (L y), (hL y).sup_eq]

/-- Lemma `\label{left-adjoint-monotone}` (Sec. 5, ll. 2115–2124): if `L x` is left adjunct to
`x` for every `x : D.carrier`, then `L` is monotone and order-reflecting. -/
theorem leftAdjoint_monotone {D : DCPO.{v, u, t}}
    {L : D.carrier → IndFam.{v} D.toPoset.toPreorder}
    (hL : ∀ x : D.carrier, IsLeftAdjunct D x (L x)) :
    IsMonotonePreorder D.toPoset.toPreorder (indPreorder.{v} D.toPoset.toPreorder) L ∧
      IsOrderReflectingPreorder D.toPoset.toPreorder (indPreorder.{v} D.toPoset.toPreorder) L :=
  ⟨fun x y hxy ↦ (indPreorder_le_iff _ _).mpr ((leftAdjoint_exceeds_iff hL x y).mpr hxy),
   fun x y hxy ↦ (leftAdjoint_exceeds_iff hL x y).mp ((indPreorder_le_iff _ _).mp hxy)⟩

/-- Remark `\label{left-adjoint-in-terms-of-left-adjunct-to}` (Sec. 5, ll. 2106–2113):
a function `L : D.carrier → IndFam.{v} D.toPoset.toPreorder` is a left adjoint to `indSupMap D`
precisely when `L x` is left adjunct to `x` for every `x : D.carrier`. -/
theorem isLeftAdjointToSup_iff_isLeftAdjunct {D : DCPO.{v, u, t}}
    (L : D.carrier → IndFam.{v} D.toPoset.toPreorder) :
    IsLeftAdjointToSup D L ↔ ∀ x : D.carrier, IsLeftAdjunct D x (L x) := by
  constructor
  · intro ⟨_, _, hadj⟩ x β
    exact (indPreorder_le_iff (L x) β).symm.trans (hadj x β)
  · intro hL
    refine ⟨(leftAdjoint_monotone hL).1, indSupMap_monotone D, fun x β ↦ ?_⟩
    exact (indPreorder_le_iff (L x) β).trans (hL x β)

/-- A left adjoint to `indSupMap D` is monotone. -/
theorem IsLeftAdjointToSup.monotone {D : DCPO.{v, u, t}}
    {L : D.carrier → IndFam.{v} D.toPoset.toPreorder} (hL : IsLeftAdjointToSup D L) :
    IsMonotonePreorder D.toPoset.toPreorder (indPreorder.{v} D.toPoset.toPreorder) L :=
  (leftAdjoint_monotone ((isLeftAdjointToSup_iff_isLeftAdjunct L).mp hL)).1

/-- A left adjoint to `indSupMap D` is order-reflecting. -/
theorem IsLeftAdjointToSup.orderReflecting {D : DCPO.{v, u, t}}
    {L : D.carrier → IndFam.{v} D.toPoset.toPreorder} (hL : IsLeftAdjointToSup D L) :
    IsOrderReflectingPreorder D.toPoset.toPreorder (indPreorder.{v} D.toPoset.toPreorder) L :=
  (leftAdjoint_monotone ((isLeftAdjointToSup_iff_isLeftAdjunct L).mp hL)).2

/-- For a left adjoint `L` to `indSupMap D`, `indSupMap D (L x) = x` for every `x`. -/
theorem IsLeftAdjointToSup.sup_eq {D : DCPO.{v, u, t}}
    {L : D.carrier → IndFam.{v} D.toPoset.toPreorder} (hL : IsLeftAdjointToSup D L)
    (x : D.carrier) : indSupMap D (L x) = x :=
  ((isLeftAdjointToSup_iff_isLeftAdjunct L).mp hL x).sup_eq

/-! ### Concrete domain witnesses and non-antisymmetry of `indPreorder` -/

/-- Constructive left adjoint `Ω_v → Ind_v(Ω_v)` to `indSupMap omegaDCPO.{v}.toDCPO`, mapping
`P` to the directed family indexed by `P.Witness ⊕ OneU.{v}` (`Sum.inl _ ↦ 1`, `Sum.inr _ ↦ 0`).
-/
def omegaDCPO_leftAdjoint (P : omegaDCPO.{v}.toDCPO.carrier) :
    IndFam.{v} omegaDCPO.{v}.toDCPO.toPoset.toPreorder where
  idx := P.Witness ⊕ OneU.{v}
  family s :=
    match s with
    | Sum.inl _ => Omega.one.{v}
    | Sum.inr _ => Omega.zero.{v}
  directed := PLift.up ((isDirectedPreorder_toPreorder_iff _).mpr (by
    rw [isDirected_iff]
    refine ⟨⟨Sum.inr OneU.star⟩, ?_⟩
    rintro (w₁ | _) (w₂ | _)
    · exact ⟨Sum.inl w₁, omegaDCPO.{v}.toDCPO.le_refl _, omegaDCPO.{v}.toDCPO.le_refl _⟩
    · refine ⟨Sum.inl w₁, omegaDCPO.{v}.toDCPO.le_refl _, ?_⟩
      exact (omegaDCPO_le_iff _ _).mpr fun h ↦ False.elim (Omega.holds_zero h)
    · refine ⟨Sum.inl w₂, ?_, omegaDCPO.{v}.toDCPO.le_refl _⟩
      exact (omegaDCPO_le_iff _ _).mpr fun h ↦ False.elim (Omega.holds_zero h)
    · exact ⟨Sum.inr OneU.star, omegaDCPO.{v}.toDCPO.le_refl _,
        omegaDCPO.{v}.toDCPO.le_refl _⟩))

@[simp] theorem omegaDCPO_leftAdjoint_idx (P : omegaDCPO.{v}.toDCPO.carrier) :
    (omegaDCPO_leftAdjoint P).idx = (P.Witness ⊕ OneU.{v}) :=
  rfl

@[simp] theorem omegaDCPO_leftAdjoint_family_inl (P : omegaDCPO.{v}.toDCPO.carrier)
    (w : P.Witness) :
    (omegaDCPO_leftAdjoint P).family (Sum.inl w) = Omega.one.{v} :=
  rfl

@[simp] theorem omegaDCPO_leftAdjoint_family_inr (P : omegaDCPO.{v}.toDCPO.carrier)
    (u : OneU.{v}) :
    (omegaDCPO_leftAdjoint P).family (Sum.inr u) = Omega.zero.{v} :=
  rfl

/-- Verification that `omegaDCPO_leftAdjoint` is a left adjoint to `indSupMap` on `omegaDCPO`,
establishing non-vacuity of `IsLeftAdjunct` and `IsLeftAdjointToSup` on a non-degenerate dcpo
with carrier in `Type (v + 1)` and order in `Omega.{v}`. -/
theorem omegaDCPO_leftAdjoint_isLeftAdjointToSup :
    IsLeftAdjointToSup omegaDCPO.{v}.toDCPO omegaDCPO_leftAdjoint.{v} := by
  rw [isLeftAdjointToSup_iff_isLeftAdjunct]
  intro P β
  let fam : β.idx → Omega.{v} := β.family
  have hsup : indSupMap omegaDCPO.{v}.toDCPO β = Omega.exists fam :=
    isSupremum_unique _ (indSupMap_isSupremum _ β) (omegaDCPO_hasAllSups fam)
  constructor
  · intro hex
    refine hsup ▸ (omegaDCPO_le_iff P (Omega.exists fam)).mpr fun hp ↦ ?_
    rcases hex (Sum.inl (Omega.witnessOfHolds hp)) with ⟨j, hj⟩
    rw [omegaDCPO_leftAdjoint_family_inl] at hj
    exact (Omega.holds_exists fam).mpr
      ⟨j, (omegaDCPO_le_iff Omega.one (fam j)).mp hj Omega.holds_one_intro⟩
  · intro hle i
    have hle' : P.Holds → ∃ j : β.idx, (fam j).Holds := by
      have h1 : omegaDCPO.{v}.toDCPO.Le P (Omega.exists fam) := hsup ▸ hle
      intro hp
      exact (Omega.holds_exists fam).mp ((omegaDCPO_le_iff P (Omega.exists fam)).mp h1 hp)
    rcases i with w | _
    · rcases hle' (Omega.holdsOfWitness w) with ⟨j, hj⟩
      exact ⟨j, (omegaDCPO_le_iff Omega.one (fam j)).mpr fun _ ↦ hj⟩
    · rcases (isDirected_iff _).mp β.isDirected with ⟨⟨j₀⟩, _⟩
      exact ⟨j₀, (omegaDCPO_le_iff Omega.zero (fam j₀)).mpr
        fun h ↦ False.elim (Omega.holds_zero h)⟩

/-- Negative benchmark: `indPreorder` is genuinely a preorder and not antisymmetric in general,
as two distinct directed families in `omegaDCPO.{0}` can mutually exceed each other. -/
theorem indPreorder_not_antisymmetric :
    ∃ α β : IndFam.{0} omegaDCPO.{0}.toDCPO.toPoset.toPreorder,
      (indPreorder.{0} omegaDCPO.{0}.toDCPO.toPoset.toPreorder).Le α β ∧
      (indPreorder.{0} omegaDCPO.{0}.toDCPO.toPoset.toPreorder).Le β α ∧
      α ≠ β := by
  refine ⟨IndFam.singleton.{0} _ Omega.one.{0}, omegaDCPO_leftAdjoint.{0} Omega.one.{0},
    (indPreorder_le_iff _ _).mpr ?_, (indPreorder_le_iff _ _).mpr ?_, ?_⟩
  · intro _
    exact ⟨Sum.inl (Omega.witnessOfHolds Omega.holds_one_intro),
      omegaDCPO.{0}.toDCPO.le_refl _⟩
  · intro i
    rcases i with _ | _
    · exact ⟨OneU.star, omegaDCPO.{0}.toDCPO.le_refl _⟩
    · exact ⟨OneU.star, (omegaDCPO_le_iff _ _).mpr fun h ↦ False.elim (Omega.holds_zero h)⟩
  · intro h
    have hidx : OneU.{0} = (Omega.one.{0}.Witness ⊕ OneU.{0}) := congrArg IndFam.idx h
    have hprop_one : IsProp OneU.{0} := fun _ _ ↦ rfl
    have hprop_sum : IsProp (Omega.one.{0}.Witness ⊕ OneU.{0}) := hidx ▸ hprop_one
    have heq := hprop_sum (Sum.inl (Omega.witnessOfHolds Omega.holds_one_intro))
      (Sum.inr OneU.star)
    cases heq

end
end Papers.arxiv_2407_06956
