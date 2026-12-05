module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, "Sequential choice
   functions and stability problems", arXiv:2401.00748 (v1), https://arxiv.org/abs/2401.00748v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_00748/README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Card

/-!
# Plott Choice Functions, Sequential Composition, and Fiber Integration

This module formalizes the foundational theory of choice functions on sets `Set X` and the two
constructions of Plott choice functions under standard Lean axioms: sequential composition and
integration over fibers of a map.

## Main declarations

* `Papers.arxiv_2401_00748.ChoiceFunction`: choice functions `C : Set X → Set X` satisfying
  `C A ⊆ A` for every menu `A`.
* `Papers.arxiv_2401_00748.ChoiceFunction.IsConsistent`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsSubstitutable`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsPlott`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsPathIndependent`: consistency, substitution
  (heredity), Plott choice functions, and Plott's path-independence identity, together with the
  equivalence `isPlott_iff_isPathIndependent`.
* `Papers.arxiv_2401_00748.ChoiceFunction.BlairLe`,
  `Papers.arxiv_2401_00748.ChoiceFunction.AcceptableMenu`: the Blair revealed-preference
  preorder `C (A ∪ B) ⊆ B` and the lattice of acceptable menus of a Plott choice function.
* `Papers.arxiv_2401_00748.ChoiceFunction.ofLinearOrder`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsLinear`,
  `Papers.arxiv_2401_00748.ChoiceFunction.ofPreorder`: linear choice functions and total-preorder
  choice functions.
* `Papers.arxiv_2401_00748.ChoiceFunction.seq`,
  `Papers.arxiv_2401_00748.ChoiceFunction.seqFin`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsQuotable`,
  `Papers.arxiv_2401_00748.ChoiceFunction.IsSequential`: sequential application `F * G`, its
  monoid structure, non-commutativity, preservation of the Plott property, multi-stage sequential
  composition, quotability, and responsive choice functions.
* `Papers.arxiv_2401_00748.ChoiceFunction.integrate`: fiber integration of choice functions along
  `π : Y → X`, lexicographic linear orders, projection and acceptable-set characterizations, and
  preservation of the Plott property.

## Source correspondence

* Section 2 of `arXiv:2401.00748v1` (`sequent-3.tex`, lines 28–141):
  - Section 2.1, Eq. `\eqref{Plo}` (`isPlott_iff_isPathIndependent`) and Eq. `\eqref{Bla}`
    (`BlairLe`, `AcceptableMenu` poset and lattice, desirability, linear and responsive choice
    functions).
  - Section 2.2, Eq. `\eqref{seq}` (`seq`, `Monoid`, Proposition 1 as `IsPlott.seq`, `seqFin`,
    `IsQuotable`, quota-1 linearity characterization `IsPlott.isLinear_of_isQuotable_one`,
    `IsSequential`, `responsive`).
  - Section 2.3, Eq. `\eqref{int}` (`integrate`), lexicographic linear example
    (`integrate_ofLinearOrder_eq`, `IsLinear.integrate`), Eq. `\eqref{pro}` (`image_integrate_eq`),
    Lemma 1 (`integrate_eq_self_iff`), and Proposition 2 (`IsPlott.integrate`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_00748

/-- A choice function on `X`, mapping every menu `A : Set X` to a chosen subset `C A ⊆ A`. -/
@[ext]
structure ChoiceFunction (X : Type*) where
  /-- Underlying selection map from menus to chosen subsets. -/
  choice : Set X → Set X
  /-- Every chosen subset is contained in the offered menu. -/
  subset_self : ∀ A : Set X, choice A ⊆ A

namespace ChoiceFunction

section Basic

variable {X Y Z : Type*}

/-- Coercion of a choice function to its underlying map `Set X → Set X`. -/
instance instCoeFun : CoeFun (ChoiceFunction X) (fun _ ↦ Set X → Set X) where
  coe := ChoiceFunction.choice

theorem coe_mk (f : Set X → Set X) (hf : ∀ A, f A ⊆ A) :
    ((⟨f, hf⟩ : ChoiceFunction X) : Set X → Set X) = f := by rfl

@[simp]
theorem mk_apply (f : Set X → Set X) (hf : ∀ A, f A ⊆ A) (A : Set X) :
    (⟨f, hf⟩ : ChoiceFunction X) A = f A := by rfl

/-- The subset selected from any menu `A` is contained in `A`. -/
@[simp]
theorem apply_subset (C : ChoiceFunction X) (A : Set X) : C A ⊆ A := C.subset_self A

theorem mem_of_mem_apply {C : ChoiceFunction X} {A : Set X} {x : X} (hx : x ∈ C A) : x ∈ A :=
  C.apply_subset A hx

/-- Any choice function selects the empty set from the empty menu. -/
@[simp, grind =]
theorem apply_empty (C : ChoiceFunction X) : C ∅ = ∅ :=
  Set.subset_empty_iff.mp (C.apply_subset ∅)

/-- The trivial choice function that selects the empty subset from every menu. -/
def empty : ChoiceFunction X where
  choice _ := ∅
  subset_self _ := Set.empty_subset _

theorem empty_def : (empty : ChoiceFunction X) = ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset _⟩ := by rfl
@[simp, grind =] theorem empty_apply (A : Set X) : (empty : ChoiceFunction X) A = ∅ := by rfl

/-- The identity choice function that selects every offered menu in full. -/
def idChoice : ChoiceFunction X where
  choice A := A
  subset_self _ := Set.Subset.rfl

theorem idChoice_def : (idChoice : ChoiceFunction X) = ⟨fun A ↦ A, fun _ ↦ Set.Subset.rfl⟩ := by rfl
@[simp, grind =] theorem idChoice_apply (A : Set X) : (idChoice : ChoiceFunction X) A = A := by rfl

/-- Consistency (independence of rejected alternatives): if `C A ⊆ B ⊆ A`, then `C B = C A`. -/
def IsConsistent (C : ChoiceFunction X) : Prop := ∀ ⦃A B : Set X⦄, C A ⊆ B → B ⊆ A → C B = C A

theorem isConsistent_def (C : ChoiceFunction X) :
    C.IsConsistent = ∀ ⦃A B : Set X⦄, C A ⊆ B → B ⊆ A → C B = C A := by rfl
@[simp, grind =] theorem isConsistent_iff (C : ChoiceFunction X) :
    C.IsConsistent ↔ ∀ ⦃A B : Set X⦄, C A ⊆ B → B ⊆ A → C B = C A := Iff.rfl

/-- Substitution (heredity): if `B ⊆ A`, every element of `B` chosen from `A` is chosen from `B`. -/
def IsSubstitutable (C : ChoiceFunction X) : Prop := ∀ ⦃A B : Set X⦄, B ⊆ A → C A ∩ B ⊆ C B

theorem isSubstitutable_def (C : ChoiceFunction X) :
    C.IsSubstitutable = ∀ ⦃A B : Set X⦄, B ⊆ A → C A ∩ B ⊆ C B := by rfl
@[simp, grind =] theorem isSubstitutable_iff (C : ChoiceFunction X) :
    C.IsSubstitutable ↔ ∀ ⦃A B : Set X⦄, B ⊆ A → C A ∩ B ⊆ C B := Iff.rfl

/-- A choice function is a Plott choice function if it is both consistent and substitutable. -/
def IsPlott (C : ChoiceFunction X) : Prop := C.IsConsistent ∧ C.IsSubstitutable

theorem isPlott_def (C : ChoiceFunction X) :
    C.IsPlott = (C.IsConsistent ∧ C.IsSubstitutable) := by rfl
@[simp, grind =] theorem isPlott_iff (C : ChoiceFunction X) :
    C.IsPlott ↔ C.IsConsistent ∧ C.IsSubstitutable := Iff.rfl

/-- Path independence: `C (A ∪ B) = C (C A ∪ B)` for all menus `A, B`. -/
def IsPathIndependent (C : ChoiceFunction X) : Prop := ∀ A B : Set X, C (A ∪ B) = C (C A ∪ B)

theorem isPathIndependent_def (C : ChoiceFunction X) :
    C.IsPathIndependent = ∀ A B : Set X, C (A ∪ B) = C (C A ∪ B) := by rfl
@[simp, grind =] theorem isPathIndependent_iff (C : ChoiceFunction X) :
    C.IsPathIndependent ↔ ∀ A B : Set X, C (A ∪ B) = C (C A ∪ B) := Iff.rfl

/-- Consistency makes `C` idempotent on every menu. -/
theorem IsConsistent.idem {C : ChoiceFunction X} (hC : C.IsConsistent) (A : Set X) :
    C (C A) = C A := hC Set.Subset.rfl (C.apply_subset A)

/-- Substitution is equivalent to monotonicity of the rejected set `A \ C A`. -/
theorem IsSubstitutable.diff_mono {C : ChoiceFunction X} (hC : C.IsSubstitutable)
    {A B : Set X} (hAB : A ⊆ B) : A \ C A ⊆ B \ C B :=
  fun _ hx ↦ ⟨hAB hx.1, fun hxB ↦ hx.2 (hC hAB ⟨hxB, hx.1⟩)⟩

/-- A choice function is Plott (consistent and substitutable) if and only if it is path
independent. -/
theorem isPlott_iff_isPathIndependent {C : ChoiceFunction X} :
    C.IsPlott ↔ C.IsPathIndependent := by
  constructor
  · rintro ⟨hCons, hSub⟩ A B
    refine (hCons ?_ (Set.union_subset_union_left B (C.apply_subset A))).symm
    intro x hx
    rcases C.apply_subset (A ∪ B) hx with hxA | hxB
    · exact Or.inl (hSub Set.subset_union_left ⟨hx, hxA⟩)
    · exact Or.inr hxB
  · intro hPI
    refine ⟨fun A B hCAB hBA ↦ ?_, fun A B hBA x hx ↦ ?_⟩
    · rw [← Set.union_eq_self_of_subset_left hCAB, ← hPI A B, Set.union_eq_self_of_subset_right hBA]
    · have hx' : x ∈ C (C B ∪ (A \ B)) := by
        rw [← hPI B (A \ B), Set.union_sdiff_cancel hBA]; exact hx.1
      rcases C.apply_subset (C B ∪ (A \ B)) hx' with hxCB | hxDiff
      · exact hxCB
      · exact False.elim (hxDiff.2 hx.2)

/-- Left path-independence identity for a Plott choice function. -/
theorem IsPlott.apply_union_left {C : ChoiceFunction X} (hC : C.IsPlott) (A B : Set X) :
    C (C A ∪ B) = C (A ∪ B) := (isPlott_iff_isPathIndependent.mp hC A B).symm

/-- Right path-independence identity for a Plott choice function. -/
theorem IsPlott.apply_union_right {C : ChoiceFunction X} (hC : C.IsPlott) (A B : Set X) :
    C (A ∪ C B) = C (A ∪ B) := by
  rw [Set.union_comm A (C B), hC.apply_union_left, Set.union_comm B A]

/-- Every Plott choice function is idempotent. -/
theorem IsPlott.idem {C : ChoiceFunction X} (hC : C.IsPlott) (A : Set X) : C (C A) = C A :=
  hC.1.idem A

/-- Cardinal monotonicity: larger menus yield chosen subsets of at least as large extended
cardinality `Set.encard` (agreeing with `Set.ncard` on finite ground types). -/
def IsCardinallyMonotone (C : ChoiceFunction X) : Prop :=
  ∀ ⦃A B : Set X⦄, A ⊆ B → (C A).encard ≤ (C B).encard

theorem isCardinallyMonotone_def (C : ChoiceFunction X) :
    C.IsCardinallyMonotone = ∀ ⦃A B : Set X⦄, A ⊆ B → (C A).encard ≤ (C B).encard := by rfl
@[simp, grind =] theorem isCardinallyMonotone_iff (C : ChoiceFunction X) :
    C.IsCardinallyMonotone ↔ ∀ ⦃A B : Set X⦄, A ⊆ B → (C A).encard ≤ (C B).encard := Iff.rfl

/-- On a finite ground type, cardinal monotonicity is equivalent to monotonicity of `Set.ncard`. -/
theorem isCardinallyMonotone_iff_ncard [Finite X] (C : ChoiceFunction X) :
    C.IsCardinallyMonotone ↔ ∀ ⦃A B : Set X⦄, A ⊆ B → (C A).ncard ≤ (C B).ncard := by
  simp only [isCardinallyMonotone_iff, ← (Set.toFinite _).cast_ncard_eq, Nat.cast_le]

/-- A menu `A` is acceptable for `C` if `C` selects all of `A` (`C A = A`). -/
def IsAcceptable (C : ChoiceFunction X) (A : Set X) : Prop := C A = A

theorem isAcceptable_def (C : ChoiceFunction X) (A : Set X) : C.IsAcceptable A = (C A = A) := by rfl
@[simp, grind =] theorem isAcceptable_iff (C : ChoiceFunction X) (A : Set X) :
    C.IsAcceptable A ↔ C A = A := Iff.rfl

/-- The empty menu is acceptable for every choice function. -/
theorem isAcceptable_empty (C : ChoiceFunction X) : C.IsAcceptable ∅ := C.apply_empty

/-- For a consistent choice function, `C A` is always acceptable. -/
theorem IsConsistent.isAcceptable_apply {C : ChoiceFunction X} (hC : C.IsConsistent) (A : Set X) :
    C.IsAcceptable (C A) := hC.idem A

/-- For a Plott choice function, `C A` is always acceptable. -/
theorem IsPlott.isAcceptable_apply {C : ChoiceFunction X} (hC : C.IsPlott) (A : Set X) :
    C.IsAcceptable (C A) := hC.idem A

/-- Non-empty-valuedness: every nonempty menu has a nonempty chosen subset. -/
def IsNonemptyValued (C : ChoiceFunction X) : Prop := ∀ ⦃A : Set X⦄, A.Nonempty → (C A).Nonempty

theorem isNonemptyValued_def (C : ChoiceFunction X) :
    C.IsNonemptyValued = ∀ ⦃A : Set X⦄, A.Nonempty → (C A).Nonempty := by rfl
@[simp, grind =] theorem isNonemptyValued_iff (C : ChoiceFunction X) :
    C.IsNonemptyValued ↔ ∀ ⦃A : Set X⦄, A.Nonempty → (C A).Nonempty := Iff.rfl

/-- A consistent choice function is non-empty-valued if and only if every singleton menu is
acceptable. -/
theorem IsConsistent.isNonemptyValued_iff_forall_singleton_acceptable {C : ChoiceFunction X}
    (hC : C.IsConsistent) : C.IsNonemptyValued ↔ ∀ x : X, C.IsAcceptable {x} := by
  constructor
  · intro hne x
    rcases hne (Set.singleton_nonempty x) with ⟨y, hy⟩
    have hyx : y = x := C.apply_subset {x} hy
    subst hyx
    exact Set.Subset.antisymm (C.apply_subset {y}) (Set.singleton_subset_iff.mpr hy)
  · intro hsing A ⟨x, hx⟩
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hCx : C {x} = ∅ := by
      rw [hC (hEmpty ▸ Set.empty_subset _) (Set.singleton_subset_iff.mpr hx), hEmpty]
    rw [hsing x] at hCx
    exact Set.singleton_ne_empty x hCx

/-- The Blair revealed-preference preorder: `A ≼_C B` holds when `C (A ∪ B) ⊆ B`. -/
def BlairLe (C : ChoiceFunction X) (A B : Set X) : Prop := C (A ∪ B) ⊆ B

theorem blairLe_def (C : ChoiceFunction X) (A B : Set X) : C.BlairLe A B = (C (A ∪ B) ⊆ B) := by rfl
@[simp, grind =] theorem blairLe_iff (C : ChoiceFunction X) (A B : Set X) :
    C.BlairLe A B ↔ C (A ∪ B) ⊆ B := Iff.rfl

/-- Mutual dominance in the Blair relation. -/
def BlairEquiv (C : ChoiceFunction X) (A B : Set X) : Prop := C.BlairLe A B ∧ C.BlairLe B A

theorem blairEquiv_def (C : ChoiceFunction X) (A B : Set X) :
    C.BlairEquiv A B = (C.BlairLe A B ∧ C.BlairLe B A) := by rfl
@[simp, grind =] theorem blairEquiv_iff (C : ChoiceFunction X) (A B : Set X) :
    C.BlairEquiv A B ↔ C.BlairLe A B ∧ C.BlairLe B A := Iff.rfl

/-- Strict dominance in the Blair relation. -/
def BlairLt (C : ChoiceFunction X) (A B : Set X) : Prop := C.BlairLe A B ∧ ¬ C.BlairLe B A

theorem blairLt_def (C : ChoiceFunction X) (A B : Set X) :
    C.BlairLt A B = (C.BlairLe A B ∧ ¬ C.BlairLe B A) := by rfl
@[simp, grind =] theorem blairLt_iff (C : ChoiceFunction X) (A B : Set X) :
    C.BlairLt A B ↔ C.BlairLe A B ∧ ¬ C.BlairLe B A := Iff.rfl

/-- The Blair relation is reflexive for every choice function. -/
theorem blairLe_refl (C : ChoiceFunction X) (A : Set X) : C.BlairLe A A := by simp [BlairLe]

/-- The empty menu is below every menu in the Blair relation. -/
theorem empty_blairLe (C : ChoiceFunction X) (A : Set X) : C.BlairLe ∅ A := by simp [BlairLe]

/-- Under consistency, `C.BlairLe A B` implies `C (A ∪ B) = C B`. -/
theorem IsConsistent.apply_union_eq_of_blairLe {C : ChoiceFunction X} (hC : C.IsConsistent)
    {A B : Set X} (hAB : C.BlairLe A B) : C (A ∪ B) = C B :=
  (hC hAB Set.subset_union_right).symm

/-- For a Plott choice function, the Blair relation is transitive. -/
theorem IsPlott.blairLe_trans {C : ChoiceFunction X} (hC : C.IsPlott) {A B D : Set X}
    (hAB : C.BlairLe A B) (hBD : C.BlairLe B D) : C.BlairLe A D := by
  have hTriple : C (A ∪ B ∪ D) = C (B ∪ D) := by
    rw [← hC.apply_union_left (A ∪ B) D]
    exact hC.1 (subset_trans hBD Set.subset_union_right) (Set.union_subset_union_left D hAB)
  have hSubAD : C (A ∪ B ∪ D) ⊆ A ∪ D :=
    hTriple ▸ subset_trans hBD Set.subset_union_right
  have hAD_sub : A ∪ D ⊆ A ∪ B ∪ D := fun x hx ↦
    hx.elim (fun hxA ↦ Or.inl (Or.inl hxA)) Or.inr
  rw [BlairLe, hC.1 hSubAD hAD_sub, hTriple]; exact hBD

/-- For a Plott choice function, two menus are Blair-equivalent if and only if they yield the same
chosen subset. -/
theorem IsPlott.blairEquiv_iff_apply_eq {C : ChoiceFunction X} (hC : C.IsPlott) {A B : Set X} :
    C.BlairEquiv A B ↔ C A = C B := by
  constructor
  · rintro ⟨hAB, hBA⟩
    rw [← hC.1.apply_union_eq_of_blairLe hBA, Set.union_comm, hC.1.apply_union_eq_of_blairLe hAB]
  · intro hEq
    refine ⟨?_, ?_⟩
    · rw [BlairLe, ← hC.apply_union_left, hEq, hC.apply_union_left, Set.union_self]
      exact C.apply_subset B
    · rw [BlairLe, ← hC.apply_union_left, ← hEq, hC.apply_union_left, Set.union_self]
      exact C.apply_subset A

/-- Every menu `A` is Blair-equivalent to its chosen subset `C A` under a Plott choice function. -/
theorem IsPlott.blairEquiv_apply_self {C : ChoiceFunction X} (hC : C.IsPlott) (A : Set X) :
    C.BlairEquiv A (C A) := hC.blairEquiv_iff_apply_eq.mpr (hC.idem A).symm

/-- `C A` is the inclusion-least menu in the Blair-equivalence class of `A`. -/
theorem IsPlott.apply_subset_of_blairEquiv {C : ChoiceFunction X} (hC : C.IsPlott) {A B : Set X}
    (hEqv : C.BlairEquiv A B) : C A ⊆ B := by
  rw [hC.blairEquiv_iff_apply_eq.mp hEqv]; exact C.apply_subset B

/-- Antisymmetry of the Blair relation on acceptable menus of a Plott choice function. -/
theorem IsPlott.eq_of_blairLe_of_isAcceptable {C : ChoiceFunction X} (hC : C.IsPlott)
    {A B : Set X} (hA : C.IsAcceptable A) (hB : C.IsAcceptable B)
    (hAB : C.BlairLe A B) (hBA : C.BlairLe B A) : A = B := by
  rw [← hA, ← hB]; exact hC.blairEquiv_iff_apply_eq.mp ⟨hAB, hBA⟩

/-- For a Plott choice function, `BlairLe` is closed under binary union in its left argument. -/
theorem IsPlott.union_blairLe {C : ChoiceFunction X} (hC : C.IsPlott) {D₁ D₂ A : Set X}
    (h₁ : C.BlairLe D₁ A) (h₂ : C.BlairLe D₂ A) : C.BlairLe (D₁ ∪ D₂) A := by
  rw [BlairLe, Set.union_assoc, ← hC.apply_union_right, hC.1.apply_union_eq_of_blairLe h₂,
    hC.apply_union_right]
  exact h₁

/-- The subtype-like carrier of acceptable menus (`C A = A`) of a choice function `C`. -/
@[ext]
structure AcceptableMenu (C : ChoiceFunction X) where
  /-- Underlying acceptable subset of `X`. -/
  menu : Set X
  /-- Proof that `C` fixes `menu`. -/
  isAcceptable : C.IsAcceptable menu

namespace AcceptableMenu

/-- Order on acceptable menus induced by the Blair revealed-preference relation. -/
instance instLE (C : ChoiceFunction X) : LE (AcceptableMenu C) where
  le A B := C.BlairLe A.menu B.menu

@[simp, grind =]
theorem le_iff {C : ChoiceFunction X} (A B : AcceptableMenu C) :
    A ≤ B ↔ C.BlairLe A.menu B.menu := Iff.rfl

/-- Partial order on acceptable menus of a Plott choice function. -/
instance instPartialOrder (C : ChoiceFunction X) [hC : Fact C.IsPlott] :
    PartialOrder (AcceptableMenu C) where
  le_refl A := C.blairLe_refl A.menu
  le_trans _ _ _ hAB hBD := hC.out.blairLe_trans hAB hBD
  le_antisymm A B hAB hBA :=
    AcceptableMenu.ext (hC.out.eq_of_blairLe_of_isAcceptable A.isAcceptable B.isAcceptable hAB hBA)

/-- The empty menu as the bottom acceptable menu. -/
instance instOrderBot (C : ChoiceFunction X) : OrderBot (AcceptableMenu C) where
  bot := ⟨∅, C.isAcceptable_empty⟩
  bot_le A := C.empty_blairLe A.menu

@[simp, grind =]
theorem bot_menu (C : ChoiceFunction X) : (⊥ : AcceptableMenu C).menu = ∅ := by rfl

/-- Join-semilattice structure on acceptable menus of a Plott choice function, with join
`(A ⊔ B).menu = C (A.menu ∪ B.menu)`. -/
instance instSemilatticeSup (C : ChoiceFunction X) [hC : Fact C.IsPlott] :
    SemilatticeSup (AcceptableMenu C) where
  sup A B := ⟨C (A.menu ∪ B.menu), hC.out.isAcceptable_apply (A.menu ∪ B.menu)⟩
  le_sup_left A B := by
    change C (A.menu ∪ C (A.menu ∪ B.menu)) ⊆ C (A.menu ∪ B.menu)
    rw [hC.out.apply_union_right, ← Set.union_assoc, Set.union_self]
  le_sup_right A B := by
    change C (B.menu ∪ C (A.menu ∪ B.menu)) ⊆ C (A.menu ∪ B.menu)
    rw [hC.out.apply_union_right, Set.union_comm B.menu, Set.union_assoc, Set.union_self]
  sup_le A B D hAD hBD := by
    change C (C (A.menu ∪ B.menu) ∪ D.menu) ⊆ D.menu
    rw [hC.out.apply_union_left]; exact hC.out.union_blairLe hAD hBD

@[simp, grind =]
theorem sup_menu {C : ChoiceFunction X} [Fact C.IsPlott] (A B : AcceptableMenu C) :
    (A ⊔ B).menu = C (A.menu ∪ B.menu) := by rfl

private theorem blairLe_sUnion_of_finite {C : ChoiceFunction X} (hC : C.IsPlott)
    {S : Set (Set X)} (hFin : S.Finite) {A : Set X} (hSA : ∀ D ∈ S, C.BlairLe D A) :
    C.BlairLe (⋃₀ S) A := by
  refine Set.Finite.induction_on S hFin (fun _ ↦ by simp) (fun {D T} _ _ hIH hIns ↦ ?_) hSA
  rw [Set.sUnion_insert]
  exact hC.union_blairLe (hIns D (Set.mem_insert D T))
    (hIH (fun E hE ↦ hIns E (Set.mem_insert_of_mem D hE)))

/-- Lattice structure on acceptable menus of a Plott choice function on a finite ground type `X`. -/
noncomputable instance instLattice (C : ChoiceFunction X) [hC : Fact C.IsPlott] [Finite X] :
    Lattice (AcceptableMenu C) where
  sup := (instSemilatticeSup C).sup
  le_sup_left := (instSemilatticeSup C).le_sup_left
  le_sup_right := (instSemilatticeSup C).le_sup_right
  sup_le := (instSemilatticeSup C).sup_le
  inf A B :=
    ⟨C (⋃₀ {D : Set X | C.IsAcceptable D ∧ C.BlairLe D A.menu ∧ C.BlairLe D B.menu}),
      hC.out.isAcceptable_apply _⟩
  inf_le_left A B := by
    let S : Set (Set X) := {D : Set X | C.IsAcceptable D ∧ C.BlairLe D A.menu ∧ C.BlairLe D B.menu}
    change C (C (⋃₀ S) ∪ A.menu) ⊆ A.menu
    rw [hC.out.apply_union_left]
    exact blairLe_sUnion_of_finite hC.out (Set.toFinite S) (fun _ hD ↦ hD.2.1)
  inf_le_right A B := by
    let S : Set (Set X) := {D : Set X | C.IsAcceptable D ∧ C.BlairLe D A.menu ∧ C.BlairLe D B.menu}
    change C (C (⋃₀ S) ∪ B.menu) ⊆ B.menu
    rw [hC.out.apply_union_left]
    exact blairLe_sUnion_of_finite hC.out (Set.toFinite S) (fun _ hD ↦ hD.2.2)
  le_inf D A B hDA hDB := by
    let S : Set (Set X) := {E : Set X | C.IsAcceptable E ∧ C.BlairLe E A.menu ∧ C.BlairLe E B.menu}
    change C (D.menu ∪ C (⋃₀ S)) ⊆ C (⋃₀ S)
    rw [hC.out.apply_union_right]
    have hMem : D.menu ∈ S := ⟨D.isAcceptable, hDA, hDB⟩
    rw [Set.union_eq_self_of_subset_left (Set.subset_sUnion_of_mem hMem)]

@[simp, grind =]
theorem inf_menu {C : ChoiceFunction X} [Fact C.IsPlott] [Finite X] (A B : AcceptableMenu C) :
    (A ⊓ B).menu =
      C (⋃₀ {D : Set X | C.IsAcceptable D ∧ C.BlairLe D A.menu ∧ C.BlairLe D B.menu}) := by rfl

end AcceptableMenu

/-- An element `x` is desirable given menu `A` if `x` is chosen from `A ∪ {x}`. -/
def IsDesirable (C : ChoiceFunction X) (A : Set X) (x : X) : Prop := x ∈ C (A ∪ {x})

theorem isDesirable_def (C : ChoiceFunction X) (A : Set X) (x : X) :
    C.IsDesirable A x = (x ∈ C (A ∪ {x})) := by rfl

@[simp, grind =]
theorem isDesirable_iff (C : ChoiceFunction X) (A : Set X) (x : X) :
    C.IsDesirable A x ↔ x ∈ C (A ∪ {x}) := Iff.rfl

theorem isDesirable_iff_mem_insert (C : ChoiceFunction X) (A : Set X) (x : X) :
    C.IsDesirable A x ↔ x ∈ C (insert x A) := by rw [IsDesirable, Set.union_singleton]

/-- Strict Blair improvement upon adding `x` characterizes desirability of `x ∉ A`. -/
theorem blairLt_union_singleton_iff {C : ChoiceFunction X} {A : Set X} {x : X} :
    C.BlairLt A (A ∪ {x}) ↔ x ∉ A ∧ C.IsDesirable A x := by
  have hLe : C.BlairLe A (A ∪ {x}) := by
    rw [BlairLe, ← Set.union_assoc, Set.union_self]; exact C.apply_subset (A ∪ {x})
  have hEqUnion : (A ∪ {x}) ∪ A = A ∪ {x} := by
    rw [Set.union_comm (A ∪ {x}) A, ← Set.union_assoc, Set.union_self]
  constructor
  · rintro ⟨_, hNotLe⟩
    rw [BlairLe, hEqUnion] at hNotLe
    rcases Set.not_subset.mp hNotLe with ⟨y, hyC, hyNotA⟩
    rcases C.apply_subset (A ∪ {x}) hyC with hyA | hyx
    · exact False.elim (hyNotA hyA)
    · rw [Set.mem_singleton_iff] at hyx; subst hyx; exact ⟨hyNotA, hyC⟩
  · rintro ⟨hxNotA, hxDes⟩
    refine ⟨hLe, fun hBack ↦ hxNotA ?_⟩
    rw [BlairLe, hEqUnion] at hBack; exact hBack hxDes

/-- For `x ∉ A`, `x` is desirable given `A` if and only if `A ∪ {x}` strictly dominates `A` in the
Blair relation. -/
theorem isDesirable_iff_blairLt_union_singleton {C : ChoiceFunction X} {A : Set X} {x : X}
    (hx : x ∉ A) : C.IsDesirable A x ↔ C.BlairLt A (A ∪ {x}) := by
  rw [blairLt_union_singleton_iff]; exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩

/-- Transport a choice function across an equivalence `e : X ≃ Y`. -/
def mapEquiv (e : X ≃ Y) (C : ChoiceFunction X) : ChoiceFunction Y where
  choice B := e '' C (e.symm '' B)
  subset_self B := by
    rintro _ ⟨x, hx, rfl⟩
    rcases C.apply_subset (e.symm '' B) hx with ⟨y', hy', hEq⟩
    rw [← hEq, e.apply_symm_apply]; exact hy'

theorem mapEquiv_def (e : X ≃ Y) (C : ChoiceFunction X) :
    (C.mapEquiv e : Set Y → Set Y) = fun B ↦ e '' C (e.symm '' B) := by rfl

@[simp, grind =]
theorem mapEquiv_apply (e : X ≃ Y) (C : ChoiceFunction X) (B : Set Y) :
    C.mapEquiv e B = e '' C (e.symm '' B) := by rfl

/-- Membership in a choice function transported along an equivalence. -/
@[grind =]
theorem mem_mapEquiv_iff {e : X ≃ Y} {C : ChoiceFunction X} {B : Set Y} {y : Y} :
    y ∈ C.mapEquiv e B ↔ e.symm y ∈ C (e.symm '' B) := by simp [mapEquiv_apply]

@[simp]
theorem mapEquiv_refl (C : ChoiceFunction X) : C.mapEquiv (Equiv.refl X) = C := by ext B x; simp

theorem mapEquiv_trans (e₁ : X ≃ Y) (e₂ : Y ≃ Z) (C : ChoiceFunction X) :
    (C.mapEquiv e₁).mapEquiv e₂ = C.mapEquiv (e₁.trans e₂) := by ext B z; simp [Set.image_image]

@[simp]
theorem mapEquiv_symm_mapEquiv (e : X ≃ Y) (C : ChoiceFunction X) :
    (C.mapEquiv e).mapEquiv e.symm = C := by
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_refl]

@[simp]
theorem mapEquiv_mapEquiv_symm (e : X ≃ Y) (C : ChoiceFunction Y) :
    (C.mapEquiv e.symm).mapEquiv e = C := by
  rw [mapEquiv_trans, Equiv.symm_trans_self, mapEquiv_refl]

/-- Equivalence transport preserves consistency. -/
theorem IsConsistent.mapEquiv {C : ChoiceFunction X} (hC : C.IsConsistent) (e : X ≃ Y) :
    (C.mapEquiv e).IsConsistent := by
  intro A B hCAB hBA
  have h1 : C (e.symm '' A) ⊆ e.symm '' B := fun x hx ↦
    ⟨e x, hCAB ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  simp [mapEquiv_apply, hC h1 (Set.image_mono hBA)]

/-- Equivalence transport preserves substitution. -/
theorem IsSubstitutable.mapEquiv {C : ChoiceFunction X} (hC : C.IsSubstitutable) (e : X ≃ Y) :
    (C.mapEquiv e).IsSubstitutable := by
  intro A B hBA y hy
  rw [mem_mapEquiv_iff]
  exact hC (Set.image_mono hBA) ⟨mem_mapEquiv_iff.mp hy.1, ⟨y, hy.2, rfl⟩⟩

/-- Equivalence transport preserves the Plott property. -/
theorem IsPlott.mapEquiv {C : ChoiceFunction X} (hC : C.IsPlott) (e : X ≃ Y) :
    (C.mapEquiv e).IsPlott := ⟨hC.1.mapEquiv e, hC.2.mapEquiv e⟩

/-- Equivalence transport preserves non-empty-valuedness. -/
theorem IsNonemptyValued.mapEquiv {C : ChoiceFunction X} (hC : C.IsNonemptyValued) (e : X ≃ Y) :
    (C.mapEquiv e).IsNonemptyValued := fun _ hB ↦ (hC (hB.image e.symm)).image e

/-- Equivalence transport preserves cardinal monotonicity. -/
theorem IsCardinallyMonotone.mapEquiv {C : ChoiceFunction X} (hC : C.IsCardinallyMonotone)
    (e : X ≃ Y) : (C.mapEquiv e).IsCardinallyMonotone := by
  intro A B hAB
  simp only [mapEquiv_apply, e.injective.encard_image]
  exact hC (Set.image_mono hAB)

/-- Acceptability under `mapEquiv` reduces to acceptability of the preimage menu. -/
theorem isAcceptable_mapEquiv_iff {C : ChoiceFunction X} {e : X ≃ Y} {B : Set Y} :
    (C.mapEquiv e).IsAcceptable B ↔ C.IsAcceptable (e.symm '' B) := by
  constructor
  · intro h
    refine Set.Subset.antisymm (C.apply_subset _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact mem_mapEquiv_iff.mp (h.symm ▸ hy)
  · intro h
    ext y
    rw [mem_mapEquiv_iff, h]
    exact ⟨fun ⟨y', hy', hEq⟩ ↦ e.symm.injective hEq ▸ hy', fun hy ↦ ⟨y, hy, rfl⟩⟩

/-- Desirability under `mapEquiv` reduces to desirability in the preimage menu. -/
theorem isDesirable_mapEquiv_iff {C : ChoiceFunction X} {e : X ≃ Y} {B : Set Y} {y : Y} :
    (C.mapEquiv e).IsDesirable B y ↔ C.IsDesirable (e.symm '' B) (e.symm y) := by simp [IsDesirable]

/-- Equivalence transport preserves and reflects the Blair preorder via preimage menus. -/
theorem blairLe_mapEquiv_iff {C : ChoiceFunction X} {e : X ≃ Y} {A B : Set Y} :
    (C.mapEquiv e).BlairLe A B ↔ C.BlairLe (e.symm '' A) (e.symm '' B) := by
  constructor
  · intro h x hx
    rw [← Set.image_union] at hx
    exact ⟨e x, h ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  · intro h y hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Set.image_union] at hx
    rcases h hx with ⟨y', hy', hEq⟩
    rw [← hEq, e.apply_symm_apply]; exact hy'

/-- Choice function selecting all greatest elements of a menu with respect to a preorder `p`. -/
def ofPreorder (p : Preorder X) : ChoiceFunction X where
  choice A := {a ∈ A | ∀ b ∈ A, @LE.le X p.toLE b a}
  subset_self _ _ h := h.1

theorem ofPreorder_def (p : Preorder X) :
    (ofPreorder p : Set X → Set X) = fun A ↦ {a ∈ A | ∀ b ∈ A, @LE.le X p.toLE b a} := by rfl

@[simp, grind =]
theorem mem_ofPreorder_iff (p : Preorder X) (A : Set X) (a : X) :
    a ∈ ofPreorder p A ↔ a ∈ A ∧ ∀ b ∈ A, @LE.le X p.toLE b a := Iff.rfl

private theorem exists_top_of_finite_total (p : Preorder X) (htot : Std.Total p.le)
    {A : Set X} (hFin : A.Finite) (hA : A.Nonempty) :
    ∃ a ∈ A, ∀ b ∈ A, @LE.le X p.toLE b a := by
  refine Set.Finite.induction_on A hFin (fun h ↦ False.elim (Set.not_nonempty_empty h))
    (fun {x S} _ _ hIH _ ↦ ?_) hA
  by_cases hS : S.Nonempty
  · rcases hIH hS with ⟨a, haS, haTop⟩
    rcases htot.total x a with hxa | hax
    · refine ⟨a, Set.mem_insert_of_mem x haS, fun b hb ↦ ?_⟩
      rcases Set.eq_or_mem_of_mem_insert hb with rfl | hbS
      · exact hxa
      · exact haTop b hbS
    · refine ⟨x, Set.mem_insert x S, fun b hb ↦ ?_⟩
      rcases Set.eq_or_mem_of_mem_insert hb with rfl | hbS
      · exact p.le_refl _
      · exact p.le_trans b a x (haTop b hbS) hax
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    subst hS
    refine ⟨x, Set.mem_insert x ∅, fun b hb ↦ ?_⟩
    rcases Set.eq_or_mem_of_mem_insert hb with rfl | hbEmpty
    · exact p.le_refl _
    · exact False.elim hbEmpty

/-- On a finite ground type, maximizing a total preorder yields a non-empty-valued choice
function. -/
theorem isNonemptyValued_ofPreorder [Finite X] (p : Preorder X) (htot : Std.Total p.le) :
    (ofPreorder p).IsNonemptyValued := by
  intro A hA
  rcases exists_top_of_finite_total p htot (Set.toFinite A) hA with ⟨a, haA, haTop⟩
  exact ⟨a, haA, haTop⟩

/-- Maximizing any preorder satisfies substitution on arbitrary ground types. -/
theorem isSubstitutable_ofPreorder (p : Preorder X) : (ofPreorder p).IsSubstitutable :=
  fun _ _ hBA _ ⟨hxC, hxB⟩ ↦ ⟨hxB, fun b hb ↦ hxC.2 b (hBA hb)⟩

/-- On a finite ground type, maximizing a total preorder yields a Plott choice function. -/
theorem isPlott_ofPreorder [Finite X] (p : Preorder X) (htot : Std.Total p.le) :
    (ofPreorder p).IsPlott := by
  refine ⟨fun A B hCAB hBA ↦ ?_, isSubstitutable_ofPreorder p⟩
  ext x
  constructor
  · intro hxB
    by_cases hA : A.Nonempty
    · rcases exists_top_of_finite_total p htot (Set.toFinite A) hA with ⟨a, haA, haTop⟩
      have hax : @LE.le X p.toLE a x := hxB.2 a (hCAB ⟨haA, haTop⟩)
      exact ⟨hBA hxB.1, fun b hbA ↦ p.le_trans b a x (haTop b hbA) hax⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      subst hA
      have hB0 : B = ∅ := Set.subset_empty_iff.mp hBA
      exact False.elim (by simp [hB0] at hxB)
  · exact fun hxA ↦ ⟨hCAB hxA, fun b hbB ↦ hxA.2 b (hBA hbB)⟩

/-- Linear choice function selecting the greatest element (if any) of a menu with respect to a
linear order `l`. -/
def ofLinearOrder (l : LinearOrder X) : ChoiceFunction X := ofPreorder l.toPreorder

theorem ofLinearOrder_def (l : LinearOrder X) : ofLinearOrder l = ofPreorder l.toPreorder := by rfl

@[simp, grind =]
theorem mem_ofLinearOrder_iff (l : LinearOrder X) (A : Set X) (a : X) :
    a ∈ ofLinearOrder l A ↔ a ∈ A ∧ ∀ b ∈ A, @LE.le X l.toLE b a := Iff.rfl

/-- Every chosen subset of a linear choice function has at most one element. -/
theorem subsingleton_ofLinearOrder (l : LinearOrder X) (A : Set X) :
    (ofLinearOrder l A).Subsingleton :=
  fun x hx y hy ↦ l.le_antisymm x y (hy.2 x hx.1) (hx.2 y hy.1)

/-- On a finite ground type, every linear choice function is non-empty-valued. -/
theorem isNonemptyValued_ofLinearOrder [Finite X] (l : LinearOrder X) :
    (ofLinearOrder l).IsNonemptyValued := isNonemptyValued_ofPreorder l.toPreorder ⟨l.le_total⟩

/-- On a finite ground type, every linear choice function is a Plott choice function. -/
theorem isPlott_ofLinearOrder [Finite X] (l : LinearOrder X) : (ofLinearOrder l).IsPlott :=
  isPlott_ofPreorder l.toPreorder ⟨l.le_total⟩

/-- On a finite ground type, a linear choice function selects a singleton from every nonempty
menu. -/
theorem ncard_ofLinearOrder_of_nonempty [Finite X] (l : LinearOrder X) {A : Set X}
    (hA : A.Nonempty) : (ofLinearOrder l A).ncard = 1 := by
  rcases isNonemptyValued_ofLinearOrder l hA with ⟨x, hx⟩
  rw [Set.Subset.antisymm (fun y hy ↦ (subsingleton_ofLinearOrder l A hy hx) ▸ Set.mem_singleton x)
    (Set.singleton_subset_iff.mpr hx), Set.ncard_singleton]

/-- A menu is acceptable for `ofLinearOrder l` if and only if it is a subsingleton. -/
theorem isAcceptable_ofLinearOrder_iff (l : LinearOrder X) (A : Set X) :
    (ofLinearOrder l).IsAcceptable A ↔ A.Subsingleton := by
  refine ⟨fun h ↦ h ▸ subsingleton_ofLinearOrder l A, fun hSub ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (ofLinearOrder l).isAcceptable_empty
  · have hA : A = {x} := Set.Subset.antisymm
      (fun y hy ↦ hSub hy hx ▸ Set.mem_singleton x) (Set.singleton_subset_iff.mpr hx)
    subst hA; ext y
    refine ⟨And.left, fun hy ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    exact ⟨Set.mem_singleton y, fun b hb ↦ Set.mem_singleton_iff.mp hb ▸ l.le_refl y⟩

/-- On a finite ground type, every linear choice function is cardinally monotone. -/
theorem isCardinallyMonotone_ofLinearOrder [Finite X] (l : LinearOrder X) :
    (ofLinearOrder l).IsCardinallyMonotone := by
  rw [isCardinallyMonotone_iff_ncard]; intro A B hAB
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rw [ncard_ofLinearOrder_of_nonempty l hA, ncard_ofLinearOrder_of_nonempty l (hA.mono hAB)]

/-- A choice function is linear if it arises from maximizing some linear order on `X`. -/
def IsLinear (C : ChoiceFunction X) : Prop := ∃ l : LinearOrder X, C = ofLinearOrder l

theorem isLinear_def (C : ChoiceFunction X) :
    C.IsLinear = ∃ l : LinearOrder X, C = ofLinearOrder l := by rfl

@[simp, grind =]
theorem isLinear_iff (C : ChoiceFunction X) :
    C.IsLinear ↔ ∃ l : LinearOrder X, C = ofLinearOrder l := Iff.rfl

/-- Every linear choice function selects subsingleton subsets. -/
theorem IsLinear.subsingleton_apply {C : ChoiceFunction X} (hC : C.IsLinear) (A : Set X) :
    (C A).Subsingleton := by rcases hC with ⟨l, rfl⟩; exact subsingleton_ofLinearOrder l A

/-- On a finite ground type, every linear choice function is Plott. -/
theorem IsLinear.isPlott [Finite X] {C : ChoiceFunction X} (hC : C.IsLinear) : C.IsPlott := by
  rcases hC with ⟨l, rfl⟩; exact isPlott_ofLinearOrder l

/-- On a finite ground type, every linear choice function is non-empty-valued. -/
theorem IsLinear.isNonemptyValued [Finite X] {C : ChoiceFunction X} (hC : C.IsLinear) :
    C.IsNonemptyValued := by rcases hC with ⟨l, rfl⟩; exact isNonemptyValued_ofLinearOrder l

/-- On a finite ground type, every linear choice function is cardinally monotone. -/
theorem IsLinear.isCardinallyMonotone [Finite X] {C : ChoiceFunction X} (hC : C.IsLinear) :
    C.IsCardinallyMonotone := by rcases hC with ⟨l, rfl⟩; exact isCardinallyMonotone_ofLinearOrder l

/-- Acceptable menus of a linear choice function are precisely the subsingletons. -/
theorem IsLinear.isAcceptable_iff_subsingleton {C : ChoiceFunction X} (hC : C.IsLinear)
    (A : Set X) : C.IsAcceptable A ↔ A.Subsingleton := by
  rcases hC with ⟨l, rfl⟩; exact isAcceptable_ofLinearOrder_iff l A

/-- Transporting a linear choice function along an equivalence yields a linear choice function. -/
theorem IsLinear.mapEquiv {C : ChoiceFunction X} (hC : C.IsLinear) (e : X ≃ Y) :
    (C.mapEquiv e).IsLinear := by
  classical
  rcases hC with ⟨l, rfl⟩
  let lY : LinearOrder Y :=
    { le := fun y₁ y₂ ↦ @LE.le X l.toLE (e.symm y₁) (e.symm y₂)
      lt := fun y₁ y₂ ↦ @LT.lt X l.toLT (e.symm y₁) (e.symm y₂)
      le_refl := fun y ↦ l.le_refl (e.symm y)
      le_trans := fun _ _ _ h₁₂ h₂₃ ↦ l.le_trans _ _ _ h₁₂ h₂₃
      lt_iff_le_not_ge := fun y₁ y₂ ↦ l.lt_iff_le_not_ge (e.symm y₁) (e.symm y₂)
      le_antisymm := fun _ _ h₁₂ h₂₁ ↦ e.symm.injective (l.le_antisymm _ _ h₁₂ h₂₁)
      le_total := fun y₁ y₂ ↦ l.le_total (e.symm y₁) (e.symm y₂)
      toDecidableLE := Classical.decRel _, toDecidableEq := Classical.decEq Y
      toDecidableLT := Classical.decRel _ }
  refine ⟨lY, ?_⟩
  ext B y; simp only [mem_mapEquiv_iff, mem_ofLinearOrder_iff]
  constructor
  · rintro ⟨⟨y', hy', hEq⟩, hTop⟩
    have hy'y : y' = y := e.symm.injective hEq
    subst hy'y; exact ⟨hy', fun b hb ↦ hTop (e.symm b) ⟨b, hb, rfl⟩⟩
  · rintro ⟨hy, hTop⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro x ⟨b, hb, rfl⟩; exact hTop b hb

end Basic

section Sequential

variable {X Y : Type*}

/-- Sequential application of two choice functions: `(F.seq G) A = F A ∪ G (A \ F A)`. -/
def seq (F G : ChoiceFunction X) : ChoiceFunction X where
  choice A := F A ∪ G (A \ F A)
  subset_self A :=
    Set.union_subset (F.apply_subset A) (subset_trans (G.apply_subset _) Set.sdiff_subset)

theorem seq_def (F G : ChoiceFunction X) :
    (F.seq G : Set X → Set X) = fun A ↦ F A ∪ G (A \ F A) := by rfl

@[simp, grind =] theorem seq_apply (F G : ChoiceFunction X) (A : Set X) :
    F.seq G A = F A ∪ G (A \ F A) := by rfl

/-- Multiplication of choice functions by sequential application `F * G = F.seq G`. -/
instance instMul : Mul (ChoiceFunction X) where mul := seq

theorem mul_def (F G : ChoiceFunction X) : F * G = F.seq G := by rfl
@[simp, grind =] theorem mul_apply (F G : ChoiceFunction X) (A : Set X) :
    (F * G) A = F A ∪ G (A \ F A) := by rfl

/-- Identity choice-function element `1 = empty` for sequential multiplication. -/
instance instOne : One (ChoiceFunction X) where one := empty

theorem one_def : (1 : ChoiceFunction X) = empty := by rfl
@[simp, grind =] theorem one_apply (A : Set X) : (1 : ChoiceFunction X) A = ∅ := by rfl
@[simp] theorem seq_empty (F : ChoiceFunction X) : F.seq empty = F := by ext A x; simp
@[simp] theorem empty_seq (F : ChoiceFunction X) : empty.seq F = F := by ext A x; simp

/-- Sequential composition of choice functions is associative. -/
theorem seq_assoc (F G H : ChoiceFunction X) : (F.seq G).seq H = F.seq (G.seq H) := by
  ext A x; simp [Set.sdiff_sdiff, Set.union_assoc]

/-- Choice functions on `X` form a monoid under sequential composition `F * G = F.seq G` with unit
`1 = empty`. -/
instance instMonoid : Monoid (ChoiceFunction X) where
  mul := seq; mul_assoc := seq_assoc; one := empty; one_mul := empty_seq; mul_one := seq_empty

/-- Sequential composition of linear choice functions is not commutative in general. -/
theorem exists_isLinear_seq_ne_comm :
    ∃ F G : ChoiceFunction (Fin 3), F.IsLinear ∧ G.IsLinear ∧ F.seq G ≠ G.seq F := by
  let F : ChoiceFunction (Fin 3) := ofLinearOrder inferInstance
  let G : ChoiceFunction (Fin 3) := F.mapEquiv (Equiv.swap 0 1)
  have hF : F.IsLinear := ⟨inferInstance, rfl⟩
  refine ⟨F, G, hF, hF.mapEquiv (Equiv.swap 0 1), fun hEq ↦ ?_⟩
  have h0Mem : (0 : Fin 3) ∈ F.seq G Set.univ := Or.inr <| mem_mapEquiv_iff.mpr
    ⟨⟨0, ⟨trivial, fun h0F ↦ by have := h0F.2 2 trivial; omega⟩, rfl⟩, fun b hb ↦ by
      rcases hb with ⟨y, ⟨_, hyNotF⟩, rfl⟩
      have hyNe2 : y ≠ 2 := fun rfl ↦ hyNotF ⟨trivial, fun z _ ↦ by omega⟩
      have hy01 : y = 0 ∨ y = 1 := by omega
      rcases hy01 with rfl | rfl <;> decide⟩
  have h0NotMem : (0 : Fin 3) ∉ G.seq F Set.univ := by
    rintro (h0G | h0F)
    · have h2le := (mem_mapEquiv_iff.mp h0G).2 ((Equiv.swap (0 : Fin 3) 1).symm 2) ⟨2, trivial, rfl⟩
      revert h2le; decide
    · have h1InDiff : (1 : Fin 3) ∈ Set.univ \ G Set.univ := ⟨trivial, fun h1G ↦ by
        have h2le := (mem_mapEquiv_iff.mp h1G).2 ((Equiv.swap (0 : Fin 3) 1).symm 2)
          ⟨2, trivial, rfl⟩
        revert h2le; decide⟩
      have := h0F.2 1 h1InDiff; omega
  exact h0NotMem (hEq ▸ h0Mem)

/-- Consistency is preserved under sequential composition. -/
theorem IsConsistent.seq {F G : ChoiceFunction X} (hF : F.IsConsistent) (hG : G.IsConsistent) :
    (F.seq G).IsConsistent := by
  intro A B hSeqB hBA
  have hFB : F B = F A := hF (subset_trans Set.subset_union_left hSeqB) hBA
  have hGSub : G (A \ F A) ⊆ B \ F B := by
    rw [hFB]
    exact Set.subset_sdiff.mpr ⟨subset_trans Set.subset_union_right hSeqB,
      Set.disjoint_of_subset_left (G.apply_subset _) disjoint_sdiff_self_left⟩
  have hDiffSub : B \ F B ⊆ A \ F A := by rw [hFB]; exact Set.sdiff_subset_sdiff_left hBA
  rw [seq_apply, seq_apply, hG hGSub hDiffSub, hFB]

/-- Substitution is preserved under sequential composition. -/
theorem IsSubstitutable.seq {F G : ChoiceFunction X} (hF : F.IsSubstitutable)
    (hG : G.IsSubstitutable) : (F.seq G).IsSubstitutable := by
  intro B A hAB a ⟨haSeq, haA⟩
  by_cases haFA : a ∈ F A
  · exact Or.inl haFA
  · have haNotFB : a ∉ F B := fun haFB ↦ haFA (hF hAB ⟨haFB, haA⟩)
    rcases haSeq with haFB | haGB
    · exact False.elim (haNotFB haFB)
    · exact Or.inr (hG (hF.diff_mono hAB) ⟨haGB, haA, haFA⟩)

/-- Sequential composition of two Plott choice functions is a Plott choice function. -/
theorem IsPlott.seq {F G : ChoiceFunction X} (hF : F.IsPlott) (hG : G.IsPlott) :
    (F.seq G).IsPlott := ⟨hF.1.seq hG.1, hF.2.seq hG.2⟩

/-- Equivalence transport commutes with sequential composition. -/
theorem mapEquiv_seq (e : X ≃ Y) (F G : ChoiceFunction X) :
    (F.seq G).mapEquiv e = (F.mapEquiv e).seq (G.mapEquiv e) := by
  ext B y; simp [seq_apply, Set.image_union, Set.image_sdiff e.symm.injective, Set.image_image]

/-- Multi-stage sequential composition of `q` choice functions indexed by `Fin q`. -/
def seqFin : ∀ {q : ℕ}, (Fin q → ChoiceFunction X) → ChoiceFunction X
  | 0, _ => empty
  | _ + 1, F => (F 0).seq (seqFin (fun i ↦ F i.succ))

theorem seqFin_def {q : ℕ} (F : Fin q → ChoiceFunction X) :
    seqFin F =
      match q, F with
      | 0, _ => empty
      | _ + 1, F => (F 0).seq (seqFin (fun i ↦ F i.succ)) := by cases q <;> rfl

@[simp, grind =]
theorem seqFin_zero (F : Fin 0 → ChoiceFunction X) : seqFin F = empty := by rfl

@[simp, grind =]
theorem seqFin_succ {q : ℕ} (F : Fin (q + 1) → ChoiceFunction X) :
    seqFin F = (F 0).seq (seqFin (fun i ↦ F i.succ)) := by rfl

/-- Single-stage `seqFin` equals the sole stage `F 0`. -/
theorem seqFin_one (F : Fin 1 → ChoiceFunction X) : seqFin F = F 0 := by
  rw [seqFin_succ, seqFin_zero, seq_empty]

theorem seqFin_two (F : Fin 2 → ChoiceFunction X) : seqFin F = (F 0).seq (F 1) := by
  rw [seqFin_succ, seqFin_one]; rfl

/-- Appending a final stage via `Fin.snoc` composes sequentially on the right. -/
theorem seqFin_snoc {q : ℕ} (F : Fin q → ChoiceFunction X) (G : ChoiceFunction X) :
    seqFin (Fin.snoc F G) = (seqFin F).seq G := by
  induction q with
  | zero => rw [seqFin_one, seqFin_zero, empty_seq]; simp [Fin.snoc]
  | succ q ih =>
    have hTail : (fun i : Fin (q + 1) ↦
        @Fin.snoc (q + 1) (fun _ ↦ ChoiceFunction X) F G i.succ) =
        @Fin.snoc q (fun _ ↦ ChoiceFunction X) (fun i ↦ F i.succ) G := by
      ext i : 1
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      simp only [Fin.succ_castSucc, Fin.snoc_castSucc]
    have hHead : @Fin.snoc (q + 1) (fun _ ↦ ChoiceFunction X) F G 0 = F 0 := by
      rw [← Fin.castSucc_zero]; simp
    rw [seqFin_succ, hHead, hTail, ih, seqFin_succ, seq_assoc]

/-- Multi-stage sequential composition preserves the Plott property. -/
theorem IsPlott.seqFin {q : ℕ} {F : Fin q → ChoiceFunction X} (hF : ∀ i, (F i).IsPlott) :
    (ChoiceFunction.seqFin F).IsPlott := by
  induction q with
  | zero => exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ h ↦ False.elim h.1⟩
  | succ _ ih => exact (hF 0).seq (ih (fun i ↦ hF i.succ))

/-- Equivalence transport commutes with `seqFin`. -/
theorem mapEquiv_seqFin (e : X ≃ Y) {q : ℕ} (F : Fin q → ChoiceFunction X) :
    (seqFin F).mapEquiv e = seqFin (fun i ↦ (F i).mapEquiv e) := by
  induction q with
  | zero => ext B y; simp
  | succ _ ih => rw [seqFin_succ, mapEquiv_seq, ih, seqFin_succ]

/-- Cumulative subset selected by the first `k` stages of `F : Fin q → ChoiceFunction X`. -/
def seqPrefix : ∀ {q : ℕ}, (Fin q → ChoiceFunction X) → ℕ → Set X → Set X
  | 0, _, _, _ => ∅
  | _ + 1, _, 0, _ => ∅
  | _ + 1, F, k + 1, A => F 0 A ∪ seqPrefix (fun i ↦ F i.succ) k (A \ F 0 A)

theorem seqPrefix_def {q : ℕ} (F : Fin q → ChoiceFunction X) (k : ℕ) (A : Set X) :
    seqPrefix F k A =
      match q, F, k with
      | 0, _, _ => ∅
      | _ + 1, _, 0 => ∅
      | _ + 1, F, k + 1 => F 0 A ∪ seqPrefix (fun i ↦ F i.succ) k (A \ F 0 A) := by
  cases q <;> cases k <;> rfl
@[simp, grind =] theorem seqPrefix_zero_stages (F : Fin 0 → ChoiceFunction X) (k : ℕ) (A : Set X) :
    seqPrefix F k A = ∅ := by rfl
@[simp, grind =] theorem seqPrefix_zero {q : ℕ} (F : Fin q → ChoiceFunction X) (A : Set X) :
    seqPrefix F 0 A = ∅ := by cases q <;> rfl
@[simp, grind =] theorem seqPrefix_succ_stages {q : ℕ} (F : Fin (q + 1) → ChoiceFunction X) (k : ℕ)
    (A : Set X) : seqPrefix F (k + 1) A = F 0 A ∪ seqPrefix (fun i ↦ F i.succ) k (A \ F 0 A) := by
  rfl

theorem seqPrefix_subset {q : ℕ} (F : Fin q → ChoiceFunction X) (k : ℕ) (A : Set X) :
    seqPrefix F k A ⊆ A := by
  induction q generalizing k A with
  | zero => exact Set.empty_subset A
  | succ _ ih =>
    cases k with
    | zero => exact Set.empty_subset A
    | succ k =>
      exact Set.union_subset ((F 0).apply_subset A)
        (subset_trans (ih (fun i ↦ F i.succ) k (A \ F 0 A)) Set.sdiff_subset)

/-- Taking all `q` stages in `seqPrefix` recovers `seqFin F A`. -/
@[simp]
theorem seqPrefix_self {q : ℕ} (F : Fin q → ChoiceFunction X) (A : Set X) :
    seqPrefix F q A = seqFin F A := by
  induction q generalizing A with
  | zero => rfl
  | succ _ ih => simp [seqPrefix_succ_stages, seqFin_succ, ih]

/-- Recursive step of `seqPrefix` at stage `k < q`. -/
theorem seqPrefix_succ_of_lt {q : ℕ} (F : Fin q → ChoiceFunction X) {k : ℕ} (hk : k < q)
    (A : Set X) : seqPrefix F (k + 1) A = seqPrefix F k A ∪ F ⟨k, hk⟩ (A \ seqPrefix F k A) := by
  induction q generalizing k A with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ q ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [seqPrefix_succ_stages]
      rw [ih (fun i ↦ F i.succ) (Nat.lt_of_succ_lt_succ hk) (A \ F 0 A), Set.union_assoc,
        Set.sdiff_sdiff]; rfl

/-- Explicit decomposition of `seqFin F A` into stagewise choices from the remaining menus. -/
theorem seqFin_apply_eq_iUnion {q : ℕ} (F : Fin q → ChoiceFunction X) (A : Set X) :
    seqFin F A = ⋃ i : Fin q, F i (A \ seqPrefix F i.val A) := by
  induction q generalizing A with
  | zero => simp
  | succ _ ih =>
    rw [seqFin_succ, seq_apply, ih (fun i ↦ F i.succ) (A \ F 0 A)]
    ext x; simp [Fin.exists_fin_succ, Set.sdiff_sdiff]

private theorem seqPrefix_step_subset {q : ℕ} (F : Fin q → ChoiceFunction X) (l : ℕ) (A : Set X) :
    seqPrefix F l A ⊆ seqPrefix F (l + 1) A := by
  induction q generalizing l A with
  | zero => exact Set.Subset.rfl
  | succ _ ihq =>
    cases l with
    | zero => exact Set.empty_subset _
    | succ l => exact Set.union_subset_union_right _ (ihq (fun i ↦ F i.succ) l (A \ F 0 A))

private theorem seqPrefix_mono {q : ℕ} (F : Fin q → ChoiceFunction X) {m n : ℕ} (hmn : m ≤ n)
    (A : Set X) : seqPrefix F m A ⊆ seqPrefix F n A := by
  induction hmn with
  | refl => exact Set.Subset.rfl
  | @step l _ ih => exact subset_trans ih (seqPrefix_step_subset F l A)

/-- The stagewise choices `F i (A \ seqPrefix F i.val A)` are pairwise disjoint. -/
theorem pairwise_disjoint_seqPrefix_stage {q : ℕ} (F : Fin q → ChoiceFunction X) (A : Set X) :
    Pairwise (fun i j : Fin q ↦
      Disjoint (F i (A \ seqPrefix F i.val A)) (F j (A \ seqPrefix F j.val A))) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  have hSubPrefix : F i (A \ seqPrefix F i.val A) ⊆ seqPrefix F j.val A := by
    refine subset_trans ?_ (seqPrefix_mono F (Nat.succ_le_of_lt hlt) A)
    rw [seqPrefix_succ_of_lt F i.isLt A]; exact Set.subset_union_right
  exact Set.disjoint_left.mpr fun x hxI hxJ ↦ ((F j).apply_subset _ hxJ).2 (hSubPrefix hxI)

/-- A choice function is `q`-quotable if it selects a subset of extended cardinality `q` whenever
`(q : ℕ∞) ≤ A.encard` and fixes `A` whenever `A.encard ≤ q`. -/
def IsQuotable (q : ℕ) (C : ChoiceFunction X) : Prop :=
  (∀ A : Set X, (q : ℕ∞) ≤ A.encard → (C A).encard = q) ∧
    (∀ A : Set X, A.encard ≤ q → C A = A)

theorem isQuotable_def (q : ℕ) (C : ChoiceFunction X) :
    C.IsQuotable q =
      ((∀ A : Set X, (q : ℕ∞) ≤ A.encard → (C A).encard = q) ∧
        (∀ A : Set X, A.encard ≤ q → C A = A)) := by rfl
@[simp, grind =] theorem isQuotable_iff (q : ℕ) (C : ChoiceFunction X) :
    C.IsQuotable q ↔
      (∀ A : Set X, (q : ℕ∞) ≤ A.encard → (C A).encard = q) ∧
        (∀ A : Set X, A.encard ≤ q → C A = A) := Iff.rfl

/-- On a finite ground type, `q`-quotability is equivalent to the `Set.ncard` formulation. -/
theorem isQuotable_iff_ncard [Finite X] (q : ℕ) (C : ChoiceFunction X) :
    C.IsQuotable q ↔
      (∀ A : Set X, q ≤ A.ncard → (C A).ncard = q) ∧ (∀ A : Set X, A.ncard ≤ q → C A = A) := by
  simp only [isQuotable_iff, ← (Set.toFinite _).cast_ncard_eq, Nat.cast_le, Nat.cast_inj]

/-- The empty choice function has quota `0` on every ground type. -/
theorem isQuotable_zero_empty : (empty : ChoiceFunction X).IsQuotable 0 :=
  ⟨fun _ _ ↦ by simp, fun A hA ↦ by simp [Set.encard_eq_zero.mp (le_bot_iff.mp hA)]⟩

/-- A `q`-quotable choice function selects a subset of extended cardinality `min A.encard q`. -/
theorem IsQuotable.encard_apply {q : ℕ} {C : ChoiceFunction X} (h : C.IsQuotable q) (A : Set X) :
    (C A).encard = min A.encard q := by
  rcases le_total A.encard (q : ℕ∞) with hle | hge
  · rw [h.2 A hle, min_eq_left hle]
  · rw [h.1 A hge, min_eq_right hge]

/-- On a finite ground type, a `q`-quotable choice function selects `min A.ncard q` elements. -/
theorem IsQuotable.ncard_apply [Finite X] {q : ℕ} {C : ChoiceFunction X} (h : C.IsQuotable q)
    (A : Set X) : (C A).ncard = min A.ncard q := by
  rcases (isQuotable_iff_ncard q C).mp h with ⟨h1, h2⟩
  rcases le_total A.ncard q with hle | hge
  · rw [h2 A hle, Nat.min_eq_left hle]
  · rw [h1 A hge, Nat.min_eq_right hge]

/-- Every `q`-quotable choice function is cardinally monotone on any ground type. -/
theorem IsQuotable.isCardinallyMonotone {q : ℕ} {C : ChoiceFunction X}
    (h : C.IsQuotable q) : C.IsCardinallyMonotone := by
  intro A B hAB
  rw [h.encard_apply A, h.encard_apply B]
  exact min_le_min_right _ (Set.encard_le_encard hAB)

/-- On a finite ground type, every linear choice function is `1`-quotable. -/
theorem IsLinear.isQuotable_one [Finite X] {C : ChoiceFunction X} (h : C.IsLinear) :
    C.IsQuotable 1 := by
  rcases h with ⟨l, rfl⟩; rw [isQuotable_iff_ncard]
  refine ⟨fun A hA ↦ ncard_ofLinearOrder_of_nonempty l (Set.nonempty_of_ncard_ne_zero (by omega)),
    fun A hA ↦ (isAcceptable_ofLinearOrder_iff l A).mpr fun a ha b hb ↦
      (Set.ncard_le_one_iff (Set.toFinite A)).mp hA ha hb⟩

/-- On a finite ground type, any `1`-quotable Plott choice function is linear. -/
theorem IsPlott.isLinear_of_isQuotable_one [Finite X] {C : ChoiceFunction X}
    (hP : C.IsPlott) (hQ' : C.IsQuotable 1) : C.IsLinear := by
  classical
  have hQ := (isQuotable_iff_ncard 1 C).mp hQ'
  have hPos : ∀ {A : Set X}, A.Nonempty → 1 ≤ A.ncard := fun hA ↦
    Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hA)
  have hPairTot : ∀ x y : X, y ∈ C {x, y} ∨ x ∈ C {y, x} := by
    intro x y
    rcases Set.ncard_eq_one.mp (hQ.1 {x, y} (hPos (Set.insert_nonempty x {y}))) with ⟨z, hzEq⟩
    have hzC : z ∈ C {x, y} := hzEq ▸ Set.mem_singleton z
    rcases C.apply_subset {x, y} hzC with rfl | hzY
    · rw [Set.pair_comm] at hzC; exact Or.inr hzC
    · rw [Set.mem_singleton_iff.mp hzY] at hzC; exact Or.inl hzC
  have hRefl : ∀ x : X, x ∈ C {x, x} := fun x ↦ by simp [hQ.2 {x} (by simp)]
  have hAntisymm : ∀ x y : X, y ∈ C {x, y} → x ∈ C {y, x} → x = y := by
    intro x y hxy hyx
    by_contra hne; rw [Set.pair_comm] at hyx
    have hSub : ({x, y} : Set X) ⊆ C {x, y} := by
      intro z hz; rcases hz with rfl | hzy
      · exact hyx
      · exact Set.mem_singleton_iff.mp hzy ▸ hxy
    have hEq : C {x, y} = {x, y} := Set.Subset.antisymm (C.apply_subset _) hSub
    have hCard1 : (C {x, y}).ncard = 1 := hQ.1 {x, y} (hPos (Set.insert_nonempty x {y}))
    rw [hEq, Set.ncard_pair hne] at hCard1; omega
  have hTrans : ∀ x y z : X, y ∈ C {x, y} → z ∈ C {y, z} → z ∈ C {x, z} := by
    intro x y z hxy hyz
    by_cases hxyEq : x = y; · subst hxyEq; exact hyz
    by_cases hyzEq : y = z; · subst hyzEq; exact hxy
    by_cases hxzEq : x = z; · subst hxzEq; exact hRefl x
    let T : Set X := {x, y, z}
    rcases Set.ncard_eq_one.mp (hQ.1 T (hPos (Set.insert_nonempty x {y, z}))) with ⟨w, hwT⟩
    rcases C.apply_subset T (hwT ▸ Set.mem_singleton w) with hwx | hwy | hwZ
    · rw [hwx] at hwT
      have hCxy : C {x, y} = {x} :=
        (hP.1 (by rw [hwT]; simp) (by intro u hu; rcases hu with rfl | rfl <;> simp [T])).trans hwT
      rw [hCxy] at hxy; exact False.elim (hxyEq (Set.mem_singleton_iff.mp hxy).symm)
    · rw [hwy] at hwT
      have hCyz : C {y, z} = {y} :=
        (hP.1 (by rw [hwT]; simp) (by intro u hu; rcases hu with rfl | rfl <;> simp [T])).trans hwT
      rw [hCyz] at hyz; exact False.elim (hyzEq (Set.mem_singleton_iff.mp hyz).symm)
    · rw [Set.mem_singleton_iff.mp hwZ] at hwT
      have hCxz : C {x, z} = {z} :=
        (hP.1 (by rw [hwT]; simp) (by intro u hu; rcases hu with rfl | rfl <;> simp [T])).trans hwT
      rw [hCxz]; exact Set.mem_singleton z
  let l : LinearOrder X :=
    { le := fun x y ↦ y ∈ C {x, y}, lt := fun x y ↦ y ∈ C {x, y} ∧ x ∉ C {y, x}
      le_refl := hRefl, le_trans := hTrans, lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := hAntisymm, le_total := hPairTot
      toDecidableLE := Classical.decRel _, toDecidableEq := Classical.decEq X
      toDecidableLT := Classical.decRel _ }
  refine ⟨l, ?_⟩; ext A x
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · rcases Set.ncard_eq_one.mp (hQ.1 A (hPos hA)) with ⟨c, hcEq⟩
    have hcA : c ∈ A := C.apply_subset A (hcEq ▸ Set.mem_singleton c)
    rcases isNonemptyValued_ofLinearOrder l hA with ⟨a, haL⟩
    have hCac : C {c, a} = {c} :=
      (hP.1 (by rw [hcEq]; exact Set.singleton_subset_iff.mpr (Set.mem_insert c {a}))
        (by intro u hu; rcases hu with rfl | hua
            · exact hcA
            · exact Set.mem_singleton_iff.mp hua ▸ haL.1)).trans hcEq
    have hac : a = c := Set.mem_singleton_iff.mp (hCac ▸ haL.2 c hcA)
    rw [hac] at haL
    rw [hcEq, Set.Subset.antisymm
      (fun y hy ↦ subsingleton_ofLinearOrder l A hy haL ▸ Set.mem_singleton c)
      (Set.singleton_subset_iff.mpr haL)]

/-- Quotability is additive under sequential composition on a finite ground type. -/
theorem IsQuotable.seq [Finite X] {q r : ℕ} {F G : ChoiceFunction X}
    (hF' : F.IsQuotable q) (hG' : G.IsQuotable r) : (F.seq G).IsQuotable (q + r) := by
  have hF := (isQuotable_iff_ncard q F).mp hF'
  have hG := (isQuotable_iff_ncard r G).mp hG'
  rw [isQuotable_iff_ncard]
  have hDisj : ∀ A : Set X, Disjoint (F A) (G (A \ F A)) := fun A ↦
    Set.disjoint_of_subset_right (G.apply_subset _) disjoint_sdiff_self_right
  refine ⟨fun A hqr ↦ ?_, fun A hle ↦ ?_⟩
  · have hFA : (F A).ncard = q := hF.1 A (by omega)
    have hDiffCard : (A \ F A).ncard = A.ncard - q := by
      rw [Set.ncard_sdiff (F.apply_subset A) (Set.toFinite _), hFA]
    have hGA : (G (A \ F A)).ncard = r := hG.1 (A \ F A) (by omega)
    rw [seq_apply, Set.ncard_union_eq (hDisj A) (Set.toFinite _) (Set.toFinite _), hFA, hGA]
  · rcases le_total A.ncard q with hAq | hqA
    · rw [seq_apply, hF.2 A hAq, sdiff_self, Set.bot_eq_empty, apply_empty, Set.union_empty]
    · have hFA : (F A).ncard = q := hF.1 A hqA
      have hDiffLe : (A \ F A).ncard ≤ r := by
        rw [Set.ncard_sdiff (F.apply_subset A) (Set.toFinite _), hFA]; omega
      rw [seq_apply, hG.2 (A \ F A) hDiffLe, Set.union_sdiff_cancel (F.apply_subset A)]

/-- Multi-stage sequential composition of `q` linear choice functions is `q`-quotable. -/
theorem IsQuotable.seqFin_of_isLinear [Finite X] {q : ℕ} {F : Fin q → ChoiceFunction X}
    (hF : ∀ i, (F i).IsLinear) : (ChoiceFunction.seqFin F).IsQuotable q := by
  induction q with
  | zero => exact isQuotable_zero_empty
  | succ q ih =>
    rw [seqFin_succ]
    simpa only [Nat.add_comm 1 q] using (hF 0).isQuotable_one.seq (ih (fun i ↦ hF i.succ))

/-- A choice function is sequential with quota `q > 0` if it is the `q`-stage sequential
composition of linear choice functions. -/
def IsSequentialWithQuota (q : ℕ) (C : ChoiceFunction X) : Prop :=
  0 < q ∧ ∃ F : Fin q → ChoiceFunction X, (∀ i, (F i).IsLinear) ∧ C = seqFin F

theorem isSequentialWithQuota_def (q : ℕ) (C : ChoiceFunction X) :
    C.IsSequentialWithQuota q =
      (0 < q ∧ ∃ F : Fin q → ChoiceFunction X, (∀ i, (F i).IsLinear) ∧ C = seqFin F) := by rfl

@[simp, grind =]
theorem isSequentialWithQuota_iff (q : ℕ) (C : ChoiceFunction X) :
    C.IsSequentialWithQuota q ↔
      0 < q ∧ ∃ F : Fin q → ChoiceFunction X, (∀ i, (F i).IsLinear) ∧ C = seqFin F := Iff.rfl

/-- A choice function is sequential if it is sequential with some positive quota `q`. -/
def IsSequential (C : ChoiceFunction X) : Prop := ∃ q : ℕ, C.IsSequentialWithQuota q

theorem isSequential_def (C : ChoiceFunction X) :
    C.IsSequential = ∃ q : ℕ, C.IsSequentialWithQuota q := by rfl

@[simp, grind =]
theorem isSequential_iff (C : ChoiceFunction X) :
    C.IsSequential ↔ ∃ q : ℕ, C.IsSequentialWithQuota q := Iff.rfl

/-- Every linear choice function is sequential (with quota `1`). -/
theorem IsLinear.isSequentialWithQuota_one {C : ChoiceFunction X} (hC : C.IsLinear) :
    C.IsSequentialWithQuota 1 :=
  ⟨Nat.zero_lt_one, fun _ ↦ C, fun _ ↦ hC, (seqFin_one (fun _ : Fin 1 ↦ C)).symm⟩

/-- Every linear choice function is sequential. -/
theorem IsLinear.isSequential {C : ChoiceFunction X} (hC : C.IsLinear) : C.IsSequential :=
  ⟨1, hC.isSequentialWithQuota_one⟩

/-- On a finite ground type, every sequential choice function with quota `q` is Plott. -/
theorem IsSequentialWithQuota.isPlott [Finite X] {q : ℕ} {C : ChoiceFunction X}
    (hC : C.IsSequentialWithQuota q) : C.IsPlott := by
  rcases hC with ⟨_, F, hLin, rfl⟩; exact IsPlott.seqFin (fun i ↦ (hLin i).isPlott)

/-- On a finite ground type, every sequential choice function with quota `q` is `q`-quotable. -/
theorem IsSequentialWithQuota.isQuotable [Finite X] {q : ℕ} {C : ChoiceFunction X}
    (hC : C.IsSequentialWithQuota q) : C.IsQuotable q := by
  rcases hC with ⟨_, F, hLin, rfl⟩; exact IsQuotable.seqFin_of_isLinear hLin

/-- On a finite ground type, every sequential choice function is Plott. -/
theorem IsSequential.isPlott [Finite X] {C : ChoiceFunction X} (hC : C.IsSequential) :
    C.IsPlott := by rcases hC with ⟨_, hq⟩; exact hq.isPlott

/-- On a finite ground type, every sequential choice function is cardinally monotone. -/
theorem IsSequential.isCardinallyMonotone [Finite X] {C : ChoiceFunction X} (hC : C.IsSequential) :
    C.IsCardinallyMonotone := by rcases hC with ⟨_, hq⟩; exact hq.isQuotable.isCardinallyMonotone

/-- On a finite ground type, every sequential choice function is non-empty-valued. -/
theorem IsSequential.isNonemptyValued [Finite X] {C : ChoiceFunction X} (hC : C.IsSequential) :
    C.IsNonemptyValued := by
  rcases hC with ⟨q, hqpos, F, hLin, rfl⟩; intro A hA
  have hPos : 0 < (seqFin F A).ncard := by
    rw [(IsQuotable.seqFin_of_isLinear hLin).ncard_apply A]
    exact lt_min ((Set.ncard_pos (Set.toFinite A)).mpr hA) hqpos
  exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hPos)

/-- Responsive choice function selecting the `q` greatest elements of a menu with respect to a
single linear order `l`. -/
def responsive (l : LinearOrder X) (q : ℕ) : ChoiceFunction X :=
  seqFin (fun _ : Fin q ↦ ofLinearOrder l)

theorem responsive_def (l : LinearOrder X) (q : ℕ) :
    responsive l q = seqFin (fun _ : Fin q ↦ ofLinearOrder l) := by rfl

/-- On a finite ground type, every responsive choice function is Plott. -/
theorem isPlott_responsive [Finite X] (l : LinearOrder X) (q : ℕ) : (responsive l q).IsPlott :=
  IsPlott.seqFin (fun _ ↦ isPlott_ofLinearOrder l)

/-- On a finite ground type, `responsive l q` is `q`-quotable. -/
theorem isQuotable_responsive [Finite X] (l : LinearOrder X) (q : ℕ) :
    (responsive l q).IsQuotable q := IsQuotable.seqFin_of_isLinear (fun _ ↦ ⟨l, rfl⟩)

/-- For positive quota `q > 0`, `responsive l q` is sequential. -/
theorem isSequential_responsive (l : LinearOrder X) {q : ℕ} (hq : 0 < q) :
    (responsive l q).IsSequential := ⟨q, hq, fun _ ↦ ofLinearOrder l, fun _ ↦ ⟨l, rfl⟩, rfl⟩

end Sequential

section Integration

variable {X Y : Type*}

/-- Integration of fiber choice functions `Cf x` on `{y : Y // π y = x}` with respect to a base
choice function `C` on `X`. -/
def integrate (π : Y → X) (C : ChoiceFunction X)
    (Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}) : ChoiceFunction Y where
  choice B := ⋃ x ∈ C (π '' B), Subtype.val '' Cf x {y : {y : Y // π y = x} | (y : Y) ∈ B}
  subset_self B := by
    rintro b hb; rcases Set.mem_iUnion₂.mp hb with ⟨x, _, y, hy, rfl⟩
    exact (Cf x).apply_subset _ hy

theorem integrate_def (π : Y → X) (C : ChoiceFunction X)
    (Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}) :
    (integrate π C Cf : Set Y → Set Y) = fun B ↦
      ⋃ x ∈ C (π '' B), Subtype.val '' Cf x {y : {y : Y // π y = x} | (y : Y) ∈ B} := by rfl

theorem integrate_apply (π : Y → X) (C : ChoiceFunction X)
    (Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}) (B : Set Y) :
    integrate π C Cf B =
      ⋃ x ∈ C (π '' B), Subtype.val '' Cf x {y : {y : Y // π y = x} | (y : Y) ∈ B} := by rfl

/-- Membership in the fiber-integrated choice function `integrate π C Cf B`. -/
@[simp, grind =]
theorem mem_integrate_iff {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} {B : Set Y} {b : Y} :
    b ∈ integrate π C Cf B ↔
      π b ∈ C (π '' B) ∧ (⟨b, rfl⟩ : {y : Y // π y = π b}) ∈ Cf (π b) {y | (y : Y) ∈ B} := by
  refine ⟨fun hb ↦ ?_, fun ⟨hxC, hbCf⟩ ↦ Set.mem_iUnion₂.mpr ⟨π b, hxC, ⟨b, rfl⟩, hbCf, rfl⟩⟩
  rcases Set.mem_iUnion₂.mp hb with ⟨x, hxC, ⟨_, hb'⟩, hyCf, rfl⟩
  subst hb'; exact ⟨hxC, hyCf⟩

private theorem mem_integrate_iff_of_eq {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} {B : Set Y} {b : Y} {x : X} (hb : π b = x) :
    b ∈ integrate π C Cf B ↔
      x ∈ C (π '' B) ∧ (⟨b, hb⟩ : {y : Y // π y = x}) ∈ Cf x {y | (y : Y) ∈ B} := by
  subst hb; exact mem_integrate_iff

private theorem fiber_le_cast {π : Y → X} {lf : ∀ x : X, LinearOrder {y : Y // π y = x}}
    {y₁ y₂ : Y} {x₁ x₂ : X} (h₁ : π y₁ = x₁) (h₂ : π y₂ = x₁)
    (h₁' : π y₁ = x₂) (h₂' : π y₂ = x₂)
    (hle : @LE.le _ (lf x₁).toLE ⟨y₁, h₁⟩ ⟨y₂, h₂⟩) :
    @LE.le _ (lf x₂).toLE ⟨y₁, h₁'⟩ ⟨y₂, h₂'⟩ := by subst h₁; subst h₁'; exact hle

/-- Lexicographic (ordinal-sum) linear order on `Y` combining a base linear order `l` on `X` with
fiber linear orders `lf x` on `{y : Y // π y = x}`. -/
@[instance_reducible]
noncomputable def lexFiberLinearOrder (π : Y → X) (l : LinearOrder X)
    (lf : ∀ x : X, LinearOrder {y : Y // π y = x}) : LinearOrder Y where
  le y₁ y₂ := @LT.lt X l.toLT (π y₁) (π y₂) ∨
    ∃ h : π y₁ = π y₂, @LE.le _ (lf (π y₂)).toLE ⟨y₁, h⟩ ⟨y₂, rfl⟩
  lt y₁ y₂ := @LT.lt X l.toLT (π y₁) (π y₂) ∨
    ∃ h : π y₁ = π y₂, @LT.lt _ (lf (π y₂)).toLT ⟨y₁, h⟩ ⟨y₂, rfl⟩
  le_refl y := Or.inr ⟨rfl, (lf (π y)).le_refl ⟨y, rfl⟩⟩
  le_trans _ _ y₃ h₁₂ h₂₃ := by
    rcases h₁₂ with hlt₁₂ | ⟨heq₁₂, hle₁₂⟩
    · rcases h₂₃ with hlt₂₃ | ⟨heq₂₃, _⟩
      · exact Or.inl (@lt_trans X l.toPreorder _ _ _ hlt₁₂ hlt₂₃)
      · exact Or.inl (heq₂₃ ▸ hlt₁₂)
    · rcases h₂₃ with hlt₂₃ | ⟨heq₂₃, hle₂₃⟩
      · exact Or.inl (heq₁₂.symm ▸ hlt₂₃)
      · exact Or.inr ⟨heq₁₂.trans heq₂₃, (lf (π y₃)).le_trans _ _ _
          (fiber_le_cast heq₁₂ rfl (heq₁₂.trans heq₂₃) heq₂₃ hle₁₂) hle₂₃⟩
  lt_iff_le_not_ge y₁ y₂ := by
    constructor
    · rintro (hlt | ⟨heq, hflt⟩)
      · exact ⟨Or.inl hlt, fun hge ↦ hge.elim (@lt_asymm X l.toPreorder _ _ hlt)
          (fun ⟨heq', _⟩ ↦ @ne_of_lt X l.toPreorder _ _ hlt heq'.symm)⟩
      · rw [(lf (π y₂)).lt_iff_le_not_ge] at hflt
        exact ⟨Or.inr ⟨heq, hflt.1⟩, fun hge ↦ hge.elim
          (fun hlt' ↦ @ne_of_lt X l.toPreorder _ _ hlt' heq.symm)
          (fun ⟨heq', hfle'⟩ ↦ hflt.2 (fiber_le_cast heq' rfl rfl heq hfle'))⟩
    · rintro ⟨hle, hnotge⟩
      rcases hle with hlt | ⟨heq, hfle⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, ((lf (π y₂)).lt_iff_le_not_ge _ _).mpr
          ⟨hfle, fun hge ↦ hnotge (Or.inr ⟨heq.symm, fiber_le_cast rfl heq heq.symm rfl hge⟩)⟩⟩
  le_antisymm _ y₂ h₁₂ h₂₁ := by
    rcases h₁₂ with hlt₁₂ | ⟨heq₁₂, hle₁₂⟩
    · exact False.elim (h₂₁.elim (@lt_asymm X l.toPreorder _ _ hlt₁₂)
        (fun ⟨heq₂₁, _⟩ ↦ @ne_of_lt X l.toPreorder _ _ hlt₁₂ heq₂₁.symm))
    · rcases h₂₁ with hlt₂₁ | ⟨heq₂₁, hle₂₁⟩
      · exact False.elim (@ne_of_lt X l.toPreorder _ _ hlt₂₁ heq₁₂.symm)
      · exact congrArg Subtype.val ((lf (π y₂)).le_antisymm _ _ hle₁₂
          (fiber_le_cast heq₂₁ rfl rfl heq₁₂ hle₂₁))
  le_total y₁ y₂ := by
    rcases @lt_trichotomy X l (π y₁) (π y₂) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases (lf (π y₂)).le_total ⟨y₁, heq⟩ ⟨y₂, rfl⟩ with h₁₂ | h₂₁
      · exact Or.inl (Or.inr ⟨heq, h₁₂⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, fiber_le_cast rfl heq heq.symm rfl h₂₁⟩)
    · exact Or.inr (Or.inl hgt)
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq Y
  toDecidableLT := Classical.decRel _

/-- Order relation of `lexFiberLinearOrder`. -/
@[simp]
theorem lexFiberLinearOrder_le_iff {π : Y → X} {l : LinearOrder X}
    {lf : ∀ x : X, LinearOrder {y : Y // π y = x}} {y₁ y₂ : Y} :
    @LE.le Y (lexFiberLinearOrder π l lf).toLE y₁ y₂ ↔
      @LT.lt X l.toLT (π y₁) (π y₂) ∨
        ∃ h : π y₁ = π y₂, @LE.le _ (lf (π y₂)).toLE ⟨y₁, h⟩ ⟨y₂, rfl⟩ := Iff.rfl

/-- Integrating linear fiber choice functions with respect to a linear base choice function yields
the linear choice function of `lexFiberLinearOrder`. -/
theorem integrate_ofLinearOrder_eq (π : Y → X) (l : LinearOrder X)
    (lf : ∀ x : X, LinearOrder {y : Y // π y = x}) :
    integrate π (ofLinearOrder l) (fun x ↦ ofLinearOrder (lf x)) =
      ofLinearOrder (lexFiberLinearOrder π l lf) := by
  ext B b; simp only [mem_integrate_iff, mem_ofLinearOrder_iff, lexFiberLinearOrder_le_iff]
  constructor
  · rintro ⟨⟨_, hTopX⟩, hbB, hTopF⟩
    refine ⟨hbB, fun b' hb' ↦ ?_⟩
    rcases @lt_or_eq_of_le X l.toPartialOrder _ _ (hTopX (π b') ⟨b', hb', rfl⟩) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hTopF ⟨b', heq⟩ hb'⟩
  · rintro ⟨hbB, hTop⟩
    refine ⟨⟨⟨b, hbB, rfl⟩, ?_⟩, hbB, fun ⟨b', hb'Eq⟩ hb'B ↦ ?_⟩
    · rintro _ ⟨b', hb', rfl⟩
      exact (hTop b' hb').elim (fun hlt ↦ ((l.lt_iff_le_not_ge _ _).mp hlt).1)
        (fun ⟨heq, _⟩ ↦ heq ▸ l.le_refl (π b))
    · exact (hTop b' hb'B).elim (fun hlt ↦ False.elim (@ne_of_lt X l.toPreorder _ _ hlt hb'Eq))
        (fun ⟨_, hfle⟩ ↦ hfle)

/-- Integrating linear fiber choice functions over a linear base choice function yields a linear
choice function. -/
theorem IsLinear.integrate {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} (hC : C.IsLinear)
    (hCf : ∀ x, (Cf x).IsLinear) : (ChoiceFunction.integrate π C Cf).IsLinear := by
  classical
  rcases hC with ⟨l, rfl⟩
  have hEq : Cf = fun x ↦ ofLinearOrder (Classical.choose (hCf x)) :=
    funext fun x ↦ Classical.choose_spec (hCf x)
  rw [hEq, integrate_ofLinearOrder_eq]
  exact ⟨lexFiberLinearOrder π l (fun x ↦ Classical.choose (hCf x)), rfl⟩

/-- The projection of an integrated choice is contained in the base choice of the projected menu. -/
theorem image_integrate_subset {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} (B : Set Y) :
    π '' integrate π C Cf B ⊆ C (π '' B) := by
  rintro _ ⟨b, hb, rfl⟩; exact (mem_integrate_iff.mp hb).1

/-- When all fiber choice functions are non-empty-valued, `π '' integrate π C Cf B = C (π '' B)`. -/
theorem image_integrate_eq {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hne : ∀ x, (Cf x).IsNonemptyValued) (B : Set Y) :
    π '' integrate π C Cf B = C (π '' B) := by
  refine Set.Subset.antisymm (image_integrate_subset B) fun x hxC ↦ ?_
  rcases C.apply_subset (π '' B) hxC with ⟨b, hbB, hπb⟩
  have hFibNe : ({y : {y : Y // π y = x} | (y : Y) ∈ B}).Nonempty := ⟨⟨b, hπb⟩, hbB⟩
  rcases hne x hFibNe with ⟨⟨b₀, hπb₀⟩, hb₀Cf⟩
  exact ⟨b₀, (mem_integrate_iff_of_eq hπb₀).mpr ⟨hxC, hb₀Cf⟩, hπb₀⟩

/-- With linear fiber choice functions, `π` is injective on every integrated chosen set. -/
theorem injOn_integrate {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) : Set.InjOn π (integrate π C Cf B) := by
  intro b₁ hb₁ b₂ hb₂ hEq
  exact congrArg Subtype.val ((hlin (π b₂)).subsingleton_apply _
    (((mem_integrate_iff_of_eq hEq).mp hb₁).2) ((mem_integrate_iff.mp hb₂).2))

/-- With linear fiber choice functions on finite fibers, `π` restricts to a bijection from
`integrate π C Cf B` onto `C (π '' B)`. -/
theorem bijOn_integrate {π : Y → X} [∀ x, Finite {y : Y // π y = x}] {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) :
    Set.BijOn π (integrate π C Cf B) (C (π '' B)) :=
  ⟨fun _ hb ↦ (mem_integrate_iff.mp hb).1, injOn_integrate hlin B,
    fun _ hx ↦ image_integrate_eq (fun x ↦ (hlin x).isNonemptyValued) B ▸ hx⟩

/-- With linear fiber choice functions on finite fibers, `(integrate π C Cf B).encard` equals
`(C (π '' B)).encard`. -/
theorem encard_integrate {π : Y → X} [∀ x, Finite {y : Y // π y = x}] {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) :
    (integrate π C Cf B).encard = (C (π '' B)).encard := by
  rw [← image_integrate_eq (fun x ↦ (hlin x).isNonemptyValued) B,
    (injOn_integrate hlin B).encard_image]

/-- With linear fiber choice functions on finite fibers, `(integrate π C Cf B).ncard` equals
`(C (π '' B)).ncard`. -/
theorem ncard_integrate {π : Y → X} [∀ x, Finite {y : Y // π y = x}] {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) :
    (integrate π C Cf B).ncard = (C (π '' B)).ncard := by
  rw [← image_integrate_eq (fun x ↦ (hlin x).isNonemptyValued) B,
    (injOn_integrate hlin B).ncard_image]

/-- Integrating linear fiber choice functions on finite fibers over a cardinally monotone base
choice function yields a cardinally monotone choice function. -/
theorem IsCardinallyMonotone.integrate {π : Y → X} [∀ x, Finite {y : Y // π y = x}]
    {C : ChoiceFunction X} {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hC : C.IsCardinallyMonotone) (hlin : ∀ x, (Cf x).IsLinear) :
    (ChoiceFunction.integrate π C Cf).IsCardinallyMonotone := by
  intro B₁ B₂ h₁₂; simp only [encard_integrate hlin]; exact hC (Set.image_mono h₁₂)

/-- Characterization of acceptable menus of `integrate π C Cf` when all fiber choice functions are
linear: `integrate π C Cf B = B` iff `π` maps `B` bijectively onto `π '' B` and `π '' B` is
acceptable for `C`. -/
theorem integrate_eq_self_iff {π : Y → X} [∀ x, Finite {y : Y // π y = x}] {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) :
    integrate π C Cf B = B ↔ Set.BijOn π B (π '' B) ∧ π '' B = C (π '' B) := by
  constructor
  · intro hEq
    have hImg : π '' B = C (π '' B) := by
      calc
        π '' B = π '' integrate π C Cf B := by rw [hEq]
        _ = C (π '' B) := image_integrate_eq (fun x ↦ (hlin x).isNonemptyValued) B
    have hBij : Set.BijOn π (integrate π C Cf B) (C (π '' B)) := bijOn_integrate hlin B
    rw [hEq, ← hImg] at hBij
    exact ⟨hBij, hImg⟩
  · rintro ⟨hBij, hImg⟩
    refine Set.Subset.antisymm ((integrate π C Cf).apply_subset B) fun b hbB ↦ ?_
    rw [mem_integrate_iff, ← hImg]
    refine ⟨⟨b, hbB, rfl⟩, ?_⟩
    have hAcc : (Cf (π b)).IsAcceptable {y : {y : Y // π y = π b} | (y : Y) ∈ B} :=
      ((hlin (π b)).isAcceptable_iff_subsingleton _).mpr fun y₁ hy₁ y₂ hy₂ ↦
        Subtype.ext (hBij.injOn hy₁ hy₂ (y₁.2.trans y₂.2.symm))
    rw [hAcc]; exact hbB

/-- Equivalent formulation of `integrate_eq_self_iff` using `Set.InjOn` and `C.IsAcceptable`. -/
theorem integrate_eq_self_iff_injOn {π : Y → X} [∀ x, Finite {y : Y // π y = x}]
    {C : ChoiceFunction X} {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}}
    (hlin : ∀ x, (Cf x).IsLinear) (B : Set Y) :
    integrate π C Cf B = B ↔ Set.InjOn π B ∧ C.IsAcceptable (π '' B) := by
  rw [integrate_eq_self_iff hlin B]
  exact ⟨fun ⟨hBij, hImg⟩ ↦ ⟨hBij.injOn, hImg.symm⟩,
    fun ⟨hInj, hAcc⟩ ↦ ⟨⟨Set.mapsTo_image π B, hInj, Set.surjOn_image π B⟩, hAcc.symm⟩⟩

/-- Fiber integration preserves substitution unconditionally. -/
theorem IsSubstitutable.integrate {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} (hC : C.IsSubstitutable)
    (hCf : ∀ x, (Cf x).IsSubstitutable) :
    (ChoiceFunction.integrate π C Cf).IsSubstitutable := by
  intro A B hBA b ⟨hbA, hbB⟩
  rw [mem_integrate_iff] at hbA ⊢
  exact ⟨hC (Set.image_mono hBA) ⟨hbA.1, ⟨b, hbB, rfl⟩⟩,
    hCf (π b) (fun _ hy ↦ hBA hy) ⟨hbA.2, hbB⟩⟩

/-- Fiber integration preserves consistency when all fiber choice functions are non-empty-valued. -/
theorem IsConsistent.integrate {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} (hC : C.IsConsistent)
    (hCf : ∀ x, (Cf x).IsConsistent) (hne : ∀ x, (Cf x).IsNonemptyValued) :
    (ChoiceFunction.integrate π C Cf).IsConsistent := by
  intro A B hIntB hBA
  have hBaseEq : C (π '' B) = C (π '' A) :=
    hC (by rw [← image_integrate_eq hne A]; exact Set.image_mono hIntB) (Set.image_mono hBA)
  ext b; simp only [mem_integrate_iff, hBaseEq]
  refine and_congr_right fun hxC ↦ ?_
  rw [hCf (π b) (fun y hy ↦ hIntB ((mem_integrate_iff_of_eq y.2).mpr ⟨hxC, hy⟩))
    (fun _ hy ↦ hBA hy)]

/-- Fiber integration of non-empty-valued Plott choice functions with respect to a Plott base
choice function yields a Plott choice function. -/
theorem IsPlott.integrate {π : Y → X} {C : ChoiceFunction X}
    {Cf : ∀ x : X, ChoiceFunction {y : Y // π y = x}} (hC : C.IsPlott)
    (hCf : ∀ x, (Cf x).IsPlott) (hne : ∀ x, (Cf x).IsNonemptyValued) :
    (ChoiceFunction.integrate π C Cf).IsPlott :=
  ⟨hC.1.integrate (fun x ↦ (hCf x).1) hne, hC.2.integrate (fun x ↦ (hCf x).2)⟩

end Integration

end ChoiceFunction

end Papers.arxiv_2401_00748
