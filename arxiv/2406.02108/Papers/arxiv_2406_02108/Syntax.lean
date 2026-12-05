module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reijo Jaakkola, Antti Kuusisto, Miikka
   Vilander, "Description Complexity of Unary Structures in First-Order Logic with Links to
   Entropy", arXiv:2406.02108v1, https://arxiv.org/abs/2406.02108v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics

/-!
# Unary First-Order Syntax, Structures, Semantics, and Prenex Normal Form

Formalizes the monadic first-order logic syntax, negation normal form, prenex normal form,
structures, and semantics from Section 2 (`sec:preliminaries`) of Jaakkola, Kuusisto, and
Vilander, *Description Complexity of Unary Structures in First-Order Logic with Links to
Entropy* (`arXiv:2406.02108`).

## Main declarations

- `unaryLang`, `UnaryModel`, `holds`, `unaryModelOf`, `unaryStructure_ext`,
  `unaryStructureEquivFun`, `UnaryIso`, `Isomorphic`, `unaryIsoOfEquiv`: monadic first-order
  language and structures.
- `UnaryFormula`, `UnaryFormula.neg`, `UnaryFormula.size`, `UnaryFormula.quantifierCount`,
  `UnaryFormula.quantifierRank`, `UnaryFormula.freeVars`, `UnaryFormula.allVars`,
  `UnaryFormula.IsSentence`, `UnaryFormula.IsQF`, `UnaryFormula.IsPrenex`,
  `UnaryFormula.bigOr`, `UnaryFormula.bigAnd`: NNF formula syntax and structural measures.
- `Interp`, `emptyInterp`, `Interp.update`, `Realize`, `SatSentence`, `realize_neg_iff`,
  `UnaryIso.realize_iff`, `Isomorphic.satSentence_iff`: partial-interpretation semantics and
  isomorphism invariance.
- `UnaryFormula.toFormula`, `realize_toFormula`, `UnaryFormula.toSentence`, `realize_toSentence`:
  translation to Mathlib `FirstOrder.Language.Formula` and `Sentence`.
- `UnaryFormula.freshVar`, `UnaryFormula.renameFree`, `UnaryFormula.prenexAnd`,
  `UnaryFormula.prenexOr`, `UnaryFormula.toPrenex`: size-preserving and
  quantifier-count-preserving prenex normal form conversion.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 2 (`sec:preliminaries`):
  - Unary vocabulary, structures, and isomorphisms: `unaryLang`, `UnaryModel`, `holds`,
    `unaryModelOf`, `UnaryIso`, `Isomorphic`.
  - NNF grammar, quantifier rank, formula size, and prenex form: `UnaryFormula` through
    `UnaryFormula.toPrenex`.
  - Partial interpretations and truth relation: `Interp`, `Realize`, `SatSentence`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02108

open FirstOrder FirstOrder.Language

section LanguageAndModels

/-- Monadic first-order relational language indexed by predicates `τ`. -/
def unaryLang (τ : Type*) : FirstOrder.Language :=
  ⟨fun _ ↦ Empty, fun k ↦ match k with | 1 => τ | _ => PEmpty⟩

instance instIsRelationalUnaryLang (τ : Type*) : (unaryLang τ).IsRelational :=
  fun _ ↦ Empty.instIsEmpty

/-- A `τ`-model of size `n` is a `unaryLang τ`-structure on `Fin n`. -/
abbrev UnaryModel (τ : Type*) (n : ℕ) : Type _ :=
  (unaryLang τ).Structure (Fin n)

/-- Predicate evaluation `a ∈ P^M` in any `unaryLang τ`-structure `S` on `M`. -/
def holds {τ M : Type*} (S : (unaryLang τ).Structure M) (P : τ) (a : M) : Prop :=
  S.RelMap (n := 1) P ![a]

/-- Definitional unfolding of `holds`. -/
lemma holds_def {τ M : Type*} (S : (unaryLang τ).Structure M) (P : τ) (a : M) :
    holds S P a = S.RelMap (n := 1) P ![a] := rfl

/-- Construct a `unaryLang τ`-structure on `M` from a unary relation map `τ → M → Prop`. -/
@[instance_reducible]
def unaryModelOf {τ M : Type*} (pred : τ → M → Prop) : (unaryLang τ).Structure M where
  funMap := fun f _ ↦ Empty.elim f
  RelMap := fun {k} r x ↦ match k, r, x with
    | 0, r, _ => PEmpty.elim r
    | 1, P, x => pred P (x 0)
    | _ + 2, r, _ => PEmpty.elim r

/-- Pointwise evaluation of `unaryModelOf`. -/
@[simp]
theorem holds_unaryModelOf {τ M : Type*} (pred : τ → M → Prop) (P : τ) (a : M) :
    holds (unaryModelOf pred) P a ↔ pred P a :=
  Iff.rfl

/-- Extensionality for `unaryLang τ`-structures. -/
@[ext]
theorem unaryStructure_ext {τ M : Type*} {S S' : (unaryLang τ).Structure M}
    (h : ∀ P : τ, ∀ a : M, holds S P a ↔ holds S' P a) : S = S' := by
  ext k r x
  · exact Empty.elim r
  · cases k with
    | zero => exact PEmpty.elim r
    | succ k => cases k with
      | zero =>
        have hx : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
        rw [hx]
        exact h r (x 0)
      | succ k => exact PEmpty.elim r

/-- Canonical equivalence between `unaryLang τ`-structures on `M` and `τ → M → Prop`. -/
def unaryStructureEquivFun {τ M : Type*} : (unaryLang τ).Structure M ≃ (τ → M → Prop) where
  toFun S P a := holds S P a
  invFun pred := unaryModelOf pred
  left_inv S := by ext P a; rfl
  right_inv _ := rfl

/-- First-order isomorphism between two `unaryLang τ`-structures on `M` and `N`. -/
abbrev UnaryIso {τ M N : Type*} (S : (unaryLang τ).Structure M)
    (T : (unaryLang τ).Structure N) : Type _ :=
  @FirstOrder.Language.Equiv (unaryLang τ) M N S T

/-- Existence of a first-order isomorphism between two `unaryLang τ`-structures. -/
def Isomorphic {τ M N : Type*} (S : (unaryLang τ).Structure M)
    (T : (unaryLang τ).Structure N) : Prop :=
  Nonempty (UnaryIso S T)

/-- Definitional unfolding of `Isomorphic`. -/
lemma isomorphic_def {τ M N : Type*} (S : (unaryLang τ).Structure M)
    (T : (unaryLang τ).Structure N) :
    Isomorphic S T ↔ Nonempty (UnaryIso S T) := Iff.rfl

theorem Isomorphic.refl {τ M : Type*} (S : (unaryLang τ).Structure M) : Isomorphic S S :=
  ⟨@FirstOrder.Language.Equiv.refl (unaryLang τ) M S⟩

theorem Isomorphic.symm {τ M N : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} (h : Isomorphic S T) : Isomorphic T S :=
  let ⟨e⟩ := h
  ⟨@FirstOrder.Language.Equiv.symm (unaryLang τ) M N S T e⟩

theorem Isomorphic.trans {τ M N P : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} {U : (unaryLang τ).Structure P}
    (h₁ : Isomorphic S T) (h₂ : Isomorphic T U) : Isomorphic S U := by
  let _ := S; let _ := T; let _ := U
  rcases h₁ with ⟨e₁⟩; rcases h₂ with ⟨e₂⟩
  exact ⟨e₂.comp e₁⟩

/-- Construct a `UnaryIso` from an `Equiv` preserving `holds`. -/
def unaryIsoOfEquiv {τ M N : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} (e : M ≃ N)
    (he : ∀ P : τ, ∀ a : M, holds T P (e a) ↔ holds S P a) : UnaryIso S T :=
  { e with
    map_fun' := @fun _ f _ ↦ Empty.elim f
    map_rel' := @fun k r x ↦ by
      cases k with
      | zero => exact PEmpty.elim r
      | succ k => cases k with
        | zero =>
          have hx : (e ∘ x) = ![e (x 0)] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
          have hx' : x = ![x 0] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
          change T.RelMap (n := 1) r (e ∘ x) ↔ S.RelMap (n := 1) r x
          rw [hx, hx']
          exact he r (x 0)
        | succ k => exact PEmpty.elim r }

theorem unaryIso_holds {τ M N : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} (e : UnaryIso S T) (P : τ) (a : M) :
    holds T P (e a) ↔ holds S P a := by
  have h := @FirstOrder.Language.Equiv.map_rel (unaryLang τ) M N S T e 1 P ![a]
  have hx : (⇑e ∘ ![a]) = ![e a] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
  change T.RelMap (n := 1) P ![e a] ↔ S.RelMap (n := 1) P ![a]
  rw [← hx]
  exact h

end LanguageAndModels

section SyntaxAndSemantics

/-- First-order formulas over monadic vocabulary `τ` in negation normal form (NNF). -/
inductive UnaryFormula (τ : Type*) : Type _
  | eq (x y : ℕ) : UnaryFormula τ
  | neq (x y : ℕ) : UnaryFormula τ
  | pred (P : τ) (x : ℕ) : UnaryFormula τ
  | npred (P : τ) (x : ℕ) : UnaryFormula τ
  | or (φ ψ : UnaryFormula τ) : UnaryFormula τ
  | and (φ ψ : UnaryFormula τ) : UnaryFormula τ
  | ex (x : ℕ) (φ : UnaryFormula τ) : UnaryFormula τ
  | all (x : ℕ) (φ : UnaryFormula τ) : UnaryFormula τ
  deriving DecidableEq

namespace UnaryFormula

variable {τ : Type*}

/-- Push negation to atomic formulas (NNF dual). -/
@[simp]
def neg : UnaryFormula τ → UnaryFormula τ
  | eq x y => neq x y
  | neq x y => eq x y
  | pred P x => npred P x
  | npred P x => pred P x
  | or φ ψ => and φ.neg ψ.neg
  | and φ ψ => or φ.neg ψ.neg
  | ex x φ => all x φ.neg
  | all x φ => ex x φ.neg

@[simp]
theorem neg_neg (φ : UnaryFormula τ) : φ.neg.neg = φ := by induction φ <;> simp [*]

/-- Size of an NNF formula: number of atoms, conjunctions, disjunctions, and quantifiers. -/
@[simp]
def size : UnaryFormula τ → ℕ
  | eq _ _ | neq _ _ | pred _ _ | npred _ _ => 1
  | or φ ψ | and φ ψ => φ.size + ψ.size + 1
  | ex _ φ | all _ φ => φ.size + 1

@[simp]
theorem size_pos (φ : UnaryFormula τ) : 0 < φ.size := by cases φ <;> simp

@[simp]
theorem size_neg (φ : UnaryFormula τ) : φ.neg.size = φ.size := by induction φ <;> simp [*]

/-- Total number of quantifier occurrences in a formula. -/
@[simp]
def quantifierCount : UnaryFormula τ → ℕ
  | eq _ _ | neq _ _ | pred _ _ | npred _ _ => 0
  | or φ ψ | and φ ψ => φ.quantifierCount + ψ.quantifierCount
  | ex _ φ | all _ φ => φ.quantifierCount + 1

@[simp]
theorem quantifierCount_neg (φ : UnaryFormula τ) : φ.neg.quantifierCount = φ.quantifierCount := by
  induction φ <;> simp [*]

theorem quantifierCount_lt_size (φ : UnaryFormula τ) : φ.quantifierCount < φ.size := by
  induction φ <;> simp <;> lia

/-- Quantifier rank (maximum nesting depth of quantifiers). -/
@[simp]
def quantifierRank : UnaryFormula τ → ℕ
  | eq _ _ | neq _ _ | pred _ _ | npred _ _ => 0
  | or φ ψ | and φ ψ => max φ.quantifierRank ψ.quantifierRank
  | ex _ φ | all _ φ => φ.quantifierRank + 1

@[simp]
theorem quantifierRank_neg (φ : UnaryFormula τ) : φ.neg.quantifierRank = φ.quantifierRank := by
  induction φ <;> simp [*]

theorem quantifierRank_le_quantifierCount (φ : UnaryFormula τ) :
    φ.quantifierRank ≤ φ.quantifierCount := by
  induction φ <;> simp <;> lia

/-- Finset of free variables of a formula. -/
@[simp]
def freeVars : UnaryFormula τ → Finset ℕ
  | eq x y | neq x y => {x, y}
  | pred _ x | npred _ x => {x}
  | or φ ψ | and φ ψ => φ.freeVars ∪ ψ.freeVars
  | ex x φ | all x φ => φ.freeVars.erase x

@[simp]
theorem freeVars_neg (φ : UnaryFormula τ) : φ.neg.freeVars = φ.freeVars := by
  induction φ <;> simp [*]

/-- Finset of all variables (free or bound) appearing in a formula. -/
@[simp]
def allVars : UnaryFormula τ → Finset ℕ
  | eq x y | neq x y => {x, y}
  | pred _ x | npred _ x => {x}
  | or φ ψ | and φ ψ => φ.allVars ∪ ψ.allVars
  | ex x φ | all x φ => insert x φ.allVars

theorem freeVars_subset_allVars (φ : UnaryFormula τ) : φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | eq | neq | pred | npred => exact Finset.Subset.rfl
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  | ex _ _ ih | all _ _ ih =>
    exact (Finset.erase_subset _ _).trans (ih.trans (Finset.subset_insert _ _))

/-- A formula is a sentence when it has no free variables. -/
def IsSentence (φ : UnaryFormula τ) : Prop := φ.freeVars = ∅

lemma isSentence_def (φ : UnaryFormula τ) : φ.IsSentence ↔ φ.freeVars = ∅ := Iff.rfl

@[simp]
theorem isSentence_neg (φ : UnaryFormula τ) : φ.neg.IsSentence ↔ φ.IsSentence := by
  simp [IsSentence]

theorem freeVars_nonempty_of_quantifierRank_zero {φ : UnaryFormula τ}
    (hq : φ.quantifierRank = 0) : φ.freeVars.Nonempty := by
  induction φ with
  | eq x _ | neq x _ | pred _ x | npred _ x => exact ⟨x, by simp⟩
  | or φ _ ih₁ _ | and φ _ ih₁ _ =>
    simp only [quantifierRank, Nat.max_eq_zero_iff] at hq
    exact (ih₁ hq.1).mono Finset.subset_union_left
  | ex | all => simp at hq

theorem quantifierCount_pos_of_isSentence {φ : UnaryFormula τ} (hs : φ.IsSentence) :
    0 < φ.quantifierCount := by
  by_contra h0
  have hr : φ.quantifierRank = 0 := by have := φ.quantifierRank_le_quantifierCount; lia
  have hne := freeVars_nonempty_of_quantifierRank_zero hr
  rw [hs] at hne
  exact Finset.notMem_empty _ hne.choose_spec

theorem two_le_size_of_isSentence {φ : UnaryFormula τ} (hs : φ.IsSentence) : 2 ≤ φ.size := by
  have hq := quantifierCount_pos_of_isSentence hs
  have hqs := φ.quantifierCount_lt_size
  lia

/-- Predicate stating that a formula is quantifier-free. -/
@[simp]
def IsQF : UnaryFormula τ → Prop
  | eq _ _ | neq _ _ | pred _ _ | npred _ _ => True
  | or φ ψ | and φ ψ => φ.IsQF ∧ ψ.IsQF
  | ex _ _ | all _ _ => False

theorem isQF_iff_quantifierCount_eq_zero (φ : UnaryFormula τ) :
    φ.IsQF ↔ φ.quantifierCount = 0 := by induction φ <;> simp [*]

theorem isQF_iff_quantifierRank_eq_zero (φ : UnaryFormula τ) :
    φ.IsQF ↔ φ.quantifierRank = 0 := by induction φ <;> simp [*]

/-- Predicate stating that a formula is in prenex normal form. -/
@[simp]
def IsPrenex : UnaryFormula τ → Prop
  | ex _ φ | all _ φ => φ.IsPrenex
  | φ => φ.IsQF

theorem IsQF.isPrenex {φ : UnaryFormula τ} (h : φ.IsQF) : φ.IsPrenex := by
  cases φ <;> simp_all

/-- Big disjunction over a nonempty-fallback list of formulas. -/
def bigOr (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ) : UnaryFormula τ :=
  match L with
  | [] => dflt
  | [φ] => φ
  | φ :: ψ :: rest => or φ (bigOr (ψ :: rest) dflt)

@[simp]
lemma bigOr_nil (dflt : UnaryFormula τ) : bigOr ([] : List (UnaryFormula τ)) dflt = dflt := rfl

@[simp]
lemma bigOr_singleton (φ dflt : UnaryFormula τ) : bigOr [φ] dflt = φ := rfl

@[simp]
lemma bigOr_cons_cons (φ ψ : UnaryFormula τ) (rest : List (UnaryFormula τ))
    (dflt : UnaryFormula τ) : bigOr (φ :: ψ :: rest) dflt = or φ (bigOr (ψ :: rest) dflt) := rfl

/-- Big conjunction over a nonempty-fallback list of formulas. -/
def bigAnd (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ) : UnaryFormula τ :=
  match L with
  | [] => dflt
  | [φ] => φ
  | φ :: ψ :: rest => and φ (bigAnd (ψ :: rest) dflt)

@[simp]
lemma bigAnd_nil (dflt : UnaryFormula τ) : bigAnd ([] : List (UnaryFormula τ)) dflt = dflt := rfl

@[simp]
lemma bigAnd_singleton (φ dflt : UnaryFormula τ) : bigAnd [φ] dflt = φ := rfl

@[simp]
lemma bigAnd_cons_cons (φ ψ : UnaryFormula τ) (rest : List (UnaryFormula τ))
    (dflt : UnaryFormula τ) : bigAnd (φ :: ψ :: rest) dflt = and φ (bigAnd (ψ :: rest) dflt) := rfl

end UnaryFormula

/-- Partial variable interpretation into domain `M`. -/
abbrev Interp (M : Type*) := ℕ → Option M

/-- The empty partial interpretation. -/
def emptyInterp {M : Type*} : Interp M := fun _ ↦ none

/-- Update a partial interpretation at variable `x` with element `a`. -/
def Interp.update {M : Type*} (s : Interp M) (x : ℕ) (a : M) : Interp M :=
  Function.update s x (some a)

@[simp]
theorem Interp.update_self {M : Type*} (s : Interp M) (x : ℕ) (a : M) :
    s.update x a x = some a := by
  dsimp [Interp.update]; exact Function.update_self x (some a) s

@[simp]
theorem Interp.update_of_ne {M : Type*} (s : Interp M) {x y : ℕ} (h : y ≠ x) (a : M) :
    s.update x a y = s y := by
  dsimp [Interp.update]; exact Function.update_of_ne h (some a) s

/-- Domain of definition of a partial interpretation. -/
def Interp.dom {M : Type*} (s : Interp M) : Set ℕ := { x | (s x).isSome }

@[simp]
theorem Interp.mem_dom_iff {M : Type*} (s : Interp M) (x : ℕ) :
    x ∈ s.dom ↔ (s x).isSome := Iff.rfl

@[simp]
theorem Interp.dom_update {M : Type*} (s : Interp M) (x : ℕ) (a : M) :
    (s.update x a).dom = insert x s.dom := by
  ext y
  by_cases hy : y = x
  · subst hy; simp [Interp.dom]
  · simp [Interp.dom, hy]

/-- Truth relation `(S, s) ⊨ φ` for NNF formulas under partial interpretations `s : Interp M`. -/
def Realize {τ M : Type*} (S : (unaryLang τ).Structure M) :
    Interp M → UnaryFormula τ → Prop
  | s, .eq x y => ∃ a b, s x = some a ∧ s y = some b ∧ a = b
  | s, .neq x y => ∃ a b, s x = some a ∧ s y = some b ∧ a ≠ b
  | s, .pred P x => ∃ a, s x = some a ∧ holds S P a
  | s, .npred P x => ∃ a, s x = some a ∧ ¬ holds S P a
  | s, .or φ ψ => Realize S s φ ∨ Realize S s ψ
  | s, .and φ ψ => Realize S s φ ∧ Realize S s ψ
  | s, .ex x φ => ∃ a : M, Realize S (s.update x a) φ
  | s, .all x φ => ∀ a : M, Realize S (s.update x a) φ

/-- Sentence satisfaction `S ⊨ φ` under the empty partial interpretation. -/
def SatSentence {τ M : Type*} (S : (unaryLang τ).Structure M) (φ : UnaryFormula τ) : Prop :=
  Realize S emptyInterp φ

lemma satSentence_def {τ M : Type*} (S : (unaryLang τ).Structure M) (φ : UnaryFormula τ) :
    SatSentence S φ ↔ Realize S emptyInterp φ := Iff.rfl

@[simp]
theorem realize_or {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (φ ψ : UnaryFormula τ) :
    Realize S s (.or φ ψ) ↔ Realize S s φ ∨ Realize S s ψ := Iff.rfl

@[simp]
theorem realize_and {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (φ ψ : UnaryFormula τ) :
    Realize S s (.and φ ψ) ↔ Realize S s φ ∧ Realize S s ψ := Iff.rfl

@[simp]
theorem realize_ex {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (x : ℕ) (φ : UnaryFormula τ) :
    Realize S s (.ex x φ) ↔ ∃ a : M, Realize S (s.update x a) φ := Iff.rfl

@[simp]
theorem realize_all {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M)
    (x : ℕ) (φ : UnaryFormula τ) :
    Realize S s (.all x φ) ↔ ∀ a : M, Realize S (s.update x a) φ := Iff.rfl

theorem realize_congr {τ M : Type*} (S : (unaryLang τ).Structure M) :
    ∀ (φ : UnaryFormula τ) {s s' : Interp M},
      (∀ x ∈ φ.freeVars, s x = s' x) → (Realize S s φ ↔ Realize S s' φ)
  | .eq x y, s, s', h => by simp [Realize, h x (by simp), h y (by simp)]
  | .neq x y, s, s', h => by simp [Realize, h x (by simp), h y (by simp)]
  | .pred P x, s, s', h => by simp [Realize, h x (by simp)]
  | .npred P x, s, s', h => by simp [Realize, h x (by simp)]
  | .or φ ψ, s, s', h =>
    or_congr (realize_congr S φ fun x hx ↦ h x (by simp [hx]))
      (realize_congr S ψ fun x hx ↦ h x (by simp [hx]))
  | .and φ ψ, s, s', h =>
    and_congr (realize_congr S φ fun x hx ↦ h x (by simp [hx]))
      (realize_congr S ψ fun x hx ↦ h x (by simp [hx]))
  | .ex x φ, s, s', h => exists_congr fun _ ↦ realize_congr S φ fun y hy ↦ by
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, h y (by simp [hy, hyx])]
  | .all x φ, s, s', h => forall_congr' fun _ ↦ realize_congr S φ fun y hy ↦ by
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, h y (by simp [hy, hyx])]

theorem realize_neg_iff {τ M : Type*} (S : (unaryLang τ).Structure M) :
    ∀ (φ : UnaryFormula τ) {s : Interp M},
      (↑φ.freeVars : Set ℕ) ⊆ s.dom → (Realize S s φ.neg ↔ ¬ Realize S s φ)
  | .eq x y, s, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (@h x (by simp))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (@h y (by simp))
    rw [UnaryFormula.neg, Realize, Realize]
    simp only [ha, hb, Option.some.injEq, exists_and_left, exists_eq_left']
  | .neq x y, s, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (@h x (by simp))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (@h y (by simp))
    rw [UnaryFormula.neg, Realize, Realize]
    simp only [ha, hb, Option.some.injEq, exists_and_left, exists_eq_left']
    tauto
  | .pred P x, s, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (@h x (by simp))
    rw [UnaryFormula.neg, Realize, Realize]
    simp only [ha, Option.some.injEq, exists_eq_left']
  | .npred P x, s, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (@h x (by simp))
    rw [UnaryFormula.neg, Realize, Realize]
    simp only [ha, Option.some.injEq, exists_eq_left']
    tauto
  | .or φ ψ, s, h => by
    have h₁ := realize_neg_iff S φ (Set.Subset.trans (Finset.coe_subset.2 (by simp)) h)
    have h₂ := realize_neg_iff S ψ (Set.Subset.trans (Finset.coe_subset.2 (by simp)) h)
    simp [Realize, h₁, h₂, not_or]
  | .and φ ψ, s, h => by
    have h₁ := realize_neg_iff S φ (Set.Subset.trans (Finset.coe_subset.2 (by simp)) h)
    have h₂ := realize_neg_iff S ψ (Set.Subset.trans (Finset.coe_subset.2 (by simp)) h)
    rw [UnaryFormula.neg, realize_or, realize_and, h₁, h₂, not_and_or]
  | .ex x φ, s, h => by
    simp only [UnaryFormula.neg, Realize, not_exists]
    refine forall_congr' fun a ↦ realize_neg_iff S φ fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Interp.dom_update, Set.mem_insert_iff, hyx, false_or]
      exact h (by simp [hy, hyx])
  | .all x φ, s, h => by
    simp only [UnaryFormula.neg, Realize, not_forall]
    refine exists_congr fun a ↦ realize_neg_iff S φ fun y hy ↦ ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Interp.dom_update, Set.mem_insert_iff, hyx, false_or]
      exact h (by simp [hy, hyx])

@[simp]
theorem satSentence_neg_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    {φ : UnaryFormula τ} (hs : φ.IsSentence) :
    SatSentence S φ.neg ↔ ¬ SatSentence S φ :=
  realize_neg_iff S φ (by simp [UnaryFormula.isSentence_def φ |>.1 hs])

theorem realize_bigOr {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (Realize S s (UnaryFormula.bigOr L dflt) ↔ ∃ φ ∈ L, Realize S s φ)
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigOr]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigOr, realize_bigOr S s (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem realize_bigAnd {τ M : Type*} (S : (unaryLang τ).Structure M) (s : Interp M) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (Realize S s (UnaryFormula.bigAnd L dflt) ↔ ∀ φ ∈ L, Realize S s φ)
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigAnd]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigAnd, realize_bigAnd S s (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem freeVars_bigOr {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigOr L dflt).freeVars = L.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigOr]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigOr, freeVars_bigOr (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem freeVars_bigAnd {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigAnd L dflt).freeVars = L.foldr (fun φ acc ↦ φ.freeVars ∪ acc) ∅
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigAnd]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigAnd, freeVars_bigAnd (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem quantifierRank_bigOr {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigOr L dflt).quantifierRank =
        L.foldr (fun φ acc ↦ max φ.quantifierRank acc) 0
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigOr]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigOr, quantifierRank_bigOr (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem quantifierRank_bigAnd {τ : Type*} :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ), L ≠ [] →
      (UnaryFormula.bigAnd L dflt).quantifierRank =
        L.foldr (fun φ acc ↦ max φ.quantifierRank acc) 0
  | [], _, hL => absurd rfl hL
  | [φ], _, _ => by simp [UnaryFormula.bigAnd]
  | φ :: ψ :: rest, dflt, _ => by
    simp [UnaryFormula.bigAnd, quantifierRank_bigAnd (ψ :: rest) dflt (List.cons_ne_nil _ _)]

theorem UnaryIso.realize_iff {τ M N : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} (e : UnaryIso S T) :
    ∀ (φ : UnaryFormula τ) (s : Interp M),
      Realize T (Option.map e ∘ s) φ ↔ Realize S s φ
  | .eq x y, s => ⟨fun ⟨_, _, ha, hb, hab⟩ ↦ by
      dsimp at ha hb
      rcases hx : s x with _ | a₀ <;> rw [hx] at ha <;> cases ha
      rcases hy : s y with _ | b₀ <;> rw [hy] at hb <;> cases hb
      exact ⟨a₀, b₀, hx, hy, e.injective hab⟩,
    fun ⟨a, _, ha, hb, rfl⟩ ↦ ⟨e a, e a, by simp [ha], by simp [hb], rfl⟩⟩
  | .neq x y, s => ⟨fun ⟨_, _, ha, hb, hab⟩ ↦ by
      dsimp at ha hb
      rcases hx : s x with _ | a₀ <;> rw [hx] at ha <;> cases ha
      rcases hy : s y with _ | b₀ <;> rw [hy] at hb <;> cases hb
      exact ⟨a₀, b₀, hx, hy, fun h ↦ hab (congrArg e h)⟩,
    fun ⟨a, b, ha, hb, hab⟩ ↦ ⟨e a, e b, by simp [ha], by simp [hb], fun h ↦ hab (e.injective h)⟩⟩
  | .pred P x, s => ⟨fun ⟨_, ha, hP⟩ ↦ by
      dsimp at ha
      rcases hx : s x with _ | a₀ <;> rw [hx] at ha <;> cases ha
      exact ⟨a₀, hx, (unaryIso_holds e P a₀).1 hP⟩,
    fun ⟨a, ha, hP⟩ ↦ ⟨e a, by simp [ha], (unaryIso_holds e P a).2 hP⟩⟩
  | .npred P x, s => ⟨fun ⟨_, ha, hP⟩ ↦ by
      dsimp at ha
      rcases hx : s x with _ | a₀ <;> rw [hx] at ha <;> cases ha
      exact ⟨a₀, hx, fun h ↦ hP ((unaryIso_holds e P a₀).2 h)⟩,
    fun ⟨a, ha, hP⟩ ↦ ⟨e a, by simp [ha], fun h ↦ hP ((unaryIso_holds e P a).1 h)⟩⟩
  | .or φ ψ, s => or_congr (e.realize_iff φ s) (e.realize_iff ψ s)
  | .and φ ψ, s => and_congr (e.realize_iff φ s) (e.realize_iff ψ s)
  | .ex x φ, s => ⟨fun ⟨b, hb⟩ ↦ ⟨e.symm b, by
      have hupd : Option.map e ∘ s.update x (e.symm b) =
          Interp.update (Option.map e ∘ s) x b := by
        ext y; by_cases hy : y = x <;> simp [Interp.update, hy]
      exact (e.realize_iff φ (s.update x (e.symm b))).1 (hupd ▸ hb)⟩,
    fun ⟨a, ha⟩ ↦ ⟨e a, by
      have hupd : Option.map e ∘ s.update x a = Interp.update (Option.map e ∘ s) x (e a) := by
        ext y; by_cases hy : y = x <;> simp [Interp.update, hy]
      exact hupd ▸ (e.realize_iff φ (s.update x a)).2 ha⟩⟩
  | .all x φ, s => ⟨fun h a ↦ by
      have hupd : Option.map e ∘ s.update x a = Interp.update (Option.map e ∘ s) x (e a) := by
        ext y; by_cases hy : y = x <;> simp [Interp.update, hy]
      exact (e.realize_iff φ (s.update x a)).1 (hupd ▸ h (e a)),
    fun h b ↦ by
      have hupd : Option.map e ∘ s.update x (e.symm b) =
          Interp.update (Option.map e ∘ s) x b := by
        ext y; by_cases hy : y = x <;> simp [Interp.update, hy]
      exact hupd ▸ (e.realize_iff φ (s.update x (e.symm b))).2 (h (e.symm b))⟩

theorem Isomorphic.satSentence_iff {τ M N : Type*} {S : (unaryLang τ).Structure M}
    {T : (unaryLang τ).Structure N} (h : Isomorphic S T) (φ : UnaryFormula τ) :
    SatSentence T φ ↔ SatSentence S φ := by
  rcases h with ⟨e⟩
  have he : Option.map e ∘ (emptyInterp : Interp M) = emptyInterp := by ext; rfl
  simpa [SatSentence, he] using e.realize_iff φ emptyInterp

end SyntaxAndSemantics

section MathlibTranslation

variable {τ : Type*}

private theorem varFinsetLeft_relabel_relabelAux {α β : Type*} [DecidableEq α] [DecidableEq β]
    {n k : ℕ} (g : α → β ⊕ Fin n) (t : (unaryLang τ).Term (α ⊕ Fin k)) :
    (t.relabel (BoundedFormula.relabelAux g k)).varFinsetLeft ⊆
      t.varFinsetLeft.biUnion (fun a ↦ match g a with | Sum.inl b => {b} | Sum.inr _ => ∅) := by
  cases t with
  | var v =>
    rcases v with a | i
    · simp only [Term.relabel, Term.varFinsetLeft, BoundedFormula.relabelAux, Function.comp_apply,
        Sum.map_inl]
      rcases hga : g a with b | j <;> simp [hga]
    · simp [Term.relabel, Term.varFinsetLeft, BoundedFormula.relabelAux]
  | func f _ => exact Empty.elim f

private theorem freeVarFinset_castLE {α : Type*} [DecidableEq α] {m n : ℕ} (h : m ≤ n)
    (φ : (unaryLang τ).BoundedFormula α m) :
    (φ.castLE h).freeVarFinset = φ.freeVarFinset := by
  induction φ generalizing n with
  | falsum => rfl
  | equal t₁ t₂ =>
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var v₁ => cases t₂ with
      | func f _ => exact Empty.elim f
      | var v₂ => rcases v₁ with _ | _ <;> rcases v₂ with _ | _ <;> simp [BoundedFormula.castLE]
  | rel R ts =>
    simp only [BoundedFormula.castLE, BoundedFormula.freeVarFinset]
    refine Finset.biUnion_congr rfl fun i _ ↦ ?_
    cases hts : ts i with
    | func f _ => exact Empty.elim f
    | var v => rw [Function.comp_apply, hts]; rcases v with _ | _ <;> simp
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.castLE, ih₁ h, ih₂ h]
  | all _ ih => simp [BoundedFormula.castLE, ih (Nat.succ_le_succ h)]

private theorem freeVarFinset_relabel_subset {α β : Type*} [DecidableEq α] [DecidableEq β]
    {n k : ℕ} (g : α → β ⊕ Fin n) (φ : (unaryLang τ).BoundedFormula α k) :
    (φ.relabel g).freeVarFinset ⊆
      φ.freeVarFinset.biUnion (fun a ↦ match g a with | Sum.inl b => {b} | Sum.inr _ => ∅) := by
  induction φ with
  | falsum => simp
  | equal t₁ t₂ =>
    intro b hb
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_union, Finset.mem_biUnion] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (varFinsetLeft_relabel_relabelAux g t₁ h)
      exact ⟨a, Or.inl ha, hba⟩
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (varFinsetLeft_relabel_relabelAux g t₂ h)
      exact ⟨a, Or.inr ha, hba⟩
  | rel R ts =>
    intro b hb
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hb ⊢
    rcases hb with ⟨i, hbi⟩
    obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (varFinsetLeft_relabel_relabelAux g (ts i) hbi)
    exact ⟨a, ⟨i, ha⟩, hba⟩
  | imp _ _ ih₁ ih₂ =>
    intro b hb
    simp only [BoundedFormula.relabel_imp, BoundedFormula.freeVarFinset, Finset.mem_union,
      Finset.mem_biUnion] at hb ⊢
    rcases hb with h | h
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (ih₁ h)
      exact ⟨a, Or.inl ha, hba⟩
    · obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.1 (ih₂ h)
      exact ⟨a, Or.inr ha, hba⟩
  | all _ ih =>
    simp only [BoundedFormula.relabel, BoundedFormula.mapTermRel, BoundedFormula.freeVarFinset]
    rw [freeVarFinset_castLE]
    exact ih

/-- Translate a `UnaryFormula τ` into Mathlib's `FirstOrder.Language.Formula` over `ℕ`. -/
def UnaryFormula.toFormula : UnaryFormula τ → (unaryLang τ).Formula ℕ
  | .eq x y => Term.equal (.var x) (.var y)
  | .neq x y => (Term.equal (.var x) (.var y)).not
  | .pred P x => Relations.formula₁ (L := unaryLang τ) P (.var x)
  | .npred P x => (Relations.formula₁ (L := unaryLang τ) P (.var x)).not
  | .or φ ψ => φ.toFormula ⊔ ψ.toFormula
  | .and φ ψ => φ.toFormula ⊓ ψ.toFormula
  | .ex x φ => (BoundedFormula.relabel
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula).ex
  | .all x φ => (BoundedFormula.relabel
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula).all

theorem UnaryFormula.freeVarFinset_toFormula_subset (φ : UnaryFormula τ) :
    φ.toFormula.freeVarFinset ⊆ φ.freeVars := by
  induction φ with
  | eq x y => simp [UnaryFormula.toFormula, Term.equal, Term.bdEqual]
  | neq x y => simp [UnaryFormula.toFormula, Term.equal, Term.bdEqual, BoundedFormula.not]
  | pred P x =>
    intro z hz
    simp only [UnaryFormula.toFormula, Relations.formula₁, Relations.formula,
      Relations.boundedFormula, BoundedFormula.freeVarFinset, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hz
    rcases hz with ⟨i, hi⟩
    rw [Fin.eq_zero i] at hi
    simpa using hi
  | npred P x =>
    intro z hz
    simp only [UnaryFormula.toFormula, BoundedFormula.not, Relations.formula₁, Relations.formula,
      Relations.boundedFormula, BoundedFormula.freeVarFinset, Finset.mem_union,
      Finset.notMem_empty, or_false, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨i, hi⟩
    rw [Fin.eq_zero i] at hi
    simpa using hi
  | or φ ψ ih₁ ih₂ =>
    intro z hz
    change z ∈ (φ.toFormula.not.imp ψ.toFormula).freeVarFinset at hz
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union, Finset.notMem_empty,
      or_false] at hz
    rcases hz with h | h
    · exact Finset.mem_union_left _ (ih₁ h)
    · exact Finset.mem_union_right _ (ih₂ h)
  | and φ ψ ih₁ ih₂ =>
    intro z hz
    change z ∈ ((φ.toFormula.imp ψ.toFormula.not).not).freeVarFinset at hz
    simp only [BoundedFormula.freeVarFinset, Finset.mem_union, Finset.notMem_empty,
      or_false] at hz
    rcases hz with h | h
    · exact Finset.mem_union_left _ (ih₁ h)
    · exact Finset.mem_union_right _ (ih₂ h)
  | ex x φ ih =>
    intro z hz
    simp only [UnaryFormula.toFormula, BoundedFormula.ex, BoundedFormula.not,
      BoundedFormula.freeVarFinset, Finset.union_empty] at hz
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.1 <| freeVarFinset_relabel_subset (τ := τ)
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula hz
    by_cases hvx : v = x
    · simp [hvx] at hzv
    · simp only [hvx, ↓reduceIte, Finset.mem_singleton] at hzv
      subst hzv; exact Finset.mem_erase.2 ⟨hvx, ih hv⟩
  | all x φ ih =>
    intro z hz
    simp only [UnaryFormula.toFormula, BoundedFormula.freeVarFinset] at hz
    obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.1 <| freeVarFinset_relabel_subset (τ := τ)
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula hz
    by_cases hvx : v = x
    · simp [hvx] at hzv
    · simp only [hvx, ↓reduceIte, Finset.mem_singleton] at hzv
      subst hzv; exact Finset.mem_erase.2 ⟨hvx, ih hv⟩

/-- Semantic equivalence between `UnaryFormula.Realize` and Mathlib's `Formula.Realize`. -/
theorem realize_toFormula {M : Type*} (S : (unaryLang τ).Structure M) :
    ∀ (φ : UnaryFormula τ) (s : Interp M) (v : ℕ → M),
      (∀ x ∈ φ.freeVars, s x = some (v x)) →
      (Realize S s φ ↔ @Formula.Realize (unaryLang τ) M S ℕ φ.toFormula v)
  | .eq x y, s, v, h => by
    simp only [Realize, UnaryFormula.toFormula, h x (by simp), h y (by simp),
      Option.some.injEq, Formula.realize_equal, Term.realize_var]
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ by subst ha; subst hb; exact hab,
      fun hab ↦ ⟨v x, v y, rfl, rfl, hab⟩⟩
  | .neq x y, s, v, h => by
    simp only [Realize, UnaryFormula.toFormula, h x (by simp), h y (by simp),
      Option.some.injEq, Formula.realize_not, Formula.realize_equal, Term.realize_var]
    exact ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ by subst ha; subst hb; exact hab,
      fun hab ↦ ⟨v x, v y, rfl, rfl, hab⟩⟩
  | .pred P x, s, v, h => by
    simp only [Realize, UnaryFormula.toFormula, h x (by simp), Option.some.injEq,
      exists_eq_left', holds]
    rw [@Formula.realize_rel₁ (unaryLang τ) M S ℕ v P (Term.var x)]
    simp [Term.realize]
  | .npred P x, s, v, h => by
    simp only [Realize, UnaryFormula.toFormula, h x (by simp), Option.some.injEq,
      exists_eq_left', holds, Formula.realize_not]
    rw [@Formula.realize_rel₁ (unaryLang τ) M S ℕ v P (Term.var x)]
    simp [Term.realize]
  | .or φ ψ, s, v, h => by
    have h₁ := realize_toFormula S φ s v fun x hx ↦ h x (by simp [hx])
    have h₂ := realize_toFormula S ψ s v fun x hx ↦ h x (by simp [hx])
    simp [Realize, UnaryFormula.toFormula, h₁, h₂]
  | .and φ ψ, s, v, h => by
    have h₁ := realize_toFormula S φ s v fun x hx ↦ h x (by simp [hx])
    have h₂ := realize_toFormula S ψ s v fun x hx ↦ h x (by simp [hx])
    simp [Realize, UnaryFormula.toFormula, h₁, h₂]
  | .ex x φ, s, v, h => by
    let _ : (unaryLang τ).Structure M := S
    simp only [Realize, UnaryFormula.toFormula, Formula.Realize, BoundedFormula.realize_ex,
      BoundedFormula.realize_relabel]
    refine exists_congr fun a ↦ ?_
    have hupd := realize_toFormula S φ (s.update x a) (Function.update v x a) fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, h y (by simp [hy, hyx])]
    rw [hupd, Formula.Realize]
    refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ.toFormula) ?_ ?_)
    · ext y; by_cases hyx : y = x
      · subst hyx; simp [Fin.castAdd_zero, Fin.snoc]
      · simp [hyx]
    · ext i; exact Fin.elim0 i
  | .all x φ, s, v, h => by
    let _ : (unaryLang τ).Structure M := S
    simp only [Realize, UnaryFormula.toFormula, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_relabel]
    refine forall_congr' fun a ↦ ?_
    have hupd := realize_toFormula S φ (s.update x a) (Function.update v x a) fun y hy ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, h y (by simp [hy, hyx])]
    rw [hupd, Formula.Realize]
    refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ.toFormula) ?_ ?_)
    · ext y; by_cases hyx : y = x
      · subst hyx; simp [Fin.castAdd_zero, Fin.snoc]
      · simp [hyx]
    · ext i; exact Fin.elim0 i

/-- Translate a sentence `φ : UnaryFormula τ` to a Mathlib `(unaryLang τ).Sentence`. -/
def UnaryFormula.toSentence (φ : UnaryFormula τ) (h : φ.IsSentence) :
    (unaryLang τ).Sentence :=
  φ.toFormula.restrictFreeVar fun x ↦
    (absurd (φ.freeVarFinset_toFormula_subset x.2)
      (by rw [(UnaryFormula.isSentence_def φ).1 h]; simp) : Empty)

/-- `SatSentence S φ` coincides with Mathlib's `Sentence.Realize` on nonempty structures. -/
theorem realize_toSentence {M : Type*} [Nonempty M] (S : (unaryLang τ).Structure M)
    (φ : UnaryFormula τ) (h : φ.IsSentence) :
    SatSentence S φ ↔ @Sentence.Realize (unaryLang τ) M S (φ.toSentence h) := by
  let _ : (unaryLang τ).Structure M := S
  let a₀ : M := Classical.arbitrary M
  have h1 := realize_toFormula S φ emptyInterp (fun _ ↦ a₀) fun x hx ↦
    absurd hx (by rw [(UnaryFormula.isSentence_def φ).1 h]; simp)
  rw [← satSentence_def] at h1
  refine h1.trans ?_
  symm
  change BoundedFormula.Realize (φ.toFormula.restrictFreeVar _) _ _ ↔ _
  exact BoundedFormula.realize_restrictFreeVar (fun _ ↦ a₀) fun y ↦
    absurd (φ.freeVarFinset_toFormula_subset y.2)
      (by rw [(UnaryFormula.isSentence_def φ).1 h]; simp)

end MathlibTranslation

section PrenexNormalForm

namespace UnaryFormula

variable {τ : Type*}

/-- Fresh variable strictly exceeding every element of `S`. -/
def freshVar (S : Finset ℕ) : ℕ :=
  S.sup id + 1

theorem freshVar_notMem (S : Finset ℕ) : freshVar S ∉ S := by
  intro h
  have hle : freshVar S ≤ S.sup id := Finset.le_sup (f := id) h
  dsimp [freshVar] at hle
  lia

/-- Capture-avoiding renaming of a free variable `x` to `z`. -/
def renameFree (x z : ℕ) : UnaryFormula τ → UnaryFormula τ
  | .eq u v => .eq (if u = x then z else u) (if v = x then z else v)
  | .neq u v => .neq (if u = x then z else u) (if v = x then z else v)
  | .pred P u => .pred P (if u = x then z else u)
  | .npred P u => .npred P (if u = x then z else u)
  | .or φ ψ => .or (renameFree x z φ) (renameFree x z ψ)
  | .and φ ψ => .and (renameFree x z φ) (renameFree x z ψ)
  | .ex u φ => if u = x then .ex u φ else .ex u (renameFree x z φ)
  | .all u φ => if u = x then .all u φ else .all u (renameFree x z φ)

@[simp]
theorem size_renameFree (x z : ℕ) : ∀ φ : UnaryFormula τ, (φ.renameFree x z).size = φ.size
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => rfl
  | .or φ ψ | .and φ ψ => by
    simp only [renameFree, size, size_renameFree x z φ, size_renameFree x z ψ]
  | .ex u φ | .all u φ => by
    dsimp only [renameFree]
    split_ifs <;> simp [size_renameFree x z φ]

@[simp]
theorem quantifierCount_renameFree (x z : ℕ) :
    ∀ φ : UnaryFormula τ, (φ.renameFree x z).quantifierCount = φ.quantifierCount
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => rfl
  | .or φ ψ | .and φ ψ => by
    simp only [renameFree, quantifierCount, quantifierCount_renameFree x z φ,
      quantifierCount_renameFree x z ψ]
  | .ex u φ | .all u φ => by
    dsimp only [renameFree]
    split_ifs <;> simp [quantifierCount_renameFree x z φ]

@[simp]
theorem isQF_renameFree (x z : ℕ) : ∀ φ : UnaryFormula τ, (φ.renameFree x z).IsQF ↔ φ.IsQF
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => Iff.rfl
  | .or φ ψ | .and φ ψ => by
    simp only [renameFree, IsQF, isQF_renameFree x z φ, isQF_renameFree x z ψ]
  | .ex u φ | .all u φ => by
    dsimp only [renameFree]
    split_ifs <;> simp

@[simp]
theorem isPrenex_renameFree (x z : ℕ) :
    ∀ φ : UnaryFormula τ, (φ.renameFree x z).IsPrenex ↔ φ.IsPrenex
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => Iff.rfl
  | .or φ ψ | .and φ ψ => by
    dsimp only [renameFree]
    simp only [IsPrenex, IsQF, isQF_renameFree x z φ, isQF_renameFree x z ψ]
  | .ex u φ | .all u φ => by
    dsimp only [renameFree]
    split_ifs <;> simp [isPrenex_renameFree x z φ]

theorem freeVars_renameFree_subset (x z : ℕ) :
    ∀ φ : UnaryFormula τ, (φ.renameFree x z).freeVars ⊆ insert z (φ.freeVars.erase x)
  | .eq u v, w, hw | .neq u v, w, hw => by
    simp only [renameFree, freeVars, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · by_cases hu : u = x <;> simp [hu]
    · by_cases hv : v = x <;> simp [hv]
  | .pred P u, w, hw | .npred P u, w, hw => by
    simp only [renameFree, freeVars, Finset.mem_singleton] at hw
    subst hw; by_cases hu : u = x <;> simp [hu]
  | .or φ ψ, w, hw => by
    simp only [renameFree, freeVars, Finset.mem_union] at hw
    rcases hw with h | h
    · have := freeVars_renameFree_subset x z φ h
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars, Finset.mem_union] at this ⊢
      exact this.imp_right fun ⟨hne, hm⟩ ↦ ⟨hne, Or.inl hm⟩
    · have := freeVars_renameFree_subset x z ψ h
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars, Finset.mem_union] at this ⊢
      exact this.imp_right fun ⟨hne, hm⟩ ↦ ⟨hne, Or.inr hm⟩
  | .and φ ψ, w, hw => by
    simp only [renameFree, freeVars, Finset.mem_union] at hw
    rcases hw with h | h
    · have := freeVars_renameFree_subset x z φ h
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars, Finset.mem_union] at this ⊢
      exact this.imp_right fun ⟨hne, hm⟩ ↦ ⟨hne, Or.inl hm⟩
    · have := freeVars_renameFree_subset x z ψ h
      simp only [Finset.mem_insert, Finset.mem_erase, freeVars, Finset.mem_union] at this ⊢
      exact this.imp_right fun ⟨hne, hm⟩ ↦ ⟨hne, Or.inr hm⟩
  | .ex u φ, w, hw | .all u φ, w, hw => by
    dsimp only [renameFree] at hw
    by_cases hux : u = x
    · subst hux; simp only [↓reduceIte, freeVars, Finset.mem_erase] at hw
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hw.1, Finset.mem_erase.2 hw⟩)
    · simp only [hux, ↓reduceIte, freeVars, Finset.mem_erase] at hw
      rcases Finset.mem_insert.1 (freeVars_renameFree_subset x z φ hw.2) with rfl | h'
      · exact Finset.mem_insert_self _ _
      · have h' := Finset.mem_erase.1 h'
        exact Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨h'.1, Finset.mem_erase.2 ⟨hw.1, h'.2⟩⟩)

private theorem freeVars_renameFree_erase_subset (x z : ℕ) (φ : UnaryFormula τ) :
    (φ.renameFree x z).freeVars.erase z ⊆ φ.freeVars.erase x := fun _ hw ↦
  (Finset.mem_insert.1 (freeVars_renameFree_subset x z φ (Finset.mem_erase.1 hw).2)).resolve_left
    (Finset.mem_erase.1 hw).1

theorem realize_renameFree {M : Type*} (S : (unaryLang τ).Structure M) :
    ∀ (φ : UnaryFormula τ) (x z : ℕ), z ∉ φ.allVars → ∀ (s : Interp M) (a : M),
      Realize S (s.update x a) φ ↔ Realize S (s.update z a) (φ.renameFree x z) := by
  intro φ
  induction φ with
  | eq u v =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hzv : z ≠ v := fun h ↦ hz (by simp [h])
    have hu : (s.update z a) (if u = x then z else u) = (s.update x a) u := by
      by_cases hux : u = x <;> simp [hux, hzu.symm]
    have hv : (s.update z a) (if v = x then z else v) = (s.update x a) v := by
      by_cases hvx : v = x <;> simp [hvx, hzv.symm]
    simp [renameFree, Realize, hu, hv]
  | neq u v =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hzv : z ≠ v := fun h ↦ hz (by simp [h])
    have hu : (s.update z a) (if u = x then z else u) = (s.update x a) u := by
      by_cases hux : u = x <;> simp [hux, hzu.symm]
    have hv : (s.update z a) (if v = x then z else v) = (s.update x a) v := by
      by_cases hvx : v = x <;> simp [hvx, hzv.symm]
    simp [renameFree, Realize, hu, hv]
  | pred P u =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hu : (s.update z a) (if u = x then z else u) = (s.update x a) u := by
      by_cases hux : u = x <;> simp [hux, hzu.symm]
    simp [renameFree, Realize, hu]
  | npred P u =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hu : (s.update z a) (if u = x then z else u) = (s.update x a) u := by
      by_cases hux : u = x <;> simp [hux, hzu.symm]
    simp [renameFree, Realize, hu]
  | or φ ψ ih₁ ih₂ =>
    intro x z hz s a
    exact or_congr (ih₁ x z (fun h ↦ hz (by simp [h])) s a)
      (ih₂ x z (fun h ↦ hz (by simp [h])) s a)
  | and φ ψ ih₁ ih₂ =>
    intro x z hz s a
    exact and_congr (ih₁ x z (fun h ↦ hz (by simp [h])) s a)
      (ih₂ x z (fun h ↦ hz (by simp [h])) s a)
  | ex u φ ih =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hzφ : z ∉ φ.allVars := fun h ↦ hz (by simp [h])
    by_cases hux : u = x
    · subst hux; simp only [renameFree, ↓reduceIte, realize_ex]
      refine exists_congr fun b ↦ realize_congr S φ fun y hy ↦ ?_
      have hyz : y ≠ z := fun h ↦ hzφ (φ.freeVars_subset_allVars (h ▸ hy))
      by_cases hyu : y = u <;> simp [hyu, hyz]
    · simp only [renameFree, hux, ↓reduceIte, realize_ex]
      refine exists_congr fun b ↦ ?_
      rw [Interp.update, Interp.update, Function.update_comm (Ne.symm hux),
        Interp.update, Interp.update, Function.update_comm hzu]
      exact ih x z hzφ (s.update u b) a
  | all u φ ih =>
    intro x z hz s a
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hzφ : z ∉ φ.allVars := fun h ↦ hz (by simp [h])
    by_cases hux : u = x
    · subst hux; simp only [renameFree, ↓reduceIte, realize_all]
      refine forall_congr' fun b ↦ realize_congr S φ fun y hy ↦ ?_
      have hyz : y ≠ z := fun h ↦ hzφ (φ.freeVars_subset_allVars (h ▸ hy))
      by_cases hyu : y = u <;> simp [hyu, hyz]
    · simp only [renameFree, hux, ↓reduceIte, realize_all]
      refine forall_congr' fun b ↦ ?_
      rw [Interp.update, Interp.update, Function.update_comm (Ne.symm hux),
        Interp.update, Interp.update, Function.update_comm hzu]
      exact ih x z hzφ (s.update u b) a

/-- Merge two prenex formulas under conjunction, preserving `size` and `quantifierCount`. -/
def prenexAnd : UnaryFormula τ → UnaryFormula τ → UnaryFormula τ
  | .ex x φ, ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .ex z (prenexAnd (φ.renameFree x z) ψ)
  | .all x φ, ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .all z (prenexAnd (φ.renameFree x z) ψ)
  | φ, .ex y ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .ex z (prenexAnd φ (ψ.renameFree y z))
  | φ, .all y ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .all z (prenexAnd φ (ψ.renameFree y z))
  | φ, ψ => .and φ ψ
termination_by φ ψ => φ.size + ψ.size
decreasing_by all_goals simp [size_renameFree]

/-- Merge two prenex formulas under disjunction, preserving `size` and `quantifierCount`. -/
def prenexOr : UnaryFormula τ → UnaryFormula τ → UnaryFormula τ
  | .ex x φ, ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .ex z (prenexOr (φ.renameFree x z) ψ)
  | .all x φ, ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .all z (prenexOr (φ.renameFree x z) ψ)
  | φ, .ex y ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .ex z (prenexOr φ (ψ.renameFree y z))
  | φ, .all y ψ =>
    let z := freshVar (φ.allVars ∪ ψ.allVars)
    .all z (prenexOr φ (ψ.renameFree y z))
  | φ, ψ => .or φ ψ
termination_by φ ψ => φ.size + ψ.size
decreasing_by all_goals simp [size_renameFree]

theorem isPrenex_prenexAnd : ∀ (φ ψ : UnaryFormula τ),
    φ.IsPrenex → ψ.IsPrenex → (prenexAnd φ ψ).IsPrenex := by
  intro φ ψ hφ hψ
  fun_induction prenexAnd φ ψ with
  | case1 _ _ _ _ ih => exact ih (by simpa [IsPrenex] using hφ) hψ
  | case2 _ _ _ _ ih => exact ih (by simpa [IsPrenex] using hφ) hψ
  | case3 _ _ _ _ _ _ ih => exact ih hφ (by simpa [IsPrenex] using hψ)
  | case4 _ _ _ _ _ _ ih => exact ih hφ (by simpa [IsPrenex] using hψ)
  | case5 φ₁ ψ₁ => exact ⟨by cases φ₁ <;> simp_all, by cases ψ₁ <;> simp_all⟩

theorem isPrenex_prenexOr : ∀ (φ ψ : UnaryFormula τ),
    φ.IsPrenex → ψ.IsPrenex → (prenexOr φ ψ).IsPrenex := by
  intro φ ψ hφ hψ
  fun_induction prenexOr φ ψ with
  | case1 _ _ _ _ ih => exact ih (by simpa [IsPrenex] using hφ) hψ
  | case2 _ _ _ _ ih => exact ih (by simpa [IsPrenex] using hφ) hψ
  | case3 _ _ _ _ _ _ ih => exact ih hφ (by simpa [IsPrenex] using hψ)
  | case4 _ _ _ _ _ _ ih => exact ih hφ (by simpa [IsPrenex] using hψ)
  | case5 φ₁ ψ₁ => exact ⟨by cases φ₁ <;> simp_all, by cases ψ₁ <;> simp_all⟩

theorem size_prenexAnd (φ ψ : UnaryFormula τ) :
    (prenexAnd φ ψ).size = φ.size + ψ.size + 1 := by
  fun_induction prenexAnd φ ψ <;> simp [size_renameFree, *] <;> lia

theorem size_prenexOr (φ ψ : UnaryFormula τ) :
    (prenexOr φ ψ).size = φ.size + ψ.size + 1 := by
  fun_induction prenexOr φ ψ <;> simp [size_renameFree, *] <;> lia

theorem quantifierCount_prenexAnd (φ ψ : UnaryFormula τ) :
    (prenexAnd φ ψ).quantifierCount = φ.quantifierCount + ψ.quantifierCount := by
  fun_induction prenexAnd φ ψ <;> simp [quantifierCount_renameFree, *] <;> lia

theorem quantifierCount_prenexOr (φ ψ : UnaryFormula τ) :
    (prenexOr φ ψ).quantifierCount = φ.quantifierCount + ψ.quantifierCount := by
  fun_induction prenexOr φ ψ <;> simp [quantifierCount_renameFree, *] <;> lia

theorem freeVars_prenexAnd_subset (φ ψ : UnaryFormula τ) :
    (prenexAnd φ ψ).freeVars ⊆ φ.freeVars ∪ ψ.freeVars := by
  fun_induction prenexAnd φ ψ with
  | case1 x φ₁ ψ₁ z ih | case2 x φ₁ ψ₁ z ih =>
    intro w hw; simp only [freeVars, Finset.mem_erase] at hw
    rcases Finset.mem_union.1 (ih hw.2) with h₁ | h₂
    · exact Finset.mem_union_left _
        (freeVars_renameFree_erase_subset x z φ₁ (Finset.mem_erase.2 ⟨hw.1, h₁⟩))
    · exact Finset.mem_union_right _ h₂
  | case3 φ₁ y ψ₁ _ _ z ih | case4 φ₁ y ψ₁ _ _ z ih =>
    intro w hw; simp only [freeVars, Finset.mem_erase] at hw
    rcases Finset.mem_union.1 (ih hw.2) with h₁ | h₂
    · exact Finset.mem_union_left _ h₁
    · exact Finset.mem_union_right _
        (freeVars_renameFree_erase_subset y z ψ₁ (Finset.mem_erase.2 ⟨hw.1, h₂⟩))
  | case5 => exact Finset.Subset.rfl

theorem freeVars_prenexOr_subset (φ ψ : UnaryFormula τ) :
    (prenexOr φ ψ).freeVars ⊆ φ.freeVars ∪ ψ.freeVars := by
  fun_induction prenexOr φ ψ with
  | case1 x φ₁ ψ₁ z ih | case2 x φ₁ ψ₁ z ih =>
    intro w hw; simp only [freeVars, Finset.mem_erase] at hw
    rcases Finset.mem_union.1 (ih hw.2) with h₁ | h₂
    · exact Finset.mem_union_left _
        (freeVars_renameFree_erase_subset x z φ₁ (Finset.mem_erase.2 ⟨hw.1, h₁⟩))
    · exact Finset.mem_union_right _ h₂
  | case3 φ₁ y ψ₁ _ _ z ih | case4 φ₁ y ψ₁ _ _ z ih =>
    intro w hw; simp only [freeVars, Finset.mem_erase] at hw
    rcases Finset.mem_union.1 (ih hw.2) with h₁ | h₂
    · exact Finset.mem_union_left _ h₁
    · exact Finset.mem_union_right _
        (freeVars_renameFree_erase_subset y z ψ₁ (Finset.mem_erase.2 ⟨hw.1, h₂⟩))
  | case5 => exact Finset.Subset.rfl

private theorem realize_congr_fresh {M : Type*} (S : (unaryLang τ).Structure M)
    {ψ : UnaryFormula τ} {z : ℕ} (hz : z ∉ ψ.allVars) (s : Interp M) (a : M) :
    Realize S (s.update z a) ψ ↔ Realize S s ψ :=
  realize_congr S ψ fun y hy ↦ by
    have : y ≠ z := fun h ↦ hz (ψ.freeVars_subset_allVars (h ▸ hy))
    simp [this]

theorem realize_prenexAnd {M : Type*} [Nonempty M] (S : (unaryLang τ).Structure M) :
    ∀ (φ ψ : UnaryFormula τ) (s : Interp M),
      Realize S s (prenexAnd φ ψ) ↔ Realize S s (.and φ ψ) := by
  intro φ ψ s
  fun_induction prenexAnd φ ψ generalizing s with
  | case1 x φ₁ ψ₁ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_ex, realize_and]
    simp_rw [ih (s.update z _), realize_and, ← realize_renameFree S φ₁ x z hzφ s _,
      realize_congr_fresh S hzψ s _]
    exact exists_and_right
  | case2 x φ₁ ψ₁ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_all, realize_and]
    simp_rw [ih (s.update z _), realize_and, ← realize_renameFree S φ₁ x z hzφ s _,
      realize_congr_fresh S hzψ s _]
    exact forall_and.trans (and_congr_right' ⟨fun h ↦ h (Classical.arbitrary M), fun h _ ↦ h⟩)
  | case3 φ₁ y ψ₁ _ _ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_ex, realize_and]
    simp_rw [ih (s.update z _), realize_and, ← realize_renameFree S ψ₁ y z hzψ s _,
      realize_congr_fresh S hzφ s _]
    exact exists_and_left
  | case4 φ₁ y ψ₁ _ _ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_all, realize_and]
    simp_rw [ih (s.update z _), realize_and, ← realize_renameFree S ψ₁ y z hzψ s _,
      realize_congr_fresh S hzφ s _]
    exact forall_and.trans (and_congr_left' ⟨fun h ↦ h (Classical.arbitrary M), fun h _ ↦ h⟩)
  | case5 => rfl

theorem realize_prenexOr {M : Type*} [Nonempty M] (S : (unaryLang τ).Structure M) :
    ∀ (φ ψ : UnaryFormula τ) (s : Interp M),
      Realize S s (prenexOr φ ψ) ↔ Realize S s (.or φ ψ) := by
  intro φ ψ s
  fun_induction prenexOr φ ψ generalizing s with
  | case1 x φ₁ ψ₁ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_ex, realize_or]
    simp_rw [ih (s.update z _), realize_or, ← realize_renameFree S φ₁ x z hzφ s _,
      realize_congr_fresh S hzψ s _]
    exact ⟨fun ⟨a, h⟩ ↦ h.imp (fun h₁ ↦ ⟨a, h₁⟩) id,
      fun h ↦ h.elim (fun ⟨a, h₁⟩ ↦ ⟨a, Or.inl h₁⟩) fun h₂ ↦ ⟨Classical.arbitrary M, Or.inr h₂⟩⟩
  | case2 x φ₁ ψ₁ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_all, realize_or]
    simp_rw [ih (s.update z _), realize_or, ← realize_renameFree S φ₁ x z hzφ s _,
      realize_congr_fresh S hzψ s _]
    exact forall_or_right
  | case3 φ₁ y ψ₁ _ _ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_ex, realize_or]
    simp_rw [ih (s.update z _), realize_or, ← realize_renameFree S ψ₁ y z hzψ s _,
      realize_congr_fresh S hzφ s _]
    exact ⟨fun ⟨a, h⟩ ↦ h.imp id fun h₂ ↦ ⟨a, h₂⟩,
      fun h ↦ h.elim (fun h₁ ↦ ⟨Classical.arbitrary M, Or.inl h₁⟩) fun ⟨a, h₂⟩ ↦ ⟨a, Or.inr h₂⟩⟩
  | case4 φ₁ y ψ₁ _ _ z ih =>
    have hz := freshVar_notMem (φ₁.allVars ∪ ψ₁.allVars)
    have hzφ : z ∉ φ₁.allVars := fun h ↦ hz (Finset.mem_union_left _ h)
    have hzψ : z ∉ ψ₁.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
    simp only [realize_all, realize_or]
    simp_rw [ih (s.update z _), realize_or, ← realize_renameFree S ψ₁ y z hzψ s _,
      realize_congr_fresh S hzφ s _]
    exact forall_or_left
  | case5 => rfl

/-- Prenex normal form transformation preserving formula `size` and `quantifierCount`. -/
def toPrenex : UnaryFormula τ → UnaryFormula τ
  | .or φ ψ => prenexOr φ.toPrenex ψ.toPrenex
  | .and φ ψ => prenexAnd φ.toPrenex ψ.toPrenex
  | .ex x φ => .ex x φ.toPrenex
  | .all x φ => .all x φ.toPrenex
  | φ => φ

theorem isPrenex_toPrenex (φ : UnaryFormula τ) : φ.toPrenex.IsPrenex := by
  induction φ with
  | eq => simp [toPrenex, IsPrenex]
  | neq => simp [toPrenex, IsPrenex]
  | pred => simp [toPrenex, IsPrenex]
  | npred => simp [toPrenex, IsPrenex]
  | or _ _ ih₁ ih₂ => exact isPrenex_prenexOr _ _ ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact isPrenex_prenexAnd _ _ ih₁ ih₂
  | ex _ _ ih => simpa [toPrenex, IsPrenex] using ih
  | all _ _ ih => simpa [toPrenex, IsPrenex] using ih

@[simp]
theorem size_toPrenex (φ : UnaryFormula τ) : φ.toPrenex.size = φ.size := by
  induction φ <;> simp [toPrenex, size_prenexOr, size_prenexAnd, *]

@[simp]
theorem quantifierCount_toPrenex (φ : UnaryFormula τ) :
    φ.toPrenex.quantifierCount = φ.quantifierCount := by
  induction φ <;> simp [toPrenex, quantifierCount_prenexOr, quantifierCount_prenexAnd, *]

theorem freeVars_toPrenex_subset (φ : UnaryFormula τ) : φ.toPrenex.freeVars ⊆ φ.freeVars := by
  induction φ with
  | eq => exact Finset.Subset.rfl
  | neq => exact Finset.Subset.rfl
  | pred => exact Finset.Subset.rfl
  | npred => exact Finset.Subset.rfl
  | or _ _ ih₁ ih₂ =>
    exact (freeVars_prenexOr_subset _ _).trans (Finset.union_subset_union ih₁ ih₂)
  | and _ _ ih₁ ih₂ =>
    exact (freeVars_prenexAnd_subset _ _).trans (Finset.union_subset_union ih₁ ih₂)
  | ex _ _ ih => exact Finset.erase_subset_erase _ ih
  | all _ _ ih => exact Finset.erase_subset_erase _ ih

theorem realize_toPrenex {M : Type*} [Nonempty M] (S : (unaryLang τ).Structure M) :
    ∀ (φ : UnaryFormula τ) (s : Interp M),
      Realize S s φ.toPrenex ↔ Realize S s φ
  | .eq x y, s => Iff.rfl
  | .neq x y, s => Iff.rfl
  | .pred P x, s => Iff.rfl
  | .npred P x, s => Iff.rfl
  | .or φ ψ, s => by
    rw [toPrenex, realize_prenexOr, realize_or, realize_toPrenex S φ s, realize_toPrenex S ψ s]
    rfl
  | .and φ ψ, s => by
    rw [toPrenex, realize_prenexAnd, realize_and, realize_toPrenex S φ s, realize_toPrenex S ψ s]
    rfl
  | .ex x φ, s => by simp [toPrenex, realize_toPrenex S φ]
  | .all x φ, s => by simp [toPrenex, realize_toPrenex S φ]

end UnaryFormula

end PrenexNormalForm

end Papers.arxiv_2406_02108
