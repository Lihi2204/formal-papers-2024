module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Gruszczyński, Zhiguang Zhao, "Hybrid
   logic for strict betweenness", arXiv:2410.20837 (v1), https://arxiv.org/abs/2410.20837v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation

/-!
# Hybrid Logic of Strict Betweenness: Calculus and Soundness

This module formalizes the syntax, Tarskian semantics, Hilbert-style axiomatic system, soundness,
and maximally consistent set theory for the hybrid logic of strict betweenness.

All declarations reside in `namespace Papers.arxiv_2410_20837` and are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_20837

universe u v u' v' w

/-- Formulas of the hybrid betweenness language with propositional variables `P` and nominals
`Ω`. -/
inductive BhFormula (P : Type u) (Ω : Type v) : Type (max u v) where
  | top : BhFormula P Ω
  | var : P → BhFormula P Ω
  | nom : Ω → BhFormula P Ω
  | neg : BhFormula P Ω → BhFormula P Ω
  | and : BhFormula P Ω → BhFormula P Ω → BhFormula P Ω
  | bmod : BhFormula P Ω → BhFormula P Ω → BhFormula P Ω
  | at : Ω → BhFormula P Ω → BhFormula P Ω
  deriving DecidableEq

namespace BhFormula

instance instInhabited (P : Type u) (Ω : Type v) : Inhabited (BhFormula P Ω) := ⟨.top⟩

section Connectives

variable {P : Type u} {Ω : Type v}

/-- Falsum `⊥ := ¬⊤`. -/
def bot : BhFormula P Ω := BhFormula.neg .top
lemma bot_def : (bot : BhFormula P Ω) = BhFormula.neg .top := by rfl

/-- Disjunction `φ ∨ ψ`. -/
def or (φ ψ : BhFormula P Ω) : BhFormula P Ω := BhFormula.neg (φ.neg.and ψ.neg)
lemma or_def (φ ψ : BhFormula P Ω) : φ.or ψ = BhFormula.neg (φ.neg.and ψ.neg) := by rfl

/-- Material implication `φ → ψ`. -/
def imp (φ ψ : BhFormula P Ω) : BhFormula P Ω := BhFormula.neg (φ.and ψ.neg)
lemma imp_def (φ ψ : BhFormula P Ω) : φ.imp ψ = BhFormula.neg (φ.and ψ.neg) := by rfl

/-- Material equivalence `φ ↔ ψ`. -/
def iff (φ ψ : BhFormula P Ω) : BhFormula P Ω := (φ.imp ψ).and (ψ.imp φ)
lemma iff_def (φ ψ : BhFormula P Ω) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := by rfl

/-- Dual binary necessity operator `[B](φ, ψ) := ¬⟨B⟩(¬φ, ¬ψ)`. -/
def nec (φ ψ : BhFormula P Ω) : BhFormula P Ω := BhFormula.neg (φ.neg.bmod ψ.neg)
lemma nec_def (φ ψ : BhFormula P Ω) : nec φ ψ = BhFormula.neg (φ.neg.bmod ψ.neg) := by rfl

/-- Unary convexity modality `C φ := ⟨B⟩(φ, φ)`. -/
def conv (φ : BhFormula P Ω) : BhFormula P Ω := BhFormula.bmod φ φ
lemma conv_def (φ : BhFormula P Ω) : conv φ = BhFormula.bmod φ φ := by rfl

/-- Relative existential modality abbreviation `E φ := ⟨B⟩(φ, ⊤) ∨ φ`. -/
def exAbbr (φ : BhFormula P Ω) : BhFormula P Ω := (BhFormula.bmod φ .top).or φ
lemma exAbbr_def (φ : BhFormula P Ω) : exAbbr φ = (BhFormula.bmod φ .top).or φ := by rfl

/-- Relative universal modality abbreviation `A φ := ¬ E (¬ φ)`. -/
def allAbbr (φ : BhFormula P Ω) : BhFormula P Ω := BhFormula.neg (exAbbr φ.neg)
lemma allAbbr_def (φ : BhFormula P Ω) : allAbbr φ = BhFormula.neg (exAbbr φ.neg) := by rfl

/-- Conjunction of a list of formulas. -/
def conjList : List (BhFormula P Ω) → BhFormula P Ω
  | [] => .top
  | φ :: l => BhFormula.and φ (conjList l)

lemma conjList_def (l : List (BhFormula P Ω)) :
    conjList l = match l with | [] => .top | φ :: tl => BhFormula.and φ (conjList tl) := by
  cases l <;> rfl

@[simp, grind =] theorem conjList_nil : conjList ([] : List (BhFormula P Ω)) = .top := by rfl
@[simp, grind =] theorem conjList_cons (φ : BhFormula P Ω) (l : List (BhFormula P Ω)) :
    conjList (φ :: l) = φ.and (conjList l) := by rfl

end Connectives

section PurityNominalsSubst

variable {P : Type u} {Ω : Type v} {P' : Type u'} {Ω' : Type v'}

/-- Predicate stating that a formula contains no propositional letters. -/
def IsPure : BhFormula P Ω → Prop
  | .top => True | .var _ => False | .nom _ => True
  | .neg φ => φ.IsPure | .and φ ψ => φ.IsPure ∧ ψ.IsPure
  | .bmod φ ψ => φ.IsPure ∧ ψ.IsPure | .at _ φ => φ.IsPure

lemma isPure_def (φ : BhFormula P Ω) :
    φ.IsPure = match φ with
      | .top | .nom _ => True | .var _ => False | .neg ψ | .at _ ψ => ψ.IsPure
      | .and ψ₁ ψ₂ | .bmod ψ₁ ψ₂ => ψ₁.IsPure ∧ ψ₂.IsPure := by
  cases φ <;> rfl

@[simp] theorem isPure_top : (.top : BhFormula P Ω).IsPure := trivial
@[simp] theorem isPure_var (p : P) : ¬ (.var p : BhFormula P Ω).IsPure := id
@[simp] theorem isPure_nom (i : Ω) : (.nom i : BhFormula P Ω).IsPure := trivial
@[simp, grind =] theorem isPure_neg (φ : BhFormula P Ω) : φ.neg.IsPure ↔ φ.IsPure := by rfl
@[simp, grind =] theorem isPure_and (φ ψ : BhFormula P Ω) :
    (φ.and ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rfl
@[simp, grind =] theorem isPure_bmod (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rfl
@[simp, grind =] theorem isPure_at (i : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at i φ).IsPure ↔ φ.IsPure := by rfl
@[simp, grind =] theorem isPure_or (φ ψ : BhFormula P Ω) :
    (φ.or ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rfl
@[simp, grind =] theorem isPure_imp (φ ψ : BhFormula P Ω) :
    (φ.imp ψ).IsPure ↔ φ.IsPure ∧ ψ.IsPure := by rfl
@[simp, grind =] theorem isPure_conv (φ : BhFormula P Ω) :
    (conv φ).IsPure ↔ φ.IsPure := and_self_iff

/-- Predicate stating that nominal `i` occurs in a formula. -/
def occursNom (i : Ω) : BhFormula P Ω → Prop
  | .top | .var _ => False | .nom j => i = j
  | .neg φ => φ.occursNom i
  | .and φ ψ | .bmod φ ψ => φ.occursNom i ∨ ψ.occursNom i
  | .at j φ => i = j ∨ φ.occursNom i

lemma occursNom_def (i : Ω) (φ : BhFormula P Ω) :
    φ.occursNom i = match φ with
      | .top | .var _ => False | .nom j => i = j | .neg ψ => ψ.occursNom i
      | .and ψ₁ ψ₂ | .bmod ψ₁ ψ₂ => ψ₁.occursNom i ∨ ψ₂.occursNom i
      | .at j ψ => i = j ∨ ψ.occursNom i := by
  cases φ <;> rfl

@[simp] theorem not_occursNom_top (i : Ω) : ¬ (.top : BhFormula P Ω).occursNom i := id
@[simp] theorem not_occursNom_var (i : Ω) (p : P) : ¬ (.var p : BhFormula P Ω).occursNom i := id
@[simp, grind =] theorem occursNom_nom (i j : Ω) :
    (.nom j : BhFormula P Ω).occursNom i ↔ i = j := by rfl
@[simp, grind =] theorem occursNom_neg (i : Ω) (φ : BhFormula P Ω) :
    φ.neg.occursNom i ↔ φ.occursNom i := by rfl
@[simp, grind =] theorem occursNom_and (i : Ω) (φ ψ : BhFormula P Ω) :
    (φ.and ψ).occursNom i ↔ φ.occursNom i ∨ ψ.occursNom i := by rfl
@[simp, grind =] theorem occursNom_bmod (i : Ω) (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).occursNom i ↔ φ.occursNom i ∨ ψ.occursNom i := by rfl
@[simp, grind =] theorem occursNom_at (i j : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at j φ).occursNom i ↔ i = j ∨ φ.occursNom i := by rfl

/-- Finite set of nominals occurring in a formula. -/
def nomSet [DecidableEq Ω] : BhFormula P Ω → Finset Ω
  | .top | .var _ => ∅ | .nom j => {j} | .neg φ => φ.nomSet
  | .and φ ψ | .bmod φ ψ => φ.nomSet ∪ ψ.nomSet | .at j φ => insert j φ.nomSet

lemma nomSet_def [DecidableEq Ω] (φ : BhFormula P Ω) :
    φ.nomSet = match φ with
      | .top | .var _ => ∅ | .nom j => {j} | .neg ψ => ψ.nomSet
      | .and ψ₁ ψ₂ | .bmod ψ₁ ψ₂ => ψ₁.nomSet ∪ ψ₂.nomSet
      | .at j ψ => insert j ψ.nomSet := by
  cases φ <;> rfl

@[simp, grind =] theorem mem_nomSet_iff [DecidableEq Ω] {i : Ω} {φ : BhFormula P Ω} :
    i ∈ φ.nomSet ↔ φ.occursNom i := by
  induction φ <;> simp [nomSet, occursNom, *]

/-- Uniform substitution replacing propositional letters by formulas and nominals by nominals. -/
def subst (σP : P → BhFormula P' Ω') (σΩ : Ω → Ω') : BhFormula P Ω → BhFormula P' Ω'
  | .top => .top | .var p => σP p | .nom i => .nom (σΩ i)
  | .neg φ => BhFormula.neg (φ.subst σP σΩ)
  | .and φ ψ => BhFormula.and (φ.subst σP σΩ) (ψ.subst σP σΩ)
  | .bmod φ ψ => BhFormula.bmod (φ.subst σP σΩ) (ψ.subst σP σΩ)
  | .at i φ => BhFormula.at (σΩ i) (φ.subst σP σΩ)

lemma subst_def (σP : P → BhFormula P' Ω') (σΩ : Ω → Ω') (φ : BhFormula P Ω) :
    φ.subst σP σΩ = match φ with
      | .top => .top | .var p => σP p | .nom i => .nom (σΩ i)
      | .neg ψ => BhFormula.neg (ψ.subst σP σΩ)
      | .and ψ₁ ψ₂ => BhFormula.and (ψ₁.subst σP σΩ) (ψ₂.subst σP σΩ)
      | .bmod ψ₁ ψ₂ => BhFormula.bmod (ψ₁.subst σP σΩ) (ψ₂.subst σP σΩ)
      | .at i ψ => BhFormula.at (σΩ i) (ψ.subst σP σΩ) := by
  cases φ <;> rfl

section SubstSimp
variable (σP : P → BhFormula P' Ω') (σΩ : Ω → Ω')
@[simp, grind =] theorem subst_top : (.top : BhFormula P Ω).subst σP σΩ = .top := by rfl
@[simp, grind =] theorem subst_var (p : P) : (.var p : BhFormula P Ω).subst σP σΩ = σP p := by rfl
@[simp, grind =] theorem subst_nom (i : Ω) :
    (.nom i : BhFormula P Ω).subst σP σΩ = .nom (σΩ i) := by rfl
@[simp, grind =] theorem subst_neg (φ : BhFormula P Ω) :
    φ.neg.subst σP σΩ = (φ.subst σP σΩ).neg := by rfl
@[simp, grind =] theorem subst_and (φ ψ : BhFormula P Ω) :
    (φ.and ψ).subst σP σΩ = (φ.subst σP σΩ).and (ψ.subst σP σΩ) := by rfl
@[simp, grind =] theorem subst_bmod (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).subst σP σΩ = (φ.subst σP σΩ).bmod (ψ.subst σP σΩ) := by rfl
@[simp, grind =] theorem subst_at (i : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at i φ).subst σP σΩ = BhFormula.at (σΩ i) (φ.subst σP σΩ) := by rfl
@[simp, grind =] theorem subst_or (φ ψ : BhFormula P Ω) :
    (φ.or ψ).subst σP σΩ = (φ.subst σP σΩ).or (ψ.subst σP σΩ) := by rfl
@[simp, grind =] theorem subst_imp (φ ψ : BhFormula P Ω) :
    (φ.imp ψ).subst σP σΩ = (φ.subst σP σΩ).imp (ψ.subst σP σΩ) := by rfl
@[simp, grind =] theorem subst_conv (φ : BhFormula P Ω) :
    φ.conv.subst σP σΩ = (φ.subst σP σΩ).conv := by rfl
@[simp, grind =] theorem subst_exAbbr (φ : BhFormula P Ω) :
    φ.exAbbr.subst σP σΩ = (φ.subst σP σΩ).exAbbr := by rfl
@[simp, grind =] theorem subst_allAbbr (φ : BhFormula P Ω) :
    φ.allAbbr.subst σP σΩ = (φ.subst σP σΩ).allAbbr := by rfl
end SubstSimp

/-- Renaming of nominals along a map `f : Ω → Ω'`. -/
def mapNom (f : Ω → Ω') (φ : BhFormula P Ω) : BhFormula P Ω' := φ.subst .var f
lemma mapNom_def (f : Ω → Ω') (φ : BhFormula P Ω) : φ.mapNom f = φ.subst .var f := by rfl

@[simp, grind =] theorem mapNom_top (f : Ω → Ω') :
    (.top : BhFormula P Ω).mapNom f = .top := by rfl
@[simp, grind =] theorem mapNom_var (f : Ω → Ω') (p : P) :
    (.var p : BhFormula P Ω).mapNom f = .var p := by rfl
@[simp, grind =] theorem mapNom_nom (f : Ω → Ω') (i : Ω) :
    (.nom i : BhFormula P Ω).mapNom f = .nom (f i) := by rfl
@[simp, grind =] theorem mapNom_neg (f : Ω → Ω') (φ : BhFormula P Ω) :
    φ.neg.mapNom f = (φ.mapNom f).neg := by rfl
@[simp, grind =] theorem mapNom_and (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (φ.and ψ).mapNom f = (φ.mapNom f).and (ψ.mapNom f) := by rfl
@[simp, grind =] theorem mapNom_bmod (f : Ω → Ω') (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).mapNom f = (φ.mapNom f).bmod (ψ.mapNom f) := by rfl
@[simp, grind =] theorem mapNom_at (f : Ω → Ω') (i : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at i φ).mapNom f = BhFormula.at (f i) (φ.mapNom f) := by rfl

theorem IsPure.mapNom {φ : BhFormula P Ω} (hφ : φ.IsPure) (f : Ω → Ω') :
    (φ.mapNom f).IsPure := by
  induction φ with
  | top | nom => simp
  | var => exact False.elim hφ
  | neg _ ih => simp [ih hφ]
  | and _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | bmod _ _ ih₁ ih₂ => simp [ih₁ hφ.1, ih₂ hφ.2]
  | «at» _ _ ih => simp [ih hφ]

end PurityNominalsSubst

section Semantics

variable {P : Type u} {Ω : Type v} {W : Type w}

/-- Tarskian satisfaction of a hybrid betweenness formula on a ternary relation `B`. -/
def Satisfies (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (w : W) : BhFormula P Ω → Prop
  | .top => True | .var p => w ∈ propVal p | .nom i => w = nomVal i
  | .neg φ => ¬ φ.Satisfies B propVal nomVal w
  | .and φ ψ => φ.Satisfies B propVal nomVal w ∧ ψ.Satisfies B propVal nomVal w
  | .bmod φ ψ =>
      ∃ x y : W, φ.Satisfies B propVal nomVal x ∧ ψ.Satisfies B propVal nomVal y ∧ B x w y
  | .at i φ => φ.Satisfies B propVal nomVal (nomVal i)

lemma satisfies_def (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (w : W) (φ : BhFormula P Ω) :
    φ.Satisfies B propVal nomVal w = match φ with
      | .top => True | .var p => w ∈ propVal p | .nom i => w = nomVal i
      | .neg ψ => ¬ ψ.Satisfies B propVal nomVal w
      | .and ψ₁ ψ₂ => ψ₁.Satisfies B propVal nomVal w ∧ ψ₂.Satisfies B propVal nomVal w
      | .bmod ψ₁ ψ₂ =>
          ∃ x y : W, ψ₁.Satisfies B propVal nomVal x ∧ ψ₂.Satisfies B propVal nomVal y ∧ B x w y
      | .at i ψ => ψ.Satisfies B propVal nomVal (nomVal i) := by
  cases φ <;> rfl

section SatSimp
variable {B : W → W → W → Prop} {propVal : P → Set W} {nomVal : Ω → W} {w : W}
@[simp] theorem satisfies_top : (.top : BhFormula P Ω).Satisfies B propVal nomVal w := trivial
@[simp, grind =] theorem satisfies_var (p : P) :
    (.var p : BhFormula P Ω).Satisfies B propVal nomVal w ↔ w ∈ propVal p := by rfl
@[simp, grind =] theorem satisfies_nom (i : Ω) :
    (.nom i : BhFormula P Ω).Satisfies B propVal nomVal w ↔ w = nomVal i := by rfl
@[simp, grind =] theorem satisfies_neg (φ : BhFormula P Ω) :
    φ.neg.Satisfies B propVal nomVal w ↔ ¬ φ.Satisfies B propVal nomVal w := by rfl
@[simp, grind =] theorem satisfies_and (φ ψ : BhFormula P Ω) :
    (φ.and ψ).Satisfies B propVal nomVal w ↔
      φ.Satisfies B propVal nomVal w ∧ ψ.Satisfies B propVal nomVal w := by rfl
@[simp, grind =] theorem satisfies_bmod (φ ψ : BhFormula P Ω) :
    (φ.bmod ψ).Satisfies B propVal nomVal w ↔
      ∃ x y : W, φ.Satisfies B propVal nomVal x ∧ ψ.Satisfies B propVal nomVal y ∧ B x w y := by
  rfl
@[simp, grind =] theorem satisfies_at (i : Ω) (φ : BhFormula P Ω) :
    (BhFormula.at i φ).Satisfies B propVal nomVal w ↔
      φ.Satisfies B propVal nomVal (nomVal i) := by rfl
@[simp] theorem satisfies_bot : ¬ (bot : BhFormula P Ω).Satisfies B propVal nomVal w :=
  fun h ↦ h trivial
@[simp, grind =] theorem satisfies_or (φ ψ : BhFormula P Ω) :
    (φ.or ψ).Satisfies B propVal nomVal w ↔
      φ.Satisfies B propVal nomVal w ∨ ψ.Satisfies B propVal nomVal w := by
  simp only [or_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_imp (φ ψ : BhFormula P Ω) :
    (φ.imp ψ).Satisfies B propVal nomVal w ↔
      (φ.Satisfies B propVal nomVal w → ψ.Satisfies B propVal nomVal w) := by
  simp only [imp_def, satisfies_neg, satisfies_and]; tauto
@[simp, grind =] theorem satisfies_iff (φ ψ : BhFormula P Ω) :
    (φ.iff ψ).Satisfies B propVal nomVal w ↔
      (φ.Satisfies B propVal nomVal w ↔ ψ.Satisfies B propVal nomVal w) := by
  simp only [iff_def, satisfies_and, satisfies_imp]; exact _root_.iff_def.symm
@[simp, grind =] theorem satisfies_nec (φ ψ : BhFormula P Ω) :
    (nec φ ψ).Satisfies B propVal nomVal w ↔
      ∀ x y : W, B x w y → φ.Satisfies B propVal nomVal x ∨ ψ.Satisfies B propVal nomVal y := by
  simp only [nec_def, satisfies_neg, satisfies_bmod]
  exact ⟨fun h x y hb ↦ by_contra fun hxy ↦ h ⟨x, y, fun hx ↦ hxy (Or.inl hx),
    fun hy ↦ hxy (Or.inr hy), hb⟩, fun h ⟨x, y, hx, hy, hb⟩ ↦ (h x y hb).elim hx hy⟩
@[simp, grind =] theorem satisfies_conv (φ : BhFormula P Ω) :
    (conv φ).Satisfies B propVal nomVal w ↔
      ∃ x y : W, φ.Satisfies B propVal nomVal x ∧ φ.Satisfies B propVal nomVal y ∧ B x w y := by
  rfl
@[simp, grind =] theorem satisfies_exAbbr (φ : BhFormula P Ω) :
    (exAbbr φ).Satisfies B propVal nomVal w ↔
      (∃ x y : W, φ.Satisfies B propVal nomVal x ∧ B x w y) ∨ φ.Satisfies B propVal nomVal w := by
  simp [exAbbr_def]
@[simp, grind =] theorem satisfies_allAbbr (φ : BhFormula P Ω) :
    (allAbbr φ).Satisfies B propVal nomVal w ↔
      (∀ x y : W, B x w y → φ.Satisfies B propVal nomVal x) ∧
        φ.Satisfies B propVal nomVal w := by
  simp only [allAbbr_def, satisfies_neg, satisfies_exAbbr]; push Not
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun x y hb ↦ by_contra fun hn ↦ h₁ x y hn hb, h₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun x y hn hb ↦ hn (h₁ x y hb), h₂⟩⟩
end SatSimp

theorem satisfies_subst {P' : Type u'} {Ω' : Type v'} (B : W → W → W → Prop)
    (propVal : P' → Set W) (nomVal : Ω' → W) (w : W)
    (σP : P → BhFormula P' Ω') (σΩ : Ω → Ω') (φ : BhFormula P Ω) :
    (φ.subst σP σΩ).Satisfies B propVal nomVal w ↔
      φ.Satisfies B (fun p ↦ {u | (σP p).Satisfies B propVal nomVal u})
        (fun i ↦ nomVal (σΩ i)) w := by
  induction φ generalizing w with
  | top | var | nom => simp
  | neg _ ih => simp [ih w]
  | and _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
  | bmod _ _ ih₁ ih₂ =>
    simp only [subst_bmod, satisfies_bmod]
    exact ⟨fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ x).mp hx, (ih₂ y).mp hy, hb⟩,
      fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ x).mpr hx, (ih₂ y).mpr hy, hb⟩⟩
  | «at» i _ ih => simp [ih (nomVal (σΩ i))]

theorem satisfies_mapNom {Ω' : Type v'} (B : W → W → W → Prop) (propVal : P → Set W)
    (nomVal : Ω' → W) (w : W) (f : Ω → Ω') (φ : BhFormula P Ω) :
    (φ.mapNom f).Satisfies B propVal nomVal w ↔ φ.Satisfies B propVal (nomVal ∘ f) w := by
  rw [mapNom_def, satisfies_subst]; rfl

theorem satisfies_congr_nomVal (B : W → W → W → Prop) (propVal : P → Set W)
    {nomVal₁ nomVal₂ : Ω → W} (w : W) (φ : BhFormula P Ω)
    (h : ∀ i : Ω, φ.occursNom i → nomVal₁ i = nomVal₂ i) :
    φ.Satisfies B propVal nomVal₁ w ↔ φ.Satisfies B propVal nomVal₂ w := by
  induction φ generalizing w with
  | top | var => simp
  | nom i => simp [h i rfl]
  | neg _ ih => simp [ih w h]
  | and _ _ ih₁ ih₂ =>
    simp [ih₁ w fun i hi ↦ h i (Or.inl hi), ih₂ w fun i hi ↦ h i (Or.inr hi)]
  | bmod _ _ ih₁ ih₂ =>
    simp only [satisfies_bmod]
    exact ⟨fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ x fun i hi ↦ h i (Or.inl hi)).mp hx,
        (ih₂ y fun i hi ↦ h i (Or.inr hi)).mp hy, hb⟩,
      fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ x fun i hi ↦ h i (Or.inl hi)).mpr hx,
        (ih₂ y fun i hi ↦ h i (Or.inr hi)).mpr hy, hb⟩⟩
  | «at» j _ ih =>
    simp only [satisfies_at]; rw [h j (Or.inl rfl)]
    exact ih (nomVal₂ j) fun i hi ↦ h i (Or.inr hi)

theorem IsPure.satisfies_congr_propVal {φ : BhFormula P Ω} (hφ : φ.IsPure)
    (B : W → W → W → Prop) (propVal₁ propVal₂ : P → Set W) (nomVal : Ω → W) (w : W) :
    φ.Satisfies B propVal₁ nomVal w ↔ φ.Satisfies B propVal₂ nomVal w := by
  induction φ generalizing w with
  | top | nom => simp
  | var => exact False.elim hφ
  | neg _ ih => simp [ih hφ w]
  | and _ _ ih₁ ih₂ => simp [ih₁ hφ.1 w, ih₂ hφ.2 w]
  | bmod _ _ ih₁ ih₂ =>
    simp only [satisfies_bmod]
    exact ⟨fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ hφ.1 x).mp hx, (ih₂ hφ.2 y).mp hy, hb⟩,
      fun ⟨x, y, hx, hy, hb⟩ ↦ ⟨x, y, (ih₁ hφ.1 x).mpr hx, (ih₂ hφ.2 y).mpr hy, hb⟩⟩
  | «at» j _ ih => simp [ih hφ (nomVal j)]

/-- A formula is valid in a model if it holds at every world. -/
def ValidInModel (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (φ : BhFormula P Ω) : Prop := ∀ w : W, φ.Satisfies B propVal nomVal w
lemma validInModel_def (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (φ : BhFormula P Ω) :
    φ.ValidInModel B propVal nomVal = ∀ w : W, φ.Satisfies B propVal nomVal w := by rfl
@[simp, grind =] theorem validInModel_iff (B : W → W → W → Prop) (propVal : P → Set W)
    (nomVal : Ω → W) (φ : BhFormula P Ω) :
    φ.ValidInModel B propVal nomVal ↔ ∀ w : W, φ.Satisfies B propVal nomVal w := by rfl

/-- A set of formulas is globally true in a model if every member is valid in that model. -/
def GlobalTrue (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (Γ : Set (BhFormula P Ω)) : Prop := ∀ φ ∈ Γ, φ.ValidInModel B propVal nomVal
lemma globalTrue_def (B : W → W → W → Prop) (propVal : P → Set W) (nomVal : Ω → W)
    (Γ : Set (BhFormula P Ω)) :
    GlobalTrue B propVal nomVal Γ = ∀ φ ∈ Γ, φ.ValidInModel B propVal nomVal := by rfl
@[simp, grind =] theorem globalTrue_iff (B : W → W → W → Prop) (propVal : P → Set W)
    (nomVal : Ω → W) (Γ : Set (BhFormula P Ω)) :
    GlobalTrue B propVal nomVal Γ ↔ ∀ φ ∈ Γ, φ.ValidInModel B propVal nomVal := by rfl

/-- A formula is valid on a ternary frame `B` if it holds in every model based on `B`. -/
def ValidOnFrame (B : W → W → W → Prop) (φ : BhFormula P Ω) : Prop :=
  ∀ (propVal : P → Set W) (nomVal : Ω → W), φ.ValidInModel B propVal nomVal
lemma validOnFrame_def (B : W → W → W → Prop) (φ : BhFormula P Ω) :
    φ.ValidOnFrame B =
      ∀ (propVal : P → Set W) (nomVal : Ω → W), φ.ValidInModel B propVal nomVal := by rfl
@[simp, grind =] theorem validOnFrame_iff (B : W → W → W → Prop) (φ : BhFormula P Ω) :
    φ.ValidOnFrame B ↔
      ∀ (propVal : P → Set W) (nomVal : Ω → W) (w : W), φ.Satisfies B propVal nomVal w := by rfl

end Semantics

section PropositionalTautologies

variable {P : Type u} {Ω : Type v}

/-- Boolean evaluation treating atoms, nominals, `⟨B⟩`, and `@` as propositional variables. -/
def propEval (v : BhFormula P Ω → Prop) : BhFormula P Ω → Prop
  | .top => True | .neg φ => ¬ propEval v φ | .and φ ψ => propEval v φ ∧ propEval v ψ | φ => v φ

lemma propEval_def (v : BhFormula P Ω → Prop) (φ : BhFormula P Ω) :
    propEval v φ = match φ with
      | .top => True | .neg ψ => ¬ propEval v ψ
      | .and ψ₁ ψ₂ => propEval v ψ₁ ∧ propEval v ψ₂ | ψ => v ψ := by
  cases φ <;> rfl

section PropSimp
variable {v : BhFormula P Ω → Prop}
@[simp] theorem propEval_top : propEval v (.top : BhFormula P Ω) := trivial
@[simp, grind =] theorem propEval_var (p : P) :
    propEval v (.var p : BhFormula P Ω) ↔ v (.var p) := by rfl
@[simp, grind =] theorem propEval_nom (i : Ω) :
    propEval v (.nom i : BhFormula P Ω) ↔ v (.nom i) := by rfl
@[simp, grind =] theorem propEval_neg (φ : BhFormula P Ω) :
    propEval v φ.neg ↔ ¬ propEval v φ := by rfl
@[simp, grind =] theorem propEval_and (φ ψ : BhFormula P Ω) :
    propEval v (φ.and ψ) ↔ propEval v φ ∧ propEval v ψ := by rfl
@[simp, grind =] theorem propEval_bmod (φ ψ : BhFormula P Ω) :
    propEval v (φ.bmod ψ) ↔ v (φ.bmod ψ) := by rfl
@[simp, grind =] theorem propEval_at (i : Ω) (φ : BhFormula P Ω) :
    propEval v (BhFormula.at i φ) ↔ v (BhFormula.at i φ) := by rfl
@[simp] theorem propEval_bot : ¬ propEval v (bot : BhFormula P Ω) := fun h ↦ h trivial
@[simp, grind =] theorem propEval_or (φ ψ : BhFormula P Ω) :
    propEval v (φ.or ψ) ↔ propEval v φ ∨ propEval v ψ := by
  simp only [or_def, propEval_neg, propEval_and]; tauto
@[simp, grind =] theorem propEval_imp (φ ψ : BhFormula P Ω) :
    propEval v (φ.imp ψ) ↔ (propEval v φ → propEval v ψ) := by
  simp only [imp_def, propEval_neg, propEval_and]; tauto
@[simp, grind =] theorem propEval_iff (φ ψ : BhFormula P Ω) :
    propEval v (φ.iff ψ) ↔ (propEval v φ ↔ propEval v ψ) := by
  simp only [iff_def, propEval_and, propEval_imp]; exact _root_.iff_def.symm
@[simp, grind =] theorem propEval_conjList (l : List (BhFormula P Ω)) :
    propEval v (conjList l) ↔ ∀ φ ∈ l, propEval v φ := by
  induction l with | nil => simp | cons φ tl ih => simp [ih]
end PropSimp

/-- Classical propositional tautology predicate over the Boolean connectives. -/
def IsPropositionalTautology (φ : BhFormula P Ω) : Prop :=
  ∀ v : BhFormula P Ω → Prop, propEval v φ
lemma isPropositionalTautology_def (φ : BhFormula P Ω) :
    φ.IsPropositionalTautology = ∀ v : BhFormula P Ω → Prop, propEval v φ := by rfl
@[simp, grind =] theorem isPropositionalTautology_iff (φ : BhFormula P Ω) :
    φ.IsPropositionalTautology ↔ ∀ v : BhFormula P Ω → Prop, propEval v φ := by rfl

theorem satisfies_of_isPropositionalTautology {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) (w : W) {φ : BhFormula P Ω}
    (hφ : φ.IsPropositionalTautology) : φ.Satisfies B propVal nomVal w := by
  have hsat : ∀ ψ : BhFormula P Ω,
      propEval (fun χ ↦ χ.Satisfies B propVal nomVal w) ψ ↔ ψ.Satisfies B propVal nomVal w := by
    intro ψ
    induction ψ with
    | top | var | nom | bmod | «at» => rfl
    | neg _ ih => simp [ih]
    | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  exact (hsat φ).mp (hφ _)

theorem IsPropositionalTautology.conjList_imp_of_subset {l₁ l₂ : List (BhFormula P Ω)}
    (hsub : ∀ φ ∈ l₂, φ ∈ l₁) : ((conjList l₁).imp (conjList l₂)).IsPropositionalTautology := by
  intro v; simp only [propEval_imp, propEval_conjList]; exact fun h φ hφ ↦ h φ (hsub φ hφ)

end PropositionalTautologies

section SpecificAxioms

variable {P : Type u} {Ω : Type v}

/-- Pure hybrid axiom `(HB1)` corresponding to strictness. -/
def axHB1 (i j k : Ω) : BhFormula P Ω :=
  (BhFormula.at i (.bmod (.nom j) (.nom k))).imp
    ((BhFormula.at i (.nom j)).neg.and
      ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg))
lemma axHB1_def (i j k : Ω) : (axHB1 i j k : BhFormula P Ω) =
    (BhFormula.at i (.bmod (.nom j) (.nom k))).imp
      ((BhFormula.at i (.nom j)).neg.and
        ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg)) := by rfl

/-- Pure hybrid axiom `(HB2)` corresponding to outer symmetry. -/
def axHB2 (i j : Ω) : BhFormula P Ω :=
  (BhFormula.bmod (.nom i) (.nom j)).imp (.bmod (.nom j) (.nom i))
lemma axHB2_def (i j : Ω) : (axHB2 i j : BhFormula P Ω) =
    (BhFormula.bmod (.nom i) (.nom j)).imp (.bmod (.nom j) (.nom i)) := by rfl

/-- Pure hybrid axiom `(HB3)` corresponding to middle-last asymmetry. -/
def axHB3 (i j k : Ω) : BhFormula P Ω :=
  (BhFormula.at j (.bmod (.nom i) (.nom k))).imp (BhFormula.at k (.bmod (.nom i) (.nom j))).neg
lemma axHB3_def (i j k : Ω) : (axHB3 i j k : BhFormula P Ω) =
    (BhFormula.at j (.bmod (.nom i) (.nom k))).imp
      (BhFormula.at k (.bmod (.nom i) (.nom j))).neg := by rfl

/-- Pure hybrid axiom `(HB4)` corresponding to outer transitivity. -/
def axHB4 (i j k l : Ω) : BhFormula P Ω :=
  ((BhFormula.at j (.bmod (.nom i) (.nom k))).and (BhFormula.at k (.bmod (.nom j) (.nom l)))).imp
    ((BhFormula.at j (.bmod (.nom i) (.nom l))).and (BhFormula.at k (.bmod (.nom i) (.nom l))))
lemma axHB4_def (i j k l : Ω) : (axHB4 i j k l : BhFormula P Ω) =
    ((BhFormula.at j (.bmod (.nom i) (.nom k))).and
      (BhFormula.at k (.bmod (.nom j) (.nom l)))).imp
      ((BhFormula.at j (.bmod (.nom i) (.nom l))).and
        (BhFormula.at k (.bmod (.nom i) (.nom l)))) := by rfl

/-- Pure hybrid axiom `(HB5)` corresponding to inner transitivity. -/
def axHB5 (i j k l : Ω) : BhFormula P Ω :=
  ((BhFormula.at j (.bmod (.nom i) (.nom k))).and (BhFormula.at l (.bmod (.nom i) (.nom j)))).imp
    ((BhFormula.at l (.bmod (.nom i) (.nom k))).and (BhFormula.at j (.bmod (.nom l) (.nom k))))
lemma axHB5_def (i j k l : Ω) : (axHB5 i j k l : BhFormula P Ω) =
    ((BhFormula.at j (.bmod (.nom i) (.nom k))).and
      (BhFormula.at l (.bmod (.nom i) (.nom j)))).imp
      ((BhFormula.at l (.bmod (.nom i) (.nom k))).and
        (BhFormula.at j (.bmod (.nom l) (.nom k)))) := by rfl

/-- Pure hybrid axiom `(HB6)` corresponding to linearity. -/
def axHB6 (i j k : Ω) : BhFormula P Ω :=
  ((BhFormula.at i (.nom j)).neg.and
    ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg)).imp
    ((BhFormula.at j (.bmod (.nom i) (.nom k))).or
      ((BhFormula.at k (.bmod (.nom i) (.nom j))).or (BhFormula.at i (.bmod (.nom j) (.nom k)))))
lemma axHB6_def (i j k : Ω) : (axHB6 i j k : BhFormula P Ω) =
    ((BhFormula.at i (.nom j)).neg.and
      ((BhFormula.at i (.nom k)).neg.and (BhFormula.at k (.nom j)).neg)).imp
      ((BhFormula.at j (.bmod (.nom i) (.nom k))).or
        ((BhFormula.at k (.bmod (.nom i) (.nom j))).or
          (BhFormula.at i (.bmod (.nom j) (.nom k))))) :=
  by rfl

/-- Pure modal axiom `(HB7)` corresponding to unboundedness. -/
def axHB7 : BhFormula P Ω := BhFormula.bmod .top .top
lemma axHB7_def : (axHB7 : BhFormula P Ω) = BhFormula.bmod .top .top := by rfl

/-- Pure hybrid axiom `(HB8')` corresponding to density relative to linear frames. -/
def axHB8' (i j : Ω) : BhFormula P Ω :=
  (BhFormula.bmod (.nom i) (.nom j)).imp (conv (conv ((BhFormula.nom i).or (.nom j))))
lemma axHB8'_def (i j : Ω) : (axHB8' i j : BhFormula P Ω) =
    (BhFormula.bmod (.nom i) (.nom j)).imp (conv (conv ((BhFormula.nom i).or (.nom j)))) := by rfl

/-- Dedekind completeness schema `(D)` instantiated on arbitrary formulas `φ` and `ψ`. -/
def axDFormula (φ ψ : BhFormula P Ω) : BhFormula P Ω :=
  ((exAbbr (conv φ)).and ((exAbbr (conv ψ)).and ((allAbbr ((conv φ).imp φ)).and
    ((allAbbr ((conv ψ).imp ψ)).and (exAbbr (φ.and ψ)).neg)))).imp
    (exAbbr ((φ.bmod ψ).and ((conv φ).neg.and (conv ψ).neg)))
lemma axDFormula_def (φ ψ : BhFormula P Ω) : axDFormula φ ψ =
    ((exAbbr (conv φ)).and ((exAbbr (conv ψ)).and ((allAbbr ((conv φ).imp φ)).and
      ((allAbbr ((conv ψ).imp ψ)).and (exAbbr (φ.and ψ)).neg)))).imp
      (exAbbr ((φ.bmod ψ).and ((conv φ).neg.and (conv ψ).neg))) := by rfl

/-- Dedekind completeness axiom `(D)` for propositional variables `p` and `q`. -/
def axD (p q : P) : BhFormula P Ω := axDFormula (.var p) (.var q)
lemma axD_def (p q : P) : (axD p q : BhFormula P Ω) = axDFormula (.var p) (.var q) := by rfl

@[simp] theorem isPure_axHB1 (i j k : Ω) : (axHB1 i j k : BhFormula P Ω).IsPure := by
  simp [axHB1_def]
@[simp] theorem isPure_axHB2 (i j : Ω) : (axHB2 i j : BhFormula P Ω).IsPure := by simp [axHB2_def]
@[simp] theorem isPure_axHB3 (i j k : Ω) : (axHB3 i j k : BhFormula P Ω).IsPure := by
  simp [axHB3_def]
@[simp] theorem isPure_axHB4 (i j k l : Ω) : (axHB4 i j k l : BhFormula P Ω).IsPure := by
  simp [axHB4_def]
@[simp] theorem isPure_axHB5 (i j k l : Ω) : (axHB5 i j k l : BhFormula P Ω).IsPure := by
  simp [axHB5_def]
@[simp] theorem isPure_axHB6 (i j k : Ω) : (axHB6 i j k : BhFormula P Ω).IsPure := by
  simp [axHB6_def]
@[simp] theorem isPure_axHB7 : (axHB7 : BhFormula P Ω).IsPure := by simp [axHB7_def]
@[simp] theorem isPure_axHB8' (i j : Ω) : (axHB8' i j : BhFormula P Ω).IsPure := by
  simp [axHB8'_def]

end SpecificAxioms

end BhFormula

section ProofSystem

variable {P : Type u} {Ω : Type v}

/-- Hilbert-style proof system for the hybrid logic of strict betweenness with extra axioms
`Ax`. -/
inductive BhDerives (Ax : Set (BhFormula P Ω)) : BhFormula P Ω → Prop where
  | ct {φ : BhFormula P Ω} : φ.IsPropositionalTautology → BhDerives Ax φ
  | dual (φ ψ : BhFormula P Ω) :
      BhDerives Ax ((φ.bmod ψ).neg.iff (BhFormula.nec φ.neg ψ.neg))
  | k1 (φ ψ χ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.nec (φ.imp ψ) χ).imp ((BhFormula.nec φ χ).imp (BhFormula.nec ψ χ)))
  | k2 (χ φ ψ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.nec χ (φ.imp ψ)).imp ((BhFormula.nec χ φ).imp (BhFormula.nec χ ψ)))
  | kAt (i : Ω) (φ ψ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.at i (φ.imp ψ)).imp ((BhFormula.at i φ).imp (BhFormula.at i ψ)))
  | selfdual (i : Ω) (φ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.at i φ).neg.iff (BhFormula.at i φ.neg))
  | ref (i : Ω) : BhDerives Ax (BhFormula.at i (.nom i))
  | intro (i : Ω) (φ : BhFormula P Ω) : BhDerives Ax (((BhFormula.nom i).and φ).imp (.at i φ))
  | back1 (i : Ω) (φ ψ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.bmod (.at i φ) ψ).imp (.at i φ))
  | back2 (i : Ω) (φ ψ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.bmod ψ (.at i φ)).imp (.at i φ))
  | agree (i j : Ω) (φ : BhFormula P Ω) :
      BhDerives Ax ((BhFormula.at i (.at j φ)).imp (.at j φ))
  | sym (i j : Ω) : BhDerives Ax ((BhFormula.at j (.nom i)).imp (.at i (.nom j)))
  | nom (i j : Ω) (φ : BhFormula P Ω) :
      BhDerives Ax (((BhFormula.at i (.nom j)).and (.at j φ)).imp (.at i φ))
  | hb1 (i j k : Ω) : BhDerives Ax (BhFormula.axHB1 i j k)
  | hb2 (i j : Ω) : BhDerives Ax (BhFormula.axHB2 i j)
  | hb3 (i j k : Ω) : BhDerives Ax (BhFormula.axHB3 i j k)
  | hb4 (i j k l : Ω) : BhDerives Ax (BhFormula.axHB4 i j k l)
  | hb5 (i j k l : Ω) : BhDerives Ax (BhFormula.axHB5 i j k l)
  | hb6 (i j k : Ω) : BhDerives Ax (BhFormula.axHB6 i j k)
  | hb7 : BhDerives Ax BhFormula.axHB7
  | hb8' (i j : Ω) : BhDerives Ax (BhFormula.axHB8' i j)
  | extra {φ : BhFormula P Ω} : φ ∈ Ax → BhDerives Ax φ
  | mp {φ ψ : BhFormula P Ω} : BhDerives Ax (φ.imp ψ) → BhDerives Ax φ → BhDerives Ax ψ
  | nec1 {φ : BhFormula P Ω} (ψ : BhFormula P Ω) :
      BhDerives Ax φ → BhDerives Ax (BhFormula.nec φ ψ)
  | nec2 (φ : BhFormula P Ω) {ψ : BhFormula P Ω} :
      BhDerives Ax ψ → BhDerives Ax (BhFormula.nec φ ψ)
  | necAt (i : Ω) {φ : BhFormula P Ω} : BhDerives Ax φ → BhDerives Ax (BhFormula.at i φ)
  | subst {φ : BhFormula P Ω} (σP : P → BhFormula P Ω) (σΩ : Ω → Ω) :
      BhDerives Ax φ → BhDerives Ax (φ.subst σP σΩ)
  | name (i : Ω) {θ : BhFormula P Ω} :
      ¬ θ.occursNom i → BhDerives Ax ((BhFormula.nom i).imp θ) → BhDerives Ax θ
  | paste (i j k : Ω) {φ ψ θ : BhFormula P Ω} :
      i ≠ j → i ≠ k → j ≠ k →
      ¬ φ.occursNom j → ¬ φ.occursNom k → ¬ ψ.occursNom j → ¬ ψ.occursNom k →
      ¬ θ.occursNom j → ¬ θ.occursNom k →
      BhDerives Ax (((BhFormula.at i (.bmod (.nom j) (.nom k))).and
        ((BhFormula.at j φ).and (BhFormula.at k ψ))).imp θ) →
      BhDerives Ax ((BhFormula.at i (.bmod φ ψ)).imp θ)

/-- Empty extra-axiom set for the basic hybrid betweenness logic `Bh`. -/
def BhAx : Set (BhFormula P Ω) := ∅
lemma bhAx_def : (BhAx : Set (BhFormula P Ω)) = ∅ := by rfl

/-- Provability in the basic hybrid betweenness logic `Bh`. -/
def BhProvable (φ : BhFormula P Ω) : Prop := BhDerives (BhAx : Set (BhFormula P Ω)) φ
lemma bhProvable_def (φ : BhFormula P Ω) :
    BhProvable φ = BhDerives (BhAx : Set (BhFormula P Ω)) φ := by rfl
@[simp, grind =] theorem bhProvable_iff (φ : BhFormula P Ω) :
    BhProvable φ ↔ BhDerives (∅ : Set (BhFormula P Ω)) φ := by rfl

/-- Singleton extra-axiom set `{axD p₀ q₀}` for the Dedekind-complete extension `Bh+`. -/
def BhpAx (p₀ q₀ : P) : Set (BhFormula P Ω) := {BhFormula.axD p₀ q₀}
lemma bhpAx_def (p₀ q₀ : P) :
    (BhpAx p₀ q₀ : Set (BhFormula P Ω)) = {BhFormula.axD p₀ q₀} := by rfl

/-- Provability in the Dedekind-complete extension `Bh+` generated by `axD p₀ q₀`. -/
def BhpProvable (p₀ q₀ : P) (φ : BhFormula P Ω) : Prop := BhDerives (BhpAx p₀ q₀) φ
lemma bhpProvable_def (p₀ q₀ : P) (φ : BhFormula P Ω) :
    BhpProvable p₀ q₀ φ = BhDerives (BhpAx p₀ q₀) φ := by rfl
@[simp, grind =] theorem bhpProvable_iff (p₀ q₀ : P) (φ : BhFormula P Ω) :
    BhpProvable p₀ q₀ φ ↔ BhDerives (BhpAx p₀ q₀) φ := by rfl

theorem bhDerives_axDFormula {p₀ q₀ : P} (hpq : p₀ ≠ q₀) (φ ψ : BhFormula P Ω) :
    BhpProvable p₀ q₀ (BhFormula.axDFormula φ ψ) := by
  classical
  let σP : P → BhFormula P Ω := fun r ↦ if r = p₀ then φ else if r = q₀ then ψ else .var r
  have hsub : (BhFormula.axD p₀ q₀ : BhFormula P Ω).subst σP id = BhFormula.axDFormula φ ψ := by
    simp [BhFormula.axD_def, BhFormula.axDFormula_def, σP, hpq.symm]
  rw [bhpProvable_iff, ← hsub]
  exact BhDerives.subst σP id (BhDerives.extra (Set.mem_singleton _))

/-- Soundness of `BhDerives Ax` on any ternary frame validating `(HB1)`–`(HB8')` and `Ax`. -/
theorem BhDerives.validOnFrame_of_sound {W : Type w} (B : W → W → W → Prop)
    {Ax : Set (BhFormula P Ω)}
    (h1 : ∀ i j k : Ω, (BhFormula.axHB1 i j k : BhFormula P Ω).ValidOnFrame B)
    (h2 : ∀ i j : Ω, (BhFormula.axHB2 i j : BhFormula P Ω).ValidOnFrame B)
    (h3 : ∀ i j k : Ω, (BhFormula.axHB3 i j k : BhFormula P Ω).ValidOnFrame B)
    (h4 : ∀ i j k l : Ω, (BhFormula.axHB4 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h5 : ∀ i j k l : Ω, (BhFormula.axHB5 i j k l : BhFormula P Ω).ValidOnFrame B)
    (h6 : ∀ i j k : Ω, (BhFormula.axHB6 i j k : BhFormula P Ω).ValidOnFrame B)
    (h7 : (BhFormula.axHB7 : BhFormula P Ω).ValidOnFrame B)
    (h8 : ∀ i j : Ω, (BhFormula.axHB8' i j : BhFormula P Ω).ValidOnFrame B)
    (hAx : ∀ ψ ∈ Ax, ψ.ValidOnFrame B) {φ : BhFormula P Ω} (hd : BhDerives Ax φ) :
    φ.ValidOnFrame B := by
  classical
  induction hd with
  | ct h => intro pV nV w; exact BhFormula.satisfies_of_isPropositionalTautology B pV nV w h
  | dual φ ψ =>
    intro pV nV w
    simp only [BhFormula.satisfies_iff, BhFormula.satisfies_neg, BhFormula.satisfies_bmod,
      BhFormula.satisfies_nec]
    exact ⟨fun h x y hb ↦ by_contra fun hxy ↦
        h ⟨x, y, not_not.mp (not_or.mp hxy).1, not_not.mp (not_or.mp hxy).2, hb⟩,
      fun h ⟨x, y, hx, hy, hb⟩ ↦ (h x y hb).elim (fun hn ↦ hn hx) (fun hn ↦ hn hy)⟩
  | k1 φ ψ χ =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_nec]
    intro h₁ h₂ x y hb
    rcases h₂ x y hb with hx | hy
    · exact (h₁ x y hb).elim (fun hi ↦ Or.inl (hi hx)) Or.inr
    · exact Or.inr hy
  | k2 χ φ ψ =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_nec]
    intro h₁ h₂ x y hb
    rcases h₂ x y hb with hx | hy
    · exact Or.inl hx
    · exact (h₁ x y hb).elim Or.inl (fun hi ↦ Or.inr (hi hy))
  | kAt i φ ψ =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_at]
    exact fun h₁ h₂ ↦ h₁ h₂
  | selfdual | ref | agree => intro pV nV w; simp
  | intro =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and,
      BhFormula.satisfies_nom, BhFormula.satisfies_at]; rintro ⟨rfl, h⟩; exact h
  | back1 =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bmod,
      BhFormula.satisfies_at]; rintro ⟨_, _, h, _, _⟩; exact h
  | back2 =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_bmod,
      BhFormula.satisfies_at]; rintro ⟨_, _, _, h, _⟩; exact h
  | sym =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_at,
      BhFormula.satisfies_nom]; exact Eq.symm
  | nom =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and,
      BhFormula.satisfies_at, BhFormula.satisfies_nom]; rintro ⟨hij, hφ⟩; rwa [hij]
  | hb1 i j k => exact h1 i j k | hb2 i j => exact h2 i j | hb3 i j k => exact h3 i j k
  | hb4 i j k l => exact h4 i j k l | hb5 i j k l => exact h5 i j k l
  | hb6 i j k => exact h6 i j k | hb7 => exact h7 | hb8' i j => exact h8 i j
  | extra h => exact hAx _ h
  | mp _ _ ih₁ ih₂ =>
    intro pV nV w; exact (BhFormula.satisfies_imp _ _).mp (ih₁ pV nV w) (ih₂ pV nV w)
  | nec1 ψ _ ih =>
    intro pV nV w; simp only [BhFormula.satisfies_nec]; exact fun x _ _ ↦ Or.inl (ih pV nV x)
  | nec2 φ _ ih =>
    intro pV nV w; simp only [BhFormula.satisfies_nec]; exact fun _ y _ ↦ Or.inr (ih pV nV y)
  | necAt i _ ih => intro pV nV w; exact ih pV nV (nV i)
  | subst σP σΩ _ ih => intro pV nV w; rw [BhFormula.satisfies_subst]; exact ih _ _ w
  | name i hnot _ ih =>
    intro pV nV w
    let nV' : Ω → W := fun j ↦ if j = i then w else nV j
    have hsat' := (BhFormula.satisfies_imp _ _).mp (ih pV nV' w)
      ((BhFormula.satisfies_nom _).mpr (by simp [nV']))
    refine (BhFormula.satisfies_congr_nomVal B pV w _ fun j hj ↦ ?_).mp hsat'
    simp [nV', show j ≠ i from fun h ↦ hnot (h ▸ hj)]
  | paste i j k hij hik hjk hjφ hkφ hjψ hkψ hjθ hkθ _ ih =>
    intro pV nV w; simp only [BhFormula.satisfies_imp, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod]; rintro ⟨x, y, hx, hy, hb⟩
    let nV' : Ω → W := fun m ↦ if m = j then x else if m = k then y else nV m
    have hni : nV' i = nV i := by simp [nV', hij, hik]
    have hnj : nV' j = x := by simp [nV']
    have hnk : nV' k = y := by simp [nV', hjk.symm]
    have hcongr : ∀ (χ : BhFormula P Ω) (u : W),
        ¬ χ.occursNom j → ¬ χ.occursNom k →
        (χ.Satisfies B pV nV' u ↔ χ.Satisfies B pV nV u) := by
      intro χ u hnj' hnk'
      refine BhFormula.satisfies_congr_nomVal B pV u χ fun m hm ↦ ?_
      have hmj : m ≠ j := fun h ↦ hnj' (h ▸ hm)
      have hmk : m ≠ k := fun h ↦ hnk' (h ▸ hm)
      dsimp [nV']
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmj),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hmk)]
    rename_i φ' ψ' θ' _
    have hx' : φ'.Satisfies B pV nV' x := (hcongr φ' x hjφ hkφ).mpr hx
    have hy' : ψ'.Satisfies B pV nV' y := (hcongr ψ' y hjψ hkψ).mpr hy
    have hprem := ih pV nV' w
    simp only [BhFormula.satisfies_imp, BhFormula.satisfies_and, BhFormula.satisfies_at,
      BhFormula.satisfies_bmod, BhFormula.satisfies_nom] at hprem
    have hθ' := hprem ⟨⟨x, y, hnj.symm, hnk.symm, hni.symm ▸ hb⟩, hnj.symm ▸ hx', hnk.symm ▸ hy'⟩
    exact (hcongr θ' w hjθ hkθ).mp hθ'

end ProofSystem

section DerivedAndBridge

variable {P : Type u} {Ω : Type v} {Ax : Set (BhFormula P Ω)}

lemma BhDerives.taut_mp {φ ψ : BhFormula P Ω}
    (hφ : BhDerives Ax φ) (ht : (φ.imp ψ).IsPropositionalTautology) : BhDerives Ax ψ :=
  BhDerives.mp (BhDerives.ct ht) hφ

lemma BhDerives.taut_mp₂ {φ₁ φ₂ ψ : BhFormula P Ω}
    (h₁ : BhDerives Ax φ₁) (h₂ : BhDerives Ax φ₂)
    (ht : (φ₁.imp (φ₂.imp ψ)).IsPropositionalTautology) : BhDerives Ax ψ :=
  BhDerives.mp (BhDerives.taut_mp h₁ ht) h₂

lemma BhDerives.and_intro {φ ψ : BhFormula P Ω}
    (hφ : BhDerives Ax φ) (hψ : BhDerives Ax ψ) : BhDerives Ax (φ.and ψ) :=
  BhDerives.taut_mp₂ hφ hψ fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact And.intro

lemma BhDerives.and_left {φ ψ : BhFormula P Ω} (h : BhDerives Ax (φ.and ψ)) : BhDerives Ax φ :=
  BhDerives.taut_mp h fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact fun a ↦ a.1

lemma BhDerives.and_right {φ ψ : BhFormula P Ω} (h : BhDerives Ax (φ.and ψ)) : BhDerives Ax ψ :=
  BhDerives.taut_mp h fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact fun a ↦ a.2

lemma BhDerives.iff_mp {φ ψ : BhFormula P Ω} (h : BhDerives Ax (φ.iff ψ)) :
    BhDerives Ax (φ.imp ψ) :=
  BhDerives.taut_mp h fun v ↦ by simp only [BhFormula.propEval_iff, BhFormula.propEval_imp]
                                 exact fun a ↦ a.1

lemma BhDerives.iff_mpr {φ ψ : BhFormula P Ω} (h : BhDerives Ax (φ.iff ψ)) :
    BhDerives Ax (ψ.imp φ) :=
  BhDerives.taut_mp h fun v ↦ by simp only [BhFormula.propEval_iff, BhFormula.propEval_imp]
                                 exact fun a ↦ a.2

lemma BhDerives.imp_trans {φ ψ χ : BhFormula P Ω}
    (h₁ : BhDerives Ax (φ.imp ψ)) (h₂ : BhDerives Ax (ψ.imp χ)) : BhDerives Ax (φ.imp χ) :=
  BhDerives.taut_mp₂ h₁ h₂ fun v ↦ by
    simp only [BhFormula.propEval_imp]; exact fun f g x ↦ g (f x)

lemma BhDerives.contrapose {φ ψ : BhFormula P Ω}
    (h : BhDerives Ax (φ.imp ψ)) : BhDerives Ax (ψ.neg.imp φ.neg) :=
  BhDerives.taut_mp h fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]; exact fun f hn hp ↦ hn (f hp)

lemma BhDerives.nec_mono_left {φ₁ φ₂ ψ : BhFormula P Ω} (h : BhDerives Ax (φ₁.imp φ₂)) :
    BhDerives Ax ((BhFormula.nec φ₁ ψ).imp (BhFormula.nec φ₂ ψ)) :=
  BhDerives.mp (BhDerives.k1 φ₁ φ₂ ψ) (BhDerives.nec1 ψ h)

lemma BhDerives.nec_mono_right {φ ψ₁ ψ₂ : BhFormula P Ω} (h : BhDerives Ax (ψ₁.imp ψ₂)) :
    BhDerives Ax ((BhFormula.nec φ ψ₁).imp (BhFormula.nec φ ψ₂)) :=
  BhDerives.mp (BhDerives.k2 φ ψ₁ ψ₂) (BhDerives.nec2 φ h)

lemma BhDerives.at_conjList (i : Ω) (l : List (BhFormula P Ω)) :
    BhDerives Ax ((BhFormula.conjList (l.map (BhFormula.at i))).imp
      (BhFormula.at i (BhFormula.conjList l))) := by
  induction l with
  | nil =>
    have htop : BhDerives Ax (BhFormula.at i (.top : BhFormula P Ω)) :=
      BhDerives.necAt i (BhDerives.ct (φ := .top) fun _ ↦ trivial)
    exact BhDerives.taut_mp htop fun v ↦ by
      simp only [List.map_nil, BhFormula.conjList_nil, BhFormula.propEval_imp,
        BhFormula.propEval_top]
      exact fun h _ ↦ h
  | cons φ tl ih =>
    have h1 : BhDerives Ax (BhFormula.at i
        (φ.imp ((BhFormula.conjList tl).imp (φ.and (BhFormula.conjList tl))))) :=
      BhDerives.necAt i (BhDerives.ct fun v ↦ by
        simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact fun a b ↦ ⟨a, b⟩)
    have h2 := BhDerives.mp (BhDerives.kAt i φ _) h1
    have hpair : BhDerives Ax
        ((BhFormula.at i φ).imp ((BhFormula.at i (BhFormula.conjList tl)).imp
          (BhFormula.at i (φ.and (BhFormula.conjList tl))))) :=
      BhDerives.taut_mp₂ h2
        (BhDerives.kAt i (BhFormula.conjList tl) (φ.and (BhFormula.conjList tl)))
        fun v ↦ by simp only [BhFormula.propEval_imp]; exact fun f g a b ↦ g (f a) b
    exact BhDerives.taut_mp₂ hpair ih fun v ↦ by
      simp only [List.map_cons, BhFormula.conjList_cons, BhFormula.propEval_imp,
        BhFormula.propEval_and]
      exact fun hp hi ⟨ha, htl⟩ ↦ hp ha (hi htl)

/-- Syntactic derivation of the `(bridge)` theorem `⟨B⟩(j, k) ∧ @_j φ ∧ @_k ψ → ⟨B⟩(φ, ψ)`. -/
theorem BhDerives.bridge (j k : Ω) (φ ψ : BhFormula P Ω) :
    BhDerives Ax
      (((BhFormula.bmod (.nom j) (.nom k)).and ((BhFormula.at j φ).and (.at k ψ))).imp
        (.bmod φ ψ)) := by
  have hL : BhDerives Ax ((BhFormula.at j φ).imp (φ.neg.imp (BhFormula.nom j).neg)) :=
    BhDerives.taut_mp₂ (BhDerives.intro j φ.neg) (BhDerives.selfdual j φ).iff_mpr fun v ↦ by
      simp only [BhFormula.propEval_imp, BhFormula.propEval_and, BhFormula.propEval_neg]
      exact fun hi hsd hat hnf hj ↦ hsd (hi ⟨hj, hnf⟩) hat
  have hR : BhDerives Ax ((BhFormula.at k ψ).imp (ψ.neg.imp (BhFormula.nom k).neg)) :=
    BhDerives.taut_mp₂ (BhDerives.intro k ψ.neg) (BhDerives.selfdual k ψ).iff_mpr fun v ↦ by
      simp only [BhFormula.propEval_imp, BhFormula.propEval_and, BhFormula.propEval_neg]
      exact fun hi hsd hat hnf hk ↦ hsd (hi ⟨hk, hnf⟩) hat
  have hB1 : BhDerives Ax
      ((BhFormula.at j φ).imp (BhFormula.nec (BhFormula.at j φ) (BhFormula.nom k).neg)) := by
    have h0 : BhDerives Ax ((BhFormula.at j φ).imp
        ((BhFormula.at j φ.neg).bmod (BhFormula.nom k).neg.neg).neg) :=
      BhDerives.imp_trans
        (BhDerives.taut_mp (BhDerives.selfdual j φ).iff_mpr fun v ↦ by
          simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
          exact fun h hp hn ↦ h hn hp)
        (BhDerives.contrapose (BhDerives.back1 j φ.neg (BhFormula.nom k).neg.neg))
    have hm1 : BhDerives Ax ((BhFormula.at j φ.neg).neg.imp (BhFormula.at j φ)) :=
      BhDerives.taut_mp (BhDerives.selfdual j φ).iff_mp fun v ↦ by
        simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
        exact fun h hn ↦ by_contra fun hp ↦ hn (h hp)
    have hm2 : BhDerives Ax ((BhFormula.nom k).neg.neg.neg.imp (BhFormula.nom k).neg) :=
      BhDerives.ct fun v ↦ by simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]; tauto
    have h2 := BhDerives.imp_trans (BhDerives.nec_mono_left hm1) (BhDerives.nec_mono_right hm2)
    exact BhDerives.imp_trans h0 (BhDerives.imp_trans
      (BhDerives.dual (BhFormula.at j φ.neg) (BhFormula.nom k).neg.neg).iff_mp h2)
  have hB2 : BhDerives Ax ((BhFormula.at k ψ).imp (BhFormula.nec φ.neg (BhFormula.at k ψ))) := by
    have h0 : BhDerives Ax ((BhFormula.at k ψ).imp
        (φ.neg.neg.bmod (BhFormula.at k ψ.neg)).neg) :=
      BhDerives.imp_trans
        (BhDerives.taut_mp (BhDerives.selfdual k ψ).iff_mpr fun v ↦ by
          simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
          exact fun h hp hn ↦ h hn hp)
        (BhDerives.contrapose (BhDerives.back2 k ψ.neg φ.neg.neg))
    have hm1 : BhDerives Ax (φ.neg.neg.neg.imp φ.neg) :=
      BhDerives.ct fun v ↦ by simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]; tauto
    have hm2 : BhDerives Ax ((BhFormula.at k ψ.neg).neg.imp (BhFormula.at k ψ)) :=
      BhDerives.taut_mp (BhDerives.selfdual k ψ).iff_mp fun v ↦ by
        simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
        exact fun h hn ↦ by_contra fun hp ↦ hn (h hp)
    have h2 := BhDerives.imp_trans (BhDerives.nec_mono_left hm1) (BhDerives.nec_mono_right hm2)
    exact BhDerives.imp_trans h0 (BhDerives.imp_trans
      (BhDerives.dual φ.neg.neg (BhFormula.at k ψ.neg)).iff_mp h2)
  have hN1 : BhDerives Ax ((BhFormula.at j φ).imp
      ((BhFormula.nec φ.neg (BhFormula.nom k).neg).imp
        (BhFormula.nec (BhFormula.nom j).neg (BhFormula.nom k).neg))) :=
    BhDerives.imp_trans hB1
      (BhDerives.imp_trans
        (BhDerives.mp (BhDerives.k1 (BhFormula.at j φ)
          (φ.neg.imp (BhFormula.nom j).neg) (BhFormula.nom k).neg)
          (BhDerives.nec1 (BhFormula.nom k).neg hL))
        (BhDerives.k1 φ.neg (BhFormula.nom j).neg (BhFormula.nom k).neg))
  have hN2 : BhDerives Ax ((BhFormula.at k ψ).imp
      ((BhFormula.nec φ.neg ψ.neg).imp (BhFormula.nec φ.neg (BhFormula.nom k).neg))) :=
    BhDerives.imp_trans hB2
      (BhDerives.imp_trans
        (BhDerives.mp (BhDerives.k2 φ.neg (BhFormula.at k ψ)
          (ψ.neg.imp (BhFormula.nom k).neg))
          (BhDerives.nec2 φ.neg hR))
        (BhDerives.k2 φ.neg ψ.neg (BhFormula.nom k).neg))
  have hchain : BhDerives Ax ((BhFormula.at j φ).imp ((BhFormula.at k ψ).imp
      ((BhFormula.nec φ.neg ψ.neg).imp
        (BhFormula.nec (BhFormula.nom j).neg (BhFormula.nom k).neg)))) :=
    BhDerives.taut_mp₂ hN1 hN2 fun v ↦ by
      simp only [BhFormula.propEval_imp]
      exact fun f₁ f₂ hj hk h ↦ f₁ hj (f₂ hk h)
  have hdual : BhDerives Ax ((((BhFormula.nec φ.neg ψ.neg).imp
      (BhFormula.nec (BhFormula.nom j).neg (BhFormula.nom k).neg))).imp
      (((BhFormula.nom j).bmod (.nom k)).imp (φ.bmod ψ))) :=
    BhDerives.taut_mp₂ (BhDerives.dual φ ψ).iff_mp (BhDerives.dual (.nom j) (.nom k)).iff_mpr
      fun v ↦ by
        simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
        exact fun d₁ d₂ h hjk ↦ by_contra fun hn ↦ d₂ (h (d₁ hn)) hjk
  exact BhDerives.taut_mp₂ hchain hdual fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]
    exact fun hc hd ⟨hjk, hj, hk⟩ ↦ hd (hc hj hk) hjk

end DerivedAndBridge

section MaxConsistent

variable {P : Type u} {Ω : Type v}

/-- Set derivability from a premise set `Γ` in `BhDerives Ax`. -/
def SetDerives (Ax Γ : Set (BhFormula P Ω)) (φ : BhFormula P Ω) : Prop :=
  ∃ l : List (BhFormula P Ω), (∀ ψ ∈ l, ψ ∈ Γ) ∧ BhDerives Ax ((BhFormula.conjList l).imp φ)
lemma setDerives_def (Ax Γ : Set (BhFormula P Ω)) (φ : BhFormula P Ω) : SetDerives Ax Γ φ =
    ∃ l : List (BhFormula P Ω), (∀ ψ ∈ l, ψ ∈ Γ) ∧
      BhDerives Ax ((BhFormula.conjList l).imp φ) := by rfl
@[simp, grind =] theorem setDerives_iff (Ax Γ : Set (BhFormula P Ω)) (φ : BhFormula P Ω) :
    SetDerives Ax Γ φ ↔ ∃ l : List (BhFormula P Ω),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ BhDerives Ax ((BhFormula.conjList l).imp φ) := by rfl

/-- Consistency of a set of formulas `Γ` relative to `Ax`. -/
def Consistent (Ax Γ : Set (BhFormula P Ω)) : Prop := ¬ SetDerives Ax Γ BhFormula.bot
lemma consistent_def (Ax Γ : Set (BhFormula P Ω)) :
    Consistent Ax Γ = ¬ SetDerives Ax Γ BhFormula.bot := by rfl
@[simp, grind =] theorem consistent_iff (Ax Γ : Set (BhFormula P Ω)) :
    Consistent Ax Γ ↔ ¬ SetDerives Ax Γ BhFormula.bot := by rfl

/-- Maximal consistency of `Γ` relative to `Ax`. -/
def IsMaxConsistent (Ax Γ : Set (BhFormula P Ω)) : Prop :=
  Consistent Ax Γ ∧ ∀ Δ : Set (BhFormula P Ω), Consistent Ax Δ → Γ ⊆ Δ → Δ = Γ
lemma isMaxConsistent_def (Ax Γ : Set (BhFormula P Ω)) : IsMaxConsistent Ax Γ =
    (Consistent Ax Γ ∧ ∀ Δ : Set (BhFormula P Ω), Consistent Ax Δ → Γ ⊆ Δ → Δ = Γ) := by rfl
@[simp, grind =] theorem isMaxConsistent_iff (Ax Γ : Set (BhFormula P Ω)) : IsMaxConsistent Ax Γ ↔
    Consistent Ax Γ ∧ ∀ Δ : Set (BhFormula P Ω), Consistent Ax Δ → Γ ⊆ Δ → Δ = Γ := by rfl

theorem SetDerives.mono {Ax Γ₁ Γ₂ : Set (BhFormula P Ω)} {φ : BhFormula P Ω}
    (hsub : Γ₁ ⊆ Γ₂) (hd : SetDerives Ax Γ₁ φ) : SetDerives Ax Γ₂ φ :=
  let ⟨l, hl, hder⟩ := hd; ⟨l, fun ψ hψ ↦ hsub (hl ψ hψ), hder⟩

theorem Consistent.mono {Ax Γ₁ Γ₂ : Set (BhFormula P Ω)}
    (hsub : Γ₁ ⊆ Γ₂) (hcon : Consistent Ax Γ₂) : Consistent Ax Γ₁ :=
  fun hd ↦ hcon (hd.mono hsub)

theorem SetDerives.of_mem {Ax Γ : Set (BhFormula P Ω)} {φ : BhFormula P Ω} (hφ : φ ∈ Γ) :
    SetDerives Ax Γ φ :=
  ⟨[φ], fun ψ hψ ↦ by simp_all, BhDerives.ct fun v ↦ by simp⟩

theorem SetDerives.of_derives {Ax : Set (BhFormula P Ω)} (Γ : Set (BhFormula P Ω))
    {φ : BhFormula P Ω} (hφ : BhDerives Ax φ) : SetDerives Ax Γ φ :=
  ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), BhDerives.taut_mp hφ fun v ↦ by simp⟩

theorem SetDerives.mp {Ax Γ : Set (BhFormula P Ω)} {φ ψ : BhFormula P Ω}
    (himp : SetDerives Ax Γ (φ.imp ψ)) (hφ : SetDerives Ax Γ φ) : SetDerives Ax Γ ψ := by
  rcases himp with ⟨l₁, hl₁, hd₁⟩; rcases hφ with ⟨l₂, hl₂, hd₂⟩
  refine ⟨l₁ ++ l₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hl₁ χ) (hl₂ χ), ?_⟩
  have hs₁ : BhDerives Ax ((BhFormula.conjList (l₁ ++ l₂)).imp (BhFormula.conjList l₁)) :=
    BhDerives.ct (BhFormula.IsPropositionalTautology.conjList_imp_of_subset
      fun χ hχ ↦ List.mem_append.mpr (Or.inl hχ))
  have hs₂ : BhDerives Ax ((BhFormula.conjList (l₁ ++ l₂)).imp (BhFormula.conjList l₂)) :=
    BhDerives.ct (BhFormula.IsPropositionalTautology.conjList_imp_of_subset
      fun χ hχ ↦ List.mem_append.mpr (Or.inr hχ))
  have h₁ : BhDerives Ax ((BhFormula.conjList (l₁ ++ l₂)).imp (φ.imp ψ)) :=
    BhDerives.taut_mp₂ hs₁ hd₁ fun v ↦ by simp; tauto
  have h₂ : BhDerives Ax ((BhFormula.conjList (l₁ ++ l₂)).imp φ) :=
    BhDerives.taut_mp₂ hs₂ hd₂ fun v ↦ by simp; tauto
  exact BhDerives.taut_mp₂ h₁ h₂ fun v ↦ by simp; tauto

theorem SetDerives.bot_of_neg {Ax Γ : Set (BhFormula P Ω)} {φ : BhFormula P Ω}
    (hneg : SetDerives Ax Γ φ.neg) (hφ : SetDerives Ax Γ φ) :
    SetDerives Ax Γ BhFormula.bot :=
  have himp : BhDerives Ax (φ.neg.imp (φ.imp BhFormula.bot)) :=
    BhDerives.ct fun v ↦ by simp
  ((SetDerives.of_derives Γ himp).mp hneg).mp hφ

theorem setDerives_insert_iff {Ax Γ : Set (BhFormula P Ω)} {φ ψ : BhFormula P Ω} :
    SetDerives Ax (insert φ Γ) ψ ↔ SetDerives Ax Γ (φ.imp ψ) := by
  constructor
  · rintro ⟨l, hl, hd⟩
    have hex : ∀ l : List (BhFormula P Ω), (∀ χ ∈ l, χ ∈ insert φ Γ) →
        ∃ l' : List (BhFormula P Ω), (∀ χ ∈ l', χ ∈ Γ) ∧
          ((φ.and (BhFormula.conjList l')).imp
            (BhFormula.conjList l)).IsPropositionalTautology := by
      intro l hl
      induction l with
      | nil => exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), fun v ↦ by simp⟩
      | cons χ tl ih =>
        rcases ih (fun a ha ↦ hl a (List.mem_cons_of_mem χ ha)) with ⟨l', hl', ht⟩
        rcases hl χ List.mem_cons_self with rfl | hχ
        · refine ⟨l', hl', fun v ↦ ?_⟩
          have htv := ht v
          simp only [BhFormula.propEval_imp, BhFormula.propEval_and,
            BhFormula.propEval_conjList] at htv ⊢
          exact fun h a ha ↦ (List.mem_cons.mp ha).elim (fun e ↦ e ▸ h.1) (htv h a)
        · refine ⟨χ :: l', fun a ha ↦ (List.mem_cons.mp ha).elim (fun e ↦ e ▸ hχ) (hl' a),
            fun v ↦ ?_⟩
          have htv := ht v
          simp only [BhFormula.propEval_imp, BhFormula.propEval_and,
            BhFormula.propEval_conjList] at htv ⊢
          exact fun ⟨hp, hcl⟩ a ha ↦ (List.mem_cons.mp ha).elim
            (fun e ↦ e ▸ hcl χ List.mem_cons_self)
            (htv ⟨hp, fun b hb ↦ hcl b (List.mem_cons_of_mem χ hb)⟩ a)
    rcases hex l hl with ⟨l', hl', ht⟩
    exact ⟨l', hl', BhDerives.taut_mp₂ (BhDerives.ct ht) hd fun v ↦ by simp; tauto⟩
  · intro hd
    exact (hd.mono (Set.subset_insert φ Γ)).mp (SetDerives.of_mem (Set.mem_insert φ Γ))

theorem consistent_insert_iff {Ax Γ : Set (BhFormula P Ω)} {φ : BhFormula P Ω} :
    Consistent Ax (insert φ Γ) ↔ ¬ SetDerives Ax Γ φ.neg := by
  rw [consistent_iff, setDerives_insert_iff]
  refine not_congr ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · exact (SetDerives.of_derives Γ (BhDerives.ct fun v ↦ by simp)).mp hd
  · exact (SetDerives.of_derives Γ (BhDerives.ct fun v ↦ by simp)).mp hd

theorem IsMaxConsistent.consistent {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ) :
    Consistent Ax Γ := h.1
theorem IsMaxConsistent.maximal {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    {Δ : Set (BhFormula P Ω)} (hcon : Consistent Ax Δ) (hsub : Γ ⊆ Δ) : Δ = Γ := h.2 Δ hcon hsub

theorem IsMaxConsistent.mem_of_consistent_insert {Ax Γ : Set (BhFormula P Ω)}
    (h : IsMaxConsistent Ax Γ) {φ : BhFormula P Ω} (hcon : Consistent Ax (insert φ Γ)) :
    φ ∈ Γ :=
  h.maximal hcon (Set.subset_insert φ Γ) ▸ Set.mem_insert φ Γ

theorem IsMaxConsistent.mem_of_setDerives {Ax Γ : Set (BhFormula P Ω)}
    (h : IsMaxConsistent Ax Γ) {φ : BhFormula P Ω} (hd : SetDerives Ax Γ φ) : φ ∈ Γ :=
  h.mem_of_consistent_insert
    (consistent_insert_iff.mpr fun hneg ↦ h.consistent (hneg.bot_of_neg hd))

theorem IsMaxConsistent.mem_of_derives {Ax Γ : Set (BhFormula P Ω)}
    (h : IsMaxConsistent Ax Γ) {φ : BhFormula P Ω} (hd : BhDerives Ax φ) : φ ∈ Γ :=
  h.mem_of_setDerives (SetDerives.of_derives Γ hd)

theorem IsMaxConsistent.top_mem {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ) :
    (.top : BhFormula P Ω) ∈ Γ :=
  h.mem_of_derives (BhDerives.ct fun _ ↦ trivial)

theorem IsMaxConsistent.bot_notMem {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ) :
    (BhFormula.bot : BhFormula P Ω) ∉ Γ := fun hb ↦ h.consistent (SetDerives.of_mem hb)

theorem IsMaxConsistent.mp {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    {φ ψ : BhFormula P Ω} (himp : φ.imp ψ ∈ Γ) (hφ : φ ∈ Γ) : ψ ∈ Γ :=
  h.mem_of_setDerives ((SetDerives.of_mem himp).mp (SetDerives.of_mem hφ))

theorem IsMaxConsistent.neg_mem_iff {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    (φ : BhFormula P Ω) : φ.neg ∈ Γ ↔ φ ∉ Γ := by
  refine ⟨fun hn hp ↦ h.bot_notMem (h.mem_of_setDerives
    ((SetDerives.of_mem hn).bot_of_neg (SetDerives.of_mem hp))), fun hp ↦ by_contra fun hn ↦ ?_⟩
  exact hp (h.mem_of_consistent_insert
    (consistent_insert_iff.mpr fun hd ↦ hn (h.mem_of_setDerives hd)))

theorem IsMaxConsistent.and_mem_iff {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    (φ ψ : BhFormula P Ω) : (φ.and ψ) ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  have h1 : BhDerives Ax ((φ.and ψ).imp φ) := BhDerives.ct fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact fun a ↦ a.1
  have h2 : BhDerives Ax ((φ.and ψ).imp ψ) := BhDerives.ct fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact fun a ↦ a.2
  have h3 : BhDerives Ax (φ.imp (ψ.imp (φ.and ψ))) := BhDerives.ct fun v ↦ by
    simp only [BhFormula.propEval_imp, BhFormula.propEval_and]; exact And.intro
  exact ⟨fun hand ↦ ⟨h.mp (h.mem_of_derives h1) hand, h.mp (h.mem_of_derives h2) hand⟩,
    fun ⟨hφ, hψ⟩ ↦ h.mp (h.mp (h.mem_of_derives h3) hφ) hψ⟩

theorem IsMaxConsistent.or_mem_iff {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    (φ ψ : BhFormula P Ω) : φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ := by
  simp only [BhFormula.or_def, h.neg_mem_iff, h.and_mem_iff]; tauto

theorem IsMaxConsistent.imp_mem_iff {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    (φ ψ : BhFormula P Ω) : φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  simp only [BhFormula.imp_def, h.neg_mem_iff, h.and_mem_iff]; tauto

theorem IsMaxConsistent.iff_mem_iff {Ax Γ : Set (BhFormula P Ω)} (h : IsMaxConsistent Ax Γ)
    (φ ψ : BhFormula P Ω) : φ.iff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  simp only [BhFormula.iff_def, h.and_mem_iff, h.imp_mem_iff]; exact _root_.iff_def.symm

theorem IsMaxConsistent.consistent_insert_iff {Ax Γ : Set (BhFormula P Ω)}
    (h : IsMaxConsistent Ax Γ) (φ : BhFormula P Ω) : Consistent Ax (insert φ Γ) ↔ φ ∈ Γ :=
  ⟨h.mem_of_consistent_insert, fun hφ ↦ by rw [Set.insert_eq_of_mem hφ]; exact h.consistent⟩

theorem isMaxConsistent_of_neg_mem {Ax Γ : Set (BhFormula P Ω)}
    (hcon : Consistent Ax Γ) (htot : ∀ φ : BhFormula P Ω, φ ∈ Γ ∨ φ.neg ∈ Γ) :
    IsMaxConsistent Ax Γ := by
  refine ⟨hcon, fun Δ hΔ hsub ↦ Set.Subset.antisymm (fun φ hφ ↦ ?_) hsub⟩
  rcases htot φ with hmem | hneg
  · exact hmem
  · exact False.elim (hΔ ((SetDerives.of_mem (hsub hneg)).bot_of_neg (SetDerives.of_mem hφ)))

end MaxConsistent

section NamedModelAndYield

variable {P : Type u} {Ω : Type v}

/-- A model is named if every world is the denotation of some nominal. -/
def IsNamedModel {W : Type w} (nomVal : Ω → W) : Prop := ∀ w : W, ∃ i : Ω, nomVal i = w
lemma isNamedModel_def {W : Type w} (nomVal : Ω → W) :
    IsNamedModel nomVal = ∀ w : W, ∃ i : Ω, nomVal i = w := by rfl
@[simp, grind =] theorem isNamedModel_iff {W : Type w} (nomVal : Ω → W) :
    IsNamedModel nomVal ↔ ∀ w : W, ∃ i : Ω, nomVal i = w := by rfl

/-- A pure instance of a pure formula `φ` obtained by uniformly renaming nominals. -/
def IsPureInstance (φ ψ : BhFormula P Ω) : Prop := φ.IsPure ∧ ∃ f : Ω → Ω, ψ = φ.mapNom f
lemma isPureInstance_def (φ ψ : BhFormula P Ω) :
    IsPureInstance φ ψ = (φ.IsPure ∧ ∃ f : Ω → Ω, ψ = φ.mapNom f) := by rfl
@[simp, grind =] theorem isPureInstance_iff (φ ψ : BhFormula P Ω) :
    IsPureInstance φ ψ ↔ φ.IsPure ∧ ∃ f : Ω → Ω, ψ = φ.mapNom f := by rfl

/-- Named models lift global truth of all pure instances of a pure formula to frame
validity. -/
theorem validOnFrame_of_namedModel {W : Type w} (B : W → W → W → Prop)
    (propVal : P → Set W) (nomVal : Ω → W) (hnamed : IsNamedModel nomVal)
    {φ : BhFormula P Ω} (hpure : φ.IsPure)
    (hinst : ∀ ψ : BhFormula P Ω, IsPureInstance φ ψ → ψ.ValidInModel B propVal nomVal) :
    φ.ValidOnFrame B := by
  classical
  intro propVal' nomVal' w
  let f : Ω → Ω := fun i ↦ (hnamed (nomVal' i)).choose
  have hf : nomVal ∘ f = nomVal' := funext fun i ↦ (hnamed (nomVal' i)).choose_spec
  have hvalid := hinst (φ.mapNom f) ⟨hpure, f, rfl⟩ w
  rw [BhFormula.satisfies_mapNom, hf] at hvalid
  exact (hpure.satisfies_congr_propVal B propVal propVal' nomVal' w).mp hvalid

/-- Named set `{φ | @_i φ ∈ Γ}` yielded by a set `Γ` at nominal `i`. -/
def yieldedSet (Γ : Set (BhFormula P Ω)) (i : Ω) : Set (BhFormula P Ω) :=
  {φ : BhFormula P Ω | BhFormula.at i φ ∈ Γ}
lemma yieldedSet_def (Γ : Set (BhFormula P Ω)) (i : Ω) :
    yieldedSet Γ i = {φ : BhFormula P Ω | BhFormula.at i φ ∈ Γ} := by rfl
@[simp, grind =] theorem mem_yieldedSet_iff {Γ : Set (BhFormula P Ω)} {i : Ω}
    {φ : BhFormula P Ω} :
    φ ∈ yieldedSet Γ i ↔ BhFormula.at i φ ∈ Γ := by rfl

lemma yieldedSet_mem_of_setDerives {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    {i : Ω} {φ : BhFormula P Ω} (hd : SetDerives Ax (yieldedSet Γ i) φ) :
    φ ∈ yieldedSet Γ i := by
  rcases hd with ⟨l, hl, hder⟩
  have h2 := BhDerives.mp (BhDerives.kAt i (BhFormula.conjList l) φ) (BhDerives.necAt i hder)
  have h3 : BhDerives Ax ((BhFormula.conjList (l.map (BhFormula.at i))).imp
      (BhFormula.at i φ)) :=
    BhDerives.taut_mp₂ (BhDerives.at_conjList i l) h2 fun v ↦ by simp; tauto
  refine hΓ.mem_of_setDerives ⟨l.map (BhFormula.at i), fun ψ hψ ↦ ?_, h3⟩
  rcases List.mem_map.mp hψ with ⟨χ, hχ, rfl⟩; exact hl χ hχ

/-- Every yielded set of a maximally consistent set is maximally consistent. -/
theorem yieldedSet_isMaxConsistent {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (i : Ω) : IsMaxConsistent Ax (yieldedSet Γ i) := by
  refine isMaxConsistent_of_neg_mem ?_ fun φ ↦ ?_
  · intro hbot
    have h1 := yieldedSet_mem_of_setDerives hΓ hbot
    have h2 : BhDerives Ax ((BhFormula.at i BhFormula.bot).imp (BhFormula.at i .top).neg) := by
      rw [BhFormula.bot_def]
      exact (BhDerives.selfdual i .top).iff_mpr
    have h3 : BhDerives Ax (BhFormula.at i (.top : BhFormula P Ω)) :=
      BhDerives.necAt i (BhDerives.ct (φ := .top) fun _ ↦ trivial)
    exact ((hΓ.neg_mem_iff _).mp (hΓ.mp (hΓ.mem_of_derives h2) h1)) (hΓ.mem_of_derives h3)
  · by_cases hmem : BhFormula.at i φ ∈ Γ
    · exact Or.inl hmem
    · right
      have hn : (BhFormula.at i φ).neg ∈ Γ := (hΓ.neg_mem_iff _).mpr hmem
      exact hΓ.mp (hΓ.mem_of_derives (BhDerives.selfdual i φ).iff_mp) hn

/-- Nominal `i` belongs to the yielded set `yieldedSet Γ i` for any maximally consistent `Γ`. -/
theorem nom_mem_yieldedSet {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ) (i : Ω) :
    BhFormula.nom i ∈ yieldedSet Γ i :=
  hΓ.mem_of_derives (BhDerives.ref i)

/-- If nominal `i` belongs to `yieldedSet Γ j`, then `yieldedSet Γ i = yieldedSet Γ j`. -/
theorem yieldedSet_eq_of_nom_mem {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    {i j : Ω} (hij : BhFormula.nom i ∈ yieldedSet Γ j) : yieldedSet Γ i = yieldedSet Γ j := by
  ext φ; simp only [mem_yieldedSet_iff] at hij ⊢
  have hji := hΓ.mp (hΓ.mem_of_derives (BhDerives.sym i j)) hij
  exact ⟨fun hφ ↦ hΓ.mp (hΓ.mem_of_derives (BhDerives.nom j i φ)) ((hΓ.and_mem_iff _ _).mpr
      ⟨hij, hφ⟩),
    fun hφ ↦ hΓ.mp (hΓ.mem_of_derives (BhDerives.nom i j φ)) ((hΓ.and_mem_iff _ _).mpr
      ⟨hji, hφ⟩)⟩

/-- Satisfaction formulas `@_i φ` agree between `yieldedSet Γ j` and `Γ`. -/
theorem at_mem_yieldedSet_iff {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    (i j : Ω) (φ : BhFormula P Ω) :
    BhFormula.at i φ ∈ yieldedSet Γ j ↔ BhFormula.at i φ ∈ Γ := by
  simp only [mem_yieldedSet_iff]
  refine ⟨fun h ↦ hΓ.mp (hΓ.mem_of_derives (BhDerives.agree j i φ)) h, fun h ↦ ?_⟩
  have h1 := BhDerives.agree (Ax := Ax) j i φ.neg
  have hm1 : BhDerives Ax ((BhFormula.at i φ.neg).neg.imp (BhFormula.at i φ)) :=
    BhDerives.taut_mp (BhDerives.selfdual i φ).iff_mp fun v ↦ by
      simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
      exact fun hs hn ↦ by_contra fun hp ↦ hn (hs hp)
  have hk := BhDerives.mp (BhDerives.kAt j (BhFormula.at i φ.neg).neg (BhFormula.at i φ))
    (BhDerives.necAt j hm1)
  have hsub : BhDerives Ax ((BhFormula.at i φ).imp (BhFormula.at j (.at i φ.neg)).neg) :=
    BhDerives.taut_mp₂ (BhDerives.selfdual i φ).iff_mpr h1 fun v ↦ by
      simp only [BhFormula.propEval_imp, BhFormula.propEval_neg]
      exact fun hs ha hf hat ↦ hs (ha hat) hf
  have hm2 : BhDerives Ax ((BhFormula.at i φ).imp (BhFormula.at j (BhFormula.at i φ.neg).neg)) :=
    BhDerives.imp_trans hsub (BhDerives.selfdual j (.at i φ.neg)).iff_mp
  exact hΓ.mp (hΓ.mem_of_derives (BhDerives.imp_trans hm2 hk)) h

/-- If nominal `k` belongs to a maximally consistent set `Γ`, then `Γ = yieldedSet Γ k`. -/
theorem eq_yieldedSet_of_nom_mem {Ax Γ : Set (BhFormula P Ω)} (hΓ : IsMaxConsistent Ax Γ)
    {k : Ω} (hk : BhFormula.nom k ∈ Γ) : Γ = yieldedSet Γ k := by
  ext φ; simp only [mem_yieldedSet_iff]
  refine ⟨fun hφ ↦ hΓ.mp (hΓ.mem_of_derives (BhDerives.intro k φ))
      ((hΓ.and_mem_iff _ _).mpr ⟨hk, hφ⟩),
    fun hφ ↦ by_contra fun hn ↦ ?_⟩
  have hatneg := hΓ.mp (hΓ.mem_of_derives (BhDerives.intro k φ.neg))
    ((hΓ.and_mem_iff _ _).mpr ⟨hk, (hΓ.neg_mem_iff φ).mpr hn⟩)
  have hnegat := hΓ.mp (hΓ.mem_of_derives (BhDerives.selfdual k φ).iff_mpr) hatneg
  exact ((hΓ.neg_mem_iff _).mp hnegat) hφ

end NamedModelAndYield

end Papers.arxiv_2410_20837
