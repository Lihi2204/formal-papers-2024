module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.Encoding
public import CslibFrontier.Foundations.Syntax.PrefixParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.Data.Finset.Insert
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Positive Equality-Free Logic: Syntax, Semantics, Duality, and Encodings

Core definitions and foundational lemmas for `arXiv:2408.13840` (*Model-checking positive equality
free logic on a fixed structure (direttissima)* by M. Bodirsky, M. Kozik, F. Madelaine, B. Martin,
and M. Wrona).

## Main definitions

* `Papers.arxiv_2408_13840.PEFFormula`, `Papers.arxiv_2408_13840.PEFSentence`: positive
  equality-free first-order formulas and sentences over a relational language.
* `Papers.arxiv_2408_13840.MC`: the fixed-template model-checking problem
  $\mathrm{MC}(\mathcal{B})$.
* `Papers.arxiv_2408_13840.dualStructure`, `Papers.arxiv_2408_13840.PEFFormula.dual`,
  `Papers.arxiv_2408_13840.PEFSentence.dual`: relational structure and sentence duality.
* `Papers.arxiv_2408_13840.BreaksAnd`, `Papers.arxiv_2408_13840.BreaksOr`: breaking $\wedge$
  and $\vee$ on a structure $\mathcal{B}$.
* `Papers.arxiv_2408_13840.encPEFFormula`, `Papers.arxiv_2408_13840.encPEFSentence`: prefix
  token encodings into bitstrings relative to a finite relational `Cslib.Logic.Vocabulary`.
* `Papers.arxiv_2408_13840.IsFOReduct`, `Papers.arxiv_2408_13840.IsFOExpansion`,
  `Papers.arxiv_2408_13840.IsFinitelyBounded`: first-order reducts, expansions, and finite
  boundedness over Mathlib `FirstOrder.Language` structures.

## Main results

* `Papers.arxiv_2408_13840.PEFFormula.realize_toFOFormula`: exact semantic equivalence with
  Mathlib's `FirstOrder.Language.Formula.Realize`.
* `Papers.arxiv_2408_13840.mem_MC_dual_iff`: semantic Principle of Duality (`lem:duality`).
* `Papers.arxiv_2408_13840.PEFFormula.tokens_injective`: injectivity of prefix token encoding.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Turing.MultiTapeTM

/-! ### Positive equality-free formulas and sentences -/

/-- Positive equality-free first-order formulas over a relational language `L`, with variables
indexed by `ℕ`. -/
inductive PEFFormula (L : Language.{0, 0}) : Type where
  /-- An atomic relational formula `R(x₁, ..., xₖ)`. -/
  | rel {k : ℕ} (r : L.Relations k) (args : Fin k → ℕ) : PEFFormula L
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : PEFFormula L) : PEFFormula L
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : PEFFormula L) : PEFFormula L
  /-- Universal quantification `∀ x, φ`. -/
  | all (x : ℕ) (φ : PEFFormula L) : PEFFormula L
  /-- Existential quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : PEFFormula L) : PEFFormula L

namespace PEFFormula

variable {L : Language.{0, 0}}

/-- Structural size (number of syntax nodes) of a positive equality-free formula. -/
@[expose] def size : PEFFormula L → ℕ
  | .rel _ _ => 1
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .all _ φ => 1 + φ.size
  | .ex _ φ => 1 + φ.size

@[simp] theorem size_rel {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    (PEFFormula.rel r args).size = 1 := rfl
@[simp] theorem size_and (φ ψ : PEFFormula L) :
    (φ.and ψ).size = 1 + φ.size + ψ.size := rfl
@[simp] theorem size_or (φ ψ : PEFFormula L) :
    (φ.or ψ).size = 1 + φ.size + ψ.size := rfl
@[simp] theorem size_all (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.all x φ).size = 1 + φ.size := rfl
@[simp] theorem size_ex (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.ex x φ).size = 1 + φ.size := rfl

theorem size_pos (φ : PEFFormula L) : 0 < φ.size := by
  cases φ <;> simp

/-- The finite set of free variables occurring in a positive equality-free formula. -/
@[expose] def freeVars : PEFFormula L → Finset ℕ
  | .rel _ args => Finset.univ.image args
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .all x φ => φ.freeVars.erase x
  | .ex x φ => φ.freeVars.erase x

@[simp] theorem freeVars_rel {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    (PEFFormula.rel r args).freeVars = Finset.univ.image args := rfl
@[simp] theorem freeVars_and (φ ψ : PEFFormula L) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] theorem freeVars_or (φ ψ : PEFFormula L) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp] theorem freeVars_all (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.all x φ).freeVars = φ.freeVars.erase x := rfl
@[simp] theorem freeVars_ex (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.ex x φ).freeVars = φ.freeVars.erase x := rfl

/-- A positive equality-free formula is closed (a sentence) when it has no free variables. -/
@[expose] def Closed (φ : PEFFormula L) : Prop := φ.freeVars = ∅

/-- Characterization of closedness in terms of `freeVars`. -/
theorem closed_iff (φ : PEFFormula L) : φ.Closed ↔ φ.freeVars = ∅ := Iff.rfl

instance instDecidableClosed (φ : PEFFormula L) : Decidable φ.Closed :=
  inferInstanceAs (Decidable (φ.freeVars = ∅))

/-- Satisfaction of a positive equality-free formula `φ` in an `L`-structure `B` under variable
assignment `ρ : ℕ → B`. -/
@[expose] def Realize (B : Type*) [L.Structure B] : PEFFormula L → (ℕ → B) → Prop
  | .rel r args, ρ => Structure.RelMap r (fun i => ρ (args i))
  | .and φ ψ, ρ => φ.Realize B ρ ∧ ψ.Realize B ρ
  | .or φ ψ, ρ => φ.Realize B ρ ∨ ψ.Realize B ρ
  | .all x φ, ρ => ∀ a : B, φ.Realize B (Function.update ρ x a)
  | .ex x φ, ρ => ∃ a : B, φ.Realize B (Function.update ρ x a)

@[simp] theorem realize_rel {B : Type*} [L.Structure B] {n : ℕ} (r : L.Relations n)
    (args : Fin n → ℕ) (ρ : ℕ → B) :
    (PEFFormula.rel r args).Realize B ρ ↔ Structure.RelMap r (fun i => ρ (args i)) := Iff.rfl
@[simp] theorem realize_and {B : Type*} [L.Structure B] (φ ψ : PEFFormula L) (ρ : ℕ → B) :
    (φ.and ψ).Realize B ρ ↔ φ.Realize B ρ ∧ ψ.Realize B ρ := Iff.rfl
@[simp] theorem realize_or {B : Type*} [L.Structure B] (φ ψ : PEFFormula L) (ρ : ℕ → B) :
    (φ.or ψ).Realize B ρ ↔ φ.Realize B ρ ∨ ψ.Realize B ρ := Iff.rfl
@[simp] theorem realize_all {B : Type*} [L.Structure B] (x : ℕ) (φ : PEFFormula L) (ρ : ℕ → B) :
    (PEFFormula.all x φ).Realize B ρ ↔ ∀ a : B, φ.Realize B (Function.update ρ x a) := Iff.rfl
@[simp] theorem realize_ex {B : Type*} [L.Structure B] (x : ℕ) (φ : PEFFormula L) (ρ : ℕ → B) :
    (PEFFormula.ex x φ).Realize B ρ ↔ ∃ a : B, φ.Realize B (Function.update ρ x a) := Iff.rfl

/-- Universal satisfaction of `φ` in `B` (for closed sentences on a nonempty structure, equivalent
to satisfaction under any single assignment). -/
@[expose] def Models (B : Type*) [L.Structure B] (φ : PEFFormula L) : Prop :=
  ∀ ρ : ℕ → B, φ.Realize B ρ

theorem realize_congr {B : Type*} [L.Structure B] :
    ∀ (φ : PEFFormula L) {ρ₁ ρ₂ : ℕ → B},
      (∀ x ∈ φ.freeVars, ρ₁ x = ρ₂ x) → (φ.Realize B ρ₁ ↔ φ.Realize B ρ₂)
  | .rel r args, ρ₁, ρ₂, h => by
    have hargs : (fun i => ρ₁ (args i)) = (fun i => ρ₂ (args i)) := by
      funext i
      exact h (args i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    simp only [Realize, hargs]
  | .and φ ψ, ρ₁, ρ₂, h => by
    simp only [Realize]
    have h₁ := realize_congr φ (fun x hx => h x (Finset.mem_union_left _ hx))
    have h₂ := realize_congr ψ (fun x hx => h x (Finset.mem_union_right _ hx))
    exact and_congr h₁ h₂
  | .or φ ψ, ρ₁, ρ₂, h => by
    simp only [Realize]
    have h₁ := realize_congr φ (fun x hx => h x (Finset.mem_union_left _ hx))
    have h₂ := realize_congr ψ (fun x hx => h x (Finset.mem_union_right _ hx))
    exact or_congr h₁ h₂
  | .all x φ, ρ₁, ρ₂, h => by
    simp only [Realize]
    refine forall_congr' fun a => realize_congr φ fun y hy => ?_
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | .ex x φ, ρ₁, ρ₂, h => by
    simp only [Realize]
    refine exists_congr fun a => realize_congr φ fun y hy => ?_
    by_cases hyx : y = x
    · simp [hyx]
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)

theorem realize_of_closed {B : Type*} [L.Structure B] {φ : PEFFormula L} (hφ : φ.Closed)
    (ρ₁ ρ₂ : ℕ → B) : φ.Realize B ρ₁ ↔ φ.Realize B ρ₂ :=
  realize_congr φ fun _ hx => by simp [Closed] at hφ; simp [hφ] at hx

theorem models_iff_realize_of_closed {B : Type*} [L.Structure B] {φ : PEFFormula L}
    (hφ : φ.Closed) (ρ : ℕ → B) : φ.Models B ↔ φ.Realize B ρ :=
  ⟨fun h => h ρ, fun h ρ' => (realize_of_closed hφ ρ' ρ).mpr h⟩

/-- Preservation of positive equality-free formulas under any isomorphism of `L`-structures. -/
theorem realize_equiv {B C : Type*} [L.Structure B] [L.Structure C] (e : B ≃[L] C) :
    ∀ (φ : PEFFormula L) (ρ : ℕ → B), φ.Realize C (e ∘ ρ) ↔ φ.Realize B ρ
  | .rel r args, ρ => by
    simpa [Realize, Function.comp_def] using e.map_rel r (fun i => ρ (args i))
  | .and φ ψ, ρ => and_congr (realize_equiv e φ ρ) (realize_equiv e ψ ρ)
  | .or φ ψ, ρ => or_congr (realize_equiv e φ ρ) (realize_equiv e ψ ρ)
  | .all x φ, ρ => by
    simp only [Realize]
    constructor
    · intro h a
      have h' := h (e a)
      have hupd : Function.update (e ∘ ρ) x (e a) = e ∘ Function.update ρ x a := by
        funext y; by_cases hy : y = x <;> simp [hy]
      rw [hupd] at h'
      exact (realize_equiv e φ (Function.update ρ x a)).mp h'
    · intro h c
      have h' := (realize_equiv e φ (Function.update ρ x (e.symm c))).mpr (h (e.symm c))
      have hupd : e ∘ Function.update ρ x (e.symm c) = Function.update (e ∘ ρ) x c := by
        funext y; by_cases hy : y = x <;> simp [hy]
      rwa [hupd] at h'
  | .ex x φ, ρ => by
    simp only [Realize]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨e.symm c, ?_⟩
      have hupd : Function.update (e ∘ ρ) x c = e ∘ Function.update ρ x (e.symm c) := by
        funext y; by_cases hy : y = x <;> simp [hy]
      rw [hupd] at hc
      exact (realize_equiv e φ (Function.update ρ x (e.symm c))).mp hc
    · rintro ⟨a, ha⟩
      refine ⟨e a, ?_⟩
      have hupd : Function.update (e ∘ ρ) x (e a) = e ∘ Function.update ρ x a := by
        funext y; by_cases hy : y = x <;> simp [hy]
      rw [hupd]
      exact (realize_equiv e φ (Function.update ρ x a)).mpr ha

/-- Preservation of positive equality-free formulas along a left- and right-total homomorphic
relation (surjective hyper-homomorphism). -/
theorem realize_of_surjective_rel {A B : Type*} [L.Structure A] [L.Structure B]
    (H : A → B → Prop) (hL : ∀ a, ∃ b, H a b) (hR : ∀ b, ∃ a, H a b)
    (hRel : ∀ {k} (r : L.Relations k) (x : Fin k → A) (y : Fin k → B),
      (∀ i, H (x i) (y i)) → Structure.RelMap r x → Structure.RelMap r y) :
    ∀ (φ : PEFFormula L) {ρA : ℕ → A} {ρB : ℕ → B},
      (∀ v, H (ρA v) (ρB v)) → φ.Realize A ρA → φ.Realize B ρB
  | .rel r args, _, _, hρ, h => hRel r _ _ (fun i => hρ (args i)) h
  | .and φ ψ, _, _, hρ, ⟨h₁, h₂⟩ =>
    ⟨realize_of_surjective_rel H hL hR hRel φ hρ h₁,
     realize_of_surjective_rel H hL hR hRel ψ hρ h₂⟩
  | .or φ ψ, _, _, hρ, Or.inl h₁ => Or.inl (realize_of_surjective_rel H hL hR hRel φ hρ h₁)
  | .or φ ψ, _, _, hρ, Or.inr h₂ => Or.inr (realize_of_surjective_rel H hL hR hRel ψ hρ h₂)
  | .all x φ, ρA, ρB, hρ, h => fun b => by
    obtain ⟨a, hab⟩ := hR b
    exact realize_of_surjective_rel H hL hR hRel φ
      (fun v => by by_cases hv : v = x <;> simp [hv, hab, hρ]) (h a)
  | .ex x φ, ρA, ρB, hρ, ⟨a, ha⟩ => by
    obtain ⟨b, hab⟩ := hL a
    exact ⟨b, realize_of_surjective_rel H hL hR hRel φ
      (fun v => by by_cases hv : v = x <;> simp [hv, hab, hρ]) ha⟩

/-- Embedding of `PEFFormula L` into Mathlib's `FirstOrder.Language.BoundedFormula`. -/
def toBoundedFormula : ∀ {n : ℕ}, (ℕ → ℕ ⊕ Fin n) → PEFFormula L → L.BoundedFormula ℕ n
  | _, env, .rel r args =>
    BoundedFormula.rel r (fun i => Term.var (env (args i)))
  | _, env, .and φ ψ => (toBoundedFormula env φ) ⊓ (toBoundedFormula env ψ)
  | _, env, .or φ ψ => (toBoundedFormula env φ) ⊔ (toBoundedFormula env ψ)
  | n, env, .all x φ =>
    let env' : ℕ → ℕ ⊕ Fin (n + 1) := fun y =>
      if y = x then Sum.inr (Fin.last n)
      else Sum.map id Fin.castSucc (env y)
    BoundedFormula.all (toBoundedFormula env' φ)
  | n, env, .ex x φ =>
    let env' : ℕ → ℕ ⊕ Fin (n + 1) := fun y =>
      if y = x then Sum.inr (Fin.last n)
      else Sum.map id Fin.castSucc (env y)
    BoundedFormula.ex (toBoundedFormula env' φ)

/-- Embedding of `PEFFormula L` into Mathlib's `FirstOrder.Language.Formula ℕ`. -/
def toFOFormula (φ : PEFFormula L) : L.Formula ℕ :=
  toBoundedFormula Sum.inl φ

theorem realize_toBoundedFormula {B : Type*} [L.Structure B] :
    ∀ {n : ℕ} (env : ℕ → ℕ ⊕ Fin n) (φ : PEFFormula L) (v : ℕ → B) (xs : Fin n → B),
      (toBoundedFormula env φ).Realize v xs ↔ φ.Realize B (fun y => Sum.elim v xs (env y))
  | _, env, .rel r args, v, xs => by
    simp [toBoundedFormula, BoundedFormula.Realize, Realize]
  | _, env, .and φ ψ, v, xs => by
    simp [toBoundedFormula, Realize, realize_toBoundedFormula env φ v xs,
      realize_toBoundedFormula env ψ v xs]
  | _, env, .or φ ψ, v, xs => by
    simp [toBoundedFormula, Realize, realize_toBoundedFormula env φ v xs,
      realize_toBoundedFormula env ψ v xs]
  | n, env, .all x φ, v, xs => by
    simp only [toBoundedFormula, BoundedFormula.realize_all, Realize]
    refine forall_congr' fun a => ?_
    rw [realize_toBoundedFormula _ φ v (Fin.snoc xs a)]
    apply realize_congr φ
    intro y _
    by_cases hy : y = x
    · subst hy; simp
    · simp only [hy, ↓reduceIte, Function.update_of_ne hy]
      cases env y with
      | inl z => simp
      | inr i => simp
  | n, env, .ex x φ, v, xs => by
    simp only [toBoundedFormula, BoundedFormula.realize_ex, Realize]
    refine exists_congr fun a => ?_
    rw [realize_toBoundedFormula _ φ v (Fin.snoc xs a)]
    apply realize_congr φ
    intro y _
    by_cases hy : y = x
    · subst hy; simp
    · simp only [hy, ↓reduceIte, Function.update_of_ne hy]
      cases env y with
      | inl z => simp
      | inr i => simp

/-- Exact semantic agreement between `PEFFormula.Realize` and Mathlib's
`FirstOrder.Language.Formula.Realize`. -/
theorem realize_toFOFormula {B : Type*} [L.Structure B] (φ : PEFFormula L) (ρ : ℕ → B) :
    φ.toFOFormula.Realize ρ ↔ φ.Realize B ρ := by
  simpa [toFOFormula, Formula.Realize] using realize_toBoundedFormula Sum.inl φ ρ default

/-! ### Renaming, capture-avoiding substitution, and alpha-freshening -/

/-- Rename all variables (both free and bound) by a function `f : ℕ → ℕ`. -/
@[expose] def rename (f : ℕ → ℕ) : PEFFormula L → PEFFormula L
  | .rel r args => .rel r (f ∘ args)
  | .and φ ψ => .and (φ.rename f) (ψ.rename f)
  | .or φ ψ => .or (φ.rename f) (ψ.rename f)
  | .all x φ => .all (f x) (φ.rename f)
  | .ex x φ => .ex (f x) (φ.rename f)

@[simp] theorem rename_rel (f : ℕ → ℕ) {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    (PEFFormula.rel r args).rename f = .rel r (f ∘ args) := rfl
@[simp] theorem rename_and (f : ℕ → ℕ) (φ ψ : PEFFormula L) :
    (φ.and ψ).rename f = (φ.rename f).and (ψ.rename f) := rfl
@[simp] theorem rename_or (f : ℕ → ℕ) (φ ψ : PEFFormula L) :
    (φ.or ψ).rename f = (φ.rename f).or (ψ.rename f) := rfl
@[simp] theorem rename_all (f : ℕ → ℕ) (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.all x φ).rename f = .all (f x) (φ.rename f) := rfl
@[simp] theorem rename_ex (f : ℕ → ℕ) (x : ℕ) (φ : PEFFormula L) :
    (PEFFormula.ex x φ).rename f = .ex (f x) (φ.rename f) := rfl

theorem freeVars_rename_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ φ : PEFFormula L, (φ.rename f).freeVars = φ.freeVars.image f
  | .rel r args => by
    simp [rename, freeVars, Finset.image_image]
  | .and φ ψ => by
    simp [rename, freeVars, freeVars_rename_of_inj hf φ, freeVars_rename_of_inj hf ψ,
      Finset.image_union]
  | .or φ ψ => by
    simp [rename, freeVars, freeVars_rename_of_inj hf φ, freeVars_rename_of_inj hf ψ,
      Finset.image_union]
  | .all x φ => by
    simp [rename, freeVars, freeVars_rename_of_inj hf φ, Finset.image_erase hf]
  | .ex x φ => by
    simp [rename, freeVars, freeVars_rename_of_inj hf φ, Finset.image_erase hf]

theorem closed_rename_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) {φ : PEFFormula L}
    (hφ : φ.Closed) : (φ.rename f).Closed := by
  simp only [Closed, freeVars_rename_of_inj hf]
  rw [hφ, Finset.image_empty]

theorem realize_rename_of_inj {B : Type*} [L.Structure B] {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∀ (φ : PEFFormula L) (ρ : ℕ → B), (φ.rename f).Realize B ρ ↔ φ.Realize B (ρ ∘ f)
  | .rel r args, ρ => by simp [rename, Realize, Function.comp_def]
  | .and φ ψ, ρ => and_congr (realize_rename_of_inj hf φ ρ) (realize_rename_of_inj hf ψ ρ)
  | .or φ ψ, ρ => or_congr (realize_rename_of_inj hf φ ρ) (realize_rename_of_inj hf ψ ρ)
  | .all x φ, ρ => by
    simp only [rename, Realize]
    refine forall_congr' fun a => ?_
    rw [realize_rename_of_inj hf φ (Function.update ρ (f x) a)]
    apply realize_congr φ
    intro y _
    by_cases hy : y = x
    · subst hy; simp
    · simp [Function.update_of_ne hy, Function.update_of_ne (hf.ne hy)]
  | .ex x φ, ρ => by
    simp only [rename, Realize]
    refine exists_congr fun a => ?_
    rw [realize_rename_of_inj hf φ (Function.update ρ (f x) a)]
    apply realize_congr φ
    intro y _
    by_cases hy : y = x
    · subst hy; simp
    · simp [Function.update_of_ne hy, Function.update_of_ne (hf.ne hy)]

/-- Simultaneous capture-avoiding substitution of free variables via `env` and fresh renaming of
every bound variable to distinct indices starting from `next`. -/
@[expose] def freshenAux (next : ℕ) (env : ℕ → ℕ) : PEFFormula L → PEFFormula L × ℕ
  | .rel r args => (.rel r (env ∘ args), next)
  | .and φ ψ =>
    let p₁ := freshenAux next env φ
    let p₂ := freshenAux p₁.2 env ψ
    (.and p₁.1 p₂.1, p₂.2)
  | .or φ ψ =>
    let p₁ := freshenAux next env φ
    let p₂ := freshenAux p₁.2 env ψ
    (.or p₁.1 p₂.1, p₂.2)
  | .all x φ =>
    let p := freshenAux (next + 1) (Function.update env x next) φ
    (.all next p.1, p.2)
  | .ex x φ =>
    let p := freshenAux (next + 1) (Function.update env x next) φ
    (.ex next p.1, p.2)

/-- All bound variables occurring in a formula. -/
@[expose] def boundVars : PEFFormula L → Finset ℕ
  | .rel _ _ => ∅
  | .and φ ψ => φ.boundVars ∪ ψ.boundVars
  | .or φ ψ => φ.boundVars ∪ ψ.boundVars
  | .all x φ => insert x φ.boundVars
  | .ex x φ => insert x φ.boundVars

theorem le_freshenAux_snd :
    ∀ (φ : PEFFormula L) (next : ℕ) (env : ℕ → ℕ), next ≤ (freshenAux next env φ).2
  | .rel _ _, _, _ => le_rfl
  | .and φ ψ, next, env =>
    (le_freshenAux_snd φ next env).trans (le_freshenAux_snd ψ _ env)
  | .or φ ψ, next, env =>
    (le_freshenAux_snd φ next env).trans (le_freshenAux_snd ψ _ env)
  | .all _ φ, next, _ =>
    (Nat.le_succ next).trans (le_freshenAux_snd φ (next + 1) _)
  | .ex _ φ, next, _ =>
    (Nat.le_succ next).trans (le_freshenAux_snd φ (next + 1) _)

theorem boundVars_freshenAux :
    ∀ (φ : PEFFormula L) (next : ℕ) (env : ℕ → ℕ) {y : ℕ},
      y ∈ (freshenAux next env φ).1.boundVars →
        next ≤ y ∧ y < (freshenAux next env φ).2
  | .rel _ _, _, _, _, hy => by simp [freshenAux, boundVars] at hy
  | .and φ ψ, next, env, _, hy => by
    simp only [freshenAux, boundVars, Finset.mem_union] at hy
    rcases hy with h | h
    · have h₁ := boundVars_freshenAux φ next env h
      exact ⟨h₁.1, lt_of_lt_of_le h₁.2 (le_freshenAux_snd ψ _ env)⟩
    · have h₂ := boundVars_freshenAux ψ (freshenAux next env φ).2 env h
      exact ⟨(le_freshenAux_snd φ next env).trans h₂.1, h₂.2⟩
  | .or φ ψ, next, env, _, hy => by
    simp only [freshenAux, boundVars, Finset.mem_union] at hy
    rcases hy with h | h
    · have h₁ := boundVars_freshenAux φ next env h
      exact ⟨h₁.1, lt_of_lt_of_le h₁.2 (le_freshenAux_snd ψ _ env)⟩
    · have h₂ := boundVars_freshenAux ψ (freshenAux next env φ).2 env h
      exact ⟨(le_freshenAux_snd φ next env).trans h₂.1, h₂.2⟩
  | .all x φ, next, env, _, hy => by
    simp only [freshenAux, boundVars, Finset.mem_insert] at hy
    rcases hy with rfl | h
    · exact ⟨le_rfl, Nat.lt_of_succ_le (le_freshenAux_snd φ _ _)⟩
    · have h₁ := boundVars_freshenAux φ (next + 1) (Function.update env x next) h
      exact ⟨(Nat.le_succ next).trans h₁.1, h₁.2⟩
  | .ex x φ, next, env, _, hy => by
    simp only [freshenAux, boundVars, Finset.mem_insert] at hy
    rcases hy with rfl | h
    · exact ⟨le_rfl, Nat.lt_of_succ_le (le_freshenAux_snd φ _ _)⟩
    · have h₁ := boundVars_freshenAux φ (next + 1) (Function.update env x next) h
      exact ⟨(Nat.le_succ next).trans h₁.1, h₁.2⟩

theorem freeVars_freshenAux_subset :
    ∀ (φ : PEFFormula L) (next : ℕ) (env : ℕ → ℕ),
      (∀ z ∈ φ.freeVars, env z < next) →
      (freshenAux next env φ).1.freeVars ⊆ φ.freeVars.image env
  | .rel r args, _, env, _ => by
    intro y hy
    simp only [freshenAux, freeVars, Finset.mem_image, Finset.mem_univ, true_and,
      Function.comp_apply] at hy ⊢
    obtain ⟨i, rfl⟩ := hy
    exact ⟨args i, ⟨i, rfl⟩, rfl⟩
  | .and φ ψ, next, env, h => by
    simp only [freshenAux, freeVars, Finset.image_union]
    have h₁ := freeVars_freshenAux_subset φ next env
      (fun z hz => h z (Finset.mem_union_left _ hz))
    have h₂ := freeVars_freshenAux_subset ψ (freshenAux next env φ).2 env
      (fun z hz => lt_of_lt_of_le (h z (Finset.mem_union_right _ hz))
        (le_freshenAux_snd φ next env))
    exact Finset.union_subset_union h₁ h₂
  | .or φ ψ, next, env, h => by
    simp only [freshenAux, freeVars, Finset.image_union]
    have h₁ := freeVars_freshenAux_subset φ next env
      (fun z hz => h z (Finset.mem_union_left _ hz))
    have h₂ := freeVars_freshenAux_subset ψ (freshenAux next env φ).2 env
      (fun z hz => lt_of_lt_of_le (h z (Finset.mem_union_right _ hz))
        (le_freshenAux_snd φ next env))
    exact Finset.union_subset_union h₁ h₂
  | .all x φ, next, env, h => by
    intro y hy
    simp only [freshenAux, freeVars, Finset.mem_erase] at hy
    have hlt : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact Nat.lt_succ_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
    have hmem := freeVars_freshenAux_subset φ (next + 1) (Function.update env x next) hlt hy.2
    simp only [Finset.mem_image] at hmem ⊢
    obtain ⟨z, hz, rfl⟩ := hmem
    by_cases hzx : z = x
    · subst hzx; simp at hy
    · refine ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, ?_⟩
      simp [Function.update_of_ne hzx]
  | .ex x φ, next, env, h => by
    intro y hy
    simp only [freshenAux, freeVars, Finset.mem_erase] at hy
    have hlt : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact Nat.lt_succ_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
    have hmem := freeVars_freshenAux_subset φ (next + 1) (Function.update env x next) hlt hy.2
    simp only [Finset.mem_image] at hmem ⊢
    obtain ⟨z, hz, rfl⟩ := hmem
    by_cases hzx : z = x
    · subst hzx; simp at hy
    · refine ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, ?_⟩
      simp [Function.update_of_ne hzx]

theorem realize_freshenAux {B : Type*} [L.Structure B] :
    ∀ (φ : PEFFormula L) (next : ℕ) (env : ℕ → ℕ) (ρ : ℕ → B),
      (∀ z ∈ φ.freeVars, env z < next) →
      ((freshenAux next env φ).1.Realize B ρ ↔ φ.Realize B (ρ ∘ env))
  | .rel r args, _, env, ρ, _ => by simp [freshenAux, Realize, Function.comp_def]
  | .and φ ψ, next, env, ρ, h => by
    have h₁ := realize_freshenAux φ next env ρ (fun z hz => h z (Finset.mem_union_left _ hz))
    have h₂ := realize_freshenAux ψ (freshenAux next env φ).2 env ρ
      (fun z hz => lt_of_lt_of_le (h z (Finset.mem_union_right _ hz))
        (le_freshenAux_snd φ next env))
    exact and_congr h₁ h₂
  | .or φ ψ, next, env, ρ, h => by
    have h₁ := realize_freshenAux φ next env ρ (fun z hz => h z (Finset.mem_union_left _ hz))
    have h₂ := realize_freshenAux ψ (freshenAux next env φ).2 env ρ
      (fun z hz => lt_of_lt_of_le (h z (Finset.mem_union_right _ hz))
        (le_freshenAux_snd φ next env))
    exact or_congr h₁ h₂
  | .all x φ, next, env, ρ, h => by
    simp only [freshenAux, Realize]
    refine forall_congr' fun a => ?_
    have hlt : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact Nat.lt_succ_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
    rw [realize_freshenAux φ (next + 1) (Function.update env x next)
      (Function.update ρ next a) hlt]
    apply realize_congr φ
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : env z ≠ next := ne_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
      simp [Function.comp_apply, Function.update_of_ne hzx, Function.update_of_ne hne]
  | .ex x φ, next, env, ρ, h => by
    simp only [freshenAux, Realize]
    refine exists_congr fun a => ?_
    have hlt : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact Nat.lt_succ_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
    rw [realize_freshenAux φ (next + 1) (Function.update env x next)
      (Function.update ρ next a) hlt]
    apply realize_congr φ
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp
    · have hne : env z ≠ next := ne_of_lt (h z (Finset.mem_erase.mpr ⟨hzx, hz⟩))
      simp [Function.comp_apply, Function.update_of_ne hzx, Function.update_of_ne hne]

/-- Capture-avoiding substitution of free variables of `φ` by `σ`, automatically freshening all
bound variables above `φ.freeVars.sup (fun z => σ z + 1)`. -/
@[expose] def subst (σ : ℕ → ℕ) (φ : PEFFormula L) : PEFFormula L :=
  (freshenAux (φ.freeVars.sup fun z => σ z + 1) σ φ).1

theorem freeVars_subst_subset (σ : ℕ → ℕ) (φ : PEFFormula L) :
    (φ.subst σ).freeVars ⊆ φ.freeVars.image σ :=
  freeVars_freshenAux_subset φ _ σ fun _ hz =>
    Nat.lt_of_succ_le (Finset.le_sup (f := fun z => σ z + 1) hz)

theorem realize_subst {B : Type*} [L.Structure B] (σ : ℕ → ℕ) (φ : PEFFormula L) (ρ : ℕ → B) :
    (φ.subst σ).Realize B ρ ↔ φ.Realize B (ρ ∘ σ) :=
  realize_freshenAux φ _ σ ρ fun _ hz =>
    Nat.lt_of_succ_le (Finset.le_sup (f := fun z => σ z + 1) hz)

/-! ### Duality for structures and positive equality-free formulas -/

/-- The dual of a positive equality-free formula: swaps `∧`/`∨` and `∀`/`∃` while keeping atoms
unchanged (representing negation pushed inwards over the dual relational structure). -/
@[expose] def dual : PEFFormula L → PEFFormula L
  | .rel r args => .rel r args
  | .and φ ψ => .or φ.dual ψ.dual
  | .or φ ψ => .and φ.dual ψ.dual
  | .all x φ => .ex x φ.dual
  | .ex x φ => .all x φ.dual

@[simp] theorem dual_dual : ∀ φ : PEFFormula L, φ.dual.dual = φ
  | .rel _ _ => rfl
  | .and φ ψ => by simp [dual, dual_dual φ, dual_dual ψ]
  | .or φ ψ => by simp [dual, dual_dual φ, dual_dual ψ]
  | .all _ φ => by simp [dual, dual_dual φ]
  | .ex _ φ => by simp [dual, dual_dual φ]

@[simp] theorem freeVars_dual : ∀ φ : PEFFormula L, φ.dual.freeVars = φ.freeVars
  | .rel _ _ => rfl
  | .and φ ψ => by simp [dual, freeVars, freeVars_dual φ, freeVars_dual ψ]
  | .or φ ψ => by simp [dual, freeVars, freeVars_dual φ, freeVars_dual ψ]
  | .all _ φ => by simp [dual, freeVars, freeVars_dual φ]
  | .ex _ φ => by simp [dual, freeVars, freeVars_dual φ]

theorem closed_dual_iff (φ : PEFFormula L) : φ.dual.Closed ↔ φ.Closed := by
  simp [Closed]

end PEFFormula

/-- A positive equality-free sentence over a relational language `L`. -/
@[ext]
structure PEFSentence (L : Language.{0, 0}) : Type where
  /-- The underlying positive equality-free formula. -/
  formula : PEFFormula L
  /-- Proof that the formula has no free variables. -/
  closed : formula.Closed

namespace PEFSentence

variable {L : Language.{0, 0}}

/-- Satisfaction of a positive equality-free sentence in an `L`-structure `B`. -/
@[expose] def Models (B : Type*) [L.Structure B] (s : PEFSentence L) : Prop :=
  s.formula.Models B

/-- The dual of a positive equality-free sentence. -/
@[expose] def dual (s : PEFSentence L) : PEFSentence L :=
  ⟨s.formula.dual, (PEFFormula.closed_dual_iff s.formula).mpr s.closed⟩

@[simp] theorem dual_dual (s : PEFSentence L) : s.dual.dual = s := by
  ext; simp [dual]

end PEFSentence

/-- The fixed-template model-checking problem $\mathrm{MC}(\mathcal{B})$: the set of positive
equality-free sentences satisfied by `B`. -/
@[expose] def MC (L : Language.{0, 0}) (B : Type*) [L.Structure B] : Set (PEFSentence L) :=
  {s | s.Models B}

/-- The dual relational structure $\overline{\mathcal{B}}$ on the same carrier `B`, replacing each
relation `R` by its complement `¬ R`. -/
@[expose, instance_reducible] def dualStructure {L : Language.{0, 0}} [L.IsRelational]
    (B : Type*) [S : L.Structure B] : L.Structure B where
  funMap f := IsEmpty.elim inferInstance f
  RelMap r x := ¬ S.RelMap r x

theorem dualStructure_dualStructure {L : Language.{0, 0}} [L.IsRelational] (B : Type*)
    [S : L.Structure B] :
    @dualStructure L _ B (@dualStructure L _ B S) = S :=
  Structure.ext_of_isRelational fun _ _ => not_not

/-- Semantic duality for positive equality-free formulas: `φ.dual` holds in `dualStructure B` iff
`φ` fails in `B`. -/
theorem realize_dual {L : Language.{0, 0}} [L.IsRelational] {B : Type*} [S : L.Structure B] :
    ∀ (φ : PEFFormula L) (ρ : ℕ → B),
      @PEFFormula.Realize L B (@dualStructure L _ B S) φ.dual ρ ↔ ¬ φ.Realize B ρ
  | .rel _ _, _ => Iff.rfl
  | .and φ ψ, ρ => by
    simp only [PEFFormula.dual, PEFFormula.Realize, realize_dual φ, realize_dual ψ, not_and_or]
  | .or φ ψ, ρ => by
    simp only [PEFFormula.dual, PEFFormula.Realize, realize_dual φ, realize_dual ψ, not_or]
  | .all x φ, ρ => by
    simp only [PEFFormula.dual, PEFFormula.Realize, realize_dual φ, not_forall]
  | .ex x φ, ρ => by
    simp only [PEFFormula.dual, PEFFormula.Realize, realize_dual φ, not_exists]

/-- Semantic Principle of Duality (`lem:duality`, `main.tex:197-198`): a positive equality-free
sentence `s` is a yes-instance of `MC(B)` iff `s.dual` is a no-instance of `MC(dual B)`. -/
theorem mem_MC_dual_iff {L : Language.{0, 0}} [L.IsRelational] {B : Type*} [Nonempty B]
    [S : L.Structure B] (s : PEFSentence L) :
    s ∈ MC L B ↔ s.dual ∉ @MC L B (@dualStructure L _ B S) := by
  let ρ₀ : ℕ → B := fun _ => Classical.arbitrary B
  have h₁ : s ∈ MC L B ↔ s.formula.Realize B ρ₀ :=
    PEFFormula.models_iff_realize_of_closed s.closed ρ₀
  have h₂ : s.dual ∈ @MC L B (@dualStructure L _ B S) ↔
      @PEFFormula.Realize L B (@dualStructure L _ B S) s.formula.dual ρ₀ :=
    @PEFFormula.models_iff_realize_of_closed L B (@dualStructure L _ B S)
      s.formula.dual s.dual.closed ρ₀
  rw [h₁, h₂, realize_dual, not_not]

/-! ### Quantifier prefixes and breaking `∧` / `∨` -/

/-- A quantifier kind: universal (`all`) or existential (`ex`). -/
inductive QKind : Type where
  /-- Universal quantifier `∀`. -/
  | all
  /-- Existential quantifier `∃`. -/
  | ex
  deriving DecidableEq, Inhabited

/-- Dual quantifier kind: swaps `∀` and `∃`. -/
@[expose] def QKind.dual : QKind → QKind
  | .all => .ex
  | .ex => .all

@[simp] theorem QKind.dual_dual (q : QKind) : q.dual.dual = q := by
  cases q <;> rfl

/-- Apply a prefix of quantifiers `Q₁ v₁ ... Qₖ vₖ` to a formula `φ`. -/
@[expose] def applyPrefix {L : Language.{0, 0}} :
    List (QKind × ℕ) → PEFFormula L → PEFFormula L
  | [], φ => φ
  | (.all, x) :: qs, φ => .all x (applyPrefix qs φ)
  | (.ex, x) :: qs, φ => .ex x (applyPrefix qs φ)

@[simp] theorem applyPrefix_nil {L : Language.{0, 0}} (φ : PEFFormula L) :
    applyPrefix [] φ = φ := rfl

@[simp] theorem applyPrefix_cons_all {L : Language.{0, 0}} (x : ℕ)
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    applyPrefix ((.all, x) :: qs) φ = .all x (applyPrefix qs φ) := rfl

@[simp] theorem applyPrefix_cons_ex {L : Language.{0, 0}} (x : ℕ)
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    applyPrefix ((.ex, x) :: qs) φ = .ex x (applyPrefix qs φ) := rfl

theorem applyPrefix_append {L : Language.{0, 0}} (qs₁ qs₂ : List (QKind × ℕ)) (φ : PEFFormula L) :
    applyPrefix (qs₁ ++ qs₂) φ = applyPrefix qs₁ (applyPrefix qs₂ φ) := by
  induction qs₁ with
  | nil => rfl
  | cons q qs₁ ih =>
    rcases q with ⟨_ | _, x⟩ <;> simp [applyPrefix, ih]

theorem dual_applyPrefix {L : Language.{0, 0}} (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).dual =
      applyPrefix (qs.map fun q => (q.1.dual, q.2)) φ.dual := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rcases q with ⟨_ | _, x⟩ <;> simp [applyPrefix, PEFFormula.dual, QKind.dual, ih]

theorem freeVars_applyPrefix {L : Language.{0, 0}} (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).freeVars = φ.freeVars \ (qs.map Prod.snd).toFinset := by
  induction qs with
  | nil => simp [applyPrefix]
  | cons q qs ih =>
    rcases q with ⟨_ | _, x⟩ <;>
    · simp only [applyPrefix, PEFFormula.freeVars, ih, List.map_cons, List.toFinset_cons]
      ext y
      simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]
      tauto

theorem closed_applyPrefix_iff {L : Language.{0, 0}} (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).Closed ↔ ∀ x ∈ φ.freeVars, x ∈ qs.map Prod.snd := by
  simp only [PEFFormula.Closed, freeVars_applyPrefix, Finset.sdiff_eq_empty_iff_subset,
    Finset.subset_iff, List.mem_toFinset]

/-- Monotonicity of a quantifier prefix with respect to pointwise implication of formulas. -/
theorem realize_applyPrefix_mono {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (qs : List (QKind × ℕ)) {φ ψ : PEFFormula L}
    (himp : ∀ ρ : ℕ → B, φ.Realize B ρ → ψ.Realize B ρ) :
    ∀ ρ : ℕ → B, (applyPrefix qs φ).Realize B ρ → (applyPrefix qs ψ).Realize B ρ := by
  induction qs with
  | nil => exact himp
  | cons q qs ih =>
    intro ρ h
    rcases q with ⟨_ | _, x⟩
    · exact fun a => ih (Function.update ρ x a) (h a)
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, ih (Function.update ρ x a) ha⟩

theorem models_applyPrefix_mono {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (qs : List (QKind × ℕ)) {φ ψ : PEFFormula L}
    (himp : ∀ ρ : ℕ → B, φ.Realize B ρ → ψ.Realize B ρ)
    (h : (applyPrefix qs φ).Models B) : (applyPrefix qs ψ).Models B :=
  fun ρ => realize_applyPrefix_mono qs himp ρ (h ρ)

/-- A closed formula `Q₁ v₁ ... Qₖ vₖ (φ₁ ∧ φ₂)` breaks `∧` on `B` (`main.tex:213`):
`B ⊭ Q₁ v₁ ... Qₖ vₖ (φ₁ ∧ φ₂)`, while `B ⊨ Q₁ v₁ ... Qₖ vₖ φ₁` and `B ⊨ Q₁ v₁ ... Qₖ vₖ φ₂`. -/
@[expose] def FormulaBreaksAnd (L : Language.{0, 0}) (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L) : Prop :=
  (applyPrefix qs (φ₁.and φ₂)).Closed ∧
  ¬ (applyPrefix qs (φ₁.and φ₂)).Models B ∧
  (applyPrefix qs φ₁).Models B ∧
  (applyPrefix qs φ₂).Models B

/-- A closed formula `Q₁ w₁ ... Qₗ wₗ (ψ₁ ∨ ψ₂)` breaks `∨` on `B` (`main.tex:215`):
`B ⊨ Q₁ w₁ ... Qₗ wₗ (ψ₁ ∨ ψ₂)`, while `B ⊭ Q₁ w₁ ... Qₗ wₗ ψ₁` and `B ⊭ Q₁ w₁ ... Qₗ wₗ ψ₂`. -/
@[expose] def FormulaBreaksOr (L : Language.{0, 0}) (B : Type*) [L.Structure B]
    (qs : List (QKind × ℕ)) (ψ₁ ψ₂ : PEFFormula L) : Prop :=
  (applyPrefix qs (ψ₁.or ψ₂)).Closed ∧
  (applyPrefix qs (ψ₁.or ψ₂)).Models B ∧
  ¬ (applyPrefix qs ψ₁).Models B ∧
  ¬ (applyPrefix qs ψ₂).Models B

/-- Existence of a positive equality-free sentence that breaks `∧` on `B`. -/
@[expose] def BreaksAnd (L : Language.{0, 0}) (B : Type*) [L.Structure B] : Prop :=
  ∃ (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L), FormulaBreaksAnd L B qs φ₁ φ₂

/-- Existence of a positive equality-free sentence that breaks `∨` on `B`. -/
@[expose] def BreaksOr (L : Language.{0, 0}) (B : Type*) [L.Structure B] : Prop :=
  ∃ (qs : List (QKind × ℕ)) (ψ₁ ψ₂ : PEFFormula L), FormulaBreaksOr L B qs ψ₁ ψ₂

theorem formulaBreaksAnd_dual_iff {L : Language.{0, 0}} [L.IsRelational] {B : Type*} [Nonempty B]
    [S : L.Structure B] (qs : List (QKind × ℕ)) (φ₁ φ₂ : PEFFormula L) :
    @FormulaBreaksAnd L B (@dualStructure L _ B S)
      (qs.map fun q => (q.1.dual, q.2)) φ₁.dual φ₂.dual ↔
      FormulaBreaksOr L B qs φ₁ φ₂ := by
  let ρ₀ : ℕ → B := fun _ => Classical.arbitrary B
  have hcl : (applyPrefix (qs.map fun q => (q.1.dual, q.2)) (φ₁.dual.and φ₂.dual)).Closed ↔
      (applyPrefix qs (φ₁.or φ₂)).Closed := by
    rw [← PEFFormula.dual, ← dual_applyPrefix, PEFFormula.closed_dual_iff]
  have hcl₁ : (applyPrefix qs (φ₁.or φ₂)).Closed → (applyPrefix qs φ₁).Closed := by
    simp only [closed_applyPrefix_iff, PEFFormula.freeVars, Finset.mem_union]
    exact fun h x hx => h x (Or.inl hx)
  have hcl₂ : (applyPrefix qs (φ₁.or φ₂)).Closed → (applyPrefix qs φ₂).Closed := by
    simp only [closed_applyPrefix_iff, PEFFormula.freeVars, Finset.mem_union]
    exact fun h x hx => h x (Or.inr hx)
  constructor
  · intro ⟨hc, hnot, h₁, h₂⟩
    have hc' := hcl.mp hc
    refine ⟨hc', ?_, ?_, ?_⟩
    · rw [PEFFormula.models_iff_realize_of_closed hc' ρ₀]
      by_contra hfalse
      apply hnot
      rw [@PEFFormula.models_iff_realize_of_closed L B (@dualStructure L _ B S) _ hc ρ₀]
      have heq : applyPrefix (qs.map fun q => (q.1.dual, q.2)) (φ₁.dual.and φ₂.dual) =
          (applyPrefix qs (φ₁.or φ₂)).dual := by
        rw [dual_applyPrefix]; rfl
      rw [heq, realize_dual]
      exact hfalse
    · intro hm
      have h1r := h₁ ρ₀
      have heq : applyPrefix (qs.map fun q => (q.1.dual, q.2)) φ₁.dual =
          (applyPrefix qs φ₁).dual := (dual_applyPrefix qs φ₁).symm
      rw [heq, realize_dual] at h1r
      exact h1r (hm ρ₀)
    · intro hm
      have h2r := h₂ ρ₀
      have heq : applyPrefix (qs.map fun q => (q.1.dual, q.2)) φ₂.dual =
          (applyPrefix qs φ₂).dual := (dual_applyPrefix qs φ₂).symm
      rw [heq, realize_dual] at h2r
      exact h2r (hm ρ₀)
  · intro ⟨hc', hm, hn₁, hn₂⟩
    have hc := hcl.mpr hc'
    have hc₁ := hcl₁ hc'
    have hc₂ := hcl₂ hc'
    have hcd₁ : (applyPrefix (qs.map fun q => (q.1.dual, q.2)) φ₁.dual).Closed := by
      rw [← dual_applyPrefix, PEFFormula.closed_dual_iff]; exact hc₁
    have hcd₂ : (applyPrefix (qs.map fun q => (q.1.dual, q.2)) φ₂.dual).Closed := by
      rw [← dual_applyPrefix, PEFFormula.closed_dual_iff]; exact hc₂
    refine ⟨hc, ?_, ?_, ?_⟩
    · intro hmd
      have hr := hmd ρ₀
      have heq : applyPrefix (qs.map fun q => (q.1.dual, q.2)) (φ₁.dual.and φ₂.dual) =
          (applyPrefix qs (φ₁.or φ₂)).dual := by
        rw [dual_applyPrefix]; rfl
      rw [heq, realize_dual] at hr
      exact hr (hm ρ₀)
    · rw [@PEFFormula.models_iff_realize_of_closed L B (@dualStructure L _ B S) _ hcd₁ ρ₀]
      rw [← dual_applyPrefix, realize_dual]
      rwa [← PEFFormula.models_iff_realize_of_closed hc₁ ρ₀]
    · rw [@PEFFormula.models_iff_realize_of_closed L B (@dualStructure L _ B S) _ hcd₂ ρ₀]
      rw [← dual_applyPrefix, realize_dual]
      rwa [← PEFFormula.models_iff_realize_of_closed hc₂ ρ₀]

theorem breaksAnd_dual_iff {L : Language.{0, 0}} [L.IsRelational] {B : Type*} [Nonempty B]
    [S : L.Structure B] :
    @BreaksAnd L B (@dualStructure L _ B S) ↔ BreaksOr L B := by
  constructor
  · rintro ⟨qs, φ₁, φ₂, h⟩
    refine ⟨qs.map fun q => (q.1.dual, q.2), φ₁.dual, φ₂.dual, ?_⟩
    have hmap : (qs.map fun q => (q.1.dual, q.2)).map (fun q => (q.1.dual, q.2)) = qs := by
      rw [List.map_map]
      exact List.map_id'' (fun q => by cases q; simp) qs
    have h' : @FormulaBreaksAnd L B (@dualStructure L _ B S)
        ((qs.map fun q => (q.1.dual, q.2)).map fun q => (q.1.dual, q.2))
        φ₁.dual.dual φ₂.dual.dual := by
      simpa [hmap] using h
    exact (formulaBreaksAnd_dual_iff _ _ _).mp h'
  · rintro ⟨qs, ψ₁, ψ₂, h⟩
    exact ⟨qs.map fun q => (q.1.dual, q.2), ψ₁.dual, ψ₂.dual,
      (formulaBreaksAnd_dual_iff qs ψ₁ ψ₂).mpr h⟩

theorem breaksOr_dual_iff {L : Language.{0, 0}} [L.IsRelational] {B : Type*} [Nonempty B]
    [S : L.Structure B] :
    @BreaksOr L B (@dualStructure L _ B S) ↔ BreaksAnd L B := by
  have h := @breaksAnd_dual_iff L _ B _ (@dualStructure L _ B S)
  rw [dualStructure_dualStructure] at h
  exact h.symm

/-- When no sentence breaks `∧` on `B`, every closed prefix distributes over conjunction. -/
theorem models_applyPrefix_and_iff {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (hnb : ¬ BreaksAnd L B) {qs : List (QKind × ℕ)} {φ₁ φ₂ : PEFFormula L}
    (hcl : (applyPrefix qs (φ₁.and φ₂)).Closed) :
    (applyPrefix qs (φ₁.and φ₂)).Models B ↔
      (applyPrefix qs φ₁).Models B ∧ (applyPrefix qs φ₂).Models B := by
  constructor
  · intro h
    exact ⟨models_applyPrefix_mono qs (φ := φ₁.and φ₂) (fun _ h => h.1) h,
           models_applyPrefix_mono qs (φ := φ₁.and φ₂) (fun _ h => h.2) h⟩
  · rintro ⟨h₁, h₂⟩
    by_contra hnot
    exact hnb ⟨qs, φ₁, φ₂, hcl, hnot, h₁, h₂⟩

/-- When no sentence breaks `∨` on `B`, every closed prefix distributes over disjunction. -/
theorem models_applyPrefix_or_iff {L : Language.{0, 0}} {B : Type*} [L.Structure B]
    (hnb : ¬ BreaksOr L B) {qs : List (QKind × ℕ)} {ψ₁ ψ₂ : PEFFormula L}
    (hcl : (applyPrefix qs (ψ₁.or ψ₂)).Closed) :
    (applyPrefix qs (ψ₁.or ψ₂)).Models B ↔
      (applyPrefix qs ψ₁).Models B ∨ (applyPrefix qs ψ₂).Models B := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    exact hnb ⟨qs, ψ₁, ψ₂, hcl, h, hnot.1, hnot.2⟩
  · rintro (h₁ | h₂)
    · exact models_applyPrefix_mono qs (fun _ h => Or.inl h) h₁
    · exact models_applyPrefix_mono qs (fun _ h => Or.inr h) h₂

/-! ### Prefix token representation and binary encoding of `PEFFormula` / `PEFSentence` -/

/-- Node kinds for prefix-order tokenization of positive equality-free formulas. -/
inductive PEFKind : Type where
  /-- Relational atom `R(x₁, ..., xₖ)`. -/
  | rel
  /-- Conjunction `∧`. -/
  | and
  /-- Disjunction `∨`. -/
  | or
  /-- Universal quantifier `∀`. -/
  | all
  /-- Existential quantifier `∃`. -/
  | ex
  deriving DecidableEq, Inhabited

/-- Dual node kind for `PEFKind`. -/
@[expose] def PEFKind.dual : PEFKind → PEFKind
  | .rel => .rel
  | .and => .or
  | .or => .and
  | .all => .ex
  | .ex => .all

@[simp] theorem PEFKind.dual_rel : PEFKind.rel.dual = .rel := rfl
@[simp] theorem PEFKind.dual_and : PEFKind.and.dual = .or := rfl
@[simp] theorem PEFKind.dual_or : PEFKind.or.dual = .and := rfl
@[simp] theorem PEFKind.dual_all : PEFKind.all.dual = .ex := rfl
@[simp] theorem PEFKind.dual_ex : PEFKind.ex.dual = .all := rfl

/-- Fixed 3-bit encoding of `PEFKind` chosen so that `dual` flips bit 2 iff bit 0 is `true`
(enabling a 1-pass streaming transducer for sentence duality). -/
@[expose] def kindBits : PEFKind → List Bool
  | .rel => [false, false, false]
  | .and => [true, false, false]
  | .or  => [true, false, true]
  | .all => [true, true, false]
  | .ex  => [true, true, true]

@[simp] theorem kindBits_rel : kindBits .rel = [false, false, false] := rfl
@[simp] theorem kindBits_and : kindBits .and = [true, false, false] := rfl
@[simp] theorem kindBits_or : kindBits .or = [true, false, true] := rfl
@[simp] theorem kindBits_all : kindBits .all = [true, true, false] := rfl
@[simp] theorem kindBits_ex : kindBits .ex = [true, true, true] := rfl

theorem length_kindBits (k : PEFKind) : (kindBits k).length = 3 := by
  cases k <;> rfl

theorem kindBits_injective : Function.Injective kindBits := by
  intro a b h
  cases a <;> cases b <;> simp_all

/-- Fixed 3-bit embedding of `PEFKind`. -/
@[expose] def encPEFKind : PEFKind ↪ List Bool :=
  ⟨kindBits, kindBits_injective⟩

/-- A token in the prefix-order representation of a positive equality-free formula:
`(kind, payload, args)`, where `payload` is the vocabulary relation index for `.rel`,
the bound variable for `.all`/`.ex`, and `0` for `.and`/`.or`; `args` is the list of argument
variables for `.rel` and `[]` otherwise. -/
abbrev PEFToken : Type := PEFKind × ℕ × List ℕ

/-- Encoding of a single `PEFToken`. -/
abbrev encPEFToken : PEFToken ↪ List Bool :=
  encPair encPEFKind (encPair encNat (encList encNat))

/-- Explicit framed decomposition of a single encoded PEF token into kind, payload, and args. -/
theorem encPEFToken_pay_split (t : PEFToken) :
    encPEFToken t = frame (kindBits t.1) ++ frame (encNat t.2.1) ++ encList encNat t.2.2 := by
  rcases t with ⟨k, pay, args⟩
  simp [encPEFToken, encPair, encPEFKind, List.append_assoc]

/-- Exact bit length of a single encoded PEF token. -/
theorem length_encPEFToken (t : PEFToken) :
    (encPEFToken t).length =
      7 + (2 * (encNat t.2.1).length + 1) + (encList encNat t.2.2).length := by
  rw [encPEFToken_pay_split, List.length_append, List.length_append, length_frame, length_frame,
    length_kindBits]

/-- Prefix-order token list of a `PEFFormula L` over a finite vocabulary `v`. -/
@[expose] def PEFFormula.tokens {L : Language.{0, 0}} (v : Vocabulary L) :
    PEFFormula L → List PEFToken
  | .rel r args => [(.rel, v.index ⟨_, r⟩, List.ofFn args)]
  | .and φ ψ => (.and, 0, []) :: (φ.tokens v ++ ψ.tokens v)
  | .or φ ψ => (.or, 0, []) :: (φ.tokens v ++ ψ.tokens v)
  | .all x φ => (.all, x, []) :: φ.tokens v
  | .ex x φ => (.ex, x, []) :: φ.tokens v

@[simp] theorem PEFFormula.tokens_rel {L : Language.{0, 0}} (v : Vocabulary L) {n : ℕ}
    (r : L.Relations n) (args : Fin n → ℕ) :
    (PEFFormula.rel r args).tokens v = [(.rel, v.index ⟨_, r⟩, List.ofFn args)] := rfl
@[simp] theorem PEFFormula.tokens_and {L : Language.{0, 0}} (v : Vocabulary L)
    (φ ψ : PEFFormula L) :
    (φ.and ψ).tokens v = (.and, 0, []) :: (φ.tokens v ++ ψ.tokens v) := rfl
@[simp] theorem PEFFormula.tokens_or {L : Language.{0, 0}} (v : Vocabulary L)
    (φ ψ : PEFFormula L) :
    (φ.or ψ).tokens v = (.or, 0, []) :: (φ.tokens v ++ ψ.tokens v) := rfl
@[simp] theorem PEFFormula.tokens_all {L : Language.{0, 0}} (v : Vocabulary L) (x : ℕ)
    (φ : PEFFormula L) :
    (PEFFormula.all x φ).tokens v = (.all, x, []) :: φ.tokens v := rfl
@[simp] theorem PEFFormula.tokens_ex {L : Language.{0, 0}} (v : Vocabulary L) (x : ℕ)
    (φ : PEFFormula L) :
    (PEFFormula.ex x φ).tokens v = (.ex, x, []) :: φ.tokens v := rfl

theorem PEFFormula.tokens_dual {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ φ : PEFFormula L,
      φ.dual.tokens v = (φ.tokens v).map fun t => (t.1.dual, t.2)
  | .rel _ _ => rfl
  | .and φ ψ => by
    simp [PEFFormula.dual, PEFFormula.tokens, PEFKind.dual,
      PEFFormula.tokens_dual v φ, PEFFormula.tokens_dual v ψ]
  | .or φ ψ => by
    simp [PEFFormula.dual, PEFFormula.tokens, PEFKind.dual,
      PEFFormula.tokens_dual v φ, PEFFormula.tokens_dual v ψ]
  | .all _ φ => by
    simp [PEFFormula.dual, PEFFormula.tokens, PEFKind.dual, PEFFormula.tokens_dual v φ]
  | .ex _ φ => by
    simp [PEFFormula.dual, PEFFormula.tokens, PEFKind.dual, PEFFormula.tokens_dual v φ]

theorem PEFFormula.length_tokens {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ φ : PEFFormula L, (φ.tokens v).length = φ.size
  | .rel _ _ => rfl
  | .and φ ψ => by simp [tokens, size, length_tokens v φ, length_tokens v ψ]; omega
  | .or φ ψ => by simp [tokens, size, length_tokens v φ, length_tokens v ψ]; omega
  | .all _ φ => by simp [tokens, size, length_tokens v φ]; omega
  | .ex _ φ => by simp [tokens, size, length_tokens v φ]; omega

/-- Token interpreter for `Cslib.PrefixParser` recovering a `PEFFormula L` over `v`. -/
def PEFFormula.readToken {L : Language.{0, 0}} (v : Vocabulary L) :
    PEFToken → Option (Cslib.PrefixParser.Step (PEFFormula L))
  | (.rel, idx, args) =>
    if h : idx < v.count then
      let sym := v.symbol ⟨idx, h⟩
      if hlen : args.length = sym.1 then
        some (.atom (.rel sym.2 (fun i => args[i.1]'(by omega))))
      else none
    else none
  | (.and, 0, []) => some (.binary .and)
  | (.or, 0, []) => some (.binary .or)
  | (.all, x, []) => some (.unary (.all x))
  | (.ex, x, []) => some (.unary (.ex x))
  | _ => none

theorem PEFFormula.parseFuel_tokens {L : Language.{0, 0}} (v : Vocabulary L) :
    ∀ (φ : PEFFormula L) (rest : List PEFToken) (fuel : ℕ),
      (φ.tokens v).length ≤ fuel →
      Cslib.PrefixParser.parseFuel (PEFFormula.readToken v) fuel (φ.tokens v ++ rest) =
        some (φ, rest)
  | .rel r args, rest, fuel, hf => by
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      have hlt : v.index ⟨_, r⟩ < v.count := v.index_lt ⟨_, r⟩
      have hsym : v.symbol ⟨v.index ⟨_, r⟩, hlt⟩ = ⟨_, r⟩ := by
        simp [Vocabulary.index]
      simp only [tokens, List.singleton_append, Cslib.PrefixParser.parseFuel, readToken, hlt,
        ↓reduceDIte]
      have hlen : (List.ofFn args).length = (v.symbol ⟨v.index ⟨_, r⟩, hlt⟩).1 := by
        rw [List.length_ofFn, hsym]
      simp only [hlen, ↓reduceDIte]
      congr 2
      have hcast : ∀ (s : Σ n, L.Relations n) (hs : s = ⟨_, r⟩)
          (hl : (List.ofFn args).length = s.1),
          PEFFormula.rel s.2 (fun i => (List.ofFn args)[i.1]'(by omega)) =
            PEFFormula.rel r args := by
        rintro ⟨n, r'⟩ hs hl
        cases hs
        congr 1
        funext i
        simp
      exact hcast _ hsym hlen
  | .and φ ψ, rest, fuel, hf => by
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons, List.length_append] at hf
      simp only [tokens, List.cons_append, List.append_assoc, Cslib.PrefixParser.parseFuel,
        readToken]
      rw [parseFuel_tokens v φ (ψ.tokens v ++ rest) fuel (by omega)]
      dsimp only [Bind.bind, Option.bind]
      rw [parseFuel_tokens v ψ rest fuel (by omega)]
      rfl
  | .or φ ψ, rest, fuel, hf => by
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons, List.length_append] at hf
      simp only [tokens, List.cons_append, List.append_assoc, Cslib.PrefixParser.parseFuel,
        readToken]
      rw [parseFuel_tokens v φ (ψ.tokens v ++ rest) fuel (by omega)]
      dsimp only [Bind.bind, Option.bind]
      rw [parseFuel_tokens v ψ rest fuel (by omega)]
      rfl
  | .all x φ, rest, fuel, hf => by
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons] at hf
      simp only [tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readToken]
      rw [parseFuel_tokens v φ rest fuel (by omega)]
      rfl
  | .ex x φ, rest, fuel, hf => by
    cases fuel with
    | zero => simp [tokens] at hf
    | succ fuel =>
      simp only [tokens, List.length_cons] at hf
      simp only [tokens, List.cons_append, Cslib.PrefixParser.parseFuel, readToken]
      rw [parseFuel_tokens v φ rest fuel (by omega)]
      rfl

theorem PEFFormula.tokens_append_inj {L : Language.{0, 0}} (v : Vocabulary L)
    {φ ψ : PEFFormula L} {r r' : List PEFToken}
    (h : φ.tokens v ++ r = ψ.tokens v ++ r') : φ = ψ ∧ r = r' :=
  Cslib.PrefixParser.append_injective (PEFFormula.parseFuel_tokens v) h

theorem PEFFormula.tokens_injective {L : Language.{0, 0}} (v : Vocabulary L) :
    Function.Injective (PEFFormula.tokens v) :=
  fun _ _ h => (PEFFormula.tokens_append_inj v (r := []) (r' := []) (by simpa using h)).1

/-- Bitstring encoding of `PEFFormula L` over a finite relational vocabulary `v`. -/
@[expose] def encPEFFormula {L : Language.{0, 0}} (v : Vocabulary L) :
    PEFFormula L ↪ List Bool :=
  ⟨fun φ => encList encPEFToken (φ.tokens v),
    fun _ _ h => PEFFormula.tokens_injective v ((encList encPEFToken).injective h)⟩

/-- Bitstring encoding of `PEFSentence L` over a finite relational vocabulary `v`. -/
@[expose] def encPEFSentence {L : Language.{0, 0}} (v : Vocabulary L) :
    PEFSentence L ↪ List Bool :=
  ⟨fun s => encPEFFormula v s.formula,
    fun _ _ h => PEFSentence.ext ((encPEFFormula v).injective h)⟩

theorem length_tokens_le_encPEFFormula {L : Language.{0, 0}} (v : Vocabulary L)
    (φ : PEFFormula L) : (φ.tokens v).length ≤ (encPEFFormula v φ).length := by
  change (φ.tokens v).length ≤ (encList encPEFToken (φ.tokens v)).length
  induction φ.tokens v with
  | nil => simp
  | cons t ts ih =>
    rw [encList_cons, List.length_append, List.length_cons, length_frame]
    omega

theorem size_le_encPEFSentence {L : Language.{0, 0}} (v : Vocabulary L) (s : PEFSentence L) :
    s.formula.size ≤ (encPEFSentence v s).length := by
  rw [← PEFFormula.length_tokens v]
  exact length_tokens_le_encPEFFormula v s.formula

/-! ### First-order reducts, expansions, and finitely bounded homogeneous structures -/

/-- An `L`-structure on `M` is a **first-order reduct** of an `L₀`-structure `S₀` on `M`
(`main.tex:162-164`) if every relation of `L` is first-order definable (without parameters) in
`(M, S₀)`. -/
@[expose] def IsFOReduct (L₀ L : Language.{0, 0}) (M : Type*)
    (S₀ : L₀.Structure M) [L.Structure M] : Prop :=
  ∀ {k : ℕ} (r : L.Relations k),
    ∃ φ : L₀.Formula (Fin k), ∀ x : Fin k → M,
      Structure.RelMap r x ↔ @Formula.Realize L₀ M S₀ _ φ x

/-- An `L`-structure on `M` is a **first-order expansion** of an `L₀`-structure `S₀` on `M`
(`main.tex:162-164`) if it is a first-order reduct of `(M, S₀)` and every relation of `L₀` is
present among the relations of `L`. -/
@[expose] def IsFOExpansion (L₀ L : Language.{0, 0}) (M : Type*)
    (S₀ : L₀.Structure M) [L.Structure M] : Prop :=
  IsFOReduct L₀ L M S₀ ∧
  ∀ {k : ℕ} (r₀ : L₀.Relations k),
    ∃ r : L.Relations k, ∀ x : Fin k → M,
      Structure.RelMap r x ↔ @Structure.RelMap L₀ M S₀ k r₀ x

/-- A relational `L₀`-structure `M` is **finitely bounded** (`main.tex:161`) if there is a finite
family of finite `L₀`-structures whose non-embeddability characterizes the finite structures
embeddable into `M`. -/
@[expose] def IsFinitelyBounded (L₀ : Language.{0, 0})
    (M : Type*) [L₀.Structure M] : Prop :=
  ∃ (m : ℕ) (n : Fin m → ℕ) (S : ∀ i : Fin m, L₀.Structure (Fin (n i))),
    ∀ (k : ℕ) (T : L₀.Structure (Fin k)),
      (let _ := T; Nonempty (Fin k ↪[L₀] M)) ↔
        ∀ i : Fin m, let _ := S i; let _ := T; IsEmpty (Fin (n i) ↪[L₀] Fin k)

/-- Every `L₀`-automorphism of `M` preserves every relation of any first-order reduct `L` of `M`,
hence lifts to an `L`-automorphism of `M`. -/
noncomputable def IsFOReduct.liftEquiv {L₀ L : Language.{0, 0}} [L.IsRelational] {M : Type*}
    {S₀ : L₀.Structure M} [L.Structure M] (hred : IsFOReduct L₀ L M S₀)
    (e : @Language.Equiv L₀ M M S₀ S₀) :
    M ≃[L] M where
  toEquiv := e.toEquiv
  map_fun' {_} f := IsEmpty.elim inferInstance f
  map_rel' {_} r x := by
    let _ := S₀
    obtain ⟨φ, hφ⟩ := hred r
    rw [hφ, hφ]
    exact StrongHomClass.realize_formula e φ

end Papers.arxiv_2408_13840
