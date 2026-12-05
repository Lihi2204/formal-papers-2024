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

public import Papers.arxiv_2406_02108.Syntax
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Nat.Choose.Multinomial
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Data.Fintype.Perm

/-!
# Unary Types, Complexity Measures, and Model Entropies

Formalizes the remainder of Section 2 (`sec:preliminaries`) of Jaakkola, Kuusisto, and Vilander,
*Description Complexity of Unary Structures in First-Order Logic with Links to Entropy*
(`arXiv:2406.02108`), building on `Papers.arxiv-2406.02108.Syntax`.

## Main declarations

- `UnaryFormula.atomCount`, `UnaryFormula.IsQF.size_eq_two_mul_atomCount_sub_one`,
  `UnaryFormula.quantifierRank_toFormula`, `UnaryFormula.quantifierRank_toSentence`:
  atomic-formula counts and quantifier-rank preservation into Mathlib `BoundedFormula`.
- `UnaryType`, `typeOf`, `typeCount`, `modelOfTypeAssignment`, `unaryModelEquivTypeFun`,
  `isomorphic_iff_typeCount_eq`, `exists_unaryModel_of_counts`, `card_isoClass_eq_multinomial`:
  unary quantifier-free types, type counts, isomorphism classification, and multinomial
  enumeration of isomorphism classes.
- `equivD`, `equivD_iff_fo_d`, `equivD_iff_boundedRankEquiv`, `equivDTuple`,
  `IsValidEquivDTuple`, `isValidEquivDTuple_iff`, `equivDClassCard`, `equivDClassCard_eq_sum`:
  bounded-rank equivalence `≡_d`, `FO_d` characterization, counting tuples, and class sizes.
- `DefinesModel`, `descriptionComplexity`, `DefinesClass`, `classDescriptionComplexity`,
  `dDescriptionComplexity`: exact and bounded-rank description complexities.
- `shannonEntropy`, `typePMF`, `boltzmannEntropy`, `dBoltzmannEntropy`: base-2 Shannon and
  Boltzmann entropies of finite unary models and `≡_d`-classes.
- `equivDOneSided`, `exists_equivDOneSided_not_symm`: formal counterexample documenting the
  asymmetry in the literal one-sided phrasing of `≡_d` in Section 2.

## Source correspondence

- Source preprint `uusi_arxiv.tex`, Section 2 (`sec:preliminaries`):
  - Description complexity `C(M)`: `DefinesModel`, `descriptionComplexity`.
  - Unary `τ`-types and isomorphism characterization: `UnaryType`, `typeOf`, `typeCount`,
    `isomorphic_iff_typeCount_eq`.
  - Equivalence `≡_d`, `FO_d` equivalence, and `C_d(M)`: `equivD`, `equivD_iff_fo_d`,
    `DefinesClass`, `dDescriptionComplexity`.
  - Tuple characterization of `≡_d`-classes: `equivDTuple`, `IsValidEquivDTuple`,
    `isValidEquivDTuple_iff`, `isomorphic_class_of_sum_eq_n`.
  - Base-2 Shannon and Boltzmann entropies: `shannonEntropy`, `boltzmannEntropy`,
    `dBoltzmannEntropy`.

## Formalization notes

- Section 2 (`uusi_arxiv.tex`) defines `M ≡_d M'` literally via the one-sided condition
  "`|π|_M < d → |π|_M = |π|_{M'}`". On `τ = Unit`, `n = 2`, `d = 1`, taking `M` with counts
  `(1, 1)` and `M'` with counts `(2, 0)` satisfies this one-sided condition for `(M, M')`
  vacuously while failing it for `(M', M)` and failing `FO_1`-equivalence (`∃ x, ¬ P(x)`).
  Formalized in `equivDOneSided` and `exists_equivDOneSided_not_symm`; `equivD` uses the
  intended symmetric condition `(∀ π, |π|_M < d → |π|_M = |π|_{M'}) ∧
  (∀ π, |π|_{M'} < d → |π|_{M'} = |π|_M)`.
-/

@[expose] public section

namespace Papers.arxiv_2406_02108

open FirstOrder FirstOrder.Language

section SyntaxExtensions

namespace UnaryFormula

variable {τ : Type*}

/-- Number of atomic formulas appearing in an NNF unary formula. -/
@[simp]
def atomCount : UnaryFormula τ → ℕ
  | .eq _ _ | .neq _ _ | .pred _ _ | .npred _ _ => 1
  | .or φ ψ | .and φ ψ => φ.atomCount + ψ.atomCount
  | .ex _ φ | .all _ φ => φ.atomCount

@[simp] theorem atomCount_neg (φ : UnaryFormula τ) : φ.neg.atomCount = φ.atomCount := by
  induction φ <;> simp [*]

@[simp] theorem atomCount_pos (φ : UnaryFormula τ) : 0 < φ.atomCount := by
  induction φ <;> simp <;> lia

/-- Exact formula-size identity in terms of atomic-formula count and quantifier count. -/
theorem size_eq_two_mul_atomCount_add_quantifierCount_sub_one (φ : UnaryFormula τ) :
    φ.size = 2 * φ.atomCount + φ.quantifierCount - 1 := by
  induction φ with
  | eq | neq | pred | npred => simp
  | or φ ψ ih₁ ih₂ | and φ ψ ih₁ ih₂ =>
    have := φ.atomCount_pos; have := ψ.atomCount_pos
    simp [atomCount] at ih₁ ih₂ ⊢; lia
  | ex _ φ ih | all _ φ ih =>
    have := φ.atomCount_pos
    simp [atomCount] at ih ⊢; lia

/-- A quantifier-free formula has size `2 * atomCount - 1`. -/
theorem IsQF.size_eq_two_mul_atomCount_sub_one {φ : UnaryFormula τ} (h : φ.IsQF) :
    φ.size = 2 * φ.atomCount - 1 := by
  rw [φ.size_eq_two_mul_atomCount_add_quantifierCount_sub_one,
    (φ.isQF_iff_quantifierCount_eq_zero).1 h, add_zero]

/-- Translating to Mathlib `Formula` preserves quantifier rank. -/
@[simp] theorem quantifierRank_toFormula (φ : UnaryFormula τ) :
    φ.toFormula.quantifierRank = φ.quantifierRank := by
  induction φ with
  | eq x y =>
    change (Term.equal (L := unaryLang τ) (.var x) (.var y)).quantifierRank = 0
    simp [Term.equal]
  | neq x y =>
    change (Term.equal (L := unaryLang τ) (.var x) (.var y)).not.quantifierRank = 0
    simp [Term.equal]
  | pred P x =>
    change (Relations.formula₁ (L := unaryLang τ) P (.var x)).quantifierRank = 0
    simp [Relations.formula₁, Relations.formula, Relations.boundedFormula]; rfl
  | npred P x =>
    change (Relations.formula₁ (L := unaryLang τ) P (.var x)).not.quantifierRank = 0
    simp [Relations.formula₁, Relations.formula, Relations.boundedFormula]; rfl
  | or φ ψ ih₁ ih₂ => change (φ.toFormula ⊔ ψ.toFormula).quantifierRank = _; simp [ih₁, ih₂]
  | and φ ψ ih₁ ih₂ => change (φ.toFormula ⊓ ψ.toFormula).quantifierRank = _; simp [ih₁, ih₂]
  | ex x φ ih =>
    change (BoundedFormula.relabel
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula).ex.quantifierRank = _
    simp [ih]
  | all x φ ih =>
    change (BoundedFormula.relabel
      (fun v ↦ if v = x then Sum.inr 0 else Sum.inl v) φ.toFormula).all.quantifierRank = _
    simp [ih]

private theorem quantifierRank_restrictFreeVar {α β : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (φ : (unaryLang τ).BoundedFormula α m) (f : φ.freeVarFinset → β),
      (φ.restrictFreeVar f).quantifierRank = φ.quantifierRank
  | _, .falsum, _ | _, .equal _ _, _ | _, .rel _ _, _ => rfl
  | _, .imp φ ψ, _ => by
    simp [BoundedFormula.restrictFreeVar, quantifierRank_restrictFreeVar φ _,
      quantifierRank_restrictFreeVar ψ _]
  | _, .all φ, f => by
    simp only [BoundedFormula.restrictFreeVar, BoundedFormula.quantifierRank_all]
    exact congrArg (· + 1) (quantifierRank_restrictFreeVar φ f)

/-- Translating a sentence to Mathlib `Sentence` preserves quantifier rank. -/
@[simp] theorem quantifierRank_toSentence (φ : UnaryFormula τ) (h : φ.IsSentence) :
    (φ.toSentence h).quantifierRank = φ.quantifierRank :=
  (quantifierRank_restrictFreeVar φ.toFormula _).trans φ.quantifierRank_toFormula

end UnaryFormula

end SyntaxExtensions

noncomputable section

section UnaryTypes

/-- A unary `τ`-type is a subset of the monadic predicate vocabulary `τ`. -/
abbrev UnaryType (τ : Type*) : Type _ := Finset τ

/-- The unary `τ`-type realized by element `a` in a `unaryLang τ`-structure `S`. -/
def typeOf {τ M : Type*} [Fintype τ]
    (S : (unaryLang τ).Structure M) (a : M) : UnaryType τ := by
  classical
  exact Finset.univ.filter (fun P ↦ holds S P a)

lemma typeOf_def {τ M : Type*} [Fintype τ]
    (S : (unaryLang τ).Structure M) (a : M) :
    typeOf S a = @Finset.filter τ (fun P ↦ holds S P a) (Classical.decPred _) Finset.univ := rfl

@[simp] theorem mem_typeOf_iff {τ M : Type*} [Fintype τ]
    (S : (unaryLang τ).Structure M) (a : M) (P : τ) : P ∈ typeOf S a ↔ holds S P a := by
  classical
  simp [typeOf]

theorem typeOf_eq_iff {τ M N : Type*} [Fintype τ]
    (S : (unaryLang τ).Structure M) (T : (unaryLang τ).Structure N) (a : M) (b : N) :
    typeOf S a = typeOf T b ↔ ∀ P : τ, holds S P a ↔ holds T P b := by simp [Finset.ext_iff]

@[simp] theorem UnaryIso.typeOf_apply {τ M N : Type*} [Fintype τ]
    {S : (unaryLang τ).Structure M} {T : (unaryLang τ).Structure N}
    (e : UnaryIso S T) (a : M) : typeOf T (e a) = typeOf S a := by ext P; simp [unaryIso_holds]

/-- Number of points in `M` realizing the unary `τ`-type `π`. -/
def typeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : ℕ :=
  (Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π)).card

lemma typeCount_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) :
    typeCount M π = (Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π)).card := rfl

theorem typeCount_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : typeCount M π ≤ n := by
  simpa [typeCount] using Finset.card_filter_le Finset.univ (fun a : Fin n ↦ typeOf M a = π)

theorem sum_typeCount {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : ∑ π : UnaryType τ, typeCount M π = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := typeOf M) (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (UnaryType τ))) (fun _ _ ↦ Finset.mem_univ _)
  simpa [typeCount] using h.symm

theorem typeCount_pos_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : 0 < typeCount M π ↔ ∃ a : Fin n, typeOf M a = π := by
  simp [typeCount, Finset.card_pos, Finset.Nonempty]

theorem typeCount_eq_zero_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) : typeCount M π = 0 ↔ ∀ a : Fin n, typeOf M a ≠ π := by
  simp [typeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

theorem UnaryIso.typeCount_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M M' : UnaryModel τ n} (e : UnaryIso M M') (π : UnaryType τ) :
    typeCount M' π = typeCount M π := by
  let f : Fin n ≃ Fin n := @FirstOrder.Language.Equiv.toEquiv (unaryLang τ) (Fin n) (Fin n) M M' e
  have htype : ∀ a : Fin n, typeOf M' (f a) = typeOf M a := fun a ↦
    (typeOf_eq_iff M' M (f a) a).2 fun P ↦ @unaryIso_holds τ (Fin n) (Fin n) M M' e P a
  symm
  refine Finset.card_bij (fun a _ ↦ f a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [htype a, ha]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨f.symm b, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, f.apply_symm_apply b⟩
    rw [← htype (f.symm b), f.apply_symm_apply, hb]

theorem Isomorphic.typeCount_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M M' : UnaryModel τ n} (h : Isomorphic M M') (π : UnaryType τ) :
    typeCount M' π = typeCount M π := let ⟨e⟩ := h; e.typeCount_eq π

/-- Canonical `UnaryModel τ n` induced by a type assignment `f : Fin n → UnaryType τ`. -/
@[instance_reducible]
def modelOfTypeAssignment {τ : Type*} {n : ℕ} (f : Fin n → UnaryType τ) : UnaryModel τ n :=
  unaryModelOf fun P a ↦ P ∈ f a

@[simp] theorem holds_modelOfTypeAssignment {τ : Type*} {n : ℕ} (f : Fin n → UnaryType τ)
    (P : τ) (a : Fin n) : holds (modelOfTypeAssignment f) P a ↔ P ∈ f a := Iff.rfl

@[simp] theorem typeOf_modelOfTypeAssignment {τ : Type*} [Fintype τ] {n : ℕ}
    (f : Fin n → UnaryType τ) (a : Fin n) : typeOf (modelOfTypeAssignment f) a = f a := by
  ext P; simp

theorem typeCount_modelOfTypeAssignment {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (f : Fin n → UnaryType τ) (π : UnaryType τ) :
    typeCount (modelOfTypeAssignment f) π =
      (Finset.univ.filter (fun a : Fin n ↦ f a = π)).card := by simp [typeCount]

/-- Canonical equivalence between `UnaryModel τ n` and type assignments `Fin n → UnaryType τ`. -/
def unaryModelEquivTypeFun {τ : Type*} [Fintype τ] {n : ℕ} :
    UnaryModel τ n ≃ (Fin n → UnaryType τ) where
  toFun M a := typeOf M a
  invFun f := modelOfTypeAssignment f
  left_inv M := by ext P a; simp
  right_inv f := by ext a P; simp

/-- Equivalence between `unaryLang τ`-structures on `M` and Boolean predicate tables. -/
def unaryStructureEquivBool {τ M : Type*} : (unaryLang τ).Structure M ≃ (τ → M → Bool) :=
  unaryStructureEquivFun.trans <| Equiv.piCongrRight fun _ ↦ Equiv.piCongrRight fun _ ↦
    ⟨fun P ↦ by classical exact decide P, fun b ↦ (b = true),
      fun P ↦ by classical simp, fun b ↦ by cases b <;> simp⟩

instance instFintypeUnaryStructure {τ M : Type*} [Fintype τ] [Fintype M] :
    Fintype ((unaryLang τ).Structure M) := by
  classical
  exact Fintype.ofEquiv (τ → M → Bool) unaryStructureEquivBool.symm

theorem card_unaryModel_eq_pow_pow {τ : Type*} [Fintype τ] (n : ℕ) :
    Fintype.card (UnaryModel τ n) = (2 ^ Fintype.card τ) ^ n := by
  classical
  rw [Fintype.card_congr (unaryModelEquivTypeFun (τ := τ) (n := n)), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_finset]

theorem card_unaryModel {τ : Type*} [Fintype τ] (n : ℕ) :
    Fintype.card (UnaryModel τ n) = 2 ^ (Fintype.card τ * n) := by
  rw [card_unaryModel_eq_pow_pow, ← pow_mul]

private lemma equiv_of_fiber_card_eq {α β : Type*} [Fintype α] [DecidableEq β] {f g : α → β}
    (h : ∀ b : β, (Finset.univ.filter (fun a ↦ f a = b)).card =
      (Finset.univ.filter (fun a ↦ g a = b)).card) :
    ∃ e : Equiv.Perm α, ∀ a : α, g (e a) = f a := by
  classical
  let step : ∀ b : β, {a : α // f a = b} ≃ {a : α // g a = b} := fun b ↦
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using h b)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight step).trans (Equiv.sigmaFiberEquiv g)), fun a ↦ ?_⟩
  exact (step (f a) ⟨a, rfl⟩).2

/-- Two `τ`-models of size `n` are isomorphic iff every type occurs equally often in both. -/
theorem isomorphic_iff_typeCount_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M M' : UnaryModel τ n) :
    Isomorphic M M' ↔ ∀ π : UnaryType τ, typeCount M π = typeCount M' π := by
  refine ⟨fun h π ↦ (h.typeCount_eq π).symm, fun h ↦ ?_⟩
  obtain ⟨e, he⟩ := equiv_of_fiber_card_eq (f := typeOf M) (g := typeOf M') h
  exact ⟨unaryIsoOfEquiv e fun P a ↦ by rw [← mem_typeOf_iff, ← mem_typeOf_iff, he a]⟩

instance instDecidableIsomorphic {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M M' : UnaryModel τ n) : Decidable (Isomorphic M M') :=
  decidable_of_iff (∀ π : UnaryType τ, typeCount M π = typeCount M' π)
    (isomorphic_iff_typeCount_eq M M').symm

/-- Every count vector summing to `n` is realized by an explicit `UnaryModel τ n`. -/
theorem exists_unaryModel_of_counts {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (c : UnaryType τ → ℕ) (hc : ∑ π : UnaryType τ, c π = n) :
    ∃ M : UnaryModel τ n, ∀ π : UnaryType τ, typeCount M π = c π := by
  classical
  let e : Fin n ≃ (Σ π : UnaryType τ, Fin (c π)) :=
    Fintype.equivOfCardEq (by simp [Fintype.card_sigma, hc])
  refine ⟨modelOfTypeAssignment fun a ↦ (e a).1, fun π ↦ ?_⟩
  rw [typeCount_modelOfTypeAssignment, ← Fintype.card_subtype]
  let e₁ : {a : Fin n // (e a).1 = π} ≃ {p : Σ π', Fin (c π') // p.1 = π} :=
    Equiv.subtypeEquiv e fun _ ↦ Iff.rfl
  let e₂ : {p : Σ π', Fin (c π') // p.1 = π} ≃ Fin (c π) :=
    ⟨fun ⟨⟨_, i⟩, h⟩ ↦ i.cast (congr_arg c h), fun i ↦ ⟨⟨π, i⟩, rfl⟩,
      fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩
  simpa using Fintype.card_congr (e₁.trans e₂)

private lemma card_fun_fiber_eq_multinomial {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f₀ : α → β) :
    Fintype.card {f : α → β // ∀ b : β,
        (Finset.univ.filter (fun a ↦ f a = b)).card =
        (Finset.univ.filter (fun a ↦ f₀ a = b)).card} =
      Nat.multinomial Finset.univ
        (fun b : β ↦ (Finset.univ.filter (fun a ↦ f₀ a = b)).card) := by
  classical
  let c : β → ℕ := fun b ↦ (Finset.univ.filter (fun a ↦ f₀ a = b)).card
  let F := {f : α → β // ∀ b : β, (Finset.univ.filter (fun a ↦ f a = b)).card = c b}
  let Φ : Equiv.Perm α → F := fun e ↦ ⟨f₀ ∘ e, fun b ↦
    Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ by simpa using ha)
      (fun _ _ _ _ h ↦ e.injective h) (fun a ha ↦ ⟨e.symm a, by simpa using ha, by simp⟩)⟩
  have hfiber : ∀ f : F,
      (Finset.univ.filter (fun e : Equiv.Perm α ↦ Φ e = f)).card = ∏ b : β, (c b).factorial := by
    intro f; rw [← Fintype.card_subtype]
    obtain ⟨e₀, he₀⟩ := equiv_of_fiber_card_eq (f := f.1) (g := f₀) f.2
    let eA : {e : Equiv.Perm α // Φ e = f} ≃ {g : Equiv.Perm α // f₀ ∘ g = f₀} :=
      ⟨fun ⟨e, he⟩ ↦ ⟨e * e₀.symm, funext fun a ↦ by
          have h1 : f₀ (e (e₀.symm a)) = f.1 (e₀.symm a) :=
            congr_fun (congr_arg Subtype.val he) (e₀.symm a)
          have h2 : f₀ (e₀ (e₀.symm a)) = f.1 (e₀.symm a) := he₀ (e₀.symm a)
          change f₀ (e (e₀.symm a)) = f₀ a; rw [h1, ← h2, e₀.apply_symm_apply]⟩,
        fun ⟨g, hg⟩ ↦ ⟨g * e₀, Subtype.ext (funext fun a ↦ by
          change f₀ (g (e₀ a)) = f.1 a; exact (congr_fun hg (e₀ a)).trans (he₀ a))⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp),
        fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ by simp)⟩
    let eB : {g : Equiv.Perm α // f₀ ∘ g = f₀} ≃ (∀ b : β, Equiv.Perm {a : α // f₀ a = b}) :=
      ⟨fun ⟨g, hg⟩ _ ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨g a, by rw [← ha]; exact congr_fun hg a⟩,
          fun ⟨a, ha⟩ ↦ ⟨g.symm a, by rw [← ha]; conv_rhs => rw [← g.apply_symm_apply a]
                                      exact (congr_fun hg (g.symm a)).symm⟩,
          fun ⟨_, _⟩ ↦ Subtype.ext (g.symm_apply_apply _),
          fun ⟨_, _⟩ ↦ Subtype.ext (g.apply_symm_apply _)⟩,
        fun σ ↦ ⟨(Equiv.sigmaFiberEquiv f₀).symm.trans
            ((Equiv.sigmaCongrRight σ).trans (Equiv.sigmaFiberEquiv f₀)),
            funext fun a ↦ (σ (f₀ a) ⟨a, rfl⟩).2⟩,
        fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun _ ↦ rfl),
        fun _ ↦ funext fun _ ↦ Equiv.ext fun ⟨_, ha⟩ ↦ Subtype.ext (by subst ha; rfl)⟩
    rw [Fintype.card_congr (eA.trans eB), Fintype.card_pi]
    exact Finset.prod_congr rfl fun b _ ↦ by rw [Fintype.card_perm, Fintype.card_subtype]
  have hsum : Fintype.card (Equiv.Perm α) = Fintype.card F * ∏ b : β, (c b).factorial := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Φ)
      (s := (Finset.univ : Finset (Equiv.Perm α))) (t := (Finset.univ : Finset F))
      (fun _ _ ↦ Finset.mem_univ _)
    simp only [Finset.card_univ] at hpart
    rw [hpart]; simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hspec : (∏ b : β, (c b).factorial) * Nat.multinomial Finset.univ c =
      (Fintype.card α).factorial := by
    rw [Nat.multinomial_spec]
    have hcard := Finset.card_eq_sum_card_fiberwise (f := f₀)
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β))
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [c] using hcard.symm ▸ rfl
  rw [Fintype.card_perm] at hsum
  exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)
    (hsum.symm.trans (by rw [mul_comm, hspec]))

/-- Cardinality of the isomorphism class of `M₀` equals the multinomial coefficient of its type
counts. -/
theorem card_isoClass_eq_multinomial {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M₀ : UnaryModel τ n) :
    Fintype.card {M : UnaryModel τ n // Isomorphic M M₀} =
      Nat.multinomial Finset.univ (typeCount M₀) := by
  let e : {M : UnaryModel τ n // Isomorphic M M₀} ≃
      {f : Fin n → UnaryType τ // ∀ π : UnaryType τ,
        (Finset.univ.filter (fun a : Fin n ↦ f a = π)).card =
        (Finset.univ.filter (fun a : Fin n ↦ typeOf M₀ a = π)).card} :=
    { toFun := fun ⟨M, hM⟩ ↦ ⟨typeOf M, fun π ↦ by
        simpa [typeCount] using ((isomorphic_iff_typeCount_eq M M₀).1 hM π)⟩
      invFun := fun ⟨f, hf⟩ ↦ ⟨modelOfTypeAssignment f,
        (isomorphic_iff_typeCount_eq (modelOfTypeAssignment f) M₀).2 fun π ↦ by
          simpa [typeCount_modelOfTypeAssignment, typeCount] using hf π⟩
      left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (unaryModelEquivTypeFun.left_inv M)
      right_inv := fun ⟨f, _⟩ ↦ Subtype.ext (unaryModelEquivTypeFun.right_inv f) }
  rw [Fintype.card_congr e]; exact card_fun_fiber_eq_multinomial (typeOf M₀)

theorem card_isoClass_eq_factorial_div {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M₀ : UnaryModel τ n) :
    Fintype.card {M : UnaryModel τ n // Isomorphic M M₀} =
      Nat.factorial n / ∏ π : UnaryType τ, Nat.factorial (typeCount M₀ π) := by
  rw [card_isoClass_eq_multinomial, Nat.multinomial, sum_typeCount]

end UnaryTypes

section EquivD

/-- Bounded-rank equivalence `M ≡_d M'` on `UnaryModel τ n`: every type realized strictly fewer
than `d` times in either model is realized equally often in both. -/
def equivD {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : Prop :=
  (∀ π : UnaryType τ, typeCount M π < d → typeCount M π = typeCount M' π) ∧
    (∀ π : UnaryType τ, typeCount M' π < d → typeCount M' π = typeCount M π)

lemma equivD_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : equivD d M M' ↔
      (∀ π : UnaryType τ, typeCount M π < d → typeCount M π = typeCount M' π) ∧
      (∀ π : UnaryType τ, typeCount M' π < d → typeCount M' π = typeCount M π) := Iff.rfl

theorem equivD_iff_symm {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) :
    equivD d M M' ↔ ∀ π : UnaryType τ, min (typeCount M π) d = min (typeCount M' π) d := by
  constructor
  · rintro ⟨h₁, h₂⟩ π
    by_cases hm : typeCount M π < d
    · have := h₁ π hm; omega
    · by_cases hm' : typeCount M' π < d
      · have := h₂ π hm'; omega
      · omega
  · intro h; refine ⟨fun π hlt ↦ ?_, fun π hlt ↦ ?_⟩ <;> have := h π <;> omega

theorem equivD_iff_or_lt {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : equivD d M M' ↔
      ∀ π : UnaryType τ, typeCount M π < d ∨ typeCount M' π < d →
        typeCount M π = typeCount M' π := by
  rw [equivD_def]
  exact ⟨fun ⟨h₁, h₂⟩ π h ↦ h.elim (h₁ π) (fun hlt ↦ (h₂ π hlt).symm),
    fun h ↦ ⟨fun π hlt ↦ h π (Or.inl hlt), fun π hlt ↦ (h π (Or.inr hlt)).symm⟩⟩

instance instDecidableEquivD {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : Decidable (equivD d M M') :=
  decidable_of_iff (∀ π : UnaryType τ, min (typeCount M π) d = min (typeCount M' π) d)
    (equivD_iff_symm d M M').symm

@[refl] theorem equivD_refl {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : equivD d M M := (equivD_iff_symm d M M).2 fun _ ↦ rfl

@[symm] theorem equivD_symm {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') : equivD d M' M :=
  (equivD_iff_symm d M' M).2 fun π ↦ ((equivD_iff_symm d M M').1 h π).symm

@[trans] theorem equivD_trans {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M₁ M₂ M₃ : UnaryModel τ n} (h₁₂ : equivD d M₁ M₂) (h₂₃ : equivD d M₂ M₃) :
    equivD d M₁ M₃ := (equivD_iff_symm d M₁ M₃).2 fun π ↦
  ((equivD_iff_symm d M₁ M₂).1 h₁₂ π).trans ((equivD_iff_symm d M₂ M₃).1 h₂₃ π)

theorem Isomorphic.equivD {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    {M M' : UnaryModel τ n} (h : Isomorphic M M') : equivD d M M' :=
  (equivD_iff_symm d M M').2 fun π ↦ by rw [h.typeCount_eq π]

private lemma bigAnd_ind {τ : Type*} (P : UnaryFormula τ → Prop)
    (hAnd : ∀ φ ψ, P φ → P ψ → P (.and φ ψ)) :
    ∀ (L : List (UnaryFormula τ)) (dflt : UnaryFormula τ),
      (∀ φ ∈ L, P φ) → P dflt → P (UnaryFormula.bigAnd L dflt)
  | [], _, _, hd => hd
  | [φ], _, hL, _ => hL φ (by simp)
  | φ :: ψ :: rest, dflt, hL, hd =>
    hAnd _ _ (hL φ (by simp))
      (bigAnd_ind P hAnd (ψ :: rest) dflt (fun χ hχ ↦ hL χ (by simp [hχ])) hd)

/-- Characteristic quantifier-free formula `π(x)` expressing that variable `x` realizes `π`. -/
def typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ] (π : UnaryType τ) (x : ℕ) :
    UnaryFormula τ :=
  UnaryFormula.bigAnd ((Finset.univ : Finset τ).toList.map fun P ↦
    if P ∈ π then UnaryFormula.pred P x else UnaryFormula.npred P x) (.eq x x)

lemma typeFormula_def {τ : Type*} [Fintype τ] [DecidableEq τ] (π : UnaryType τ) (x : ℕ) :
    typeFormula π x = UnaryFormula.bigAnd ((Finset.univ : Finset τ).toList.map fun P ↦
      if P ∈ π then UnaryFormula.pred P x else UnaryFormula.npred P x) (.eq x x) := rfl

@[simp] theorem isQF_typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).IsQF := by
  refine bigAnd_ind UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) _ (.eq x x) (fun φ hφ ↦ ?_)
    (by simp)
  rcases List.mem_map.1 hφ with ⟨P, _, rfl⟩; split_ifs <;> simp

@[simp] theorem quantifierRank_typeFormula {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).quantifierRank = 0 :=
  (UnaryFormula.isQF_iff_quantifierRank_eq_zero _).1 (isQF_typeFormula π x)

theorem freeVars_typeFormula_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (x : ℕ) : (typeFormula π x).freeVars ⊆ {x} := by
  refine bigAnd_ind (fun φ ↦ φ.freeVars ⊆ {x}) (fun _ _ ↦ Finset.union_subset) _ (.eq x x)
    (fun φ hφ ↦ ?_) (by simp)
  rcases List.mem_map.1 hφ with ⟨P, _, rfl⟩; split_ifs <;> simp

private lemma realize_eq_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (x y : ℕ) :
    Realize S s (.eq x y) ↔ ∃ a b, s x = some a ∧ s y = some b ∧ a = b := Iff.rfl
private lemma realize_neq_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (x y : ℕ) :
    Realize S s (.neq x y) ↔ ∃ a b, s x = some a ∧ s y = some b ∧ a ≠ b := Iff.rfl
private lemma realize_pred_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (P : τ) (x : ℕ) :
    Realize S s (.pred P x) ↔ ∃ a, s x = some a ∧ holds S P a := Iff.rfl
private lemma realize_npred_iff {τ M : Type*} (S : (unaryLang τ).Structure M)
    (s : Interp M) (P : τ) (x : ℕ) :
    Realize S s (.npred P x) ↔ ∃ a, s x = some a ∧ ¬ holds S P a := Iff.rfl

theorem realize_typeFormula {τ M : Type*} [Fintype τ] [DecidableEq τ]
    (S : (unaryLang τ).Structure M) (π : UnaryType τ) {x : ℕ} {s : Interp M} {a : M}
    (hx : s x = some a) : Realize S s (typeFormula π x) ↔ typeOf S a = π := by
  classical
  cases hlist : (Finset.univ : Finset τ).toList with
  | nil =>
    have hempty : ∀ P : τ, False := fun P ↦ by
      have hm := Finset.mem_toList.2 (Finset.mem_univ P); rw [hlist] at hm; simp at hm
    have hπ : typeOf S a = π := by ext P; exact False.elim (hempty P)
    rw [typeFormula, hlist]; change Realize S s (.eq x x) ↔ _
    simp [realize_eq_iff, hx, hπ]
  | cons _ _ =>
    have hne : ((Finset.univ : Finset τ).toList.map fun P ↦
        if P ∈ π then UnaryFormula.pred P x else UnaryFormula.npred P x) ≠ [] := by simp [hlist]
    rw [typeFormula, realize_bigAnd _ _ _ _ hne]
    constructor
    · intro h; ext P; rw [mem_typeOf_iff]
      have hP := h _ (List.mem_map.2 ⟨P, Finset.mem_toList.2 (Finset.mem_univ P), rfl⟩)
      by_cases hmem : P ∈ π
      · simp only [hmem, ↓reduceIte, realize_pred_iff, hx, Option.some.injEq,
          exists_eq_left'] at hP
        exact iff_of_true hP hmem
      · simp only [hmem, ↓reduceIte, realize_npred_iff, hx, Option.some.injEq,
          exists_eq_left'] at hP
        exact iff_of_false hP hmem
    · intro hEq φ hφ; subst hEq
      rcases List.mem_map.1 hφ with ⟨P, _, rfl⟩
      by_cases hmem : P ∈ typeOf S a
      · simp [hmem, realize_pred_iff, hx, (mem_typeOf_iff S a P).1 hmem]
      · have hnot : ¬ holds S P a := fun hh ↦ hmem ((mem_typeOf_iff S a P).2 hh)
        simpa [hmem, realize_npred_iff, hx] using hnot

/-- Prepend `k` existential quantifiers binding variables `0, ..., k - 1`. -/
def exPrefix {τ : Type*} : ℕ → UnaryFormula τ → UnaryFormula τ
  | 0, φ => φ
  | m + 1, φ => .ex m (exPrefix m φ)

lemma exPrefix_def {τ : Type*} (k : ℕ) (φ : UnaryFormula τ) :
    exPrefix k φ = match k with | 0 => φ | m + 1 => .ex m (exPrefix m φ) := by cases k <;> rfl

theorem freeVars_exPrefix {τ : Type*} (k : ℕ) (φ : UnaryFormula τ) :
    (exPrefix k φ).freeVars = φ.freeVars \ Finset.range k := by
  induction k with
  | zero => simp [exPrefix]
  | succ m ih => simp [exPrefix, ih, Finset.range_add_one, Finset.sdiff_insert]

@[simp] theorem quantifierRank_exPrefix {τ : Type*} (k : ℕ) (φ : UnaryFormula τ) :
    (exPrefix k φ).quantifierRank = φ.quantifierRank + k := by
  induction k with
  | zero => simp [exPrefix]
  | succ m ih => simp [exPrefix, ih, Nat.add_assoc]

private def updateFin {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) : Interp M :=
  fun x ↦ if hx : x < k then some (f ⟨x, hx⟩) else s x

private lemma updateFin_snoc {M : Type*} {k : ℕ} (s : Interp M) (f : Fin k → M) (a : M) :
    updateFin (s.update k a) f = updateFin s (Fin.snoc f a) := by
  ext x
  by_cases hxk : x < k
  · have hx1 : x < k + 1 := Nat.lt_succ_of_lt hxk
    simp only [updateFin, hxk, ↓reduceDIte, hx1]
    rw [show (⟨x, hx1⟩ : Fin (k + 1)) = (⟨x, hxk⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc]
  · by_cases hxeq : x = k
    · subst hxeq
      simp only [updateFin, lt_self_iff_false, ↓reduceDIte, Nat.lt_succ_self, Interp.update_self]
      rw [show (⟨x, Nat.lt_succ_self x⟩ : Fin (x + 1)) = Fin.last x from rfl, Fin.snoc_last]
    · have hnot : ¬ x < k + 1 := by omega
      simp [updateFin, hxk, hnot, hxeq]

private lemma realize_exPrefix {τ M : Type*} (S : (unaryLang τ).Structure M) (φ : UnaryFormula τ) :
    ∀ (k : ℕ) (s : Interp M),
      Realize S s (exPrefix k φ) ↔ ∃ f : Fin k → M, Realize S (updateFin s f) φ
  | 0, s => by
    have hupd : ∀ f : Fin 0 → M, updateFin s f = s := fun _ ↦ by ext x; simp [updateFin]
    simp only [exPrefix, hupd]; exact ⟨fun h ↦ ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | m + 1, s => by
    simp only [exPrefix, realize_ex, realize_exPrefix S φ m, updateFin_snoc]
    exact ⟨fun ⟨a, f, hf⟩ ↦ ⟨Fin.snoc f a, hf⟩,
      fun ⟨g, hg⟩ ↦ ⟨g (Fin.last m), Fin.init g, by simpa [Fin.snoc_init_self] using hg⟩⟩

/-- Quantifier-free body of `atLeastSentence π k`. -/
def atLeastBody {τ : Type*} [Fintype τ] [DecidableEq τ] (π : UnaryType τ) (k : ℕ) :
    UnaryFormula τ :=
  UnaryFormula.bigAnd ((List.range k).map (typeFormula π) ++
    (List.range k).flatMap fun i ↦ ((List.range i).map fun j ↦ UnaryFormula.neq j i)) (.eq 0 0)

/-- Sentence expressing that there exist at least `k` distinct points realizing type `π`
(intended for `1 ≤ k`). -/
def atLeastSentence {τ : Type*} [Fintype τ] [DecidableEq τ] (π : UnaryType τ) (k : ℕ) :
    UnaryFormula τ := exPrefix k (atLeastBody π k)

lemma atLeastSentence_def {τ : Type*} [Fintype τ] [DecidableEq τ] (π : UnaryType τ) (k : ℕ) :
    atLeastSentence π k = exPrefix k (atLeastBody π k) := rfl

private lemma isQF_atLeastBody {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (k : ℕ) : (atLeastBody π k).IsQF := by
  refine bigAnd_ind UnaryFormula.IsQF (fun _ _ h₁ h₂ ↦ ⟨h₁, h₂⟩) _ (.eq 0 0) (fun φ hφ ↦ ?_)
    (by simp)
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hφ
  rcases hφ with ⟨i, _, rfl⟩ | ⟨i, _, j, _, rfl⟩ <;> simp

private lemma freeVars_atLeastBody_subset {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) {k : ℕ} (hk : 1 ≤ k) : (atLeastBody π k).freeVars ⊆ Finset.range k := by
  refine bigAnd_ind (fun φ ↦ φ.freeVars ⊆ Finset.range k) (fun _ _ ↦ Finset.union_subset) _
    (.eq 0 0) (fun φ hφ ↦ ?_) (by
      change ({0, 0} : Finset ℕ) ⊆ Finset.range k
      simp only [Finset.mem_singleton, Finset.insert_eq_of_mem,
        Finset.singleton_subset_iff, Finset.mem_range]
      exact hk)
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hφ
  rcases hφ with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
  · exact (freeVars_typeFormula_subset π i).trans (by simp [hi])
  · change ({j, i} : Finset ℕ) ⊆ Finset.range k
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
    exact ⟨by omega, hi⟩

theorem isSentence_atLeastSentence {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) {k : ℕ} (hk : 1 ≤ k) : (atLeastSentence π k).IsSentence := by
  rw [UnaryFormula.isSentence_def, atLeastSentence, freeVars_exPrefix,
    Finset.sdiff_eq_empty_iff_subset]
  exact freeVars_atLeastBody_subset π hk

@[simp] theorem quantifierRank_atLeastSentence {τ : Type*} [Fintype τ] [DecidableEq τ]
    (π : UnaryType τ) (k : ℕ) : (atLeastSentence π k).quantifierRank = k := by
  rw [atLeastSentence, quantifierRank_exPrefix,
    (UnaryFormula.isQF_iff_quantifierRank_eq_zero _).1 (isQF_atLeastBody π k), zero_add]

theorem satSentence_atLeastSentence_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) (π : UnaryType τ) {k : ℕ} (hk : 1 ≤ k) :
    SatSentence M (atLeastSentence π k) ↔ k ≤ typeCount M π := by
  rw [satSentence_def, atLeastSentence, realize_exPrefix]
  let L := (List.range k).map (typeFormula π) ++
    (List.range k).flatMap fun i ↦ ((List.range i).map fun j ↦ UnaryFormula.neq j i)
  have hne : L ≠ [] := fun hemp ↦ by
    have hm : typeFormula π 0 ∈ L :=
      List.mem_append_left _ (List.mem_map.2 ⟨0, List.mem_range.2 hk, rfl⟩)
    rw [hemp] at hm; simp at hm
  have hneq_mem : ∀ {a b : Fin k}, a.1 < b.1 → UnaryFormula.neq a.1 b.1 ∈ L := fun {a b} hab ↦
    List.mem_append_right _ (List.mem_flatMap.2 ⟨b.1, List.mem_range.2 b.2,
      List.mem_map.2 ⟨a.1, List.mem_range.2 hab, rfl⟩⟩)
  have hbody : ∀ f : Fin k → Fin n,
      Realize M (updateFin emptyInterp f) (atLeastBody π k) ↔
        (∀ i : Fin k, typeOf M (f i) = π) ∧ Function.Injective f := fun f ↦ by
    rw [atLeastBody, realize_bigAnd _ _ _ _ hne]
    constructor
    · intro h
      have hne_lt : ∀ {a b : Fin k}, a.1 < b.1 → f a ≠ f b := fun {a b} hlt ↦ by
        simpa [realize_neq_iff, updateFin, a.2, b.2] using h _ (hneq_mem hlt)
      refine ⟨fun i ↦ (realize_typeFormula M π (by simp [updateFin, i.2])).1
        (h _ (List.mem_append_left _ (List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩))),
        fun i j hij ↦ by_contra fun hne_ij ↦ ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_ij) with hlt | hlt
      · exact hne_lt hlt hij
      · exact hne_lt hlt hij.symm
    · rintro ⟨htype, hinj⟩ ψ hψ
      simp only [L, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap] at hψ
      rcases hψ with ⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, rfl⟩
      · exact (realize_typeFormula M π (by simp [updateFin, hi])).2 (htype ⟨i, hi⟩)
      · simp only [realize_neq_iff, updateFin, hi, Nat.lt_trans hj hi, ↓reduceDIte,
          Option.some.injEq, exists_and_left, exists_eq_left']
        intro heq; have := hinj heq; simp only [Fin.mk.injEq] at this; omega
  simp_rw [hbody]
  let S := Finset.univ.filter (fun a : Fin n ↦ typeOf M a = π)
  constructor
  · rintro ⟨f, htype, hinj⟩
    let g : Fin k → S := fun i ↦ ⟨f i, Finset.mem_filter.2 ⟨Finset.mem_univ _, htype i⟩⟩
    have hc := Fintype.card_le_of_injective g fun _ _ h ↦ hinj (congr_arg Subtype.val h)
    rw [Fintype.card_fin, Fintype.card_coe] at hc; exact hc
  · intro hle
    have hS : k ≤ S.card := by simpa [typeCount, S] using hle
    let eS : S ≃ Fin S.card := S.equivFin
    refine ⟨fun i ↦ (eS.symm (Fin.castLE hS i)).1,
      fun i ↦ (Finset.mem_filter.1 (eS.symm (Fin.castLE hS i)).2).2,
      fun i j hij ↦ Fin.castLE_injective hS (eS.symm.injective (Subtype.ext hij))⟩

private lemma fin_cases_last {m : ℕ} (i : Fin (m + 1)) :
    i = Fin.last m ∨ ∃ i' : Fin m, i = i'.castSucc :=
  if h : i.1 = m then Or.inl (Fin.ext h) else Or.inr ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩

private lemma extend_of_equivD {τ : Type*} [Fintype τ] [DecidableEq τ] {n d m : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') (hm : m < d) (a b : Fin m → Fin n)
    (ht : ∀ i : Fin m, typeOf M (a i) = typeOf M' (b i))
    (heq : ∀ i j : Fin m, a i = a j ↔ b i = b j) (x : Fin n) :
    ∃ y : Fin n,
      (∀ i : Fin (m + 1),
        typeOf M ((Fin.snoc a x : Fin (m + 1) → Fin n) i) =
        typeOf M' ((Fin.snoc b y : Fin (m + 1) → Fin n) i)) ∧
      (∀ i j : Fin (m + 1),
        (Fin.snoc a x : Fin (m + 1) → Fin n) i = (Fin.snoc a x : Fin (m + 1) → Fin n) j ↔
        (Fin.snoc b y : Fin (m + 1) → Fin n) i = (Fin.snoc b y : Fin (m + 1) → Fin n) j) := by
  classical
  by_cases hmem : ∃ i : Fin m, a i = x
  · obtain ⟨i₀, hi₀⟩ := hmem
    refine ⟨b i₀, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rcases fin_cases_last i with rfl | ⟨_, rfl⟩ <;> simp [← hi₀, ht]
    · rcases fin_cases_last i with rfl | ⟨i', rfl⟩ <;>
        rcases fin_cases_last j with rfl | ⟨j', rfl⟩ <;> simp [← hi₀, heq]
  · push Not at hmem
    let π := typeOf M x
    let S := Finset.univ.filter (fun z : Fin n ↦ typeOf M z = π)
    let S' := Finset.univ.filter (fun z : Fin n ↦ typeOf M' z = π)
    let I := Finset.univ.filter (fun i : Fin m ↦ typeOf M (a i) = π)
    let A := I.image a; let B := I.image b
    have hxA : x ∉ A := fun hx ↦ by
      rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩; exact hmem i hi
    have hAS_lt : A.card < S.card := by
      have hsub : insert x A ⊆ S := Finset.insert_subset_iff.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, fun z hz ↦ by
          rcases Finset.mem_image.1 hz with ⟨i, hi, rfl⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩⟩
      have hcard := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hxA] at hcard; omega
    have hBA : B.card ≤ A.card := by
      let g : {z : Fin n // z ∈ B} → {w : Fin n // w ∈ A} := fun ⟨_, hz⟩ ↦
        ⟨a (Classical.choose (Finset.mem_image.1 hz)),
          Finset.mem_image.2 ⟨_, (Classical.choose_spec (Finset.mem_image.1 hz)).1, rfl⟩⟩
      simpa [Fintype.card_coe] using Fintype.card_le_of_injective g fun ⟨_, hz₁⟩ ⟨_, hz₂⟩ heqg ↦
        Subtype.ext ((Classical.choose_spec (Finset.mem_image.1 hz₁)).2.symm.trans
          (((heq _ _).1 (congr_arg Subtype.val heqg)).trans
            (Classical.choose_spec (Finset.mem_image.1 hz₂)).2))
    have hBS'_lt : B.card < S'.card := by
      by_cases hlt : typeCount M π < d
      · have hEq : S.card = S'.card := by simpa [S, S', typeCount] using h.1 π hlt
        omega
      · have hsym := (equivD_iff_symm d M M').1 h π
        have hS' : d ≤ S'.card := by change d ≤ typeCount M' π; omega
        have hBm : B.card ≤ m := Finset.card_image_le.trans
          ((Finset.card_filter_le _ _).trans (by simp))
        omega
    obtain ⟨y, hy⟩ : (S' \ B).Nonempty := Finset.sdiff_nonempty.2 fun hsub ↦
      absurd (Finset.card_le_card hsub) (not_le_of_gt hBS'_lt)
    rw [Finset.mem_sdiff] at hy
    have hy_type : typeOf M' y = π := (Finset.mem_filter.1 hy.1).2
    have hnot_b : ∀ i : Fin m, b i ≠ y := fun i hbi ↦ hy.2 <| Finset.mem_image.2
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [ht i, hbi, hy_type]⟩, hbi⟩
    refine ⟨y, fun i ↦ ?_, fun i j ↦ ?_⟩
    · rcases fin_cases_last i with rfl | ⟨_, rfl⟩ <;> simp [π, hy_type, ht]
    · rcases fin_cases_last i with rfl | ⟨i', rfl⟩ <;>
        rcases fin_cases_last j with rfl | ⟨j', rfl⟩
      · simp
      · simp [Ne.symm (hmem j'), Ne.symm (hnot_b j')]
      · simp [hmem i', hnot_b i']
      · simp [heq i' j']

private lemma sameAtomicType_of_typeOf_eq {τ : Type*} [Fintype τ] {n m : ℕ}
    {M M' : UnaryModel τ n} (a b : Fin m → Fin n)
    (ht : ∀ i : Fin m, typeOf M (a i) = typeOf M' (b i))
    (heq : ∀ i j : Fin m, a i = a j ↔ b i = b j) :
    @TauCeti.SameAtomicType (unaryLang τ) m (Fin n) (Fin n) M M'
      (instIsRelationalUnaryLang τ) a b := by
  rw [@TauCeti.sameAtomicType_iff (unaryLang τ) m (Fin n) (Fin n) M M'
    (instIsRelationalUnaryLang τ) a b]
  refine ⟨heq, fun {l} r f ↦ ?_⟩
  cases l with
  | zero => exact PEmpty.elim r
  | succ l => cases l with
    | zero =>
      let r' : τ := r
      have haf : a ∘ f = ![a (f 0)] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      have hbf : b ∘ f = ![b (f 0)] := funext fun i ↦ by rw [Fin.eq_zero i]; rfl
      change M.RelMap (n := 1) r' (a ∘ f) ↔ M'.RelMap (n := 1) r' (b ∘ f)
      rw [haf, hbf]; change holds M r' (a (f 0)) ↔ holds M' r' (b (f 0))
      rw [← mem_typeOf_iff, ← mem_typeOf_iff, ht (f 0)]
    | succ l => exact PEmpty.elim r

private theorem equivD_bfEquiv_aux {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} :
    ∀ (k m : ℕ), equivD d M M' → k + m ≤ d →
      ∀ (a b : Fin m → Fin n),
        (∀ i : Fin m, typeOf M (a i) = typeOf M' (b i)) →
        (∀ i j : Fin m, a i = a j ↔ b i = b j) →
        @TauCeti.BFEquiv (unaryLang τ) _ (Fin n) (Fin n) M M' (k : Ordinal.{0}) m a b
  | 0, m, _, _, a, b, ht, heq => by
    rw [Nat.cast_zero, @TauCeti.BFEquiv.zero (unaryLang τ) _ (Fin n) (Fin n) M M' m a b]
    exact sameAtomicType_of_typeOf_eq a b ht heq
  | k + 1, m, h, hkm, a, b, ht, heq => by
    rw [Nat.cast_succ, @TauCeti.BFEquiv.add_one (unaryLang τ) _ (Fin n) (Fin n) M M' m k a b]
    refine ⟨equivD_bfEquiv_aux k m h (by omega) a b ht heq, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, hty, heqy⟩ := extend_of_equivD h (by omega) a b ht heq x
      exact ⟨y, equivD_bfEquiv_aux k (m + 1) h (by omega) _ _ hty heqy⟩
    · obtain ⟨x, htx, heqx⟩ := extend_of_equivD (equivD_symm h) (by omega) b a
        (fun i ↦ (ht i).symm) (fun i j ↦ (heq i j).symm) y
      exact ⟨x, equivD_bfEquiv_aux k (m + 1) h (by omega) _ _
        (fun i ↦ (htx i).symm) (fun i j ↦ (heqx i j).symm)⟩

theorem equivD_bfEquiv {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    {M M' : UnaryModel τ n} (h : equivD d M M') :
    @TauCeti.BFEquiv (unaryLang τ) _ (Fin n) (Fin n) M M' (d : Ordinal.{0}) 0
      Fin.elim0 Fin.elim0 :=
  equivD_bfEquiv_aux d 0 h le_rfl Fin.elim0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)

theorem equivD_boundedRankEquiv {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    {M M' : UnaryModel τ n} (h : equivD d M M') :
    @FirstOrder.Language.BoundedRankEquiv (unaryLang τ) (Fin n) (Fin n) M M' d 0
      Fin.elim0 Fin.elim0 :=
  @TauCeti.BFEquiv.boundedRankEquiv (unaryLang τ) (Fin n) (Fin n) M M'
    (instIsRelationalUnaryLang τ) d 0 Fin.elim0 Fin.elim0 (equivD_bfEquiv d h)

private lemma satSentence_iff_of_boundedRankEquiv {τ : Type*} {n d : ℕ} {M M' : UnaryModel τ n}
    (hbr : @FirstOrder.Language.BoundedRankEquiv (unaryLang τ) (Fin n) (Fin n) M M' d 0
      Fin.elim0 Fin.elim0)
    {φ : UnaryFormula τ} (hs : φ.IsSentence) (hr : φ.quantifierRank ≤ d) :
    SatSentence M φ ↔ SatSentence M' φ := by
  cases n with
  | zero => have hEq : M = M' := by ext P a; exact Fin.elim0 a
            subst hEq; rfl
  | succ m =>
    have _ : Nonempty (Fin (m + 1)) := ⟨0⟩
    have hsub : ∀ (S : (unaryLang τ).Structure (Fin (m + 1)))
        (v : Empty → Fin (m + 1)) (xs : Fin 0 → Fin (m + 1)),
        @BoundedFormula.Realize (unaryLang τ) (Fin (m + 1)) S Empty 0 (φ.toSentence hs) v xs ↔
        @BoundedFormula.Realize (unaryLang τ) (Fin (m + 1)) S Empty 0 (φ.toSentence hs)
          Empty.elim Fin.elim0 := fun S v xs ↦ by
      rw [Subsingleton.elim v Empty.elim, Subsingleton.elim xs Fin.elim0]
    rw [realize_toSentence M φ hs, realize_toSentence M' φ hs]
    simp only [Sentence.Realize, Formula.Realize, hsub M, hsub M']
    exact hbr (φ.toSentence hs) (by simpa using hr)

/-- `equivD d M M'` coincides with `FO_d`-equivalence over `UnaryFormula τ`. -/
theorem equivD_iff_fo_d {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (M M' : UnaryModel τ n) :
    equivD d M M' ↔
      ∀ φ : UnaryFormula τ, φ.IsSentence → φ.quantifierRank ≤ d →
        (SatSentence M φ ↔ SatSentence M' φ) := by
  refine ⟨fun h _ hs hr ↦ satSentence_iff_of_boundedRankEquiv (equivD_boundedRankEquiv d h) hs hr,
    fun h ↦ ?_⟩
  by_contra hnot; rw [equivD_iff_symm] at hnot; push Not at hnot
  obtain ⟨π, hne⟩ := hnot
  have hsep : ∀ {M₁ M₂ : UnaryModel τ n}, typeCount M₁ π < d → typeCount M₁ π < typeCount M₂ π →
      (∀ φ : UnaryFormula τ, φ.IsSentence → φ.quantifierRank ≤ d →
        (SatSentence M₁ φ ↔ SatSentence M₂ φ)) → False := by
    intro M₁ M₂ hlt₁ hlt₂ hall
    let k := typeCount M₁ π + 1
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hsat := (hall (atLeastSentence π k) (isSentence_atLeastSentence π hk1)
      (by simp [k, hlt₁])).2 ((satSentence_atLeastSentence_iff M₂ π hk1).2 hlt₂)
    have hle := (satSentence_atLeastSentence_iff M₁ π hk1).1 hsat; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsep (by omega) (by omega) h
  · exact hsep (by omega) (by omega) fun φ hs hr ↦ (h φ hs hr).symm

/-- `equivD d M M'` coincides with Mathlib `BoundedRankEquiv d` on empty tuples. -/
theorem equivD_iff_boundedRankEquiv {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M M' : UnaryModel τ n) :
    equivD d M M' ↔
      @FirstOrder.Language.BoundedRankEquiv (unaryLang τ) (Fin n) (Fin n) M M' d 0
        Fin.elim0 Fin.elim0 :=
  ⟨equivD_boundedRankEquiv d, fun hbr ↦ (equivD_iff_fo_d M M').2 fun _ hs hr ↦
    satSentence_iff_of_boundedRankEquiv hbr hs hr⟩

/-- The truncated type-count tuple `(min |π|_M d)_π` characterizing the `≡_d`-class of `M`. -/
def equivDTuple {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) (π : UnaryType τ) : ℕ := min (typeCount M π) d

lemma equivDTuple_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) (π : UnaryType τ) : equivDTuple d M π = min (typeCount M π) d := rfl

theorem equivD_iff_equivDTuple_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M M' : UnaryModel τ n) : equivD d M M' ↔ equivDTuple d M = equivDTuple d M' := by
  rw [equivD_iff_symm, funext_iff]; rfl

/-- Characterization predicate for tuples `m : UnaryType τ → ℕ` realized by some `≡_d`-class. -/
def IsValidEquivDTuple {τ : Type*} [Fintype τ] (n d : ℕ) (m : UnaryType τ → ℕ) : Prop :=
  (∀ π : UnaryType τ, m π ≤ d) ∧ (∑ π : UnaryType τ, m π ≤ n) ∧
    (∑ π : UnaryType τ, m π < n → ∃ π : UnaryType τ, m π = d)

lemma isValidEquivDTuple_def {τ : Type*} [Fintype τ] (n d : ℕ) (m : UnaryType τ → ℕ) :
    IsValidEquivDTuple n d m ↔ (∀ π : UnaryType τ, m π ≤ d) ∧ (∑ π : UnaryType τ, m π ≤ n) ∧
      (∑ π : UnaryType τ, m π < n → ∃ π : UnaryType τ, m π = d) := Iff.rfl

/-- `m` arises as `equivDTuple d M` for some `UnaryModel τ n` iff `IsValidEquivDTuple n d m`. -/
theorem isValidEquivDTuple_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (m : UnaryType τ → ℕ) :
    (∃ M : UnaryModel τ n, ∀ π : UnaryType τ, equivDTuple d M π = m π) ↔
      IsValidEquivDTuple n d m := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨fun π ↦ by rw [← hM π, equivDTuple_def]; exact min_le_right _ _, ?_, fun hlt ↦ ?_⟩
    · calc ∑ π : UnaryType τ, m π
          = ∑ π : UnaryType τ, equivDTuple d M π := Finset.sum_congr rfl fun π _ ↦ (hM π).symm
        _ ≤ ∑ π : UnaryType τ, typeCount M π := Finset.sum_le_sum fun π _ ↦ min_le_left _ _
        _ = n := sum_typeCount M
    · have hsum : ∑ π : UnaryType τ, equivDTuple d M π < ∑ π : UnaryType τ, typeCount M π := by
        rw [sum_typeCount]; simpa [← hM] using hlt
      obtain ⟨π, _, hπ⟩ := Finset.exists_lt_of_sum_lt hsum
      rw [equivDTuple_def] at hπ; refine ⟨π, ?_⟩; rw [← hM π, equivDTuple_def]; omega
  · rintro ⟨hle, hsum, hlt⟩
    by_cases heq : ∑ π : UnaryType τ, m π = n
    · obtain ⟨M, hM⟩ := exists_unaryModel_of_counts m heq
      exact ⟨M, fun π ↦ by rw [equivDTuple_def, hM π, min_eq_left (hle π)]⟩
    · obtain ⟨π₀, hπ₀⟩ := hlt (lt_of_le_of_ne hsum heq)
      let rem := n - ∑ π : UnaryType τ, m π
      let c : UnaryType τ → ℕ := fun π ↦ if π = π₀ then m π + rem else m π
      have hc : ∑ π : UnaryType τ, c π = n := by
        rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ π₀)]
        have hrest : ∑ π ∈ Finset.univ.erase π₀, c π = ∑ π ∈ Finset.univ.erase π₀, m π :=
          Finset.sum_congr rfl fun π hπ ↦ ite_eq_right (Finset.mem_erase.1 hπ).1
        have hsplit := Finset.add_sum_erase Finset.univ m (Finset.mem_univ π₀)
        rw [hrest]; simp only [c, ↓reduceIte]; omega
      obtain ⟨M, hM⟩ := exists_unaryModel_of_counts c hc
      refine ⟨M, fun π ↦ ?_⟩; rw [equivDTuple_def, hM π]
      by_cases hπ : π = π₀
      · subst hπ; simp only [c, ↓reduceIte, hπ₀]; exact min_eq_right (Nat.le_add_right d rem)
      · simp only [c, hπ, ↓reduceIte]; exact min_eq_left (hle π)

/-- When a realized `≡_d`-tuple sums to `n`, its `≡_d`-class is an isomorphism class. -/
theorem isomorphic_class_of_sum_eq_n {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {m : UnaryType τ → ℕ} (hsum : ∑ π : UnaryType τ, m π = n)
    {M : UnaryModel τ n} (hM : ∀ π : UnaryType τ, equivDTuple d M π = m π)
    (M' : UnaryModel τ n) : equivD d M M' ↔ Isomorphic M M' := by
  refine ⟨fun heqv ↦ ?_, fun hiso ↦ hiso.equivD d⟩
  rw [isomorphic_iff_typeCount_eq]
  have hle₁ : ∀ π : UnaryType τ, m π ≤ typeCount M π := fun π ↦
    (hM π ▸ equivDTuple_def d M π ▸ min_le_left _ _)
  have hle₂ : ∀ π : UnaryType τ, m π ≤ typeCount M' π := fun π ↦ by
    have hsym := (equivD_iff_symm d M M').1 heqv π
    rw [← equivDTuple_def, hM π] at hsym; rw [hsym]; exact min_le_left _ _
  have hEq₁ := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun π _ ↦ hle₁ π).1
    (by rw [hsum, sum_typeCount])
  have hEq₂ := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun π _ ↦ hle₂ π).1
    (by rw [hsum, sum_typeCount])
  intro π; exact (hEq₁ π (Finset.mem_univ π)).symm.trans (hEq₂ π (Finset.mem_univ π))

/-- Cardinality of the `≡_d`-equivalence class of `M₀`. -/
def equivDClassCard {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M₀ : UnaryModel τ n) : ℕ := Fintype.card {M : UnaryModel τ n // equivD d M M₀}

lemma equivDClassCard_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M₀ : UnaryModel τ n) :
    equivDClassCard d M₀ = Fintype.card {M : UnaryModel τ n // equivD d M M₀} := rfl

theorem equivDClassCard_pos {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M₀ : UnaryModel τ n) : 0 < equivDClassCard d M₀ :=
  Fintype.card_pos_iff.2 ⟨⟨M₀, equivD_refl d M₀⟩⟩

theorem card_isoClass_le_equivDClassCard {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M₀ : UnaryModel τ n) :
    Fintype.card {M : UnaryModel τ n // Isomorphic M M₀} ≤ equivDClassCard d M₀ :=
  Fintype.card_le_of_injective
    (fun (x : {M : UnaryModel τ n // Isomorphic M M₀}) ↦ ⟨x.1, x.2.equivD d⟩)
    fun _ _ h ↦ Subtype.ext (congr_arg (fun z : {M : UnaryModel τ n // equivD d M M₀} ↦ z.1) h)

/-- Decomposition of `equivDClassCard d M₀` as a sum of multinomial isomorphism-class sizes. -/
theorem equivDClassCard_eq_sum {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M₀ : UnaryModel τ n) :
    equivDClassCard d M₀ =
      ∑ c ∈ (Finset.piAntidiag Finset.univ n).filter
          (fun c ↦ ∀ π : UnaryType τ, min (c π) d = min (typeCount M₀ π) d),
        Nat.multinomial Finset.univ c := by
  classical
  let S := (Finset.piAntidiag Finset.univ n).filter
    (fun c ↦ ∀ π : UnaryType τ, min (c π) d = min (typeCount M₀ π) d)
  let Φ : {M : UnaryModel τ n // equivD d M M₀} → UnaryType τ → ℕ := fun M ↦ typeCount M.1
  have hmem : ∀ M ∈ (Finset.univ : Finset {M : UnaryModel τ n // equivD d M M₀}), Φ M ∈ S :=
    fun M _ ↦ Finset.mem_filter.2
      ⟨Finset.mem_piAntidiag.2 ⟨sum_typeCount M.1, fun _ _ ↦ Finset.mem_univ _⟩,
        (equivD_iff_symm d M.1 M₀).1 M.2⟩
  rw [equivDClassCard_def, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmem]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  obtain ⟨M_c, hM_c⟩ := exists_unaryModel_of_counts c
    (Finset.mem_piAntidiag.1 (Finset.mem_filter.1 hc).1).1
  have heqv_c : equivD d M_c M₀ :=
    (equivD_iff_symm d M_c M₀).2 fun π ↦ by rw [hM_c π, (Finset.mem_filter.1 hc).2 π]
  let e : {M : {M : UnaryModel τ n // equivD d M M₀} // Φ M = c} ≃
      {M : UnaryModel τ n // Isomorphic M M_c} :=
    { toFun := fun ⟨⟨M, _⟩, hΦ⟩ ↦ ⟨M, (isomorphic_iff_typeCount_eq M M_c).2 fun π ↦ by
        rw [hM_c π]; exact congr_fun hΦ π⟩
      invFun := fun ⟨M, hIso⟩ ↦ ⟨⟨M, equivD_trans (hIso.equivD d) heqv_c⟩,
        funext fun π ↦ (hIso.typeCount_eq π).symm.trans (hM_c π)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hmult : Nat.multinomial Finset.univ c = Nat.multinomial Finset.univ (typeCount M_c) :=
    Nat.multinomial_congr fun π _ ↦ (hM_c π).symm
  rw [← Fintype.card_subtype, Fintype.card_congr e, card_isoClass_eq_multinomial M_c, ← hmult]

theorem multinomial_le_equivDClassCard {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M₀ : UnaryModel τ n} {c : UnaryType τ → ℕ} (hsum : ∑ π : UnaryType τ, c π = n)
    (hmin : ∀ π : UnaryType τ, min (c π) d = min (typeCount M₀ π) d) :
    Nat.multinomial Finset.univ c ≤ equivDClassCard d M₀ := by
  rw [equivDClassCard_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_piAntidiag.2 ⟨hsum, fun _ _ ↦ Finset.mem_univ _⟩, hmin⟩)

theorem equivD.equivDClassCard_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') : equivDClassCard d M = equivDClassCard d M' :=
  Fintype.card_congr ⟨fun ⟨N, hN⟩ ↦ ⟨N, equivD_trans hN h⟩,
    fun ⟨N, hN⟩ ↦ ⟨N, equivD_trans hN (equivD_symm h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem Isomorphic.equivDClassCard_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) {M M' : UnaryModel τ n} (h : Isomorphic M M') :
    equivDClassCard d M = equivDClassCard d M' := (h.equivD d).equivDClassCard_eq

end EquivD

section ComplexityAndEntropy

/-- `φ` defines `M` with respect to `τ`-models of size `n` if it is a sentence satisfied by
precisely the models isomorphic to `M`. -/
def DefinesModel {τ : Type*} {n : ℕ} (M : UnaryModel τ n) (φ : UnaryFormula τ) : Prop :=
  φ.IsSentence ∧ ∀ M' : UnaryModel τ n, SatSentence M' φ ↔ Isomorphic M' M

lemma definesModel_def {τ : Type*} {n : ℕ} (M : UnaryModel τ n) (φ : UnaryFormula τ) :
    DefinesModel M φ ↔
      φ.IsSentence ∧ ∀ M' : UnaryModel τ n, SatSentence M' φ ↔ Isomorphic M' M := Iff.rfl

theorem Isomorphic.definesModel_iff {τ : Type*} {n : ℕ} {M M' : UnaryModel τ n}
    (h : Isomorphic M M') (φ : UnaryFormula τ) : DefinesModel M φ ↔ DefinesModel M' φ :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦
    iff_congr Iff.rfl ⟨fun hNM ↦ hNM.trans h, fun hNM' ↦ hNM'.trans h.symm⟩

private def trivialTrueSentence {τ : Type*} : UnaryFormula τ := .all 0 (.eq 0 0)

private lemma isSentence_trivialTrueSentence {τ : Type*} :
    (trivialTrueSentence (τ := τ)).IsSentence := by
  rw [UnaryFormula.isSentence_def]; simp [trivialTrueSentence]

private lemma satSentence_trivialTrueSentence {τ : Type*} {n : ℕ} (M : UnaryModel τ n) :
    SatSentence M trivialTrueSentence := by
  rw [satSentence_def, trivialTrueSentence, realize_all]; intro a; rw [realize_eq_iff]
  exact ⟨a, a, Interp.update_self _ _ _, Interp.update_self _ _ _, rfl⟩

/-- `φ` defines the `≡_d`-equivalence class of `M` over models of size `n`. -/
def DefinesClass {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) (φ : UnaryFormula τ) : Prop :=
  φ.IsSentence ∧ ∀ M' : UnaryModel τ n, SatSentence M' φ ↔ equivD d M' M

lemma definesClass_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) (φ : UnaryFormula τ) : DefinesClass d M φ ↔
      φ.IsSentence ∧ ∀ M' : UnaryModel τ n, SatSentence M' φ ↔ equivD d M' M := Iff.rfl

theorem equivD.definesClass_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') (φ : UnaryFormula τ) :
    DefinesClass d M φ ↔ DefinesClass d M' φ :=
  and_congr_right fun _ ↦ forall_congr' fun _ ↦
    iff_congr Iff.rfl ⟨fun hNM ↦ equivD_trans hNM h, fun hNM' ↦ equivD_trans hNM' (equivD_symm h)⟩

theorem Isomorphic.definesClass_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    {M M' : UnaryModel τ n} (h : Isomorphic M M') (φ : UnaryFormula τ) :
    DefinesClass d M φ ↔ DefinesClass d M' φ := (h.equivD d).definesClass_iff φ

/-- Every `≡_d`-class for `1 ≤ d` is definable by a sentence of quantifier rank at most `d`. -/
theorem exists_definesClass_rank_le {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) :
    ∃ φ : UnaryFormula τ, DefinesClass d M φ ∧ φ.quantifierRank ≤ d := by
  cases n with
  | zero =>
    refine ⟨trivialTrueSentence, ⟨isSentence_trivialTrueSentence, fun M' ↦ ?_⟩, ?_⟩
    · simp only [satSentence_trivialTrueSentence, true_iff]
      have hEq : M' = M := by ext P a; exact Fin.elim0 a
      subst hEq; exact equivD_refl d M'
    · simpa [trivialTrueSentence] using hd
  | succ m =>
    let lo : UnaryType τ → UnaryFormula τ := fun π ↦ atLeastSentence π (min (typeCount M π) d)
    let hi : UnaryType τ → UnaryFormula τ := fun π ↦ (atLeastSentence π (typeCount M π + 1)).neg
    let L := ((Finset.univ : Finset (UnaryType τ)).toList.filter
        (fun π ↦ 0 < min (typeCount M π) d)).map lo ++
      ((Finset.univ : Finset (UnaryType τ)).toList.filter
        (fun π ↦ typeCount M π < d)).map hi
    have hmem_lo : ∀ {π : UnaryType τ}, 0 < min (typeCount M π) d → lo π ∈ L := fun {π} hpos ↦
      List.mem_append_left _ (List.mem_map.2 ⟨π, List.mem_filter.2
        ⟨Finset.mem_toList.2 (Finset.mem_univ π), by simpa using hpos⟩, rfl⟩)
    have hmem_hi : ∀ {π : UnaryType τ}, typeCount M π < d → hi π ∈ L := fun {π} hlt ↦
      List.mem_append_right _ (List.mem_map.2 ⟨π, List.mem_filter.2
        ⟨Finset.mem_toList.2 (Finset.mem_univ π), by simpa using hlt⟩, rfl⟩)
    have hL_ne : L ≠ [] := by
      have hpos_ex : ∃ π : UnaryType τ, 0 < typeCount M π := by
        by_contra hnone; push Not at hnone
        have hzero : ∑ π : UnaryType τ, typeCount M π = 0 :=
          Finset.sum_eq_zero fun π _ ↦ Nat.eq_zero_of_le_zero (hnone π)
        rw [sum_typeCount] at hzero; omega
      obtain ⟨π, hπ⟩ := hpos_ex
      exact fun hemp ↦ by have h := hmem_lo (lt_min hπ hd); rw [hemp] at h; simp at h
    have hmem_elim : ∀ {ψ : UnaryFormula τ}, ψ ∈ L →
        (∃ π, 0 < min (typeCount M π) d ∧ ψ = lo π) ∨
        (∃ π, typeCount M π < d ∧ ψ = hi π) := fun hψ ↦ by
      simp only [L, List.mem_append, List.mem_map, List.mem_filter,
        Finset.mem_toList, Finset.mem_univ, decide_eq_true_eq, true_and] at hψ
      rcases hψ with ⟨π, hπ, rfl⟩ | ⟨π, hπ, rfl⟩
      · exact Or.inl ⟨π, hπ, rfl⟩
      · exact Or.inr ⟨π, hπ, rfl⟩
    refine ⟨UnaryFormula.bigAnd L trivialTrueSentence,
      ⟨bigAnd_ind UnaryFormula.IsSentence (fun _ _ h₁ h₂ ↦ by
          rw [UnaryFormula.isSentence_def] at h₁ h₂ ⊢; simp [h₁, h₂])
          L trivialTrueSentence (fun ψ hψ ↦ ?_) isSentence_trivialTrueSentence, fun M' ↦ ?_⟩,
      bigAnd_ind (fun ψ ↦ ψ.quantifierRank ≤ d) (fun _ _ ↦ max_le) L trivialTrueSentence
        (fun ψ hψ ↦ ?_) (by simpa [trivialTrueSentence] using hd)⟩
    · rcases hmem_elim hψ with ⟨π, hπ, rfl⟩ | ⟨π, _, rfl⟩
      · exact isSentence_atLeastSentence π hπ
      · rw [UnaryFormula.isSentence_neg]; exact isSentence_atLeastSentence π (Nat.le_add_left 1 _)
    · have hneg_iff : ∀ π, SatSentence M' (hi π) ↔ typeCount M' π ≤ typeCount M π := fun π ↦ by
        rw [satSentence_neg_iff M' (isSentence_atLeastSentence π (Nat.le_add_left 1 _)),
          satSentence_atLeastSentence_iff M' π (Nat.le_add_left 1 _)]; omega
      rw [satSentence_def, realize_bigAnd _ _ _ _ hL_ne]
      constructor
      · intro hsat; rw [equivD_iff_symm]; intro π
        have hlo : min (typeCount M π) d ≤ typeCount M' π := by
          by_cases hpos : 0 < min (typeCount M π) d
          · exact (satSentence_atLeastSentence_iff M' π hpos).1 (hsat _ (hmem_lo hpos))
          · omega
        by_cases hlt : typeCount M π < d
        · have := (hneg_iff π).1 (hsat _ (hmem_hi hlt)); omega
        · omega
      · intro heqv ψ hψ
        have hsym := (equivD_iff_symm d M' M).1 heqv
        rcases hmem_elim hψ with ⟨π, hπ, rfl⟩ | ⟨π, _, rfl⟩
        · rw [← satSentence_def, satSentence_atLeastSentence_iff M' π hπ]; have := hsym π; omega
        · rw [← satSentence_def, hneg_iff]; have := hsym π; omega
    · rcases hmem_elim hψ with ⟨π, _, rfl⟩ | ⟨π, hlt, rfl⟩
      · simp [lo]
      · simpa [hi] using hlt

theorem exists_definesClass {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : ∃ φ : UnaryFormula τ, DefinesClass d M φ := by
  cases d with
  | zero =>
    refine ⟨trivialTrueSentence, isSentence_trivialTrueSentence, fun M' ↦ ?_⟩
    simp only [satSentence_trivialTrueSentence, true_iff]
    exact (equivD_iff_symm 0 M' M).2 fun _ ↦ by simp
  | succ d' => exact ⟨_, (exists_definesClass_rank_le (Nat.succ_pos d') M).choose_spec.1⟩

/-- Every finite-vocabulary `UnaryModel τ n` is definable by some `UnaryFormula τ` sentence. -/
theorem exists_definesModel {τ : Type*} [Finite τ] {n : ℕ} (M : UnaryModel τ n) :
    ∃ φ : UnaryFormula τ, DefinesModel M φ := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  obtain ⟨φ, ⟨hs, hcls⟩, _⟩ := exists_definesClass_rank_le (Nat.le_add_left 1 n) M
  refine ⟨φ, hs, fun M' ↦ (hcls M').trans ?_⟩
  rw [equivD_iff_symm, isomorphic_iff_typeCount_eq]
  exact forall_congr' fun π ↦ by
    rw [min_eq_left (Nat.lt_succ_of_le (typeCount_le M' π)).le,
      min_eq_left (Nat.lt_succ_of_le (typeCount_le M π)).le]

private lemma sInf_size_mem {τ : Type*} {P : UnaryFormula τ → Prop} (hne : ∃ φ, P φ) :
    ∃ φ : UnaryFormula τ, P φ ∧ φ.size = sInf { k : ℕ | ∃ φ : UnaryFormula τ, P φ ∧ φ.size = k } :=
  let ⟨φ₀, hφ₀⟩ := hne
  Nat.sInf_mem (s := { k : ℕ | ∃ φ : UnaryFormula τ, P φ ∧ φ.size = k }) ⟨φ₀.size, φ₀, hφ₀, rfl⟩

private lemma le_sInf_size {τ : Type*} {P : UnaryFormula τ → Prop} {k : ℕ}
    (hne : ∃ φ, P φ) (h : ∀ φ : UnaryFormula τ, P φ → k ≤ φ.size) :
    k ≤ sInf { k : ℕ | ∃ φ : UnaryFormula τ, P φ ∧ φ.size = k } :=
  let ⟨φ₀, hφ₀⟩ := hne
  le_csInf ⟨φ₀.size, φ₀, hφ₀, rfl⟩ fun _ ⟨φ, hφ, hsz⟩ ↦ hsz ▸ h φ hφ

/-- Description complexity `C(M)`: minimum size of a sentence defining `M`. -/
def descriptionComplexity {τ : Type*} {n : ℕ} (M : UnaryModel τ n) : ℕ :=
  sInf { k : ℕ | ∃ φ : UnaryFormula τ, DefinesModel M φ ∧ φ.size = k }

lemma descriptionComplexity_def {τ : Type*} {n : ℕ} (M : UnaryModel τ n) :
    descriptionComplexity M =
      sInf { k : ℕ | ∃ φ : UnaryFormula τ, DefinesModel M φ ∧ φ.size = k } := rfl

theorem descriptionComplexity_le_of_defines {τ : Type*} {n : ℕ} {M : UnaryModel τ n}
    {φ : UnaryFormula τ} (h : DefinesModel M φ) : descriptionComplexity M ≤ φ.size :=
  Nat.sInf_le ⟨φ, h, rfl⟩

theorem exists_formula_descriptionComplexity {τ : Type*} [Finite τ] {n : ℕ} (M : UnaryModel τ n) :
    ∃ φ : UnaryFormula τ, DefinesModel M φ ∧ φ.size = descriptionComplexity M :=
  sInf_size_mem (exists_definesModel M)

theorem le_descriptionComplexity_of_forall_of_nonempty {τ : Type*} {n : ℕ} {M : UnaryModel τ n}
    {k : ℕ} (hne : ∃ φ : UnaryFormula τ, DefinesModel M φ)
    (h : ∀ φ : UnaryFormula τ, DefinesModel M φ → k ≤ φ.size) : k ≤ descriptionComplexity M :=
  le_sInf_size hne h

theorem le_descriptionComplexity_of_forall {τ : Type*} [Finite τ] {n : ℕ} {M : UnaryModel τ n}
    {k : ℕ} (h : ∀ φ : UnaryFormula τ, DefinesModel M φ → k ≤ φ.size) :
    k ≤ descriptionComplexity M := le_sInf_size (exists_definesModel M) h

theorem two_le_descriptionComplexity {τ : Type*} [Finite τ] {n : ℕ} (M : UnaryModel τ n) :
    2 ≤ descriptionComplexity M :=
  let ⟨_, hφ, hsz⟩ := exists_formula_descriptionComplexity M
  hsz ▸ UnaryFormula.two_le_size_of_isSentence hφ.1

theorem Isomorphic.descriptionComplexity_eq {τ : Type*} {n : ℕ} {M M' : UnaryModel τ n}
    (h : Isomorphic M M') : descriptionComplexity M = descriptionComplexity M' := by
  simp only [descriptionComplexity, h.definesModel_iff]

/-- Minimum size of an unrestricted `FO`-sentence defining the `≡_d`-class of `M`. -/
def classDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : ℕ :=
  sInf { k : ℕ | ∃ φ : UnaryFormula τ, DefinesClass d M φ ∧ φ.size = k }

lemma classDescriptionComplexity_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : classDescriptionComplexity d M =
      sInf { k : ℕ | ∃ φ : UnaryFormula τ, DefinesClass d M φ ∧ φ.size = k } := rfl

theorem classDescriptionComplexity_le_of_defines {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M : UnaryModel τ n} {φ : UnaryFormula τ} (h : DefinesClass d M φ) :
    classDescriptionComplexity d M ≤ φ.size := Nat.sInf_le ⟨φ, h, rfl⟩

theorem exists_formula_classDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M : UnaryModel τ n) :
    ∃ φ : UnaryFormula τ, DefinesClass d M φ ∧ φ.size = classDescriptionComplexity d M :=
  sInf_size_mem (exists_definesClass d M)

theorem le_classDescriptionComplexity_of_forall {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M : UnaryModel τ n} {k : ℕ} (h : ∀ φ : UnaryFormula τ, DefinesClass d M φ → k ≤ φ.size) :
    k ≤ classDescriptionComplexity d M := le_sInf_size (exists_definesClass d M) h

theorem two_le_classDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M : UnaryModel τ n) : 2 ≤ classDescriptionComplexity d M :=
  let ⟨_, hφ, hsz⟩ := exists_formula_classDescriptionComplexity d M
  hsz ▸ UnaryFormula.two_le_size_of_isSentence hφ.1

theorem equivD.classDescriptionComplexity_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') :
    classDescriptionComplexity d M = classDescriptionComplexity d M' := by
  simp only [classDescriptionComplexity, h.definesClass_iff]

theorem Isomorphic.classDescriptionComplexity_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (d : ℕ) {M M' : UnaryModel τ n} (h : Isomorphic M M') :
    classDescriptionComplexity d M = classDescriptionComplexity d M' :=
  (h.equivD d).classDescriptionComplexity_eq

/-- `d`-description complexity `C_d(M)`: minimum size of an `FO_d`-sentence defining the
`≡_d`-equivalence class of `M`. -/
def dDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : ℕ :=
  sInf { k : ℕ | ∃ φ : UnaryFormula τ, DefinesClass d M φ ∧ φ.quantifierRank ≤ d ∧ φ.size = k }

lemma dDescriptionComplexity_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : dDescriptionComplexity d M =
      sInf { k : ℕ | ∃ φ : UnaryFormula τ,
        DefinesClass d M φ ∧ φ.quantifierRank ≤ d ∧ φ.size = k } := rfl

theorem dDescriptionComplexity_le_of_defines {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M : UnaryModel τ n} {φ : UnaryFormula τ} (h : DefinesClass d M φ)
    (hr : φ.quantifierRank ≤ d) : dDescriptionComplexity d M ≤ φ.size := Nat.sInf_le ⟨φ, h, hr, rfl⟩

theorem exists_formula_dDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n d : ℕ} (hd : 1 ≤ d) (M : UnaryModel τ n) : ∃ φ : UnaryFormula τ,
      DefinesClass d M φ ∧ φ.quantifierRank ≤ d ∧ φ.size = dDescriptionComplexity d M := by
  simpa [dDescriptionComplexity, and_assoc] using
    sInf_size_mem (P := fun φ ↦ DefinesClass d M φ ∧ φ.quantifierRank ≤ d)
      (let ⟨φ, hφ, hr⟩ := exists_definesClass_rank_le hd M; ⟨φ, hφ, hr⟩)

theorem le_dDescriptionComplexity_of_forall {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) {M : UnaryModel τ n} {k : ℕ}
    (h : ∀ φ : UnaryFormula τ, DefinesClass d M φ → φ.quantifierRank ≤ d → k ≤ φ.size) :
    k ≤ dDescriptionComplexity d M := by
  simpa [dDescriptionComplexity, and_assoc] using
    le_sInf_size (P := fun φ ↦ DefinesClass d M φ ∧ φ.quantifierRank ≤ d)
      (let ⟨φ, hφ, hr⟩ := exists_definesClass_rank_le hd M; ⟨φ, hφ, hr⟩)
      (fun φ ⟨hφ, hr⟩ ↦ h φ hφ hr)

theorem two_le_dDescriptionComplexity {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    (hd : 1 ≤ d) (M : UnaryModel τ n) : 2 ≤ dDescriptionComplexity d M :=
  let ⟨_, hφ, _, hsz⟩ := exists_formula_dDescriptionComplexity hd M
  hsz ▸ UnaryFormula.two_le_size_of_isSentence hφ.1

theorem classDescriptionComplexity_le_dDescriptionComplexity {τ : Type*} [Fintype τ]
    [DecidableEq τ] {n d : ℕ} (hd : 1 ≤ d) (M : UnaryModel τ n) :
    classDescriptionComplexity d M ≤ dDescriptionComplexity d M :=
  let ⟨_, hφ, _, hsz⟩ := exists_formula_dDescriptionComplexity hd M
  hsz ▸ classDescriptionComplexity_le_of_defines hφ

theorem equivD.dDescriptionComplexity_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') :
    dDescriptionComplexity d M = dDescriptionComplexity d M' := by
  simp only [dDescriptionComplexity, h.definesClass_iff]

theorem Isomorphic.dDescriptionComplexity_eq {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (d : ℕ) {M M' : UnaryModel τ n} (h : Isomorphic M M') :
    dDescriptionComplexity d M = dDescriptionComplexity d M' :=
  (h.equivD d).dDescriptionComplexity_eq

theorem classDescriptionComplexity_eq_descriptionComplexity_of_sum_eq_n {τ : Type*} [Fintype τ]
    [DecidableEq τ] {n d : ℕ} {M : UnaryModel τ n}
    (hsum : ∑ π : UnaryType τ, equivDTuple d M π = n) :
    classDescriptionComplexity d M = descriptionComplexity M := by
  have heqv : ∀ φ : UnaryFormula τ, DefinesClass d M φ ↔ DefinesModel M φ := fun φ ↦
    and_congr_right fun _ ↦ forall_congr' fun M' ↦
      iff_congr Iff.rfl ⟨fun h ↦ ((isomorphic_class_of_sum_eq_n hsum (fun _ ↦ rfl) M').1
          (equivD_symm h)).symm, fun h ↦ h.equivD d⟩
  simp only [classDescriptionComplexity, descriptionComplexity, heqv]

/-- Base-2 Shannon entropy `H_S(M)` of the empirical type distribution of `M`. -/
def shannonEntropy {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) : ℝ :=
  ∑ π : UnaryType τ, -((typeCount M π : ℝ) / n) * Real.logb 2 ((typeCount M π : ℝ) / n)

lemma shannonEntropy_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    shannonEntropy M =
      ∑ π : UnaryType τ, -((typeCount M π : ℝ) / n) * Real.logb 2 ((typeCount M π : ℝ) / n) := rfl

theorem shannonEntropy_eq_div_log_two {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    shannonEntropy M =
      (∑ π : UnaryType τ, Real.negMulLog ((typeCount M π : ℝ) / n)) / Real.log 2 := by
  rw [shannonEntropy_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [Real.logb, Real.negMulLog, mul_div_assoc]

theorem shannonEntropy_nonneg {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : 0 ≤ shannonEntropy M := by
  rw [shannonEntropy_eq_div_log_two]
  refine div_nonneg (Finset.sum_nonneg fun π _ ↦ Real.negMulLog_nonneg (by positivity) ?_)
    (Real.log_pos (by norm_num)).le
  by_cases hn : n = 0
  · subst hn; simp
  · exact div_le_one_of_le₀ (Nat.cast_le.2 (typeCount_le M π))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)).le

theorem shannonEntropy_eq_log_sub {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 0 < n) (M : UnaryModel τ n) :
    shannonEntropy M = Real.logb 2 n -
      ∑ π : UnaryType τ, ((typeCount M π : ℝ) / n) * Real.logb 2 (typeCount M π : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hterm : ∀ π : UnaryType τ,
      -((typeCount M π : ℝ) / n) * Real.logb 2 ((typeCount M π : ℝ) / n) =
        ((typeCount M π : ℝ) / n) * Real.logb 2 n -
          ((typeCount M π : ℝ) / n) * Real.logb 2 (typeCount M π : ℝ) := fun π ↦ by
    by_cases hc : typeCount M π = 0
    · simp [hc]
    · rw [Real.logb_div (Nat.cast_ne_zero.2 hc) hn_ne]; ring
  rw [shannonEntropy_def]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  have hsum : ∑ π : UnaryType τ, (typeCount M π : ℝ) = n := by exact_mod_cast sum_typeCount M
  rw [hsum, div_self hn_ne, one_mul]

/-- Empirical type probability mass function of a nonempty `UnaryModel τ n`. -/
def typePMF {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (hn : 0 < n)
    (M : UnaryModel τ n) : PMF (UnaryType τ) :=
  PMF.ofFintype (fun π ↦ (typeCount M π : ENNReal) / n) (by
    have hsum : ∑ π : UnaryType τ, (typeCount M π : ENNReal) = n := by
      exact_mod_cast sum_typeCount M
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n))

@[simp] theorem typePMF_apply {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (hn : 0 < n)
    (M : UnaryModel τ n) (π : UnaryType τ) :
    typePMF hn M π = (typeCount M π : ENNReal) / n := rfl

theorem shannonEntropy_eq_pmfShannonEntropyReal {τ : Type*} [Fintype τ] [DecidableEq τ]
    {n : ℕ} (hn : 0 < n) (M : UnaryModel τ n) :
    shannonEntropy M = InformationTheory.pmfShannonEntropyReal (typePMF hn M) / Real.log 2 := by
  rw [shannonEntropy_eq_div_log_two, InformationTheory.pmfShannonEntropyReal_def]
  congr 1; exact Finset.sum_congr rfl fun π _ ↦ by
    rw [typePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem shannonEntropy_le_card_tau {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : shannonEntropy M ≤ Fintype.card τ := by
  by_cases hn : n = 0
  · subst hn
    have h0 : shannonEntropy M = 0 := by
      rw [shannonEntropy_def]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [h0]; positivity
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    rw [shannonEntropy_eq_pmfShannonEntropyReal hpos]
    have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (typePMF hpos M)
    have hcard : Real.log (Fintype.card (UnaryType τ) : ℝ) = Fintype.card τ * Real.log 2 := by
      rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hcard] at hle; exact (div_le_iff₀ (Real.log_pos (by norm_num))).2 hle

theorem shannonEntropy_eq_zero_iff {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (hn : 0 < n) (M : UnaryModel τ n) :
    shannonEntropy M = 0 ↔ ∃ π : UnaryType τ, typeCount M π = n := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal hn, div_eq_zero_iff,
    or_iff_left (Real.log_pos (by norm_num)).ne',
    InformationTheory.pmfShannonEntropyReal_eq_zero_iff]
  refine exists_congr fun π ↦ ⟨fun hp ↦ ?_, fun hcount ↦ ?_⟩
  · have hπ := congrArg (fun p : PMF (UnaryType τ) ↦ (p π).toReal) hp
    simp only [typePMF_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, PMF.pure_apply,
      ↓reduceIte, ENNReal.toReal_one] at hπ
    exact_mod_cast (div_eq_one_iff_eq (Nat.cast_ne_zero.2 hn.ne')).1 hπ
  · ext π'
    by_cases hπ : π' = π
    · subst hπ; rw [typePMF_apply, hcount, PMF.pure_apply, ite_eq_left rfl]
      exact ENNReal.div_self (Nat.cast_ne_zero.2 hn.ne') (ENNReal.natCast_ne_top n)
    · have h0 : typeCount M π' = 0 := by
        have := sum_typeCount M
        have := Finset.add_sum_erase Finset.univ (typeCount M) (Finset.mem_univ π)
        have := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (typeCount M x))
          (Finset.mem_erase.2 ⟨hπ, Finset.mem_univ _⟩)
        omega
      simp [typePMF_apply, h0, PMF.pure_apply, hπ]

theorem Isomorphic.shannonEntropy_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M M' : UnaryModel τ n} (h : Isomorphic M M') : shannonEntropy M = shannonEntropy M' := by
  simp only [shannonEntropy_def]
  exact Finset.sum_congr rfl fun π _ ↦ by rw [h.typeCount_eq π]

/-- Base-2 Boltzmann entropy `H_B(M) = log₂ |[M]|` of the isomorphism class of `M`. -/
def boltzmannEntropy {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) : ℝ :=
  Real.logb 2 (Fintype.card {M' : UnaryModel τ n // Isomorphic M' M})

lemma boltzmannEntropy_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (M : UnaryModel τ n) :
    boltzmannEntropy M = Real.logb 2 (Fintype.card {M' : UnaryModel τ n // Isomorphic M' M}) := rfl

theorem boltzmannEntropy_eq_logb_multinomial {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) :
    boltzmannEntropy M = Real.logb 2 (Nat.multinomial Finset.univ (typeCount M)) := by
  rw [boltzmannEntropy_def, card_isoClass_eq_multinomial]

theorem boltzmannEntropy_nonneg {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (M : UnaryModel τ n) : 0 ≤ boltzmannEntropy M := by
  rw [boltzmannEntropy_eq_logb_multinomial]
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.multinomial_pos _ _)

theorem Isomorphic.boltzmannEntropy_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    {M M' : UnaryModel τ n} (h : Isomorphic M M') : boltzmannEntropy M = boltzmannEntropy M' := by
  rw [boltzmannEntropy_eq_logb_multinomial, boltzmannEntropy_eq_logb_multinomial]
  exact congrArg (fun k : ℕ ↦ Real.logb 2 k)
    (Nat.multinomial_congr fun π _ ↦ (h.typeCount_eq π).symm)

/-- Base-2 Boltzmann entropy `H_B^d(M) = log₂ |[M]_{≡_d}|` of the `≡_d`-class of `M`. -/
def dBoltzmannEntropy {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : ℝ := Real.logb 2 (equivDClassCard d M)

lemma dBoltzmannEntropy_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : dBoltzmannEntropy d M = Real.logb 2 (equivDClassCard d M) := rfl

theorem dBoltzmannEntropy_nonneg {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M : UnaryModel τ n) : 0 ≤ dBoltzmannEntropy d M :=
  dBoltzmannEntropy_def d M ▸
    Real.logb_nonneg (by norm_num) (by exact_mod_cast equivDClassCard_pos d M)

theorem boltzmannEntropy_le_dBoltzmannEntropy {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) (M : UnaryModel τ n) : boltzmannEntropy M ≤ dBoltzmannEntropy d M := by
  rw [boltzmannEntropy_def, dBoltzmannEntropy_def]
  refine Real.logb_le_logb_of_le (by norm_num) ?_
    (by exact_mod_cast card_isoClass_le_equivDClassCard d M)
  exact_mod_cast (card_isoClass_eq_multinomial M ▸ Nat.multinomial_pos _ _ :
    0 < Fintype.card {M' : UnaryModel τ n // Isomorphic M' M})

theorem equivD.dBoltzmannEntropy_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n d : ℕ}
    {M M' : UnaryModel τ n} (h : equivD d M M') :
    dBoltzmannEntropy d M = dBoltzmannEntropy d M' := by
  rw [dBoltzmannEntropy_def, dBoltzmannEntropy_def, h.equivDClassCard_eq]

theorem Isomorphic.dBoltzmannEntropy_eq {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ}
    (d : ℕ) {M M' : UnaryModel τ n} (h : Isomorphic M M') :
    dBoltzmannEntropy d M = dBoltzmannEntropy d M' := (h.equivD d).dBoltzmannEntropy_eq

end ComplexityAndEntropy

section SourceErrata

/-- Literal one-sided phrasing of bounded-rank equivalence (`|π|_M < d → |π|_M = |π|_{M'}`),
recorded to witness its asymmetry and failure to agree with `FO_d`-equivalence. -/
def equivDOneSided {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : Prop :=
  ∀ π : UnaryType τ, typeCount M π < d → typeCount M π = typeCount M' π

lemma equivDOneSided_def {τ : Type*} [Fintype τ] [DecidableEq τ] {n : ℕ} (d : ℕ)
    (M M' : UnaryModel τ n) : equivDOneSided d M M' ↔
      ∀ π : UnaryType τ, typeCount M π < d → typeCount M π = typeCount M' π := Iff.rfl

/-- Counterexample over `τ = Unit`, `n = 2`, `d = 1` showing `equivDOneSided` is asymmetric. -/
theorem exists_equivDOneSided_not_symm :
    ∃ (M M' : UnaryModel Unit 2), equivDOneSided 1 M M' ∧ ¬ equivDOneSided 1 M' M ∧
      ∃ φ : UnaryFormula Unit, φ.IsSentence ∧ φ.quantifierRank ≤ 1 ∧
        SatSentence M φ ∧ ¬ SatSentence M' φ := by
  let M : UnaryModel Unit 2 := modelOfTypeAssignment fun i ↦ if i.1 = 0 then {()} else ∅
  let M' : UnaryModel Unit 2 := modelOfTypeAssignment fun _ ↦ {()}
  have hM_one : typeCount M {()} = 1 :=
    (typeCount_modelOfTypeAssignment _ _).trans (Finset.card_eq_one.2
      ⟨0, by ext a; fin_cases a <;> simp⟩)
  have hM_empty : typeCount M ∅ = 1 :=
    (typeCount_modelOfTypeAssignment _ _).trans (Finset.card_eq_one.2
      ⟨1, by ext a; fin_cases a <;> simp⟩)
  have hM'_empty : typeCount M' ∅ = 0 :=
    (typeCount_modelOfTypeAssignment _ _).trans (Finset.card_eq_zero.2 (by ext a; simp))
  refine ⟨M, M', fun π hπ ↦ ?_, fun hnot ↦ ?_, UnaryFormula.ex 0 (.npred () 0), ?_, ?_, ?_, ?_⟩
  · have hcases : π = ∅ ∨ π = {()} := by
      by_cases hmem : () ∈ π <;> [right; left] <;> ext x <;> cases x <;> simp [hmem]
    rcases hcases with rfl | rfl <;> omega
  · have := hnot ∅ (by omega); omega
  · rw [UnaryFormula.isSentence_def]; simp
  · simp
  · refine ⟨1, ?_⟩; rw [realize_npred_iff]; exact ⟨1, Interp.update_self _ _ _, by simp [M]⟩
  · rw [satSentence_def, realize_ex]; rintro ⟨a, ha⟩; rw [realize_npred_iff] at ha
    obtain ⟨b, hb, hnb⟩ := ha; rw [Interp.update_self] at hb; cases hb; simp [M'] at hnb

end SourceErrata

end

end Papers.arxiv_2406_02108
