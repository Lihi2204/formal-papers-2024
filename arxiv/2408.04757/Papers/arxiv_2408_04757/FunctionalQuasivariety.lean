module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Castaño, José Patricio Díaz Varela,
   Gabriel Savoy, "Strong standard completeness theorems for S5-modal Lukasiewicz logics",
   arXiv:2408.04757, https://arxiv.org/abs/2408.04757v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety
public import Papers.arxiv_2408_04757.FunctionalRepresentation

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite Embeddability Property and Quasivariety Generation of Monadic MV-Algebras

Formalizes the first-order algebraic language and equational variety `mmvVariety` (`𝕄𝕄𝕍`) of
monadic MV-algebras, Birkhoff finitely subdirectly irreducible separation, quasivariety generation
by `ℒ`-functional algebras with witnesses, the finite embeddability property (FEP) of `𝕄𝕄𝕍_FSI`
and `𝕄𝕄𝕍`, and quasivariety and variety generation of `𝕄𝕄𝕍` by finite, countable-domain, and
standard `[0, 1]`-valued functional monadic MV-algebras, following Castaño, Díaz Varela, and Savoy
(`arXiv:2408.04757v1`), proved completely under standard Lean axioms.

## Main declarations

- `MMVFunc`, `monadicMVLanguage`, `MMVEquationalAxiom`, `mmvVariety`,
  `mmvVariety_models_of_monadicMVAlgebra`, `monadicMVAlgebraOfModels`, `mmvVariety_models_iff`:
  first-order signature `(0, ¬, ∃, ∀, ⊕)` and equational characterization of `mmvVariety`.
- `generatedVariety`, `GeneratesVariety`, `generatedQuasivariety`, `GeneratesQuasivariety`,
  `GeneratesQuasivariety.generatesVariety`, `GeneratesQuasivariety.of_injective_family`: variety
  and quasivariety generation predicates and transfer along injective homomorphisms.
- `exists_fsi_quotient_separating`, `quasiIdentity_holds_of_fsi`, `LFunctionalWitnessIdx`,
  `lFunctionalWithWitnesses_generates_quasivariety`: Birkhoff FSI separation and quasivariety
  generation of `mmvVariety` by `ℒ`-functional algebras with witnesses.
- `IsPartialMMVEmbedding`, `HasMMVFiniteEmbeddabilityProperty`,
  `exists_finiteFunctionalMMV_partial_embedding`, `fep_lFunctionalWithWitnesses`,
  `fep_lFunctionalWithWitnesses_zero_imp_forall`, `mmvFSI_hasFiniteEmbeddabilityProperty`,
  `mmv_hasFiniteEmbeddabilityProperty`: partial monadic MV-embeddings and the FEP of `𝕄𝕄𝕍_FSI`
  and `𝕄𝕄𝕍`.
- `termSubterms`, `realize_eq_of_isPartialMMVEmbedding`,
  `quasiIdentity_eq_of_isPartialMMVEmbedding`, `mmv_generated_by_finite_lukasiewicz`,
  `mmv_generated_by_countable_lukasiewicz`, `mmv_generated_by_finite_standard`,
  `mmv_generated_by_countable_standard`, `mmv_generated_by_infinite_standard`,
  `mmv_variety_generated_by_infinite_standard`: quasivariety and variety generation of `mmvVariety`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.04757v1`):
-  (`main.tex` line 116): `GeneratesVariety`,
  `GeneratesQuasivariety.generatesVariety`, `mmv_generated_by_infinite_standard`,
  `mmv_variety_generated_by_infinite_standard`.
-  (`main.tex` lines 194–196):
  `MMVFunc`, `monadicMVLanguage`, `mmvVariety`, `mmvVariety_models_iff`, `GeneratesQuasivariety`,
  `exists_fsi_quotient_separating`, `quasiIdentity_holds_of_fsi`, `LFunctionalWitnessIdx`,
  `lFunctionalWithWitnesses_generates_quasivariety`.
-  (`main.tex` lines 206–242): `IsPartialMMVEmbedding`,
  `exists_finiteFunctionalMMV_partial_embedding`, `fep_lFunctionalWithWitnesses`,
  `fep_lFunctionalWithWitnesses_zero_imp_forall`, `fep_of_isLFunctionalWithWitnesses`.
- Finite embeddability theorem (`main.tex` lines 245–251): `HasMMVFiniteEmbeddabilityProperty`,
  `mmvFSI_hasFiniteEmbeddabilityProperty`, `mmv_hasFiniteEmbeddabilityProperty`.
-  (`main.tex` lines 257–273):
  `termSubterms`, `self_mem_termSubterms`, `arg_subterms_subset`,
  `realize_eq_of_isPartialMMVEmbedding`, `quasiIdentitySubterms`, `quasiIdentitySubtermSet`,
  `finite_quasiIdentitySubtermSet`, `quasiIdentity_eq_of_isPartialMMVEmbedding`,
  `mmv_generated_by_finite_lukasiewicz`.
-  (`main.tex` lines 276–287):
  `mmv_generated_by_countable_lukasiewicz` (item 1, line 279), `mmv_generated_by_finite_standard`
  (item 2, line 280), `mmv_generated_by_countable_standard` (item 3, line 281).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_04757

open MVAlgebra MonadicMVAlgebra FirstOrder FirstOrder.Language
open scoped MVAlgebra.LukasiewiczChain

/-! ### Section 1: First-Order Signature `monadicMVLanguage`, `mmvVariety`, and Quasivarieties -/

/-- Function symbols of the algebraic signature `(0, ¬, ∃, ∀, ⊕)` of monadic MV-algebras. -/
inductive MMVFunc : ℕ → Type
  /-- Nullary bottom constant `0`. -/ | zero : MMVFunc 0
  /-- Unary Łukasiewicz negation `¬`. -/ | neg : MMVFunc 1
  /-- Unary existential quantifier `∃`. -/ | mExists : MMVFunc 1
  /-- Unary universal quantifier `∀`. -/ | mForall : MMVFunc 1
  /-- Binary Łukasiewicz sum `⊕`. -/ | add : MMVFunc 2
  deriving DecidableEq

/-- Algebraic first-order language of monadic MV-algebras with signature `(0, ¬, ∃, ∀, ⊕)` and no
relation symbols. -/
@[expose] def monadicMVLanguage : FirstOrder.Language.{0, 0} where
  Functions := MMVFunc
  Relations _ := Empty

theorem monadicMVLanguage_functions_def : monadicMVLanguage.Functions = MMVFunc := by rfl
theorem monadicMVLanguage_relations_def (n : ℕ) : monadicMVLanguage.Relations n = Empty := by rfl

/-- `monadicMVLanguage` has empty relation symbols at every arity. -/
instance instIsAlgebraicMonadicMVLanguage : monadicMVLanguage.IsAlgebraic :=
  fun _ ↦ (inferInstance : IsEmpty Empty)

/-- Canonical `monadicMVLanguage.Structure` induced by `[MonadicMVAlgebra A]`. -/
scoped instance instStructureMonadicMVLanguage (A : Type*) [MonadicMVAlgebra A] :
    monadicMVLanguage.Structure A where
  funMap
    | .zero, _ => mvZero | .neg, v => mvNeg (v 0) | .mExists, v => mExists (v 0)
    | .mForall, v => mForall (v 0) | .add, v => mvAdd (v 0) (v 1)
  RelMap r := r.elim

@[simp, grind =] theorem funMap_mmv_zero {A : Type*} [MonadicMVAlgebra A] (v : Fin 0 → A) :
    Structure.funMap (L := monadicMVLanguage) MMVFunc.zero v = mvZero := by rfl
@[simp, grind =] theorem funMap_mmv_neg {A : Type*} [MonadicMVAlgebra A] (v : Fin 1 → A) :
    Structure.funMap (L := monadicMVLanguage) MMVFunc.neg v = mvNeg (v 0) := by rfl
@[simp, grind =] theorem funMap_mmv_mExists {A : Type*} [MonadicMVAlgebra A] (v : Fin 1 → A) :
    Structure.funMap (L := monadicMVLanguage) MMVFunc.mExists v = mExists (v 0) := by rfl
@[simp, grind =] theorem funMap_mmv_mForall {A : Type*} [MonadicMVAlgebra A] (v : Fin 1 → A) :
    Structure.funMap (L := monadicMVLanguage) MMVFunc.mForall v = mForall (v 0) := by rfl
@[simp, grind =] theorem funMap_mmv_add {A : Type*} [MonadicMVAlgebra A] (v : Fin 2 → A) :
    Structure.funMap (L := monadicMVLanguage) MMVFunc.add v = mvAdd (v 0) (v 1) := by rfl

/-- Constant `0` term in `monadicMVLanguage.Term α`. -/
def mmvZeroTerm {α : Type*} : monadicMVLanguage.Term α := Term.func MMVFunc.zero ![]
/-- Unary negation `¬ t` term in `monadicMVLanguage.Term α`. -/
def mmvNegTerm {α : Type*} (t : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  Term.func MMVFunc.neg ![t]
/-- Existential quantifier `∃ t` term in `monadicMVLanguage.Term α`. -/
def mmvExistsTerm {α : Type*} (t : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  Term.func MMVFunc.mExists ![t]
/-- Universal quantifier `∀ t` term in `monadicMVLanguage.Term α`. -/
def mmvForallTerm {α : Type*} (t : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  Term.func MMVFunc.mForall ![t]
/-- Binary Łukasiewicz sum `t₁ ⊕ t₂` term in `monadicMVLanguage.Term α`. -/
def mmvAddTerm {α : Type*} (t₁ t₂ : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  Term.func MMVFunc.add ![t₁, t₂]
/-- Derived constant `1 := ¬ 0` term in `monadicMVLanguage.Term α`. -/
def mmvOneTerm {α : Type*} : monadicMVLanguage.Term α := mmvNegTerm mmvZeroTerm
/-- Derived Wajsberg implication `t₁ → t₂ := ¬ t₁ ⊕ t₂` term in `monadicMVLanguage.Term α`. -/
def mmvImpTerm {α : Type*} (t₁ t₂ : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  mmvAddTerm (mmvNegTerm t₁) t₂
/-- Derived strong conjunction `t₁ * t₂ := ¬ (¬ t₁ ⊕ ¬ t₂)` term in `monadicMVLanguage.Term α`. -/
def mmvMulTerm {α : Type*} (t₁ t₂ : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  mmvNegTerm (mmvAddTerm (mmvNegTerm t₁) (mmvNegTerm t₂))
/-- Derived join `t₁ ∨ t₂ := ¬ (¬ t₁ ⊕ t₂) ⊕ t₂` term in `monadicMVLanguage.Term α`. -/
def mmvSupTerm {α : Type*} (t₁ t₂ : monadicMVLanguage.Term α) : monadicMVLanguage.Term α :=
  mmvAddTerm (mmvNegTerm (mmvAddTerm (mmvNegTerm t₁) t₂)) t₂

private theorem realize_unary_mmv {M α : Type*} [monadicMVLanguage.Structure M]
    (op : monadicMVLanguage.Functions 1) (v : α → M) (t : monadicMVLanguage.Term α) :
    (Term.func op ![t]).realize v = Structure.funMap (L := monadicMVLanguage) op ![t.realize v] :=
  congrArg (Structure.funMap (L := monadicMVLanguage) op) (funext fun i ↦ by fin_cases i; rfl)

@[simp, grind =] theorem realize_mmvZeroTerm {M α : Type*} [monadicMVLanguage.Structure M]
    (v : α → M) : (mmvZeroTerm : monadicMVLanguage.Term α).realize v =
      Structure.funMap (L := monadicMVLanguage) MMVFunc.zero ![] :=
  congrArg (Structure.funMap (L := monadicMVLanguage) MMVFunc.zero) (Subsingleton.elim _ _)
@[simp, grind =] theorem realize_mmvNegTerm {M α : Type*} [monadicMVLanguage.Structure M]
    (v : α → M) (t : monadicMVLanguage.Term α) : (mmvNegTerm t).realize v =
      Structure.funMap (L := monadicMVLanguage) MMVFunc.neg ![t.realize v] :=
  realize_unary_mmv MMVFunc.neg v t
@[simp, grind =] theorem realize_mmvExistsTerm {M α : Type*} [monadicMVLanguage.Structure M]
    (v : α → M) (t : monadicMVLanguage.Term α) : (mmvExistsTerm t).realize v =
      Structure.funMap (L := monadicMVLanguage) MMVFunc.mExists ![t.realize v] :=
  realize_unary_mmv MMVFunc.mExists v t
@[simp, grind =] theorem realize_mmvForallTerm {M α : Type*} [monadicMVLanguage.Structure M]
    (v : α → M) (t : monadicMVLanguage.Term α) : (mmvForallTerm t).realize v =
      Structure.funMap (L := monadicMVLanguage) MMVFunc.mForall ![t.realize v] :=
  realize_unary_mmv MMVFunc.mForall v t
@[simp, grind =] theorem realize_mmvAddTerm {M α : Type*} [monadicMVLanguage.Structure M]
    (v : α → M) (t₁ t₂ : monadicMVLanguage.Term α) : (mmvAddTerm t₁ t₂).realize v =
      Structure.funMap (L := monadicMVLanguage) MMVFunc.add ![t₁.realize v, t₂.realize v] :=
  congrArg (Structure.funMap (L := monadicMVLanguage) MMVFunc.add)
    (funext fun i ↦ by fin_cases i <;> rfl)
@[simp, grind =] theorem realize_mmvOneTerm {A α : Type*} [MonadicMVAlgebra A] (v : α → A) :
    (mmvOneTerm : monadicMVLanguage.Term α).realize v = mvOne := by simp [mmvOneTerm, mvOne_def]
@[simp, grind =] theorem realize_mmvImpTerm {A α : Type*} [MonadicMVAlgebra A] (v : α → A)
    (t₁ t₂ : monadicMVLanguage.Term α) :
    (mmvImpTerm t₁ t₂).realize v = mvImp (t₁.realize v) (t₂.realize v) := by
  simp [mmvImpTerm, mvImp_def]
@[simp, grind =] theorem realize_mmvMulTerm {A α : Type*} [MonadicMVAlgebra A] (v : α → A)
    (t₁ t₂ : monadicMVLanguage.Term α) :
    (mmvMulTerm t₁ t₂).realize v = mvMul (t₁.realize v) (t₂.realize v) := by
  simp [mmvMulTerm, mvMul_def]
@[simp, grind =] theorem realize_mmvSupTerm {A α : Type*} [MonadicMVAlgebra A] (v : α → A)
    (t₁ t₂ : monadicMVLanguage.Term α) :
    (mmvSupTerm t₁ t₂).realize v = mvSup (t₁.realize v) (t₂.realize v) := by
  simp [mmvSupTerm, mvSup_def]

/-- View a `MonadicMVHom A B` as a first-order `monadicMVLanguage`-homomorphism `A →[L] B`. -/
def MonadicMVHom.toLanguageHom {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : MonadicMVHom A B) : A →[monadicMVLanguage] B where
  toFun := f
  map_fun' {_} op v := by
    cases op with
    | zero => exact f.map_mvZero | neg => exact f.map_mvNeg (v 0)
    | mExists => exact f.map_mExists (v 0) | mForall => exact f.map_mForall (v 0)
    | add => exact f.map_mvAdd (v 0) (v 1)
  map_rel' {_} r := r.elim

theorem MonadicMVHom.toLanguageHom_def {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : MonadicMVHom A B) : ⇑f.toLanguageHom = ⇑f := by rfl
@[simp, grind =] theorem MonadicMVHom.toLanguageHom_apply {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] (f : MonadicMVHom A B) (x : A) : f.toLanguageHom x = f x := by rfl

/-- View a `monadicMVLanguage`-homomorphism `A →[monadicMVLanguage] B` as a `MonadicMVHom A B`. -/
def MonadicMVHom.ofLanguageHom {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : A →[monadicMVLanguage] B) : MonadicMVHom A B where
  toFun := f
  map_mvZero' := f.map_fun MMVFunc.zero ![]
  map_mvNeg' x := f.map_fun MMVFunc.neg ![x]
  map_mvAdd' x y := f.map_fun MMVFunc.add ![x, y]
  map_mExists' x := f.map_fun MMVFunc.mExists ![x]
  map_mForall' x := f.map_fun MMVFunc.mForall ![x]

theorem MonadicMVHom.ofLanguageHom_def {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : A →[monadicMVLanguage] B) : ⇑(MonadicMVHom.ofLanguageHom f) = ⇑f := by rfl
@[simp, grind =] theorem MonadicMVHom.ofLanguageHom_apply {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] (f : A →[monadicMVLanguage] B) (x : A) :
    MonadicMVHom.ofLanguageHom f x = f x := by rfl

/-- View a `MonadicMVEquiv A B` as a first-order `monadicMVLanguage`-isomorphism `A ≃[L] B`. -/
def MonadicMVEquiv.toLanguageEquiv {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (e : MonadicMVEquiv A B) : A ≃[monadicMVLanguage] B where
  toEquiv := e.toMVEquiv.toEquiv
  map_fun' {_} op v := by
    have he : e.toFun = ⇑e.toMonadicMVHom.toLanguageHom := by
      ext x; change e x = e.toMonadicMVHom.toLanguageHom x; simp
    rw [he]; exact e.toMonadicMVHom.toLanguageHom.map_fun op v
  map_rel' {_} r := r.elim

theorem MonadicMVEquiv.toLanguageEquiv_def {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (e : MonadicMVEquiv A B) : ⇑e.toLanguageEquiv = ⇑e := by rfl
@[simp, grind =] theorem MonadicMVEquiv.toLanguageEquiv_apply {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] (e : MonadicMVEquiv A B) (x : A) : e.toLanguageEquiv x = e x := by rfl

private def mkMMVEquation (n : ℕ) (lhs rhs : monadicMVLanguage.Term (Fin n)) :
    monadicMVLanguage.FinEquation := ⟨n, lhs, rhs⟩

/-- Index type for the 11 defining equational axioms of monadic MV-algebras. -/
inductive MMVEquationalAxiom : Type
  /-- Associativity `(x ⊕ y) ⊕ z ≈ x ⊕ (y ⊕ z)`. -/ | addAssoc
  /-- Commutativity `x ⊕ y ≈ y ⊕ x`. -/ | addComm
  /-- Neutrality `x ⊕ 0 ≈ x`. -/ | addZero
  /-- Double negation `¬ ¬ x ≈ x`. -/ | negNeg
  /-- Top absorption `x ⊕ 1 ≈ 1`. -/ | addNegZero
  /-- Łukasiewicz join symmetry `x ∨ y ≈ y ∨ x`. -/ | lukasiewicz
  /-- Universal instantiation `∀ x → x ≈ 1`. -/ | mForallImpSelf
  /-- Left quantifier-implication law `∀ (x → ∀ y) ≈ ∃ x → ∀ y`. -/ | mForallImpMForall
  /-- Right quantifier-implication law `∀ (∀ x → y) ≈ ∀ x → ∀ y`. -/ | mForallMForallImp
  /-- Quantifier-disjunction law `∀ (∃ x ∨ y) ≈ ∃ x ∨ ∀ y`. -/ | mForallMExistsSup
  /-- Quantifier-square law `∃ (x * x) ≈ ∃ x * ∃ x`. -/ | mExistsMulSelf
  deriving DecidableEq

/-- Finitary `monadicMVLanguage.FinEquation` attached to each `MMVEquationalAxiom`. -/
def MMVEquationalAxiom.toFinEquation : MMVEquationalAxiom → monadicMVLanguage.FinEquation
  | .addAssoc => mkMMVEquation 3
      (mmvAddTerm (mmvAddTerm (Term.var 0) (Term.var 1)) (Term.var 2))
      (mmvAddTerm (Term.var 0) (mmvAddTerm (Term.var 1) (Term.var 2)))
  | .addComm => mkMMVEquation 2
      (mmvAddTerm (Term.var 0) (Term.var 1)) (mmvAddTerm (Term.var 1) (Term.var 0))
  | .addZero => mkMMVEquation 1 (mmvAddTerm (Term.var 0) mmvZeroTerm) (Term.var 0)
  | .negNeg => mkMMVEquation 1 (mmvNegTerm (mmvNegTerm (Term.var 0))) (Term.var 0)
  | .addNegZero => mkMMVEquation 1 (mmvAddTerm (Term.var 0) mmvOneTerm) mmvOneTerm
  | .lukasiewicz => mkMMVEquation 2
      (mmvSupTerm (Term.var 0) (Term.var 1)) (mmvSupTerm (Term.var 1) (Term.var 0))
  | .mForallImpSelf => mkMMVEquation 1
      (mmvImpTerm (mmvForallTerm (Term.var 0)) (Term.var 0)) mmvOneTerm
  | .mForallImpMForall => mkMMVEquation 2
      (mmvForallTerm (mmvImpTerm (Term.var 0) (mmvForallTerm (Term.var 1))))
      (mmvImpTerm (mmvExistsTerm (Term.var 0)) (mmvForallTerm (Term.var 1)))
  | .mForallMForallImp => mkMMVEquation 2
      (mmvForallTerm (mmvImpTerm (mmvForallTerm (Term.var 0)) (Term.var 1)))
      (mmvImpTerm (mmvForallTerm (Term.var 0)) (mmvForallTerm (Term.var 1)))
  | .mForallMExistsSup => mkMMVEquation 2
      (mmvForallTerm (mmvSupTerm (mmvExistsTerm (Term.var 0)) (Term.var 1)))
      (mmvSupTerm (mmvExistsTerm (Term.var 0)) (mmvForallTerm (Term.var 1)))
  | .mExistsMulSelf => mkMMVEquation 1
      (mmvExistsTerm (mmvMulTerm (Term.var 0) (Term.var 0)))
      (mmvMulTerm (mmvExistsTerm (Term.var 0)) (mmvExistsTerm (Term.var 0)))

/-- First-order equational variety `𝕄𝕄𝕍` of monadic MV-algebras over `monadicMVLanguage`. -/
def mmvVariety : monadicMVLanguage.Variety := ⟨Set.range MMVEquationalAxiom.toFinEquation⟩
theorem mmvVariety_def : mmvVariety = ⟨Set.range MMVEquationalAxiom.toFinEquation⟩ := by rfl

/-- Every `MonadicMVAlgebra A` models `mmvVariety`. -/
theorem mmvVariety_models_of_monadicMVAlgebra (A : Type*) [MonadicMVAlgebra A] :
    mmvVariety.Models A := by
  rw [Variety.models_iff, mmvVariety_def]; rintro _ ⟨ax, rfl⟩
  cases ax <;> dsimp [MMVEquationalAxiom.toFinEquation, mkMMVEquation] <;> intro v
  case lukasiewicz => simp [mvSup_comm]
  all_goals simp [mvAdd_assoc, mvAdd_comm, mForall_imp_self, mForall_imp_mForall,
    mForall_mForall_imp, mForall_mExists_sup, mExists_mvMul_self]

/-- Reconstruct a `MonadicMVAlgebra M` instance from any `monadicMVLanguage.Structure M` modeling
`mmvVariety`. -/
@[instance_reducible]
def monadicMVAlgebraOfModels {M : Type*} [str : monadicMVLanguage.Structure M]
    (hM : mmvVariety.Models M) : MonadicMVAlgebra M :=
  have hax (ax : MMVEquationalAxiom) :
      SatisfiesEquation M (ax.toFinEquation).2.1 (ax.toFinEquation).2.2 :=
    hM ax.toFinEquation ⟨ax, rfl⟩
  let z : M := str.funMap MMVFunc.zero ![]
  let ng : M → M := fun x ↦ str.funMap MMVFunc.neg ![x]
  let ex : M → M := fun x ↦ str.funMap MMVFunc.mExists ![x]
  let fa : M → M := fun x ↦ str.funMap MMVFunc.mForall ![x]
  let ad : M → M → M := fun x y ↦ str.funMap MMVFunc.add ![x, y]
  let instMV : MVAlgebra M :=
    { mvZero := z, mvNeg := ng, mvAdd := ad
      mvAdd_assoc := fun x y w ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation] using hax .addAssoc ![x, y, w]
      mvAdd_comm := fun x y ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation] using hax .addComm ![x, y]
      mvAdd_zero := fun x ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation] using hax .addZero ![x]
      mvNeg_neg := fun x ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation] using hax .negNeg ![x]
      mvAdd_neg_zero := fun x ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvOneTerm] using
          hax .addNegZero ![x]
      lukasiewicz := fun x y ↦ by
        simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvSupTerm] using
          hax .lukasiewicz ![x, y] }
  let _ : MVAlgebra M := instMV
  { toMVAlgebra := instMV, mExists := ex, mForall := fa
    mForall_imp_self := fun x ↦ by
      change ad (ng (fa x)) x = ng z
      simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvImpTerm, mmvOneTerm] using
        hax .mForallImpSelf ![x]
    mForall_imp_mForall := fun x y ↦ by
      change fa (ad (ng x) (fa y)) = ad (ng (ex x)) (fa y)
      simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvImpTerm] using
        hax .mForallImpMForall ![x, y]
    mForall_mForall_imp := fun x y ↦ by
      change fa (ad (ng (fa x)) y) = ad (ng (fa x)) (fa y)
      simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvImpTerm] using
        hax .mForallMForallImp ![x, y]
    mForall_mExists_sup := fun x y ↦ by
      change fa (ad (ng (ad (ng (ex x)) y)) y) = ad (ng (ad (ng (ex x)) (fa y))) (fa y)
      simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvSupTerm] using
        hax .mForallMExistsSup ![x, y]
    mExists_mvMul_self := fun x ↦ by
      change ex (ng (ad (ng x) (ng x))) = ng (ad (ng (ex x)) (ng (ex x)))
      simpa [MMVEquationalAxiom.toFinEquation, mkMMVEquation, mmvMulTerm] using
        hax .mExistsMulSelf ![x] }

/-- The `monadicMVLanguage.Structure` induced by `monadicMVAlgebraOfModels hM` coincides with the
original `str : monadicMVLanguage.Structure M`. -/
theorem instStructure_monadicMVAlgebraOfModels {M : Type*} [str : monadicMVLanguage.Structure M]
    (hM : mmvVariety.Models M) :
    @instStructureMonadicMVLanguage M (monadicMVAlgebraOfModels hM) = str := by
  cases str with | mk fMap rMap =>
    dsimp [instStructureMonadicMVLanguage, monadicMVAlgebraOfModels]; congr
    · funext n op v
      cases op with
      | zero => exact congrArg (fMap MMVFunc.zero) (Subsingleton.elim _ _)
      | neg => exact congrArg (fMap MMVFunc.neg) (funext fun i ↦ by fin_cases i; rfl)
      | mExists => exact congrArg (fMap MMVFunc.mExists) (funext fun i ↦ by fin_cases i; rfl)
      | mForall => exact congrArg (fMap MMVFunc.mForall) (funext fun i ↦ by fin_cases i; rfl)
      | add => exact congrArg (fMap MMVFunc.add) (funext fun i ↦ by fin_cases i <;> rfl)
    · funext n r _; exact r.elim

/-- `M` models `mmvVariety` iff `M` carries a compatible `MonadicMVAlgebra M` structure. -/
theorem mmvVariety_models_iff {M : Type*} [str : monadicMVLanguage.Structure M] :
    mmvVariety.Models M ↔
      ∃ inst : MonadicMVAlgebra M, @instStructureMonadicMVLanguage M inst = str :=
  ⟨fun hM ↦ ⟨monadicMVAlgebraOfModels hM, instStructure_monadicMVAlgebraOfModels hM⟩,
   fun ⟨inst, hstr⟩ ↦ hstr ▸ @mmvVariety_models_of_monadicMVAlgebra M inst⟩

/-- The equational variety generated by an indexed family `G : ι → Type*` of `L`-structures,
defined by all finitary equations holding in every `G i`. -/
def generatedVariety (L : FirstOrder.Language.{0, 0}) {ι : Type*} (G : ι → Type*)
    [∀ i, L.Structure (G i)] : L.Variety :=
  ⟨{e : L.FinEquation | ∀ i, SatisfiesEquation (G i) e.2.1 e.2.2}⟩
theorem generatedVariety_def (L : FirstOrder.Language.{0, 0}) {ι : Type*} (G : ι → Type*)
    [∀ i, L.Structure (G i)] :
    generatedVariety L G = ⟨{e : L.FinEquation | ∀ i, SatisfiesEquation (G i) e.2.1 e.2.2}⟩ := by
  rfl
@[simp, grind =] theorem mem_generatedVariety_equations {L : FirstOrder.Language.{0, 0}}
    {ι : Type*} {G : ι → Type*} [∀ i, L.Structure (G i)] {e : L.FinEquation} :
    e ∈ (generatedVariety L G).equations ↔ ∀ i, SatisfiesEquation (G i) e.2.1 e.2.2 := Iff.rfl
@[grind =] theorem generatedVariety_models_iff {L : FirstOrder.Language.{0, 0}}
    {ι : Type*} {G : ι → Type*} [∀ i, L.Structure (G i)] (B : Type*) [L.Structure B] :
    (generatedVariety L G).Models B ↔
      ∀ e : L.FinEquation, (∀ i, SatisfiesEquation (G i) e.2.1 e.2.2) →
        SatisfiesEquation B e.2.1 e.2.2 := Iff.rfl

/-- An indexed family `G : ι → Type w` of `L`-structures generates an equational variety `V` as a
variety (at model universe `u`) if every `G i` models `V` and every finitary equation holding in
all `G i` holds in every `V`-model `B : Type u`. -/
def GeneratesVariety.{u, v, w} {L : FirstOrder.Language.{0, 0}} (V : L.Variety) {ι : Type v}
    (G : ι → Type w) [∀ i, L.Structure (G i)] : Prop :=
  (∀ i, V.Models (G i)) ∧
    ∀ e : L.FinEquation, (∀ i, SatisfiesEquation (G i) e.2.1 e.2.2) →
      ∀ (B : Type u) [L.Structure B], V.Models B → SatisfiesEquation B e.2.1 e.2.2
theorem generatesVariety_def.{u, v, w} {L : FirstOrder.Language.{0, 0}} (V : L.Variety)
    {ι : Type v} (G : ι → Type w) [∀ i, L.Structure (G i)] :
    GeneratesVariety.{u, v, w} V G = ((∀ i, V.Models (G i)) ∧
      ∀ e : L.FinEquation, (∀ i, SatisfiesEquation (G i) e.2.1 e.2.2) →
        ∀ (B : Type u) [L.Structure B], V.Models B → SatisfiesEquation B e.2.1 e.2.2) := by rfl
@[simp, grind =] theorem generatesVariety_iff.{u, v, w} {L : FirstOrder.Language.{0, 0}}
    {V : L.Variety} {ι : Type v} {G : ι → Type w} [∀ i, L.Structure (G i)] :
    GeneratesVariety.{u, v, w} V G ↔ (∀ i, V.Models (G i)) ∧
      ∀ e : L.FinEquation, (∀ i, SatisfiesEquation (G i) e.2.1 e.2.2) →
        ∀ (B : Type u) [L.Structure B], V.Models B → SatisfiesEquation B e.2.1 e.2.2 := Iff.rfl

/-- `G` generates `V` as a variety iff every `G i` models `V` and `(generatedVariety L G).Models B`
is equivalent to `V.Models B` for all `B : Type u`. -/
theorem generatesVariety_iff_models_iff.{u, v, w} {L : FirstOrder.Language.{0, 0}}
    (V : L.Variety) {ι : Type v} (G : ι → Type w) [∀ i, L.Structure (G i)] :
    GeneratesVariety.{u, v, w} V G ↔ (∀ i, V.Models (G i)) ∧
      ∀ (B : Type u) [L.Structure B], (generatedVariety L G).Models B ↔ V.Models B := by
  rw [generatesVariety_iff]
  exact and_congr_right fun hG ↦
    ⟨fun h B _ ↦ ⟨fun hVB e he ↦ hVB e fun i ↦ hG i e he, fun hVB e he ↦ h e he B hVB⟩,
     fun h e he B _ hVB ↦ (h B).mpr hVB e he⟩

/-- The quasivariety generated by an indexed family `G : ι → Type*` of `L`-structures, defined by
all finitary quasi-identities holding in every `G i`. -/
def generatedQuasivariety (L : FirstOrder.Language.{0, 0}) {ι : Type*} (G : ι → Type*)
    [∀ i, L.Structure (G i)] : L.Quasivariety := ⟨{q : L.QuasiIdentity | ∀ i, q.Holds (G i)}⟩
theorem generatedQuasivariety_def (L : FirstOrder.Language.{0, 0}) {ι : Type*} (G : ι → Type*)
    [∀ i, L.Structure (G i)] :
    generatedQuasivariety L G = ⟨{q : L.QuasiIdentity | ∀ i, q.Holds (G i)}⟩ := by rfl
@[simp, grind =] theorem mem_generatedQuasivariety_axioms {L : FirstOrder.Language.{0, 0}}
    {ι : Type*} {G : ι → Type*} [∀ i, L.Structure (G i)] {q : L.QuasiIdentity} :
    q ∈ (generatedQuasivariety L G).axioms ↔ ∀ i, q.Holds (G i) := Iff.rfl
@[simp, grind =] theorem generatedQuasivariety_models_iff {L : FirstOrder.Language.{0, 0}}
    {ι : Type*} {G : ι → Type*} [∀ i, L.Structure (G i)] (B : Type*) [L.Structure B] :
    (generatedQuasivariety L G).Models B ↔
      ∀ q : L.QuasiIdentity, (∀ i, q.Holds (G i)) → q.Holds B := Iff.rfl

/-- An indexed family `G : ι → Type w` of `L`-structures generates an equational variety `V` as a
quasivariety (at model universe `u`) if every `G i` models `V` and every quasi-identity holding in
all `G i` holds in every `V`-model `B : Type u`. -/
def GeneratesQuasivariety.{u, v, w} {L : FirstOrder.Language.{0, 0}} (V : L.Variety) {ι : Type v}
    (G : ι → Type w) [∀ i, L.Structure (G i)] : Prop :=
  (∀ i, V.Models (G i)) ∧
    ∀ q : L.QuasiIdentity, (∀ i, q.Holds (G i)) → ∀ (B : Type u) [L.Structure B],
      V.Models B → q.Holds B
theorem generatesQuasivariety_def.{u, v, w} {L : FirstOrder.Language.{0, 0}} (V : L.Variety)
    {ι : Type v} (G : ι → Type w) [∀ i, L.Structure (G i)] :
    GeneratesQuasivariety.{u, v, w} V G = ((∀ i, V.Models (G i)) ∧
      ∀ q : L.QuasiIdentity, (∀ i, q.Holds (G i)) → ∀ (B : Type u) [L.Structure B],
        V.Models B → q.Holds B) := by rfl
@[simp, grind =] theorem generatesQuasivariety_iff.{u, v, w} {L : FirstOrder.Language.{0, 0}}
    {V : L.Variety} {ι : Type v} {G : ι → Type w} [∀ i, L.Structure (G i)] :
    GeneratesQuasivariety.{u, v, w} V G ↔ (∀ i, V.Models (G i)) ∧
      ∀ q : L.QuasiIdentity, (∀ i, q.Holds (G i)) → ∀ (B : Type u) [L.Structure B],
        V.Models B → q.Holds B := Iff.rfl

/-- Bridge to `FirstOrder.Language.Quasivariety`: `G` generates `V` as a quasivariety iff every
`G i` models `V` and `(generatedQuasivariety L G).Models B ↔ V.Models B` for all `B : Type u`. -/
theorem generatesQuasivariety_iff_models_iff.{u, v, w} {L : FirstOrder.Language.{0, 0}}
    (V : L.Variety) {ι : Type v} (G : ι → Type w) [∀ i, L.Structure (G i)] :
    GeneratesQuasivariety.{u, v, w} V G ↔ (∀ i, V.Models (G i)) ∧
      ∀ (B : Type u) [L.Structure B], (generatedQuasivariety L G).Models B ↔ V.Models B := by
  rw [generatesQuasivariety_iff]
  refine and_congr_right fun hG ↦
    ⟨fun h B _ ↦ ⟨fun hQB e he ↦ ?_, fun hVB q hq ↦ h q hq B hVB⟩,
     fun h q hq B _ hVB ↦ (h B).mpr hVB q hq⟩
  have hqe : ∀ i, (QuasiIdentity.ofEquation e.1 e.2.1 e.2.2).Holds (G i) :=
    fun i ↦ (QuasiIdentity.ofEquation_holds_iff _ _).mpr (hG i e he)
  exact (QuasiIdentity.ofEquation_holds_iff _ _).mp (hQB _ hqe)

/-- Any family `G` that generates an equational variety `V` as a quasivariety also generates `V` as
a variety. -/
theorem GeneratesQuasivariety.generatesVariety.{u, v, w} {L : FirstOrder.Language.{0, 0}}
    {V : L.Variety} {ι : Type v} {G : ι → Type w} [∀ i, L.Structure (G i)]
    (h : GeneratesQuasivariety.{u, v, w} V G) : GeneratesVariety.{u, v, w} V G := by
  obtain ⟨hGV, hQ⟩ := generatesQuasivariety_iff.mp h
  refine generatesVariety_iff.mpr ⟨hGV, fun e he B _ hBV ↦ ?_⟩
  have hqe : ∀ i, (QuasiIdentity.ofEquation e.1 e.2.1 e.2.2).Holds (G i) :=
    fun i ↦ (QuasiIdentity.ofEquation_holds_iff _ _).mpr (he i)
  exact (QuasiIdentity.ofEquation_holds_iff _ _).mp (hQ _ hqe B hBV)

/-- If `G` generates `V` as a quasivariety, `H` is a family of `V`-models, and every `G i` embeds
into some `H k`, then `H` also generates `V` as a quasivariety. -/
theorem GeneratesQuasivariety.of_injective_family.{u, v₁, w₁, v₂, w₂}
    {L : FirstOrder.Language.{0, 0}} {V : L.Variety} {ι : Type v₁} {κ : Type v₂}
    {G : ι → Type w₁} {H : κ → Type w₂} [∀ i, L.Structure (G i)] [∀ k, L.Structure (H k)]
    (hG : GeneratesQuasivariety.{u, v₁, w₁} V G) (hHV : ∀ k, V.Models (H k))
    (hemb : ∀ i, ∃ (k : κ) (φ : G i →[L] H k), Function.Injective φ) :
    GeneratesQuasivariety.{u, v₂, w₂} V H :=
  generatesQuasivariety_iff.mpr ⟨hHV, fun q hqH B _ hB ↦
    (generatesQuasivariety_iff.mp hG).2 q
      (fun i ↦ let ⟨k, φ, hφ⟩ := hemb i; (hqH k).of_injective φ hφ) B hB⟩

/-! ### Section 2: Birkhoff FSI Separation and Quasivariety Generation by Witness Algebras -/

/-- Pullback of a `MonadicCongruence` along a `MonadicMVHom`. -/
def MonadicCongruence.comap {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (f : MonadicMVHom A B) (d : MonadicCongruence B) : MonadicCongruence A where
  r x y := (f x, f y) ∈ d
  iseqv := ⟨fun x ↦ d.iseqv.refl (f x), fun h ↦ d.iseqv.symm h, fun h₁ h₂ ↦ d.iseqv.trans h₁ h₂⟩
  mvAdd' h₁ h₂ := by rw [f.map_mvAdd, f.map_mvAdd]; exact d.mvAdd' h₁ h₂
  mvNeg' h := by rw [f.map_mvNeg, f.map_mvNeg]; exact d.mvNeg' h
  mExists' h := by rw [f.map_mExists, f.map_mExists]; exact d.mExists' h
  mForall' h := by rw [f.map_mForall, f.map_mForall]; exact d.mForall' h

@[simp, grind =] theorem MonadicCongruence.mem_comap {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] {f : MonadicMVHom A B} {d : MonadicCongruence B} {x y : A} :
    (x, y) ∈ d.comap f ↔ (f x, f y) ∈ d := Iff.rfl

/-- For any distinct elements `x ≠ y` in a monadic MV-algebra `B`, there exists a congruence
`c : MonadicCongruence B` whose quotient `c.Quotient` is finitely subdirectly irreducible and
separates `x` from `y`. -/
theorem exists_fsi_quotient_separating {B : Type*} [MonadicMVAlgebra B] {x y : B} (hxy : x ≠ y) :
    ∃ c : MonadicCongruence B, IsMonadicFSI c.Quotient ∧ c.quotientMk x ≠ c.quotientMk y := by
  let S : Set (MonadicCongruence B) := {c : MonadicCongruence B | (x, y) ∉ c}
  have hbot : (⊥ : MonadicCongruence B) ∈ S := by
    change (x, y) ∉ (⊥ : MonadicCongruence B); rw [MonadicCongruence.mem_bot]; exact hxy
  obtain ⟨c, _, hmax⟩ := zorn_le_nonempty₀ S (fun C hCS hchain c₀ hc₀ ↦ by
    let u : MonadicCongruence B :=
      { r := fun a b ↦ ∃ d ∈ C, (a, b) ∈ d
        iseqv := ⟨fun a ↦ ⟨c₀, hc₀, c₀.iseqv.refl a⟩,
          fun ⟨d, hdC, hab⟩ ↦ ⟨d, hdC, d.iseqv.symm hab⟩,
          fun {a b w} ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ ↦ by
            rcases hchain.total hd₁ hd₂ with h12 | h21
            · exact ⟨d₂, hd₂, d₂.iseqv.trans (h12 (x := (a, b)) h₁) h₂⟩
            · exact ⟨d₁, hd₁, d₁.iseqv.trans h₁ (h21 (x := (b, w)) h₂)⟩⟩
        mvAdd' := fun {a₁ b₁ a₂ b₂} ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ ↦ by
          rcases hchain.total hd₁ hd₂ with h12 | h21
          · exact ⟨d₂, hd₂, d₂.mvAdd' (h12 (x := (a₁, b₁)) h₁) h₂⟩
          · exact ⟨d₁, hd₁, d₁.mvAdd' h₁ (h21 (x := (a₂, b₂)) h₂)⟩
        mvNeg' := fun ⟨d, hd, h⟩ ↦ ⟨d, hd, d.mvNeg' h⟩
        mExists' := fun ⟨d, hd, h⟩ ↦ ⟨d, hd, d.mExists' h⟩
        mForall' := fun ⟨d, hd, h⟩ ↦ ⟨d, hd, d.mForall' h⟩ }
    exact ⟨u, fun ⟨d, hdC, hxy_d⟩ ↦ hCS hdC hxy_d, fun d hdC _ hp ↦ ⟨d, hdC, hp⟩⟩) ⊥ hbot
  have hne : c.quotientMk x ≠ c.quotientMk y := fun hEq ↦ hmax.prop (c.quotientMk_eq_iff.mp hEq)
  refine ⟨c, isMonadicFSI_iff.mpr ⟨⟨⟨c.quotientMk x, c.quotientMk y, hne⟩⟩,
    fun d₁ d₂ hinf ↦ ?_⟩, hne⟩
  by_contra! hnot; obtain ⟨hd₁, hd₂⟩ := hnot
  have hex_pair {d : MonadicCongruence c.Quotient} (hd : d ≠ ⊥) :
      (c.quotientMk x, c.quotientMk y) ∈ d := by
    have hlt : c < d.comap c.quotientMkHom := by
      refine lt_of_le_of_ne (fun ⟨a, b⟩ hab ↦ ?_) (fun hEq ↦ hd ?_)
      · rw [MonadicCongruence.mem_comap, c.quotientMkHom_apply, c.quotientMkHom_apply,
          c.quotientMk_eq_iff.mpr hab]; exact d.iseqv.refl _
      · refine MonadicCongruence.ext fun q₁ q₂ ↦
          _root_.Quotient.inductionOn q₁ fun a ↦ _root_.Quotient.inductionOn q₂ fun b ↦ ?_
        change (c.quotientMk a, c.quotientMk b) ∈ d ↔
          (c.quotientMk a, c.quotientMk b) ∈ (⊥ : MonadicCongruence c.Quotient)
        rw [MonadicCongruence.mem_bot, c.quotientMk_eq_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have hc' : (a, b) ∈ d.comap c.quotientMkHom := by
            rw [MonadicCongruence.mem_comap, c.quotientMkHom_apply, c.quotientMkHom_apply]; exact h
          rwa [← hEq] at hc'
        · have hc' : (a, b) ∈ d.comap c.quotientMkHom := hEq ▸ h
          rwa [MonadicCongruence.mem_comap, c.quotientMkHom_apply, c.quotientMkHom_apply] at hc'
    have hxy_comap : (x, y) ∈ d.comap c.quotientMkHom := by
      by_contra hxy_not; exact hlt.ne (hmax.eq_of_le hxy_not hlt.le)
    rwa [MonadicCongruence.mem_comap, c.quotientMkHom_apply, c.quotientMkHom_apply] at hxy_comap
  have hboth : (c.quotientMk x, c.quotientMk y) ∈ d₁ ⊓ d₂ := ⟨hex_pair hd₁, hex_pair hd₂⟩
  rw [hinf, MonadicCongruence.mem_bot] at hboth; exact hne hboth

/-- Any quasi-identity over `monadicMVLanguage` that holds in every FSI monadic MV-algebra in
`Type u` holds in every monadic MV-algebra in `Type u`. -/
theorem quasiIdentity_holds_of_fsi.{u} {q : monadicMVLanguage.QuasiIdentity}
    (hfsi : ∀ (Q : Type u) [MonadicMVAlgebra Q], IsMonadicFSI Q → q.Holds Q)
    (B : Type u) [MonadicMVAlgebra B] : q.Holds B := by
  intro v hv; by_contra hne
  obtain ⟨c, hc_fsi, hc_sep⟩ := exists_fsi_quotient_separating hne
  let π := c.quotientMkHom.toLanguageHom
  have hrealize (t : monadicMVLanguage.Term (Fin q.arity)) :
      t.realize (π ∘ v) = π (t.realize v) := HomClass.realize_term π
  have hqQ := hfsi c.Quotient hc_fsi (π ∘ v) fun p hp ↦ by rw [hrealize p.1, hrealize p.2, hv p hp]
  rw [hrealize q.lhs, hrealize q.rhs, MonadicMVHom.toLanguageHom_apply,
    MonadicMVHom.toLanguageHom_apply, c.quotientMkHom_apply, c.quotientMkHom_apply] at hqQ
  exact hc_sep hqQ

/-- Bundled index structure parametrizing all concrete `ℒ`-functional algebras with witnesses in
universe `u`. -/
structure LFunctionalWitnessIdx.{u} where
  /-- Underlying domain set `X`. -/ X : Type u
  /-- Underlying MV-chain `C`. -/ C : Type u
  /-- Nonemptiness of `X`. -/ instNonempty : Nonempty X
  /-- MV-algebra structure on `C`. -/ instMV : MVAlgebra C
  /-- Concrete `ℒ`-functional algebra `F ≤ C^X`. -/
  algebra : @LFunctionalAlgebra X C instNonempty instMV
  /-- Universal-witness property on `algebra`. -/ hasWitnesses : algebra.HasForallWitnesses

attribute [local instance] LFunctionalWitnessIdx.instNonempty LFunctionalWitnessIdx.instMV

/-- Carrier family of all `ℒ`-functional algebras with witnesses in universe `u`. -/
abbrev LFunctionalWitnessIdx.Carrier.{u} (I : LFunctionalWitnessIdx.{u}) : Type u :=
  I.algebra.Carrier

/-- The class of `ℒ`-functional algebras with witnesses generates `mmvVariety` as a quasivariety. -/
theorem lFunctionalWithWitnesses_generates_quasivariety.{u} :
    GeneratesQuasivariety.{u, u + 1, u} mmvVariety LFunctionalWitnessIdx.Carrier.{u} := by
  rw [generatesQuasivariety_iff]
  refine ⟨fun I ↦ mmvVariety_models_of_monadicMVAlgebra I.Carrier, fun q hq B _ hB ↦ ?_⟩
  rcases mmvVariety_models_iff.mp hB with ⟨instB, rfl⟩
  refine @quasiIdentity_holds_of_fsi q (fun Q _ hQ ↦ ?_) B instB
  obtain ⟨X, C, hX, instC, F, hF, ⟨iso⟩⟩ := fsi_iso_lFunctionalWithWitnesses hQ
  let I : LFunctionalWitnessIdx.{u} := ⟨X, C, hX, instC, F, hF⟩
  exact (hq I).of_equiv iso.symm.toLanguageEquiv

/-! ### Section 3: Finite Embeddability Property of `𝕄𝕄𝕍_FSI` and `𝕄𝕄𝕍` -/

/-- Strong partial monadic MV-embedding on `S : Set A`, extending `MVAlgebra.IsPartialMVEmbedding`
with preservation of `mExists` and `mForall` whenever the operand and result lie in `S`. -/
def IsPartialMMVEmbedding {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (S : Set A) (h : A → B) : Prop :=
  IsPartialMVEmbedding S h ∧
    (∀ a ∈ S, mExists a ∈ S → h (mExists a) = mExists (h a)) ∧
    (∀ a ∈ S, mForall a ∈ S → h (mForall a) = mForall (h a))
theorem isPartialMMVEmbedding_def {A B : Type*} [MonadicMVAlgebra A] [MonadicMVAlgebra B]
    (S : Set A) (h : A → B) :
    IsPartialMMVEmbedding S h = (IsPartialMVEmbedding S h ∧
      (∀ a ∈ S, mExists a ∈ S → h (mExists a) = mExists (h a)) ∧
      (∀ a ∈ S, mForall a ∈ S → h (mForall a) = mForall (h a))) := by rfl
@[simp, grind =] theorem isPartialMMVEmbedding_iff {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] {S : Set A} {h : A → B} :
    IsPartialMMVEmbedding S h ↔ IsPartialMVEmbedding S h ∧
      (∀ a ∈ S, mExists a ∈ S → h (mExists a) = mExists (h a)) ∧
      (∀ a ∈ S, mForall a ∈ S → h (mForall a) = mForall (h a)) := Iff.rfl

/-- Post-composition of a strong partial monadic MV-embedding with a monadic MV-isomorphism. -/
theorem IsPartialMMVEmbedding.comp_equiv {A B C : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] [MonadicMVAlgebra C] {S : Set A} {h : A → B}
    (hh : IsPartialMMVEmbedding S h) (e : MonadicMVEquiv B C) :
    IsPartialMMVEmbedding S (e ∘ h) := by
  rw [isPartialMMVEmbedding_iff, isPartialMVEmbedding_iff]
  refine ⟨⟨fun a ha b hb hab ↦ hh.1.injOn ha hb (e.toMVEquiv.toEquiv.injective hab),
    fun a ha b hb ↦ e.toMVEquiv.map_mvLe_iff.trans (hh.1.mvLe_iff ha hb),
    fun h0 ↦ (congrArg e (hh.1.map_mvZero h0)).trans e.map_mvZero,
    fun h1 ↦ (congrArg e (hh.1.map_mvOne h1)).trans e.toMVEquiv.toMVHom.map_mvOne,
    fun a ha hna ↦ (congrArg e (hh.1.map_mvNeg ha hna)).trans (e.map_mvNeg (h a)),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvAdd ha hb hab)).trans (e.map_mvAdd _ _),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvImp ha hb hab)).trans (e.map_mvImp _ _),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvMul ha hb hab)).trans (e.map_mvMul _ _),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvSub ha hb hab)).trans (e.map_mvSub _ _),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvSup ha hb hab)).trans (e.map_mvSup _ _),
    fun a ha b hb hab ↦ (congrArg e (hh.1.map_mvInf ha hb hab)).trans (e.map_mvInf _ _)⟩,
    fun a ha hEa ↦ (congrArg e (hh.2.1 a ha hEa)).trans (e.map_mExists (h a)),
    fun a ha hFa ↦ (congrArg e (hh.2.2 a ha hFa)).trans (e.map_mForall (h a))⟩

/-- A class predicate `K` of monadic MV-algebras in `Type u` has the finite embeddability property
if every finite subset `S` of any `B` in `K` admits a strong partial monadic MV-embedding into a
finite algebra `D : Type u` belonging to `K`. -/
def HasMMVFiniteEmbeddabilityProperty.{u}
    (K : ∀ (A : Type u) [MonadicMVAlgebra A], Prop) : Prop :=
  ∀ (B : Type u) [MonadicMVAlgebra B], K B → ∀ (S : Set B), S.Finite →
    ∃ (D : Type u) (instD : MonadicMVAlgebra D),
      @K D instD ∧ Finite D ∧ ∃ h : B → D, @IsPartialMMVEmbedding B D _ instD S h
theorem hasMMVFiniteEmbeddabilityProperty_def.{u}
    (K : ∀ (A : Type u) [MonadicMVAlgebra A], Prop) :
    HasMMVFiniteEmbeddabilityProperty.{u} K =
      (∀ (B : Type u) [MonadicMVAlgebra B], K B → ∀ (S : Set B), S.Finite →
        ∃ (D : Type u) (instD : MonadicMVAlgebra D),
          @K D instD ∧ Finite D ∧ ∃ h : B → D, @IsPartialMMVEmbedding B D _ instD S h) := by rfl
@[simp, grind =] theorem hasMMVFiniteEmbeddabilityProperty_iff.{u}
    {K : ∀ (A : Type u) [MonadicMVAlgebra A], Prop} :
    HasMMVFiniteEmbeddabilityProperty.{u} K ↔
      ∀ (B : Type u) [MonadicMVAlgebra B], K B → ∀ (S : Set B), S.Finite →
        ∃ (D : Type u) (instD : MonadicMVAlgebra D),
          @K D instD ∧ Finite D ∧ ∃ h : B → D, @IsPartialMMVEmbedding B D _ instD S h := Iff.rfl

/-- Any monadic MV-algebra `B` admitting an injective MV-homomorphism `ι : MVHom B (X → C)` into
functions from a nonempty domain `X` to an MV-chain `C` with `∀`-witnesses admits, on every finite
subset `S ⊆ B`, a strong partial monadic MV-embedding into `FiniteFunctionalMMV m n` (`L_m^n`) with
`1 ≤ m`, `1 ≤ n`, `Fin n ↪ X`, and `n ≤ |X|`. -/
theorem exists_finiteFunctionalMMV_partial_embedding.{u, v, w}
    {B : Type u} [MonadicMVAlgebra B] {X : Type v} [Nonempty X] {C : Type w} [MVAlgebra C]
    (hC : IsMVChain C) (ι : MVHom B (X → C)) (hι : Function.Injective ι)
    (hwit : ∀ a : B, ∃ x_a : X, ∀ x : X, ι (mForall a) x = ι a x_a)
    {S : Set B} (hS : S.Finite) :
    ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n),
      Nonempty (Fin n ↪ X) ∧ (n : Cardinal.{v}) ≤ Cardinal.mk X ∧
      ∃ h : B → FiniteFunctionalMMV m n, IsPartialMMVEmbedding S h := by
  classical
  let ιx (x : X) : MVHom B C := (⟨fun g ↦ g x, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩ : MVHom _ C).comp ι
  choose wit hwit_eq using hwit
  have hewit_eq (a : B) (x : X) : ι (mExists a) x = ι a (wit (mvNeg a)) := by
    rw [mExists_eq_mvNeg_mForall_mvNeg]
    exact ((ιx x).map_mvNeg _).trans
      ((congrArg mvNeg (hwit_eq (mvNeg a) x)).trans
        ((congrArg mvNeg ((ιx (wit (mvNeg a))).map_mvNeg a)).trans (mvNeg_neg _)))
  let NonLePairs := {p : S × S // ¬ mvLe (p.1 : B) (p.2 : B)}
  have hsep_ex (p : NonLePairs) : ∃ x : X, ¬ mvLe (ι p.1.1.1 x) (ι p.1.2.1 x) := by
    by_contra! hall
    have himp : ι (mvImp p.1.1.1 p.1.2.1) = ι mvOne := funext fun x ↦
      ((ιx x).map_mvImp _ _).trans
        ((mvLe_iff_mvImp_eq_one.mp (hall x)).trans (ιx x).map_mvOne.symm)
    exact p.2 (mvLe_iff_mvImp_eq_one.mpr (hι himp))
  choose sep hsep using hsep_ex
  let x_def : X := Classical.arbitrary X
  have _ : Finite S := hS.to_subtype
  let X₀ : Set X := {x_def} ∪ (wit '' S) ∪ ((fun a ↦ wit (mvNeg a)) '' S) ∪ Set.range sep
  have hX₀_fin : X₀.Finite :=
    (((Set.finite_singleton x_def).union (hS.image wit)).union
      (hS.image fun a ↦ wit (mvNeg a))).union (Set.finite_range sep)
  let F₀ : Finset X := hX₀_fin.toFinset
  have hx_def_mem : x_def ∈ F₀ := hX₀_fin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inl rfl)))
  let n : ℕ := F₀.card
  have hn : 1 ≤ n := Finset.card_pos.mpr ⟨x_def, hx_def_mem⟩
  let eX : F₀ ≃ Fin n := F₀.equivFin
  let embX : Fin n ↪ X := eX.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hcard : (n : Cardinal.{v}) ≤ Cardinal.mk X := by
    rw [← Cardinal.mk_coe_finset (s := F₀)]; exact Cardinal.mk_le_of_injective Subtype.val_injective
  let C₀ : Set C := (⋃ a ∈ S, ⋃ x ∈ (F₀ : Set X), ({ι a x} : Set C)) ∪ {mvZero, mvOne}
  have hC₀_fin : C₀.Finite :=
    (hS.biUnion fun a _ ↦ F₀.finite_toSet.biUnion fun x _ ↦ Set.finite_singleton (ι a x)).union
      ((Set.finite_singleton mvOne).insert mvZero)
  have hmemC₀ {a : B} (ha : a ∈ S) {x : X} (hx : x ∈ F₀) : ι a x ∈ C₀ :=
    Or.inl (Set.mem_biUnion ha (Set.mem_biUnion hx rfl))
  have h0C₀ : (mvZero : C) ∈ C₀ := Or.inr (Or.inl rfl)
  have h1C₀ : (mvOne : C) ∈ C₀ := Or.inr (Or.inr rfl)
  obtain ⟨m, hm, f, hf, _⟩ := hC.exists_isPartialMVEmbedding_lukasiewiczChain hC₀_fin
  let h : B → FiniteFunctionalMMV m n := fun a ↦ ⟨fun j ↦ f (ι a (embX j))⟩
  have hemb_mem (j : Fin n) : embX j ∈ F₀ := (eX.symm j).2
  have hmvLe {a : B} (ha : a ∈ S) {b : B} (hb : b ∈ S) : mvLe (h a) (h b) ↔ mvLe a b := by
    rw [FunctionalMMV.mvLe_iff]
    refine ⟨fun hle ↦ ?_, fun hle j ↦
      (hf.mvLe_iff (hmemC₀ ha (hemb_mem j)) (hmemC₀ hb (hemb_mem j))).mpr
        ((ιx (embX j)).map_mvLe hle)⟩
    by_contra hnot
    let p : NonLePairs := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hnot⟩
    have hsepF : sep p ∈ F₀ := hX₀_fin.mem_toFinset.mpr (Or.inr ⟨p, rfl⟩)
    let j : Fin n := eX ⟨sep p, hsepF⟩
    have hj : embX j = sep p := congrArg Subtype.val (eX.symm_apply_apply ⟨sep p, hsepF⟩)
    have hfj : mvLe (f (ι a (embX j))) (f (ι b (embX j))) := hle j
    rw [hj, hf.mvLe_iff (hmemC₀ ha hsepF) (hmemC₀ hb hsepF)] at hfj
    exact hsep p hfj
  have hbin (opB : B → B → B) (opC : C → C → C)
      (opCh : LukasiewiczChain m → LukasiewiczChain m → LukasiewiczChain m)
      (hι_op : ∀ x a b, ι (opB a b) x = opC (ι a x) (ι b x))
      (hf_op : ∀ {u v : C}, u ∈ C₀ → v ∈ C₀ → opC u v ∈ C₀ → f (opC u v) = opCh (f u) (f v))
      {a : B} (ha : a ∈ S) {b : B} (hb : b ∈ S) (hab : opB a b ∈ S) (j : Fin n) :
      f (ι (opB a b) (embX j)) = opCh (f (ι a (embX j))) (f (ι b (embX j))) := by
    have heq := hι_op (embX j) a b; rw [heq]
    exact hf_op (hmemC₀ ha (hemb_mem j)) (hmemC₀ hb (hemb_mem j)) (heq ▸ hmemC₀ hab (hemb_mem j))
  refine ⟨m, n, hm, hn, ⟨embX⟩, hcard, h, isPartialMMVEmbedding_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [isPartialMVEmbedding_iff]
    refine ⟨fun a ha b hb hab ↦ mvLe_antisymm
      ((hmvLe ha hb).mp (hab ▸ mvLe_refl (h a))) ((hmvLe hb ha).mp (hab.symm ▸ mvLe_refl (h b))),
      fun a ha b hb ↦ hmvLe ha hb, ?_, ?_, ?_,
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvAdd mvAdd mvAdd
        (fun x ↦ (ιx x).map_mvAdd) hf.map_mvAdd ha hb hab),
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvImp mvImp mvImp
        (fun x ↦ (ιx x).map_mvImp) hf.map_mvImp ha hb hab),
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvMul mvMul mvMul
        (fun x ↦ (ιx x).map_mvMul) hf.map_mvMul ha hb hab),
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvSub mvSub mvSub
        (fun x ↦ (ιx x).map_mvSub) hf.map_mvSub ha hb hab),
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvSup mvSup mvSup
        (fun x ↦ (ιx x).map_mvSup) hf.map_mvSup ha hb hab),
      fun a ha b hb hab ↦ FunctionalMMV.ext (hbin mvInf mvInf mvInf
        (fun x ↦ (ιx x).map_mvInf) hf.map_mvInf ha hb hab)⟩
    · intro _; refine FunctionalMMV.ext fun j ↦ ?_
      change f (ι mvZero (embX j)) = mvZero
      rw [show ι mvZero (embX j) = mvZero from (ιx (embX j)).map_mvZero, hf.map_mvZero h0C₀]
    · intro _; refine FunctionalMMV.ext fun j ↦ ?_
      change f (ι mvOne (embX j)) = mvOne
      rw [show ι mvOne (embX j) = mvOne from (ιx (embX j)).map_mvOne, hf.map_mvOne h1C₀]
    · intro a ha hna; refine FunctionalMMV.ext fun j ↦ ?_
      change f (ι (mvNeg a) (embX j)) = mvNeg (f (ι a (embX j)))
      have heq : ι (mvNeg a) (embX j) = mvNeg (ι a (embX j)) := (ιx (embX j)).map_mvNeg a
      rw [heq]; exact hf.map_mvNeg (hmemC₀ ha (hemb_mem j)) (heq ▸ hmemC₀ hna (hemb_mem j))
  · intro a ha _
    have hwF : wit (mvNeg a) ∈ F₀ := hX₀_fin.mem_toFinset.mpr (Or.inl (Or.inr ⟨a, ha, rfl⟩))
    let j₀ : Fin n := eX ⟨wit (mvNeg a), hwF⟩
    have hj₀ : embX j₀ = wit (mvNeg a) :=
      congrArg Subtype.val (eX.symm_apply_apply ⟨wit (mvNeg a), hwF⟩)
    have hle_j₀ (j : Fin n) : h a j ≤ h a j₀ := by
      rw [← mvLe_icc_iff]; change mvLe (f (ι a (embX j))) (f (ι a (embX j₀)))
      rw [hj₀, hf.mvLe_iff (hmemC₀ ha (hemb_mem j)) (hmemC₀ ha hwF), ← hewit_eq a (embX j)]
      exact (ιx (embX j)).map_mvLe (mvLe_mExists a)
    have hsup : (⨆ j : Fin n, h a j) = h a j₀ :=
      le_antisymm (iSup_le hle_j₀) (le_iSup (fun j ↦ h a j) j₀)
    refine FunctionalMMV.ext fun k ↦ ?_
    rw [FunctionalMMV.mExists_lukasiewiczChain_apply, hsup]
    change f (ι (mExists a) (embX k)) = f (ι a (embX j₀)); rw [hewit_eq a (embX k), hj₀]
  · intro a ha _
    have hwF : wit a ∈ F₀ := hX₀_fin.mem_toFinset.mpr (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
    let j₀ : Fin n := eX ⟨wit a, hwF⟩
    have hj₀ : embX j₀ = wit a := congrArg Subtype.val (eX.symm_apply_apply ⟨wit a, hwF⟩)
    have hle_j₀ (j : Fin n) : h a j₀ ≤ h a j := by
      rw [← mvLe_icc_iff]; change mvLe (f (ι a (embX j₀))) (f (ι a (embX j)))
      rw [hj₀, hf.mvLe_iff (hmemC₀ ha hwF) (hmemC₀ ha (hemb_mem j)), ← hwit_eq a (embX j)]
      exact (ιx (embX j)).map_mvLe (mForall_mvLe a)
    have hinf : (⨅ j : Fin n, h a j) = h a j₀ :=
      le_antisymm (iInf_le (fun j ↦ h a j) j₀) (le_iInf hle_j₀)
    refine FunctionalMMV.ext fun k ↦ ?_
    rw [FunctionalMMV.mForall_lukasiewiczChain_apply, hinf]
    change f (ι (mForall a) (embX k)) = f (ι a (embX j₀)); rw [hwit_eq a (embX k), hj₀]

/-- Every finite subset `S` of a concrete `ℒ`-functional algebra `F ≤ C^X` with witnesses admits a
strong partial monadic MV-embedding into `FiniteFunctionalMMV m n` (`L_m^n`) with `1 ≤ m`, `1 ≤ n`,
and `n ≤ |X|`. -/
theorem fep_lFunctionalWithWitnesses {X C : Type*} [Nonempty X] [MVAlgebra C]
    (F : LFunctionalAlgebra X C) (hF : F.HasForallWitnesses) {S : Set F.Carrier} (hS : S.Finite) :
    ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n),
      Nonempty (Fin n ↪ X) ∧ (n : Cardinal) ≤ Cardinal.mk X ∧
      ∃ h : F.Carrier → FiniteFunctionalMMV m n, IsPartialMMVEmbedding S h :=
  exists_finiteFunctionalMMV_partial_embedding F.isMVChain F.subtypeMVHom F.subtypeMVHom_injective
    (by simpa only [LFunctionalAlgebra.subtypeMVHom_apply] using
      LFunctionalAlgebra.hasForallWitnesses_iff.mp hF)
    hS

/-- Partial finite embeddability of `ℒ`-functional algebras with witnesses phrased directly in the
`(0, →, ∀)` subsignature: for every finite `S ⊆ F.Carrier`, there exist `m, n ≥ 1` with `n ≤ |X|`
and a map `h : F.Carrier → FiniteFunctionalMMV m n` injective on `S` preserving `mvZero`, `mvImp`,
and `mForall` whenever the inputs and output belong to `S`. -/
theorem fep_lFunctionalWithWitnesses_zero_imp_forall {X C : Type*} [Nonempty X] [MVAlgebra C]
    (F : LFunctionalAlgebra X C) (hF : F.HasForallWitnesses) {S : Set F.Carrier} (hS : S.Finite) :
    ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n), (n : Cardinal) ≤ Cardinal.mk X ∧
      ∃ h : F.Carrier → FiniteFunctionalMMV m n, Set.InjOn h S ∧ (mvZero ∈ S → h mvZero = mvZero) ∧
        (∀ a₁ ∈ S, ∀ a₂ ∈ S, mvImp a₁ a₂ ∈ S → h (mvImp a₁ a₂) = mvImp (h a₁) (h a₂)) ∧
        (∀ a ∈ S, mForall a ∈ S → h (mForall a) = mForall (h a)) := by
  obtain ⟨m, n, hm, hn, _, hcard, h, hh⟩ := fep_lFunctionalWithWitnesses F hF hS
  exact ⟨m, n, hm, hn, hcard, h, hh.1.injOn, hh.1.map_mvZero,
    fun _ ha₁ _ ha₂ h₁₂ ↦ hh.1.map_mvImp ha₁ ha₂ h₁₂, hh.2.2⟩

/-- Every monadic MV-algebra `B` satisfying `IsLFunctionalWithWitnesses B` partially embeds any
finite subset `S ⊆ B` into `FiniteFunctionalMMV m n` for some `1 ≤ m` and `1 ≤ n`. -/
theorem fep_of_isLFunctionalWithWitnesses.{u} {B : Type u} [MonadicMVAlgebra B]
    (hB : IsLFunctionalWithWitnesses.{u} B) {S : Set B} (hS : S.Finite) :
    ∃ (m n : ℕ) (_ : 1 ≤ m) (_ : 1 ≤ n) (h : B → FiniteFunctionalMMV m n),
      IsPartialMMVEmbedding S h := by
  obtain ⟨X, C, hX, instC, hC, ι, hι, _, hwit⟩ := isLFunctionalWithWitnesses_iff.mp hB
  let _ := hX; let _ := instC
  obtain ⟨m, n, hm, hn, _, _, h, hh⟩ :=
    exists_finiteFunctionalMMV_partial_embedding hC ι hι hwit hS
  exact ⟨m, n, hm, hn, h, hh⟩

/-- The class of finitely subdirectly irreducible monadic MV-algebras has the finite embeddability
property. -/
theorem mmvFSI_hasFiniteEmbeddabilityProperty.{u} :
    HasMMVFiniteEmbeddabilityProperty.{u} (fun A _ ↦ IsMonadicFSI A) := by
  rw [hasMMVFiniteEmbeddabilityProperty_iff]; intro B _ hB S hS
  obtain ⟨m, n, hm, hn, h, hh⟩ :=
    fep_of_isLFunctionalWithWitnesses hB.isLFunctionalWithWitnesses hS
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := monadicMVEquivULift.{u, 0} (FiniteFunctionalMMV m n)
  exact ⟨ULift.{u} (FiniteFunctionalMMV m n), inferInstance,
    e.isMonadicFSI_iff.mp (isMonadicFSI_functionalMMV_lukasiewiczChain hm), inferInstance,
    e ∘ h, hh.comp_equiv e⟩

/-- The variety of all monadic MV-algebras has the finite embeddability property. -/
theorem mmv_hasFiniteEmbeddabilityProperty.{u} :
    HasMMVFiniteEmbeddabilityProperty.{u} (fun _ _ ↦ True) := by
  rw [hasMMVFiniteEmbeddabilityProperty_iff]; intro B _ _ S hS
  have _ : Finite S := hS.to_subtype
  let NonLePairs := {p : S × S // ¬ mvLe (p.1 : B) (p.2 : B)}
  have hq_ex (p : NonLePairs) : ∃ c : MonadicCongruence B, IsMonadicFSI c.Quotient ∧
      ¬ mvLe (c.quotientMkHom p.1.1.1) (c.quotientMkHom p.1.2.1) := by
    have hne : mvImp (p.1.1 : B) (p.1.2 : B) ≠ mvOne :=
      fun h1 ↦ p.2 (mvLe_iff_mvImp_eq_one.mpr h1)
    obtain ⟨c, hc_fsi, hc_sep⟩ := exists_fsi_quotient_separating hne
    refine ⟨c, hc_fsi, fun hle ↦ hc_sep ?_⟩
    rw [← c.quotientMkHom_apply, ← c.quotientMkHom_apply, c.quotientMkHom.map_mvImp,
      c.quotientMkHom.map_mvOne]
    exact mvLe_iff_mvImp_eq_one.mp hle
  choose c hc_fsi hc_nle using hq_ex
  let π (p : NonLePairs) : MonadicMVHom B (c p).Quotient := (c p).quotientMkHom
  have hfep_p (p : NonLePairs) : ∃ (D : Type u) (instD : MonadicMVAlgebra D),
      Finite D ∧ ∃ hp : (c p).Quotient → D,
        @IsPartialMMVEmbedding (c p).Quotient D _ instD (π p '' S) hp := by
    obtain ⟨D, instD, _, hfin, hp, hhp⟩ :=
      (hasMMVFiniteEmbeddabilityProperty_iff.mp mmvFSI_hasFiniteEmbeddabilityProperty.{u})
        (c p).Quotient (hc_fsi p) (π p '' S) (hS.image (π p))
    exact ⟨D, instD, hfin, hp, hhp⟩
  choose D instD hfinD hp hhp using hfep_p
  let _ (p : NonLePairs) : MonadicMVAlgebra (D p) := instD p
  have _ (p : NonLePairs) : Finite (D p) := hfinD p
  let h : B → ∀ p : NonLePairs, D p := fun b p ↦ hp p (π p b)
  have hmem {a : B} (ha : a ∈ S) (p : NonLePairs) : π p a ∈ π p '' S := ⟨a, ha, rfl⟩
  have hmvLe {a : B} (ha : a ∈ S) {b : B} (hb : b ∈ S) : mvLe (h a) (h b) ↔ mvLe a b := by
    rw [mvLe_pi_iff]
    refine ⟨fun hle ↦ ?_, fun hle p ↦
      ((hhp p).1.mvLe_iff (hmem ha p) (hmem hb p)).mpr ((π p).map_mvLe hle)⟩
    by_contra hnot; let p : NonLePairs := ⟨(⟨a, ha⟩, ⟨b, hb⟩), hnot⟩
    exact hc_nle p (((hhp p).1.mvLe_iff (hmem ha p) (hmem hb p)).mp (hle p))
  have hbin (opB : B → B → B) (opQ : ∀ p, (c p).Quotient → (c p).Quotient → (c p).Quotient)
      (opD : ∀ p, D p → D p → D p) (hπ_op : ∀ p a b, π p (opB a b) = opQ p (π p a) (π p b))
      (hhp_op : ∀ p {u v}, u ∈ π p '' S → v ∈ π p '' S → opQ p u v ∈ π p '' S →
        hp p (opQ p u v) = opD p (hp p u) (hp p v))
      {a : B} (ha : a ∈ S) {b : B} (hb : b ∈ S) (hab : opB a b ∈ S) (p : NonLePairs) :
      hp p (π p (opB a b)) = opD p (h a p) (h b p) := by
    rw [hπ_op p a b]; exact hhp_op p (hmem ha p) (hmem hb p) (hπ_op p a b ▸ hmem hab p)
  refine ⟨∀ p : NonLePairs, D p, inferInstance, trivial, inferInstance, h,
    isPartialMMVEmbedding_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [isPartialMVEmbedding_iff]
    refine ⟨fun a ha b hb hab ↦ mvLe_antisymm
      ((hmvLe ha hb).mp (hab ▸ mvLe_refl (h a))) ((hmvLe hb ha).mp (hab.symm ▸ mvLe_refl (h b))),
      fun a ha b hb ↦ hmvLe ha hb, ?_, ?_, ?_,
      fun a ha b hb hab ↦ funext (hbin mvAdd (fun _ ↦ mvAdd) (fun _ ↦ mvAdd)
        (fun p ↦ (π p).map_mvAdd) (fun p ↦ (hhp p).1.map_mvAdd) ha hb hab),
      fun a ha b hb hab ↦ funext (hbin mvImp (fun _ ↦ mvImp) (fun _ ↦ mvImp)
        (fun p ↦ (π p).map_mvImp) (fun p ↦ (hhp p).1.map_mvImp) ha hb hab),
      fun a ha b hb hab ↦ funext (hbin mvMul (fun _ ↦ mvMul) (fun _ ↦ mvMul)
        (fun p ↦ (π p).map_mvMul) (fun p ↦ (hhp p).1.map_mvMul) ha hb hab),
      fun a ha b hb hab ↦ funext (hbin mvSub (fun _ ↦ mvSub) (fun _ ↦ mvSub)
        (fun p ↦ (π p).map_mvSub) (fun p ↦ (hhp p).1.map_mvSub) ha hb hab),
      fun a ha b hb hab ↦ funext (hbin mvSup (fun _ ↦ mvSup) (fun _ ↦ mvSup)
        (fun p ↦ (π p).map_mvSup) (fun p ↦ (hhp p).1.map_mvSup) ha hb hab),
      fun a ha b hb hab ↦ funext (hbin mvInf (fun _ ↦ mvInf) (fun _ ↦ mvInf)
        (fun p ↦ (π p).map_mvInf) (fun p ↦ (hhp p).1.map_mvInf) ha hb hab)⟩
    · intro h0; funext p; change hp p (π p mvZero) = mvZero
      rw [(π p).map_mvZero]; exact (hhp p).1.map_mvZero ((π p).map_mvZero ▸ hmem h0 p)
    · intro h1; funext p; change hp p (π p mvOne) = mvOne
      rw [(π p).map_mvOne]; exact (hhp p).1.map_mvOne ((π p).map_mvOne ▸ hmem h1 p)
    · intro a ha hna; funext p; change hp p (π p (mvNeg a)) = mvNeg (h a p)
      rw [(π p).map_mvNeg]; exact (hhp p).1.map_mvNeg (hmem ha p) ((π p).map_mvNeg a ▸ hmem hna p)
  · intro a ha hEa; funext p; change hp p (π p (mExists a)) = mExists (h a p)
    rw [(π p).map_mExists]; exact (hhp p).2.1 _ (hmem ha p) ((π p).map_mExists a ▸ hmem hEa p)
  · intro a ha hFa; funext p; change hp p (π p (mForall a)) = mForall (h a p)
    rw [(π p).map_mForall]; exact (hhp p).2.2 _ (hmem ha p) ((π p).map_mForall a ▸ hmem hFa p)

/-! ### Section 4: Subterm Realization and Finite/Standard Quasivariety Generation of `𝕄𝕄𝕍` -/

/-- List of all syntactic subterms (including the term itself) of a `monadicMVLanguage.Term α`. -/
def termSubterms {α : Type*} :
    monadicMVLanguage.Term α → List (monadicMVLanguage.Term α)
  | .var x => [.var x]
  | .func op ts => .func op ts :: (List.finRange _).flatMap fun i ↦ termSubterms (ts i)

@[simp, grind =] theorem termSubterms_var {α : Type*} (x : α) :
    termSubterms (Term.var x : monadicMVLanguage.Term α) = [.var x] := by rfl
@[simp, grind =] theorem termSubterms_func {α : Type*} {k : ℕ} (op : monadicMVLanguage.Functions k)
    (ts : Fin k → monadicMVLanguage.Term α) :
    termSubterms (Term.func op ts) =
      .func op ts :: (List.finRange k).flatMap fun i ↦ termSubterms (ts i) := by rfl

/-- Every `monadicMVLanguage` term belongs to its own subterm list `termSubterms t`. -/
theorem self_mem_termSubterms {α : Type*} (t : monadicMVLanguage.Term α) :
    t ∈ termSubterms t := by cases t <;> simp

/-- Every subterm of an argument `ts i` belongs to `termSubterms (Term.func op ts)`. -/
theorem arg_subterms_subset {α : Type*} {k : ℕ} (op : monadicMVLanguage.Functions k)
    (ts : Fin k → monadicMVLanguage.Term α) (i : Fin k) {u : monadicMVLanguage.Term α}
    (hu : u ∈ termSubterms (ts i)) : u ∈ termSubterms (.func op ts) :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hu⟩)

/-- A strong partial monadic MV-embedding `h : A → B` on `S` commutes with `Term.realize` on any
term `t` whose subterm realizations under `v` all belong to `S`. -/
theorem realize_eq_of_isPartialMMVEmbedding {A B α : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] {S : Set A} {h : A → B} (hh : IsPartialMMVEmbedding S h) (v : α → A)
    (t : monadicMVLanguage.Term α) (ht : ∀ u ∈ termSubterms t, u.realize v ∈ S) :
    h (t.realize v) = t.realize (h ∘ v) := by
  induction t with
  | var x => rfl
  | @func k op ts ih =>
    have hself : (Term.func op ts).realize v ∈ S := ht _ (self_mem_termSubterms _)
    have harg (i : Fin k) : (ts i).realize v ∈ S :=
      ht _ (arg_subterms_subset op ts i (self_mem_termSubterms (ts i)))
    have hih (i : Fin k) : h ((ts i).realize v) = (ts i).realize (h ∘ v) :=
      ih i fun u hu ↦ ht u (arg_subterms_subset op ts i hu)
    cases op with
    | zero => exact hh.1.map_mvZero hself
    | neg => exact (hh.1.map_mvNeg (harg 0) hself).trans (congrArg mvNeg (hih 0))
    | mExists => exact (hh.2.1 _ (harg 0) hself).trans (congrArg mExists (hih 0))
    | mForall => exact (hh.2.2 _ (harg 0) hself).trans (congrArg mForall (hih 0))
    | add => exact (hh.1.map_mvAdd (harg 0) (harg 1) hself).trans (congrArg₂ mvAdd (hih 0) (hih 1))

/-- Finite list of all subterms occurring in the conclusion and premises of a quasi-identity `q`
over `monadicMVLanguage`. -/
def quasiIdentitySubterms (q : monadicMVLanguage.QuasiIdentity) :
    List (monadicMVLanguage.Term (Fin q.arity)) :=
  termSubterms q.lhs ++ termSubterms q.rhs ++
    q.premises.flatMap fun p ↦ termSubterms p.1 ++ termSubterms p.2
theorem quasiIdentitySubterms_def (q : monadicMVLanguage.QuasiIdentity) :
    quasiIdentitySubterms q = termSubterms q.lhs ++ termSubterms q.rhs ++
      q.premises.flatMap fun p ↦ termSubterms p.1 ++ termSubterms p.2 := by rfl

/-- Finite subset of `A` realized by all subterms of `q` under a valuation `v : Fin q.arity → A`. -/
def quasiIdentitySubtermSet {A : Type*} [MonadicMVAlgebra A]
    (q : monadicMVLanguage.QuasiIdentity) (v : Fin q.arity → A) : Set A :=
  (fun t ↦ t.realize v) '' {t | t ∈ quasiIdentitySubterms q}
theorem quasiIdentitySubtermSet_def {A : Type*} [MonadicMVAlgebra A]
    (q : monadicMVLanguage.QuasiIdentity) (v : Fin q.arity → A) :
    quasiIdentitySubtermSet q v =
      (fun t ↦ t.realize v) '' {t | t ∈ quasiIdentitySubterms q} := by rfl

/-- For every `q` and valuation `v`, `quasiIdentitySubtermSet q v` is finite. -/
theorem finite_quasiIdentitySubtermSet {A : Type*} [MonadicMVAlgebra A]
    (q : monadicMVLanguage.QuasiIdentity) (v : Fin q.arity → A) :
    (quasiIdentitySubtermSet q v).Finite := by
  rw [quasiIdentitySubtermSet_def]
  exact (List.finite_toSet (quasiIdentitySubterms q)).image (fun t ↦ t.realize v)

/-- If `h : A → B` is a strong partial monadic MV-embedding on `S ⊇ quasiIdentitySubtermSet q v`,
`q.Holds B`, and `v` satisfies the premises of `q` in `A`, then `v` satisfies the conclusion of `q`
in `A`. -/
theorem quasiIdentity_eq_of_isPartialMMVEmbedding {A B : Type*} [MonadicMVAlgebra A]
    [MonadicMVAlgebra B] {q : monadicMVLanguage.QuasiIdentity} {v : Fin q.arity → A}
    {S : Set A} {h : A → B} (hsub : quasiIdentitySubtermSet q v ⊆ S)
    (hh : IsPartialMMVEmbedding S h) (hqB : q.Holds B)
    (hv : ∀ p ∈ q.premises, p.1.realize v = p.2.realize v) :
    q.lhs.realize v = q.rhs.realize v := by
  have hsub_lhs (u) (hu : u ∈ termSubterms q.lhs) : u.realize v ∈ S :=
    hsub ⟨u, List.mem_append_left _ (List.mem_append_left _ hu), rfl⟩
  have hsub_rhs (u) (hu : u ∈ termSubterms q.rhs) : u.realize v ∈ S :=
    hsub ⟨u, List.mem_append_left _ (List.mem_append_right _ hu), rfl⟩
  have hprem' (p) (hp : p ∈ q.premises) : p.1.realize (h ∘ v) = p.2.realize (h ∘ v) := by
    have hp1 (u) (hu : u ∈ termSubterms p.1) : u.realize v ∈ S :=
      hsub ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_left _ hu⟩),
        rfl⟩
    have hp2 (u) (hu : u ∈ termSubterms p.2) : u.realize v ∈ S :=
      hsub ⟨u, List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_append_right _ hu⟩),
        rfl⟩
    rw [← realize_eq_of_isPartialMMVEmbedding hh v p.1 hp1,
      ← realize_eq_of_isPartialMMVEmbedding hh v p.2 hp2, hv p hp]
  have hconc' : q.lhs.realize (h ∘ v) = q.rhs.realize (h ∘ v) := hqB (h ∘ v) hprem'
  rw [← realize_eq_of_isPartialMMVEmbedding hh v q.lhs hsub_lhs,
    ← realize_eq_of_isPartialMMVEmbedding hh v q.rhs hsub_rhs] at hconc'
  exact hh.1.injOn (hsub_lhs _ (self_mem_termSubterms _))
    (hsub_rhs _ (self_mem_termSubterms _)) hconc'

/-- The variety `mmvVariety` of monadic MV-algebras is generated as a quasivariety by the finite
Łukasiewicz functional algebras `FiniteFunctionalMMV m n` (`⟨L_m^n, ∃_∨, ∀_∧⟩`) for `m ≥ 1` and
`n ≥ 1`. -/
theorem mmv_generated_by_finite_lukasiewicz.{u} :
    GeneratesQuasivariety.{u, 0, 0} mmvVariety
      (fun p : {p : ℕ × ℕ // 1 ≤ p.1 ∧ 1 ≤ p.2} ↦ FiniteFunctionalMMV p.1.1 p.1.2) := by
  rw [generatesQuasivariety_iff]
  refine ⟨fun _ ↦ mmvVariety_models_of_monadicMVAlgebra _, fun q hq B _ hB ↦ ?_⟩
  refine (generatesQuasivariety_iff.mp lFunctionalWithWitnesses_generates_quasivariety.{u}).2
    q (fun I v hv ↦ ?_) B hB
  obtain ⟨m, n, hm, hn, _, _, h, hh⟩ :=
    fep_lFunctionalWithWitnesses I.algebra I.hasWitnesses (finite_quasiIdentitySubtermSet q v)
  exact quasiIdentity_eq_of_isPartialMMVEmbedding Set.Subset.rfl hh (hq ⟨(m, n), hm, hn⟩) hv

/-- `mmvVariety` is generated as a quasivariety by the countable-domain finite-chain functional
algebras `FunctionalMMV ℕ (LukasiewiczChain m)` (`⟨L_m^ω, ∃_∨, ∀_∧⟩`) for `m ≥ 1`. -/
theorem mmv_generated_by_countable_lukasiewicz.{u} :
    GeneratesQuasivariety.{u, 0, 0} mmvVariety
      (fun m : {m : ℕ // 1 ≤ m} ↦ FunctionalMMV ℕ (LukasiewiczChain m.1)) := by
  refine mmv_generated_by_finite_lukasiewicz.{u}.of_injective_family
    (fun _ ↦ mmvVariety_models_of_monadicMVAlgebra _) fun p ↦ ?_
  have _ : Nonempty (Fin p.1.2) := ⟨⟨0, p.2.2⟩⟩
  let ι : Fin p.1.2 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  exact ⟨⟨p.1.1, p.2.1⟩, (FunctionalMMV.embedOfEmbeddingLukasiewicz p.1.1 ι).toLanguageHom,
    FunctionalMMV.embedOfEmbeddingLukasiewicz_injective p.1.1 ι⟩

/-- `mmvVariety` is generated as a quasivariety by the finite-domain standard functional algebras
`StandardFunctionalMMV (Fin k)` (`⟨[0, 1]_Ł^k, ∃_∨, ∀_∧⟩`) for `k ≥ 1`. -/
theorem mmv_generated_by_finite_standard.{u} :
    GeneratesQuasivariety.{u, 0, 0} mmvVariety
      (fun k : {k : ℕ // 1 ≤ k} ↦ StandardFunctionalMMV (Fin k.1)) := by
  refine mmv_generated_by_finite_lukasiewicz.{u}.of_injective_family
    (fun _ ↦ mmvVariety_models_of_monadicMVAlgebra _) fun p ↦ ?_
  exact ⟨⟨p.1.2, p.2.2⟩,
    (FunctionalMMV.embedToUnitIntervalHom (X := Fin p.1.2) p.2.1).toLanguageHom,
    FunctionalMMV.embedToUnitIntervalHom_injective p.2.1⟩

/-- `mmvVariety` is generated as a quasivariety by the single countable-domain standard functional
algebra `StandardFunctionalMMV ℕ` (`⟨[0, 1]_Ł^ω, ∃_∨, ∀_∧⟩`). -/
theorem mmv_generated_by_countable_standard.{u} :
    GeneratesQuasivariety.{u, 0, 0} mmvVariety (fun _ : PUnit ↦ StandardFunctionalMMV ℕ) := by
  refine mmv_generated_by_finite_standard.{u}.of_injective_family
    (fun _ ↦ mmvVariety_models_of_monadicMVAlgebra _) fun k ↦ ?_
  have _ : Nonempty (Fin k.1) := ⟨⟨0, k.2⟩⟩
  let ι : Fin k.1 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  exact ⟨PUnit.unit, (FunctionalMMV.embedOfEmbedding ι).toLanguageHom,
    FunctionalMMV.embedOfEmbedding_injective ι⟩

/-- For any infinite set `X : Type w`, the single standard functional algebra
`StandardFunctionalMMV X` (`⟨[0, 1]_Ł^X, ∃_∨, ∀_∧⟩`) generates `mmvVariety` as a quasivariety. -/
theorem mmv_generated_by_infinite_standard.{u, w} (X : Type w) [Infinite X] :
    GeneratesQuasivariety.{u, 0, w} mmvVariety (fun _ : PUnit ↦ StandardFunctionalMMV X) := by
  refine mmv_generated_by_countable_standard.{u}.of_injective_family
    (fun _ ↦ mmvVariety_models_of_monadicMVAlgebra _) fun _ ↦ ?_
  let ι : ℕ ↪ X := Infinite.natEmbedding X
  exact ⟨PUnit.unit, (FunctionalMMV.embedOfEmbedding ι).toLanguageHom,
    FunctionalMMV.embedOfEmbedding_injective ι⟩

/-- For any infinite set `X : Type w`, `StandardFunctionalMMV X` (`⟨[0, 1]_Ł^X, ∃_∨, ∀_∧⟩`)
generates `mmvVariety` as an equational variety. -/
theorem mmv_variety_generated_by_infinite_standard.{u, w} (X : Type w) [Infinite X] :
    GeneratesVariety.{u, 0, w} mmvVariety (fun _ : PUnit ↦ StandardFunctionalMMV X) :=
  (mmv_generated_by_infinite_standard.{u, w} X).generatesVariety

end Papers.arxiv_2408_04757
