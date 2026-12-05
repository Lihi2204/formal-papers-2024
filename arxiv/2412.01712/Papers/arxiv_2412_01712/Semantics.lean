module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Yaroslav Petrukhin,
   "Bisequent Calculi for Neutral Free Logic with Definite Descriptions", arXiv:2412.01712,
   https://arxiv.org/abs/2412.01712. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Papers.arxiv_2412_01712.Syntax
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Neutral Free Logic Semantics and Analysis of Lambert's Principle

This module formalizes the neutral structures (`S_nt`), weak and strong Kleene valuations
(`V^w`, `V^s`), entailment, and bisequent validity from Sections 2–3 (`main.tex:163-268`,
`main.tex:560-563`) of Indrzejczak and Petrukhin (`arXiv:2412.01712`), reusing the canonical
three-valued carrier `Cslib.Logic.Kleene.Value`.

## Main definitions

- `NeutralStructure`: neutral free-logic model `⟨D, I⟩` (Definition 2.3, `main.tex:163-180`).
- `DenotesDD`: partial denotation condition for non-nested definite descriptions
  (`main.tex:183-188`), interpreted modulo `I(=)` (`main.tex:596`).
- `eval`, `evalWeak`, `evalStrong`: valuations `V^w` and `V^s` (Definitions 2.4–2.5).
- `Entails`, `Satisfies`, `Valid`: consequence relation and bisequent validity
  (Definitions 2.6 and 3.1).

## Main results

- `NeutralStructure.pullback` and `eval_pullback`: invariance under surjective parameter
  pullbacks (used to prove soundness of all eigenvariable rules in the sound fragment).
- **Refutations of Lemma 1 (`main.tex:258-260`)**:
  - `not_valid_lambertImp`: `(L→)` is not valid in either `K₃` or `K₃^w`.
  - `not_valid_lambertConv_weak`: `(L←)` is not valid in `K₃^w`.
  - `not_valid_lambertConv_strong`: `(L←)` is not valid in `K₃` in general (for a matrix
    with a non-denoting free parameter).
- **Sharp positive counterpart**: `valid_lambertConv_strong_of_param_free` proves `(L←)` is
  valid in `K₃` whenever the description body `φ` has no free parameters.
- `nonvacuous_neutralStructure`: concrete non-degenerate neutral structure exhibiting
  existing, non-existing, properly denoting, and improperly denoting terms.
-/

public section

namespace Papers.arxiv_2412_01712

open Cslib.Logic.Kleene

private theorem ite_val_congr {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {a₁ a₂ b₁ b₂ : α} (hPQ : P ↔ Q) (ha : P → a₁ = a₂) (hb : ¬ P → b₁ = b₂) :
    (@ite α P dP a₁ b₁) = (@ite α Q dQ a₂ b₂) := by
  by_cases hP : P
  · have hQ : Q := hPQ.mp hP
    rw [ite_eq_left_of_eq_true _ _ (eq_true hP), ite_eq_left_of_eq_true _ _ (eq_true hQ)]
    exact ha hP
  · have hQ : ¬ Q := fun h ↦ hP (hPQ.mpr h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP), ite_eq_right_of_eq_false _ _ (eq_false hQ)]
    exact hb hP

private theorem dite_val_congr {α : Type*} {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    {a₁ : P → α} {a₂ : Q → α} {b₁ : ¬ P → α} {b₂ : ¬ Q → α}
    (hPQ : P ↔ Q) (ha : ∀ hP hQ, a₁ hP = a₂ hQ) (hb : ∀ hP hQ, b₁ hP = b₂ hQ) :
    (@dite α P dP a₁ b₁) = (@dite α Q dQ a₂ b₂) := by
  by_cases hP : P
  · have hQ : Q := hPQ.mp hP
    rw [dite_eq_left_of_eq_true (eq_true hP), dite_eq_left_of_eq_true (eq_true hQ)]
    exact ha hP hQ
  · have hQ : ¬ Q := fun h ↦ hP (hPQ.mpr h)
    rw [dite_eq_right_of_eq_false (eq_false hP), dite_eq_right_of_eq_false (eq_false hQ)]
    exact hb hP hQ

private theorem option_get_congr {α : Type*} {x y : Option α} (h : x = y)
    (hx : x.isSome) (hy : y.isSome) : x.get hx = y.get hy := by
  subst h; rfl

/-- Weak Kleene conjunction (`main.tex:210-214`): returns `unknown` whenever either operand
is `unknown`, and agrees with strong conjunction `⊓` otherwise. -/
@[expose]
def weakAnd (a b : Value) : Value :=
  match a, b with
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | x, y => x ⊓ y

@[simp] theorem weakAnd_unknown_left (b : Value) : weakAnd .unknown b = .unknown := rfl
@[simp] theorem weakAnd_unknown_right (a : Value) : weakAnd a .unknown = .unknown := by
  cases a <;> rfl
@[simp] theorem weakAnd_true_true : weakAnd .true .true = .true := rfl
@[simp] theorem weakAnd_true_false : weakAnd .true .false = .false := rfl
@[simp] theorem weakAnd_false_true : weakAnd .false .true = .false := rfl
@[simp] theorem weakAnd_false_false : weakAnd .false .false = .false := rfl

/-- Weak Kleene implication (`main.tex:215-219`): returns `unknown` whenever either operand
is `unknown`, and agrees with strong implication `xᶜ ⊔ y` otherwise. -/
@[expose]
def weakImp (a b : Value) : Value :=
  match a, b with
  | .unknown, _ => .unknown
  | _, .unknown => .unknown
  | x, y => xᶜ ⊔ y

@[simp] theorem weakImp_unknown_left (b : Value) : weakImp .unknown b = .unknown := rfl
@[simp] theorem weakImp_unknown_right (a : Value) : weakImp a .unknown = .unknown := by
  cases a <;> rfl
@[simp] theorem weakImp_true_true : weakImp .true .true = .true := rfl
@[simp] theorem weakImp_true_false : weakImp .true .false = .false := rfl
@[simp] theorem weakImp_false_true : weakImp .false .true = .true := rfl
@[simp] theorem weakImp_false_false : weakImp .false .false = .true := rfl

/-- Conjunction truth function selected by `KleeneVariant` (Definitions 2.4 and 2.5). -/
@[expose]
def kleeneAnd : KleeneVariant → Value → Value → Value
  | .strong, a, b => a ⊓ b
  | .weak, a, b => weakAnd a b

@[simp] theorem kleeneAnd_strong (a b : Value) : kleeneAnd .strong a b = a ⊓ b := rfl
@[simp] theorem kleeneAnd_weak (a b : Value) : kleeneAnd .weak a b = weakAnd a b := rfl

/-- Implication truth function selected by `KleeneVariant` (Definitions 2.4 and 2.5). -/
@[expose]
def kleeneImp : KleeneVariant → Value → Value → Value
  | .strong, a, b => aᶜ ⊔ b
  | .weak, a, b => weakImp a b

@[simp] theorem kleeneImp_strong (a b : Value) : kleeneImp .strong a b = aᶜ ⊔ b := rfl
@[simp] theorem kleeneImp_weak (a b : Value) : kleeneImp .weak a b = weakImp a b := rfl

/-- Universal quantifier truth function over an inner domain `S : Set ℕ`
(`main.tex:220-224`): `true` if every `t ∈ S` evaluates to `true`, `false` if some `t ∈ S`
evaluates to `false`, and `unknown` otherwise. -/
@[expose]
noncomputable def evalAll (P : ℕ → Value) (S : Set ℕ) : Value := by
  classical
  exact if ∀ t ∈ S, P t = .true then .true
        else if ∃ t ∈ S, P t = .false then .false
        else .unknown

/-- A neutral structure `S_nt = ⟨D, I⟩` (`main.tex:163-180`), where `D = ℕ` is the
denumerable set of parameters, `existsSet = I(E) ⊆ D`, `eqRel = I(=)` is an equivalence
relation on `existsSet`, and every predicate `pred k p = I(P^k) ⊆ existsSet^k` is congruent
with respect to `eqRel`. -/
@[ext]
structure NeutralStructure : Type where
  /-- Extension `I(E) ⊆ D` of the existence predicate. -/
  existsSet : Set ℕ
  /-- Extension `I(=) = Ref ∪ Id` of identity. -/
  eqRel : ℕ → ℕ → Prop
  /-- Left projection of `I(=) ⊆ I(E) × I(E)`. -/
  eqRel_left : ∀ {a b : ℕ}, eqRel a b → a ∈ existsSet
  /-- Right projection of `I(=) ⊆ I(E) × I(E)`. -/
  eqRel_right : ∀ {a b : ℕ}, eqRel a b → b ∈ existsSet
  /-- Reflexivity on existing objects (`Ref ⊆ I(=)`). -/
  eqRel_refl : ∀ {a : ℕ}, a ∈ existsSet → eqRel a a
  /-- Symmetry of `I(=)`. -/
  eqRel_symm : ∀ {a b : ℕ}, eqRel a b → eqRel b a
  /-- Transitivity of `I(=)`. -/
  eqRel_trans : ∀ {a b c : ℕ}, eqRel a b → eqRel b c → eqRel a c
  /-- Interpretation `I(P^k)` of each `k`-ary predicate symbol indexed by `p : ℕ`. -/
  pred : ∀ (k : ℕ), ℕ → (Fin k → ℕ) → Prop
  /-- Domain restriction `I(P^k) ⊆ I(E)^k`. -/
  pred_mem : ∀ {k p : ℕ} {ts : Fin k → ℕ}, pred k p ts → ∀ i, ts i ∈ existsSet
  /-- Congruence of `I(P^k)` with respect to `I(=)` (`main.tex:177-178`). -/
  pred_congr : ∀ {k p : ℕ} {ts us : Fin k → ℕ},
    (∀ i, eqRel (ts i) (us i)) → pred k p ts → pred k p us

/-- Evaluate a `BaseTerm n` to a parameter in `ℕ` under an environment `env : Fin n → ℕ`. -/
@[expose]
def evalBaseTerm {n : ℕ} (env : Fin n → ℕ) : BaseTerm n → ℕ
  | .param a => a
  | .bvar i => env i

@[simp] theorem evalBaseTerm_param {n : ℕ} (env : Fin n → ℕ) (a : ℕ) :
    evalBaseTerm env (.param a) = a := rfl
@[simp] theorem evalBaseTerm_bvar {n : ℕ} (env : Fin n → ℕ) (i : Fin n) :
    evalBaseTerm env (.bvar i) = env i := rfl

/-- Evaluate a description-free formula `BaseFormula n` in a neutral structure `M` under
`env : Fin n → ℕ` (`main.tex:192-243`). -/
@[expose]
noncomputable def evalBaseAux (v : KleeneVariant) (M : NeutralStructure) :
    {n : ℕ} → (Fin n → ℕ) → BaseFormula n → Value
  | _, env, .pred k p ts => by
      classical
      exact if ∀ i, evalBaseTerm env (ts i) ∈ M.existsSet then
              if M.pred k p (fun i ↦ evalBaseTerm env (ts i)) then .true else .false
            else .unknown
  | _, env, .existsE t => by
      classical
      exact if evalBaseTerm env t ∈ M.existsSet then .true else .false
  | _, env, .eq t₁ t₂ => by
      classical
      exact if evalBaseTerm env t₁ ∈ M.existsSet ∧ evalBaseTerm env t₂ ∈ M.existsSet then
              if M.eqRel (evalBaseTerm env t₁) (evalBaseTerm env t₂) then .true else .false
            else .unknown
  | _, env, .neg φ => (evalBaseAux v M env φ)ᶜ
  | _, env, .and φ ψ => kleeneAnd v (evalBaseAux v M env φ) (evalBaseAux v M env ψ)
  | _, env, .imp φ ψ => kleeneImp v (evalBaseAux v M env φ) (evalBaseAux v M env ψ)
  | _, env, .all φ => evalAll (fun t ↦ evalBaseAux v M (Fin.cases t env) φ) M.existsSet

/-- Evaluation equation for `evalBaseAux` on predicates. -/
theorem evalBaseAux_pred (v : KleeneVariant) (M : NeutralStructure) {n k p : ℕ}
    (env : Fin n → ℕ) (ts : Fin k → BaseTerm n) :
    evalBaseAux v M env (.pred k p ts) =
      @ite _ (∀ i, evalBaseTerm env (ts i) ∈ M.existsSet) (Classical.propDecidable _)
        (@ite _ (M.pred k p (fun i ↦ evalBaseTerm env (ts i))) (Classical.propDecidable _)
          .true .false) .unknown := by
  classical
  simp only [evalBaseAux]
  split_ifs <;> rfl

/-- Evaluation equation for `evalBaseAux` on existence atoms. -/
theorem evalBaseAux_existsE (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t : BaseTerm n) :
    evalBaseAux v M env (.existsE t) =
      @ite _ (evalBaseTerm env t ∈ M.existsSet) (Classical.propDecidable _) .true .false := rfl

/-- Evaluation equation for `evalBaseAux` on equality atoms. -/
theorem evalBaseAux_eq (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t₁ t₂ : BaseTerm n) :
    evalBaseAux v M env (.eq t₁ t₂) =
      @ite _ (evalBaseTerm env t₁ ∈ M.existsSet ∧ evalBaseTerm env t₂ ∈ M.existsSet)
        (Classical.propDecidable _)
        (@ite _ (M.eqRel (evalBaseTerm env t₁) (evalBaseTerm env t₂)) (Classical.propDecidable _)
          .true .false) .unknown := by
  classical
  simp only [evalBaseAux]
  split_ifs <;> rfl

@[simp] theorem evalBaseAux_neg (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : BaseFormula n) :
    evalBaseAux v M env (.neg φ) = (evalBaseAux v M env φ)ᶜ := rfl
@[simp] theorem evalBaseAux_and (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ ψ : BaseFormula n) :
    evalBaseAux v M env (.and φ ψ) =
      kleeneAnd v (evalBaseAux v M env φ) (evalBaseAux v M env ψ) := rfl
@[simp] theorem evalBaseAux_imp (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ ψ : BaseFormula n) :
    evalBaseAux v M env (.imp φ ψ) =
      kleeneImp v (evalBaseAux v M env φ) (evalBaseAux v M env ψ) := rfl
@[simp] theorem evalBaseAux_all (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : BaseFormula (n + 1)) :
    evalBaseAux v M env (.all φ) =
      evalAll (fun t ↦ evalBaseAux v M (Fin.cases t env) φ) M.existsSet := rfl

/-- Evaluate a closed description-free formula `BaseFormula 0`. -/
@[expose]
noncomputable def evalBase (v : KleeneVariant) (M : NeutralStructure) (φ : BaseFormula 0) : Value :=
  evalBaseAux v M Fin.elim0 φ

/-- Characterization of `evalBase` via `evalBaseAux`. -/
theorem evalBase_eq (v : KleeneVariant) (M : NeutralStructure) (φ : BaseFormula 0) :
    evalBase v M φ = evalBaseAux v M Fin.elim0 φ := rfl

/-- Partial denotation relation for a definite description `ιx φ` (`main.tex:183-188`):
`a` is a denotation of `ιx φ` iff `a ∈ I(E)`, `V(φ[x/a]) = 1`, and for every `b ∈ I(E)`
not `I(=)`-equivalent to `a`, `V(φ[x/b]) = 0`. -/
@[expose]
def DenotesDD (v : KleeneVariant) (M : NeutralStructure) (φ : BaseFormula 1) (a : ℕ) : Prop :=
  a ∈ M.existsSet ∧
  evalBase v M (φ.openParam a) = .true ∧
  ∀ b ∈ M.existsSet, ¬ M.eqRel a b → evalBase v M (φ.openParam b) = .false

/-- Partial evaluation of a term `Term n` in `M`: returns `some a` (with `a ∈ M.existsSet`)
if the term denotes an existing object, and `none` if it is non-denoting. -/
@[expose]
noncomputable def evalTerm (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) : Term n → Option ℕ
  | .param a => by
      classical
      exact if a ∈ M.existsSet then some a else none
  | .bvar i => by
      classical
      exact if env i ∈ M.existsSet then some (env i) else none
  | .iota φ => by
      classical
      exact if h : ∃ a, DenotesDD v M φ a then some h.choose else none

/-- Evaluation equation for `evalTerm` on parameters. -/
theorem evalTerm_param (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (a : ℕ) :
    evalTerm v M env (.param a) =
      @ite _ (a ∈ M.existsSet) (Classical.propDecidable _) (some a) none := rfl

/-- Evaluation equation for `evalTerm` on bound variables. -/
theorem evalTerm_bvar (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (i : Fin n) :
    evalTerm v M env (.bvar i) =
      @ite _ (env i ∈ M.existsSet) (Classical.propDecidable _) (some (env i)) none := rfl

/-- Evaluation equation for `evalTerm` on definite descriptions. -/
theorem evalTerm_iota (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : BaseFormula 1) :
    evalTerm v M env (.iota φ) =
      @dite _ (∃ a, DenotesDD v M φ a) (Classical.propDecidable _)
        (fun h ↦ some h.choose) (fun _ ↦ none) := rfl

/-- Evaluate a formula `Formula n` of `L_ι^=` in `M` under `env : Fin n → ℕ`
(Definitions 2.4 and 2.5, `main.tex:192-243`). -/
@[expose]
noncomputable def evalAux (v : KleeneVariant) (M : NeutralStructure) :
    {n : ℕ} → (Fin n → ℕ) → Formula n → Value
  | _, env, .pred k p ts => by
      classical
      exact if h : ∀ i, (evalTerm v M env (ts i)).isSome then
              if M.pred k p (fun i ↦ (evalTerm v M env (ts i)).get (h i)) then .true else .false
            else .unknown
  | _, env, .existsE t =>
      if (evalTerm v M env t).isSome then .true else .false
  | _, env, .eq t₁ t₂ => by
      classical
      exact match evalTerm v M env t₁, evalTerm v M env t₂ with
            | some a, some b => if M.eqRel a b then .true else .false
            | _, _ => .unknown
  | _, env, .neg φ => (evalAux v M env φ)ᶜ
  | _, env, .and φ ψ => kleeneAnd v (evalAux v M env φ) (evalAux v M env ψ)
  | _, env, .imp φ ψ => kleeneImp v (evalAux v M env φ) (evalAux v M env ψ)
  | _, env, .all φ => evalAll (fun t ↦ evalAux v M (Fin.cases t env) φ) M.existsSet

/-- Evaluation equation for `evalAux` on predicates. -/
theorem evalAux_pred (v : KleeneVariant) (M : NeutralStructure) {n k p : ℕ}
    (env : Fin n → ℕ) (ts : Fin k → Term n) :
    evalAux v M env (.pred k p ts) =
      @dite _ (∀ i, (evalTerm v M env (ts i)).isSome) (Classical.propDecidable _)
        (fun h ↦ @ite _ (M.pred k p (fun i ↦ (evalTerm v M env (ts i)).get (h i)))
          (Classical.propDecidable _) .true .false)
        (fun _ ↦ .unknown) := by
  classical
  simp only [evalAux]
  split_ifs <;> rfl

/-- Evaluation equation for `evalAux` on existence atoms. -/
theorem evalAux_existsE (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t : Term n) :
    evalAux v M env (.existsE t) =
      if (evalTerm v M env t).isSome then .true else .false := rfl

/-- Evaluation equation for `evalAux` on equality atoms. -/
theorem evalAux_eq (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t₁ t₂ : Term n) :
    evalAux v M env (.eq t₁ t₂) =
      match evalTerm v M env t₁, evalTerm v M env t₂ with
      | some a, some b => @ite _ (M.eqRel a b) (Classical.propDecidable _) .true .false
      | _, _ => .unknown := rfl

@[simp] theorem evalAux_neg (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : Formula n) :
    evalAux v M env (.neg φ) = (evalAux v M env φ)ᶜ := rfl
@[simp] theorem evalAux_and (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ ψ : Formula n) :
    evalAux v M env (.and φ ψ) = kleeneAnd v (evalAux v M env φ) (evalAux v M env ψ) := rfl
@[simp] theorem evalAux_imp (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ ψ : Formula n) :
    evalAux v M env (.imp φ ψ) = kleeneImp v (evalAux v M env φ) (evalAux v M env ψ) := rfl
@[simp] theorem evalAux_all (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : Formula (n + 1)) :
    evalAux v M env (.all φ) =
      evalAll (fun t ↦ evalAux v M (Fin.cases t env) φ) M.existsSet := rfl

/-- Valuation `V^i(φ)` of a sentence `φ` in a neutral structure `M` (`i ∈ {strong, weak}`). -/
@[expose]
noncomputable def eval (v : KleeneVariant) (M : NeutralStructure) (φ : Sentence) : Value :=
  evalAux v M Fin.elim0 φ

/-- Characterization of `eval` via `evalAux`. -/
theorem eval_eq (v : KleeneVariant) (M : NeutralStructure) (φ : Sentence) :
    eval v M φ = evalAux v M Fin.elim0 φ := rfl

/-- Weak Kleene valuation `V^w` (Definition 2.4, `main.tex:192-226`). -/
noncomputable abbrev evalWeak (M : NeutralStructure) (φ : Sentence) : Value :=
  eval .weak M φ

/-- Strong Kleene valuation `V^s` (Definition 2.5, `main.tex:228-243`). -/
noncomputable abbrev evalStrong (M : NeutralStructure) (φ : Sentence) : Value :=
  eval .strong M φ

/-- Semantic entailment `Γ ⊨ φ` with designated value set `D = {1}`
(Definition 2.6, `main.tex:247-253`). -/
@[expose]
def Entails (v : KleeneVariant) (Γ : Set Sentence) (φ : Sentence) : Prop :=
  ∀ M : NeutralStructure, (∀ γ ∈ Γ, eval v M γ = .true) → eval v M φ = .true

/-- Semantic validity of a single sentence (`∅ ⊨ φ`). -/
@[expose]
def ValidSentence (v : KleeneVariant) (φ : Sentence) : Prop :=
  ∀ M : NeutralStructure, eval v M φ = .true

/-- Satisfaction of a bisequent `Γ ⇒ Δ | Π ⇒ Σ` by a neutral structure `M`
(Definition 3.1, `main.tex:560-563`). -/
@[expose]
def Satisfies (v : KleeneVariant) (M : NeutralStructure) (B : Bisequent) : Prop :=
  (∃ γ ∈ B.gamma, eval v M γ ≠ .true) ∨
  (∃ δ ∈ B.delta, eval v M δ = .true) ∨
  (∃ π ∈ B.pi, eval v M π = .false) ∨
  (∃ σ ∈ B.sigma, eval v M σ ≠ .false)

/-- Semantic characterization of bisequent satisfaction. -/
theorem satisfies_iff (v : KleeneVariant) (M : NeutralStructure) (B : Bisequent) :
    Satisfies v M B ↔
      (∃ γ ∈ B.gamma, eval v M γ ≠ .true) ∨
      (∃ δ ∈ B.delta, eval v M δ = .true) ∨
      (∃ π ∈ B.pi, eval v M π = .false) ∨
      (∃ σ ∈ B.sigma, eval v M σ ≠ .false) := Iff.rfl

/-- Semantic validity of a bisequent (`⊨ B`, Definition 3.1, `main.tex:560-563`). -/
@[expose]
def Valid (v : KleeneVariant) (B : Bisequent) : Prop :=
  ∀ M : NeutralStructure, Satisfies v M B

/-! ### Semantic API, congruence, and surjective pullback invariance -/

/-- Characterization of `evalAll P S = .true`. -/
theorem evalAll_eq_true_iff {P : ℕ → Value} {S : Set ℕ} :
    evalAll P S = .true ↔ ∀ t ∈ S, P t = .true := by
  classical
  unfold evalAll
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · simp [h1]
  · simp [h1]

/-- Characterization of `evalAll P S = .false`. -/
theorem evalAll_eq_false_iff {P : ℕ → Value} {S : Set ℕ} :
    evalAll P S = .false ↔ ∃ t ∈ S, P t = .false := by
  classical
  unfold evalAll
  split_ifs with h1 h2
  · constructor
    · intro h; cases h
    · rintro ⟨t, ht, hpt⟩; rw [h1 t ht] at hpt; cases hpt
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · simp [h2]

/-- If `evalTerm` returns `some a`, then `a ∈ M.existsSet`. -/
theorem evalTerm_mem_existsSet {v : KleeneVariant} {M : NeutralStructure} {n : ℕ}
    {env : Fin n → ℕ} {t : Term n} {a : ℕ} (h : evalTerm v M env t = some a) :
    a ∈ M.existsSet := by
  classical
  cases t with
  | param b =>
      simp only [evalTerm] at h
      split_ifs at h with hb
      · cases h; exact hb
  | bvar i =>
      simp only [evalTerm] at h
      split_ifs at h with hi
      · cases h; exact hi
  | iota φ =>
      simp only [evalTerm] at h
      split_ifs at h with hex
      · cases h; exact hex.choose_spec.1

private theorem evalBaseTerm_bind {a b : ℕ} (e : Fin b → ℕ) (σ : Fin a → BaseTerm b)
    (t : BaseTerm a) :
    evalBaseTerm e (t.bind σ) = evalBaseTerm (fun i ↦ evalBaseTerm e (σ i)) t := by
  cases t <;> rfl

/-- `evalBaseAux` commutes with `BaseFormula.bind`. -/
theorem evalBaseAux_bind (v : KleeneVariant) (M : NeutralStructure) {n m : ℕ}
    (env : Fin m → ℕ) (ρ : Fin n → BaseTerm m) (φ : BaseFormula n) :
    evalBaseAux v M env (φ.bind ρ) =
      evalBaseAux v M (fun i ↦ evalBaseTerm env (ρ i)) φ := by
  induction φ generalizing m with
  | pred k p ts =>
      simp only [BaseFormula.bind_pred, evalBaseAux]
      have hts : ∀ i, evalBaseTerm env ((ts i).bind ρ) =
          evalBaseTerm (fun j ↦ evalBaseTerm env (ρ j)) (ts i) :=
        fun i ↦ evalBaseTerm_bind env ρ (ts i)
      refine ite_val_congr (forall_congr' (fun i ↦ by rw [hts i])) (fun _ ↦ ?_) (fun _ ↦ rfl)
      have hfun : (fun i ↦ evalBaseTerm env ((ts i).bind ρ)) =
          fun i ↦ evalBaseTerm (fun j ↦ evalBaseTerm env (ρ j)) (ts i) := funext hts
      exact ite_val_congr (by rw [hfun]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [BaseFormula.bind_existsE, evalBaseAux]
      exact ite_val_congr (by rw [evalBaseTerm_bind]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | eq t₁ t₂ =>
      simp only [BaseFormula.bind_eq, evalBaseAux]
      refine ite_val_congr (by rw [evalBaseTerm_bind, evalBaseTerm_bind])
        (fun _ ↦ ite_val_congr (by rw [evalBaseTerm_bind, evalBaseTerm_bind])
          (fun _ ↦ rfl) (fun _ ↦ rfl))
        (fun _ ↦ rfl)
  | neg φ ih =>
      simp only [BaseFormula.bind_neg, evalBaseAux, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_and, evalBaseAux, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [BaseFormula.bind_imp, evalBaseAux, ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.bind_all, evalBaseAux]
      congr 1; funext t
      rw [ih]
      congr 1; funext i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [BaseTerm.liftEnv_succ, Fin.cases_succ]
      cases ρ j <;> rfl

/-- `evalBase v M (φ.openParam a)` agrees with `evalBaseAux v M (fun _ ↦ a) φ`. -/
theorem evalBase_openParam (v : KleeneVariant) (M : NeutralStructure) (φ : BaseFormula 1)
    (a : ℕ) :
    evalBase v M (φ.openParam a) = evalBaseAux v M (fun _ ↦ a) φ :=
  evalBaseAux_bind v M Fin.elim0 (fun _ ↦ .param a) φ

/-- Any two denotations of `ιx φ` are `M.eqRel`-equivalent. -/
theorem denotesDD_eqRel {v : KleeneVariant} {M : NeutralStructure} {φ : BaseFormula 1}
    {a b : ℕ} (ha : DenotesDD v M φ a) (hb : DenotesDD v M φ b) : M.eqRel a b := by
  by_contra hne
  have hf := ha.2.2 b hb.1 hne
  rw [hb.2.1] at hf
  cases hf

private theorem evalBaseTerm_congr_eqRel (M : NeutralStructure) {m : ℕ} {e₁ e₂ : Fin m → ℕ}
    (h : ∀ i, e₁ i = e₂ i ∨ M.eqRel (e₁ i) (e₂ i)) (t : BaseTerm m) :
    evalBaseTerm e₁ t = evalBaseTerm e₂ t ∨ M.eqRel (evalBaseTerm e₁ t) (evalBaseTerm e₂ t) := by
  cases t with
  | param _ => exact Or.inl rfl
  | bvar i => exact h i

private theorem existsSet_iff_of_eq_or_eqRel (M : NeutralStructure) {a b : ℕ}
    (h : a = b ∨ M.eqRel a b) : a ∈ M.existsSet ↔ b ∈ M.existsSet := by
  rcases h with rfl | hab
  · exact Iff.rfl
  · exact ⟨fun _ ↦ M.eqRel_right hab, fun _ ↦ M.eqRel_left hab⟩

private theorem eqRel_of_eq_or_eqRel (M : NeutralStructure) {a b : ℕ}
    (h : a = b ∨ M.eqRel a b) (ha : a ∈ M.existsSet) : M.eqRel a b := by
  rcases h with rfl | hab
  · exact M.eqRel_refl ha
  · exact hab

/-- Evaluating `BaseFormula n` under `M.eqRel`-equivalent environments yields the same value. -/
theorem evalBaseAux_congr_eqRel (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    {env₁ env₂ : Fin n → ℕ}
    (heq : ∀ i, env₁ i = env₂ i ∨ M.eqRel (env₁ i) (env₂ i)) (φ : BaseFormula n) :
    evalBaseAux v M env₁ φ = evalBaseAux v M env₂ φ := by
  induction φ with
  | pred k p ts =>
      simp only [evalBaseAux]
      have hall : (∀ i, evalBaseTerm env₁ (ts i) ∈ M.existsSet) ↔
          (∀ i, evalBaseTerm env₂ (ts i) ∈ M.existsSet) :=
        forall_congr' (fun i ↦
          existsSet_iff_of_eq_or_eqRel M (evalBaseTerm_congr_eqRel M heq (ts i)))
      refine ite_val_congr hall (fun h₁ ↦ ?_) (fun _ ↦ rfl)
      have hpred : M.pred k p (fun i ↦ evalBaseTerm env₁ (ts i)) ↔
          M.pred k p (fun i ↦ evalBaseTerm env₂ (ts i)) :=
        ⟨M.pred_congr (fun i ↦ eqRel_of_eq_or_eqRel M (evalBaseTerm_congr_eqRel M heq (ts i))
            (h₁ i)),
         M.pred_congr (fun i ↦ M.eqRel_symm (eqRel_of_eq_or_eqRel M
            (evalBaseTerm_congr_eqRel M heq (ts i)) (h₁ i)))⟩
      exact ite_val_congr hpred (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [evalBaseAux]
      exact ite_val_congr (existsSet_iff_of_eq_or_eqRel M (evalBaseTerm_congr_eqRel M heq t))
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  | eq t₁ t₂ =>
      simp only [evalBaseAux]
      have h1 := evalBaseTerm_congr_eqRel M heq t₁
      have h2 := evalBaseTerm_congr_eqRel M heq t₂
      refine ite_val_congr
        (and_congr (existsSet_iff_of_eq_or_eqRel M h1) (existsSet_iff_of_eq_or_eqRel M h2))
        (fun hex₁ ↦ ?_) (fun _ ↦ rfl)
      have hr1 := eqRel_of_eq_or_eqRel M h1 hex₁.1
      have hr2 := eqRel_of_eq_or_eqRel M h2 hex₁.2
      have hiff : M.eqRel (evalBaseTerm env₁ t₁) (evalBaseTerm env₁ t₂) ↔
          M.eqRel (evalBaseTerm env₂ t₁) (evalBaseTerm env₂ t₂) :=
        ⟨fun h ↦ M.eqRel_trans (M.eqRel_symm hr1) (M.eqRel_trans h hr2),
         fun h ↦ M.eqRel_trans hr1 (M.eqRel_trans h (M.eqRel_symm hr2))⟩
      exact ite_val_congr hiff (fun _ ↦ rfl) (fun _ ↦ rfl)
  | neg φ ih => simp only [evalBaseAux, ih heq]
  | and φ ψ ih₁ ih₂ => simp only [evalBaseAux, ih₁ heq, ih₂ heq]
  | imp φ ψ ih₁ ih₂ => simp only [evalBaseAux, ih₁ heq, ih₂ heq]
  | all φ ih =>
      simp only [evalBaseAux]
      congr 1; funext t
      exact ih (fun i ↦ Fin.cases (Or.inl rfl) heq i)

/-- `DenotesDD` is invariant under `M.eqRel`-equivalence. -/
theorem denotesDD_congr {v : KleeneVariant} {M : NeutralStructure} {φ : BaseFormula 1}
    {a b : ℕ} (ha : DenotesDD v M φ a) (hab : M.eqRel a b) : DenotesDD v M φ b := by
  refine ⟨M.eqRel_right hab, ?_, ?_⟩
  · rw [evalBase_openParam, ← evalBaseAux_congr_eqRel v M (fun _ ↦ Or.inr hab)]
    rw [← evalBase_openParam]; exact ha.2.1
  · intro c hc hbc
    exact ha.2.2 c hc (fun hac ↦ hbc (M.eqRel_trans (M.eqRel_symm hab) hac))

private theorem evalTerm_toTerm_isSome (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t : BaseTerm n) :
    (evalTerm v M env t.toTerm).isSome ↔ evalBaseTerm env t ∈ M.existsSet := by
  classical
  cases t <;> simp [evalTerm, evalBaseTerm]

private theorem evalTerm_toTerm_get (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (t : BaseTerm n) (h : (evalTerm v M env t.toTerm).isSome) :
    (evalTerm v M env t.toTerm).get h = evalBaseTerm env t := by
  classical
  cases t with
  | param a =>
      have ha : a ∈ M.existsSet := (evalTerm_toTerm_isSome v M env (.param a)).mp h
      simp [evalTerm, evalBaseTerm, ha]
  | bvar i =>
      have hi : env i ∈ M.existsSet := (evalTerm_toTerm_isSome v M env (.bvar i)).mp h
      simp [evalTerm, evalBaseTerm, hi]

/-- `evalAux` agrees with `evalBaseAux` on embedded description-free formulas. -/
theorem evalAux_toFormula (v : KleeneVariant) (M : NeutralStructure) {n : ℕ}
    (env : Fin n → ℕ) (φ : BaseFormula n) :
    evalAux v M env φ.toFormula = evalBaseAux v M env φ := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.toFormula_pred, evalAux, evalBaseAux]
      have hall : (∀ i, (evalTerm v M env (ts i).toTerm).isSome) ↔
          (∀ i, evalBaseTerm env (ts i) ∈ M.existsSet) :=
        forall_congr' (fun i ↦ evalTerm_toTerm_isSome v M env (ts i))
      refine dite_val_congr hall (fun h₁ _ ↦ ?_) (fun _ _ ↦ rfl)
      have hfun : (fun i ↦ (evalTerm v M env (ts i).toTerm).get (h₁ i)) =
          (fun i ↦ evalBaseTerm env (ts i)) :=
        funext (fun i ↦ evalTerm_toTerm_get v M env (ts i) (h₁ i))
      exact ite_val_congr (by rw [hfun]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [BaseFormula.toFormula_existsE, evalAux, evalBaseAux]
      exact ite_val_congr (evalTerm_toTerm_isSome v M env t) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | eq t₁ t₂ =>
      simp only [BaseFormula.toFormula_eq, evalAux, evalBaseAux]
      cases h1 : evalTerm v M env t₁.toTerm with
      | none =>
          have hm1 : evalBaseTerm env t₁ ∉ M.existsSet := by
            intro hm
            have hs := (evalTerm_toTerm_isSome v M env t₁).mpr hm
            rw [h1] at hs; simp at hs
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hm1 h.1))]
      | some a =>
          have hm1 : evalBaseTerm env t₁ ∈ M.existsSet :=
            (evalTerm_toTerm_isSome v M env t₁).mp (by simp [h1])
          have hv1 : a = evalBaseTerm env t₁ := by
            have := evalTerm_toTerm_get v M env t₁ (by simp [h1]); simpa [h1] using this
          cases h2 : evalTerm v M env t₂.toTerm with
          | none =>
              have hm2 : evalBaseTerm env t₂ ∉ M.existsSet := by
                intro hm
                have hs := (evalTerm_toTerm_isSome v M env t₂).mpr hm
                rw [h2] at hs; simp at hs
              rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hm2 h.2))]
          | some b =>
              have hm2 : evalBaseTerm env t₂ ∈ M.existsSet :=
                (evalTerm_toTerm_isSome v M env t₂).mp (by simp [h2])
              have hv2 : b = evalBaseTerm env t₂ := by
                have := evalTerm_toTerm_get v M env t₂ (by simp [h2]); simpa [h2] using this
              subst hv1; subst hv2
              rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hm1, hm2⟩)]
  | neg φ ih => simp only [BaseFormula.toFormula_neg, evalAux, evalBaseAux, ih]
  | and φ ψ ih₁ ih₂ => simp only [BaseFormula.toFormula_and, evalAux, evalBaseAux, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [BaseFormula.toFormula_imp, evalAux, evalBaseAux, ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.toFormula_all, evalAux, evalBaseAux]
      congr 1; funext t; exact ih (Fin.cases t env)

/-- `eval` agrees with `evalBase` on embedded description-free sentences. -/
theorem eval_toFormula (v : KleeneVariant) (M : NeutralStructure) (φ : BaseFormula 0) :
    eval v M φ.toFormula = evalBase v M φ :=
  evalAux_toFormula v M Fin.elim0 φ

private theorem evalTerm_bind_gen (v : KleeneVariant) (M : NeutralStructure) {k l : ℕ}
    (e₁ : Fin l → ℕ) (σ : Fin k → Term l) (e₂ : Fin k → ℕ)
    (hσ : ∀ i, evalTerm v M e₁ (σ i) = evalTerm v M e₂ (.bvar i)) (t : Term k) :
    evalTerm v M e₁ (t.bind σ) = evalTerm v M e₂ t := by
  cases t with
  | param _ => rfl
  | bvar i => exact hσ i
  | iota _ => rfl

private theorem evalAux_bind_gen (v : KleeneVariant) (M : NeutralStructure) {k l : ℕ}
    (e₁ : Fin l → ℕ) (σ : Fin k → Term l) (e₂ : Fin k → ℕ)
    (hσ : ∀ i, evalTerm v M e₁ (σ i) = evalTerm v M e₂ (.bvar i)) (ψ : Formula k) :
    evalAux v M e₁ (ψ.bind σ) = evalAux v M e₂ ψ := by
  induction ψ generalizing l with
  | pred ar p ts =>
      simp only [Formula.bind_pred, evalAux]
      have hts : ∀ i, evalTerm v M e₁ ((ts i).bind σ) = evalTerm v M e₂ (ts i) :=
        fun i ↦ evalTerm_bind_gen v M e₁ σ e₂ hσ (ts i)
      refine dite_val_congr (forall_congr' (fun i ↦ by rw [hts i]))
        (fun h₁ h₂ ↦ ?_) (fun _ _ ↦ rfl)
      have hfun : (fun i ↦ (evalTerm v M e₁ ((ts i).bind σ)).get (h₁ i)) =
          fun i ↦ (evalTerm v M e₂ (ts i)).get (h₂ i) :=
        funext (fun i ↦ option_get_congr (hts i) (h₁ i) (h₂ i))
      exact ite_val_congr (by rw [hfun]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [Formula.bind_existsE, evalAux, evalTerm_bind_gen v M e₁ σ e₂ hσ]
  | eq t₁ t₂ =>
      simp only [Formula.bind_eq, evalAux, evalTerm_bind_gen v M e₁ σ e₂ hσ]
  | neg ψ ih => simp only [Formula.bind_neg, evalAux, ih e₁ σ e₂ hσ]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.bind_and, evalAux, ih₁ e₁ σ e₂ hσ, ih₂ e₁ σ e₂ hσ]
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
      simp only [Formula.bind_imp, evalAux, ih₁ e₁ σ e₂ hσ, ih₂ e₁ σ e₂ hσ]
  | all ψ ih =>
      simp only [Formula.bind_all, evalAux]
      congr 1; funext a
      apply ih (Fin.cases a e₁) (Term.liftEnv σ) (Fin.cases a e₂)
      intro i
      refine Fin.cases rfl (fun j ↦ ?_) i
      simp only [Term.liftEnv_succ]
      have hlift : ∀ t : Term l,
          evalTerm v M (Fin.cases a e₁) t.lift = evalTerm v M e₁ t := by
        intro t; cases t <;> rfl
      rw [hlift, hσ j]
      rfl

/-- Evaluating `Formula.bind` for a parameter substitution `ρ`. -/
theorem evalAux_bind_param (v : KleeneVariant) (M : NeutralStructure) {n m : ℕ}
    (env : Fin m → ℕ) (ρ : Fin n → ℕ) (φ : Formula n) :
    evalAux v M env (φ.bind (fun i ↦ .param (ρ i))) = evalAux v M ρ φ :=
  evalAux_bind_gen v M env (fun i ↦ .param (ρ i)) ρ (fun _ ↦ rfl) φ

/-- Opening `φ : Formula 1` with a parameter `a` evaluates under environment `fun _ ↦ a`. -/
theorem eval_openParam (v : KleeneVariant) (M : NeutralStructure) (φ : Formula 1) (a : ℕ) :
    eval v M (φ.openParam a) = evalAux v M (fun _ ↦ a) φ :=
  evalAux_bind_param v M Fin.elim0 (fun _ ↦ a) φ

/-- Pullback of a neutral structure along a parameter map `f : ℕ → ℕ`. -/
@[expose]
def NeutralStructure.pullback (M : NeutralStructure) (f : ℕ → ℕ) : NeutralStructure where
  existsSet := {a | f a ∈ M.existsSet}
  eqRel a b := M.eqRel (f a) (f b)
  eqRel_left h := M.eqRel_left h
  eqRel_right h := M.eqRel_right h
  eqRel_refl h := M.eqRel_refl h
  eqRel_symm h := M.eqRel_symm h
  eqRel_trans h₁ h₂ := M.eqRel_trans h₁ h₂
  pred k p ts := M.pred k p (fun i ↦ f (ts i))
  pred_mem h i := M.pred_mem h i
  pred_congr hcongr h := M.pred_congr hcongr h

/-- `evalAll` commutes with pullback along a surjective map `f : ℕ → ℕ`. -/
theorem evalAll_pullback {P : ℕ → Value} {S : Set ℕ} {f : ℕ → ℕ}
    (hf : Function.Surjective f) :
    evalAll (fun t ↦ P (f t)) {t | f t ∈ S} = evalAll P S := by
  unfold evalAll
  have h1 : (∀ t ∈ {t | f t ∈ S}, P (f t) = .true) ↔ ∀ y ∈ S, P y = .true := by
    constructor
    · intro h y hy; obtain ⟨t, rfl⟩ := hf y; exact h t hy
    · intro h t ht; exact h (f t) ht
  have h2 : (∃ t ∈ {t | f t ∈ S}, P (f t) = .false) ↔ ∃ y ∈ S, P y = .false := by
    constructor
    · rintro ⟨t, ht, hp⟩; exact ⟨f t, ht, hp⟩
    · rintro ⟨y, hy, hp⟩; obtain ⟨t, rfl⟩ := hf y; exact ⟨t, hy, hp⟩
  exact ite_val_congr h1 (fun _ ↦ rfl) (fun _ ↦ ite_val_congr h2 (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem evalBaseTerm_pullback {n : ℕ} (f : ℕ → ℕ) (env : Fin n → ℕ) (t : BaseTerm n) :
    f (evalBaseTerm env t) = evalBaseTerm (f ∘ env) (t.mapParam f) := by
  cases t <;> rfl

/-- `evalBaseAux` commutes with pullback along a surjective map `f : ℕ → ℕ`. -/
theorem evalBaseAux_pullback (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) {n : ℕ} (env : Fin n → ℕ) (φ : BaseFormula n) :
    evalBaseAux v (M.pullback f) env φ =
      evalBaseAux v M (f ∘ env) (φ.mapParam f) := by
  induction φ with
  | pred k p ts =>
      simp only [BaseFormula.mapParam_pred, evalBaseAux]
      have hts : ∀ i, f (evalBaseTerm env (ts i)) =
          evalBaseTerm (f ∘ env) ((ts i).mapParam f) :=
        fun i ↦ evalBaseTerm_pullback f env (ts i)
      have hall : (∀ i, evalBaseTerm env (ts i) ∈ (M.pullback f).existsSet) ↔
          (∀ i, evalBaseTerm (f ∘ env) ((ts i).mapParam f) ∈ M.existsSet) :=
        forall_congr' (fun i ↦ by change f _ ∈ M.existsSet ↔ _; rw [hts i])
      refine ite_val_congr hall (fun _ ↦ ?_) (fun _ ↦ rfl)
      have hfun : (fun i ↦ f (evalBaseTerm env (ts i))) =
          fun i ↦ evalBaseTerm (f ∘ env) ((ts i).mapParam f) := funext hts
      exact ite_val_congr (by change M.pred k p _ ↔ _; rw [hfun]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [BaseFormula.mapParam_existsE, evalBaseAux]
      have ht := evalBaseTerm_pullback f env t
      exact ite_val_congr (by change f _ ∈ M.existsSet ↔ _; rw [ht]) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | eq t₁ t₂ =>
      simp only [BaseFormula.mapParam_eq, evalBaseAux]
      have ht1 := evalBaseTerm_pullback f env t₁
      have ht2 := evalBaseTerm_pullback f env t₂
      have hmem : (evalBaseTerm env t₁ ∈ (M.pullback f).existsSet ∧
          evalBaseTerm env t₂ ∈ (M.pullback f).existsSet) ↔
          (evalBaseTerm (f ∘ env) (t₁.mapParam f) ∈ M.existsSet ∧
          evalBaseTerm (f ∘ env) (t₂.mapParam f) ∈ M.existsSet) := by
        change (f _ ∈ M.existsSet ∧ f _ ∈ M.existsSet) ↔ _
        rw [ht1, ht2]
      refine ite_val_congr hmem (fun _ ↦ ?_) (fun _ ↦ rfl)
      exact ite_val_congr (by change M.eqRel (f _) (f _) ↔ _; rw [ht1, ht2])
        (fun _ ↦ rfl) (fun _ ↦ rfl)
  | neg φ ih => simp only [BaseFormula.mapParam_neg, evalBaseAux, ih]
  | and φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_and, evalBaseAux, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [BaseFormula.mapParam_imp, evalBaseAux, ih₁, ih₂]
  | all φ ih =>
      simp only [BaseFormula.mapParam_all, evalBaseAux]
      have hfun : (fun t ↦ evalBaseAux v (M.pullback f) (Fin.cases t env) φ) =
          (fun t ↦ evalBaseAux v M (Fin.cases (f t) (f ∘ env)) (φ.mapParam f)) := by
        funext t
        rw [ih (Fin.cases t env)]
        congr 1; funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfun]
      exact evalAll_pullback (P := fun y ↦ evalBaseAux v M (Fin.cases y (f ∘ env)) (φ.mapParam f))
        (S := M.existsSet) hf

/-- `DenotesDD` commutes with pullback along a surjective map `f : ℕ → ℕ`. -/
theorem denotesDD_pullback (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) (φ : BaseFormula 1) (a : ℕ) :
    DenotesDD v (M.pullback f) φ a ↔ DenotesDD v M (φ.mapParam f) (f a) := by
  have hev : ∀ x, evalBase v (M.pullback f) (φ.openParam x) =
      evalBase v M ((φ.mapParam f).openParam (f x)) := by
    intro x
    rw [evalBase_openParam, evalBase_openParam, evalBaseAux_pullback v M hf]
    rfl
  constructor
  · rintro ⟨ha, htrue, huniq⟩
    refine ⟨ha, by rwa [← hev a], ?_⟩
    intro b hb hne
    obtain ⟨x, rfl⟩ := hf b
    rw [← hev x]
    exact huniq x hb hne
  · rintro ⟨ha, htrue, huniq⟩
    refine ⟨ha, by rw [hev a]; exact htrue, ?_⟩
    intro x hx hne
    rw [hev x]
    exact huniq (f x) hx hne

private theorem evalTerm_pullback_isSome (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) {n : ℕ} (env : Fin n → ℕ) (t : Term n) :
    (evalTerm v (M.pullback f) env t).isSome ↔
      (evalTerm v M (f ∘ env) (t.mapParam f)).isSome := by
  classical
  cases t with
  | param a =>
      simp only [Term.mapParam_param, evalTerm]
      by_cases h : f a ∈ M.existsSet
      · have h' : a ∈ (M.pullback f).existsSet := h
        simp [h, h']
      · have h' : a ∉ (M.pullback f).existsSet := h
        simp [h, h']
  | bvar i =>
      simp only [Term.mapParam_bvar, evalTerm, Function.comp_apply]
      by_cases h : f (env i) ∈ M.existsSet
      · have h' : env i ∈ (M.pullback f).existsSet := h
        simp [h, h']
      · have h' : env i ∉ (M.pullback f).existsSet := h
        simp [h, h']
  | iota χ =>
      simp only [Term.mapParam_iota, evalTerm]
      have hex : (∃ a, DenotesDD v (M.pullback f) χ a) ↔
          ∃ b, DenotesDD v M (χ.mapParam f) b := by
        constructor
        · rintro ⟨a, ha⟩; exact ⟨f a, (denotesDD_pullback v M hf χ a).mp ha⟩
        · rintro ⟨b, hb⟩
          obtain ⟨a, rfl⟩ := hf b
          exact ⟨a, (denotesDD_pullback v M hf χ a).mpr hb⟩
      by_cases h₁ : ∃ a, DenotesDD v (M.pullback f) χ a
      · simp [h₁, hex.mp h₁]
      · have h₂ : ¬ ∃ b, DenotesDD v M (χ.mapParam f) b := fun h ↦ h₁ (hex.mpr h)
        simp [h₁, h₂]

private theorem evalTerm_pullback_eqRel (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) {n : ℕ} (env : Fin n → ℕ) (t : Term n)
    (h₁ : (evalTerm v (M.pullback f) env t).isSome)
    (h₂ : (evalTerm v M (f ∘ env) (t.mapParam f)).isSome) :
    M.eqRel (f ((evalTerm v (M.pullback f) env t).get h₁))
      ((evalTerm v M (f ∘ env) (t.mapParam f)).get h₂) := by
  classical
  cases t with
  | param a =>
      have ha : f a ∈ M.existsSet := by
        simp only [evalTerm] at h₁
        split_ifs at h₁ with h
        · exact h
        · simp at h₁
      have ha' : a ∈ (M.pullback f).existsSet := ha
      simp only [Term.mapParam_param, evalTerm, ha, ha', ↓reduceIte, Option.get_some]
      exact M.eqRel_refl ha
  | bvar i =>
      have hi : f (env i) ∈ M.existsSet := by
        simp only [evalTerm] at h₁
        split_ifs at h₁ with h
        · exact h
        · simp at h₁
      have hi' : env i ∈ (M.pullback f).existsSet := hi
      simp only [Term.mapParam_bvar, evalTerm, Function.comp_apply, hi, hi',
        ↓reduceIte, Option.get_some]
      exact M.eqRel_refl hi
  | iota χ =>
      have hx₁ : ∃ a, DenotesDD v (M.pullback f) χ a := by
        simp only [evalTerm] at h₁
        split_ifs at h₁ with h
        · exact h
        · simp at h₁
      have hx₂ : ∃ b, DenotesDD v M (χ.mapParam f) b := by
        simp only [Term.mapParam_iota, evalTerm] at h₂
        split_ifs at h₂ with h
        · exact h
        · simp at h₂
      simp only [Term.mapParam_iota, evalTerm, hx₁, hx₂, ↓reduceDIte, Option.get_some]
      exact denotesDD_eqRel ((denotesDD_pullback v M hf χ _).mp hx₁.choose_spec)
        hx₂.choose_spec

/-- `evalAux` commutes with pullback along a surjective map `f : ℕ → ℕ`. -/
theorem evalAux_pullback (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) {n : ℕ} (env : Fin n → ℕ) (φ : Formula n) :
    evalAux v (M.pullback f) env φ =
      evalAux v M (f ∘ env) (φ.mapParam f) := by
  induction φ with
  | pred k p ts =>
      simp only [Formula.mapParam_pred, evalAux]
      have hall : (∀ i, (evalTerm v (M.pullback f) env (ts i)).isSome) ↔
          (∀ i, (evalTerm v M (f ∘ env) ((ts i).mapParam f)).isSome) :=
        forall_congr' (fun i ↦ evalTerm_pullback_isSome v M hf env (ts i))
      refine dite_val_congr hall (fun h₁ h₂ ↦ ?_) (fun _ _ ↦ rfl)
      have hpred : (M.pullback f).pred k p
          (fun i ↦ (evalTerm v (M.pullback f) env (ts i)).get (h₁ i)) ↔
          M.pred k p (fun i ↦ (evalTerm v M (f ∘ env) ((ts i).mapParam f)).get (h₂ i)) :=
        ⟨M.pred_congr (fun i ↦ evalTerm_pullback_eqRel v M hf env (ts i) (h₁ i) (h₂ i)),
         M.pred_congr (fun i ↦
           M.eqRel_symm (evalTerm_pullback_eqRel v M hf env (ts i) (h₁ i) (h₂ i)))⟩
      exact ite_val_congr hpred (fun _ ↦ rfl) (fun _ ↦ rfl)
  | existsE t =>
      simp only [Formula.mapParam_existsE, evalAux]
      exact ite_val_congr (evalTerm_pullback_isSome v M hf env t) (fun _ ↦ rfl) (fun _ ↦ rfl)
  | eq t₁ t₂ =>
      simp only [Formula.mapParam_eq, evalAux]
      cases h1 : evalTerm v (M.pullback f) env t₁ with
      | none =>
          have h1' : evalTerm v M (f ∘ env) (t₁.mapParam f) = none := by
            rw [← Option.not_isSome_iff_eq_none]
            intro hs
            have := (evalTerm_pullback_isSome v M hf env t₁).mpr hs
            rw [h1] at this; simp at this
          rw [h1']
      | some a =>
          have hs1 : (evalTerm v M (f ∘ env) (t₁.mapParam f)).isSome :=
            (evalTerm_pullback_isSome v M hf env t₁).mp (by simp [h1])
          cases h1' : evalTerm v M (f ∘ env) (t₁.mapParam f) with
          | none => rw [h1'] at hs1; simp at hs1
          | some a' =>
              have hr1 : M.eqRel (f a) a' := by
                have := evalTerm_pullback_eqRel v M hf env t₁ (by simp [h1]) (by simp [h1'])
                simpa [h1, h1'] using this
              cases h2 : evalTerm v (M.pullback f) env t₂ with
              | none =>
                  have h2' : evalTerm v M (f ∘ env) (t₂.mapParam f) = none := by
                    rw [← Option.not_isSome_iff_eq_none]
                    intro hs
                    have := (evalTerm_pullback_isSome v M hf env t₂).mpr hs
                    rw [h2] at this; simp at this
                  rw [h2']
              | some b =>
                  have hs2 : (evalTerm v M (f ∘ env) (t₂.mapParam f)).isSome :=
                    (evalTerm_pullback_isSome v M hf env t₂).mp (by simp [h2])
                  cases h2' : evalTerm v M (f ∘ env) (t₂.mapParam f) with
                  | none => rw [h2'] at hs2; simp at hs2
                  | some b' =>
                      have hr2 : M.eqRel (f b) b' := by
                        have := evalTerm_pullback_eqRel v M hf env t₂
                          (by simp [h2]) (by simp [h2'])
                        simpa [h2, h2'] using this
                      have hiff : (M.pullback f).eqRel a b ↔ M.eqRel a' b' :=
                        ⟨fun h ↦ M.eqRel_trans (M.eqRel_symm hr1) (M.eqRel_trans h hr2),
                         fun h ↦ M.eqRel_trans hr1 (M.eqRel_trans h (M.eqRel_symm hr2))⟩
                      exact ite_val_congr hiff (fun _ ↦ rfl) (fun _ ↦ rfl)
  | neg φ ih => simp only [Formula.mapParam_neg, evalAux, ih]
  | and φ ψ ih₁ ih₂ => simp only [Formula.mapParam_and, evalAux, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp only [Formula.mapParam_imp, evalAux, ih₁, ih₂]
  | all φ ih =>
      simp only [Formula.mapParam_all, evalAux]
      have hfun : (fun t ↦ evalAux v (M.pullback f) (Fin.cases t env) φ) =
          (fun t ↦ evalAux v M (Fin.cases (f t) (f ∘ env)) (φ.mapParam f)) := by
        funext t
        rw [ih (Fin.cases t env)]
        congr 1; funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hfun]
      exact evalAll_pullback (P := fun y ↦ evalAux v M (Fin.cases y (f ∘ env)) (φ.mapParam f))
        (S := M.existsSet) hf

/-- `eval` commutes with pullback along a surjective map `f : ℕ → ℕ`. -/
theorem eval_pullback (v : KleeneVariant) (M : NeutralStructure) {f : ℕ → ℕ}
    (hf : Function.Surjective f) (φ : Sentence) :
    eval v (M.pullback f) φ = eval v M (φ.mapParam f) := by
  have h0 : f ∘ (Fin.elim0 : Fin 0 → ℕ) = Fin.elim0 := funext (fun i ↦ Fin.elim0 i)
  simpa only [eval, h0] using evalAux_pullback v M hf Fin.elim0 φ

/-- Hilbert's-hotel surjection on `ℕ`: given a finite set `F`, a fresh parameter `a ∉ F`,
and a target `b : ℕ`, there exists a surjection `f : ℕ → ℕ` fixing `F` pointwise with
`f a = b`. -/
theorem exists_surj_fixing (F : Finset ℕ) {a : ℕ} (ha : a ∉ F) (b : ℕ) :
    ∃ f : ℕ → ℕ, Function.Surjective f ∧ (∀ x ∈ F, f x = x) ∧ f a = b := by
  let N : ℕ := max a (F.sup id) + 1
  let f : ℕ → ℕ := fun x ↦
    if x < N then (if x = a then b else x)
    else if x = N then a
    else x - 1
  refine ⟨f, ?_, ?_, ?_⟩
  · intro y
    by_cases hya : y = a
    · refine ⟨N, ?_⟩
      simp [f, hya]
    · by_cases hyN : y < N
      · refine ⟨y, ?_⟩
        simp [f, hyN, hya]
      · refine ⟨y + 1, ?_⟩
        have h1 : ¬ y + 1 < N := by omega
        have h2 : y + 1 ≠ N := by omega
        simp [f, h1, h2]
  · intro x hx
    have hxle : x ≤ F.sup id := Finset.le_sup (f := id) hx
    have hxN : x < N := by omega
    have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
    simp [f, hxN, hxa]
  · have haN : a < N := by omega
    simp [f, haN]

/-! ### Non-vacuity witness and refutation of Lemma 1 (`main.tex:258-260`) -/

/-- A concrete non-degenerate neutral structure with existing domain `{0, 1}`,
non-existing parameter `2`, syntactic identity on `{0, 1}`, unary predicate `P₀ = {0}`
(giving a proper definite description `ιx P₀(x) = 0`), and unary predicate `P₁ = ∅`
(giving an improper definite description `ιx P₁(x)`). -/
def witnessStructure : NeutralStructure where
  existsSet := {0, 1}
  eqRel a b := a ∈ ({0, 1} : Set ℕ) ∧ a = b
  eqRel_left h := h.1
  eqRel_right h := h.2 ▸ h.1
  eqRel_refl h := ⟨h, rfl⟩
  eqRel_symm h := ⟨h.2 ▸ h.1, h.2.symm⟩
  eqRel_trans h₁ h₂ := ⟨h₁.1, h₁.2.trans h₂.2⟩
  pred k p ts := k = 1 ∧ p = 0 ∧ ∀ i, ts i = 0
  pred_mem h i := by simp [h.2.2 i]
  pred_congr hcongr h := by
    refine ⟨h.1, h.2.1, fun i ↦ ?_⟩
    rw [← (hcongr i).2]
    exact h.2.2 i

/-- Standing-hypothesis non-vacuity: `witnessStructure` is a valid neutral structure with
two distinct existing objects, a non-existing parameter, a properly denoting definite
description, and an improperly denoting definite description. -/
theorem nonvacuous_neutralStructure (v : KleeneVariant) :
    ∃ M : NeutralStructure,
      0 ∈ M.existsSet ∧ 1 ∈ M.existsSet ∧ 2 ∉ M.existsSet ∧ ¬ M.eqRel 0 1 ∧
      DenotesDD v M (.pred 1 0 (fun _ ↦ .bvar 0)) 0 ∧
      (∀ a, ¬ DenotesDD v M (.pred 1 1 (fun _ ↦ .bvar 0)) a) := by
  classical
  refine ⟨witnessStructure, by simp [witnessStructure], by simp [witnessStructure],
    by simp [witnessStructure], by simp [witnessStructure], ?_, ?_⟩
  · refine ⟨by simp [witnessStructure], ?_, ?_⟩
    · simp [evalBase, evalBaseAux, evalBaseTerm, witnessStructure]
    · intro b hb hne
      have hb1 : b = 1 := by
        simp only [witnessStructure, Set.mem_insert_iff, Set.mem_singleton_iff] at hb hne
        tauto
      subst hb1
      simp [evalBase, evalBaseAux, evalBaseTerm, witnessStructure]
  · intro a ha
    have htrue := ha.2.1
    simp only [evalBase, evalBaseAux, BaseFormula.openParam_pred, BaseTerm.bind_bvar,
      evalBaseTerm, witnessStructure] at htrue
    split_ifs at htrue with h1 h2
    exact h2.2.1.elim

/-- Concrete countermodel structure with domain `{0}` and all predicates empty. -/
@[expose]
def emptyPredStructure : NeutralStructure where
  existsSet := {0}
  eqRel a b := a = 0 ∧ b = 0
  eqRel_left h := h.1
  eqRel_right h := h.2
  eqRel_refl h := ⟨h, h⟩
  eqRel_symm h := ⟨h.2, h.1⟩
  eqRel_trans h₁ h₂ := ⟨h₁.1, h₂.2⟩
  pred _ _ _ := False
  pred_mem h := False.elim h
  pred_congr _ h := False.elim h

@[simp] theorem emptyPredStructure_existsSet : emptyPredStructure.existsSet = {0} := rfl
/-- Characterization of equality in `emptyPredStructure`. -/
theorem emptyPredStructure_eqRel (a b : ℕ) :
    emptyPredStructure.eqRel a b ↔ a = 0 ∧ b = 0 := Iff.rfl
@[simp] theorem emptyPredStructure_pred (k p : ℕ) (ts : Fin k → ℕ) :
    ¬ emptyPredStructure.pred k p ts := id

/-- On `emptyPredStructure`, the unary predicate formula `P₀(x)` has no denotation for
`ιx P₀(x)`. -/
private theorem not_denotesDD_emptyPred (v : KleeneVariant) (a : ℕ) :
    ¬ DenotesDD v emptyPredStructure (.pred 1 0 (fun _ ↦ .bvar 0)) a := by
  classical
  rintro ⟨ha, htrue, _⟩
  simp only [emptyPredStructure, Set.mem_singleton_iff] at ha
  subst ha
  simp [evalBase, evalBaseAux, evalBaseTerm, emptyPredStructure] at htrue

/-- Helper: in `emptyPredStructure`, `V(0 = ιx P₀(x)) = unknown`. -/
private theorem eval_zero_eq_emptyDD (v : KleeneVariant) :
    evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.eq (.bvar 0) (.iota (.pred 1 0 (fun _ ↦ .bvar 0)))) = .unknown := by
  classical
  have hno : ¬ ∃ a, DenotesDD v emptyPredStructure (.pred 1 0 (fun _ ↦ .bvar 0)) a := by
    rintro ⟨a, ha⟩; exact not_denotesDD_emptyPred v a ha
  have h0mem : (0 : ℕ) ∈ emptyPredStructure.existsSet := rfl
  simp only [evalAux, evalTerm, h0mem, ↓reduceIte, hno, ↓reduceDIte]

/-- Helper: instantiating a universally quantified valid sentence at `0 ∈ emptyPredStructure`. -/
private theorem evalAux_zero_of_valid_all_emptyPred {v : KleeneVariant} {body : Formula 1}
    (hval : ValidSentence v (.all body)) :
    evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0) body = .true := by
  have hforall := evalAll_eq_true_iff.mp (hval emptyPredStructure)
  have hmem : (0 : ℕ) ∈ emptyPredStructure.existsSet := rfl
  have hstep := hforall 0 hmem
  have hfin : (Fin.cases (0 : ℕ) (Fin.elim0 : Fin 0 → ℕ)) = fun _ : Fin 1 ↦ 0 := by
    funext i; match i with | ⟨0, _⟩ => rfl
  simpa only [eval, evalAux, hfin] using hstep

/-- **Refutation of Lemma 1 (`main.tex:258-260`) for `(L→)` in both `K₃` and `K₃^w`**:
for `φ(x) = P₀(x)` (a closed description with no free parameters), the forward Lambert
principle `(L→)` evaluates to `unknown ≠ true` on `emptyPredStructure` in both strong and weak
Kleene semantics. -/
theorem not_valid_lambertImp (v : KleeneVariant) :
    ¬ ValidSentence v (lambertImp (.pred 1 0 (fun _ ↦ .bvar 0))) := by
  classical
  intro hval
  have h0 := evalAux_zero_of_valid_all_emptyPred hval
  have hL := eval_zero_eq_emptyDD v
  have hP0 : evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
      ((BaseFormula.pred 1 0 (fun _ ↦ .bvar 0)).toFormula) = .false := by
    simp [evalAux, evalTerm, emptyPredStructure]
  have hAll : evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.all (.imp (liftUnderOuter (.pred 1 0 (fun _ ↦ .bvar 0)))
        (.eq (.bvar 1) (.bvar 0)))) = .true := by
    simp only [evalAux]
    rw [evalAll_eq_true_iff]
    intro t ht
    simp only [emptyPredStructure, Set.mem_singleton_iff] at ht
    subst ht
    have h1 : Fin.cases 0 (fun _ : Fin 1 ↦ 0) (1 : Fin 2) = 0 := rfl
    have h0' : Fin.cases 0 (fun _ : Fin 1 ↦ 0) (0 : Fin 2) = 0 := rfl
    have hP : evalAux v emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (liftUnderOuter (.pred 1 0 (fun _ ↦ .bvar 0))) = .false := by
      simp [liftUnderOuter_eq, evalAux, evalTerm, h0', emptyPredStructure]
    have hE : evalAux v emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (.eq (.bvar 1) (.bvar 0)) = .true := by
      simp [evalAux, evalTerm, h1, h0', emptyPredStructure]
    change kleeneImp v
      (evalAux v emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (liftUnderOuter (.pred 1 0 (fun _ ↦ .bvar 0))))
      (evalAux v emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (.eq (.bvar 1) (.bvar 0))) = .true
    rw [hP, hE]
    cases v <;> rfl
  change kleeneImp v
    (evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.eq (.bvar 0) (.iota (.pred 1 0 (fun _ ↦ .bvar 0)))))
    (kleeneAnd v
      (evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
        ((BaseFormula.pred 1 0 (fun _ ↦ .bvar 0)).toFormula))
      (evalAux v emptyPredStructure (fun _ : Fin 1 ↦ 0)
        (.all (.imp (liftUnderOuter (.pred 1 0 (fun _ ↦ .bvar 0)))
          (.eq (.bvar 1) (.bvar 0)))))) = .true at h0
  rw [hL, hP0, hAll] at h0
  cases v <;> simp [kleeneAnd, kleeneImp, weakImp] at h0

/-- **Refutation of Lemma 1 (`main.tex:258-260`) for `(L←)` in weak Kleene logic `K₃^w`**:
for `φ(x) = P₀(x)`, the Lambert converse axiom `(L←)` evaluates to `unknown ≠ true` on
`emptyPredStructure` under `V^w` (because `0 → ½ = ½` in `K₃^w`). -/
theorem not_valid_lambertConv_weak :
    ¬ ValidSentence .weak (lambertConv (.pred 1 0 (fun _ ↦ .bvar 0))) := by
  classical
  intro hval
  have h0 := evalAux_zero_of_valid_all_emptyPred hval
  have hR := eval_zero_eq_emptyDD .weak
  change weakImp _ (evalAux .weak emptyPredStructure (fun _ : Fin 1 ↦ 0)
    (.eq (.bvar 0) (.iota (.pred 1 0 (fun _ ↦ .bvar 0))))) = .true at h0
  rw [hR] at h0
  cases hA : evalAux .weak emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.and ((BaseFormula.pred 1 0 (fun _ ↦ .bvar 0)).toFormula)
        (.all (.imp (liftUnderOuter (.pred 1 0 (fun _ ↦ .bvar 0)))
          (.eq (.bvar 1) (.bvar 0))))) <;>
    rw [hA] at h0 <;> simp [weakImp] at h0

/-- Binary-predicate description body `R₀(x, 1)` containing the free parameter `1`. -/
def paramBody : BaseFormula 1 :=
  .pred 2 0 (fun i ↦ if i = 0 then .bvar 0 else .param 1)

/-- **Refutation of Lemma 1 (`main.tex:258-260`) for `(L←)` in strong Kleene logic `K₃`**
when `φ` contains a free parameter: for `φ(x) = R₀(x, 1)`, on `emptyPredStructure`
(where `0 ∈ I(E)` and `1 ∉ I(E)`), `(L←)` evaluates to `unknown ≠ true` under `V^s`. -/
theorem not_valid_lambertConv_strong :
    ¬ ValidSentence .strong (lambertConv paramBody) := by
  classical
  intro hval
  have h0 := evalAux_zero_of_valid_all_emptyPred hval
  have h1not : (1 : ℕ) ∉ emptyPredStructure.existsSet := by simp [emptyPredStructure]
  have hno : ¬ ∃ a, DenotesDD .strong emptyPredStructure paramBody a := by
    rintro ⟨a, _, htrue, _⟩
    have hu : evalBase .strong emptyPredStructure (paramBody.openParam a) = .unknown := by
      simp only [evalBase, evalBaseAux, paramBody, BaseFormula.openParam_pred]
      have hnotall : ¬ ∀ i : Fin 2,
          evalBaseTerm Fin.elim0 ((if i = 0 then BaseTerm.bvar (0 : Fin 1) else .param 1).bind
            (fun _ ↦ .param a)) ∈ emptyPredStructure.existsSet :=
        fun hall ↦ h1not (hall (1 : Fin 2))
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnotall)]
    rw [hu] at htrue
    cases htrue
  have hR : evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.eq (.bvar 0) (.iota paramBody)) = .unknown := by
    have h0mem : (0 : ℕ) ∈ emptyPredStructure.existsSet := rfl
    simp only [evalAux, evalTerm, h0mem, ↓reduceIte, hno, ↓reduceDIte]
  have hPhi : evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0)
      paramBody.toFormula = .unknown := by
    rw [evalAux_toFormula]
    simp only [evalBaseAux, paramBody]
    have hnotall : ¬ ∀ i : Fin 2,
        evalBaseTerm (fun _ : Fin 1 ↦ 0) (if i = 0 then BaseTerm.bvar 0 else .param 1) ∈
          emptyPredStructure.existsSet :=
      fun hall ↦ h1not (hall (1 : Fin 2))
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotall)]
  have hAll : evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0)
      (.all (.imp (liftUnderOuter paramBody) (.eq (.bvar 1) (.bvar 0)))) = .true := by
    simp only [evalAux]
    rw [evalAll_eq_true_iff]
    intro t ht
    simp only [emptyPredStructure, Set.mem_singleton_iff] at ht
    subst ht
    have hEq : evalAux .strong emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (.eq (.bvar 1) (.bvar 0)) = .true := by
      have h1 : Fin.cases 0 (fun _ : Fin 1 ↦ 0) (1 : Fin 2) = 0 := rfl
      have h0' : Fin.cases 0 (fun _ : Fin 1 ↦ 0) (0 : Fin 2) = 0 := rfl
      simp [evalAux, evalTerm, h1, h0', emptyPredStructure]
    change (evalAux .strong emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (liftUnderOuter paramBody))ᶜ ⊔
      evalAux .strong emptyPredStructure (Fin.cases 0 (fun _ : Fin 1 ↦ 0))
        (.eq (.bvar 1) (.bvar 0)) = .true
    rw [hEq, Value.sup_true]
  change (evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0) paramBody.toFormula ⊓
      evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0)
        (.all (.imp (liftUnderOuter paramBody) (.eq (.bvar 1) (.bvar 0)))))ᶜ ⊔
      evalAux .strong emptyPredStructure (fun _ : Fin 1 ↦ 0)
        (.eq (.bvar 0) (.iota paramBody)) = .true at h0
  rw [hPhi, hAll, hR] at h0
  simp at h0

/-- Description-free formulas whose parameters all denote in `M.existsSet` are bivalent
under `evalBaseAux` whenever all bound variables are assigned in `M.existsSet`. -/
theorem evalBaseAux_ne_unknown_of_params_mem (v : KleeneVariant) (M : NeutralStructure) :
    ∀ {n : ℕ} (env : Fin n → ℕ) (φ : BaseFormula n),
      (∀ i, env i ∈ M.existsSet) →
      (∀ a ∈ φ.params, a ∈ M.existsSet) →
      evalBaseAux v M env φ ≠ .unknown
  | _, env, .pred k p ts, henv, hpar => by
      classical
      have hall : ∀ i, evalBaseTerm env (ts i) ∈ M.existsSet := by
        intro i
        cases hts : ts i with
        | param a =>
            simp only [evalBaseTerm]
            apply hpar a
            simp only [BaseFormula.params_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨i, by simp [hts]⟩
        | bvar j => exact henv j
      simp only [evalBaseAux]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      split_ifs <;> simp
  | _, env, .existsE t, _, _ => by
      classical
      simp only [evalBaseAux]
      split_ifs <;> simp
  | _, env, .eq t₁ t₂, henv, hpar => by
      classical
      have ht : ∀ t : BaseTerm _, (∀ a ∈ t.params, a ∈ M.existsSet) →
          evalBaseTerm env t ∈ M.existsSet := by
        intro t htp
        cases t with
        | param a => exact htp a (by simp)
        | bvar j => exact henv j
      have h1 := ht t₁ (fun a ha ↦ hpar a (by simp [ha]))
      have h2 := ht t₂ (fun a ha ↦ hpar a (by simp [ha]))
      simp only [evalBaseAux, h1, h2, and_self, ↓reduceIte]
      split_ifs <;> simp
  | _, env, .neg φ, henv, hpar => by
      have ih := evalBaseAux_ne_unknown_of_params_mem v M env φ henv (by simpa using hpar)
      simp only [evalBaseAux]
      cases h : evalBaseAux v M env φ <;> simp [h] at ih ⊢
  | _, env, .and φ ψ, henv, hpar => by
      have ih₁ := evalBaseAux_ne_unknown_of_params_mem v M env φ henv
        (fun a ha ↦ hpar a (by simp [ha]))
      have ih₂ := evalBaseAux_ne_unknown_of_params_mem v M env ψ henv
        (fun a ha ↦ hpar a (by simp [ha]))
      simp only [evalBaseAux]
      cases v <;>
        cases h1 : evalBaseAux _ M env φ <;>
        cases h2 : evalBaseAux _ M env ψ <;>
        simp [h1, h2, kleeneAnd, weakAnd] at ih₁ ih₂ ⊢
  | _, env, .imp φ ψ, henv, hpar => by
      have ih₁ := evalBaseAux_ne_unknown_of_params_mem v M env φ henv
        (fun a ha ↦ hpar a (by simp [ha]))
      have ih₂ := evalBaseAux_ne_unknown_of_params_mem v M env ψ henv
        (fun a ha ↦ hpar a (by simp [ha]))
      simp only [evalBaseAux]
      cases v <;>
        cases h1 : evalBaseAux _ M env φ <;>
        cases h2 : evalBaseAux _ M env ψ <;>
        simp [h1, h2, kleeneImp, weakImp] at ih₁ ih₂ ⊢
  | _, env, .all φ, henv, hpar => by
      classical
      simp only [evalBaseAux, evalAll]
      split_ifs with h1 h2
      · simp
      · simp
      · push Not at h1 h2
        rcases h1 with ⟨t, ht, hne⟩
        have hnu := evalBaseAux_ne_unknown_of_params_mem v M (Fin.cases t env) φ
          (fun i ↦ Fin.cases ht henv i) (by simpa using hpar)
        have hnf := h2 t ht
        cases hval : evalBaseAux v M (Fin.cases t env) φ <;>
          simp [hval] at hne hnf hnu

/-- **Sharp positive counterpart of Lemma 1 for `(L←)` in `K₃`**:
whenever `φ : BaseFormula 1` has all its free parameters denoting in `M.existsSet` (in
particular, whenever `φ` is parameter-free), `(L←)` evaluates to `true` in `M` under `V^s`. -/
theorem evalStrong_lambertConv_of_params_mem (M : NeutralStructure) (φ : BaseFormula 1)
    (hpar : ∀ a ∈ φ.params, a ∈ M.existsSet) :
    evalStrong M (lambertConv φ) = .true := by
  classical
  change evalAll (fun y ↦ evalAux .strong M (Fin.cases y Fin.elim0)
    (.imp
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))))
      (.eq (.bvar 0) (.iota φ)))) M.existsSet = .true
  rw [evalAll_eq_true_iff]
  intro y hy
  have hfin : (Fin.cases y (Fin.elim0 : Fin 0 → ℕ)) = fun _ : Fin 1 ↦ y := by
    funext i; match i with | ⟨0, _⟩ => rfl
  rw [hfin]
  have hPhiBiv : ∀ t ∈ M.existsSet, evalBase .strong M (φ.openParam t) ≠ .unknown := fun t ht ↦ by
    rw [evalBase_openParam]
    exact evalBaseAux_ne_unknown_of_params_mem .strong M (fun _ ↦ t) φ (fun _ ↦ ht) hpar
  have hPhiVal : evalAux .strong M (fun _ : Fin 1 ↦ y) φ.toFormula =
      evalBase .strong M (φ.openParam y) := by
    rw [evalAux_toFormula, evalBase_openParam]
  have hInnerVal : ∀ t,
      evalAux .strong M (Fin.cases t (fun _ : Fin 1 ↦ y)) (liftUnderOuter φ) =
        evalBase .strong M (φ.openParam t) := by
    intro t
    rw [liftUnderOuter_eq, evalAux_toFormula, evalBaseAux_bind, evalBase_openParam]
    rfl
  change (evalAux .strong M (fun _ : Fin 1 ↦ y)
      (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0))))))ᶜ ⊔
    evalAux .strong M (fun _ : Fin 1 ↦ y) (.eq (.bvar 0) (.iota φ)) = .true
  by_cases hden : DenotesDD .strong M φ y
  · have hex : ∃ a, DenotesDD .strong M φ a := ⟨y, hden⟩
    have heq : M.eqRel y hex.choose := denotesDD_eqRel hden hex.choose_spec
    have hR : evalAux .strong M (fun _ : Fin 1 ↦ y) (.eq (.bvar 0) (.iota φ)) = .true := by
      simp [evalAux, evalTerm, hy, hex, heq]
    rw [hR, Value.sup_true]
  · simp only [DenotesDD, not_and, not_forall] at hden
    have hAntFalse : evalAux .strong M (fun _ : Fin 1 ↦ y)
        (.and φ.toFormula (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0))))) = .false := by
      change evalAux .strong M (fun _ : Fin 1 ↦ y) φ.toFormula ⊓
        evalAux .strong M (fun _ : Fin 1 ↦ y)
          (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))) = .false
      by_cases hpy : evalBase .strong M (φ.openParam y) = .true
      · obtain ⟨b, hb, hneq, hnotf⟩ := hden hy hpy
        have hpb : evalBase .strong M (φ.openParam b) = .true := by
          have hnu := hPhiBiv b hb
          cases hv : evalBase .strong M (φ.openParam b) <;> simp [hv] at hnotf hnu ⊢
        have hAllFalse : evalAux .strong M (fun _ : Fin 1 ↦ y)
            (.all (.imp (liftUnderOuter φ) (.eq (.bvar 1) (.bvar 0)))) = .false := by
          simp only [evalAux]
          rw [evalAll_eq_false_iff]
          refine ⟨b, hb, ?_⟩
          change (evalAux .strong M (Fin.cases b (fun _ : Fin 1 ↦ y)) (liftUnderOuter φ))ᶜ ⊔
            evalAux .strong M (Fin.cases b (fun _ : Fin 1 ↦ y))
              (.eq (.bvar 1) (.bvar 0)) = .false
          have hEqF : evalAux .strong M (Fin.cases b (fun _ : Fin 1 ↦ y))
              (.eq (.bvar 1) (.bvar 0)) = .false := by
            have h1 : Fin.cases b (fun _ : Fin 1 ↦ y) (1 : Fin 2) = y := rfl
            have h0' : Fin.cases b (fun _ : Fin 1 ↦ y) (0 : Fin 2) = b := rfl
            simp [evalAux, evalTerm, h1, h0', hy, hb, hneq]
          rw [hInnerVal b, hpb, hEqF]
          rfl
        rw [hAllFalse, Value.inf_false]
      · have hpf : evalBase .strong M (φ.openParam y) = .false := by
          have hnu := hPhiBiv y hy
          cases hv : evalBase .strong M (φ.openParam y) <;> simp [hv] at hpy hnu ⊢
        rw [hPhiVal, hpf, Value.false_inf]
    rw [hAntFalse, Value.compl_false, Value.true_sup]

/-- Corollary: `(L←)` is valid in `K₃` for every parameter-free description body `φ`. -/
theorem valid_lambertConv_strong_of_param_free (φ : BaseFormula 1) (hpar : φ.params = ∅) :
    ValidSentence .strong (lambertConv φ) := fun M ↦
  evalStrong_lambertConv_of_params_mem M φ (by simp [hpar])

end Papers.arxiv_2412_01712

end
