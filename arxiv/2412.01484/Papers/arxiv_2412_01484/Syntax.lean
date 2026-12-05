module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, Michał Zawidzki,
   "Definite Descriptions and Hybrid Tense Logic", arXiv:2412.01484 (v1),
   https://arxiv.org/abs/2412.01484v1, DOI: https://doi.org/10.1007/s11229-023-04319-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Set.Finite.Lattice

/-!
# Syntax and Symbol Occurrences for $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$

This module formalizes the syntax of first-order hybrid tense logic with predicate abstracts and
both object and tensal definite descriptions ($\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$) from
Section 2 of Indrzejczak and Zawidzki (`arXiv:2412.01484v1`).

## Main declarations

- `Papers.arxiv_2412_01484.ObjAtom`, `Papers.arxiv_2412_01484.TenseAtom`: atomic object
  expressions (free variables, individual constants, bound variables) and atomic temporal
  expressions (tense variables, nominals).
- `Papers.arxiv_2412_01484.Form`, `Papers.arxiv_2412_01484.ObjTerm`,
  `Papers.arxiv_2412_01484.TenseTerm`: formulas, object terms, and temporal terms, with standard
  abbreviations `Form.neq`, `Form.top`, `Form.or`, `Form.imp`, `Form.iff`, `Form.all`,
  `Form.going`, `Form.has`.
- `Papers.arxiv_2412_01484.Form.size`: structural complexity measure.
- `Papers.arxiv_2412_01484.Form.freeBVars`, `Papers.arxiv_2412_01484.Form.freeTVars`,
  `Papers.arxiv_2412_01484.Form.fvars`, `Papers.arxiv_2412_01484.Form.consSet`,
  `Papers.arxiv_2412_01484.Form.noms`, `Papers.arxiv_2412_01484.Form.preds`,
  `Papers.arxiv_2412_01484.Form.NoFreeBinders`, `Papers.arxiv_2412_01484.Form.IsSentence`.

## Source correspondence

- `main.tex`: language grammar and
  derived connectives.

## Formalization Notes

None for the syntax definitions (we do not restrict bound variables $x$ in $\lambda x\,\psi$ or
$\iota x\,\varphi$ to occur freely in the body, generalizing the presentation and ensuring uniform
admissibility of derived formulas in interpolation).
-/

public section

namespace Papers.arxiv_2412_01484

universe u v w

/-! ### Atomic Expressions -/

/-- Atomic object expressions: free object variables (`fvar`), rigid individual constants (`cons`),
and bound object variables (`bvar`). -/
inductive ObjAtom (Cons : Type v) : Type v
  | fvar (a : ℕ) : ObjAtom Cons
  | cons (c : Cons) : ObjAtom Cons
  | bvar (x : ℕ) : ObjAtom Cons
  deriving DecidableEq

namespace ObjAtom

variable {Cons : Type v}

/-- Whether an `ObjAtom` is a free variable or individual constant (not a bound variable). -/
def isFreeOrCons : ObjAtom Cons → Bool
  | .fvar _ | .cons _ => true
  | .bvar _ => false

@[simp] lemma isFreeOrCons_fvar (a : ℕ) : (fvar a : ObjAtom Cons).isFreeOrCons = true := by rfl
@[simp] lemma isFreeOrCons_cons (c : Cons) : (cons c).isFreeOrCons = true := by rfl
@[simp] lemma isFreeOrCons_bvar (x : ℕ) : (bvar x : ObjAtom Cons).isFreeOrCons = false := by rfl

/-- Free variable indices occurring in an `ObjAtom`. -/
def fvarSet : ObjAtom Cons → Set ℕ
  | .fvar a => {a}
  | .cons _ | .bvar _ => ∅

/-- Individual constants occurring in an `ObjAtom`. -/
def consSet : ObjAtom Cons → Set Cons
  | .cons c => {c}
  | .fvar _ | .bvar _ => ∅

/-- Bound variable indices occurring in an `ObjAtom`. -/
def bvarSet : ObjAtom Cons → Set ℕ
  | .bvar x => {x}
  | .fvar _ | .cons _ => ∅

@[simp] lemma fvarSet_fvar (a : ℕ) : (fvar a : ObjAtom Cons).fvarSet = {a} := by rfl
@[simp] lemma fvarSet_cons (c : Cons) : (cons c).fvarSet = ∅ := by rfl
@[simp] lemma fvarSet_bvar (x : ℕ) : (bvar x : ObjAtom Cons).fvarSet = ∅ := by rfl
@[simp] lemma consSet_fvar (a : ℕ) : (fvar a : ObjAtom Cons).consSet = ∅ := by rfl
@[simp] lemma consSet_cons (c : Cons) : (cons c).consSet = {c} := by rfl
@[simp] lemma consSet_bvar (x : ℕ) : (bvar x : ObjAtom Cons).consSet = ∅ := by rfl
@[simp] lemma bvarSet_fvar (a : ℕ) : (fvar a : ObjAtom Cons).bvarSet = ∅ := by rfl
@[simp] lemma bvarSet_cons (c : Cons) : (cons c).bvarSet = ∅ := by rfl
@[simp] lemma bvarSet_bvar (x : ℕ) : (bvar x : ObjAtom Cons).bvarSet = {x} := by rfl

/-- Substitute bound variable `x` with `η` inside an `ObjAtom`. -/
def substBVar (a : ObjAtom Cons) (x : ℕ) (η : ObjAtom Cons) : ObjAtom Cons :=
  match a with
  | .bvar y => if y = x then η else .bvar y
  | _ => a

@[simp] lemma substBVar_bvar_self (x : ℕ) (η : ObjAtom Cons) :
    (bvar x).substBVar x η = η := by simp [substBVar]

@[simp] lemma substBVar_bvar_of_ne {x y : ℕ} (h : y ≠ x) (η : ObjAtom Cons) :
    (bvar y).substBVar x η = .bvar y := by simp [substBVar, h]

@[simp] lemma substBVar_fvar (a x : ℕ) (η : ObjAtom Cons) :
    (fvar a).substBVar x η = .fvar a := by rfl

@[simp] lemma substBVar_cons (c : Cons) (x : ℕ) (η : ObjAtom Cons) :
    (cons c).substBVar x η = .cons c := by rfl

/-- Replace occurrences of `src` by `tgt` inside an `ObjAtom`. -/
def replace [DecidableEq Cons] (a src tgt : ObjAtom Cons) : ObjAtom Cons :=
  if a = src then tgt else a

@[simp] lemma replace_self [DecidableEq Cons] (src tgt : ObjAtom Cons) :
    src.replace src tgt = tgt := by simp [replace]

@[simp] lemma replace_of_ne [DecidableEq Cons] {a src tgt : ObjAtom Cons} (h : a ≠ src) :
    a.replace src tgt = a := by simp [replace, h]

end ObjAtom

/-- Atomic temporal expressions: tense variables (`tvar`) and nominals (`nom`). -/
inductive TenseAtom (Nom : Type w) : Type w
  | tvar (x : ℕ) : TenseAtom Nom
  | nom (j : Nom) : TenseAtom Nom
  deriving DecidableEq

namespace TenseAtom

variable {Nom : Type w}

/-- Tense variable indices occurring in a `TenseAtom`. -/
def tvarSet : TenseAtom Nom → Set ℕ
  | .tvar x => {x}
  | .nom _ => ∅

/-- Nominals occurring in a `TenseAtom`. -/
def nomSet : TenseAtom Nom → Set Nom
  | .nom j => {j}
  | .tvar _ => ∅

@[simp] lemma tvarSet_tvar (x : ℕ) : (tvar x : TenseAtom Nom).tvarSet = {x} := by rfl
@[simp] lemma tvarSet_nom (j : Nom) : (nom j).tvarSet = ∅ := by rfl
@[simp] lemma nomSet_tvar (x : ℕ) : (tvar x : TenseAtom Nom).nomSet = ∅ := by rfl
@[simp] lemma nomSet_nom (j : Nom) : (nom j).nomSet = {j} := by rfl

/-- Substitute tense variable `x` with `ξ` inside a `TenseAtom`. -/
def substTVar (a : TenseAtom Nom) (x : ℕ) (ξ : TenseAtom Nom) : TenseAtom Nom :=
  match a with
  | .tvar y => if y = x then ξ else .tvar y
  | .nom j => .nom j

@[simp] lemma substTVar_tvar_self (x : ℕ) (ξ : TenseAtom Nom) :
    (tvar x).substTVar x ξ = ξ := by simp [substTVar]

@[simp] lemma substTVar_tvar_of_ne {x y : ℕ} (h : y ≠ x) (ξ : TenseAtom Nom) :
    (tvar y).substTVar x ξ = .tvar y := by simp [substTVar, h]

@[simp] lemma substTVar_nom (j : Nom) (x : ℕ) (ξ : TenseAtom Nom) :
    (nom j).substTVar x ξ = .nom j := by rfl

/-- Replace nominal `j` with `ξ` inside a `TenseAtom`. -/
def substNom [DecidableEq Nom] (a : TenseAtom Nom) (j : Nom) (ξ : TenseAtom Nom) :
    TenseAtom Nom :=
  match a with
  | .nom k => if k = j then ξ else .nom k
  | .tvar x => .tvar x

@[simp] lemma substNom_nom_self [DecidableEq Nom] (j : Nom) (ξ : TenseAtom Nom) :
    (nom j).substNom j ξ = ξ := by simp [substNom]

@[simp] lemma substNom_nom_of_ne [DecidableEq Nom] {j k : Nom} (h : k ≠ j) (ξ : TenseAtom Nom) :
    (nom k).substNom j ξ = .nom k := by simp [substNom, h]

@[simp] lemma substNom_tvar [DecidableEq Nom] (x : ℕ) (j : Nom) (ξ : TenseAtom Nom) :
    (tvar x).substNom j ξ = .tvar x := by rfl

end TenseAtom

/-! ### Formulas and Terms of $\mathsf{FOHL}^{\mathsf{F,P}}_{\lambda,\iota}$ -/

/-- Formulas (`FOR`) of first-order hybrid tense logic with predicate abstracts and object/tensal
definite descriptions. Atomic arguments to $\lambda$-abstracts and $@$-operators are separated from
definite-description arguments so structural recursion and complexity induction stay single-sorted.
-/
inductive Form (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) : Type (max u v w)
  | bot : Form Pred Cons Nom
  | pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) : Form Pred Cons Nom
  | eq (η₁ η₂ : ObjAtom Cons) : Form Pred Cons Nom
  | tenseAtom (ξ : TenseAtom Nom) : Form Pred Cons Nom
  | tenseIota (x : ℕ) (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | neg (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | and (φ ψ : Form Pred Cons Nom) : Form Pred Cons Nom
  | future (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | past (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | ex (x : ℕ) (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | lambdaAtom (x : ℕ) (ψ : Form Pred Cons Nom) (η : ObjAtom Cons) : Form Pred Cons Nom
  | lambdaIota (x : ℕ) (ψ : Form Pred Cons Nom) (y : ℕ) (φ : Form Pred Cons Nom) :
      Form Pred Cons Nom
  | atAtom (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | atIota (x : ℕ) (θ φ : Form Pred Cons Nom) : Form Pred Cons Nom
  | down (x : ℕ) (φ : Form Pred Cons Nom) : Form Pred Cons Nom

/-- Object terms (`TERM`): atomic object expressions or object definite descriptions
$\iota x\,\varphi$. -/
inductive ObjTerm (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) : Type (max u v w)
  | atom (η : ObjAtom Cons) : ObjTerm Pred Cons Nom
  | iota (x : ℕ) (φ : Form Pred Cons Nom) : ObjTerm Pred Cons Nom

/-- Temporal terms (`TFOR`): atomic temporal expressions or tensal definite descriptions
$\iota \mathbf{x}\,\varphi$. -/
inductive TenseTerm (Pred : ℕ → Type u) (Cons : Type v) (Nom : Type w) : Type (max u v w)
  | atom (ξ : TenseAtom Nom) : TenseTerm Pred Cons Nom
  | iota (x : ℕ) (φ : Form Pred Cons Nom) : TenseTerm Pred Cons Nom

namespace Form

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

instance instInhabited : Inhabited (Form Pred Cons Nom) := ⟨.bot⟩

/-- Apply a predicate abstract $(\lambda x\,\psi)$ to an arbitrary object term $\xi$. -/
def lambdaTerm (x : ℕ) (ψ : Form Pred Cons Nom) :
    ObjTerm Pred Cons Nom → Form Pred Cons Nom
  | .atom η => .lambdaAtom x ψ η
  | .iota y φ => .lambdaIota x ψ y φ

/-- Lift a temporal term $\bm{\xi} \in \mathsf{TFOR}$ to a standalone formula. -/
def ofTenseTerm : TenseTerm Pred Cons Nom → Form Pred Cons Nom
  | .atom ξ => .tenseAtom ξ
  | .iota x φ => .tenseIota x φ

/-- Satisfaction operator $@_{\bm{\xi}} \varphi$ for an arbitrary temporal term $\bm{\xi}$. -/
def atTerm : TenseTerm Pred Cons Nom → Form Pred Cons Nom → Form Pred Cons Nom
  | .atom ξ, φ => .atAtom ξ φ
  | .iota x θ, φ => .atIota x θ φ

@[simp] lemma lambdaTerm_atom (x : ℕ) (ψ : Form Pred Cons Nom) (η : ObjAtom Cons) :
    lambdaTerm x ψ (.atom η) = .lambdaAtom x ψ η := by rfl

@[simp] lemma lambdaTerm_iota (x y : ℕ) (ψ φ : Form Pred Cons Nom) :
    lambdaTerm x ψ (.iota y φ) = .lambdaIota x ψ y φ := by rfl

@[simp] lemma ofTenseTerm_atom (ξ : TenseAtom Nom) :
    ofTenseTerm (.atom ξ : TenseTerm Pred Cons Nom) = .tenseAtom ξ := by rfl

@[simp] lemma ofTenseTerm_iota (x : ℕ) (φ : Form Pred Cons Nom) :
    ofTenseTerm (.iota x φ) = .tenseIota x φ := by rfl

@[simp] lemma atTerm_atom (ξ : TenseAtom Nom) (φ : Form Pred Cons Nom) :
    atTerm (.atom ξ) φ = .atAtom ξ φ := by rfl

@[simp] lemma atTerm_iota (x : ℕ) (θ φ : Form Pred Cons Nom) :
    atTerm (.iota x θ) φ = .atIota x θ φ := by rfl

/-- Shorthand for nominal-headed satisfaction formula $@_{\mathbf{j}} \varphi$. -/
abbrev atNom (j : Nom) (φ : Form Pred Cons Nom) : Form Pred Cons Nom :=
  .atAtom (.nom j) φ

/-- Shorthand for inequality $\eta_1 \neq \eta_2 \coloneqq \neg(\eta_1 = \eta_2)$. -/
def neq (η₁ η₂ : ObjAtom Cons) : Form Pred Cons Nom := .neg (.eq η₁ η₂)

/-- Verum $\top \coloneqq \neg \bot$. -/
def top : Form Pred Cons Nom := .neg .bot

/-- Disjunction $\varphi \lor \psi \coloneqq \neg(\neg \varphi \land \neg \psi)$. -/
def or (φ ψ : Form Pred Cons Nom) : Form Pred Cons Nom := .neg (.and (.neg φ) (.neg ψ))

/-- Implication $\varphi \to \psi \coloneqq (\neg \varphi) \lor \psi$. -/
def imp (φ ψ : Form Pred Cons Nom) : Form Pred Cons Nom := or (.neg φ) ψ

/-- Bi-implication $\varphi \leftrightarrow \psi \coloneqq
$(\varphi \to \psi) \land (\psi \to \varphi)$. -/
def iff (φ ψ : Form Pred Cons Nom) : Form Pred Cons Nom := .and (imp φ ψ) (imp ψ φ)

/-- Universal object quantifier $\forall x\,\varphi \coloneqq \neg \exists x\,\neg \varphi$. -/
def all (x : ℕ) (φ : Form Pred Cons Nom) : Form Pred Cons Nom := .neg (.ex x (.neg φ))

/-- Always-in-the-future modality $\mathsf{G}\varphi \coloneqq \neg\mathsf{F}\neg\varphi$. -/
def going (φ : Form Pred Cons Nom) : Form Pred Cons Nom := .neg (.future (.neg φ))

/-- Always-in-the-past modality $\mathsf{H}\varphi \coloneqq \neg\mathsf{P}\neg\varphi$. -/
def has (φ : Form Pred Cons Nom) : Form Pred Cons Nom := .neg (.past (.neg φ))

lemma neq_def (η₁ η₂ : ObjAtom Cons) :
    (neq η₁ η₂ : Form Pred Cons Nom) = .neg (.eq η₁ η₂) := by rfl
lemma top_def : (top : Form Pred Cons Nom) = .neg .bot := by rfl
lemma or_def (φ ψ : Form Pred Cons Nom) : or φ ψ = .neg (.and (.neg φ) (.neg ψ)) := by rfl
lemma imp_def (φ ψ : Form Pred Cons Nom) : imp φ ψ = or (.neg φ) ψ := by rfl
lemma iff_def (φ ψ : Form Pred Cons Nom) : iff φ ψ = .and (imp φ ψ) (imp ψ φ) := by rfl
lemma all_def (x : ℕ) (φ : Form Pred Cons Nom) : all x φ = .neg (.ex x (.neg φ)) := by rfl
lemma going_def (φ : Form Pred Cons Nom) : going φ = .neg (.future (.neg φ)) := by rfl
lemma has_def (φ : Form Pred Cons Nom) : has φ = .neg (.past (.neg φ)) := by rfl

/-! ### Structural Complexity Measure -/

/-- Structural complexity measure on `Form`, invariant under atomic variable/constant
substitutions and strictly decreasing under every tableau decomposition step. -/
def size : Form Pred Cons Nom → ℕ
  | .bot | .pred _ _ | .eq _ _ | .tenseAtom _ => 0
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .ex _ φ | .lambdaAtom _ φ _
  | .atAtom _ φ | .down _ φ => φ.size + 1
  | .and φ ψ | .lambdaIota _ φ _ ψ => φ.size + ψ.size + 1
  | .atIota _ θ φ => θ.size + φ.size + 2

section SizeSimp

variable (x y : ℕ) (η η₁ η₂ : ObjAtom Cons) (ξ : TenseAtom Nom) (θ φ ψ : Form Pred Cons Nom)

@[simp] lemma size_bot : (bot : Form Pred Cons Nom).size = 0 := by rfl
@[simp] lemma size_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).size = 0 := by rfl
@[simp] lemma size_eq : (eq η₁ η₂ : Form Pred Cons Nom).size = 0 := by rfl
@[simp] lemma size_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).size = 0 := by rfl
@[simp] lemma size_tenseIota : (tenseIota x φ).size = φ.size + 1 := by rfl
@[simp] lemma size_neg : (neg φ).size = φ.size + 1 := by rfl
@[simp] lemma size_and : (and φ ψ).size = φ.size + ψ.size + 1 := by rfl
@[simp] lemma size_future : (future φ).size = φ.size + 1 := by rfl
@[simp] lemma size_past : (past φ).size = φ.size + 1 := by rfl
@[simp] lemma size_ex : (ex x φ).size = φ.size + 1 := by rfl
@[simp] lemma size_lambdaAtom : (lambdaAtom x ψ η).size = ψ.size + 1 := by rfl
@[simp] lemma size_lambdaIota : (lambdaIota x ψ y φ).size = ψ.size + φ.size + 1 := by rfl
@[simp] lemma size_atAtom : (atAtom ξ φ).size = φ.size + 1 := by rfl
@[simp] lemma size_atIota : (atIota x θ φ).size = θ.size + φ.size + 2 := by rfl
@[simp] lemma size_down : (down x φ).size = φ.size + 1 := by rfl

end SizeSimp

lemma size_tenseIota_lt_atIota (x : ℕ) (θ φ : Form Pred Cons Nom) :
    (tenseIota x θ).size < (atIota x θ φ).size := by simp; omega

/-! ### Variable and Non-Logical Symbol Occurrence Sets -/

/-- Free bound-object variables (`BVAR`) occurring in a formula. -/
def freeBVars : Form Pred Cons Nom → Set ℕ
  | .bot | .tenseAtom _ => ∅
  | .pred _ args => ⋃ i, (args i).bvarSet
  | .eq η₁ η₂ => η₁.bvarSet ∪ η₂.bvarSet
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .atAtom _ φ | .down _ φ => φ.freeBVars
  | .and φ ψ | .atIota _ φ ψ => φ.freeBVars ∪ ψ.freeBVars
  | .ex x φ => φ.freeBVars \ {x}
  | .lambdaAtom x ψ η => (ψ.freeBVars \ {x}) ∪ η.bvarSet
  | .lambdaIota x ψ y φ => (ψ.freeBVars \ {x}) ∪ (φ.freeBVars \ {y})

/-- All bound-object variable indices (`BVAR`, free or bound) occurring in a formula. -/
def allBVars : Form Pred Cons Nom → Set ℕ
  | .bot | .tenseAtom _ => ∅
  | .pred _ args => ⋃ i, (args i).bvarSet
  | .eq η₁ η₂ => η₁.bvarSet ∪ η₂.bvarSet
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .atAtom _ φ | .down _ φ => φ.allBVars
  | .and φ ψ | .atIota _ φ ψ => φ.allBVars ∪ ψ.allBVars
  | .ex x φ => insert x φ.allBVars
  | .lambdaAtom x ψ η => insert x (ψ.allBVars ∪ η.bvarSet)
  | .lambdaIota x ψ y φ => insert x (insert y (ψ.allBVars ∪ φ.allBVars))

/-- Free tense variables (`TVAR`) occurring in a formula. -/
def freeTVars : Form Pred Cons Nom → Set ℕ
  | .bot | .pred _ _ | .eq _ _ => ∅
  | .tenseAtom ξ => ξ.tvarSet
  | .tenseIota x φ | .down x φ => φ.freeTVars \ {x}
  | .neg φ | .future φ | .past φ | .ex _ φ | .lambdaAtom _ φ _ => φ.freeTVars
  | .and φ ψ | .lambdaIota _ φ _ ψ => φ.freeTVars ∪ ψ.freeTVars
  | .atAtom ξ φ => ξ.tvarSet ∪ φ.freeTVars
  | .atIota x θ φ => (θ.freeTVars \ {x}) ∪ φ.freeTVars

/-- All tense variable indices (`TVAR`, free or bound) occurring in a formula. -/
def allTVars : Form Pred Cons Nom → Set ℕ
  | .bot | .pred _ _ | .eq _ _ => ∅
  | .tenseAtom ξ => ξ.tvarSet
  | .tenseIota x φ | .down x φ => insert x φ.allTVars
  | .neg φ | .future φ | .past φ | .ex _ φ | .lambdaAtom _ φ _ => φ.allTVars
  | .and φ ψ | .lambdaIota _ φ _ ψ => φ.allTVars ∪ ψ.allTVars
  | .atAtom ξ φ => ξ.tvarSet ∪ φ.allTVars
  | .atIota x θ φ => insert x (θ.allTVars ∪ φ.allTVars)

/-- Free object variables (`FVAR`) occurring in a formula. -/
def fvars : Form Pred Cons Nom → Set ℕ
  | .bot | .tenseAtom _ => ∅
  | .pred _ args => ⋃ i, (args i).fvarSet
  | .eq η₁ η₂ => η₁.fvarSet ∪ η₂.fvarSet
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .ex _ φ | .atAtom _ φ | .down _ φ => φ.fvars
  | .and φ ψ | .lambdaIota _ φ _ ψ | .atIota _ φ ψ => φ.fvars ∪ ψ.fvars
  | .lambdaAtom _ ψ η => ψ.fvars ∪ η.fvarSet

/-- Individual constants (`CONS`) occurring in a formula. -/
def consSet : Form Pred Cons Nom → Set Cons
  | .bot | .tenseAtom _ => ∅
  | .pred _ args => ⋃ i, (args i).consSet
  | .eq η₁ η₂ => η₁.consSet ∪ η₂.consSet
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .ex _ φ | .atAtom _ φ | .down _ φ =>
    φ.consSet
  | .and φ ψ | .lambdaIota _ φ _ ψ | .atIota _ φ ψ => φ.consSet ∪ ψ.consSet
  | .lambdaAtom _ ψ η => ψ.consSet ∪ η.consSet

/-- Nominals (`NOM`) occurring in a formula. -/
def noms : Form Pred Cons Nom → Set Nom
  | .bot | .pred _ _ | .eq _ _ => ∅
  | .tenseAtom ξ => ξ.nomSet
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .ex _ φ | .lambdaAtom _ φ _ | .down _ φ =>
    φ.noms
  | .and φ ψ | .lambdaIota _ φ _ ψ | .atIota _ φ ψ => φ.noms ∪ ψ.noms
  | .atAtom ξ φ => ξ.nomSet ∪ φ.noms

/-- Predicate symbols (`PRED`) occurring in a formula. -/
def preds : Form Pred Cons Nom → Set (Σ n, Pred n)
  | .bot | .eq _ _ | .tenseAtom _ => ∅
  | .pred P _ => {⟨_, P⟩}
  | .tenseIota _ φ | .neg φ | .future φ | .past φ | .ex _ φ | .lambdaAtom _ φ _
  | .atAtom _ φ | .down _ φ => φ.preds
  | .and φ ψ | .lambdaIota _ φ _ ψ | .atIota _ φ ψ => φ.preds ∪ ψ.preds

section OccurrenceSimp

variable (x y : ℕ) (η η₁ η₂ : ObjAtom Cons) (ξ : TenseAtom Nom) (θ φ ψ : Form Pred Cons Nom)

@[simp] lemma freeBVars_bot : (bot : Form Pred Cons Nom).freeBVars = ∅ := by rfl
@[simp] lemma freeBVars_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).freeBVars = ⋃ i, (args i).bvarSet := by rfl
@[simp] lemma freeBVars_eq : (eq η₁ η₂ : Form Pred Cons Nom).freeBVars = η₁.bvarSet ∪ η₂.bvarSet :=
  by rfl
@[simp] lemma freeBVars_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).freeBVars = ∅ := by rfl
@[simp] lemma freeBVars_tenseIota : (tenseIota x φ).freeBVars = φ.freeBVars := by rfl
@[simp] lemma freeBVars_neg : (neg φ).freeBVars = φ.freeBVars := by rfl
@[simp] lemma freeBVars_and : (and φ ψ).freeBVars = φ.freeBVars ∪ ψ.freeBVars := by rfl
@[simp] lemma freeBVars_future : (future φ).freeBVars = φ.freeBVars := by rfl
@[simp] lemma freeBVars_past : (past φ).freeBVars = φ.freeBVars := by rfl
@[simp] lemma freeBVars_ex : (ex x φ).freeBVars = φ.freeBVars \ {x} := by rfl
@[simp] lemma freeBVars_lambdaAtom :
    (lambdaAtom x ψ η).freeBVars = (ψ.freeBVars \ {x}) ∪ η.bvarSet := by rfl
@[simp] lemma freeBVars_lambdaIota :
    (lambdaIota x ψ y φ).freeBVars = (ψ.freeBVars \ {x}) ∪ (φ.freeBVars \ {y}) := by rfl
@[simp] lemma freeBVars_atAtom : (atAtom ξ φ).freeBVars = φ.freeBVars := by rfl
@[simp] lemma freeBVars_atIota : (atIota x θ φ).freeBVars = θ.freeBVars ∪ φ.freeBVars := by rfl
@[simp] lemma freeBVars_down : (down x φ).freeBVars = φ.freeBVars := by rfl

@[simp] lemma allBVars_bot : (bot : Form Pred Cons Nom).allBVars = ∅ := by rfl
@[simp] lemma allBVars_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).allBVars = ⋃ i, (args i).bvarSet := by rfl
@[simp] lemma allBVars_eq : (eq η₁ η₂ : Form Pred Cons Nom).allBVars = η₁.bvarSet ∪ η₂.bvarSet :=
  by rfl
@[simp] lemma allBVars_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).allBVars = ∅ := by rfl
@[simp] lemma allBVars_tenseIota : (tenseIota x φ).allBVars = φ.allBVars := by rfl
@[simp] lemma allBVars_neg : (neg φ).allBVars = φ.allBVars := by rfl
@[simp] lemma allBVars_and : (and φ ψ).allBVars = φ.allBVars ∪ ψ.allBVars := by rfl
@[simp] lemma allBVars_future : (future φ).allBVars = φ.allBVars := by rfl
@[simp] lemma allBVars_past : (past φ).allBVars = φ.allBVars := by rfl
@[simp] lemma allBVars_ex : (ex x φ).allBVars = insert x φ.allBVars := by rfl
@[simp] lemma allBVars_lambdaAtom :
    (lambdaAtom x ψ η).allBVars = insert x (ψ.allBVars ∪ η.bvarSet) := by rfl
@[simp] lemma allBVars_lambdaIota :
    (lambdaIota x ψ y φ).allBVars = insert x (insert y (ψ.allBVars ∪ φ.allBVars)) := by rfl
@[simp] lemma allBVars_atAtom : (atAtom ξ φ).allBVars = φ.allBVars := by rfl
@[simp] lemma allBVars_atIota : (atIota x θ φ).allBVars = θ.allBVars ∪ φ.allBVars := by rfl
@[simp] lemma allBVars_down : (down x φ).allBVars = φ.allBVars := by rfl

@[simp] lemma freeTVars_bot : (bot : Form Pred Cons Nom).freeTVars = ∅ := by rfl
@[simp] lemma freeTVars_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).freeTVars = ∅ := by rfl
@[simp] lemma freeTVars_eq : (eq η₁ η₂ : Form Pred Cons Nom).freeTVars = ∅ := by rfl
@[simp] lemma freeTVars_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).freeTVars = ξ.tvarSet :=
  by rfl
@[simp] lemma freeTVars_tenseIota : (tenseIota x φ).freeTVars = φ.freeTVars \ {x} := by rfl
@[simp] lemma freeTVars_neg : (neg φ).freeTVars = φ.freeTVars := by rfl
@[simp] lemma freeTVars_and : (and φ ψ).freeTVars = φ.freeTVars ∪ ψ.freeTVars := by rfl
@[simp] lemma freeTVars_future : (future φ).freeTVars = φ.freeTVars := by rfl
@[simp] lemma freeTVars_past : (past φ).freeTVars = φ.freeTVars := by rfl
@[simp] lemma freeTVars_ex : (ex x φ).freeTVars = φ.freeTVars := by rfl
@[simp] lemma freeTVars_lambdaAtom : (lambdaAtom x ψ η).freeTVars = ψ.freeTVars := by rfl
@[simp] lemma freeTVars_lambdaIota :
    (lambdaIota x ψ y φ).freeTVars = ψ.freeTVars ∪ φ.freeTVars := by rfl
@[simp] lemma freeTVars_atAtom : (atAtom ξ φ).freeTVars = ξ.tvarSet ∪ φ.freeTVars := by rfl
@[simp] lemma freeTVars_atIota :
    (atIota x θ φ).freeTVars = (θ.freeTVars \ {x}) ∪ φ.freeTVars := by rfl
@[simp] lemma freeTVars_down : (down x φ).freeTVars = φ.freeTVars \ {x} := by rfl

@[simp] lemma allTVars_bot : (bot : Form Pred Cons Nom).allTVars = ∅ := by rfl
@[simp] lemma allTVars_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).allTVars = ∅ := by rfl
@[simp] lemma allTVars_eq : (eq η₁ η₂ : Form Pred Cons Nom).allTVars = ∅ := by rfl
@[simp] lemma allTVars_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).allTVars = ξ.tvarSet := by rfl
@[simp] lemma allTVars_tenseIota : (tenseIota x φ).allTVars = insert x φ.allTVars := by rfl
@[simp] lemma allTVars_neg : (neg φ).allTVars = φ.allTVars := by rfl
@[simp] lemma allTVars_and : (and φ ψ).allTVars = φ.allTVars ∪ ψ.allTVars := by rfl
@[simp] lemma allTVars_future : (future φ).allTVars = φ.allTVars := by rfl
@[simp] lemma allTVars_past : (past φ).allTVars = φ.allTVars := by rfl
@[simp] lemma allTVars_ex : (ex x φ).allTVars = φ.allTVars := by rfl
@[simp] lemma allTVars_lambdaAtom : (lambdaAtom x ψ η).allTVars = ψ.allTVars := by rfl
@[simp] lemma allTVars_lambdaIota : (lambdaIota x ψ y φ).allTVars = ψ.allTVars ∪ φ.allTVars :=
  by rfl
@[simp] lemma allTVars_atAtom : (atAtom ξ φ).allTVars = ξ.tvarSet ∪ φ.allTVars := by rfl
@[simp] lemma allTVars_atIota :
    (atIota x θ φ).allTVars = insert x (θ.allTVars ∪ φ.allTVars) := by rfl
@[simp] lemma allTVars_down : (down x φ).allTVars = insert x φ.allTVars := by rfl

@[simp] lemma fvars_bot : (bot : Form Pred Cons Nom).fvars = ∅ := by rfl
@[simp] lemma fvars_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).fvars = ⋃ i, (args i).fvarSet := by rfl
@[simp] lemma fvars_eq : (eq η₁ η₂ : Form Pred Cons Nom).fvars = η₁.fvarSet ∪ η₂.fvarSet := by rfl
@[simp] lemma fvars_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).fvars = ∅ := by rfl
@[simp] lemma fvars_tenseIota : (tenseIota x φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_neg : (neg φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_and : (and φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl
@[simp] lemma fvars_future : (future φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_past : (past φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_ex : (ex x φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_lambdaAtom : (lambdaAtom x ψ η).fvars = ψ.fvars ∪ η.fvarSet := by rfl
@[simp] lemma fvars_lambdaIota : (lambdaIota x ψ y φ).fvars = ψ.fvars ∪ φ.fvars := by rfl
@[simp] lemma fvars_atAtom : (atAtom ξ φ).fvars = φ.fvars := by rfl
@[simp] lemma fvars_atIota : (atIota x θ φ).fvars = θ.fvars ∪ φ.fvars := by rfl
@[simp] lemma fvars_down : (down x φ).fvars = φ.fvars := by rfl

@[simp] lemma consSet_bot : (bot : Form Pred Cons Nom).consSet = ∅ := by rfl
@[simp] lemma consSet_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).consSet = ⋃ i, (args i).consSet := by rfl
@[simp] lemma consSet_eq : (eq η₁ η₂ : Form Pred Cons Nom).consSet = η₁.consSet ∪ η₂.consSet :=
  by rfl
@[simp] lemma consSet_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).consSet = ∅ := by rfl
@[simp] lemma consSet_tenseIota : (tenseIota x φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_neg : (neg φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_and : (and φ ψ).consSet = φ.consSet ∪ ψ.consSet := by rfl
@[simp] lemma consSet_future : (future φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_past : (past φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_ex : (ex x φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_lambdaAtom : (lambdaAtom x ψ η).consSet = ψ.consSet ∪ η.consSet := by rfl
@[simp] lemma consSet_lambdaIota : (lambdaIota x ψ y φ).consSet = ψ.consSet ∪ φ.consSet := by rfl
@[simp] lemma consSet_atAtom : (atAtom ξ φ).consSet = φ.consSet := by rfl
@[simp] lemma consSet_atIota : (atIota x θ φ).consSet = θ.consSet ∪ φ.consSet := by rfl
@[simp] lemma consSet_down : (down x φ).consSet = φ.consSet := by rfl

@[simp] lemma noms_bot : (bot : Form Pred Cons Nom).noms = ∅ := by rfl
@[simp] lemma noms_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).noms = ∅ := by rfl
@[simp] lemma noms_eq : (eq η₁ η₂ : Form Pred Cons Nom).noms = ∅ := by rfl
@[simp] lemma noms_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).noms = ξ.nomSet := by rfl
@[simp] lemma noms_tenseIota : (tenseIota x φ).noms = φ.noms := by rfl
@[simp] lemma noms_neg : (neg φ).noms = φ.noms := by rfl
@[simp] lemma noms_and : (and φ ψ).noms = φ.noms ∪ ψ.noms := by rfl
@[simp] lemma noms_future : (future φ).noms = φ.noms := by rfl
@[simp] lemma noms_past : (past φ).noms = φ.noms := by rfl
@[simp] lemma noms_ex : (ex x φ).noms = φ.noms := by rfl
@[simp] lemma noms_lambdaAtom : (lambdaAtom x ψ η).noms = ψ.noms := by rfl
@[simp] lemma noms_lambdaIota : (lambdaIota x ψ y φ).noms = ψ.noms ∪ φ.noms := by rfl
@[simp] lemma noms_atAtom : (atAtom ξ φ).noms = ξ.nomSet ∪ φ.noms := by rfl
@[simp] lemma noms_atIota : (atIota x θ φ).noms = θ.noms ∪ φ.noms := by rfl
@[simp] lemma noms_down : (down x φ).noms = φ.noms := by rfl

@[simp] lemma preds_bot : (bot : Form Pred Cons Nom).preds = ∅ := by rfl
@[simp] lemma preds_pred {n : ℕ} (P : Pred n) (args : Fin n → ObjAtom Cons) :
    (pred P args : Form Pred Cons Nom).preds = {⟨_, P⟩} := by rfl
@[simp] lemma preds_eq : (eq η₁ η₂ : Form Pred Cons Nom).preds = ∅ := by rfl
@[simp] lemma preds_tenseAtom : (tenseAtom ξ : Form Pred Cons Nom).preds = ∅ := by rfl
@[simp] lemma preds_tenseIota : (tenseIota x φ).preds = φ.preds := by rfl
@[simp] lemma preds_neg : (neg φ).preds = φ.preds := by rfl
@[simp] lemma preds_and : (and φ ψ).preds = φ.preds ∪ ψ.preds := by rfl
@[simp] lemma preds_future : (future φ).preds = φ.preds := by rfl
@[simp] lemma preds_past : (past φ).preds = φ.preds := by rfl
@[simp] lemma preds_ex : (ex x φ).preds = φ.preds := by rfl
@[simp] lemma preds_lambdaAtom : (lambdaAtom x ψ η).preds = ψ.preds := by rfl
@[simp] lemma preds_lambdaIota : (lambdaIota x ψ y φ).preds = ψ.preds ∪ φ.preds := by rfl
@[simp] lemma preds_atAtom : (atAtom ξ φ).preds = φ.preds := by rfl
@[simp] lemma preds_atIota : (atIota x θ φ).preds = θ.preds ∪ φ.preds := by rfl
@[simp] lemma preds_down : (down x φ).preds = φ.preds := by rfl

@[simp] lemma freeBVars_neq :
    (neq η₁ η₂ : Form Pred Cons Nom).freeBVars = η₁.bvarSet ∪ η₂.bvarSet := by rfl
@[simp] lemma freeTVars_neq : (neq η₁ η₂ : Form Pred Cons Nom).freeTVars = ∅ := by rfl
@[simp] lemma fvars_neq : (neq η₁ η₂ : Form Pred Cons Nom).fvars = η₁.fvarSet ∪ η₂.fvarSet := by rfl
@[simp] lemma consSet_neq : (neq η₁ η₂ : Form Pred Cons Nom).consSet = η₁.consSet ∪ η₂.consSet :=
  by rfl
@[simp] lemma noms_neq : (neq η₁ η₂ : Form Pred Cons Nom).noms = ∅ := by rfl
@[simp] lemma preds_neq : (neq η₁ η₂ : Form Pred Cons Nom).preds = ∅ := by rfl

@[simp] lemma freeBVars_top : (top : Form Pred Cons Nom).freeBVars = ∅ := by rfl
@[simp] lemma freeTVars_top : (top : Form Pred Cons Nom).freeTVars = ∅ := by rfl
@[simp] lemma fvars_top : (top : Form Pred Cons Nom).fvars = ∅ := by rfl
@[simp] lemma consSet_top : (top : Form Pred Cons Nom).consSet = ∅ := by rfl
@[simp] lemma noms_top : (top : Form Pred Cons Nom).noms = ∅ := by rfl
@[simp] lemma preds_top : (top : Form Pred Cons Nom).preds = ∅ := by rfl

@[simp] lemma freeBVars_or : (or φ ψ).freeBVars = φ.freeBVars ∪ ψ.freeBVars := by rfl
@[simp] lemma allBVars_or : (or φ ψ).allBVars = φ.allBVars ∪ ψ.allBVars := by rfl
@[simp] lemma freeTVars_or : (or φ ψ).freeTVars = φ.freeTVars ∪ ψ.freeTVars := by rfl
@[simp] lemma allTVars_or : (or φ ψ).allTVars = φ.allTVars ∪ ψ.allTVars := by rfl
@[simp] lemma fvars_or : (or φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl
@[simp] lemma consSet_or : (or φ ψ).consSet = φ.consSet ∪ ψ.consSet := by rfl
@[simp] lemma noms_or : (or φ ψ).noms = φ.noms ∪ ψ.noms := by rfl
@[simp] lemma preds_or : (or φ ψ).preds = φ.preds ∪ ψ.preds := by rfl

@[simp] lemma freeBVars_imp : (imp φ ψ).freeBVars = φ.freeBVars ∪ ψ.freeBVars := by rfl
@[simp] lemma allBVars_imp : (imp φ ψ).allBVars = φ.allBVars ∪ ψ.allBVars := by rfl
@[simp] lemma freeTVars_imp : (imp φ ψ).freeTVars = φ.freeTVars ∪ ψ.freeTVars := by rfl
@[simp] lemma allTVars_imp : (imp φ ψ).allTVars = φ.allTVars ∪ ψ.allTVars := by rfl
@[simp] lemma fvars_imp : (imp φ ψ).fvars = φ.fvars ∪ ψ.fvars := by rfl
@[simp] lemma consSet_imp : (imp φ ψ).consSet = φ.consSet ∪ ψ.consSet := by rfl
@[simp] lemma noms_imp : (imp φ ψ).noms = φ.noms ∪ ψ.noms := by rfl
@[simp] lemma preds_imp : (imp φ ψ).preds = φ.preds ∪ ψ.preds := by rfl

end OccurrenceSimp

/-- A formula has no free bound-variable or tense-variable occurrences (`BVAR`- and `TVAR`-closed).
All formulas appearing on tableau branches satisfy `NoFreeBinders`. -/
def NoFreeBinders (φ : Form Pred Cons Nom) : Prop :=
  φ.freeBVars = ∅ ∧ φ.freeTVars = ∅

/-- A sentence of $\FOHTL$ has no free `BVAR`, `TVAR`, or `FVAR` occurrences. -/
def IsSentence (φ : Form Pred Cons Nom) : Prop :=
  φ.freeBVars = ∅ ∧ φ.freeTVars = ∅ ∧ φ.fvars = ∅

@[simp] lemma noFreeBinders_iff (φ : Form Pred Cons Nom) :
    φ.NoFreeBinders ↔ φ.freeBVars = ∅ ∧ φ.freeTVars = ∅ := Iff.rfl

@[simp] lemma isSentence_iff (φ : Form Pred Cons Nom) :
    φ.IsSentence ↔ φ.freeBVars = ∅ ∧ φ.freeTVars = ∅ ∧ φ.fvars = ∅ := Iff.rfl

lemma IsSentence.noFreeBinders {φ : Form Pred Cons Nom} (h : φ.IsSentence) :
    φ.NoFreeBinders := ⟨h.1, h.2.1⟩

lemma freeBVars_subset_allBVars (φ : Form Pred Cons Nom) : φ.freeBVars ⊆ φ.allBVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => exact Set.Subset.rfl
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | ex x _ ih => exact fun y hy ↦ Set.mem_insert_of_mem x (ih hy.1)
  | lambdaAtom x _ _ ih =>
    intro y hy; rcases hy with hy | hy
    · exact Set.mem_insert_of_mem x (Set.mem_union_left _ (ih hy.1))
    · exact Set.mem_insert_of_mem x (Set.mem_union_right _ hy)
  | lambdaIota x _ y _ ih₁ ih₂ =>
    intro z hz; rcases hz with hz | hz
    · exact Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_union_left _ (ih₁ hz.1)))
    · exact Set.mem_insert_of_mem x (Set.mem_insert_of_mem y (Set.mem_union_right _ (ih₂ hz.1)))

lemma freeTVars_subset_allTVars (φ : Form Pred Cons Nom) : φ.freeTVars ⊆ φ.allTVars := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => exact Set.Subset.rfl
  | tenseIota x _ ih | down x _ ih => exact fun y hy ↦ Set.mem_insert_of_mem x (ih hy.1)
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => exact Set.union_subset_union ih₁ ih₂
  | atAtom _ _ ih => exact Set.union_subset_union_right _ ih
  | atIota x _ _ ih₁ ih₂ =>
    intro y hy; rcases hy with hy | hy
    · exact Set.mem_insert_of_mem x (Set.mem_union_left _ (ih₁ hy.1))
    · exact Set.mem_insert_of_mem x (Set.mem_union_right _ (ih₂ hy))

private lemma finite_bvarSet (η : ObjAtom Cons) : η.bvarSet.Finite := by cases η <;> simp
private lemma finite_fvarSet (η : ObjAtom Cons) : η.fvarSet.Finite := by cases η <;> simp
private lemma finite_consSet_atom (η : ObjAtom Cons) : η.consSet.Finite := by cases η <;> simp
private lemma finite_tvarSet (ξ : TenseAtom Nom) : ξ.tvarSet.Finite := by cases ξ <;> simp
private lemma finite_nomSet (ξ : TenseAtom Nom) : ξ.nomSet.Finite := by cases ξ <;> simp

/-- Every formula mentions only finitely many bound object variables. -/
lemma finite_allBVars (φ : Form Pred Cons Nom) : φ.allBVars.Finite := by
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args => exact Set.finite_iUnion fun i ↦ finite_bvarSet (args i)
  | eq η₁ η₂ => exact (finite_bvarSet η₁).union (finite_bvarSet η₂)
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | atAtom _ _ ih | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | ex x _ ih => exact ih.insert x
  | lambdaAtom x _ η ih => exact (ih.union (finite_bvarSet η)).insert x
  | lambdaIota x _ y _ ih₁ ih₂ => exact ((ih₁.union ih₂).insert y).insert x

/-- Every formula mentions only finitely many tense variables. -/
lemma finite_allTVars (φ : Form Pred Cons Nom) : φ.allTVars.Finite := by
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom ξ => exact finite_tvarSet ξ
  | tenseIota x _ ih | down x _ ih => exact ih.insert x
  | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | atAtom ξ _ ih => exact (finite_tvarSet ξ).union ih
  | atIota x _ _ ih₁ ih₂ => exact (ih₁.union ih₂).insert x

/-- Every formula mentions only finitely many free object variables. -/
lemma finite_fvars (φ : Form Pred Cons Nom) : φ.fvars.Finite := by
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args => exact Set.finite_iUnion fun i ↦ finite_fvarSet (args i)
  | eq η₁ η₂ => exact (finite_fvarSet η₁).union (finite_fvarSet η₂)
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | lambdaAtom _ _ η ih => exact ih.union (finite_fvarSet η)

/-- Every formula mentions only finitely many individual constants. -/
lemma finite_consSet (φ : Form Pred Cons Nom) : φ.consSet.Finite := by
  induction φ with
  | bot | tenseAtom _ => simp
  | pred _ args => exact Set.finite_iUnion fun i ↦ finite_consSet_atom (args i)
  | eq η₁ η₂ => exact (finite_consSet_atom η₁).union (finite_consSet_atom η₂)
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | atAtom _ _ ih
  | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | lambdaAtom _ _ η ih => exact ih.union (finite_consSet_atom η)

/-- Every formula mentions only finitely many nominals. -/
lemma finite_noms (φ : Form Pred Cons Nom) : φ.noms.Finite := by
  induction φ with
  | bot | pred _ _ | eq _ _ => simp
  | tenseAtom ξ => exact finite_nomSet ξ
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact ih₁.union ih₂
  | atAtom ξ _ ih => exact (finite_nomSet ξ).union ih

/-- Every formula mentions only finitely many predicate symbols. -/
lemma finite_preds (φ : Form Pred Cons Nom) : φ.preds.Finite := by
  induction φ with
  | bot | pred _ _ | eq _ _ | tenseAtom _ => simp
  | tenseIota _ _ ih | neg _ ih | future _ ih | past _ ih | ex _ _ ih | lambdaAtom _ _ _ ih
  | atAtom _ _ ih | down _ _ ih => exact ih
  | and _ _ ih₁ ih₂ | lambdaIota _ _ _ _ ih₁ ih₂ | atIota _ _ _ ih₁ ih₂ => exact ih₁.union ih₂

end Form

end Papers.arxiv_2412_01484
