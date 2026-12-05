module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fairouz Kamareddine, Joe Wells,
   "Intersection Types via Finite-Set Declarations", arXiv:2405.00440 (v1),
   https://arxiv.org/abs/2405.00440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00440.Syntax.LTerm
public import Papers.arxiv_2405_00440.Syntax.Term
public import Mathlib.Data.Finset.Union

import Mathlib.Data.Nat.Notation

/-!
# Restrictions, Declarations, Contexts, and `Syntax`

This module defines finite-set restrictions `Restriction` ($\rho$), declarations `Decl`
($\delta$), typing contexts `Context` ($\Delta$), restricted declarations `RDecl` ($\gamma$),
restricted contexts `RContext` ($\Gamma$), restriction extraction `rdec`, declared-variable sets
`vars`, and the syntactic-entity union `Syntax`.

## Main declarations

- `Papers.arxiv_2405_00440.Restriction`, `Papers.arxiv_2405_00440.diamond`: finite-set
  restrictions $\overline{\in}\{A_1,\dots,A_i\}$ and the null restriction $\diamond$.
- `Papers.arxiv_2405_00440.Decl`, `Papers.arxiv_2405_00440.Context`,
  `Papers.arxiv_2405_00440.Context.snoc`, `Papers.arxiv_2405_00440.Context.vars`:
  declarations $x\,\rho : A$ and typing contexts $\Delta$.
- `Papers.arxiv_2405_00440.RDecl`, `Papers.arxiv_2405_00440.RContext`,
  `Papers.arxiv_2405_00440.rdec`: restricted declarations $x\,\rho$ ($\rho \neq \diamond$),
  restriction contexts $\Gamma$, and $\mathrm{rdec}(\Delta)$.
- `Papers.arxiv_2405_00440.Syntax`: the union $\mathrm{Syntax}$ of all syntactic entities
  in the paper, with `Syntax.freeVars` and `Syntax.isClosed`.

## Source correspondence

Corresponds to `main.tex` (`\label{def:synt}`,
Figure `fig:syntaxintertype`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_00440

public section

/-- A finite-set restriction $\rho = \overline{\in}\{A_1, \dots, A_i\}$. -/
abbrev Restriction : Type := Finset Term

/-- The null restriction $\diamond = \overline{\in}\{\}$. -/
abbrev diamond : Restriction := ∅

/-- A typing declaration $\delta = x\,\rho : A$. -/
@[ext]
structure Decl : Type where
  /-- Declared variable $x$. -/
  var : Var
  /-- Finite-set restriction $\rho$ ($\diamond$ when empty). -/
  restr : Restriction
  /-- Declared type $A$. -/
  type : Term

namespace Decl

/-- Construct an unrestricted declaration $x : A = x\,\diamond : A$. -/
def ofVar (x : Var) (A : Term) : Decl := ⟨x, diamond, A⟩

/-- Variable set $\mathrm{vars}(\delta) = \{x\}$. -/
def vars (δ : Decl) : Finset Var := {δ.var}

/-- Free variables occurring in a declaration $x\,\rho : A$. -/
noncomputable def freeVars (δ : Decl) : Finset Var :=
  {δ.var} ∪ (by classical exact δ.restr.biUnion Term.freeVars) ∪ δ.type.freeVars

lemma ofVar_def (x : Var) (A : Term) : ofVar x A = ⟨x, diamond, A⟩ := by rfl

@[simp]
lemma ofVar_var (x : Var) (A : Term) : (ofVar x A).var = x := by rfl

@[simp]
lemma ofVar_restr (x : Var) (A : Term) : (ofVar x A).restr = diamond := by rfl

@[simp]
lemma ofVar_type (x : Var) (A : Term) : (ofVar x A).type = A := by rfl

@[simp]
lemma vars_def (δ : Decl) : δ.vars = {δ.var} := by rfl

end Decl

/-- A typing context $\Delta = \delta_1, \dots, \delta_k$ (outermost first, extending on the
right by `snoc`). -/
abbrev Context : Type := List Decl

namespace Context

/-- Right-extension $\Delta, \delta$. -/
def snoc (Δ : Context) (δ : Decl) : Context := Δ ++ [δ]

lemma snoc_def (Δ : Context) (δ : Decl) : Δ.snoc δ = Δ ++ [δ] := by rfl

@[simp]
lemma snoc_eq_append (Δ : Context) (δ : Decl) : Δ.snoc δ = Δ ++ [δ] := by rfl

/-- Variables declared in a context $\Delta$: $\mathrm{vars}(\Delta)$. -/
def vars (Δ : Context) : Finset Var := (Δ.map Decl.var).toFinset

@[simp]
lemma vars_nil : vars [] = ∅ := by rfl

@[simp]
lemma vars_cons (δ : Decl) (Δ : Context) :
    vars (δ :: Δ) = insert δ.var (vars Δ) := by
  simp [vars]

@[simp]
lemma vars_append (Δ₁ Δ₂ : Context) :
    vars (Δ₁ ++ Δ₂) = vars Δ₁ ∪ vars Δ₂ := by
  simp [vars]

lemma vars_snoc (Δ : Context) (δ : Decl) :
    vars (Δ.snoc δ) = insert δ.var (vars Δ) := by
  simp [vars, Finset.union_comm]

/-- Free variables occurring in a context $\Delta$. -/
noncomputable def freeVars (Δ : Context) : Finset Var :=
  (Δ.map Decl.freeVars).foldr (· ∪ ·) ∅

end Context

/-- A restricted declaration $\gamma = x\,\rho$ where $\rho \neq \diamond$. -/
@[ext]
structure RDecl : Type where
  /-- Declared variable $x$. -/
  var : Var
  /-- Nonempty finite-set restriction $\rho$. -/
  restr : Restriction
  /-- Nonemptiness witness $\rho \neq \diamond$. -/
  nonempty : restr.Nonempty

namespace RDecl

/-- Variable set $\mathrm{vars}(\gamma) = \{x\}$. -/
def vars (γ : RDecl) : Finset Var := {γ.var}

/-- Free variables occurring in a restricted declaration $x\,\rho$. -/
noncomputable def freeVars (γ : RDecl) : Finset Var :=
  {γ.var} ∪ (by classical exact γ.restr.biUnion Term.freeVars)

@[simp]
lemma vars_def (γ : RDecl) : γ.vars = {γ.var} := by rfl

end RDecl

/-- A restriction context $\Gamma = \gamma_1, \dots, \gamma_k$ (outermost first). -/
abbrev RContext : Type := List RDecl

namespace RContext

/-- Variables declared in a restriction context $\Gamma$: $\mathrm{vars}(\Gamma)$. -/
def vars (Γ : RContext) : Finset Var := (Γ.map RDecl.var).toFinset

@[simp]
lemma vars_nil : vars [] = ∅ := by rfl

@[simp]
lemma vars_cons (γ : RDecl) (Γ : RContext) :
    vars (γ :: Γ) = insert γ.var (vars Γ) := by
  simp [vars]

@[simp]
lemma vars_append (Γ₁ Γ₂ : RContext) :
    vars (Γ₁ ++ Γ₂) = vars Γ₁ ∪ vars Γ₂ := by
  simp [vars]

/-- Free variables occurring in a restriction context $\Gamma$. -/
noncomputable def freeVars (Γ : RContext) : Finset Var :=
  (Γ.map RDecl.freeVars).foldr (· ∪ ·) ∅

end RContext

/-- Restriction declarations $\mathrm{rdec}(\Delta)$ extracted from a typing context $\Delta$. -/
def rdec : Context → RContext
  | [] => []
  | δ :: Δ =>
    if h : δ.restr.Nonempty then ⟨δ.var, δ.restr, h⟩ :: rdec Δ else rdec Δ

@[simp]
lemma rdec_nil : rdec [] = [] := by rfl

@[simp]
lemma rdec_cons_empty {δ : Decl} (h : δ.restr = ∅) (Δ : Context) :
    rdec (δ :: Δ) = rdec Δ := by
  simp [rdec, h]

@[simp]
lemma rdec_cons_nonempty {δ : Decl} (h : δ.restr.Nonempty) (Δ : Context) :
    rdec (δ :: Δ) = ⟨δ.var, δ.restr, h⟩ :: rdec Δ := by
  simp [rdec, h]

@[simp]
lemma rdec_append (Δ₁ Δ₂ : Context) : rdec (Δ₁ ++ Δ₂) = rdec Δ₁ ++ rdec Δ₂ := by
  induction Δ₁ with
  | nil => rfl
  | cons δ Δ₁ ih =>
    by_cases h : δ.restr.Nonempty <;> simp [rdec, h, ih]

lemma rdec_snoc_empty (Δ : Context) {x : Var} {A : Term} :
    rdec (Δ.snoc ⟨x, diamond, A⟩) = rdec Δ := by
  simp [rdec_append, rdec]

lemma rdec_snoc_nonempty (Δ : Context) {δ : Decl} (h : δ.restr.Nonempty) :
    rdec (Δ.snoc δ) = rdec Δ ++ [⟨δ.var, δ.restr, h⟩] := by
  simp [rdec_append, rdec, h]

lemma vars_rdec_subset (Δ : Context) : (rdec Δ).vars ⊆ Δ.vars := by
  induction Δ with
  | nil => simp
  | cons δ Δ ih =>
    by_cases h : δ.restr.Nonempty
    · simp only [rdec_cons_nonempty h, RContext.vars_cons, Context.vars_cons]
      exact Finset.insert_subset_insert _ ih
    · simp only [rdec, h, ↓reduceDIte, Context.vars_cons]
      exact Finset.Subset.trans ih (Finset.subset_insert _ _)

/-- The union $\mathrm{Syntax}$ of all syntactic entity classes in the paper. -/
inductive Syntax : Type
  /-- Natural number index $a \in \mathbb{N}$. -/
  | nat : ℕ → Syntax
  /-- Sort $\varsigma \in \mathrm{Sort}$. -/
  | sort : CubeSort → Syntax
  /-- Variable $x \in \mathrm{Variable}$. -/
  | var : Var → Syntax
  /-- Pure type-free term $\dot{M} \in \mathrm{LTerm}$. -/
  | lterm : LTerm → Syntax
  /-- Binder $\pi \in \mathrm{Binder}$. -/
  | binder : Binder → Syntax
  /-- Finite-set restriction $\rho \in \mathrm{Restriction}$. -/
  | restr : Restriction → Syntax
  /-- Declaration $\delta \in \mathrm{Declaration}$. -/
  | decl : Decl → Syntax
  /-- Typing context $\Delta \in \mathrm{Context}$. -/
  | ctx : Context → Syntax
  /-- Restricted declaration $\gamma \in \mathrm{RDeclaration}$. -/
  | rdecl : RDecl → Syntax
  /-- Restriction context $\Gamma \in \mathrm{RContext}$. -/
  | rctx : RContext → Syntax
  /-- Typed/$\mathsf{f}$-cube expression $A \in \mathrm{Term}$. -/
  | term : Term → Syntax
  /-- PTS rule $(\varsigma, \varsigma') \in \mathrm{Rule}$. -/
  | rule : Rule → Syntax
  /-- PTS rule set $\mathbfit{R} \in \mathrm{RuleSet}$. -/
  | ruleSet : RuleSet → Syntax

namespace Syntax

/-- Free variables of a syntactic entity $\chi \in \mathrm{Syntax}$. -/
noncomputable def freeVars : Syntax → Finset Var
  | .nat _ | .sort _ | .binder _ | .rule _ | .ruleSet _ => ∅
  | .var v => {v}
  | .lterm M => M.freeVars.image Var.star
  | .restr ρ => by classical exact ρ.biUnion Term.freeVars
  | .decl δ => δ.freeVars
  | .ctx Δ => Δ.freeVars
  | .rdecl γ => γ.freeVars
  | .rctx Γ => Γ.freeVars
  | .term A => A.freeVars

/-- A syntactic entity $\chi$ is closed iff $\mathrm{FV}(\chi) = \emptyset$. -/
def isClosed (χ : Syntax) : Prop := χ.freeVars = ∅

end Syntax

end

end Papers.arxiv_2405_00440
