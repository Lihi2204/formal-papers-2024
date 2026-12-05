module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Lewis, Paolo Zuliani, Sadegh
   Soudjani, "Automated Verification of Silq Quantum Programs using SMT Solvers",
   arXiv:2406.03119, https://arxiv.org/abs/2406.03119, DOI:
   https://doi.org/10.1109/QSW62656.2024.00027. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.Basic

/-!
# The `Silq-Hybrid` Fragment

This module formalizes Section 3.2 of Marco Lewis, Paolo Zuliani, and Sadegh Soudjani,
*Automated Verification of Silq Quantum Programs using SMT Solvers* (`arXiv:2406.03119`),
specifically Definition 1 (`main.tex:242-271`) defining the
abstract syntax of `Silq-Hybrid` expressions, the classical-return and classical/quantum
conditional typing restrictions (`main.tex:269-273`), and the concrete source-level programs
for the 2-qubit Deutsch–Jozsa (`fig:dj:silq`, `main.tex:294-317`) and 2-qubit GHZ
(`fig:ghz`, `main.tex:678-691`) case studies.

## Main definitions

* `Papers.arxiv_2406_03119.VarKind`: distinction between classical and quantum variables.
* `Papers.arxiv_2406_03119.SilqExpr`: the 9-constructor expression grammar of `Silq-Hybrid`
  (Definition 1, `main.tex:242-271`).
* `Papers.arxiv_2406_03119.SilqExpr.ClassicalReturns`: well-formedness condition enforcing
  that only classical variables may be returned (`main.tex:269`).
* `Papers.arxiv_2406_03119.SilqExpr.HasQuantumCond`: presence of a quantum-conditioned
  branch (`main.tex:272-273`).
* `Papers.arxiv_2406_03119.SilqProgram`: a loop-free sequential `Silq-Hybrid` function body.
* `Papers.arxiv_2406_03119.dj2SilqProgram`, `Papers.arxiv_2406_03119.ghz2SilqProgram`:
  concrete `Silq-Hybrid` encodings of Figures 2 and 6(a).

## Main results

* `Papers.arxiv_2406_03119.SilqExpr.size_pos`: every `Silq-Hybrid` expression has positive
  AST size.
* `Papers.arxiv_2406_03119.SilqExpr.classicalReturns_iff_forall_mem_returnVars`:
  characterization of classical return well-formedness via `returnVars`.
* `Papers.arxiv_2406_03119.dj2SilqProgram_wellFormed`,
  `Papers.arxiv_2406_03119.ghz2SilqProgram_wellFormed`: non-vacuity and well-formedness
  witnesses for the Deutsch–Jozsa and GHZ `Silq-Hybrid` programs.
-/

public section

namespace Papers.arxiv_2406_03119

universe u v

/-- Classification of variables into classical and quantum kinds (`main.tex:269-273, 400`). -/
inductive VarKind where
  /-- A classical variable (`x_c`). -/
  | classical
  /-- A quantum variable (`x_q`). -/
  | quantum
  deriving DecidableEq, Repr

/-- **Definition 1 (`main.tex:242-271`):**
The abstract syntax of `Silq-Hybrid` expressions, parameterized by constants/built-in
operations `Const` and variable identifiers `Var`:
`e ::= c | x | measure | if e then e₁ else e₂ | λ(x₁, …, xₙ). e | x := e | e'(e) | e'(e₁, e₂) |
return x_c`. -/
inductive SilqExpr (Const : Type u) (Var : Type v) where
  /-- Constants and built-in functions (`c`). -/
  | const (c : Const)
  /-- Variables (`x`). -/
  | var (x : Var)
  /-- Quantum measurement (`measure`). -/
  | measure
  /-- Conditional statement (`if e then e₁ else e₂`), admitting classical or quantum conditions. -/
  | ite (cond thenBranch elseBranch : SilqExpr Const Var)
  /-- Lambda abstraction (`λ(x₁, …, xₙ). e`). -/
  | lam (params : List Var) (body : SilqExpr Const Var)
  /-- Variable assignment (`x := e`). -/
  | assign (x : Var) (rhs : SilqExpr Const Var)
  /-- Unary function application (`e'(e)`). -/
  | app1 (fn arg : SilqExpr Const Var)
  /-- Binary function application (`e'(e₁, e₂)`). -/
  | app2 (fn arg1 arg2 : SilqExpr Const Var)
  /-- Return statement (`return x_c`), restricted to classical variables. -/
  | ret (x : Var)
  deriving DecidableEq, Repr

namespace SilqExpr

variable {Const : Type u} {Var : Type v}

/-- Number of AST nodes in a `Silq-Hybrid` expression. -/
def size : SilqExpr Const Var → ℕ
  | .const _ => 1
  | .var _ => 1
  | .measure => 1
  | .ite c t e => 1 + c.size + t.size + e.size
  | .lam _ body => 1 + body.size
  | .assign _ rhs => 1 + rhs.size
  | .app1 f a => 1 + f.size + a.size
  | .app2 f a b => 1 + f.size + a.size + b.size
  | .ret _ => 1

/-- Every `Silq-Hybrid` expression has positive syntactic size. -/
theorem size_pos (e : SilqExpr Const Var) : 0 < e.size := by
  cases e <;> dsimp [size] <;> omega

/-- All variables appearing in `return x` nodes of a `Silq-Hybrid` expression. -/
def returnVars : SilqExpr Const Var → List Var
  | .const _ => []
  | .var _ => []
  | .measure => []
  | .ite c t e => c.returnVars ++ t.returnVars ++ e.returnVars
  | .lam _ body => body.returnVars
  | .assign _ rhs => rhs.returnVars
  | .app1 f a => f.returnVars ++ a.returnVars
  | .app2 f a b => f.returnVars ++ a.returnVars ++ b.returnVars
  | .ret x => [x]

/-- All variable occurrences (ignoring binders) in a `Silq-Hybrid` expression. -/
def vars : SilqExpr Const Var → List Var
  | .const _ => []
  | .var x => [x]
  | .measure => []
  | .ite c t e => c.vars ++ t.vars ++ e.vars
  | .lam _ body => body.vars
  | .assign x rhs => x :: rhs.vars
  | .app1 f a => f.vars ++ a.vars
  | .app2 f a b => f.vars ++ a.vars ++ b.vars
  | .ret x => [x]

/-- Well-formedness predicate enforcing `main.tex:269`: every `return x_c` subexpression
returns a classical variable under the variable-kind environment `env`. -/
def ClassicalReturns (env : Var → VarKind) : SilqExpr Const Var → Prop
  | .const _ => True
  | .var _ => True
  | .measure => True
  | .ite c t e => ClassicalReturns env c ∧ ClassicalReturns env t ∧ ClassicalReturns env e
  | .lam _ body => ClassicalReturns env body
  | .assign _ rhs => ClassicalReturns env rhs
  | .app1 f a => ClassicalReturns env f ∧ ClassicalReturns env a
  | .app2 f a b => ClassicalReturns env f ∧ ClassicalReturns env a ∧ ClassicalReturns env b
  | .ret x => env x = .classical

/-- An expression satisfies `ClassicalReturns env` if and only if every variable listed in
`returnVars` is classical in `env`. -/
theorem classicalReturns_iff_forall_mem_returnVars (env : Var → VarKind)
    (e : SilqExpr Const Var) :
    e.ClassicalReturns env ↔ ∀ x ∈ e.returnVars, env x = .classical := by
  induction e with
  | const _ | var _ | measure =>
    simp [ClassicalReturns, returnVars]
  | ite c t e ihc iht ihe =>
    simp only [ClassicalReturns, returnVars, List.mem_append, ihc, iht, ihe]
    constructor
    · rintro ⟨hc, ht, he⟩ x ((hx | hx) | hx)
      · exact hc x hx
      · exact ht x hx
      · exact he x hx
    · intro h
      exact ⟨fun x hx => h x (Or.inl (Or.inl hx)), fun x hx => h x (Or.inl (Or.inr hx)),
        fun x hx => h x (Or.inr hx)⟩
  | lam _ body ih =>
    simpa [ClassicalReturns, returnVars] using ih
  | assign _ rhs ih =>
    simpa [ClassicalReturns, returnVars] using ih
  | app1 f a ihf iha =>
    simp only [ClassicalReturns, returnVars, List.mem_append, ihf, iha]
    constructor
    · rintro ⟨hf, ha⟩ x (hx | hx)
      · exact hf x hx
      · exact ha x hx
    · intro h
      exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  | app2 f a b ihf iha ihb =>
    simp only [ClassicalReturns, returnVars, List.mem_append, ihf, iha, ihb]
    constructor
    · rintro ⟨hf, ha, hb⟩ x ((hx | hx) | hx)
      · exact hf x hx
      · exact ha x hx
      · exact hb x hx
    · intro h
      exact ⟨fun x hx => h x (Or.inl (Or.inl hx)), fun x hx => h x (Or.inl (Or.inr hx)),
        fun x hx => h x (Or.inr hx)⟩
  | ret x =>
    simp [ClassicalReturns, returnVars]

/-- An expression uses at least one quantum variable in the guard of a conditional
statement (`main.tex:272-273`). -/
def HasQuantumCond (env : Var → VarKind) : SilqExpr Const Var → Prop
  | .const _ => False
  | .var _ => False
  | .measure => False
  | .ite c t e =>
      (∃ x ∈ c.vars, env x = .quantum) ∨ HasQuantumCond env c ∨
        HasQuantumCond env t ∨ HasQuantumCond env e
  | .lam _ body => HasQuantumCond env body
  | .assign _ rhs => HasQuantumCond env rhs
  | .app1 f a => HasQuantumCond env f ∨ HasQuantumCond env a
  | .app2 f a b => HasQuantumCond env f ∨ HasQuantumCond env a ∨ HasQuantumCond env b
  | .ret _ => False

/-- An expression uses at least one classical variable in the guard of a conditional
statement (`main.tex:272-273`). -/
def HasClassicalCond (env : Var → VarKind) : SilqExpr Const Var → Prop
  | .const _ => False
  | .var _ => False
  | .measure => False
  | .ite c t e =>
      (∃ x ∈ c.vars, env x = .classical) ∨ HasClassicalCond env c ∨
        HasClassicalCond env t ∨ HasClassicalCond env e
  | .lam _ body => HasClassicalCond env body
  | .assign _ rhs => HasClassicalCond env rhs
  | .app1 f a => HasClassicalCond env f ∨ HasClassicalCond env a
  | .app2 f a b => HasClassicalCond env f ∨ HasClassicalCond env a ∨ HasClassicalCond env b
  | .ret _ => False

end SilqExpr

/-- Concrete built-in constants and operations appearing in the Silq programs of
Figures 2 and 6(a) (`main.tex:294-317, 678-691`). -/
inductive SilqBuiltin where
  /-- Zero bit literal `0 : B`. -/
  | zeroBit
  /-- Zero `n`-qubit unsigned integer literal `0 : uint[n]`. -/
  | zeroUint (n : ℕ)
  /-- Single-qubit Hadamard gate `H`. -/
  | hadamard
  /-- Single-qubit Pauli-`X` gate `X`. -/
  | pauliX
  /-- Global phase gate `phase(π)`. -/
  | phasePi
  /-- Bit indexing accessor `_[i]`. -/
  | bitIndex (i : ℕ)
  /-- No-op expression (used for omitted `else` branches). -/
  | unit
  /-- Named oracle function symbol (e.g. `f`). -/
  | oracle (name : String)
  deriving DecidableEq, Repr

/-- A loop-free `Silq-Hybrid` program consisting of named parameters, a sequential list of
statements, and a final variable-kind assignment (`main.tex:242-277`). -/
@[ext]
structure SilqProgram (Const : Type u) (Var : Type v) where
  /-- Function name. -/
  name : String
  /-- Input parameter list. -/
  params : List Var
  /-- Sequential body statements. -/
  body : List (SilqExpr Const Var)
  /-- Variable-kind environment at program exit (after measurement updates). -/
  exitKinds : Var → VarKind

/-- A `Silq-Hybrid` program is well-formed if every statement in its body obeys the
classical-return restriction of Definition 1 (`main.tex:269`) and the body contains at least
one return statement. -/
def SilqProgram.IsWellFormed {Const : Type u} {Var : Type v}
    (P : SilqProgram Const Var) : Prop :=
  (∀ e ∈ P.body, e.ClassicalReturns P.exitKinds) ∧
    ∃ e ∈ P.body, e.returnVars ≠ []

/-- **Figure 2 (`fig:dj:silq`, `main.tex:294-317`):**
The 2-qubit Deutsch–Jozsa program `fixed_dj` written in `Silq-Hybrid`. -/
def dj2SilqProgram : SilqProgram SilqBuiltin String where
  name := "fixed_dj"
  params := ["f"]
  body :=
    [ .assign "x" (.const (.zeroUint 2)),
      .assign "x[0]" (.app1 (.const .hadamard) (.var "x[0]")),
      .assign "x[1]" (.app1 (.const .hadamard) (.var "x[1]")),
      .ite (.app1 (.const (.oracle "f")) (.var "x")) (.const .phasePi) (.const .unit),
      .assign "x[0]" (.app1 (.const .hadamard) (.var "x[0]")),
      .assign "x[1]" (.app1 (.const .hadamard) (.var "x[1]")),
      .assign "x_c" (.app1 .measure (.var "x")),
      .ret "x_c" ]
  exitKinds := fun v => if v = "x_c" then .classical else .quantum

/-- **Figure 6(a) (`fig:ghz`, `main.tex:678-691`):**
The 2-qubit GHZ state generation program `ghz` written in `Silq-Hybrid`. -/
def ghz2SilqProgram : SilqProgram SilqBuiltin String where
  name := "ghz"
  params := []
  body :=
    [ .assign "x" (.const .zeroBit),
      .assign "y" (.const (.zeroUint 2)),
      .assign "x" (.app1 (.const .hadamard) (.var "x")),
      .ite (.var "x") (.assign "y[0]" (.app1 (.const .pauliX) (.var "y[0]"))) (.const .unit),
      .ite (.var "x") (.assign "y[1]" (.app1 (.const .pauliX) (.var "y[1]"))) (.const .unit),
      .assign "y_c" (.app1 .measure (.var "y")),
      .assign "x_c" (.app1 .measure (.var "x")),
      .ret "y_c" ]
  exitKinds := fun v => if v = "y_c" ∨ v = "x_c" then .classical else .quantum

/-- The 2-qubit Deutsch–Jozsa `Silq-Hybrid` program (Figure 2) is well-formed and contains
a quantum-conditioned `if f(x) { phase(pi); }` statement. -/
theorem dj2SilqProgram_wellFormed :
    dj2SilqProgram.IsWellFormed ∧
      ∃ e ∈ dj2SilqProgram.body, e.HasQuantumCond dj2SilqProgram.exitKinds := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [dj2SilqProgram, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SilqExpr.ClassicalReturns, dj2SilqProgram]
  · refine ⟨.ret "x_c", ?_, by simp [SilqExpr.returnVars]⟩
    simp [dj2SilqProgram]
  · refine ⟨.ite (.app1 (.const (.oracle "f")) (.var "x")) (.const .phasePi) (.const .unit),
      by simp [dj2SilqProgram], ?_⟩
    exact Or.inl ⟨"x", by simp [SilqExpr.vars], by simp [dj2SilqProgram]⟩

/-- The 2-qubit GHZ `Silq-Hybrid` program (Figure 6(a)) is well-formed and contains a
quantum-conditioned `if x { y[i] := X(y[i]); }` statement. -/
theorem ghz2SilqProgram_wellFormed :
    ghz2SilqProgram.IsWellFormed ∧
      ∃ e ∈ ghz2SilqProgram.body, e.HasQuantumCond ghz2SilqProgram.exitKinds := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    simp only [ghz2SilqProgram, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [SilqExpr.ClassicalReturns, ghz2SilqProgram]
  · refine ⟨.ret "y_c", ?_, by simp [SilqExpr.returnVars]⟩
    simp [ghz2SilqProgram]
  · refine ⟨.ite (.var "x") (.assign "y[0]" (.app1 (.const .pauliX) (.var "y[0]"))) (.const .unit),
      by simp [ghz2SilqProgram], ?_⟩
    exact Or.inl ⟨"x", by simp [SilqExpr.vars], by simp [ghz2SilqProgram]⟩

end Papers.arxiv_2406_03119
