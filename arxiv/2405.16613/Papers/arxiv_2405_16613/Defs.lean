module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Pantelis, "RA: A machine based rational
   agent, Part 2, Preliminary test", arXiv:2405.16613, https://arxiv.org/abs/2405.16613.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Forall2
public import Mathlib.Data.Set.Basic

import Mathlib.Logic.Function.Basic

/-!
# PECR Arithmetic Language, Machine-Bounded Semantics, and Proof Calculus

Core definitions for the formal system PECR applied to finite machine-bounded natural number
arithmetic `nat[pname mach]`, formalizing Sections 2–5 and the inference rules used in
Appendix A2 of G. Pantelis, *RA: A machine based rational agent, Part 2, Preliminary test*
(`arXiv:2405.16613`).

## Main definitions

- `ApName`: atomic program names `typen`, `eqn`, `lt`, `add`, `mult`, `le`, `trich` (Tables 2–4).
- `ArithConst`: arithmetic constants `0`, `1`, `mnat` (Section 3).
- `Term`, `Atom`, `Conclusion`, `IEP`: terms, atomic programs, conclusions (including `falsum`),
  and Irreducible Extended Programs (Sections 2–5).
- `Atom.Holds`, `Program.Holds`, `IEP.Valid`: bounded-machine semantics on `{0, …, mnat}`
  (Sections 3–5, Appendix A2).
- `Atom.SubstApplies`, `Atom.Sr1Step`, `Derives`: PECR formal inference rules (assumptions,
  `iot`, `sr1`, IEP instantiation, `cut`, `exfalso`, and disjunction elimination on `le`/`trich`).

## Main results

- `Atom.holds_le_iff`, `Atom.holds_trich_iff`, `le_intro_lt`, `le_intro_eqn`, `trich_intro_lt`,
  `trich_intro_le`: Section 4 disjunction semantics and introduction rules.
- `Atom.holds_typen_of_mem_allTerms`: semantic soundness of the Input/Output Type (IOT) axiom.
- `Atom.SubstApplies.holds_iff`, `Atom.SubstApplies.comp`: semantic pullback and composition of
  substitutions.
-/

public section

namespace Papers.arxiv_2405_16613

/-- Integer-labeled atomic program names of `nat[pname mach]` (Tables 2–4, Sections 3–4). -/
inductive ApName : Type
  /-- Type check `[typen [a] []]` (label 1, Table 2). -/
  | typen
  /-- Equality relation check `[eqn [a b] []]` (label 2, Table 2). -/
  | eqn
  /-- Strict order check `[lt [a b] []]` (label 3, Table 2). -/
  | lt
  /-- Bounded addition `[add [a b] [c]]` (label 4, Table 3). -/
  | add
  /-- Bounded multiplication `[mult [a b] [c]]` (label 5, Table 3). -/
  | mult
  /-- Disjunction less-than-or-equal `[le [a b] []]` (label 6, Table 4). -/
  | le
  /-- Disjunction trichotomy `[trich [a b] []]` (label 7, Table 4). -/
  | trich
  deriving DecidableEq, Repr

/-- The 1-based integer label of an atomic program name (Tables 2–4, column 1). -/
@[expose] def ApName.code : ApName → ℕ
  | .typen => 1
  | .eqn => 2
  | .lt => 3
  | .add => 4
  | .mult => 5
  | .le => 6
  | .trich => 7

@[simp] theorem ApName.code_typen : ApName.typen.code = 1 := rfl
@[simp] theorem ApName.code_eqn : ApName.eqn.code = 2 := rfl
@[simp] theorem ApName.code_lt : ApName.lt.code = 3 := rfl
@[simp] theorem ApName.code_add : ApName.add.code = 4 := rfl
@[simp] theorem ApName.code_mult : ApName.mult.code = 5 := rfl
@[simp] theorem ApName.code_le : ApName.le.code = 6 := rfl
@[simp] theorem ApName.code_trich : ApName.trich.code = 7 := rfl

/-- Input arity of an atomic program in `nat[pname mach]` (Tables 2–4). -/
@[expose] def ApName.inputArity : ApName → ℕ
  | .typen => 1
  | .eqn => 2
  | .lt => 2
  | .add => 2
  | .mult => 2
  | .le => 2
  | .trich => 2

/-- Output arity of an atomic program in `nat[pname mach]` (Tables 2–4). -/
@[expose] def ApName.outputArity : ApName → ℕ
  | .typen => 0
  | .eqn => 0
  | .lt => 0
  | .add => 1
  | .mult => 1
  | .le => 0
  | .trich => 0

@[simp] theorem ApName.inputArity_typen : ApName.typen.inputArity = 1 := rfl
@[simp] theorem ApName.inputArity_eqn : ApName.eqn.inputArity = 2 := rfl
@[simp] theorem ApName.inputArity_lt : ApName.lt.inputArity = 2 := rfl
@[simp] theorem ApName.inputArity_add : ApName.add.inputArity = 2 := rfl
@[simp] theorem ApName.inputArity_mult : ApName.mult.inputArity = 2 := rfl
@[simp] theorem ApName.inputArity_le : ApName.le.inputArity = 2 := rfl
@[simp] theorem ApName.inputArity_trich : ApName.trich.inputArity = 2 := rfl

@[simp] theorem ApName.outputArity_typen : ApName.typen.outputArity = 0 := rfl
@[simp] theorem ApName.outputArity_eqn : ApName.eqn.outputArity = 0 := rfl
@[simp] theorem ApName.outputArity_lt : ApName.lt.outputArity = 0 := rfl
@[simp] theorem ApName.outputArity_add : ApName.add.outputArity = 1 := rfl
@[simp] theorem ApName.outputArity_mult : ApName.mult.outputArity = 1 := rfl
@[simp] theorem ApName.outputArity_le : ApName.le.outputArity = 0 := rfl
@[simp] theorem ApName.outputArity_trich : ApName.trich.outputArity = 0 := rfl

/-- The constant list `cst = [0, 1, mnat]` of `nat[pname mach]` (Section 3). -/
inductive ArithConst : Type
  /-- Constant `0` (`cst[1]`). -/
  | zero
  /-- Constant `1` (`cst[2]`). -/
  | one
  /-- Maximum machine number `mnat` (`cst[3]`). -/
  | mnat
  deriving DecidableEq, Repr

/-- Evaluation of an arithmetic constant on a machine with maximum number `mnat`. -/
@[expose] def ArithConst.eval (mnat : ℕ) : ArithConst → ℕ
  | .zero => 0
  | .one => 1
  | .mnat => mnat

@[simp] theorem ArithConst.eval_zero (mnat : ℕ) : ArithConst.zero.eval mnat = 0 := rfl
@[simp] theorem ArithConst.eval_one (mnat : ℕ) : ArithConst.one.eval mnat = 1 := rfl
@[simp] theorem ArithConst.eval_mnat (mnat : ℕ) : ArithConst.mnat.eval mnat = mnat := rfl

/-- The 1-based position of a constant in `cst = [0, 1, mnat]` (Sections 3 and 6). -/
@[expose] def ArithConst.index : ArithConst → ℕ
  | .zero => 1
  | .one => 2
  | .mnat => 3

@[simp] theorem ArithConst.index_zero : ArithConst.zero.index = 1 := rfl
@[simp] theorem ArithConst.index_one : ArithConst.one.index = 2 := rfl
@[simp] theorem ArithConst.index_mnat : ArithConst.mnat.index = 3 := rfl

/-- An input list element of an atomic program: either a variable from `var` or a constant from
`cst` (Section 2). -/
inductive Term (V : Type*) : Type _
  /-- A variable label. -/
  | var (v : V)
  /-- A constant label from `cst = [0, 1, mnat]`. -/
  | cst (c : ArithConst)
  deriving DecidableEq, Repr

/-- Evaluate a term under machine bound `mnat` and variable valuation `ρ`. -/
@[expose] def Term.eval {V : Type*} (mnat : ℕ) (ρ : V → ℕ) : Term V → ℕ
  | .var v => ρ v
  | .cst c => c.eval mnat

@[simp] theorem Term.eval_var {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (v : V) :
    (Term.var v).eval mnat ρ = ρ v := rfl

@[simp] theorem Term.eval_cst {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (c : ArithConst) :
    (Term.cst c : Term V).eval mnat ρ = c.eval mnat := rfl

/-- Substitute terms for variables in a term. -/
@[expose] def Term.subst {V : Type*} (σ : V → Term V) : Term V → Term V
  | .var v => σ v
  | .cst c => .cst c

@[simp] theorem Term.subst_var {V : Type*} (σ : V → Term V) (v : V) :
    (Term.var v).subst σ = σ v := rfl

@[simp] theorem Term.subst_cst {V : Type*} (σ : V → Term V) (c : ArithConst) :
    (Term.cst c : Term V).subst σ = .cst c := rfl

/-- List of variable occurrences in a term. -/
@[expose] def Term.vars {V : Type*} : Term V → List V
  | .var v => [v]
  | .cst _ => []

@[simp] theorem Term.vars_var {V : Type*} (v : V) : (Term.var v).vars = [v] := rfl
@[simp] theorem Term.vars_cst {V : Type*} (c : ArithConst) : (Term.cst c : Term V).vars = [] := rfl

/-- Evaluating a substituted term agrees with evaluating under the composed valuation. -/
theorem Term.eval_subst {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (σ : V → Term V) (t : Term V) :
    (t.subst σ).eval mnat ρ = t.eval mnat (fun v ↦ (σ v).eval mnat ρ) := by
  cases t <;> rfl

/-- Term evaluation depends only on the valuation of variables occurring in the term. -/
theorem Term.eval_congr {V : Type*} {mnat : ℕ} {ρ₁ ρ₂ : V → ℕ} {t : Term V}
    (h : ∀ v ∈ t.vars, ρ₁ v = ρ₂ v) : t.eval mnat ρ₁ = t.eval mnat ρ₂ := by
  cases t with
  | var v => exact h v (List.mem_singleton_self v)
  | cst _ => rfl

/-- Term substitution depends only on the substitution values on variables occurring in the term. -/
theorem Term.subst_congr {V : Type*} {σ₁ σ₂ : V → Term V} {t : Term V}
    (h : ∀ v ∈ t.vars, σ₁ v = σ₂ v) : t.subst σ₁ = t.subst σ₂ := by
  cases t with
  | var v => exact h v (List.mem_singleton_self v)
  | cst _ => rfl

/-- Composition law for term substitutions. -/
theorem Term.subst_comp {V : Type*} (σ τ : V → Term V) (t : Term V) :
    (t.subst τ).subst σ = t.subst (fun v ↦ (τ v).subst σ) := by
  cases t <;> rfl

/-- An atomic program (AP) of `nat[pname mach]` (Tables 2–4, Sections 2–4). Output list elements
are restricted to variables `V` as required in Section 2. -/
inductive Atom (V : Type*) : Type _
  /-- `[typen [a] []]` (Table 2). -/
  | typen (a : Term V)
  /-- `[eqn [a b] []]` (Table 2). -/
  | eqn (a b : Term V)
  /-- `[lt [a b] []]` (Table 2). -/
  | lt (a b : Term V)
  /-- `[add [a b] [c]]` (Table 3). -/
  | add (a b : Term V) (c : V)
  /-- `[mult [a b] [c]]` (Table 3). -/
  | mult (a b : Term V) (c : V)
  /-- `[le [a b] []]` (Table 4, Section 4 disjunction). -/
  | le (a b : Term V)
  /-- `[trich [a b] []]` (Table 4, Section 4 disjunction). -/
  | trich (a b : Term V)
  deriving DecidableEq, Repr

/-- The program name `pn` of an atomic program. -/
@[expose] def Atom.apName {V : Type*} : Atom V → ApName
  | .typen _ => .typen
  | .eqn _ _ => .eqn
  | .lt _ _ => .lt
  | .add _ _ _ => .add
  | .mult _ _ _ => .mult
  | .le _ _ => .le
  | .trich _ _ => .trich

/-- The input list `x` of an atomic program. -/
@[expose] def Atom.inTerms {V : Type*} : Atom V → List (Term V)
  | .typen a => [a]
  | .eqn a b => [a, b]
  | .lt a b => [a, b]
  | .add a b _ => [a, b]
  | .mult a b _ => [a, b]
  | .le a b => [a, b]
  | .trich a b => [a, b]

@[simp] theorem Atom.inTerms_typen {V : Type*} (a : Term V) : (Atom.typen a).inTerms = [a] := rfl
@[simp] theorem Atom.inTerms_eqn {V : Type*} (a b : Term V) :
    (Atom.eqn a b).inTerms = [a, b] := rfl
@[simp] theorem Atom.inTerms_lt {V : Type*} (a b : Term V) :
    (Atom.lt a b).inTerms = [a, b] := rfl
@[simp] theorem Atom.inTerms_add {V : Type*} (a b : Term V) (c : V) :
    (Atom.add a b c).inTerms = [a, b] := rfl
@[simp] theorem Atom.inTerms_mult {V : Type*} (a b : Term V) (c : V) :
    (Atom.mult a b c).inTerms = [a, b] := rfl
@[simp] theorem Atom.inTerms_le {V : Type*} (a b : Term V) :
    (Atom.le a b).inTerms = [a, b] := rfl
@[simp] theorem Atom.inTerms_trich {V : Type*} (a b : Term V) :
    (Atom.trich a b).inTerms = [a, b] := rfl

/-- The optional output variable `y` of an atomic program (`none` for type/relation checks). -/
@[expose] def Atom.outVar? {V : Type*} : Atom V → Option V
  | .add _ _ c => some c
  | .mult _ _ c => some c
  | _ => none

@[simp] theorem Atom.outVar?_typen {V : Type*} (a : Term V) : (Atom.typen a).outVar? = none := rfl
@[simp] theorem Atom.outVar?_eqn {V : Type*} (a b : Term V) : (Atom.eqn a b).outVar? = none := rfl
@[simp] theorem Atom.outVar?_lt {V : Type*} (a b : Term V) : (Atom.lt a b).outVar? = none := rfl
@[simp] theorem Atom.outVar?_add {V : Type*} (a b : Term V) (c : V) :
    (Atom.add a b c).outVar? = some c := rfl
@[simp] theorem Atom.outVar?_mult {V : Type*} (a b : Term V) (c : V) :
    (Atom.mult a b c).outVar? = some c := rfl
@[simp] theorem Atom.outVar?_le {V : Type*} (a b : Term V) : (Atom.le a b).outVar? = none := rfl
@[simp] theorem Atom.outVar?_trich {V : Type*} (a b : Term V) :
    (Atom.trich a b).outVar? = none := rfl

/-- All terms occurring in an atomic program (inputs together with any output variable). -/
@[expose] def Atom.allTerms {V : Type*} : Atom V → List (Term V)
  | .typen a => [a]
  | .eqn a b => [a, b]
  | .lt a b => [a, b]
  | .add a b c => [a, b, .var c]
  | .mult a b c => [a, b, .var c]
  | .le a b => [a, b]
  | .trich a b => [a, b]

@[simp] theorem Atom.allTerms_typen {V : Type*} (a : Term V) : (Atom.typen a).allTerms = [a] := rfl
@[simp] theorem Atom.allTerms_eqn {V : Type*} (a b : Term V) :
    (Atom.eqn a b).allTerms = [a, b] := rfl
@[simp] theorem Atom.allTerms_lt {V : Type*} (a b : Term V) :
    (Atom.lt a b).allTerms = [a, b] := rfl
@[simp] theorem Atom.allTerms_add {V : Type*} (a b : Term V) (c : V) :
    (Atom.add a b c).allTerms = [a, b, .var c] := rfl
@[simp] theorem Atom.allTerms_mult {V : Type*} (a b : Term V) (c : V) :
    (Atom.mult a b c).allTerms = [a, b, .var c] := rfl
@[simp] theorem Atom.allTerms_le {V : Type*} (a b : Term V) :
    (Atom.le a b).allTerms = [a, b] := rfl
@[simp] theorem Atom.allTerms_trich {V : Type*} (a b : Term V) :
    (Atom.trich a b).allTerms = [a, b] := rfl

/-- Variables occurring in input positions of an atomic program. -/
@[expose] def Atom.inVars {V : Type*} (a : Atom V) : List V :=
  a.inTerms.flatMap Term.vars

@[simp] theorem Atom.inVars_typen {V : Type*} (a : Term V) :
    (Atom.typen a).inVars = a.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_eqn {V : Type*} (a b : Term V) :
    (Atom.eqn a b).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_lt {V : Type*} (a b : Term V) :
    (Atom.lt a b).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_add {V : Type*} (a b : Term V) (c : V) :
    (Atom.add a b c).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_mult {V : Type*} (a b : Term V) (c : V) :
    (Atom.mult a b c).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_le {V : Type*} (a b : Term V) :
    (Atom.le a b).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]
@[simp] theorem Atom.inVars_trich {V : Type*} (a b : Term V) :
    (Atom.trich a b).inVars = a.vars ++ b.vars := by simp [Atom.inVars, Atom.inTerms]

/-- All variables occurring in an atomic program (both inputs and any output variable). -/
@[expose] def Atom.vars {V : Type*} (a : Atom V) : List V :=
  a.allTerms.flatMap Term.vars

@[simp] theorem Atom.vars_typen {V : Type*} (a : Term V) :
    (Atom.typen a).vars = a.vars := by simp [Atom.vars]
@[simp] theorem Atom.vars_eqn {V : Type*} (a b : Term V) :
    (Atom.eqn a b).vars = a.vars ++ b.vars := by simp [Atom.vars]
@[simp] theorem Atom.vars_lt {V : Type*} (a b : Term V) :
    (Atom.lt a b).vars = a.vars ++ b.vars := by simp [Atom.vars]
@[simp] theorem Atom.vars_add {V : Type*} (a b : Term V) (c : V) :
    (Atom.add a b c).vars = a.vars ++ b.vars ++ [c] := by simp [Atom.vars, List.append_assoc]
@[simp] theorem Atom.vars_mult {V : Type*} (a b : Term V) (c : V) :
    (Atom.mult a b c).vars = a.vars ++ b.vars ++ [c] := by simp [Atom.vars, List.append_assoc]
@[simp] theorem Atom.vars_le {V : Type*} (a b : Term V) :
    (Atom.le a b).vars = a.vars ++ b.vars := by simp [Atom.vars]
@[simp] theorem Atom.vars_trich {V : Type*} (a b : Term V) :
    (Atom.trich a b).vars = a.vars ++ b.vars := by simp [Atom.vars]

/-- Every input variable of an atomic program is among all its variables. -/
theorem Atom.mem_vars_of_mem_inVars {V : Type*} {a : Atom V} {v : V} (h : v ∈ a.inVars) :
    v ∈ a.vars := by
  cases a <;> simp only [inVars_typen, inVars_eqn, inVars_lt, inVars_add, inVars_mult, inVars_le,
    inVars_trich, vars_typen, vars_eqn, vars_lt, vars_add, vars_mult, vars_le, vars_trich,
    List.mem_append] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact Or.inl h
  · exact Or.inl h
  · exact h
  · exact h

/-- An output variable of an atomic program belongs to `a.vars`. -/
theorem Atom.mem_vars_of_outVar? {V : Type*} {a : Atom V} {z : V} (h : a.outVar? = some z) :
    z ∈ a.vars := by
  cases a with
  | add _ _ c =>
      simp only [outVar?_add, Option.some.injEq] at h
      subst h; simp
  | mult _ _ c =>
      simp only [outVar?_mult, Option.some.injEq] at h
      subst h; simp
  | typen _ => cases h
  | eqn _ _ => cases h
  | lt _ _ => cases h
  | le _ _ => cases h
  | trich _ _ => cases h

/-- Every variable of a term occurring in `a.allTerms` belongs to `a.vars`. -/
theorem Atom.mem_vars_of_mem_allTerms {V : Type*} {a : Atom V} {t : Term V} {v : V}
    (ht : t ∈ a.allTerms) (hv : v ∈ t.vars) : v ∈ a.vars :=
  List.mem_flatMap.mpr ⟨t, ht, hv⟩

/-- Bounded-machine computability semantics of an atomic program on `{0, …, mnat}` (Tables 2–4,
Sections 3–4). `le` and `trich` are defined directly as Section 4 disjunctions. -/
def Atom.Holds {V : Type*} (mnat : ℕ) (ρ : V → ℕ) : Atom V → Prop
  | .typen a => a.eval mnat ρ ≤ mnat
  | .eqn a b => a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ = b.eval mnat ρ
  | .lt a b => a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ < b.eval mnat ρ
  | .add a b c =>
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ ρ c ≤ mnat ∧
        a.eval mnat ρ + b.eval mnat ρ = ρ c
  | .mult a b c =>
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ ρ c ≤ mnat ∧
        a.eval mnat ρ * b.eval mnat ρ = ρ c
  | .le a b =>
      (a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ < b.eval mnat ρ) ∨
      (a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ = b.eval mnat ρ)
  | .trich a b =>
      (b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ < a.eval mnat ρ) ∨
      ((a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ < b.eval mnat ρ) ∨
       (a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ = b.eval mnat ρ))

/-- Characterization of `typen` semantics (Table 2). -/
theorem Atom.holds_typen_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a : Term V) :
    (Atom.typen a).Holds mnat ρ ↔ a.eval mnat ρ ≤ mnat := Iff.rfl

/-- Characterization of `eqn` semantics (Table 2). -/
theorem Atom.holds_eqn_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.eqn a b).Holds mnat ρ ↔
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ = b.eval mnat ρ := Iff.rfl

/-- Characterization of `lt` semantics (Table 2). -/
theorem Atom.holds_lt_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.lt a b).Holds mnat ρ ↔
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ < b.eval mnat ρ := Iff.rfl

/-- Characterization of `add` semantics (Table 3). -/
theorem Atom.holds_add_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) (c : V) :
    (Atom.add a b c).Holds mnat ρ ↔
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ ρ c ≤ mnat ∧
        a.eval mnat ρ + b.eval mnat ρ = ρ c := Iff.rfl

/-- Characterization of `mult` semantics (Table 3). -/
theorem Atom.holds_mult_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) (c : V) :
    (Atom.mult a b c).Holds mnat ρ ↔
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ ρ c ≤ mnat ∧
        a.eval mnat ρ * b.eval mnat ρ = ρ c := Iff.rfl

/-- Section 4 disjunction characterization of `[le [a b] []]` as `lt [a b] [] ∨ eqn [a b] []`. -/
theorem Atom.holds_le_disj_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.le a b).Holds mnat ρ ↔
      (Atom.lt a b).Holds mnat ρ ∨ (Atom.eqn a b).Holds mnat ρ := Iff.rfl

/-- Order characterization of `[le [a b] []]`. -/
theorem Atom.holds_le_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.le a b).Holds mnat ρ ↔
      a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat ∧ a.eval mnat ρ ≤ b.eval mnat ρ := by
  constructor
  · rintro (⟨ha, hb, hlt⟩ | ⟨ha, hb, heq⟩)
    · exact ⟨ha, hb, Nat.le_of_lt hlt⟩
    · exact ⟨ha, hb, Nat.le_of_eq heq⟩
  · rintro ⟨ha, hb, hle⟩
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl ⟨ha, hb, hlt⟩
    · exact Or.inr ⟨ha, hb, heq⟩

/-- Section 4 disjunction characterization of `[trich [a b] []]` as `lt [b a] [] ∨ le [a b] []`. -/
theorem Atom.holds_trich_disj_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.trich a b).Holds mnat ρ ↔
      (Atom.lt b a).Holds mnat ρ ∨ (Atom.le a b).Holds mnat ρ := Iff.rfl

/-- Bounded-type characterization of `[trich [a b] []]`. -/
theorem Atom.holds_trich_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (a b : Term V) :
    (Atom.trich a b).Holds mnat ρ ↔ a.eval mnat ρ ≤ mnat ∧ b.eval mnat ρ ≤ mnat := by
  constructor
  · rintro (⟨hb, ha, _⟩ | ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩) <;> exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    rcases lt_or_ge (b.eval mnat ρ) (a.eval mnat ρ) with hlt | hle
    · exact Or.inl ⟨hb, ha, hlt⟩
    · exact Or.inr ((Atom.holds_le_iff mnat ρ a b).mpr ⟨ha, hb, hle⟩)

/-- Section 4 rule `le 1`: `lt [a b] [] ⊢ le [a b] []`. -/
theorem le_intro_lt {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b : Term V}
    (h : (Atom.lt a b).Holds mnat ρ) : (Atom.le a b).Holds mnat ρ :=
  Or.inl h

/-- Section 4 rule `le 2`: `eqn [a b] [] ⊢ le [a b] []`. -/
theorem le_intro_eqn {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b : Term V}
    (h : (Atom.eqn a b).Holds mnat ρ) : (Atom.le a b).Holds mnat ρ :=
  Or.inr h

/-- Section 4 trichotomy disjunction rule 1: `lt [b a] [] ⊢ trich [a b] []`. -/
theorem trich_intro_lt {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b : Term V}
    (h : (Atom.lt b a).Holds mnat ρ) : (Atom.trich a b).Holds mnat ρ :=
  Or.inl h

/-- Section 4 trichotomy disjunction rule 2: `le [a b] [] ⊢ trich [a b] []`. -/
theorem trich_intro_le {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a b : Term V}
    (h : (Atom.le a b).Holds mnat ρ) : (Atom.trich a b).Holds mnat ρ :=
  Or.inr h

/-- Semantic soundness of the Input/Output Type (IOT) axiom: every term occurring in a computable
atomic program is bounded by `mnat`. -/
theorem Atom.holds_typen_of_mem_allTerms {V : Type*} {mnat : ℕ} {ρ : V → ℕ} {a : Atom V}
    {t : Term V} (ha : a.Holds mnat ρ) (ht : t ∈ a.allTerms) :
    (Atom.typen t).Holds mnat ρ := by
  cases a with
  | typen x =>
      simp only [allTerms_typen, List.mem_singleton] at ht
      subst ht; exact ha
  | eqn x y =>
      simp only [allTerms_eqn, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha.1
      · exact ha.2.1
  | lt x y =>
      simp only [allTerms_lt, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha.1
      · exact ha.2.1
  | add x y c =>
      simp only [allTerms_add, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
  | mult x y c =>
      simp only [allTerms_mult, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha.1
      · exact ha.2.1
      · exact ha.2.2.1
  | le x y =>
      rw [holds_le_iff] at ha
      simp only [allTerms_le, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha.1
      · exact ha.2.1
  | trich x y =>
      rw [holds_trich_iff] at ha
      simp only [allTerms_trich, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ha.1
      · exact ha.2

/-- Atom computability depends only on the valuation of variables occurring in the atom. -/
theorem Atom.holds_congr {V : Type*} {mnat : ℕ} {ρ₁ ρ₂ : V → ℕ} {a : Atom V}
    (h : ∀ v ∈ a.vars, ρ₁ v = ρ₂ v) : a.Holds mnat ρ₁ ↔ a.Holds mnat ρ₂ := by
  cases a with
  | typen x =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      simp [holds_typen_iff, hx]
  | eqn x y =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      simp [holds_eqn_iff, hx, hy]
  | lt x y =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      simp [holds_lt_iff, hx, hy]
  | add x y c =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hc : ρ₁ c = ρ₂ c := h c (by simp)
      simp [holds_add_iff, hx, hy, hc]
  | mult x y c =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hc : ρ₁ c = ρ₂ c := h c (by simp)
      simp [holds_mult_iff, hx, hy, hc]
  | le x y =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      simp [holds_le_iff, hx, hy]
  | trich x y =>
      have hx : x.eval mnat ρ₁ = x.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      have hy : y.eval mnat ρ₁ = y.eval mnat ρ₂ :=
        Term.eval_congr (fun v hv ↦ h v (by simp [hv]))
      simp [holds_trich_iff, hx, hy]

/-- All variables occurring anywhere in a program list `p = [p[1], …, p[n]]`. -/
@[expose] def Program.vars {V : Type*} (p : List (Atom V)) : List V :=
  p.flatMap Atom.vars

@[simp] theorem Program.vars_nil {V : Type*} : Program.vars ([] : List (Atom V)) = [] := rfl

@[simp] theorem Program.vars_cons {V : Type*} (a : Atom V) (p : List (Atom V)) :
    Program.vars (a :: p) = a.vars ++ Program.vars p := rfl

@[simp] theorem Program.vars_append {V : Type*} (p q : List (Atom V)) :
    Program.vars (p ++ q) = Program.vars p ++ Program.vars q :=
  List.flatMap_append

/-- A variable occurs in `Program.vars p` iff it occurs in some atom of `p`. -/
theorem Program.mem_vars_iff {V : Type*} {p : List (Atom V)} {v : V} :
    v ∈ Program.vars p ↔ ∃ a ∈ p, v ∈ a.vars :=
  List.mem_flatMap

/-- Computability of a program list `p` under machine bound `mnat` and valuation `ρ`. -/
def Program.Holds {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (p : List (Atom V)) : Prop :=
  ∀ a ∈ p, a.Holds mnat ρ

/-- Characterization of `Program.Holds`. -/
theorem Program.holds_iff {V : Type*} (mnat : ℕ) (ρ : V → ℕ) (p : List (Atom V)) :
    Program.Holds mnat ρ p ↔ ∀ a ∈ p, a.Holds mnat ρ := Iff.rfl

@[simp] theorem Program.holds_nil {V : Type*} (mnat : ℕ) (ρ : V → ℕ) :
    Program.Holds mnat ρ ([] : List (Atom V)) := fun _ h ↦ nomatch h

/-- Program computability depends only on the valuation of variables occurring in `p`. -/
theorem Program.holds_congr {V : Type*} {mnat : ℕ} {ρ₁ ρ₂ : V → ℕ} {p : List (Atom V)}
    (h : ∀ v ∈ Program.vars p, ρ₁ v = ρ₂ v) :
    Program.Holds mnat ρ₁ p ↔ Program.Holds mnat ρ₂ p := by
  constructor <;> intro hp a ha
  · exact (Atom.holds_congr (fun v hv ↦ h v (Program.mem_vars_iff.mpr ⟨a, ha, hv⟩))).mp (hp a ha)
  · exact (Atom.holds_congr (fun v hv ↦ h v (Program.mem_vars_iff.mpr ⟨a, ha, hv⟩))).mpr (hp a ha)

/-- A PECR IEP conclusion: either an atomic program `c` or falsity (`false`) (Section 5,
Appendix A2). -/
inductive Conclusion (V : Type*) : Type _
  /-- A single atomic program conclusion `c`. -/
  | atom (a : Atom V)
  /-- Falsity conclusion `false`, asserting the premise is never computable. -/
  | falsum
  deriving DecidableEq, Repr

/-- Input variables occurring in a conclusion. -/
@[expose] def Conclusion.inVars {V : Type*} : Conclusion V → List V
  | .atom a => a.inVars
  | .falsum => []

/-- Optional output variable of a conclusion. -/
@[expose] def Conclusion.outVar? {V : Type*} : Conclusion V → Option V
  | .atom a => a.outVar?
  | .falsum => none

/-- All variables occurring in a conclusion. -/
@[expose] def Conclusion.vars {V : Type*} : Conclusion V → List V
  | .atom a => a.vars
  | .falsum => []

@[simp] theorem Conclusion.inVars_atom {V : Type*} (a : Atom V) :
    (Conclusion.atom a).inVars = a.inVars := rfl
@[simp] theorem Conclusion.inVars_falsum {V : Type*} :
    (Conclusion.falsum : Conclusion V).inVars = [] := rfl
@[simp] theorem Conclusion.outVar?_atom {V : Type*} (a : Atom V) :
    (Conclusion.atom a).outVar? = a.outVar? := rfl
@[simp] theorem Conclusion.outVar?_falsum {V : Type*} :
    (Conclusion.falsum : Conclusion V).outVar? = none := rfl
@[simp] theorem Conclusion.vars_atom {V : Type*} (a : Atom V) :
    (Conclusion.atom a).vars = a.vars := rfl
@[simp] theorem Conclusion.vars_falsum {V : Type*} :
    (Conclusion.falsum : Conclusion V).vars = [] := rfl

/-- Freshness side condition: any output variable of conclusion `C` does not occur in `Γ`
(reflecting the PECR I/O dependency rule that output labels are distinct). -/
def Conclusion.FreshFor {V : Type*} (Γ : List (Atom V)) (C : Conclusion V) : Prop :=
  ∀ z, C.outVar? = some z → z ∉ Program.vars Γ

/-- Characterization of `Conclusion.FreshFor`. -/
theorem Conclusion.freshFor_iff {V : Type*} (Γ : List (Atom V)) (C : Conclusion V) :
    C.FreshFor Γ ↔ ∀ z, C.outVar? = some z → z ∉ Program.vars Γ := Iff.rfl

/-- Input-variable closure condition: every input variable of conclusion `C` occurs in `Γ`. -/
def Conclusion.InVarsIn {V : Type*} (Γ : List (Atom V)) (C : Conclusion V) : Prop :=
  ∀ v ∈ C.inVars, v ∈ Program.vars Γ

/-- Characterization of `Conclusion.InVarsIn`. -/
theorem Conclusion.inVarsIn_iff {V : Type*} (Γ : List (Atom V)) (C : Conclusion V) :
    C.InVarsIn Γ ↔ ∀ v ∈ C.inVars, v ∈ Program.vars Γ := Iff.rfl

/-- An Irreducible Extended Program (IEP) `premise ⊢ conclusion` in PECR (Section 5,
Appendix A2). -/
@[ext]
structure IEP (V : Type*) where
  /-- Premise program list `p`. -/
  premise : List (Atom V)
  /-- Conclusion program `c` or `falsum`. -/
  conclusion : Conclusion V
  deriving DecidableEq, Repr

/-- An IEP is well-formed when all input variables of its conclusion appear in the premise and
any output variable of its conclusion is fresh with respect to the premise. -/
def IEP.WellFormed {V : Type*} (e : IEP V) : Prop :=
  e.conclusion.InVarsIn e.premise ∧ e.conclusion.FreshFor e.premise

/-- Characterization of `IEP.WellFormed`. -/
theorem IEP.wellFormed_iff {V : Type*} (e : IEP V) :
    e.WellFormed ↔ e.conclusion.InVarsIn e.premise ∧ e.conclusion.FreshFor e.premise := Iff.rfl

/-- Semantic validity of an IEP on a machine with maximum number `mnat` (Section 5,
Appendix A2): for `conc[p c]`, every assignment making `p` computable extends (fixing all
premise variables) to an assignment making `p ++ [c]` computable; for `falsum`, no assignment
makes `p` computable. -/
def IEP.Valid {V : Type*} (mnat : ℕ) (e : IEP V) : Prop :=
  match e.conclusion with
  | .falsum => ∀ ρ : V → ℕ, ¬ Program.Holds mnat ρ e.premise
  | .atom c =>
      ∀ ρ : V → ℕ, Program.Holds mnat ρ e.premise →
        ∃ ρ' : V → ℕ, (∀ v ∈ Program.vars e.premise, ρ' v = ρ v) ∧
          Program.Holds mnat ρ' (e.premise ++ [c])

/-- Semantic validity of an IEP across all nontrivial machines `mnat ≥ 1` (so `0 < 1 ≤ mnat`). -/
def IEP.ValidForAllMachines {V : Type*} (e : IEP V) : Prop :=
  ∀ mnat : ℕ, 1 ≤ mnat → e.Valid mnat

/-- Characterization of `IEP.ValidForAllMachines`. -/
theorem IEP.validForAllMachines_iff {V : Type*} (e : IEP V) :
    e.ValidForAllMachines ↔ ∀ mnat : ℕ, 1 ≤ mnat → e.Valid mnat := Iff.rfl

/-- Characterization of `IEP.Valid` for falsity conclusions. -/
theorem IEP.valid_falsum_iff {V : Type*} (mnat : ℕ) (p : List (Atom V)) :
    (IEP.mk p .falsum).Valid mnat ↔ ∀ ρ : V → ℕ, ¬ Program.Holds mnat ρ p := Iff.rfl

/-- Characterization of `IEP.Valid` for atomic conclusions. -/
theorem IEP.valid_atom_iff {V : Type*} (mnat : ℕ) (p : List (Atom V)) (c : Atom V) :
    (IEP.mk p (.atom c)).Valid mnat ↔
      ∀ ρ : V → ℕ, Program.Holds mnat ρ p →
        ∃ ρ' : V → ℕ, (∀ v ∈ Program.vars p, ρ' v = ρ v) ∧
          Program.Holds mnat ρ' (p ++ [c]) := Iff.rfl

/-- Convenient introduction lemma for relation-conclusion IEPs (no fresh output variable). -/
theorem IEP.valid_of_holds {V : Type*} {mnat : ℕ} {p : List (Atom V)} {c : Atom V}
    (h : ∀ ρ : V → ℕ, Program.Holds mnat ρ p → c.Holds mnat ρ) :
    (IEP.mk p (.atom c)).Valid mnat := by
  intro ρ hp
  refine ⟨ρ, fun _ _ ↦ rfl, ?_⟩
  intro a ha
  rw [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact hp a ha
  · exact h ρ hp

/-- Convenient introduction lemma for `add` existence IEPs when `z` does not appear in
`p`, `x`, or `y`. -/
theorem IEP.valid_add_fresh {V : Type*} {mnat : ℕ} {p : List (Atom V)} {x y : Term V} {z : V}
    (hzp : z ∉ Program.vars p) (hzx : z ∉ x.vars) (hzy : z ∉ y.vars)
    (h : ∀ ρ : V → ℕ, Program.Holds mnat ρ p →
      x.eval mnat ρ ≤ mnat ∧ y.eval mnat ρ ≤ mnat ∧ x.eval mnat ρ + y.eval mnat ρ ≤ mnat) :
    (IEP.mk p (.atom (.add x y z))).Valid mnat := by
  classical
  intro ρ hp
  have hxy := h ρ hp
  let ρ' := Function.update ρ z (x.eval mnat ρ + y.eval mnat ρ)
  have hagree : ∀ v ∈ Program.vars p, ρ' v = ρ v := fun v hv ↦
    Function.update_of_ne (by rintro rfl; exact hzp hv) _ _
  refine ⟨ρ', hagree, ?_⟩
  intro a ha
  rw [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact (Atom.holds_congr (fun v hv ↦
      hagree v (Program.mem_vars_iff.mpr ⟨a, ha, hv⟩))).mpr (hp a ha)
  · have hx : x.eval mnat ρ' = x.eval mnat ρ :=
      Term.eval_congr (fun v hv ↦ Function.update_of_ne (by rintro rfl; exact hzx hv) _ _)
    have hy : y.eval mnat ρ' = y.eval mnat ρ :=
      Term.eval_congr (fun v hv ↦ Function.update_of_ne (by rintro rfl; exact hzy hv) _ _)
    rw [Atom.holds_add_iff, hx, hy]
    exact ⟨hxy.1, hxy.2.1, by simp [ρ', hxy.2.2], by simp [ρ']⟩

/-- Convenient introduction lemma for `mult` existence IEPs when `z` does not appear in
`p`, `x`, or `y`. -/
theorem IEP.valid_mult_fresh {V : Type*} {mnat : ℕ} {p : List (Atom V)} {x y : Term V} {z : V}
    (hzp : z ∉ Program.vars p) (hzx : z ∉ x.vars) (hzy : z ∉ y.vars)
    (h : ∀ ρ : V → ℕ, Program.Holds mnat ρ p →
      x.eval mnat ρ ≤ mnat ∧ y.eval mnat ρ ≤ mnat ∧ x.eval mnat ρ * y.eval mnat ρ ≤ mnat) :
    (IEP.mk p (.atom (.mult x y z))).Valid mnat := by
  classical
  intro ρ hp
  have hxy := h ρ hp
  let ρ' := Function.update ρ z (x.eval mnat ρ * y.eval mnat ρ)
  have hagree : ∀ v ∈ Program.vars p, ρ' v = ρ v := fun v hv ↦
    Function.update_of_ne (by rintro rfl; exact hzp hv) _ _
  refine ⟨ρ', hagree, ?_⟩
  intro a ha
  rw [List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  · exact (Atom.holds_congr (fun v hv ↦
      hagree v (Program.mem_vars_iff.mpr ⟨a, ha, hv⟩))).mpr (hp a ha)
  · have hx : x.eval mnat ρ' = x.eval mnat ρ :=
      Term.eval_congr (fun v hv ↦ Function.update_of_ne (by rintro rfl; exact hzx hv) _ _)
    have hy : y.eval mnat ρ' = y.eval mnat ρ :=
      Term.eval_congr (fun v hv ↦ Function.update_of_ne (by rintro rfl; exact hzy hv) _ _)
    rw [Atom.holds_mult_iff, hx, hy]
    exact ⟨hxy.1, hxy.2.1, by simp [ρ', hxy.2.2], by simp [ρ']⟩

/-- `Atom.SubstApplies σ a a'` holds when `a'` is the instance of atomic program `a` under term
substitution `σ : V → Term V`, ensuring output variables map to variables. -/
inductive Atom.SubstApplies {V : Type*} (σ : V → Term V) : Atom V → Atom V → Prop
  /-- Substitution on `typen`. -/
  | typen (a : Term V) : SubstApplies σ (.typen a) (.typen (a.subst σ))
  /-- Substitution on `eqn`. -/
  | eqn (a b : Term V) : SubstApplies σ (.eqn a b) (.eqn (a.subst σ) (b.subst σ))
  /-- Substitution on `lt`. -/
  | lt (a b : Term V) : SubstApplies σ (.lt a b) (.lt (a.subst σ) (b.subst σ))
  /-- Substitution on `add` with output variable mapped to variable `c'`. -/
  | add (a b : Term V) (c c' : V) (hc : σ c = .var c') :
      SubstApplies σ (.add a b c) (.add (a.subst σ) (b.subst σ) c')
  /-- Substitution on `mult` with output variable mapped to variable `c'`. -/
  | mult (a b : Term V) (c c' : V) (hc : σ c = .var c') :
      SubstApplies σ (.mult a b c) (.mult (a.subst σ) (b.subst σ) c')
  /-- Substitution on `le`. -/
  | le (a b : Term V) : SubstApplies σ (.le a b) (.le (a.subst σ) (b.subst σ))
  /-- Substitution on `trich`. -/
  | trich (a b : Term V) : SubstApplies σ (.trich a b) (.trich (a.subst σ) (b.subst σ))

/-- Lifting `Atom.SubstApplies` to PECR conclusions. -/
inductive Conclusion.SubstApplies {V : Type*} (σ : V → Term V) :
    Conclusion V → Conclusion V → Prop
  /-- Atomic conclusion instance. -/
  | atom {a a' : Atom V} (h : Atom.SubstApplies σ a a') :
      SubstApplies σ (.atom a) (.atom a')
  /-- Falsity conclusion instance. -/
  | falsum : SubstApplies σ .falsum .falsum

/-- Semantic pullback of an atomic substitution instance. -/
theorem Atom.SubstApplies.holds_iff {V : Type*} {σ : V → Term V} {a a' : Atom V}
    (h : Atom.SubstApplies σ a a') (mnat : ℕ) (ρ : V → ℕ) :
    a'.Holds mnat ρ ↔ a.Holds mnat (fun v ↦ (σ v).eval mnat ρ) := by
  cases h with
  | typen x => simp [Atom.holds_typen_iff, Term.eval_subst]
  | eqn x y => simp [Atom.holds_eqn_iff, Term.eval_subst]
  | lt x y => simp [Atom.holds_lt_iff, Term.eval_subst]
  | add x y c c' hc =>
      have hcc : (σ c).eval mnat ρ = ρ c' := by rw [hc]; rfl
      simp [Atom.holds_add_iff, Term.eval_subst, hcc]
  | mult x y c c' hc =>
      have hcc : (σ c).eval mnat ρ = ρ c' := by rw [hc]; rfl
      simp [Atom.holds_mult_iff, Term.eval_subst, hcc]
  | le x y => simp [Atom.holds_le_iff, Term.eval_subst]
  | trich x y => simp [Atom.holds_trich_iff, Term.eval_subst]

/-- Every variable in `σ v` for `v ∈ a.vars` belongs to `a'.vars` when
`Atom.SubstApplies σ a a'`. -/
theorem Atom.SubstApplies.mem_vars_of_mem {V : Type*} {σ : V → Term V} {a a' : Atom V}
    (h : Atom.SubstApplies σ a a') {v w : V} (hv : v ∈ a.vars) (hw : w ∈ (σ v).vars) :
    w ∈ a'.vars := by
  have hterm : ∀ {t : Term V}, v ∈ t.vars → w ∈ (t.subst σ).vars := by
    intro t ht
    cases t with
    | var u =>
        simp only [Term.vars_var, List.mem_singleton] at ht
        subst ht; simpa
    | cst _ => cases ht
  cases h with
  | typen x =>
      simp only [Atom.vars_typen] at hv ⊢
      exact hterm hv
  | eqn x y =>
      simp only [Atom.vars_eqn, List.mem_append] at hv ⊢
      exact hv.elim (fun h1 ↦ Or.inl (hterm h1)) (fun h2 ↦ Or.inr (hterm h2))
  | lt x y =>
      simp only [Atom.vars_lt, List.mem_append] at hv ⊢
      exact hv.elim (fun h1 ↦ Or.inl (hterm h1)) (fun h2 ↦ Or.inr (hterm h2))
  | add x y c c' hc =>
      simp only [Atom.vars_add, List.mem_append, List.mem_singleton] at hv ⊢
      rcases hv with (h1 | h2) | rfl
      · exact Or.inl (Or.inl (hterm h1))
      · exact Or.inl (Or.inr (hterm h2))
      · rw [hc] at hw
        simp only [Term.vars_var, List.mem_singleton] at hw
        exact Or.inr hw
  | mult x y c c' hc =>
      simp only [Atom.vars_mult, List.mem_append, List.mem_singleton] at hv ⊢
      rcases hv with (h1 | h2) | rfl
      · exact Or.inl (Or.inl (hterm h1))
      · exact Or.inl (Or.inr (hterm h2))
      · rw [hc] at hw
        simp only [Term.vars_var, List.mem_singleton] at hw
        exact Or.inr hw
  | le x y =>
      simp only [Atom.vars_le, List.mem_append] at hv ⊢
      exact hv.elim (fun h1 ↦ Or.inl (hterm h1)) (fun h2 ↦ Or.inr (hterm h2))
  | trich x y =>
      simp only [Atom.vars_trich, List.mem_append] at hv ⊢
      exact hv.elim (fun h1 ↦ Or.inl (hterm h1)) (fun h2 ↦ Or.inr (hterm h2))

/-- Every variable occurring in `a'.inVars` arises from `σ v` for some `v ∈ a.inVars`. -/
theorem Atom.SubstApplies.exists_mem_inVars {V : Type*} {σ : V → Term V} {a a' : Atom V}
    (h : Atom.SubstApplies σ a a') {w : V} (hw : w ∈ a'.inVars) :
    ∃ v ∈ a.inVars, w ∈ (σ v).vars := by
  have hterm : ∀ {t : Term V}, w ∈ (t.subst σ).vars → ∃ v ∈ t.vars, w ∈ (σ v).vars := by
    intro t ht
    cases t with
    | var u => exact ⟨u, List.mem_singleton_self u, ht⟩
    | cst _ => cases ht
  cases h with
  | typen x =>
      simp only [Atom.inVars_typen] at hw ⊢
      exact hterm hw
  | eqn x y =>
      simp only [Atom.inVars_eqn, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩
  | lt x y =>
      simp only [Atom.inVars_lt, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩
  | add x y _ _ _ =>
      simp only [Atom.inVars_add, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩
  | mult x y _ _ _ =>
      simp only [Atom.inVars_mult, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩
  | le x y =>
      simp only [Atom.inVars_le, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩
  | trich x y =>
      simp only [Atom.inVars_trich, List.mem_append] at hw ⊢
      rcases hw with h1 | h2
      · rcases hterm h1 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inl hv, hvw⟩
      · rcases hterm h2 with ⟨v, hv, hvw⟩; exact ⟨v, Or.inr hv, hvw⟩

/-- Composition of atomic substitution instances. -/
theorem Atom.SubstApplies.comp {V : Type*} {σ τ : V → Term V} {a a' a'' : Atom V}
    (h1 : Atom.SubstApplies τ a a') (h2 : Atom.SubstApplies σ a' a'') :
    Atom.SubstApplies (fun v ↦ (τ v).subst σ) a a'' := by
  cases h1 with
  | typen x =>
      cases h2
      simpa [Term.subst_comp] using Atom.SubstApplies.typen (σ := fun v ↦ (τ v).subst σ) x
  | eqn x y =>
      cases h2
      simpa [Term.subst_comp] using Atom.SubstApplies.eqn (σ := fun v ↦ (τ v).subst σ) x y
  | lt x y =>
      cases h2
      simpa [Term.subst_comp] using Atom.SubstApplies.lt (σ := fun v ↦ (τ v).subst σ) x y
  | add x y c c' hc =>
      cases h2 with
      | add _ _ _ c'' hc' =>
          have hcc : (τ c).subst σ = .var c'' := by rw [hc]; exact hc'
          simpa [Term.subst_comp] using
            Atom.SubstApplies.add (σ := fun v ↦ (τ v).subst σ) x y c c'' hcc
  | mult x y c c' hc =>
      cases h2 with
      | mult _ _ _ c'' hc' =>
          have hcc : (τ c).subst σ = .var c'' := by rw [hc]; exact hc'
          simpa [Term.subst_comp] using
            Atom.SubstApplies.mult (σ := fun v ↦ (τ v).subst σ) x y c c'' hcc
  | le x y =>
      cases h2
      simpa [Term.subst_comp] using Atom.SubstApplies.le (σ := fun v ↦ (τ v).subst σ) x y
  | trich x y =>
      cases h2
      simpa [Term.subst_comp] using Atom.SubstApplies.trich (σ := fun v ↦ (τ v).subst σ) x y

/-- Composition of conclusion substitution instances. -/
theorem Conclusion.SubstApplies.comp {V : Type*} {σ τ : V → Term V} {C C' C'' : Conclusion V}
    (h1 : Conclusion.SubstApplies τ C C') (h2 : Conclusion.SubstApplies σ C' C'') :
    Conclusion.SubstApplies (fun v ↦ (τ v).subst σ) C C'' := by
  cases h1 with
  | atom ha => cases h2 with | atom ha' => exact .atom (ha.comp ha')
  | falsum => cases h2; exact .falsum

/-- Congruence of `Atom.SubstApplies` when two substitutions agree on `a.vars`. -/
theorem Atom.SubstApplies.congr {V : Type*} {σ₁ σ₂ : V → Term V} {a a' : Atom V}
    (h : Atom.SubstApplies σ₁ a a') (heq : ∀ v ∈ a.vars, σ₁ v = σ₂ v) :
    Atom.SubstApplies σ₂ a a' := by
  cases h with
  | typen x =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simpa))]
      exact .typen x
  | eqn x y =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .eqn x y
  | lt x y =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .lt x y
  | add x y c c' hc =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .add x y c c' ((heq c (by simp)).symm.trans hc)
  | mult x y c c' hc =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .mult x y c c' ((heq c (by simp)).symm.trans hc)
  | le x y =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .le x y
  | trich x y =>
      rw [Term.subst_congr (fun v hv ↦ heq v (by simp [hv])),
        Term.subst_congr (fun v hv ↦ heq v (by simp [hv]))]
      exact .trich x y

/-- Congruence of `Conclusion.SubstApplies` when two substitutions agree on `C.vars`. -/
theorem Conclusion.SubstApplies.congr {V : Type*} {σ₁ σ₂ : V → Term V} {C C' : Conclusion V}
    (h : Conclusion.SubstApplies σ₁ C C') (heq : ∀ v ∈ C.vars, σ₁ v = σ₂ v) :
    Conclusion.SubstApplies σ₂ C C' := by
  cases h with
  | atom ha => exact .atom (ha.congr heq)
  | falsum => exact .falsum

/-- Term-level replacement step for PECR substitution rule `sr1`: either keep `u` unchanged or
replace `s` by `t`. -/
def Term.Sr1Equiv {V : Type*} (s t u u' : Term V) : Prop :=
  u' = u ∨ (u = s ∧ u' = t)

/-- Characterization of `Term.Sr1Equiv`. -/
theorem Term.sr1Equiv_iff {V : Type*} (s t u u' : Term V) :
    Term.Sr1Equiv s t u u' ↔ u' = u ∨ (u = s ∧ u' = t) := Iff.rfl

/-- Atomic substitution rule `sr1` (Appendix A2): given `eqn [s t] []`, selectively replace
occurrences of `s` by `t` in input slots of an atomic program (with fresh output `c'` for
`add`/`mult`). -/
inductive Atom.Sr1Step {V : Type*} (s t : Term V) : Atom V → Atom V → Prop
  /-- `sr1` on `typen`. -/
  | typen {x x' : Term V} (hx : Term.Sr1Equiv s t x x') : Sr1Step s t (.typen x) (.typen x')
  /-- `sr1` on `eqn`. -/
  | eqn {x x' y y' : Term V} (hx : Term.Sr1Equiv s t x x') (hy : Term.Sr1Equiv s t y y') :
      Sr1Step s t (.eqn x y) (.eqn x' y')
  /-- `sr1` on `lt`. -/
  | lt {x x' y y' : Term V} (hx : Term.Sr1Equiv s t x x') (hy : Term.Sr1Equiv s t y y') :
      Sr1Step s t (.lt x y) (.lt x' y')
  /-- `sr1` on `add` (with output variable `c'`). -/
  | add {x x' y y' : Term V} {c c' : V} (hx : Term.Sr1Equiv s t x x')
      (hy : Term.Sr1Equiv s t y y') : Sr1Step s t (.add x y c) (.add x' y' c')
  /-- `sr1` on `mult` (with output variable `c'`). -/
  | mult {x x' y y' : Term V} {c c' : V} (hx : Term.Sr1Equiv s t x x')
      (hy : Term.Sr1Equiv s t y y') : Sr1Step s t (.mult x y c) (.mult x' y' c')
  /-- `sr1` on `le`. -/
  | le {x x' y y' : Term V} (hx : Term.Sr1Equiv s t x x') (hy : Term.Sr1Equiv s t y y') :
      Sr1Step s t (.le x y) (.le x' y')
  /-- `sr1` on `trich`. -/
  | trich {x x' y y' : Term V} (hx : Term.Sr1Equiv s t x x') (hy : Term.Sr1Equiv s t y y') :
      Sr1Step s t (.trich x y) (.trich x' y')

/-- The PECR formal proof calculus `Derives Ax Γ C` over an axiom set `Ax : Set (IEP V)`
(Sections 4–5 and Appendix A2). -/
inductive Derives {V : Type*} (Ax : Set (IEP V)) : List (Atom V) → Conclusion V → Prop
  /-- Premise / context assumption. -/
  | assump {Γ : List (Atom V)} {a : Atom V} (ha : a ∈ Γ) : Derives Ax Γ (.atom a)
  /-- Input/Output Type (IOT) axiom: every term occurring in a context atom has type `nat`. -/
  | iot {Γ : List (Atom V)} {a : Atom V} {t : Term V} (ha : a ∈ Γ) (ht : t ∈ a.allTerms) :
      Derives Ax Γ (.atom (.typen t))
  /-- Substitution rule `sr1` using an equality atom `eqn [s t] []` in context. -/
  | sr1 {Γ : List (Atom V)} {s t : Term V} {a a' : Atom V}
      (heq : Atom.eqn s t ∈ Γ) (ha : a ∈ Γ)
      (hstep : Atom.Sr1Step s t a a') (hfresh : (Conclusion.atom a').FreshFor Γ) :
      Derives Ax Γ (.atom a')
  /-- Instantiating an axiom IEP `e ∈ Ax` under a term substitution `σ`. -/
  | applyIEP {Γ : List (Atom V)} {e : IEP V} {σ : V → Term V}
      {p' : List (Atom V)} {C' : Conclusion V}
      (he : e ∈ Ax) (hwf : e.WellFormed)
      (hp : List.Forall₂ (Atom.SubstApplies σ) e.premise p')
      (hsub : ∀ a ∈ p', a ∈ Γ)
      (hc : Conclusion.SubstApplies σ e.conclusion C')
      (hfresh : C'.FreshFor Γ) :
      Derives Ax Γ C'
  /-- Sequential step composition (`cut`): append a derived atom to the proof context. -/
  | cut {Γ : List (Atom V)} {a : Atom V} {C : Conclusion V}
      (ha : Derives Ax Γ (.atom a)) (hfresh : (Conclusion.atom a).FreshFor Γ)
      (hclosed : C.InVarsIn Γ)
      (hnext : Derives Ax (Γ ++ [a]) C) :
      Derives Ax Γ C
  /-- Ex-falso rule: from a derivation of `falsum`, derive any closed conclusion. -/
  | exfalso {Γ : List (Atom V)} {C : Conclusion V}
      (hf : Derives Ax Γ .falsum) (hclosed : C.InVarsIn Γ) :
      Derives Ax Γ C
  /-- Disjunction splitting on `le [a b] []` (= `lt [a b] [] ∨ eqn [a b] []`). -/
  | elim_le {Γ : List (Atom V)} {a b : Term V} {C : Conclusion V}
      (hle : Atom.le a b ∈ Γ)
      (hlt : Derives Ax (Γ ++ [.lt a b]) C)
      (heq : Derives Ax (Γ ++ [.eqn a b]) C) :
      Derives Ax Γ C
  /-- Disjunction splitting on `trich [a b] []` (= `lt [b a] [] ∨ le [a b] []`). -/
  | elim_trich {Γ : List (Atom V)} {a b : Term V} {C : Conclusion V}
      (htr : Atom.trich a b ∈ Γ)
      (hlt : Derives Ax (Γ ++ [.lt b a]) C)
      (hle : Derives Ax (Γ ++ [.le a b]) C) :
      Derives Ax Γ C

end Papers.arxiv_2405_16613
