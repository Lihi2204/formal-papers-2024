module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reynald Affeldt, Alessandro Bruni,
   Ekaterina Komendantskaya, Natalia Ślusarz, Kathrin Stark, "Taming Differentiable Logics with
   Coq Formalisation", arXiv:2403.13700, https://arxiv.org/abs/2403.13700. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.EReal.Basic
import Mathlib.Data.List.FinRange

/-!
# Logic of Differentiable Logics (LDL): Syntax, Type Translations, and Properties

This module formalizes the intrinsically typed syntax of the Logic of Differentiable Logics (LDL)
and its generic property definitions from Sections 2 and 3 of Affeldt, Bruni, Komendantskaya,
Ślusarz, and Stark, *"Taming Differentiable Logics with Coq Formalisation"* (`arXiv:2403.13700`).

## Main definitions

- `Flag`, `LDLType`, `Comparison`, `Expr`, `ExprList`: Intrinsically typed LDL syntax
  (Fig. 1 and Fig. 2).
- `TypeTranslation`, `BoolTypeTranslation`, `ERealTypeTranslation`: Semantic domains for real,
  Boolean, and extended-real interpretations (Section 3.2).
- `evalBool`, `evalBoolFormula`: Structural Boolean interpretation `⟦·⟧_B` (Table 1).
- `evalReal`, `evalRealFormula`, `evalRealUndefFormula`, `evalEReal`, `evalERealFormula`,
  `evalERealUndefFormula`: Generic real- and extended-real-valued evaluation combinators.
- `IsSound`, `IsCommutativeAnd`, `IsIdempotentAnd`, `IsAssociativeAnd` (and `Or` variants):
  Soundness and compositionality predicates (Definitions 1 and 2).
- `ldlNormInfty`, `ldlVecSub`, `epsDeltaRobust`: Running `ε`-`δ`-robustness example
  (Examples 1, 3, and 5).

## Main results

- `Expr.boolDefRec`, `Expr.boolUndefRec`: Dependent induction principles on Boolean LDL
  expressions (Section 4.2).
- `evalBoolFormula_epsDeltaRobust_eq_true`: Boolean evaluation of the `ε`-`δ`-robustness
  specification.
-/

public section

namespace Papers.arxiv_2403_13700

/-- Flag recording whether structural negation is defined in a differentiable logic
(Section 3.1). -/
inductive Flag where
  /-- Structural negation is defined in the logic. -/
  | defined
  /-- Structural negation is undefined (excluded from the syntax). -/
  | undefined
  deriving DecidableEq, Repr

/-- Types of the Logic of Differentiable Logics (Fig. 1 and Section 3.1). -/
inductive LDLType where
  /-- Boolean formulas, indexed by whether negation is allowed. -/
  | boolT (f : Flag)
  /-- Finite vector indices `Fin n`. -/
  | indexT (n : ℕ)
  /-- Real numbers. -/
  | realT
  /-- Real vectors of length `n`. -/
  | vectorT (n : ℕ)
  /-- Functions from `ℝⁿ` to `ℝᵐ`. -/
  | funT (n m : ℕ)
  deriving DecidableEq, Repr

/-- Shorthand for Boolean type with negation enabled (`Bool_T_def`, Fig. 2). -/
abbrev boolTDef : LDLType := .boolT .defined

/-- Shorthand for Boolean type without negation (`Bool_T_undef`, Fig. 2). -/
abbrev boolTUndef : LDLType := .boolT .undefined

/-- Atomic comparison operators over real expressions (Fig. 2). -/
inductive Comparison where
  /-- Less-than-or-equal comparison (`≤`). -/
  | le
  /-- Equality comparison (`=`). -/
  | eq
  deriving DecidableEq, Repr

mutual
/-- Intrinsically typed expressions of the Logic of Differentiable Logics (Fig. 1 and Fig. 2). -/
inductive Expr : LDLType → Type where
  /-- Real number literal. -/
  | real : ℝ → Expr .realT
  /-- Boolean literal. -/
  | bool (p : Flag) : Bool → Expr (.boolT p)
  /-- Finite index literal. -/
  | idx (n : ℕ) : Fin n → Expr (.indexT n)
  /-- Real vector literal. -/
  | vec (n : ℕ) : (Fin n → ℝ) → Expr (.vectorT n)
  /-- `n`-ary conjunction over a sequence of Boolean formulas. -/
  | and (x : Flag) : ExprList x → Expr (.boolT x)
  /-- `n`-ary disjunction over a sequence of Boolean formulas. -/
  | or (x : Flag) : ExprList x → Expr (.boolT x)
  /-- Structural negation, only well-typed when the flag is `Flag.defined`. -/
  | not : Expr boolTDef → Expr boolTDef
  /-- Atomic comparison between two real expressions. -/
  | cmp (x : Flag) : Comparison → Expr .realT → Expr .realT → Expr (.boolT x)
  /-- Function literal from `ℝⁿ` to `ℝᵐ`. -/
  | fn (n m : ℕ) : ((Fin n → ℝ) → (Fin m → ℝ)) → Expr (.funT n m)
  /-- Function application to a vector expression. -/
  | app (n m : ℕ) : Expr (.funT n m) → Expr (.vectorT n) → Expr (.vectorT m)
  /-- Vector element lookup at a finite index. -/
  | lookup (n : ℕ) : Expr (.vectorT n) → Expr (.indexT n) → Expr .realT

/-- Monomorphic list of Boolean LDL expressions with a fixed negation flag `x`. -/
inductive ExprList : Flag → Type where
  /-- Empty list of Boolean formulas. -/
  | nil (x : Flag) : ExprList x
  /-- Prepending a Boolean formula to a list of Boolean formulas. -/
  | cons {x : Flag} : Expr (.boolT x) → ExprList x → ExprList x
end

/-- Convert an `ExprList x` to a standard `List (Expr (.boolT x))`. -/
def ExprList.toList {x : Flag} : ExprList x → List (Expr (.boolT x))
  | .nil _ => []
  | .cons e s => e :: s.toList

/-- Convert a standard `List (Expr (.boolT x))` to an `ExprList x`. -/
def ExprList.ofList {x : Flag} : List (Expr (.boolT x)) → ExprList x
  | [] => .nil x
  | e :: s => .cons e (ExprList.ofList s)

@[simp] theorem ExprList.toList_nil (x : Flag) : (ExprList.nil x).toList = [] := by rfl

@[simp] theorem ExprList.toList_cons {x : Flag} (e : Expr (.boolT x)) (s : ExprList x) :
    (ExprList.cons e s).toList = e :: s.toList := by rfl

@[simp] theorem ExprList.ofList_nil (x : Flag) :
    ExprList.ofList (x := x) [] = .nil x := by rfl

@[simp] theorem ExprList.ofList_cons {x : Flag} (e : Expr (.boolT x))
    (s : List (Expr (.boolT x))) :
    ExprList.ofList (e :: s) = .cons e (ExprList.ofList s) := by rfl

@[simp] theorem ExprList.toList_ofList {x : Flag} (s : List (Expr (.boolT x))) :
    (ExprList.ofList s).toList = s := by
  induction s with
  | nil => rfl
  | cons e s ih => simp [ih]

@[simp] theorem ExprList.ofList_toList {x : Flag} :
    ∀ s : ExprList x, ExprList.ofList s.toList = s
  | .nil _ => by rfl
  | .cons e s => by simp [ExprList.ofList_toList s]

/-- Equivalence between `ExprList x` and `List (Expr (.boolT x))`. -/
def ExprList.equivList (x : Flag) : ExprList x ≃ List (Expr (.boolT x)) where
  toFun := ExprList.toList
  invFun := ExprList.ofList
  left_inv := ExprList.ofList_toList
  right_inv := ExprList.toList_ofList

@[simp] theorem ExprList.equivList_apply (x : Flag) (s : ExprList x) :
    ExprList.equivList x s = s.toList := by rfl

@[simp] theorem ExprList.equivList_symm_apply (x : Flag) (s : List (Expr (.boolT x))) :
    (ExprList.equivList x).symm s = ExprList.ofList s := by rfl

/-- `n`-ary conjunction from a standard `List` of Boolean formulas. -/
abbrev Expr.andList (x : Flag) (s : List (Expr (.boolT x))) : Expr (.boolT x) :=
  .and x (ExprList.ofList s)

/-- `n`-ary disjunction from a standard `List` of Boolean formulas. -/
abbrev Expr.orList (x : Flag) (s : List (Expr (.boolT x))) : Expr (.boolT x) :=
  .or x (ExprList.ofList s)

/-- Binary conjunction shorthand (`a `/\` b`, Section 3.1). -/
abbrev Expr.and2 {x : Flag} (e₁ e₂ : Expr (.boolT x)) : Expr (.boolT x) :=
  Expr.andList x [e₁, e₂]

/-- Binary disjunction shorthand (`a `\/` b`, Section 3.1). -/
abbrev Expr.or2 {x : Flag} (e₁ e₂ : Expr (.boolT x)) : Expr (.boolT x) :=
  Expr.orList x [e₁, e₂]

/-- Less-than-or-equal atomic comparison shorthand (`e₁ `<=` e₂`, Section 3.1). -/
abbrev Expr.le {x : Flag} (e₁ e₂ : Expr .realT) : Expr (.boolT x) :=
  .cmp x .le e₁ e₂

/-- Equality atomic comparison shorthand (`e₁ `=` e₂`, Section 3.1). -/
abbrev Expr.eq {x : Flag} (e₁ e₂ : Expr .realT) : Expr (.boolT x) :=
  .cmp x .eq e₁ e₂

/-- Semantic target type for real-valued differentiable logics (`type_translation`, Section 3.2). -/
@[expose] def TypeTranslation : LDLType → Type
  | .boolT _ => ℝ
  | .realT => ℝ
  | .vectorT n => Fin n → ℝ
  | .indexT n => Fin n
  | .funT n m => (Fin n → ℝ) → (Fin m → ℝ)

/-- Semantic target type for the classical Boolean interpretation (Table 1). -/
@[expose] def BoolTypeTranslation : LDLType → Type
  | .boolT _ => Bool
  | .realT => ℝ
  | .vectorT n => Fin n → ℝ
  | .indexT n => Fin n
  | .funT n m => (Fin n → ℝ) → (Fin m → ℝ)

/-- Semantic target type for extended-real differentiable logics (`ereal_type_translation`,
Section 3.2). -/
@[expose] def ERealTypeTranslation : LDLType → Type
  | .boolT _ => EReal
  | .realT => ℝ
  | .vectorT n => Fin n → ℝ
  | .indexT n => Fin n
  | .funT n m => (Fin n → ℝ) → (Fin m → ℝ)

/-- Evaluation of an index-typed LDL expression to `Fin n`. -/
def evalIdxExpr {n : ℕ} : Expr (.indexT n) → Fin n
  | .idx _ i => i

/-- Evaluation of a function-typed LDL expression to `(Fin n → ℝ) → (Fin m → ℝ)`. -/
def evalFunExpr {n m : ℕ} : Expr (.funT n m) → (Fin n → ℝ) → (Fin m → ℝ)
  | .fn _ _ f => f

/-- Evaluation of a vector-typed LDL expression to `Fin n → ℝ`. -/
def evalVecExpr : {n : ℕ} → Expr (.vectorT n) → Fin n → ℝ
  | _, .vec _ v => v
  | _, .app _ _ f v => evalFunExpr f (evalVecExpr v)

/-- Evaluation of a real-typed LDL expression to `ℝ`. -/
def evalRealExpr : Expr .realT → ℝ
  | .real r => r
  | .lookup _ v i => evalVecExpr v (evalIdxExpr i)

@[simp] theorem evalIdxExpr_idx {n : ℕ} (i : Fin n) : evalIdxExpr (.idx n i) = i := by rfl

@[simp] theorem evalFunExpr_fn {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) :
    evalFunExpr (.fn n m f) = f := by rfl

@[simp] theorem evalVecExpr_vec {n : ℕ} (v : Fin n → ℝ) : evalVecExpr (.vec n v) = v := by
  simp [evalVecExpr]

@[simp] theorem evalVecExpr_app {n m : ℕ} (f : Expr (.funT n m)) (v : Expr (.vectorT n)) :
    evalVecExpr (.app n m f v) = evalFunExpr f (evalVecExpr v) := by
  simp [evalVecExpr]

@[simp] theorem evalRealExpr_real (r : ℝ) : evalRealExpr (.real r) = r := by rfl

@[simp] theorem evalRealExpr_lookup {n : ℕ} (v : Expr (.vectorT n)) (i : Expr (.indexT n)) :
    evalRealExpr (.lookup n v i) = evalVecExpr v (evalIdxExpr i) := by rfl

mutual
/-- Dependent induction principle on Boolean LDL expressions with negation enabled
(`Expr boolTDef`, Section 4.2). -/
theorem Expr.boolDefRec {motive : Expr boolTDef → Prop}
    (hbool : ∀ b, motive (.bool .defined b))
    (hand : ∀ s : ExprList .defined, (∀ e ∈ s.toList, motive e) → motive (.and .defined s))
    (hor : ∀ s : ExprList .defined, (∀ e ∈ s.toList, motive e) → motive (.or .defined s))
    (hnot : ∀ e, motive e → motive (.not e))
    (hcmp : ∀ c e₁ e₂, motive (.cmp .defined c e₁ e₂)) :
    ∀ e : Expr boolTDef, motive e
  | .bool .defined b => hbool b
  | .and .defined s => hand s (ExprList.boolDefRec hbool hand hor hnot hcmp s)
  | .or .defined s => hor s (ExprList.boolDefRec hbool hand hor hnot hcmp s)
  | .not e => hnot e (Expr.boolDefRec hbool hand hor hnot hcmp e)
  | .cmp .defined c e₁ e₂ => hcmp c e₁ e₂
termination_by e => sizeOf e

/-- Auxiliary structural recursion helper for `Expr.boolDefRec` on `ExprList .defined`. -/
private theorem ExprList.boolDefRec {motive : Expr boolTDef → Prop}
    (hbool : ∀ b, motive (.bool .defined b))
    (hand : ∀ s : ExprList .defined, (∀ e ∈ s.toList, motive e) → motive (.and .defined s))
    (hor : ∀ s : ExprList .defined, (∀ e ∈ s.toList, motive e) → motive (.or .defined s))
    (hnot : ∀ e, motive e → motive (.not e))
    (hcmp : ∀ c e₁ e₂, motive (.cmp .defined c e₁ e₂)) :
    ∀ s : ExprList .defined, ∀ e ∈ s.toList, motive e
  | .nil _, _, h => nomatch h
  | .cons e₀ s, e, h => by
    simp only [ExprList.toList_cons, List.mem_cons] at h
    rcases h with hEq | hmem
    · rw [hEq]
      exact Expr.boolDefRec hbool hand hor hnot hcmp e₀
    · exact ExprList.boolDefRec hbool hand hor hnot hcmp s e hmem
termination_by s _ _ => sizeOf s
end

mutual
/-- Dependent induction principle on negation-free Boolean LDL expressions
(`Expr boolTUndef`, Section 4.2). -/
theorem Expr.boolUndefRec {motive : Expr boolTUndef → Prop}
    (hbool : ∀ b, motive (.bool .undefined b))
    (hand : ∀ s : ExprList .undefined, (∀ e ∈ s.toList, motive e) → motive (.and .undefined s))
    (hor : ∀ s : ExprList .undefined, (∀ e ∈ s.toList, motive e) → motive (.or .undefined s))
    (hcmp : ∀ c e₁ e₂, motive (.cmp .undefined c e₁ e₂)) :
    ∀ e : Expr boolTUndef, motive e
  | .bool .undefined b => hbool b
  | .and .undefined s => hand s (ExprList.boolUndefRec hbool hand hor hcmp s)
  | .or .undefined s => hor s (ExprList.boolUndefRec hbool hand hor hcmp s)
  | .cmp .undefined c e₁ e₂ => hcmp c e₁ e₂
termination_by e => sizeOf e

/-- Auxiliary structural recursion helper for `Expr.boolUndefRec` on `ExprList .undefined`. -/
private theorem ExprList.boolUndefRec {motive : Expr boolTUndef → Prop}
    (hbool : ∀ b, motive (.bool .undefined b))
    (hand : ∀ s : ExprList .undefined, (∀ e ∈ s.toList, motive e) → motive (.and .undefined s))
    (hor : ∀ s : ExprList .undefined, (∀ e ∈ s.toList, motive e) → motive (.or .undefined s))
    (hcmp : ∀ c e₁ e₂, motive (.cmp .undefined c e₁ e₂)) :
    ∀ s : ExprList .undefined, ∀ e ∈ s.toList, motive e
  | .nil _, _, h => nomatch h
  | .cons e₀ s, e, h => by
    simp only [ExprList.toList_cons, List.mem_cons] at h
    rcases h with hEq | hmem
    · rw [hEq]
      exact Expr.boolUndefRec hbool hand hor hcmp e₀
    · exact ExprList.boolUndefRec hbool hand hor hcmp s e hmem
termination_by s _ _ => sizeOf s
end

mutual
/-- Flag-polymorphic dependent induction principle on Boolean LDL expressions `Expr (.boolT x)`. -/
theorem Expr.boolRec {motive : {x : Flag} → Expr (.boolT x) → Prop}
    (hbool : ∀ x b, motive (.bool x b))
    (hand : ∀ x (s : ExprList x), (∀ e ∈ s.toList, motive e) → motive (.and x s))
    (hor : ∀ x (s : ExprList x), (∀ e ∈ s.toList, motive e) → motive (.or x s))
    (hnot : ∀ e, motive e → motive (.not e))
    (hcmp : ∀ x c e₁ e₂, motive (.cmp x c e₁ e₂)) :
    ∀ {x : Flag} (e : Expr (.boolT x)), motive e
  | x, .bool _ b => hbool x b
  | x, .and _ s => hand x s (ExprList.boolRec hbool hand hor hnot hcmp s)
  | x, .or _ s => hor x s (ExprList.boolRec hbool hand hor hnot hcmp s)
  | _, .not e => hnot e (Expr.boolRec hbool hand hor hnot hcmp e)
  | x, .cmp _ c e₁ e₂ => hcmp x c e₁ e₂
termination_by _ e => sizeOf e

/-- Auxiliary structural recursion helper for `Expr.boolRec` on `ExprList x`. -/
private theorem ExprList.boolRec {motive : {x : Flag} → Expr (.boolT x) → Prop}
    (hbool : ∀ x b, motive (.bool x b))
    (hand : ∀ x (s : ExprList x), (∀ e ∈ s.toList, motive e) → motive (.and x s))
    (hor : ∀ x (s : ExprList x), (∀ e ∈ s.toList, motive e) → motive (.or x s))
    (hnot : ∀ e, motive e → motive (.not e))
    (hcmp : ∀ x c e₁ e₂, motive (.cmp x c e₁ e₂)) :
    ∀ {x : Flag} (s : ExprList x), ∀ e ∈ s.toList, motive e
  | _, .nil _, _, h => nomatch h
  | _, .cons e₀ s, e, h => by
    simp only [ExprList.toList_cons, List.mem_cons] at h
    rcases h with hEq | hmem
    · rw [hEq]
      exact Expr.boolRec hbool hand hor hnot hcmp e₀
    · exact ExprList.boolRec hbool hand hor hnot hcmp s e hmem
termination_by _ s _ _ => sizeOf s
end

mutual
/-- Classical Boolean evaluation of Boolean LDL expressions (`⟦·⟧_B`, Table 1). -/
noncomputable def evalBoolFormula {x : Flag} : Expr (.boolT x) → Bool
  | .bool _ b => b
  | .and _ s => (evalBoolList s).all id
  | .or _ s => (evalBoolList s).any id
  | .not e => !evalBoolFormula e
  | .cmp _ .le e₁ e₂ =>
    by classical exact decide (evalRealExpr e₁ ≤ evalRealExpr e₂)
  | .cmp _ .eq e₁ e₂ =>
    by classical exact decide (evalRealExpr e₁ = evalRealExpr e₂)

/-- Auxiliary list evaluation for `evalBoolFormula`. -/
private noncomputable def evalBoolList {x : Flag} : ExprList x → List Bool
  | .nil _ => []
  | .cons e s => evalBoolFormula e :: evalBoolList s
end

private theorem evalBoolList_eq_map {x : Flag} :
    ∀ s : ExprList x, evalBoolList s = s.toList.map evalBoolFormula
  | .nil _ => by simp [evalBoolList]
  | .cons e s => by simp [evalBoolList, evalBoolList_eq_map s]

/-- Full Boolean interpretation on all LDL types (`⟦·⟧_B`, Table 1). -/
noncomputable def evalBool : {t : LDLType} → Expr t → BoolTypeTranslation t
  | .boolT _, e => evalBoolFormula e
  | .realT, e => evalRealExpr e
  | .vectorT _, e => evalVecExpr e
  | .indexT _, e => evalIdxExpr e
  | .funT _ _, e => evalFunExpr e

@[simp] theorem evalBoolFormula_bool {x : Flag} (b : Bool) :
    evalBoolFormula (.bool x b) = b := by simp [evalBoolFormula]

@[simp] theorem evalBoolFormula_and {x : Flag} (s : ExprList x) :
    evalBoolFormula (.and x s) = s.toList.all evalBoolFormula := by
  simp [evalBoolFormula, evalBoolList_eq_map, List.all_map]

@[simp] theorem evalBoolFormula_or {x : Flag} (s : ExprList x) :
    evalBoolFormula (.or x s) = s.toList.any evalBoolFormula := by
  simp [evalBoolFormula, evalBoolList_eq_map, List.any_map]

@[simp] theorem evalBoolFormula_not (e : Expr boolTDef) :
    evalBoolFormula (.not e) = !evalBoolFormula e := by simp [evalBoolFormula]

theorem evalBoolFormula_cmp_le_eq_true {x : Flag} (e₁ e₂ : Expr .realT) :
    evalBoolFormula (.cmp x .le e₁ e₂) = true ↔ evalRealExpr e₁ ≤ evalRealExpr e₂ := by
  classical
  simp [evalBoolFormula]

theorem evalBoolFormula_cmp_le_eq_false {x : Flag} (e₁ e₂ : Expr .realT) :
    evalBoolFormula (.cmp x .le e₁ e₂) = false ↔ ¬evalRealExpr e₁ ≤ evalRealExpr e₂ := by
  classical
  simp [evalBoolFormula]

theorem evalBoolFormula_cmp_eq_eq_true {x : Flag} (e₁ e₂ : Expr .realT) :
    evalBoolFormula (.cmp x .eq e₁ e₂) = true ↔ evalRealExpr e₁ = evalRealExpr e₂ := by
  classical
  simp [evalBoolFormula]

theorem evalBoolFormula_cmp_eq_eq_false {x : Flag} (e₁ e₂ : Expr .realT) :
    evalBoolFormula (.cmp x .eq e₁ e₂) = false ↔ evalRealExpr e₁ ≠ evalRealExpr e₂ := by
  classical
  simp [evalBoolFormula]

mutual
/-- Generic real-valued interpretation of Boolean LDL formulas parameterized by the semantic
connectives. -/
noncomputable def evalRealFormula
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} :
    Expr (.boolT x) → ℝ
  | .bool _ b => ofBool b
  | .and _ s => andOp (evalRealList ofBool andOp orOp notOp leOp eqOp s)
  | .or _ s => orOp (evalRealList ofBool andOp orOp notOp leOp eqOp s)
  | .not e => notOp (evalRealFormula ofBool andOp orOp notOp leOp eqOp e)
  | .cmp _ .le e₁ e₂ => leOp (evalRealExpr e₁) (evalRealExpr e₂)
  | .cmp _ .eq e₁ e₂ => eqOp (evalRealExpr e₁) (evalRealExpr e₂)

/-- Auxiliary list evaluation for `evalRealFormula`. -/
private noncomputable def evalRealList
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} :
    ExprList x → List ℝ
  | .nil _ => []
  | .cons e s =>
    evalRealFormula ofBool andOp orOp notOp leOp eqOp e ::
      evalRealList ofBool andOp orOp notOp leOp eqOp s
end

private theorem evalRealList_eq_map
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} :
    ∀ s : ExprList x,
      evalRealList ofBool andOp orOp notOp leOp eqOp s =
        s.toList.map (evalRealFormula ofBool andOp orOp notOp leOp eqOp)
  | .nil _ => by simp [evalRealList]
  | .cons e s => by simp [evalRealList, evalRealList_eq_map ofBool andOp orOp notOp leOp eqOp s]

/-- Generic real-valued interpretation on all LDL types. -/
noncomputable def evalReal
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) :
    {t : LDLType} → Expr t → TypeTranslation t
  | .boolT _, e => evalRealFormula ofBool andOp orOp notOp leOp eqOp e
  | .realT, e => evalRealExpr e
  | .vectorT _, e => evalVecExpr e
  | .indexT _, e => evalIdxExpr e
  | .funT _ _, e => evalFunExpr e

@[simp] theorem evalRealFormula_bool (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} (b : Bool) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.bool x b) = ofBool b := by
  simp [evalRealFormula]

@[simp] theorem evalRealFormula_and (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} (s : ExprList x) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.and x s) =
      andOp (s.toList.map (evalRealFormula ofBool andOp orOp notOp leOp eqOp)) := by
  simp [evalRealFormula, evalRealList_eq_map]

@[simp] theorem evalRealFormula_or (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} (s : ExprList x) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.or x s) =
      orOp (s.toList.map (evalRealFormula ofBool andOp orOp notOp leOp eqOp)) := by
  simp [evalRealFormula, evalRealList_eq_map]

@[simp] theorem evalRealFormula_not (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) (e : Expr boolTDef) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.not e) =
      notOp (evalRealFormula ofBool andOp orOp notOp leOp eqOp e) := by
  simp [evalRealFormula]

@[simp] theorem evalRealFormula_cmp_le (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.cmp x .le e₁ e₂) =
      leOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalRealFormula]

@[simp] theorem evalRealFormula_cmp_eq (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (notOp : ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalRealFormula ofBool andOp orOp notOp leOp eqOp (.cmp x .eq e₁ e₂) =
      eqOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalRealFormula]

mutual
/-- Generic real-valued interpretation for negation-free Boolean formulas (`Expr boolTUndef`). -/
noncomputable def evalRealUndefFormula
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) :
    Expr boolTUndef → ℝ
  | .bool .undefined b => ofBool b
  | .and .undefined s => andOp (evalRealUndefList ofBool andOp orOp leOp eqOp s)
  | .or .undefined s => orOp (evalRealUndefList ofBool andOp orOp leOp eqOp s)
  | .cmp .undefined .le e₁ e₂ => leOp (evalRealExpr e₁) (evalRealExpr e₂)
  | .cmp .undefined .eq e₁ e₂ => eqOp (evalRealExpr e₁) (evalRealExpr e₂)

/-- Auxiliary list evaluation for `evalRealUndefFormula`. -/
private noncomputable def evalRealUndefList
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) :
    ExprList .undefined → List ℝ
  | .nil _ => []
  | .cons e s =>
    evalRealUndefFormula ofBool andOp orOp leOp eqOp e ::
      evalRealUndefList ofBool andOp orOp leOp eqOp s
end

private theorem evalRealUndefList_eq_map
    (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ) (leOp eqOp : ℝ → ℝ → ℝ) :
    ∀ s : ExprList .undefined,
      evalRealUndefList ofBool andOp orOp leOp eqOp s =
        s.toList.map (evalRealUndefFormula ofBool andOp orOp leOp eqOp)
  | .nil _ => by simp [evalRealUndefList]
  | .cons e s => by simp [evalRealUndefList, evalRealUndefList_eq_map ofBool andOp orOp leOp eqOp s]

@[simp] theorem evalRealUndefFormula_bool (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (leOp eqOp : ℝ → ℝ → ℝ) (b : Bool) :
    evalRealUndefFormula ofBool andOp orOp leOp eqOp (.bool .undefined b) = ofBool b := by
  simp [evalRealUndefFormula]

@[simp] theorem evalRealUndefFormula_and (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (leOp eqOp : ℝ → ℝ → ℝ) (s : ExprList .undefined) :
    evalRealUndefFormula ofBool andOp orOp leOp eqOp (.and .undefined s) =
      andOp (s.toList.map (evalRealUndefFormula ofBool andOp orOp leOp eqOp)) := by
  simp [evalRealUndefFormula, evalRealUndefList_eq_map]

@[simp] theorem evalRealUndefFormula_or (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (leOp eqOp : ℝ → ℝ → ℝ) (s : ExprList .undefined) :
    evalRealUndefFormula ofBool andOp orOp leOp eqOp (.or .undefined s) =
      orOp (s.toList.map (evalRealUndefFormula ofBool andOp orOp leOp eqOp)) := by
  simp [evalRealUndefFormula, evalRealUndefList_eq_map]

@[simp] theorem evalRealUndefFormula_cmp_le (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (leOp eqOp : ℝ → ℝ → ℝ) (e₁ e₂ : Expr .realT) :
    evalRealUndefFormula ofBool andOp orOp leOp eqOp (.cmp .undefined .le e₁ e₂) =
      leOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalRealUndefFormula]

@[simp] theorem evalRealUndefFormula_cmp_eq (ofBool : Bool → ℝ) (andOp orOp : List ℝ → ℝ)
    (leOp eqOp : ℝ → ℝ → ℝ) (e₁ e₂ : Expr .realT) :
    evalRealUndefFormula ofBool andOp orOp leOp eqOp (.cmp .undefined .eq e₁ e₂) =
      eqOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalRealUndefFormula]

mutual
/-- Generic extended-real interpretation of Boolean LDL formulas. -/
noncomputable def evalERealFormula
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} :
    Expr (.boolT x) → EReal
  | .bool _ b => ofBool b
  | .and _ s => andOp (evalERealList ofBool andOp orOp notOp leOp eqOp s)
  | .or _ s => orOp (evalERealList ofBool andOp orOp notOp leOp eqOp s)
  | .not e => notOp (evalERealFormula ofBool andOp orOp notOp leOp eqOp e)
  | .cmp _ .le e₁ e₂ => leOp (evalRealExpr e₁) (evalRealExpr e₂)
  | .cmp _ .eq e₁ e₂ => eqOp (evalRealExpr e₁) (evalRealExpr e₂)

/-- Auxiliary list evaluation for `evalERealFormula`. -/
private noncomputable def evalERealList
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} :
    ExprList x → List EReal
  | .nil _ => []
  | .cons e s =>
    evalERealFormula ofBool andOp orOp notOp leOp eqOp e ::
      evalERealList ofBool andOp orOp notOp leOp eqOp s
end

private theorem evalERealList_eq_map
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} :
    ∀ s : ExprList x,
      evalERealList ofBool andOp orOp notOp leOp eqOp s =
        s.toList.map (evalERealFormula ofBool andOp orOp notOp leOp eqOp)
  | .nil _ => by simp [evalERealList]
  | .cons e s => by simp [evalERealList, evalERealList_eq_map ofBool andOp orOp notOp leOp eqOp s]

/-- Generic extended-real interpretation on all LDL types. -/
noncomputable def evalEReal
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) :
    {t : LDLType} → Expr t → ERealTypeTranslation t
  | .boolT _, e => evalERealFormula ofBool andOp orOp notOp leOp eqOp e
  | .realT, e => evalRealExpr e
  | .vectorT _, e => evalVecExpr e
  | .indexT _, e => evalIdxExpr e
  | .funT _ _, e => evalFunExpr e

@[simp] theorem evalERealFormula_bool (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} (b : Bool) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.bool x b) = ofBool b := by
  simp [evalERealFormula]

@[simp] theorem evalERealFormula_and (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} (s : ExprList x) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.and x s) =
      andOp (s.toList.map (evalERealFormula ofBool andOp orOp notOp leOp eqOp)) := by
  simp [evalERealFormula, evalERealList_eq_map]

@[simp] theorem evalERealFormula_or (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} (s : ExprList x) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.or x s) =
      orOp (s.toList.map (evalERealFormula ofBool andOp orOp notOp leOp eqOp)) := by
  simp [evalERealFormula, evalERealList_eq_map]

@[simp] theorem evalERealFormula_not (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (e : Expr boolTDef) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.not e) =
      notOp (evalERealFormula ofBool andOp orOp notOp leOp eqOp e) := by
  simp [evalERealFormula]

@[simp] theorem evalERealFormula_cmp_le (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.cmp x .le e₁ e₂) =
      leOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalERealFormula]

@[simp] theorem evalERealFormula_cmp_eq (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal)
    (notOp : EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) {x : Flag} (e₁ e₂ : Expr .realT) :
    evalERealFormula ofBool andOp orOp notOp leOp eqOp (.cmp x .eq e₁ e₂) =
      eqOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalERealFormula]

mutual
/-- Generic extended-real interpretation for negation-free Boolean formulas (`Expr boolTUndef`). -/
noncomputable def evalERealUndefFormula
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) :
    Expr boolTUndef → EReal
  | .bool .undefined b => ofBool b
  | .and .undefined s => andOp (evalERealUndefList ofBool andOp orOp leOp eqOp s)
  | .or .undefined s => orOp (evalERealUndefList ofBool andOp orOp leOp eqOp s)
  | .cmp .undefined .le e₁ e₂ => leOp (evalRealExpr e₁) (evalRealExpr e₂)
  | .cmp .undefined .eq e₁ e₂ => eqOp (evalRealExpr e₁) (evalRealExpr e₂)

/-- Auxiliary list evaluation for `evalERealUndefFormula`. -/
private noncomputable def evalERealUndefList
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) :
    ExprList .undefined → List EReal
  | .nil _ => []
  | .cons e s =>
    evalERealUndefFormula ofBool andOp orOp leOp eqOp e ::
      evalERealUndefList ofBool andOp orOp leOp eqOp s
end

private theorem evalERealUndefList_eq_map
    (ofBool : Bool → EReal) (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) :
    ∀ s : ExprList .undefined,
      evalERealUndefList ofBool andOp orOp leOp eqOp s =
        s.toList.map (evalERealUndefFormula ofBool andOp orOp leOp eqOp)
  | .nil _ => by simp [evalERealUndefList]
  | .cons e s => by
    simp [evalERealUndefList, evalERealUndefList_eq_map ofBool andOp orOp leOp eqOp s]

@[simp] theorem evalERealUndefFormula_bool (ofBool : Bool → EReal)
    (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (b : Bool) :
    evalERealUndefFormula ofBool andOp orOp leOp eqOp (.bool .undefined b) = ofBool b := by
  simp [evalERealUndefFormula]

@[simp] theorem evalERealUndefFormula_and (ofBool : Bool → EReal)
    (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (s : ExprList .undefined) :
    evalERealUndefFormula ofBool andOp orOp leOp eqOp (.and .undefined s) =
      andOp (s.toList.map (evalERealUndefFormula ofBool andOp orOp leOp eqOp)) := by
  simp [evalERealUndefFormula, evalERealUndefList_eq_map]

@[simp] theorem evalERealUndefFormula_or (ofBool : Bool → EReal)
    (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (s : ExprList .undefined) :
    evalERealUndefFormula ofBool andOp orOp leOp eqOp (.or .undefined s) =
      orOp (s.toList.map (evalERealUndefFormula ofBool andOp orOp leOp eqOp)) := by
  simp [evalERealUndefFormula, evalERealUndefList_eq_map]

@[simp] theorem evalERealUndefFormula_cmp_le (ofBool : Bool → EReal)
    (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (e₁ e₂ : Expr .realT) :
    evalERealUndefFormula ofBool andOp orOp leOp eqOp (.cmp .undefined .le e₁ e₂) =
      leOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalERealUndefFormula]

@[simp] theorem evalERealUndefFormula_cmp_eq (ofBool : Bool → EReal)
    (andOp orOp : List EReal → EReal) (leOp eqOp : ℝ → ℝ → EReal) (e₁ e₂ : Expr .realT) :
    evalERealUndefFormula ofBool andOp orOp leOp eqOp (.cmp .undefined .eq e₁ e₂) =
      eqOp (evalRealExpr e₁) (evalRealExpr e₂) := by
  simp [evalERealUndefFormula]

/-! ### Generic DL Properties (Definitions 1 and 2, Section 2.3) -/

/-- Definition 1 (Soundness, Section 2.3): a differentiable logic interpretation `eval` is sound if
whenever `eval e = eval (.bool x b)` for `b : Bool`, the Boolean interpretation satisfies
`evalBoolFormula e = b`. -/
def IsSound {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ (e : Expr (.boolT x)) (b : Bool), eval e = eval (.bool x b) → evalBoolFormula e = b

/-- Definition 2 (Commutativity of `n`-ary conjunction, Section 2.3): invariance of `eval (.and s)`
under arbitrary permutations of the conjunct list `s`. -/
def IsCommutativeAnd {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ s₁ s₂ : List (Expr (.boolT x)), s₁.Perm s₂ →
    eval (Expr.andList x s₁) = eval (Expr.andList x s₂)

/-- Definition 2 (Commutativity of `n`-ary disjunction, Section 2.3): invariance of `eval (.or s)`
under arbitrary permutations of the disjunct list `s`. -/
def IsCommutativeOr {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ s₁ s₂ : List (Expr (.boolT x)), s₁.Perm s₂ →
    eval (Expr.orList x s₁) = eval (Expr.orList x s₂)

/-- Definition 2 (Idempotence of `n`-ary conjunction, Section 2.3): replicating any formula
`M + 1` times under `n`-ary conjunction preserves its interpretation. -/
def IsIdempotentAnd {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ (M : ℕ) (p : Expr (.boolT x)),
    eval (Expr.andList x (List.replicate (M + 1) p)) = eval p

/-- Definition 2 (Idempotence of `n`-ary disjunction, Section 2.3): replicating any formula
`M + 1` times under `n`-ary disjunction preserves its interpretation. -/
def IsIdempotentOr {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ (M : ℕ) (p : Expr (.boolT x)),
    eval (Expr.orList x (List.replicate (M + 1) p)) = eval p

/-- Definition 2 (Associativity of conjunction, Section 2.3). -/
def IsAssociativeAnd {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ p₀ p₁ p₂ : Expr (.boolT x),
    eval (Expr.and2 (Expr.and2 p₀ p₁) p₂) = eval (Expr.and2 p₀ (Expr.and2 p₁ p₂))

/-- Definition 2 (Associativity of disjunction, Section 2.3). -/
def IsAssociativeOr {α : Type*} {x : Flag} (eval : Expr (.boolT x) → α) : Prop :=
  ∀ p₀ p₁ p₂ : Expr (.boolT x),
    eval (Expr.or2 (Expr.or2 p₀ p₁) p₂) = eval (Expr.or2 p₀ (Expr.or2 p₁ p₂))

/-- Characterization of `IsSound`. -/
theorem isSound_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsSound eval ↔
      ∀ (e : Expr (.boolT x)) (b : Bool), eval e = eval (.bool x b) → evalBoolFormula e = b :=
  Iff.rfl

/-- Characterization of `IsCommutativeAnd`. -/
theorem isCommutativeAnd_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsCommutativeAnd eval ↔
      ∀ s₁ s₂ : List (Expr (.boolT x)), s₁.Perm s₂ →
        eval (Expr.andList x s₁) = eval (Expr.andList x s₂) :=
  Iff.rfl

/-- Characterization of `IsCommutativeOr`. -/
theorem isCommutativeOr_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsCommutativeOr eval ↔
      ∀ s₁ s₂ : List (Expr (.boolT x)), s₁.Perm s₂ →
        eval (Expr.orList x s₁) = eval (Expr.orList x s₂) :=
  Iff.rfl

/-- Characterization of `IsIdempotentAnd`. -/
theorem isIdempotentAnd_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsIdempotentAnd eval ↔
      ∀ (M : ℕ) (p : Expr (.boolT x)),
        eval (Expr.andList x (List.replicate (M + 1) p)) = eval p :=
  Iff.rfl

/-- Characterization of `IsIdempotentOr`. -/
theorem isIdempotentOr_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsIdempotentOr eval ↔
      ∀ (M : ℕ) (p : Expr (.boolT x)),
        eval (Expr.orList x (List.replicate (M + 1) p)) = eval p :=
  Iff.rfl

/-- Characterization of `IsAssociativeAnd`. -/
theorem isAssociativeAnd_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsAssociativeAnd eval ↔
      ∀ p₀ p₁ p₂ : Expr (.boolT x),
        eval (Expr.and2 (Expr.and2 p₀ p₁) p₂) = eval (Expr.and2 p₀ (Expr.and2 p₁ p₂)) :=
  Iff.rfl

/-- Characterization of `IsAssociativeOr`. -/
theorem isAssociativeOr_iff {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α} :
    IsAssociativeOr eval ↔
      ∀ p₀ p₁ p₂ : Expr (.boolT x),
        eval (Expr.or2 (Expr.or2 p₀ p₁) p₂) = eval (Expr.or2 p₀ (Expr.or2 p₁ p₂)) :=
  Iff.rfl

/-- Indexed permutation formulation of commutativity matching Definition 2
`⟦∧_M (p_0, ..., p_M)⟧ = ⟦∧_M (p_{π(0)}, ..., p_{π(M)})⟧`. -/
theorem IsCommutativeAnd.of_equiv_perm {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α}
    (hcomm : IsCommutativeAnd eval) {M : ℕ} (p : Fin (M + 1) → Expr (.boolT x))
    (π : Equiv.Perm (Fin (M + 1))) :
    eval (Expr.andList x (List.ofFn p)) = eval (Expr.andList x (List.ofFn (p ∘ π))) :=
  hcomm _ _ (Equiv.Perm.ofFn_comp_perm π p).symm

/-- Indexed permutation formulation of commutativity for `n`-ary disjunction. -/
theorem IsCommutativeOr.of_equiv_perm {α : Type*} {x : Flag} {eval : Expr (.boolT x) → α}
    (hcomm : IsCommutativeOr eval) {M : ℕ} (p : Fin (M + 1) → Expr (.boolT x))
    (π : Equiv.Perm (Fin (M + 1))) :
    eval (Expr.orList x (List.ofFn p)) = eval (Expr.orList x (List.ofFn (p ∘ π))) :=
  hcomm _ _ (Equiv.Perm.ofFn_comp_perm π p).symm

/-! ### Running Example: `ε`-`δ`-Robustness (Examples 1, 3, and 5) -/

/-- LDL function expression computing the `L∞` norm `‖u‖ = maxᵢ |uᵢ|` of a vector in `ℝ^{m+1}`
as a 1-element vector (`ldl_norm_infty`, Example 5). -/
noncomputable def ldlNormInfty (m : ℕ) : Expr (.funT (m + 1) 1) :=
  .fn (m + 1) 1 (fun u _ ↦ ‖u‖)

/-- LDL vector subtraction expression (`ldl_vec_sub`, Example 5). -/
def ldlVecSub {n : ℕ} (e₁ e₂ : Expr (.vectorT n)) : Expr (.vectorT n) :=
  .app n n (.fn n n (fun u ↦ u - evalVecExpr e₂)) e₁

/-- Evaluation of `ldlVecSub` subtracts the evaluated vectors. -/
@[simp] theorem evalVecExpr_ldlVecSub {n : ℕ} (e₁ e₂ : Expr (.vectorT n)) :
    evalVecExpr (ldlVecSub e₁ e₂) = evalVecExpr e₁ - evalVecExpr e₂ := by
  simp [ldlVecSub]

/-- Evaluation of `ldlNormInfty` computes the 1-vector holding the `L∞` norm `‖u‖`. -/
@[simp] theorem evalFunExpr_ldlNormInfty (m : ℕ) :
    evalFunExpr (ldlNormInfty m) = fun u _ ↦ ‖u‖ := by
  simp [ldlNormInfty]

/-- LDL encoding of the `ε`-`δ`-robustness consequence `‖f(x) - f(v)‖_{L∞} ≤ δ`
(`eps_delta_robust`, Example 5). -/
noncomputable abbrev epsDeltaRobust {n m : ℕ} (delta : Expr .realT)
    (f : Expr (.funT (n + 1) (m + 1))) (v x : Expr (.vectorT (n + 1))) :
    Expr boolTUndef :=
  Expr.le (.lookup 1 (.app (m + 1) 1 (ldlNormInfty m)
    (ldlVecSub (.app (n + 1) (m + 1) f x) (.app (n + 1) (m + 1) f v))) (.idx 1 0)) delta

/-- Generic real-valued evaluation of `epsDeltaRobust` evaluates the `≤` comparison between
`‖f(x) - f(v)‖_{L∞}` and `δ`. -/
theorem evalRealFormula_epsDeltaRobust
    (semBool : Bool → ℝ) (semAnd semOr : List ℝ → ℝ) (semNot : ℝ → ℝ)
    (semLe semEq : ℝ → ℝ → ℝ) {n m : ℕ} (delta : Expr .realT)
    (f : Expr (.funT (n + 1) (m + 1))) (v x : Expr (.vectorT (n + 1))) :
    evalRealFormula semBool semAnd semOr semNot semLe semEq (epsDeltaRobust delta f v x) =
      semLe ‖evalFunExpr f (evalVecExpr x) - evalFunExpr f (evalVecExpr v)‖
        (evalRealExpr delta) := by
  simp [epsDeltaRobust]

/-- Boolean evaluation of `epsDeltaRobust` characterizes `‖f(x) - f(v)‖_{L∞} ≤ δ`. -/
theorem evalBoolFormula_epsDeltaRobust_eq_true {n m : ℕ} (delta : Expr .realT)
    (f : Expr (.funT (n + 1) (m + 1))) (v x : Expr (.vectorT (n + 1))) :
    evalBoolFormula (epsDeltaRobust delta f v x) = true ↔
      ‖evalFunExpr f (evalVecExpr x) - evalFunExpr f (evalVecExpr v)‖ ≤ evalRealExpr delta := by
  simp [epsDeltaRobust, evalBoolFormula_cmp_le_eq_true]

end Papers.arxiv_2403_13700
