module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi,
   "Algorithmically Expressive, Always-Terminating Model for Reversible Computation",
   arXiv:2402.19012, https://arxiv.org/abs/2402.19012. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Union

import Mathlib.Tactic.Linarith

/-!
# Syntax and Operational Semantics of `For_est` (`arXiv:2402.19012`, Section 2)

This module formalizes Section 2 of Matteo Palazzo and Luca Roversi,
*Algorithmically Expressive, Always-Terminating Model for Reversible Computation*
(`arXiv:2402.19012`):

- Arithmetical expressions (`AExpr`, $\mathcal{Z}$) and boolean expressions (`BExpr`, $\mathcal{B}$)
  with their variable domains (Definition 1, `definition:Set of expressions`).
- Raw terms (`ForestTerm`), their domains (`dom`) and writable domains (`wdom`), the literal
  well-formedness predicate (`IsLiteralWF`, Definition 2), and the strengthened well-formedness
  predicate (`IsWF`) additionally requiring the leading variable `i` not to occur in the bound
  expressions `e_u, e_v` so that termination and reversibility hold.
- Syntactic term inversion (`ForestTerm.inv`, Definition 3) and leading variables
  (`ForestTerm.lead`, Notation 1).
- Total integer states (`State`, Definition 4), expression evaluation (Definition 5, Figure 2),
  the extended syntax `FExtBExpr` / `FExtTerm` (Definition 6), and the deterministic big-step
  operational semantics `EvalFExt` together with its derivation-size step-counted counterpart
  `EvalFExtStep` (Definition 7, Figure 3, Definition 8, Remark 2).
-/

namespace Papers.arxiv_2402_19012

public section

universe u

variable {V : Type u}

/-! ## Expressions (Definition 1) -/

/-- Arithmetical expressions $\mathcal{Z}$ over variables `V` (Definition 1.1). -/
inductive AExpr (V : Type u) : Type u where
  /-- Integer literal. -/
  | const (n : ℤ) : AExpr V
  /-- Variable occurrence. -/
  | var (x : V) : AExpr V
  /-- Sum of two arithmetical expressions. -/
  | add (e₁ e₂ : AExpr V) : AExpr V
  /-- Difference of two arithmetical expressions. -/
  | sub (e₁ e₂ : AExpr V) : AExpr V
  deriving DecidableEq

/-- Boolean expressions $\mathcal{B}$ over variables `V` (Definition 1.2). -/
inductive BExpr (V : Type u) : Type u where
  /-- Boolean constant `0` (false). -/
  | false : BExpr V
  /-- Boolean constant `1` (true). -/
  | true : BExpr V
  /-- Equality test `e₁ = e₂` between arithmetical expressions. -/
  | eq (e₁ e₂ : AExpr V) : BExpr V
  /-- Logical disjunction `b₁ or b₂`. -/
  | or (b₁ b₂ : BExpr V) : BExpr V
  /-- Logical conjunction `b₁ and b₂`. -/
  | and (b₁ b₂ : BExpr V) : BExpr V
  /-- Logical negation `!b`. -/
  | not (b : BExpr V) : BExpr V
  deriving DecidableEq

/-- Extended boolean expressions of $\mathcal{F}_{\mathrm{ext}}$, adding `<=` and `>`
(Definition 6). -/
inductive FExtBExpr (V : Type u) : Type u where
  /-- Boolean constant `0` (false). -/
  | false : FExtBExpr V
  /-- Boolean constant `1` (true). -/
  | true : FExtBExpr V
  /-- Equality test `e₁ = e₂`. -/
  | eq (e₁ e₂ : AExpr V) : FExtBExpr V
  /-- Order comparison `e₁ <= e₂`. -/
  | le (e₁ e₂ : AExpr V) : FExtBExpr V
  /-- Strict order comparison `e₁ > e₂`. -/
  | gt (e₁ e₂ : AExpr V) : FExtBExpr V
  /-- Logical disjunction `b₁ or b₂`. -/
  | or (b₁ b₂ : FExtBExpr V) : FExtBExpr V
  /-- Logical conjunction `b₁ and b₂`. -/
  | and (b₁ b₂ : FExtBExpr V) : FExtBExpr V
  /-- Logical negation `!b`. -/
  | not (b : FExtBExpr V) : FExtBExpr V
  deriving DecidableEq

/-- Canonical embedding of `BExpr V` into `FExtBExpr V`. -/
def BExpr.toExt : BExpr V → FExtBExpr V
  | .false => .false
  | .true => .true
  | .eq e₁ e₂ => .eq e₁ e₂
  | .or b₁ b₂ => .or b₁.toExt b₂.toExt
  | .and b₁ b₂ => .and b₁.toExt b₂.toExt
  | .not b => .not b.toExt

@[simp] theorem BExpr.toExt_false : (BExpr.false : BExpr V).toExt = .false := by rfl
@[simp] theorem BExpr.toExt_true : (BExpr.true : BExpr V).toExt = .true := by rfl
@[simp] theorem BExpr.toExt_eq (e₁ e₂ : AExpr V) :
    (BExpr.eq e₁ e₂).toExt = .eq e₁ e₂ := by rfl
@[simp] theorem BExpr.toExt_or (b₁ b₂ : BExpr V) :
    (BExpr.or b₁ b₂).toExt = .or b₁.toExt b₂.toExt := by rfl
@[simp] theorem BExpr.toExt_and (b₁ b₂ : BExpr V) :
    (BExpr.and b₁ b₂).toExt = .and b₁.toExt b₂.toExt := by rfl
@[simp] theorem BExpr.toExt_not (b : BExpr V) :
    (BExpr.not b).toExt = .not b.toExt := by rfl

/-- Set of variables occurring in an arithmetical expression $\mathrm{Dom}(e)$ (Definition 1.1). -/
def AExpr.dom [DecidableEq V] : AExpr V → Finset V
  | .const _ => ∅
  | .var x => {x}
  | .add e₁ e₂ => e₁.dom ∪ e₂.dom
  | .sub e₁ e₂ => e₁.dom ∪ e₂.dom

@[simp] theorem AExpr.dom_const [DecidableEq V] (n : ℤ) :
    (AExpr.const n : AExpr V).dom = ∅ := by rfl
@[simp] theorem AExpr.dom_var [DecidableEq V] (x : V) : (AExpr.var x).dom = {x} := by rfl
@[simp] theorem AExpr.dom_add [DecidableEq V] (e₁ e₂ : AExpr V) :
    (AExpr.add e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl
@[simp] theorem AExpr.dom_sub [DecidableEq V] (e₁ e₂ : AExpr V) :
    (AExpr.sub e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl

/-- Set of variables occurring in a boolean expression $\mathrm{Dom}(b)$ (Definition 1.2). -/
def BExpr.dom [DecidableEq V] : BExpr V → Finset V
  | .false => ∅
  | .true => ∅
  | .eq e₁ e₂ => e₁.dom ∪ e₂.dom
  | .or b₁ b₂ => b₁.dom ∪ b₂.dom
  | .and b₁ b₂ => b₁.dom ∪ b₂.dom
  | .not b => b.dom

@[simp] theorem BExpr.dom_false [DecidableEq V] : (BExpr.false : BExpr V).dom = ∅ := by rfl
@[simp] theorem BExpr.dom_true [DecidableEq V] : (BExpr.true : BExpr V).dom = ∅ := by rfl
@[simp] theorem BExpr.dom_eq [DecidableEq V] (e₁ e₂ : AExpr V) :
    (BExpr.eq e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl
@[simp] theorem BExpr.dom_or [DecidableEq V] (b₁ b₂ : BExpr V) :
    (BExpr.or b₁ b₂).dom = b₁.dom ∪ b₂.dom := by rfl
@[simp] theorem BExpr.dom_and [DecidableEq V] (b₁ b₂ : BExpr V) :
    (BExpr.and b₁ b₂).dom = b₁.dom ∪ b₂.dom := by rfl
@[simp] theorem BExpr.dom_not [DecidableEq V] (b : BExpr V) :
    (BExpr.not b).dom = b.dom := by rfl

/-- Set of variables occurring in an extended boolean expression. -/
def FExtBExpr.dom [DecidableEq V] : FExtBExpr V → Finset V
  | .false => ∅
  | .true => ∅
  | .eq e₁ e₂ => e₁.dom ∪ e₂.dom
  | .le e₁ e₂ => e₁.dom ∪ e₂.dom
  | .gt e₁ e₂ => e₁.dom ∪ e₂.dom
  | .or b₁ b₂ => b₁.dom ∪ b₂.dom
  | .and b₁ b₂ => b₁.dom ∪ b₂.dom
  | .not b => b.dom

@[simp] theorem FExtBExpr.dom_false [DecidableEq V] :
    (FExtBExpr.false : FExtBExpr V).dom = ∅ := by rfl
@[simp] theorem FExtBExpr.dom_true [DecidableEq V] :
    (FExtBExpr.true : FExtBExpr V).dom = ∅ := by rfl
@[simp] theorem FExtBExpr.dom_eq [DecidableEq V] (e₁ e₂ : AExpr V) :
    (FExtBExpr.eq e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl
@[simp] theorem FExtBExpr.dom_le [DecidableEq V] (e₁ e₂ : AExpr V) :
    (FExtBExpr.le e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl
@[simp] theorem FExtBExpr.dom_gt [DecidableEq V] (e₁ e₂ : AExpr V) :
    (FExtBExpr.gt e₁ e₂).dom = e₁.dom ∪ e₂.dom := by rfl
@[simp] theorem FExtBExpr.dom_or [DecidableEq V] (b₁ b₂ : FExtBExpr V) :
    (FExtBExpr.or b₁ b₂).dom = b₁.dom ∪ b₂.dom := by rfl
@[simp] theorem FExtBExpr.dom_and [DecidableEq V] (b₁ b₂ : FExtBExpr V) :
    (FExtBExpr.and b₁ b₂).dom = b₁.dom ∪ b₂.dom := by rfl
@[simp] theorem FExtBExpr.dom_not [DecidableEq V] (b : FExtBExpr V) :
    (FExtBExpr.not b).dom = b.dom := by rfl

/-- Embedding a `BExpr` into `FExtBExpr` preserves its variable domain. -/
@[simp] theorem BExpr.dom_toExt [DecidableEq V] (b : BExpr V) : b.toExt.dom = b.dom := by
  induction b with
  | false | true | eq _ _ => rfl
  | or b₁ b₂ ih₁ ih₂ => simp only [toExt_or, FExtBExpr.dom_or, dom_or, ih₁, ih₂]
  | and b₁ b₂ ih₁ ih₂ => simp only [toExt_and, FExtBExpr.dom_and, dom_and, ih₁, ih₂]
  | not b ih => simp only [toExt_not, FExtBExpr.dom_not, dom_not, ih]

/-! ## States and Expression Evaluation (Definitions 4–5, Figure 2) -/

/-- Total map from variables `V` to integers $\mathbb{Z}$ (Definition 4). -/
abbrev State (V : Type u) : Type u := V → ℤ

/-- Outcome configuration in $\Sigma \cup \{\bot\}$, with `some σ` representing $\sigma \in \Sigma$
and `none` representing failure $\bot$ (Definition 7). -/
abbrev Config (V : Type u) : Type u := Option (State V)

/-- Evaluation of arithmetical expressions in a state `σ` (Definition 5). -/
def evalA (σ : State V) : AExpr V → ℤ
  | .const n => n
  | .var x => σ x
  | .add e₁ e₂ => evalA σ e₁ + evalA σ e₂
  | .sub e₁ e₂ => evalA σ e₁ - evalA σ e₂

@[simp] theorem evalA_const (σ : State V) (n : ℤ) : evalA σ (.const n) = n := by rfl
@[simp] theorem evalA_var (σ : State V) (x : V) : evalA σ (.var x) = σ x := by rfl
@[simp] theorem evalA_add (σ : State V) (e₁ e₂ : AExpr V) :
    evalA σ (.add e₁ e₂) = evalA σ e₁ + evalA σ e₂ := by rfl
@[simp] theorem evalA_sub (σ : State V) (e₁ e₂ : AExpr V) :
    evalA σ (.sub e₁ e₂) = evalA σ e₁ - evalA σ e₂ := by rfl

/-- Evaluation of boolean expressions to `{0, 1} ⊆ ℤ` via the polynomial clauses of Figure 2
(Definition 5). -/
def evalB (σ : State V) : BExpr V → ℤ
  | .false => 0
  | .true => 1
  | .eq e₁ e₂ => if evalA σ e₁ = evalA σ e₂ then 1 else 0
  | .or b₁ b₂ =>
      let m := evalB σ b₁
      let n := evalB σ b₂
      m + n - m * n
  | .and b₁ b₂ => evalB σ b₁ * evalB σ b₂
  | .not b => 1 - evalB σ b

@[simp] theorem evalB_false (σ : State V) : evalB σ .false = 0 := by rfl
@[simp] theorem evalB_true (σ : State V) : evalB σ .true = 1 := by rfl
@[simp] theorem evalB_eq (σ : State V) (e₁ e₂ : AExpr V) :
    evalB σ (.eq e₁ e₂) = if evalA σ e₁ = evalA σ e₂ then 1 else 0 := by rfl
@[simp] theorem evalB_or (σ : State V) (b₁ b₂ : BExpr V) :
    evalB σ (.or b₁ b₂) = evalB σ b₁ + evalB σ b₂ - evalB σ b₁ * evalB σ b₂ := by rfl
@[simp] theorem evalB_and (σ : State V) (b₁ b₂ : BExpr V) :
    evalB σ (.and b₁ b₂) = evalB σ b₁ * evalB σ b₂ := by rfl
@[simp] theorem evalB_not (σ : State V) (b : BExpr V) :
    evalB σ (.not b) = 1 - evalB σ b := by rfl

/-- Evaluation of extended boolean expressions to `{0, 1} ⊆ ℤ` (Definitions 5–6). -/
def evalExtB (σ : State V) : FExtBExpr V → ℤ
  | .false => 0
  | .true => 1
  | .eq e₁ e₂ => if evalA σ e₁ = evalA σ e₂ then 1 else 0
  | .le e₁ e₂ => if evalA σ e₁ ≤ evalA σ e₂ then 1 else 0
  | .gt e₁ e₂ => if evalA σ e₁ > evalA σ e₂ then 1 else 0
  | .or b₁ b₂ =>
      let m := evalExtB σ b₁
      let n := evalExtB σ b₂
      m + n - m * n
  | .and b₁ b₂ => evalExtB σ b₁ * evalExtB σ b₂
  | .not b => 1 - evalExtB σ b

@[simp] theorem evalExtB_false (σ : State V) : evalExtB σ .false = 0 := by rfl
@[simp] theorem evalExtB_true (σ : State V) : evalExtB σ .true = 1 := by rfl
@[simp] theorem evalExtB_eq (σ : State V) (e₁ e₂ : AExpr V) :
    evalExtB σ (.eq e₁ e₂) = if evalA σ e₁ = evalA σ e₂ then 1 else 0 := by rfl
@[simp] theorem evalExtB_le (σ : State V) (e₁ e₂ : AExpr V) :
    evalExtB σ (.le e₁ e₂) = if evalA σ e₁ ≤ evalA σ e₂ then 1 else 0 := by rfl
@[simp] theorem evalExtB_gt (σ : State V) (e₁ e₂ : AExpr V) :
    evalExtB σ (.gt e₁ e₂) = if evalA σ e₁ > evalA σ e₂ then 1 else 0 := by rfl
@[simp] theorem evalExtB_or (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.or b₁ b₂) =
      evalExtB σ b₁ + evalExtB σ b₂ - evalExtB σ b₁ * evalExtB σ b₂ := by rfl
@[simp] theorem evalExtB_and (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.and b₁ b₂) = evalExtB σ b₁ * evalExtB σ b₂ := by rfl
@[simp] theorem evalExtB_not (σ : State V) (b : FExtBExpr V) :
    evalExtB σ (.not b) = 1 - evalExtB σ b := by rfl

/-- Evaluation of an embedded `BExpr` agrees with `evalB`. -/
@[simp] theorem evalExtB_toExt (σ : State V) (b : BExpr V) :
    evalExtB σ b.toExt = evalB σ b := by
  induction b with
  | false | true | eq _ _ => rfl
  | or b₁ b₂ ih₁ ih₂ => simp only [BExpr.toExt_or, evalExtB_or, evalB_or, ih₁, ih₂]
  | and b₁ b₂ ih₁ ih₂ => simp only [BExpr.toExt_and, evalExtB_and, evalB_and, ih₁, ih₂]
  | not b ih => simp only [BExpr.toExt_not, evalExtB_not, evalB_not, ih]

/-- Every extended boolean expression evaluates to `0` or `1`. -/
theorem evalExtB_zero_or_one (σ : State V) (b : FExtBExpr V) :
    evalExtB σ b = 0 ∨ evalExtB σ b = 1 := by
  induction b with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl
  | eq e₁ e₂ =>
      simp only [evalExtB_eq]
      split_ifs <;> simp
  | le e₁ e₂ =>
      simp only [evalExtB_le]
      split_ifs <;> simp
  | gt e₁ e₂ =>
      simp only [evalExtB_gt]
      split_ifs <;> simp
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [evalExtB_or]
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂ <;> simp [h₁, h₂]
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [evalExtB_and]
      rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂ <;> simp [h₁, h₂]
  | not b ih =>
      simp only [evalExtB_not]
      rcases ih with h | h <;> simp [h]

/-- Every boolean expression evaluates to `0` or `1`. -/
theorem evalB_zero_or_one (σ : State V) (b : BExpr V) :
    evalB σ b = 0 ∨ evalB σ b = 1 := by
  simpa only [evalExtB_toExt] using evalExtB_zero_or_one σ b.toExt

/-- Boolean expression `evalExtB` equals `1` iff it does not equal `0`. -/
theorem evalExtB_eq_one_iff_ne_zero (σ : State V) (b : FExtBExpr V) :
    evalExtB σ b = 1 ↔ evalExtB σ b ≠ 0 := by
  rcases evalExtB_zero_or_one σ b with h | h <;> simp [h]

/-- Boolean expression `evalExtB` equals `0` iff it does not equal `1`. -/
theorem evalExtB_eq_zero_iff_ne_one (σ : State V) (b : FExtBExpr V) :
    evalExtB σ b = 0 ↔ evalExtB σ b ≠ 1 := by
  rcases evalExtB_zero_or_one σ b with h | h <;> simp [h]

/-- Disjunction evaluates to `1` iff at least one disjunct evaluates to `1`. -/
theorem evalExtB_or_eq_one_iff (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.or b₁ b₂) = 1 ↔ evalExtB σ b₁ = 1 ∨ evalExtB σ b₂ = 1 := by
  simp only [evalExtB_or]
  rcases evalExtB_zero_or_one σ b₁ with h₁ | h₁ <;>
    rcases evalExtB_zero_or_one σ b₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- Disjunction evaluates to `0` iff both disjuncts evaluate to `0`. -/
theorem evalExtB_or_eq_zero_iff (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.or b₁ b₂) = 0 ↔ evalExtB σ b₁ = 0 ∧ evalExtB σ b₂ = 0 := by
  simp only [evalExtB_or]
  rcases evalExtB_zero_or_one σ b₁ with h₁ | h₁ <;>
    rcases evalExtB_zero_or_one σ b₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- Conjunction evaluates to `1` iff both conjuncts evaluate to `1`. -/
theorem evalExtB_and_eq_one_iff (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.and b₁ b₂) = 1 ↔ evalExtB σ b₁ = 1 ∧ evalExtB σ b₂ = 1 := by
  simp only [evalExtB_and]
  rcases evalExtB_zero_or_one σ b₁ with h₁ | h₁ <;>
    rcases evalExtB_zero_or_one σ b₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- Conjunction evaluates to `0` iff at least one conjunct evaluates to `0`. -/
theorem evalExtB_and_eq_zero_iff (σ : State V) (b₁ b₂ : FExtBExpr V) :
    evalExtB σ (.and b₁ b₂) = 0 ↔ evalExtB σ b₁ = 0 ∨ evalExtB σ b₂ = 0 := by
  simp only [evalExtB_and]
  rcases evalExtB_zero_or_one σ b₁ with h₁ | h₁ <;>
    rcases evalExtB_zero_or_one σ b₂ with h₂ | h₂ <;> simp [h₁, h₂]

/-- Negation evaluates to `1` iff its subexpression evaluates to `0`. -/
theorem evalExtB_not_eq_one_iff (σ : State V) (b : FExtBExpr V) :
    evalExtB σ (.not b) = 1 ↔ evalExtB σ b = 0 := by
  simp only [evalExtB_not]
  omega

/-- Negation evaluates to `0` iff its subexpression evaluates to `1`. -/
theorem evalExtB_not_eq_zero_iff (σ : State V) (b : FExtBExpr V) :
    evalExtB σ (.not b) = 0 ↔ evalExtB σ b = 1 := by
  simp only [evalExtB_not]
  omega

/-- Arithmetical evaluation depends only on variables in `e.dom`. -/
theorem evalA_congr [DecidableEq V] {σ τ : State V} {e : AExpr V}
    (h : ∀ x ∈ e.dom, σ x = τ x) : evalA σ e = evalA τ e := by
  induction e with
  | const n => rfl
  | var x => exact h x (by simp)
  | add e₁ e₂ ih₁ ih₂ =>
      simp only [evalA_add]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | sub e₁ e₂ ih₁ ih₂ =>
      simp only [evalA_sub]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]

/-- Boolean evaluation depends only on variables in `b.dom`. -/
theorem evalB_congr [DecidableEq V] {σ τ : State V} {b : BExpr V}
    (h : ∀ x ∈ b.dom, σ x = τ x) : evalB σ b = evalB τ b := by
  induction b with
  | false | true => rfl
  | eq e₁ e₂ =>
      simp only [evalB_eq]
      rw [evalA_congr (fun x hx => h x (by simp [hx])),
          evalA_congr (fun x hx => h x (by simp [hx]))]
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [evalB_or]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [evalB_and]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | not b ih =>
      simp only [evalB_not]
      rw [ih (fun x hx => h x (by simp [hx]))]

/-- Extended boolean evaluation depends only on variables in `b.dom`. -/
theorem evalExtB_congr [DecidableEq V] {σ τ : State V} {b : FExtBExpr V}
    (h : ∀ x ∈ b.dom, σ x = τ x) : evalExtB σ b = evalExtB τ b := by
  induction b with
  | false | true => rfl
  | eq e₁ e₂ =>
      simp only [evalExtB_eq]
      rw [evalA_congr (fun x hx => h x (by simp [hx])),
          evalA_congr (fun x hx => h x (by simp [hx]))]
  | le e₁ e₂ =>
      simp only [evalExtB_le]
      rw [evalA_congr (fun x hx => h x (by simp [hx])),
          evalA_congr (fun x hx => h x (by simp [hx]))]
  | gt e₁ e₂ =>
      simp only [evalExtB_gt]
      rw [evalA_congr (fun x hx => h x (by simp [hx])),
          evalA_congr (fun x hx => h x (by simp [hx]))]
  | or b₁ b₂ ih₁ ih₂ =>
      simp only [evalExtB_or]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | and b₁ b₂ ih₁ ih₂ =>
      simp only [evalExtB_and]
      rw [ih₁ (fun x hx => h x (by simp [hx])), ih₂ (fun x hx => h x (by simp [hx]))]
  | not b ih =>
      simp only [evalExtB_not]
      rw [ih (fun x hx => h x (by simp [hx]))]

/-! ## `For_est` Terms, Domains, Well-Formedness, and Inverses (Definitions 2–3, Notation 1) -/

/-- Raw syntax of `For_est` terms $\mathcal{F}$ (Definition 2). -/
inductive ForestTerm (V : Type u) : Type u where
  /-- No-op `skip`. -/
  | skip : ForestTerm V
  /-- Additive assignment `x += e`. -/
  | inc (x : V) (e : AExpr V) : ForestTerm V
  /-- Subtractive assignment `x -= e`. -/
  | dec (x : V) (e : AExpr V) : ForestTerm V
  /-- Sequential composition `P; Q`. -/
  | seq (P Q : ForestTerm V) : ForestTerm V
  /-- Selection `if (b) { P } else { Q }`. -/
  | ite (b : BExpr V) (P Q : ForestTerm V) : ForestTerm V
  /-- Bounded reversible iteration `from (i = e_u or e_in) to (i = e_v or e_out) { P }`. -/
  | fromTo (i : V) (e_u : AExpr V) (e_in : BExpr V)
      (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) : ForestTerm V
  deriving DecidableEq

/-- Domain $\mathrm{Dom}(P)$ of variables occurring in a `For_est` term (Definition 2). -/
def ForestTerm.dom [DecidableEq V] : ForestTerm V → Finset V
  | .skip => ∅
  | .inc x e => e.dom ∪ {x}
  | .dec x e => e.dom ∪ {x}
  | .seq P Q => P.dom ∪ Q.dom
  | .ite b P Q => b.dom ∪ P.dom ∪ Q.dom
  | .fromTo i e_u e_in e_v e_out P =>
      e_in.dom ∪ e_out.dom ∪ e_u.dom ∪ e_v.dom ∪ P.dom ∪ {i}

@[simp] theorem ForestTerm.dom_skip [DecidableEq V] :
    (ForestTerm.skip : ForestTerm V).dom = ∅ := by rfl
@[simp] theorem ForestTerm.dom_inc [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).dom = e.dom ∪ {x} := by rfl
@[simp] theorem ForestTerm.dom_dec [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).dom = e.dom ∪ {x} := by rfl
@[simp] theorem ForestTerm.dom_seq [DecidableEq V] (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).dom = P.dom ∪ Q.dom := by rfl
@[simp] theorem ForestTerm.dom_ite [DecidableEq V] (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).dom = b.dom ∪ P.dom ∪ Q.dom := by rfl
@[simp] theorem ForestTerm.dom_fromTo [DecidableEq V] (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).dom =
      e_in.dom ∪ e_out.dom ∪ e_u.dom ∪ e_v.dom ∪ P.dom ∪ {i} := by rfl

/-- Writable domain $\mathrm{WDom}(P)$ of variables potentially modified by `P` (Definition 2). -/
def ForestTerm.wdom [DecidableEq V] : ForestTerm V → Finset V
  | .skip => ∅
  | .inc x _ => {x}
  | .dec x _ => {x}
  | .seq P Q => P.wdom ∪ Q.wdom
  | .ite _ P Q => P.wdom ∪ Q.wdom
  | .fromTo i _ _ _ _ P => P.wdom ∪ {i}

@[simp] theorem ForestTerm.wdom_skip [DecidableEq V] :
    (ForestTerm.skip : ForestTerm V).wdom = ∅ := by rfl
@[simp] theorem ForestTerm.wdom_inc [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).wdom = {x} := by rfl
@[simp] theorem ForestTerm.wdom_dec [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).wdom = {x} := by rfl
@[simp] theorem ForestTerm.wdom_seq [DecidableEq V] (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).wdom = P.wdom ∪ Q.wdom := by rfl
@[simp] theorem ForestTerm.wdom_ite [DecidableEq V] (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).wdom = P.wdom ∪ Q.wdom := by rfl
@[simp] theorem ForestTerm.wdom_fromTo [DecidableEq V] (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).wdom = P.wdom ∪ {i} := by rfl

/-- Every writable variable of a `For_est` term belongs to its domain (Definition 2). -/
theorem ForestTerm.wdom_subset_dom [DecidableEq V] (P : ForestTerm V) : P.wdom ⊆ P.dom := by
  induction P with
  | skip => exact Finset.Subset.refl _
  | inc x e | dec x e => exact Finset.subset_union_right
  | seq P Q ihP ihQ => exact Finset.union_subset_union ihP ihQ
  | ite b P Q ihP ihQ =>
      intro x hx
      simp only [wdom_ite, Finset.mem_union] at hx
      simp only [dom_ite, Finset.mem_union]
      rcases hx with hx | hx
      · exact Or.inl (Or.inr (ihP hx))
      · exact Or.inr (ihQ hx)
  | fromTo i e_u e_in e_v e_out P ihP =>
      intro x hx
      simp only [wdom_fromTo, Finset.mem_union] at hx
      simp only [dom_fromTo, Finset.mem_union]
      rcases hx with hx | hx
      · exact Or.inl (Or.inr (ihP hx))
      · exact Or.inr hx

/-- Literal well-formedness predicate from Definition 2 (`main.tex:544-583`), which omits the
condition `i ∉ e_u.dom ∪ e_v.dom` in Clause 5. -/
inductive ForestTerm.IsLiteralWF [DecidableEq V] : ForestTerm V → Prop where
  /-- `skip` is well-formed. -/
  | skip : IsLiteralWF .skip
  /-- `x += e` is well-formed when `x ∉ e.dom`. -/
  | inc {x : V} {e : AExpr V} (hx : x ∉ e.dom) : IsLiteralWF (.inc x e)
  /-- `x -= e` is well-formed when `x ∉ e.dom`. -/
  | dec {x : V} {e : AExpr V} (hx : x ∉ e.dom) : IsLiteralWF (.dec x e)
  /-- `P; Q` is well-formed when `P` and `Q` are well-formed. -/
  | seq {P Q : ForestTerm V} (hP : IsLiteralWF P) (hQ : IsLiteralWF Q) :
      IsLiteralWF (.seq P Q)
  /-- `if (b) { P } else { Q }` is well-formed when `b.dom` is disjoint from `P.wdom ∪ Q.wdom`. -/
  | ite {b : BExpr V} {P Q : ForestTerm V}
      (hP : IsLiteralWF P) (hQ : IsLiteralWF Q)
      (hdisj : Disjoint b.dom (P.wdom ∪ Q.wdom)) :
      IsLiteralWF (.ite b P Q)
  /-- `from (i = e_u or e_in) to (i = e_v or e_out) { P }` under literal Clause 5:
  `({i} ∪ e_u.dom ∪ e_v.dom) ∩ P.wdom = ∅`. -/
  | fromTo {i : V} {e_u : AExpr V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V}
      {P : ForestTerm V} (hP : IsLiteralWF P)
      (hdisj : Disjoint ({i} ∪ e_u.dom ∪ e_v.dom) P.wdom) :
      IsLiteralWF (.fromTo i e_u e_in e_v e_out P)

/-- Well-formed `For_est` terms $\mathcal{F}$ (Definition 2 repaired with `i ∉ e_u.dom` and
`i ∉ e_v.dom` in Clause 5 so that loop bounds are invariant under incrementing/decrementing `i`). -/
inductive ForestTerm.IsWF [DecidableEq V] : ForestTerm V → Prop where
  /-- `skip` is well-formed. -/
  | skip : IsWF .skip
  /-- `x += e` is well-formed when `x ∉ e.dom`. -/
  | inc {x : V} {e : AExpr V} (hx : x ∉ e.dom) : IsWF (.inc x e)
  /-- `x -= e` is well-formed when `x ∉ e.dom`. -/
  | dec {x : V} {e : AExpr V} (hx : x ∉ e.dom) : IsWF (.dec x e)
  /-- `P; Q` is well-formed when `P` and `Q` are well-formed. -/
  | seq {P Q : ForestTerm V} (hP : IsWF P) (hQ : IsWF Q) : IsWF (.seq P Q)
  /-- `if (b) { P } else { Q }` is well-formed when `b.dom` is disjoint from `P.wdom ∪ Q.wdom`. -/
  | ite {b : BExpr V} {P Q : ForestTerm V}
      (hP : IsWF P) (hQ : IsWF Q)
      (hdisj : Disjoint b.dom (P.wdom ∪ Q.wdom)) :
      IsWF (.ite b P Q)
  /-- `from (i = e_u or e_in) to (i = e_v or e_out) { P }` is well-formed when `P` is well-formed,
  `({i} ∪ e_u.dom ∪ e_v.dom)` is disjoint from `P.wdom`, and `i ∉ e_u.dom ∪ e_v.dom`. -/
  | fromTo {i : V} {e_u : AExpr V} {e_in : BExpr V} {e_v : AExpr V} {e_out : BExpr V}
      {P : ForestTerm V} (hP : IsWF P)
      (hdisj : Disjoint ({i} ∪ e_u.dom ∪ e_v.dom) P.wdom)
      (hiu : i ∉ e_u.dom) (hiv : i ∉ e_v.dom) :
      IsWF (.fromTo i e_u e_in e_v e_out P)

/-- Every repaired well-formed term satisfies the literal Definition 2 condition. -/
theorem ForestTerm.IsWF.toLiteralWF [DecidableEq V] {P : ForestTerm V} (hP : P.IsWF) :
    P.IsLiteralWF := by
  induction hP with
  | skip => exact .skip
  | inc hx => exact .inc hx
  | dec hx => exact .dec hx
  | seq _ _ ihP ihQ => exact .seq ihP ihQ
  | ite _ _ hdisj ihP ihQ => exact .ite ihP ihQ hdisj
  | fromTo _ hdisj _ _ ihP => exact .fromTo ihP hdisj

/-- Syntactic inverse $P^-$ of a `For_est` term (Definition 3). -/
def ForestTerm.inv : ForestTerm V → ForestTerm V
  | .skip => .skip
  | .inc x e => .dec x e
  | .dec x e => .inc x e
  | .seq P Q => .seq Q.inv P.inv
  | .ite b P Q => .ite b P.inv Q.inv
  | .fromTo i e_u e_in e_v e_out P => .fromTo i e_v e_out e_u e_in P

@[simp] theorem ForestTerm.inv_skip : (ForestTerm.skip : ForestTerm V).inv = .skip := by rfl
@[simp] theorem ForestTerm.inv_inc (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).inv = .dec x e := by rfl
@[simp] theorem ForestTerm.inv_dec (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).inv = .inc x e := by rfl
@[simp] theorem ForestTerm.inv_seq (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).inv = .seq Q.inv P.inv := by rfl
@[simp] theorem ForestTerm.inv_ite (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).inv = .ite b P.inv Q.inv := by rfl
@[simp] theorem ForestTerm.inv_fromTo (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).inv =
      .fromTo i e_v e_out e_u e_in P := by rfl

/-- Term inversion is an involution: $(P^-)^- = P$. -/
@[simp] theorem ForestTerm.inv_inv (P : ForestTerm V) : P.inv.inv = P := by
  induction P with
  | skip | inc _ _ | dec _ _ | fromTo _ _ _ _ _ _ => rfl
  | seq P Q ihP ihQ => simp only [inv_seq, ihP, ihQ]
  | ite b P Q ihP ihQ => simp only [inv_ite, ihP, ihQ]

/-- Term inversion preserves `dom`. -/
@[simp] theorem ForestTerm.dom_inv [DecidableEq V] (P : ForestTerm V) : P.inv.dom = P.dom := by
  induction P with
  | skip | inc _ _ | dec _ _ => rfl
  | seq P Q ihP ihQ =>
      simp only [inv_seq, dom_seq, ihP, ihQ, Finset.union_comm]
  | ite b P Q ihP ihQ =>
      simp only [inv_ite, dom_ite, ihP, ihQ]
  | fromTo i e_u e_in e_v e_out P _ =>
      ext x
      simp only [inv_fromTo, dom_fromTo, Finset.mem_union]
      tauto

/-- Term inversion preserves `wdom`. -/
@[simp] theorem ForestTerm.wdom_inv [DecidableEq V] (P : ForestTerm V) : P.inv.wdom = P.wdom := by
  induction P with
  | skip | inc _ _ | dec _ _ | fromTo _ _ _ _ _ _ => rfl
  | seq P Q ihP ihQ =>
      simp only [inv_seq, wdom_seq, ihP, ihQ, Finset.union_comm]
  | ite b P Q ihP ihQ =>
      simp only [inv_ite, wdom_ite, ihP, ihQ]

/-- Term inversion preserves well-formedness (`IsWF`). -/
theorem ForestTerm.IsWF.inv [DecidableEq V] {P : ForestTerm V} (hP : P.IsWF) : P.inv.IsWF := by
  induction hP with
  | skip => exact .skip
  | inc hx => exact .dec hx
  | dec hx => exact .inc hx
  | seq _ _ ihP ihQ => exact .seq ihQ ihP
  | ite _ _ hdisj ihP ihQ =>
      refine .ite ihP ihQ ?_
      simpa only [wdom_inv] using hdisj
  | fromTo hP hdisj hiu hiv _ =>
      refine .fromTo hP ?_ hiv hiu
      rw [Finset.disjoint_left] at hdisj ⊢
      intro x hx
      apply hdisj
      simp only [Finset.mem_union] at hx ⊢
      tauto

/-- Term inversion preserves literal well-formedness (`IsLiteralWF`). -/
theorem ForestTerm.IsLiteralWF.inv [DecidableEq V] {P : ForestTerm V} (hP : P.IsLiteralWF) :
    P.inv.IsLiteralWF := by
  induction hP with
  | skip => exact .skip
  | inc hx => exact .dec hx
  | dec hx => exact .inc hx
  | seq _ _ ihP ihQ => exact .seq ihQ ihP
  | ite _ _ hdisj ihP ihQ =>
      refine .ite ihP ihQ ?_
      simpa only [wdom_inv] using hdisj
  | fromTo hP hdisj _ =>
      refine .fromTo hP ?_
      rw [Finset.disjoint_left] at hdisj ⊢
      intro x hx
      apply hdisj
      simp only [Finset.mem_union] at hx ⊢
      tauto

/-- Structural size of a `For_est` term, preserved by syntactic inversion. -/
def ForestTerm.size : ForestTerm V → ℕ
  | .skip => 1
  | .inc _ _ => 1
  | .dec _ _ => 1
  | .seq P Q => P.size + Q.size + 1
  | .ite _ P Q => P.size + Q.size + 1
  | .fromTo _ _ _ _ _ P => P.size + 1

@[simp] theorem ForestTerm.size_skip : (ForestTerm.skip : ForestTerm V).size = 1 := by rfl
@[simp] theorem ForestTerm.size_inc (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).size = 1 := by rfl
@[simp] theorem ForestTerm.size_dec (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).size = 1 := by rfl
@[simp] theorem ForestTerm.size_seq (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).size = P.size + Q.size + 1 := by rfl
@[simp] theorem ForestTerm.size_ite (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).size = P.size + Q.size + 1 := by rfl
@[simp] theorem ForestTerm.size_fromTo (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).size = P.size + 1 := by rfl

/-- Term inversion preserves structural size. -/
@[simp] theorem ForestTerm.size_inv (P : ForestTerm V) : P.inv.size = P.size := by
  induction P with
  | skip | inc _ _ | dec _ _ | fromTo _ _ _ _ _ _ => rfl
  | seq P Q ihP ihQ =>
      simp only [inv_seq, size_seq, ihP, ihQ]
      omega
  | ite b P Q ihP ihQ =>
      simp only [inv_ite, size_ite, ihP, ihQ]

/-- Set of leading variables $l(P)$ of a `For_est` term (Notation 1, `main.tex:1125-1135`). -/
def ForestTerm.lead [DecidableEq V] : ForestTerm V → Finset V
  | .skip => ∅
  | .inc _ _ => ∅
  | .dec _ _ => ∅
  | .seq P Q => P.lead ∪ Q.lead
  | .ite _ _ _ => ∅
  | .fromTo i _ _ _ _ P => {i} ∪ P.lead

@[simp] theorem ForestTerm.lead_skip [DecidableEq V] :
    (ForestTerm.skip : ForestTerm V).lead = ∅ := by rfl
@[simp] theorem ForestTerm.lead_inc [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).lead = ∅ := by rfl
@[simp] theorem ForestTerm.lead_dec [DecidableEq V] (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).lead = ∅ := by rfl
@[simp] theorem ForestTerm.lead_seq [DecidableEq V] (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).lead = P.lead ∪ Q.lead := by rfl
@[simp] theorem ForestTerm.lead_ite [DecidableEq V] (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).lead = ∅ := by rfl
@[simp] theorem ForestTerm.lead_fromTo [DecidableEq V] (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).lead = {i} ∪ P.lead := by rfl

/-- Leading variables always belong to the writable domain. -/
theorem ForestTerm.lead_subset_wdom [DecidableEq V] (P : ForestTerm V) : P.lead ⊆ P.wdom := by
  induction P with
  | skip | inc _ _ | dec _ _ | ite _ _ _ => exact Finset.empty_subset _
  | seq P Q ihP ihQ => exact Finset.union_subset_union ihP ihQ
  | fromTo i _ _ _ _ P ihP =>
      intro x hx
      simp only [lead_fromTo, Finset.mem_union] at hx
      simp only [wdom_fromTo, Finset.mem_union]
      rcases hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl (ihP hx)

/-! ## Extended Syntax $\mathcal{F}_{\mathrm{ext}}$ and Operational Semantics (Defs. 6–8, Fig. 3) -/

/-- Extended terms $\mathcal{F}_{\mathrm{ext}}$ used by the operational semantics (Definition 6). -/
inductive FExtTerm (V : Type u) : Type u where
  /-- No-op `skip`. -/
  | skip : FExtTerm V
  /-- Additive assignment `x += e`. -/
  | inc (x : V) (e : AExpr V) : FExtTerm V
  /-- Subtractive assignment `x -= e`. -/
  | dec (x : V) (e : AExpr V) : FExtTerm V
  /-- Sequential composition `P; Q`. -/
  | seq (P Q : FExtTerm V) : FExtTerm V
  /-- Selection with extended boolean guard `if (b) { P } else { Q }`. -/
  | ite (b : FExtBExpr V) (P Q : FExtTerm V) : FExtTerm V
  /-- Bounded reversible iteration `from (i = e_u or e_in) to (i = e_v or e_out) { P }`. -/
  | fromTo (i : V) (e_u : AExpr V) (e_in : BExpr V)
      (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) : FExtTerm V
  /-- Assertion `assert(b)`. -/
  | assert (b : FExtBExpr V) : FExtTerm V
  /-- Unbounded internal loop `loop until (b) { P }`. -/
  | loopUntil (b : FExtBExpr V) (P : FExtTerm V) : FExtTerm V
  deriving DecidableEq

/-- Canonical embedding of `ForestTerm V` into `FExtTerm V`. -/
def ForestTerm.toExt : ForestTerm V → FExtTerm V
  | .skip => .skip
  | .inc x e => .inc x e
  | .dec x e => .dec x e
  | .seq P Q => .seq P.toExt Q.toExt
  | .ite b P Q => .ite b.toExt P.toExt Q.toExt
  | .fromTo i e_u e_in e_v e_out P => .fromTo i e_u e_in e_v e_out P

@[simp] theorem ForestTerm.toExt_skip : (ForestTerm.skip : ForestTerm V).toExt = .skip := by rfl
@[simp] theorem ForestTerm.toExt_inc (x : V) (e : AExpr V) :
    (ForestTerm.inc x e).toExt = .inc x e := by rfl
@[simp] theorem ForestTerm.toExt_dec (x : V) (e : AExpr V) :
    (ForestTerm.dec x e).toExt = .dec x e := by rfl
@[simp] theorem ForestTerm.toExt_seq (P Q : ForestTerm V) :
    (ForestTerm.seq P Q).toExt = .seq P.toExt Q.toExt := by rfl
@[simp] theorem ForestTerm.toExt_ite (b : BExpr V) (P Q : ForestTerm V) :
    (ForestTerm.ite b P Q).toExt = .ite b.toExt P.toExt Q.toExt := by rfl
@[simp] theorem ForestTerm.toExt_fromTo (i : V) (e_u : AExpr V) (e_in : BExpr V)
    (e_v : AExpr V) (e_out : BExpr V) (P : ForestTerm V) :
    (ForestTerm.fromTo i e_u e_in e_v e_out P).toExt =
      .fromTo i e_u e_in e_v e_out P := by rfl

end

end Papers.arxiv_2402_19012
