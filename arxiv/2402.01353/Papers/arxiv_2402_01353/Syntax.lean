module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew L. Daggitt, Wen Kokke, Robert
   Atkey, "Compiling High-Level Neural Network Specifications into VNN-LIB Queries",
   arXiv:2402.01353, https://arxiv.org/abs/2402.01353. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Nodup

/-!
# Core Vehicle Specification Language, WHNF Values, Typing, and Semantics

This module formalizes the core specification language of the Vehicle DSL (Section 2.2,
Figure 2 of `arXiv:2402.01353`), the de Bruijn level variable context (`Ctx`, Section 3.1),
the weak-head normal form `Value` datatype (Section 3.2), its size-safe typing relation,
denotational semantics over `ℝ`, and one-step builtin evaluation semantics.

## Main definitions

* `Ty`, `Ty.Denote`, `Ty.IsFirstOrder`, `Ty.IsInhabited`: core types and their semantics.
* `OrderOp`, `OrderOp.neg`, `OrderOp.eval`: comparison operators over `ℝ`.
* `NetworkSig`, `NetworkInterp`: neural network signatures and concrete interpretations.
* `Expr`, `Value`: core Vehicle expressions (Figure 2) and WHNF values (Section 3.2).
* `TypingExpr`, `TypingValue`, `HasTypeValue`: size-safe typing judgments.
* `denoteExpr`, `denoteValue`: denotational semantics of well-typed expressions and values.
* `Ctx`, `Ctx.addRealVar`, `Ctx.addVectorVar`, `CoherentValuation`: compiler variable context.
* `Value.HeadReducible`, `Value.CanStep`: operational reduction predicates for blocking analysis.

## Main results

* `OrderOp.eval_neg_iff`: negation duality of strict/non-strict real order operators.
* `TypingValue.ty_inhabited`: every well-typed value in an inhabited context has an inhabited type.
* `Ctx.addVectorVar_wellFormed`: adding a vector variable and its element variables preserves
  context well-formedness.
-/

public section

namespace Papers.arxiv_2402_01353

/-- De Bruijn level identifying a bound variable from the bottom of the context stack
(Section 3.1 of `arXiv:2402.01353`). -/
abbrev Level := ℕ

/-- Variable category synonyms matching Section 3.1 of `arXiv:2402.01353`. -/
abbrev RealVar := Level

/-- Variable identifier for vector-valued variables (Section 3.1). -/
abbrev VectorVar := Level

/-- Identifier for a declared `@network` function. -/
abbrev NetworkId := ℕ

/-- Comparison operators appearing in both the specification language and VNN-LIB queries
(Figures 1 and 2 of `arXiv:2402.01353`). -/
inductive OrderOp where
  /-- Strict less-than `<`. -/
  | lt : OrderOp
  /-- Non-strict less-than-or-equal `≤`. -/
  | le : OrderOp
  /-- Strict greater-than `>`. -/
  | gt : OrderOp
  /-- Non-strict greater-than-or-equal `≥`. -/
  | ge : OrderOp
  deriving DecidableEq, Repr

/-- Logical negation of an order operator over a linear order (`neg` in Section 3.10). -/
def OrderOp.neg : OrderOp → OrderOp
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt

/-- Reversing the arguments of an order operator (`x op y ↔ y op.swap x`). -/
def OrderOp.swap : OrderOp → OrderOp
  | .lt => .gt
  | .le => .ge
  | .gt => .lt
  | .ge => .le

/-- Standard real-number semantics of an `OrderOp`. -/
def OrderOp.eval : OrderOp → ℝ → ℝ → Prop
  | .lt, x, y => x < y
  | .le, x, y => x ≤ y
  | .gt, x, y => x > y
  | .ge, x, y => x ≥ y

@[simp] theorem OrderOp.neg_lt : OrderOp.lt.neg = .ge := by rfl
@[simp] theorem OrderOp.neg_le : OrderOp.le.neg = .gt := by rfl
@[simp] theorem OrderOp.neg_gt : OrderOp.gt.neg = .le := by rfl
@[simp] theorem OrderOp.neg_ge : OrderOp.ge.neg = .lt := by rfl

@[simp] theorem OrderOp.neg_neg (op : OrderOp) : op.neg.neg = op := by
  cases op <;> rfl

@[simp] theorem OrderOp.swap_swap (op : OrderOp) : op.swap.swap = op := by
  cases op <;> rfl

@[simp] theorem OrderOp.eval_lt (x y : ℝ) : OrderOp.lt.eval x y ↔ x < y := by rfl
@[simp] theorem OrderOp.eval_le (x y : ℝ) : OrderOp.le.eval x y ↔ x ≤ y := by rfl
@[simp] theorem OrderOp.eval_gt (x y : ℝ) : OrderOp.gt.eval x y ↔ x > y := by rfl
@[simp] theorem OrderOp.eval_ge (x y : ℝ) : OrderOp.ge.eval x y ↔ x ≥ y := by rfl

/-- Negating an order operator corresponds to logical negation over `ℝ` (used in `eliminateNot`,
Section 3.10 of `arXiv:2402.01353`). -/
theorem OrderOp.eval_neg_iff (op : OrderOp) (x y : ℝ) :
    op.neg.eval x y ↔ ¬ op.eval x y := by
  cases op <;> simp [OrderOp.neg, OrderOp.eval, not_lt, not_le]

/-- Swapping arguments of an order operator reverses the direction. -/
theorem OrderOp.eval_swap_iff (op : OrderOp) (x y : ℝ) :
    op.swap.eval x y ↔ op.eval y x := by
  cases op <;> simp [OrderOp.swap, OrderOp.eval]

/-- Core types of the Vehicle specification language (Figure 2 of `arXiv:2402.01353`). -/
inductive Ty where
  /-- Boolean propositions (`Bool`). -/
  | bool : Ty
  /-- Real numbers (`Num` / `Real`). -/
  | real : Ty
  /-- Bounded index type `Index n` representing `{0, ..., n - 1}`. -/
  | index : ℕ → Ty
  /-- Sized homogeneous vector type `Vector τ n`. -/
  | vec : Ty → ℕ → Ty
  /-- Function type `τ₁ → τ₂`. -/
  | fn : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- First-order types (excluding function types, matching Section 2.3 and Section 3.3). -/
def Ty.IsFirstOrder : Ty → Prop
  | .bool => True
  | .real => True
  | .index _ => True
  | .vec τ _ => τ.IsFirstOrder
  | .fn _ _ => False

@[simp] theorem Ty.isFirstOrder_bool : Ty.bool.IsFirstOrder := by trivial
@[simp] theorem Ty.isFirstOrder_real : Ty.real.IsFirstOrder := by trivial
@[simp] theorem Ty.isFirstOrder_index (n : ℕ) : (Ty.index n).IsFirstOrder := by trivial
@[simp] theorem Ty.isFirstOrder_vec (τ : Ty) (n : ℕ) :
    (Ty.vec τ n).IsFirstOrder ↔ τ.IsFirstOrder := by rfl
@[simp] theorem Ty.not_isFirstOrder_fn (τ₁ τ₂ : Ty) : ¬ (Ty.fn τ₁ τ₂).IsFirstOrder := by
  exact id

/-- A type is inhabited when its denotation is nonempty (i.e., it does not require constructing
an element of `Index 0`). -/
def Ty.IsInhabited : Ty → Prop
  | .bool => True
  | .real => True
  | .index n => 0 < n
  | .vec τ n => n = 0 ∨ τ.IsInhabited
  | .fn τ₁ τ₂ => ¬ τ₁.IsInhabited ∨ τ₂.IsInhabited

@[simp] theorem Ty.isInhabited_bool : Ty.bool.IsInhabited := by trivial
@[simp] theorem Ty.isInhabited_real : Ty.real.IsInhabited := by trivial
@[simp] theorem Ty.isInhabited_index (n : ℕ) : (Ty.index n).IsInhabited ↔ 0 < n := by rfl
@[simp] theorem Ty.isInhabited_vec_zero (τ : Ty) : (Ty.vec τ 0).IsInhabited := by exact Or.inl rfl

/-- Characterization of inhabitation for vector types. -/
theorem Ty.isInhabited_vec_iff (τ : Ty) (n : ℕ) :
    (Ty.vec τ n).IsInhabited ↔ n = 0 ∨ τ.IsInhabited := by rfl

/-- Characterization of inhabitation for function types. -/
theorem Ty.isInhabited_fn_iff (τ₁ τ₂ : Ty) :
    (Ty.fn τ₁ τ₂).IsInhabited ↔ ¬ τ₁.IsInhabited ∨ τ₂.IsInhabited := by rfl

/-- Standard mathematical denotation of Vehicle types in `Type 0`. -/
@[reducible, expose] def Ty.Denote : Ty → Type
  | .bool => Prop
  | .real => ℝ
  | .index n => Fin n
  | .vec τ n => Fin n → τ.Denote
  | .fn τ₁ τ₂ => τ₁.Denote → τ₂.Denote

/-- Every inhabited type has a nonempty denotation. -/
theorem Ty.isInhabited_iff_nonempty (τ : Ty) : τ.IsInhabited ↔ Nonempty τ.Denote := by
  induction τ with
  | bool => exact ⟨fun _ => ⟨True⟩, fun _ => by trivial⟩
  | real => exact ⟨fun _ => ⟨(0 : ℝ)⟩, fun _ => by trivial⟩
  | index n =>
    simp only [Ty.IsInhabited, Ty.Denote]
    exact ⟨fun h => ⟨⟨0, h⟩⟩, fun ⟨i⟩ => Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)⟩
  | vec τ n ih =>
    simp only [Ty.IsInhabited, Ty.Denote, ih]
    constructor
    · rintro (rfl | h)
      · exact ⟨Fin.elim0⟩
      · rcases h with ⟨x⟩
        exact ⟨fun _ => x⟩
    · rintro ⟨f⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl rfl
      · exact Or.inr ⟨f ⟨0, hn⟩⟩
  | fn τ₁ τ₂ ih₁ ih₂ =>
    simp only [Ty.IsInhabited, Ty.Denote, ih₁, ih₂]
    constructor
    · rintro (h₁ | h₂)
      · exact ⟨fun x => False.elim (h₁ ⟨x⟩)⟩
      · rcases h₂ with ⟨y⟩
        exact ⟨fun _ => y⟩
    · rintro ⟨f⟩
      by_cases h₁ : Nonempty τ₁.Denote
      · rcases h₁ with ⟨x⟩
        exact Or.inr ⟨f x⟩
      · exact Or.inl h₁

/-- A variable binder carrying its surface name and type annotation `(x : τ)`. -/
@[ext] structure Binder where
  /-- Surface binder name for readability. -/
  name : String
  /-- Type of the bound variable. -/
  ty : Ty
  deriving DecidableEq, Repr

/-- Signature assigning input and output dimensions `(m, n)` to each declared `@network`. -/
abbrev NetworkSig := NetworkId → Option (ℕ × ℕ)

/-- Concrete interpretation of neural networks as total functions `ℝ^m → ℝ^n` (Section 1 & 2.1). -/
structure NetworkInterp (nsig : NetworkSig) where
  /-- Evaluation of network `id` with declared input dimension `m` and output dimension `n`. -/
  eval : ∀ (id : NetworkId) (m n : ℕ), nsig id = some (m, n) → (Fin m → ℝ) → (Fin n → ℝ)

/-- Core expressions of the Vehicle specification language (Figure 2 of `arXiv:2402.01353`). -/
inductive Expr where
  /-- Lambda abstraction `λ (x : τ). e`. -/
  | lam (b : Binder) (body : Expr) : Expr
  /-- Function application `e₁ e₂`. -/
  | app (f arg : Expr) : Expr
  /-- De Bruijn level variable `x`. -/
  | var (lvl : Level) : Expr
  /-- Real literal `r`. -/
  | realLit (r : ℝ) : Expr
  /-- Scalar addition `e₁ + e₂`. -/
  | add (e₁ e₂ : Expr) : Expr
  /-- Scalar multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : Expr) : Expr
  /-- Boolean literal `b`. -/
  | boolLit (b : Bool) : Expr
  /-- Logical negation `not e`. -/
  | not (e : Expr) : Expr
  /-- Logical conjunction `e₁ and e₂`. -/
  | and (e₁ e₂ : Expr) : Expr
  /-- Logical disjunction `e₁ or e₂`. -/
  | or (e₁ e₂ : Expr) : Expr
  /-- Scalar equality `e₁ == e₂`. -/
  | eq (e₁ e₂ : Expr) : Expr
  /-- Scalar disequality `e₁ != e₂`. -/
  | neq (e₁ e₂ : Expr) : Expr
  /-- Scalar order comparison `e₁ op e₂`. -/
  | order (op : OrderOp) (e₁ e₂ : Expr) : Expr
  /-- Conditional expression `if c then t else f`. -/
  | ite (c t f : Expr) : Expr
  /-- Universal quantification `forall (x : τ). e`. -/
  | forallE (b : Binder) (body : Expr) : Expr
  /-- Existential quantification `exists (x : τ). e`. -/
  | existsE (b : Binder) (body : Expr) : Expr
  /-- Index literal `i`. -/
  | indexLit (i : ℕ) : Expr
  /-- Vector literal `[e₁, ..., eₙ]`. -/
  | vecLit (elems : List Expr) : Expr
  /-- Vector lookup `xs ! i`. -/
  | at (xs i : Expr) : Expr
  /-- Builtin vector addition `xs ⊕ ys`. -/
  | vecAdd (xs ys : Expr) : Expr
  /-- Builtin vector equality `xs ⊜ ys`. -/
  | vecEq (xs ys : Expr) : Expr
  /-- Builtin vector disequality. -/
  | vecNeq (xs ys : Expr) : Expr
  /-- Higher-order `map f xs`. -/
  | map (f xs : Expr) : Expr
  /-- Higher-order `fold f init xs`. -/
  | fold (f init xs : Expr) : Expr
  /-- Higher-order `zipWith f xs ys`. -/
  | zipWith (f xs ys : Expr) : Expr
  /-- Neural network application `f arg`. -/
  | netApp (name : NetworkId) (arg : Expr) : Expr

/-- Weak-head normal form `Value` datatype matching Section 3.2 (`main.tex:782-811`)
of `arXiv:2402.01353`. -/
inductive Value where
  /-- Lambda closure `Lam Binder (Env, Expr)`. -/
  | lam (b : Binder) (env : List Value) (body : Expr) : Value
  /-- Neutral variable applied to an argument spine `Var Level [Value]`. -/
  | var (lvl : Level) (spine : List Value) : Value
  /-- Real literal `RealLiteral Real`. -/
  | realLit (r : ℝ) : Value
  /-- Blocked scalar addition `Add Value Value`. -/
  | add (e₁ e₂ : Value) : Value
  /-- Blocked scalar multiplication `Mul Value Value`. -/
  | mul (e₁ e₂ : Value) : Value
  /-- Boolean literal `BoolLiteral Bool`. -/
  | boolLit (b : Bool) : Value
  /-- Boolean negation `Not Value`. -/
  | not (e : Value) : Value
  /-- Boolean conjunction `And Value Value`. -/
  | and (e₁ e₂ : Value) : Value
  /-- Boolean disjunction `Or Value Value`. -/
  | or (e₁ e₂ : Value) : Value
  /-- Scalar equality `Equal Value Value`. -/
  | eq (e₁ e₂ : Value) : Value
  /-- Scalar disequality `NotEqual Value Value`. -/
  | neq (e₁ e₂ : Value) : Value
  /-- Scalar order comparison `Order OrderOp Value Value`. -/
  | order (op : OrderOp) (e₁ e₂ : Value) : Value
  /-- Conditional `If Value Value Value`. -/
  | ite (c t f : Value) : Value
  /-- Universal quantifier closure `Forall Binder (Env, Expr)`. -/
  | forallV (b : Binder) (env : List Value) (body : Expr) : Value
  /-- Existential quantifier closure `Exists Binder (Env, Expr)`. -/
  | existsV (b : Binder) (env : List Value) (body : Expr) : Value
  /-- Index literal `IndexLiteral Int` (nonnegative index). -/
  | indexLit (i : ℕ) : Value
  /-- Vector literal `VecLiteral [Value]`. -/
  | vecLit (elems : List Value) : Value
  /-- Vector lookup `At Value Value`. -/
  | at (xs i : Value) : Value
  /-- Vector equality `VectorEqual Value Value`. -/
  | vecEq (xs ys : Value) : Value
  /-- Vector disequality `VectorNotEqual Value Value`. -/
  | vecNeq (xs ys : Value) : Value
  /-- Vector addition `VectorAdd Value Value`. -/
  | vecAdd (xs ys : Value) : Value
  /-- Higher-order `Map Value Value`. -/
  | map (f xs : Value) : Value
  /-- Higher-order `Fold Value Value Value`. -/
  | fold (f init xs : Value) : Value
  /-- Neural network application `NetworkApplication Name Value`. -/
  | netApp (name : NetworkId) (arg : Value) : Value

/-- Normalisation environment mapping de Bruijn levels from the bottom of the stack
(Section 3.2 of `arXiv:2402.01353`). -/
abbrev Env := List Value

/-- A typing context assigning a `Ty` to each de Bruijn level `< Γ.length`. -/
abbrev TyCtx := List Ty

/-- A context is first-order when no bound variable has function type (Section 2.3 and 3.3). -/
abbrev FirstOrderCtx (Γ : TyCtx) : Prop :=
  ∀ τ ∈ Γ, τ.IsFirstOrder

/-- A context is inhabited when every bound variable's type has a nonempty denotation. -/
abbrev InhabitedCtx (Γ : TyCtx) : Prop :=
  ∀ τ ∈ Γ, τ.IsInhabited

/-- A context has no `Index` or `Bool` variables in scope (the finite-variable-free invariant
established in Section 3.3, `main.tex:877-880`). -/
abbrev NoFiniteVarsCtx (Γ : TyCtx) : Prop :=
  ∀ τ ∈ Γ, τ ≠ .bool ∧ ∀ n, τ ≠ .index n

/-- Semantic valuation assigning a value of type `Γ[l].Denote` to each level `l < Γ.length`. -/
@[expose] def EnvVal (Γ : TyCtx) : Type :=
  ∀ (l : ℕ) (_ : l < Γ.length), (Γ[l]).Denote

/-- Empty semantic valuation. -/
def EnvVal.empty : EnvVal [] := fun _ h => (Nat.not_lt_zero _ h).elim

/-- Lookup a variable at de Bruijn level `l` from a proof that `Γ[l]? = some τ`. -/
def EnvVal.get {Γ : TyCtx} {l : ℕ} {τ : Ty} (ρ : EnvVal Γ) (h : Γ[l]? = some τ) : τ.Denote :=
  have hl : l < Γ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  have hEq : Γ[l] = τ := by
    rw [List.getElem?_eq_getElem hl] at h
    exact Option.some.inj h
  cast (congrArg Ty.Denote hEq) (ρ l hl)

/-- Extend a semantic valuation at the top of the stack (level `Γ.length`). -/
def EnvVal.snoc {Γ : TyCtx} {τ : Ty} (ρ : EnvVal Γ) (x : τ.Denote) : EnvVal (Γ ++ [τ]) :=
  fun l hl =>
    if h : l < Γ.length then
      cast (congrArg Ty.Denote (List.getElem_append_left h).symm) (ρ l h)
    else
      have hEq : l = Γ.length := by
        simp only [List.length_append, List.length_singleton] at hl
        omega
      have hty : (Γ ++ [τ])[l] = τ := by
        subst hEq
        simp
      cast (congrArg Ty.Denote hty.symm) x

/-- Looking up an older level after `EnvVal.snoc` returns the original value. -/
@[simp] theorem EnvVal.get_snoc_of_lt {Γ : TyCtx} {τ σ : Ty} {l : ℕ}
    (ρ : EnvVal Γ) (x : τ.Denote) (h : Γ[l]? = some σ)
    (h' : (Γ ++ [τ])[l]? = some σ) :
    (ρ.snoc x).get h' = ρ.get h := by
  have hl : l < Γ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  simp only [EnvVal.get, EnvVal.snoc, hl, ↓reduceDIte, cast_cast]

/-- Looking up the newly bound level after `EnvVal.snoc` returns the pushed value. -/
@[simp] theorem EnvVal.get_snoc_self {Γ : TyCtx} {τ : Ty}
    (ρ : EnvVal Γ) (x : τ.Denote)
    (h : (Γ ++ [τ])[Γ.length]? = some τ) :
    (ρ.snoc x).get h = x := by
  simp only [EnvVal.get, EnvVal.snoc, lt_irrefl, ↓reduceDIte, cast_cast, cast_eq]

mutual
  /-- Size-safe typing derivation `Γ ⊢ e : τ` for core Vehicle expressions (Figure 2). -/
  inductive TypingExpr (nsig : NetworkSig) : TyCtx → Expr → Ty → Type where
    | lam {Γ : TyCtx} {b : Binder} {body : Expr} {τ₂ : Ty} :
        TypingExpr nsig (Γ ++ [b.ty]) body τ₂ →
        TypingExpr nsig Γ (.lam b body) (.fn b.ty τ₂)
    | app {Γ : TyCtx} {f arg : Expr} {τ₁ τ₂ : Ty} :
        TypingExpr nsig Γ f (.fn τ₁ τ₂) →
        TypingExpr nsig Γ arg τ₁ →
        TypingExpr nsig Γ (.app f arg) τ₂
    | var {Γ : TyCtx} {l : Level} {τ : Ty} :
        Γ[l]? = some τ →
        TypingExpr nsig Γ (.var l) τ
    | realLit {Γ : TyCtx} (r : ℝ) :
        TypingExpr nsig Γ (.realLit r) .real
    | add {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .real →
        TypingExpr nsig Γ e₂ .real →
        TypingExpr nsig Γ (.add e₁ e₂) .real
    | mul {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .real →
        TypingExpr nsig Γ e₂ .real →
        TypingExpr nsig Γ (.mul e₁ e₂) .real
    | boolLit {Γ : TyCtx} (b : Bool) :
        TypingExpr nsig Γ (.boolLit b) .bool
    | not {Γ : TyCtx} {e : Expr} :
        TypingExpr nsig Γ e .bool →
        TypingExpr nsig Γ (.not e) .bool
    | and {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .bool →
        TypingExpr nsig Γ e₂ .bool →
        TypingExpr nsig Γ (.and e₁ e₂) .bool
    | or {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .bool →
        TypingExpr nsig Γ e₂ .bool →
        TypingExpr nsig Γ (.or e₁ e₂) .bool
    | eq {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .real →
        TypingExpr nsig Γ e₂ .real →
        TypingExpr nsig Γ (.eq e₁ e₂) .bool
    | neq {Γ : TyCtx} {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .real →
        TypingExpr nsig Γ e₂ .real →
        TypingExpr nsig Γ (.neq e₁ e₂) .bool
    | order {Γ : TyCtx} (op : OrderOp) {e₁ e₂ : Expr} :
        TypingExpr nsig Γ e₁ .real →
        TypingExpr nsig Γ e₂ .real →
        TypingExpr nsig Γ (.order op e₁ e₂) .bool
    | ite {Γ : TyCtx} {c t f : Expr} {τ : Ty} :
        TypingExpr nsig Γ c .bool →
        TypingExpr nsig Γ t τ →
        TypingExpr nsig Γ f τ →
        TypingExpr nsig Γ (.ite c t f) τ
    | forallE {Γ : TyCtx} {b : Binder} {body : Expr} :
        TypingExpr nsig (Γ ++ [b.ty]) body .bool →
        TypingExpr nsig Γ (.forallE b body) .bool
    | existsE {Γ : TyCtx} {b : Binder} {body : Expr} :
        TypingExpr nsig (Γ ++ [b.ty]) body .bool →
        TypingExpr nsig Γ (.existsE b body) .bool
    | indexLit {Γ : TyCtx} {i n : ℕ} :
        i < n →
        TypingExpr nsig Γ (.indexLit i) (.index n)
    | vecLit {Γ : TyCtx} {τ : Ty} {n : ℕ} {es : List Expr} :
        ExprVecTyping nsig Γ τ n es →
        TypingExpr nsig Γ (.vecLit es) (.vec τ n)
    | at {Γ : TyCtx} {xs i : Expr} {τ : Ty} {n : ℕ} :
        TypingExpr nsig Γ xs (.vec τ n) →
        TypingExpr nsig Γ i (.index n) →
        TypingExpr nsig Γ (.at xs i) τ
    | vecAdd {Γ : TyCtx} {xs ys : Expr} {n : ℕ} :
        TypingExpr nsig Γ xs (.vec .real n) →
        TypingExpr nsig Γ ys (.vec .real n) →
        TypingExpr nsig Γ (.vecAdd xs ys) (.vec .real n)
    | vecEq {Γ : TyCtx} {xs ys : Expr} {n : ℕ} :
        TypingExpr nsig Γ xs (.vec .real n) →
        TypingExpr nsig Γ ys (.vec .real n) →
        TypingExpr nsig Γ (.vecEq xs ys) .bool
    | vecNeq {Γ : TyCtx} {xs ys : Expr} {n : ℕ} :
        TypingExpr nsig Γ xs (.vec .real n) →
        TypingExpr nsig Γ ys (.vec .real n) →
        TypingExpr nsig Γ (.vecNeq xs ys) .bool
    | map {Γ : TyCtx} {f xs : Expr} {τ₁ τ₂ : Ty} {n : ℕ} :
        TypingExpr nsig Γ f (.fn τ₁ τ₂) →
        TypingExpr nsig Γ xs (.vec τ₁ n) →
        TypingExpr nsig Γ (.map f xs) (.vec τ₂ n)
    | fold {Γ : TyCtx} {f init xs : Expr} {τ₁ τ₂ : Ty} {n : ℕ} :
        TypingExpr nsig Γ f (.fn τ₁ (.fn τ₂ τ₂)) →
        TypingExpr nsig Γ init τ₂ →
        TypingExpr nsig Γ xs (.vec τ₁ n) →
        TypingExpr nsig Γ (.fold f init xs) τ₂
    | zipWith {Γ : TyCtx} {f xs ys : Expr} {τ₁ τ₂ τ₃ : Ty} {n : ℕ} :
        TypingExpr nsig Γ f (.fn τ₁ (.fn τ₂ τ₃)) →
        TypingExpr nsig Γ xs (.vec τ₁ n) →
        TypingExpr nsig Γ ys (.vec τ₂ n) →
        TypingExpr nsig Γ (.zipWith f xs ys) (.vec τ₃ n)
    | netApp {Γ : TyCtx} {name : NetworkId} {arg : Expr} {m n : ℕ} :
        nsig name = some (m, n) →
        TypingExpr nsig Γ arg (.vec .real m) →
        TypingExpr nsig Γ (.netApp name arg) (.vec .real n)

  /-- Elementwise typing for a vector literal of `Expr`s. -/
  inductive ExprVecTyping (nsig : NetworkSig) : TyCtx → Ty → ℕ → List Expr → Type where
    | nil {Γ : TyCtx} {τ : Ty} : ExprVecTyping nsig Γ τ 0 []
    | cons {Γ : TyCtx} {τ : Ty} {n : ℕ} {e : Expr} {es : List Expr} :
        TypingExpr nsig Γ e τ →
        ExprVecTyping nsig Γ τ n es →
        ExprVecTyping nsig Γ τ (n + 1) (e :: es)
end

mutual
  /-- Evaluate a typed `Expr` under network interpretation `nets` and valuation `ρ`. -/
  @[expose] noncomputable def denoteExpr {nsig : NetworkSig} (nets : NetworkInterp nsig) :
      {Γ : TyCtx} → {e : Expr} → {τ : Ty} →
      TypingExpr nsig Γ e τ → EnvVal Γ → τ.Denote
    | _, _, _, .lam hbody, ρ => fun x => denoteExpr nets hbody (ρ.snoc x)
    | _, _, _, .app hf harg, ρ => denoteExpr nets hf ρ (denoteExpr nets harg ρ)
    | _, _, _, .var hget, ρ => ρ.get hget
    | _, _, _, .realLit r, _ => r
    | _, _, _, .add h₁ h₂, ρ => (denoteExpr nets h₁ ρ : ℝ) + (denoteExpr nets h₂ ρ : ℝ)
    | _, _, _, .mul h₁ h₂, ρ => (denoteExpr nets h₁ ρ : ℝ) * (denoteExpr nets h₂ ρ : ℝ)
    | _, _, _, .boolLit b, _ => b = true
    | _, _, _, .not h, ρ => ¬ denoteExpr nets h ρ
    | _, _, _, .and h₁ h₂, ρ => denoteExpr nets h₁ ρ ∧ denoteExpr nets h₂ ρ
    | _, _, _, .or h₁ h₂, ρ => denoteExpr nets h₁ ρ ∨ denoteExpr nets h₂ ρ
    | _, _, _, .eq h₁ h₂, ρ => denoteExpr nets h₁ ρ = denoteExpr nets h₂ ρ
    | _, _, _, .neq h₁ h₂, ρ => denoteExpr nets h₁ ρ ≠ denoteExpr nets h₂ ρ
    | _, _, _, .order op h₁ h₂, ρ => op.eval (denoteExpr nets h₁ ρ) (denoteExpr nets h₂ ρ)
    | _, _, _, .ite hc ht hf, ρ =>
        @ite _ (denoteExpr nets hc ρ) (Classical.propDecidable _)
          (denoteExpr nets ht ρ) (denoteExpr nets hf ρ)
    | _, _, _, .forallE hbody, ρ => ∀ x, denoteExpr nets hbody (ρ.snoc x)
    | _, _, _, .existsE hbody, ρ => ∃ x, denoteExpr nets hbody (ρ.snoc x)
    | _, _, _, .indexLit hi, _ => ⟨_, hi⟩
    | _, _, _, .vecLit hvs, ρ => denoteExprVec nets hvs ρ
    | _, _, _, .at hxs hi, ρ => denoteExpr nets hxs ρ (denoteExpr nets hi ρ)
    | _, _, _, .vecAdd hxs hys, ρ =>
        fun i => (denoteExpr nets hxs ρ i : ℝ) + (denoteExpr nets hys ρ i : ℝ)
    | _, _, _, .vecEq hxs hys, ρ => denoteExpr nets hxs ρ = denoteExpr nets hys ρ
    | _, _, _, .vecNeq hxs hys, ρ => denoteExpr nets hxs ρ ≠ denoteExpr nets hys ρ
    | _, _, _, .map hf hxs, ρ => fun i => denoteExpr nets hf ρ (denoteExpr nets hxs ρ i)
    | _, _, _, .fold hf hinit hxs, ρ =>
        Fin.foldr _ (fun i acc => denoteExpr nets hf ρ (denoteExpr nets hxs ρ i) acc)
          (denoteExpr nets hinit ρ)
    | _, _, _, .zipWith hf hxs hys, ρ =>
        fun i => denoteExpr nets hf ρ (denoteExpr nets hxs ρ i) (denoteExpr nets hys ρ i)
    | _, _, _, .netApp hsig harg, ρ => nets.eval _ _ _ hsig (denoteExpr nets harg ρ)

  /-- Evaluate a typed vector literal of `Expr`s. -/
  @[expose] noncomputable def denoteExprVec {nsig : NetworkSig} (nets : NetworkInterp nsig) :
      {Γ : TyCtx} → {τ : Ty} → {n : ℕ} → {es : List Expr} →
      ExprVecTyping nsig Γ τ n es → EnvVal Γ → (Fin n → τ.Denote)
    | _, _, _, _, .nil, _ => Fin.elim0
    | _, _, _, _, .cons he hes, ρ => Fin.cons (denoteExpr nets he ρ) (denoteExprVec nets hes ρ)
end

mutual
  /-- Size-safe typing derivation `Δ ⊢ v : τ` for a WHNF `Value` (Section 3.2). -/
  inductive TypingValue (nsig : NetworkSig) (Δ : TyCtx) : Value → Ty → Type where
    | lam {Γ : TyCtx} {b : Binder} {env : Env} {body : Expr} {τ₂ : Ty} :
        EnvTyping nsig Δ env Γ →
        TypingExpr nsig (Γ ++ [b.ty]) body τ₂ →
        TypingValue nsig Δ (.lam b env body) (.fn b.ty τ₂)
    | var {l : Level} {τ₀ τ : Ty} {spine : List Value} :
        Δ[l]? = some τ₀ →
        SpineTyping nsig Δ τ₀ spine τ →
        TypingValue nsig Δ (.var l spine) τ
    | realLit (r : ℝ) :
        TypingValue nsig Δ (.realLit r) .real
    | add {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .real →
        TypingValue nsig Δ e₂ .real →
        TypingValue nsig Δ (.add e₁ e₂) .real
    | mul {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .real →
        TypingValue nsig Δ e₂ .real →
        TypingValue nsig Δ (.mul e₁ e₂) .real
    | boolLit (b : Bool) :
        TypingValue nsig Δ (.boolLit b) .bool
    | not {e : Value} :
        TypingValue nsig Δ e .bool →
        TypingValue nsig Δ (.not e) .bool
    | and {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .bool →
        TypingValue nsig Δ e₂ .bool →
        TypingValue nsig Δ (.and e₁ e₂) .bool
    | or {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .bool →
        TypingValue nsig Δ e₂ .bool →
        TypingValue nsig Δ (.or e₁ e₂) .bool
    | eq {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .real →
        TypingValue nsig Δ e₂ .real →
        TypingValue nsig Δ (.eq e₁ e₂) .bool
    | neq {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .real →
        TypingValue nsig Δ e₂ .real →
        TypingValue nsig Δ (.neq e₁ e₂) .bool
    | order (op : OrderOp) {e₁ e₂ : Value} :
        TypingValue nsig Δ e₁ .real →
        TypingValue nsig Δ e₂ .real →
        TypingValue nsig Δ (.order op e₁ e₂) .bool
    | ite {c t f : Value} {τ : Ty} :
        TypingValue nsig Δ c .bool →
        TypingValue nsig Δ t τ →
        TypingValue nsig Δ f τ →
        TypingValue nsig Δ (.ite c t f) τ
    | forallV {Γ : TyCtx} {b : Binder} {env : Env} {body : Expr} :
        EnvTyping nsig Δ env Γ →
        TypingExpr nsig (Γ ++ [b.ty]) body .bool →
        TypingValue nsig Δ (.forallV b env body) .bool
    | existsV {Γ : TyCtx} {b : Binder} {env : Env} {body : Expr} :
        EnvTyping nsig Δ env Γ →
        TypingExpr nsig (Γ ++ [b.ty]) body .bool →
        TypingValue nsig Δ (.existsV b env body) .bool
    | indexLit {i n : ℕ} :
        i < n →
        TypingValue nsig Δ (.indexLit i) (.index n)
    | vecLit {τ : Ty} {n : ℕ} {vs : List Value} :
        VecTyping nsig Δ τ n vs →
        TypingValue nsig Δ (.vecLit vs) (.vec τ n)
    | at {xs i : Value} {τ : Ty} {n : ℕ} :
        TypingValue nsig Δ xs (.vec τ n) →
        TypingValue nsig Δ i (.index n) →
        TypingValue nsig Δ (.at xs i) τ
    | vecEq {xs ys : Value} {n : ℕ} :
        TypingValue nsig Δ xs (.vec .real n) →
        TypingValue nsig Δ ys (.vec .real n) →
        TypingValue nsig Δ (.vecEq xs ys) .bool
    | vecNeq {xs ys : Value} {n : ℕ} :
        TypingValue nsig Δ xs (.vec .real n) →
        TypingValue nsig Δ ys (.vec .real n) →
        TypingValue nsig Δ (.vecNeq xs ys) .bool
    | vecAdd {xs ys : Value} {n : ℕ} :
        TypingValue nsig Δ xs (.vec .real n) →
        TypingValue nsig Δ ys (.vec .real n) →
        TypingValue nsig Δ (.vecAdd xs ys) (.vec .real n)
    | map {f xs : Value} {τ₁ τ₂ : Ty} {n : ℕ} :
        TypingValue nsig Δ f (.fn τ₁ τ₂) →
        TypingValue nsig Δ xs (.vec τ₁ n) →
        TypingValue nsig Δ (.map f xs) (.vec τ₂ n)
    | fold {f init xs : Value} {τ₁ τ₂ : Ty} {n : ℕ} :
        TypingValue nsig Δ f (.fn τ₁ (.fn τ₂ τ₂)) →
        TypingValue nsig Δ init τ₂ →
        TypingValue nsig Δ xs (.vec τ₁ n) →
        TypingValue nsig Δ (.fold f init xs) τ₂
    | netApp {name : NetworkId} {arg : Value} {m n : ℕ} :
        nsig name = some (m, n) →
        TypingValue nsig Δ arg (.vec .real m) →
        TypingValue nsig Δ (.netApp name arg) (.vec .real n)

  /-- Typing derivation for a variable application spine `v a₁ ... aₖ`. -/
  inductive SpineTyping (nsig : NetworkSig) (Δ : TyCtx) : Ty → List Value → Ty → Type where
    | nil {τ : Ty} : SpineTyping nsig Δ τ [] τ
    | cons {τ₁ τ₂ τ : Ty} {a : Value} {as : List Value} :
        TypingValue nsig Δ a τ₁ →
        SpineTyping nsig Δ τ₂ as τ →
        SpineTyping nsig Δ (.fn τ₁ τ₂) (a :: as) τ

  /-- Typing derivation for a closure environment `env : Env` matching `Γ : TyCtx`. -/
  inductive EnvTyping (nsig : NetworkSig) (Δ : TyCtx) : Env → TyCtx → Type where
    | nil : EnvTyping nsig Δ [] []
    | snoc {env : Env} {Γ : TyCtx} {v : Value} {τ : Ty} :
        EnvTyping nsig Δ env Γ →
        TypingValue nsig Δ v τ →
        EnvTyping nsig Δ (env ++ [v]) (Γ ++ [τ])

  /-- Elementwise typing for a `VecLiteral`. -/
  inductive VecTyping (nsig : NetworkSig) (Δ : TyCtx) : Ty → ℕ → List Value → Type where
    | nil {τ : Ty} : VecTyping nsig Δ τ 0 []
    | cons {τ : Ty} {n : ℕ} {v : Value} {vs : List Value} :
        TypingValue nsig Δ v τ →
        VecTyping nsig Δ τ n vs →
        VecTyping nsig Δ τ (n + 1) (v :: vs)
end

/-- Propositional well-typedness of a WHNF `Value`. -/
abbrev HasTypeValue (nsig : NetworkSig) (Δ : TyCtx) (v : Value) (τ : Ty) : Prop :=
  Nonempty (TypingValue nsig Δ v τ)

/-- Length of a typed vector literal matches its static vector dimension `n`. -/
theorem VecTyping.length_eq {nsig : NetworkSig} {Δ : TyCtx} {τ : Ty} :
    {n : ℕ} → {vs : List Value} → VecTyping nsig Δ τ n vs → vs.length = n
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length_eq]

/-- In a first-order context, any well-typed `Var l spine` has empty spine `spine = []`. -/
theorem SpineTyping.eq_nil_of_firstOrder {nsig : NetworkSig} {Δ : TyCtx} {τ₀ τ : Ty}
    {spine : List Value} (hfo : τ₀.IsFirstOrder) (hs : SpineTyping nsig Δ τ₀ spine τ) :
    spine = [] ∧ τ₀ = τ := by
  cases hs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => exact False.elim hfo

mutual
  /-- Evaluate a typed `Value` under network interpretation `nets` and ambient valuation `ρ`. -/
  noncomputable def denoteValue {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
      {v : Value} → {τ : Ty} → TypingValue nsig Δ v τ → EnvVal Δ → τ.Denote
    | _, _, .lam henv hbody, ρ => fun x => denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x)
    | _, _, .var hget hsp, ρ => denoteSpine nets hsp ρ (ρ.get hget)
    | _, _, .realLit r, _ => r
    | _, _, .add h₁ h₂, ρ => (denoteValue nets h₁ ρ : ℝ) + (denoteValue nets h₂ ρ : ℝ)
    | _, _, .mul h₁ h₂, ρ => (denoteValue nets h₁ ρ : ℝ) * (denoteValue nets h₂ ρ : ℝ)
    | _, _, .boolLit b, _ => b = true
    | _, _, .not h, ρ => ¬ denoteValue nets h ρ
    | _, _, .and h₁ h₂, ρ => denoteValue nets h₁ ρ ∧ denoteValue nets h₂ ρ
    | _, _, .or h₁ h₂, ρ => denoteValue nets h₁ ρ ∨ denoteValue nets h₂ ρ
    | _, _, .eq h₁ h₂, ρ => denoteValue nets h₁ ρ = denoteValue nets h₂ ρ
    | _, _, .neq h₁ h₂, ρ => denoteValue nets h₁ ρ ≠ denoteValue nets h₂ ρ
    | _, _, .order op h₁ h₂, ρ => op.eval (denoteValue nets h₁ ρ) (denoteValue nets h₂ ρ)
    | _, _, .ite hc ht hf, ρ =>
        @ite _ (denoteValue nets hc ρ) (Classical.propDecidable _)
          (denoteValue nets ht ρ) (denoteValue nets hf ρ)
    | _, _, .forallV henv hbody, ρ =>
        ∀ x, denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x)
    | _, _, .existsV henv hbody, ρ =>
        ∃ x, denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x)
    | _, _, .indexLit hi, _ => ⟨_, hi⟩
    | _, _, .vecLit hvs, ρ => denoteVec nets hvs ρ
    | _, _, .at hxs hi, ρ => denoteValue nets hxs ρ (denoteValue nets hi ρ)
    | _, _, .vecEq hxs hys, ρ => denoteValue nets hxs ρ = denoteValue nets hys ρ
    | _, _, .vecNeq hxs hys, ρ => denoteValue nets hxs ρ ≠ denoteValue nets hys ρ
    | _, _, .vecAdd hxs hys, ρ =>
        fun i => (denoteValue nets hxs ρ i : ℝ) + (denoteValue nets hys ρ i : ℝ)
    | _, _, .map hf hxs, ρ =>
        fun i => denoteValue nets hf ρ (denoteValue nets hxs ρ i)
    | _, _, .fold hf hinit hxs, ρ =>
        Fin.foldr _ (fun i acc => denoteValue nets hf ρ (denoteValue nets hxs ρ i) acc)
          (denoteValue nets hinit ρ)
    | _, _, .netApp hsig harg, ρ => nets.eval _ _ _ hsig (denoteValue nets harg ρ)

  /-- Apply a typed argument spine to a semantic head value. -/
  noncomputable def denoteSpine {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
      {τ₀ τ : Ty} → {spine : List Value} →
      SpineTyping nsig Δ τ₀ spine τ → EnvVal Δ → τ₀.Denote → τ.Denote
    | _, _, _, .nil, _, f => f
    | _, _, _, .cons ha hsp, ρ, f => denoteSpine nets hsp ρ (f (denoteValue nets ha ρ))

  /-- Evaluate a typed closure environment into an `EnvVal Γ`. -/
  noncomputable def denoteEnv {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
      {env : Env} → {Γ : TyCtx} → EnvTyping nsig Δ env Γ → EnvVal Δ → EnvVal Γ
    | _, _, .nil, _ => EnvVal.empty
    | _, _, .snoc henv hv, ρ => (denoteEnv nets henv ρ).snoc (denoteValue nets hv ρ)

  /-- Evaluate a typed vector literal of `Value`s. -/
  noncomputable def denoteVec {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx} :
      {τ : Ty} → {n : ℕ} → {vs : List Value} →
      VecTyping nsig Δ τ n vs → EnvVal Δ → (Fin n → τ.Denote)
    | _, _, _, .nil, _ => Fin.elim0
    | _, _, _, .cons hv hvs, ρ => Fin.cons (denoteValue nets hv ρ) (denoteVec nets hvs ρ)
end

/-- Every inhabited context admits a semantic valuation. -/
theorem inhabitedCtx_nonempty_envVal {Γ : TyCtx} (hΓ : InhabitedCtx Γ) : Nonempty (EnvVal Γ) := by
  classical
  refine ⟨fun l hl => ?_⟩
  have hmem : Γ[l] ∈ Γ := List.getElem_mem hl
  exact Classical.choice ((Ty.isInhabited_iff_nonempty _).1 (hΓ _ hmem))

/-- Every well-typed `Value` in an inhabited context has an inhabited type. -/
theorem TypingValue.ty_inhabited {nsig : NetworkSig} {Δ : TyCtx} {v : Value} {τ : Ty}
    (hΔ : InhabitedCtx Δ) (hv : TypingValue nsig Δ v τ) : τ.IsInhabited := by
  obtain ⟨ρ⟩ := inhabitedCtx_nonempty_envVal hΔ
  let nets : NetworkInterp nsig := ⟨fun _ _ _ _ _ => fun _ => 0⟩
  exact (Ty.isInhabited_iff_nonempty τ).2 ⟨denoteValue nets hv ρ⟩

/-- A `Value` is a head literal (normal value constructor that does not block enclosing
eliminators): real, bool, index, vector literals, and lambda closures. -/
def Value.IsHeadLiteral : Value → Prop
  | .realLit _ => True
  | .boolLit _ => True
  | .indexLit _ => True
  | .vecLit _ => True
  | .lam _ _ _ => True
  | _ => False

@[simp] theorem Value.isHeadLiteral_realLit (r : ℝ) : (Value.realLit r).IsHeadLiteral := by
  trivial
@[simp] theorem Value.isHeadLiteral_boolLit (b : Bool) : (Value.boolLit b).IsHeadLiteral := by
  trivial
@[simp] theorem Value.isHeadLiteral_indexLit (i : ℕ) : (Value.indexLit i).IsHeadLiteral := by
  trivial
@[simp] theorem Value.isHeadLiteral_vecLit (vs : List Value) :
    (Value.vecLit vs).IsHeadLiteral := by trivial
@[simp] theorem Value.isHeadLiteral_lam (b : Binder) (env : Env) (body : Expr) :
    (Value.lam b env body).IsHeadLiteral := by trivial

/-- Predicate asserting that the outermost constructor of a `Value` is immediately reducible by
its builtin evaluation rule (`evalAdd`, `evalMul`, `evalAt`, `evalMap`, `evalFold`,
`evalVectorAdd`, etc., Section 3.2 of `arXiv:2402.01353`). -/
def Value.HeadReducible : Value → Prop
  | .add (.realLit _) (.realLit _) => True
  | .mul (.realLit _) (.realLit _) => True
  | .not (.boolLit _) => True
  | .and (.boolLit _) (.boolLit _) => True
  | .or (.boolLit _) (.boolLit _) => True
  | .eq (.realLit _) (.realLit _) => True
  | .neq (.realLit _) (.realLit _) => True
  | .order _ (.realLit _) (.realLit _) => True
  | .ite (.boolLit _) _ _ => True
  | .at (.vecLit vs) (.indexLit k) => k < vs.length
  | .vecAdd (.vecLit vs) (.vecLit ws) => vs.length = ws.length
  | .vecEq (.vecLit vs) (.vecLit ws) => vs.length = ws.length
  | .vecNeq (.vecLit vs) (.vecLit ws) => vs.length = ws.length
  | .map _ (.vecLit _) => True
  | .fold _ _ (.vecLit _) => True
  | _ => False

/-- Predicate asserting that a `Value` can evaluate further by a head or contextual builtin step
(ignoring unevaluated closure bodies and vector literal elements). -/
def Value.CanStep : Value → Prop
  | .add e₁ e₂ => (Value.add e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .mul e₁ e₂ => (Value.mul e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .not e => (Value.not e).HeadReducible ∨ e.CanStep
  | .and e₁ e₂ => (Value.and e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .or e₁ e₂ => (Value.or e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .eq e₁ e₂ => (Value.eq e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .neq e₁ e₂ => (Value.neq e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .order op e₁ e₂ => (Value.order op e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep
  | .ite c t f => (Value.ite c t f).HeadReducible ∨ c.CanStep
  | .at xs i => (Value.at xs i).HeadReducible ∨ xs.CanStep ∨ i.CanStep
  | .vecEq xs ys => (Value.vecEq xs ys).HeadReducible ∨ xs.CanStep ∨ ys.CanStep
  | .vecNeq xs ys => (Value.vecNeq xs ys).HeadReducible ∨ xs.CanStep ∨ ys.CanStep
  | .vecAdd xs ys => (Value.vecAdd xs ys).HeadReducible ∨ xs.CanStep ∨ ys.CanStep
  | .map f xs => (Value.map f xs).HeadReducible ∨ xs.CanStep
  | .fold f init xs => (Value.fold f init xs).HeadReducible ∨ xs.CanStep
  | .netApp _ arg => arg.CanStep
  | _ => False

/-- Any head-reducible value can take an evaluation step. -/
theorem Value.canStep_of_headReducible {v : Value} (h : v.HeadReducible) : v.CanStep := by
  cases v <;> simp only [Value.HeadReducible, Value.CanStep] at h ⊢
  all_goals exact Or.inl h

/-- A head literal cannot take an evaluation step. -/
theorem Value.not_canStep_of_isHeadLiteral {v : Value} (h : v.IsHeadLiteral) : ¬ v.CanStep := by
  cases v <;> simp [Value.IsHeadLiteral, Value.CanStep] at h ⊢

/-- A neutral variable cannot take an evaluation step. -/
@[simp] theorem Value.not_canStep_var (l : Level) (sp : List Value) :
    ¬ (Value.var l sp).CanStep := by
  simp [Value.CanStep]

@[simp] theorem Value.not_isHeadLiteral_var (l : Level) (sp : List Value) :
    ¬ (Value.var l sp).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_add (e₁ e₂ : Value) :
    ¬ (Value.add e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_mul (e₁ e₂ : Value) :
    ¬ (Value.mul e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_not (e : Value) :
    ¬ (Value.not e).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_and (e₁ e₂ : Value) :
    ¬ (Value.and e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_or (e₁ e₂ : Value) :
    ¬ (Value.or e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_eq (e₁ e₂ : Value) :
    ¬ (Value.eq e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_neq (e₁ e₂ : Value) :
    ¬ (Value.neq e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_order (op : OrderOp) (e₁ e₂ : Value) :
    ¬ (Value.order op e₁ e₂).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_ite (c t f : Value) :
    ¬ (Value.ite c t f).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_forallV (b : Binder) (env : Env) (body : Expr) :
    ¬ (Value.forallV b env body).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_existsV (b : Binder) (env : Env) (body : Expr) :
    ¬ (Value.existsV b env body).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_at (xs i : Value) :
    ¬ (Value.at xs i).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_vecEq (xs ys : Value) :
    ¬ (Value.vecEq xs ys).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_vecNeq (xs ys : Value) :
    ¬ (Value.vecNeq xs ys).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_vecAdd (xs ys : Value) :
    ¬ (Value.vecAdd xs ys).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_map (f xs : Value) :
    ¬ (Value.map f xs).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_fold (f init xs : Value) :
    ¬ (Value.fold f init xs).IsHeadLiteral := by simp [Value.IsHeadLiteral]
@[simp] theorem Value.not_isHeadLiteral_netApp (name : NetworkId) (arg : Value) :
    ¬ (Value.netApp name arg).IsHeadLiteral := by simp [Value.IsHeadLiteral]

/-- Head reducibility of addition on two real literals. -/
@[simp] theorem Value.headReducible_add_realLit (x y : ℝ) :
    (Value.add (.realLit x) (.realLit y)).HeadReducible := by trivial

/-- Head reducibility of `At` on a vector literal and an in-bounds index literal. -/
@[simp] theorem Value.headReducible_at_vecLit_indexLit (vs : List Value) (k : ℕ) :
    (Value.at (.vecLit vs) (.indexLit k)).HeadReducible ↔ k < vs.length := by rfl

/-- Head reducibility of `VectorAdd` on two equal-length vector literals. -/
@[simp] theorem Value.headReducible_vecAdd_vecLit (vs ws : List Value) :
    (Value.vecAdd (.vecLit vs) (.vecLit ws)).HeadReducible ↔ vs.length = ws.length := by rfl

/-- Head reducibility of `Map` on any vector literal. -/
@[simp] theorem Value.headReducible_map_vecLit (f : Value) (vs : List Value) :
    (Value.map f (.vecLit vs)).HeadReducible := by trivial

/-- Head reducibility of `Fold` on any vector literal. -/
@[simp] theorem Value.headReducible_fold_vecLit (f init : Value) (vs : List Value) :
    (Value.fold f init (.vecLit vs)).HeadReducible := by trivial

/-- Stepping characterization for `Value.add`. -/
theorem Value.canStep_add_iff (e₁ e₂ : Value) :
    (Value.add e₁ e₂).CanStep ↔
      (Value.add e₁ e₂).HeadReducible ∨ e₁.CanStep ∨ e₂.CanStep := by rfl

/-- Stepping characterization for `Value.at`. -/
theorem Value.canStep_at_iff (xs i : Value) :
    (Value.at xs i).CanStep ↔
      (Value.at xs i).HeadReducible ∨ xs.CanStep ∨ i.CanStep := by rfl

/-- Stepping characterization for `Value.vecAdd`. -/
theorem Value.canStep_vecAdd_iff (xs ys : Value) :
    (Value.vecAdd xs ys).CanStep ↔
      (Value.vecAdd xs ys).HeadReducible ∨ xs.CanStep ∨ ys.CanStep := by rfl

/-- Stepping characterization for `Value.map`. -/
theorem Value.canStep_map_iff (f xs : Value) :
    (Value.map f xs).CanStep ↔
      (Value.map f xs).HeadReducible ∨ xs.CanStep := by rfl

/-- Stepping characterization for `Value.fold`. -/
theorem Value.canStep_fold_iff (f init xs : Value) :
    (Value.fold f init xs).CanStep ↔
      (Value.fold f init xs).HeadReducible ∨ xs.CanStep := by rfl

/-- Stepping characterization for `Value.netApp`. -/
@[simp] theorem Value.canStep_netApp_iff (name : NetworkId) (arg : Value) :
    (Value.netApp name arg).CanStep ↔ arg.CanStep := by rfl

/-- `Value.fold` on a `NetworkApplication` is not head-reducible. -/
@[simp] theorem Value.not_headReducible_fold_netApp (f init : Value) (name : NetworkId)
    (arg : Value) : ¬ (Value.fold f init (.netApp name arg)).HeadReducible := by
  simp [Value.HeadReducible]

/-- `Value.add` with a real literal and a variable cannot step. -/
theorem Value.not_canStep_add_realLit_var (r : ℝ) (l : Level) (sp : List Value) :
    ¬ (Value.add (.realLit r) (.var l sp)).CanStep := by
  simp [Value.CanStep, Value.HeadReducible]

/-- Metadata for a single neural network application eliminated into fresh input/output
vector variables `(inputVar, outputVar)` (Section 3.5). -/
@[ext] structure NetworkAppRecord where
  /-- Identifier of the applied neural network. -/
  networkId : NetworkId
  /-- Input dimension `m`. -/
  inputDim : ℕ
  /-- Output dimension `n`. -/
  outputDim : ℕ
  /-- Fresh vector variable representing the network input `x`. -/
  inputVar : VectorVar
  /-- Fresh vector variable representing the network output `y`. -/
  outputVar : VectorVar
  deriving DecidableEq, Repr

/-- Global compiler context `Ctx` tracking bound variables, the mapping from each vector variable
to its element real variables, and introduced network applications (Sections 3.1 & 3.5). -/
@[ext] structure Ctx where
  /-- Typing stack of all bound variables in scope (de Bruijn level `l` has type `boundVars[l]`). -/
  boundVars : TyCtx
  /-- Mapping `(v, elems)` from each vector variable `v` to the list of real variables
  representing its elements. -/
  vectorVars : List (VectorVar × List RealVar)
  /-- List of network applications eliminated so far. -/
  networkApps : List NetworkAppRecord
  deriving DecidableEq, Repr

/-- Empty initial compiler context. -/
@[expose] def Ctx.empty : Ctx :=
  { boundVars := []
    vectorVars := []
    networkApps := [] }

/-- Look up the element real variables registered for a vector variable `v`. -/
@[expose] def Ctx.lookupVectorVars (ctx : Ctx) (v : VectorVar) : Option (List RealVar) :=
  (ctx.vectorVars.find? (fun p => p.1 == v)).map Prod.snd

/-- Introduce a fresh scalar real variable into `Ctx` (returns its level and updated context). -/
@[expose] def Ctx.addRealVar (ctx : Ctx) : RealVar × Ctx :=
  let v : RealVar := ctx.boundVars.length
  (v, { ctx with boundVars := ctx.boundVars ++ [.real] })

/-- Introduce a fresh vector variable of dimension `n` together with its `n` element real
variables (`addVectorVariableToCtx` in Section 3.1, `main.tex:749-760`). -/
@[expose] def Ctx.addVectorVar (ctx : Ctx) (n : ℕ) : VectorVar × Ctx :=
  let base : Level := ctx.boundVars.length
  let elems : List RealVar := (List.range n).map (fun k => base + 1 + k)
  let newBound : TyCtx := ctx.boundVars ++ ([Ty.vec Ty.real n] ++ List.replicate n Ty.real)
  (base,
    { boundVars := newBound
      vectorVars := (base, elems) :: ctx.vectorVars
      networkApps := ctx.networkApps })

/-- Structural well-formedness invariant of `Ctx`:
1. Every entry `(v, elems)` in `vectorVars` has `boundVars[v]? = some (.vec .real elems.length)`,
   every element variable `e ∈ elems` has `boundVars[e]? = some .real`, and `elems` has no
   duplicates.
2. Every `NetworkAppRecord` refers to valid input/output vector variables of matching dimensions
   in `boundVars` and `vectorVars`. -/
structure Ctx.WellFormed (nsig : NetworkSig) (ctx : Ctx) : Prop where
  /-- Each vector variable entry matches its declared dimension and distinct real elements. -/
  vectorVars_valid :
    ∀ p ∈ ctx.vectorVars,
      ctx.boundVars[p.1]? = some (.vec .real p.2.length) ∧
      (∀ e ∈ p.2, ctx.boundVars[e]? = some .real) ∧
      p.2.Nodup
  /-- Vector variable keys are pairwise distinct. -/
  vectorVars_keys_nodup : (ctx.vectorVars.map Prod.fst).Nodup
  /-- Every network application record matches `nsig` and points to valid vector variables. -/
  networkApps_valid :
    ∀ rec ∈ ctx.networkApps,
      nsig rec.networkId = some (rec.inputDim, rec.outputDim) ∧
      ctx.boundVars[rec.inputVar]? = some (.vec .real rec.inputDim) ∧
      ctx.boundVars[rec.outputVar]? = some (.vec .real rec.outputDim)

/-- The empty context is well-formed. -/
theorem Ctx.empty_wellFormed (nsig : NetworkSig) : Ctx.empty.WellFormed nsig where
  vectorVars_valid := by intro _ h; cases h
  vectorVars_keys_nodup := List.nodup_nil
  networkApps_valid := by intro _ h; cases h

/-- Extending `boundVars` on the right preserves all existing `getElem?` lookups. -/
theorem list_getElem?_append_of_some {α : Type*} {xs ys : List α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) : (xs ++ ys)[i]? = some a := by
  have hi : i < xs.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  rw [List.getElem?_append_left hi, h]

/-- Adding a fresh real variable preserves `Ctx.WellFormed`. -/
theorem Ctx.addRealVar_wellFormed {nsig : NetworkSig} {ctx : Ctx}
    (hwf : ctx.WellFormed nsig) : (ctx.addRealVar).2.WellFormed nsig where
  vectorVars_valid := by
    intro p hp
    obtain ⟨hv, he, hnd⟩ := hwf.vectorVars_valid p hp
    exact ⟨list_getElem?_append_of_some hv,
      fun e hem => list_getElem?_append_of_some (he e hem), hnd⟩
  vectorVars_keys_nodup := hwf.vectorVars_keys_nodup
  networkApps_valid := by
    intro rec hrec
    obtain ⟨hs, hi, ho⟩ := hwf.networkApps_valid rec hrec
    exact ⟨hs, list_getElem?_append_of_some hi, list_getElem?_append_of_some ho⟩

/-- Adding a fresh vector variable and its `n` element variables preserves `Ctx.WellFormed`. -/
theorem Ctx.addVectorVar_wellFormed {nsig : NetworkSig} {ctx : Ctx} (n : ℕ)
    (hwf : ctx.WellFormed nsig) : (ctx.addVectorVar n).2.WellFormed nsig := by
  set base := ctx.boundVars.length
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp only [Ctx.addVectorVar, List.mem_cons] at hp
    rcases hp with rfl | hp
    · refine ⟨?_, ?_, ?_⟩
      · simp only [Ctx.addVectorVar, List.length_map, List.length_range]
        rw [List.getElem?_append_right (le_refl base)]
        simp [base]
      · intro e he
        simp only [List.mem_map, List.mem_range] at he
        rcases he with ⟨k, hk, rfl⟩
        simp only [Ctx.addVectorVar]
        rw [List.getElem?_append_right (by omega)]
        have hsub : base + 1 + k - base = k + 1 := by omega
        rw [hsub]
        simp [hk]
      · refine List.nodup_range.map (f := fun k => base + 1 + k) ?_
        intro a b hab
        dsimp only at hab
        omega
    · obtain ⟨hv, he, hnd⟩ := hwf.vectorVars_valid p hp
      simp only [Ctx.addVectorVar]
      exact ⟨list_getElem?_append_of_some hv,
        fun e hem => list_getElem?_append_of_some (he e hem), hnd⟩
  · simp only [Ctx.addVectorVar, List.map_cons, List.nodup_cons]
    refine ⟨?_, hwf.vectorVars_keys_nodup⟩
    intro hmem
    simp only [List.mem_map] at hmem
    rcases hmem with ⟨p, hp, hp1⟩
    obtain ⟨hv, _, _⟩ := hwf.vectorVars_valid p hp
    rw [hp1] at hv
    have hnone : ctx.boundVars[base]? = none := List.getElem?_eq_none (le_refl base)
    rw [hnone] at hv
    cases hv
  · intro rec hrec
    obtain ⟨hs, hi, ho⟩ := hwf.networkApps_valid rec hrec
    simp only [Ctx.addVectorVar]
    exact ⟨hs, list_getElem?_append_of_some hi, list_getElem?_append_of_some ho⟩

/-- Coherent valuation for a compiler `Ctx`:
1. Every vector variable `v` in `ctx.vectorVars` agrees coordinatewise with its element real
   variables `elems`.
2. Every recorded network application `(f, x, y)` satisfies `y = f(x)` under `nets`. -/
structure CoherentValuation {nsig : NetworkSig} (nets : NetworkInterp nsig) (ctx : Ctx)
    (ρReal : RealVar → ℝ) (ρVec : VectorVar → (n : ℕ) → (Fin n → ℝ)) : Prop where
  /-- Coordinate coherence between each vector variable and its registered element variables. -/
  vec_elem_eq :
    ∀ p ∈ ctx.vectorVars, ∀ (i : Fin p.2.length),
      ρVec p.1 p.2.length i = ρReal p.2[i]
  /-- Network semantics coherence: each output vector equals the network applied to its input. -/
  network_eq :
    ∀ rec ∈ ctx.networkApps, ∀ (hsig : nsig rec.networkId = some (rec.inputDim, rec.outputDim)),
      ρVec rec.outputVar rec.outputDim =
        nets.eval rec.networkId rec.inputDim rec.outputDim hsig (ρVec rec.inputVar rec.inputDim)

/-! ### Semantic Evaluation Equations, Valuation Restriction/Extension, and Weakening -/

/-- Restrict a valuation on `Γ ++ Γ'` to the prefix `Γ`. -/
def EnvVal.restrict {Γ Γ' : TyCtx} (ρ : EnvVal (Γ ++ Γ')) : EnvVal Γ :=
  fun l hl =>
    cast (congrArg Ty.Denote (List.getElem_append_left hl))
      (ρ l (Nat.lt_of_lt_of_le hl (by simp)))

/-- Looking up a level in a restricted valuation agrees with the original valuation. -/
@[simp] theorem EnvVal.get_restrict {Γ Γ' : TyCtx} {l : ℕ} {τ : Ty}
    (ρ : EnvVal (Γ ++ Γ')) (h : Γ[l]? = some τ) (h' : (Γ ++ Γ')[l]? = some τ) :
    ρ.restrict.get h = ρ.get h' := by
  have hl : l < Γ.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h
    cases h
  simp only [EnvVal.get, EnvVal.restrict, cast_cast]

/-- Concatenate two valuations on `Γ` and `Γ'` into a valuation on `Γ ++ Γ'`. -/
def EnvVal.extend {Γ Γ' : TyCtx} (ρ : EnvVal Γ) (ρ' : EnvVal Γ') : EnvVal (Γ ++ Γ') :=
  fun l hl =>
    if h : l < Γ.length then
      cast (congrArg Ty.Denote (List.getElem_append_left h).symm) (ρ l h)
    else
      have hsub : l - Γ.length < Γ'.length := by
        simp only [List.length_append] at hl
        omega
      cast (congrArg Ty.Denote (List.getElem_append_right (Nat.le_of_not_lt h)).symm)
        (ρ' (l - Γ.length) hsub)

/-- Restricting an extended valuation recovers the original prefix valuation. -/
@[simp] theorem EnvVal.restrict_extend {Γ Γ' : TyCtx} (ρ : EnvVal Γ) (ρ' : EnvVal Γ') :
    (ρ.extend ρ').restrict = ρ := by
  funext l hl
  simp only [EnvVal.restrict, EnvVal.extend, hl, ↓reduceDIte, cast_cast, cast_eq]

/-- Looking up an older level after `EnvVal.extend` returns the original value. -/
@[simp] theorem EnvVal.get_extend_left {Γ Γ' : TyCtx} {l : ℕ} {τ : Ty}
    (ρ : EnvVal Γ) (ρ' : EnvVal Γ') (h : Γ[l]? = some τ) (h' : (Γ ++ Γ')[l]? = some τ) :
    (ρ.extend ρ').get h' = ρ.get h := by
  rw [← EnvVal.get_restrict (ρ.extend ρ') h h', EnvVal.restrict_extend]

/-- Looking up a suffix level `Γ.length + k` after `EnvVal.extend` returns `ρ'` at `k`. -/
@[simp] theorem EnvVal.get_extend_right {Γ Γ' : TyCtx} {k : ℕ} {τ : Ty}
    (ρ : EnvVal Γ) (ρ' : EnvVal Γ') (hk : Γ'[k]? = some τ)
    (h' : (Γ ++ Γ')[Γ.length + k]? = some τ) :
    (ρ.extend ρ').get h' = ρ'.get hk := by
  have hnot : ¬ Γ.length + k < Γ.length := by omega
  have hklt : k < Γ'.length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
    cases hk
  simp only [EnvVal.get, EnvVal.extend, hnot, ↓reduceDIte, cast_cast]
  have h1 : ∀ (m : ℕ) (hm : m < Γ'.length) (_ : m = k)
      (h₁ : (Γ'[m]'hm).Denote = τ.Denote) (h₂ : (Γ'[k]'hklt).Denote = τ.Denote),
      cast h₁ (ρ' m hm) = cast h₂ (ρ' k hklt) := by
    rintro _ _ rfl _ _; rfl
  exact h1 _ _ (Nat.add_sub_cancel_left _ _) _ _

/-- Valuation on `[.vec .real n] ++ List.replicate n .real` assigning a vector `x : Fin n → ℝ`
to the vector variable and `x i` to its `i`-th element variable. -/
def envValOfVec {n : ℕ} (x : Fin n → ℝ) : EnvVal ([Ty.vec Ty.real n] ++ List.replicate n Ty.real) :=
  fun l hl =>
    match l with
    | 0 => x
    | k + 1 =>
      have hk : k < n := by
        simp only [List.length_append, List.length_singleton, List.length_replicate] at hl
        omega
      have hty : (([Ty.vec Ty.real n] ++ List.replicate n Ty.real)[k + 1]'hl) = Ty.real := by
        simp
      cast (congrArg Ty.Denote hty.symm) (x ⟨k, hk⟩)

/-- Looking up the vector variable (index `0`) in `envValOfVec x` returns `x`. -/
theorem envValOfVec_get_zero {n : ℕ} (x : Fin n → ℝ)
    (h : ([Ty.vec Ty.real n] ++ List.replicate n Ty.real)[0]? = some (.vec .real n)) :
    (envValOfVec x).get h = x := by
  simp [EnvVal.get, envValOfVec]

/-- Looking up element variable `k + 1` in `envValOfVec x` returns `x ⟨k, hk⟩`. -/
@[simp] theorem envValOfVec_get_succ {n : ℕ} (x : Fin n → ℝ) {k : ℕ} (hk : k < n)
    (h : ([Ty.vec Ty.real n] ++ List.replicate n Ty.real)[k + 1]? = some .real) :
    (envValOfVec x).get h = x ⟨k, hk⟩ := by
  simp [EnvVal.get, envValOfVec]

/-- Denotation of a `Value.var` with an empty spine. -/
theorem denoteValue_var_nil {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {l : Level} {τ : Ty} (hget : Δ[l]? = some τ) (ρ : EnvVal Δ) :
    denoteValue nets (TypingValue.var hget .nil) ρ = ρ.get hget := by rfl

/-- Denotation of `Value.realLit`. -/
@[simp] theorem denoteValue_realLit {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    (r : ℝ) (ρ : EnvVal Δ) :
    denoteValue nets (TypingValue.realLit (nsig := nsig) (Δ := Δ) r) ρ = r := by rfl

/-- Denotation of `Value.add`. -/
@[simp] theorem denoteValue_add {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .real) (h₂ : TypingValue nsig Δ v₂ .real)
    (ρ : EnvVal Δ) :
    denoteValue nets (.add h₁ h₂) ρ = denoteValue nets h₁ ρ + denoteValue nets h₂ ρ := by rfl

/-- Denotation of `Value.mul`. -/
@[simp] theorem denoteValue_mul {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .real) (h₂ : TypingValue nsig Δ v₂ .real)
    (ρ : EnvVal Δ) :
    denoteValue nets (.mul h₁ h₂) ρ = denoteValue nets h₁ ρ * denoteValue nets h₂ ρ := by rfl

/-- Denotation of `Value.boolLit`. -/
@[simp] theorem denoteValue_boolLit {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    (b : Bool) (ρ : EnvVal Δ) :
    denoteValue nets (TypingValue.boolLit (nsig := nsig) (Δ := Δ) b) ρ = (b = true) := by rfl

/-- Denotation of `Value.not`. -/
@[simp] theorem denoteValue_not {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v : Value} (h : TypingValue nsig Δ v .bool) (ρ : EnvVal Δ) :
    denoteValue nets (.not h) ρ = (¬ denoteValue nets h ρ) := by rfl

/-- Denotation of `Value.and`. -/
@[simp] theorem denoteValue_and {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .bool) (h₂ : TypingValue nsig Δ v₂ .bool)
    (ρ : EnvVal Δ) :
    denoteValue nets (.and h₁ h₂) ρ = (denoteValue nets h₁ ρ ∧ denoteValue nets h₂ ρ) := by rfl

/-- Denotation of `Value.or`. -/
@[simp] theorem denoteValue_or {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .bool) (h₂ : TypingValue nsig Δ v₂ .bool)
    (ρ : EnvVal Δ) :
    denoteValue nets (.or h₁ h₂) ρ = (denoteValue nets h₁ ρ ∨ denoteValue nets h₂ ρ) := by rfl

/-- Denotation of `Value.eq`. -/
@[simp] theorem denoteValue_eq {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .real) (h₂ : TypingValue nsig Δ v₂ .real)
    (ρ : EnvVal Δ) :
    denoteValue nets (.eq h₁ h₂) ρ = (denoteValue nets h₁ ρ = denoteValue nets h₂ ρ) := by rfl

/-- Denotation of `Value.neq`. -/
@[simp] theorem denoteValue_neq {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .real) (h₂ : TypingValue nsig Δ v₂ .real)
    (ρ : EnvVal Δ) :
    denoteValue nets (.neq h₁ h₂) ρ = (denoteValue nets h₁ ρ ≠ denoteValue nets h₂ ρ) := by rfl

/-- Denotation of `Value.order`. -/
@[simp] theorem denoteValue_order {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {op : OrderOp} {v₁ v₂ : Value} (h₁ : TypingValue nsig Δ v₁ .real)
    (h₂ : TypingValue nsig Δ v₂ .real) (ρ : EnvVal Δ) :
    denoteValue nets (.order (op := op) h₁ h₂) ρ =
      op.eval (denoteValue nets h₁ ρ) (denoteValue nets h₂ ρ) := by rfl

/-- Denotation of `Value.ite`. -/
@[simp] theorem denoteValue_ite {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} {c t f : Value} (hc : TypingValue nsig Δ c .bool)
    (ht : TypingValue nsig Δ t τ) (hf : TypingValue nsig Δ f τ) (ρ : EnvVal Δ) :
    denoteValue nets (.ite hc ht hf) ρ =
      @ite _ (denoteValue nets hc ρ) (Classical.propDecidable _)
        (denoteValue nets ht ρ) (denoteValue nets hf ρ) := by rfl

/-- Denotation of `Value.forallV`. -/
theorem denoteValue_forallV {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Γ : TyCtx}
    {b : Binder} {env : Env} {body : Expr} (henv : EnvTyping nsig Δ env Γ)
    (hbody : TypingExpr nsig (Γ ++ [b.ty]) body .bool) (ρ : EnvVal Δ) :
    denoteValue nets (.forallV (b := b) henv hbody) ρ =
      ∀ x, denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x) := by rfl

/-- Denotation of `Value.existsV`. -/
theorem denoteValue_existsV {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Γ : TyCtx}
    {b : Binder} {env : Env} {body : Expr} (henv : EnvTyping nsig Δ env Γ)
    (hbody : TypingExpr nsig (Γ ++ [b.ty]) body .bool) (ρ : EnvVal Δ) :
    denoteValue nets (.existsV (b := b) henv hbody) ρ =
      ∃ x, denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x) := by rfl

/-- Denotation of `Value.indexLit`. -/
@[simp] theorem denoteValue_indexLit {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {k n : ℕ} (hi : k < n) (ρ : EnvVal Δ) :
    denoteValue nets (TypingValue.indexLit (nsig := nsig) (Δ := Δ) hi) ρ = ⟨k, hi⟩ := by rfl

/-- Denotation of `Value.vecLit`. -/
@[simp] theorem denoteValue_vecLit {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} {n : ℕ} {vs : List Value} (hvs : VecTyping nsig Δ τ n vs) (ρ : EnvVal Δ) :
    denoteValue nets (.vecLit hvs) ρ = denoteVec nets hvs ρ := by rfl

/-- Denotation of `Value.at`. -/
@[simp] theorem denoteValue_at {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} {n : ℕ} {xs i : Value} (hxs : TypingValue nsig Δ xs (.vec τ n))
    (hi : TypingValue nsig Δ i (.index n)) (ρ : EnvVal Δ) :
    denoteValue nets (.at hxs hi) ρ = denoteValue nets hxs ρ (denoteValue nets hi ρ) := by rfl

/-- Denotation of `Value.vecEq`. -/
@[simp] theorem denoteValue_vecEq {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {n : ℕ} {xs ys : Value} (hxs : TypingValue nsig Δ xs (.vec .real n))
    (hys : TypingValue nsig Δ ys (.vec .real n)) (ρ : EnvVal Δ) :
    denoteValue nets (.vecEq hxs hys) ρ =
      (denoteValue nets hxs ρ = denoteValue nets hys ρ) := by rfl

/-- Denotation of `Value.vecNeq`. -/
@[simp] theorem denoteValue_vecNeq {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {n : ℕ} {xs ys : Value} (hxs : TypingValue nsig Δ xs (.vec .real n))
    (hys : TypingValue nsig Δ ys (.vec .real n)) (ρ : EnvVal Δ) :
    denoteValue nets (.vecNeq hxs hys) ρ =
      (denoteValue nets hxs ρ ≠ denoteValue nets hys ρ) := by rfl

/-- Denotation of `Value.vecAdd`. -/
@[simp] theorem denoteValue_vecAdd {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {n : ℕ} {xs ys : Value} (hxs : TypingValue nsig Δ xs (.vec .real n))
    (hys : TypingValue nsig Δ ys (.vec .real n)) (ρ : EnvVal Δ) :
    denoteValue nets (.vecAdd hxs hys) ρ =
      fun i => denoteValue nets hxs ρ i + denoteValue nets hys ρ i := by rfl

/-- Denotation of `Value.map`. -/
@[simp] theorem denoteValue_map {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {n : ℕ} {f xs : Value} (hf : TypingValue nsig Δ f (.fn τ₁ τ₂))
    (hxs : TypingValue nsig Δ xs (.vec τ₁ n)) (ρ : EnvVal Δ) :
    denoteValue nets (.map hf hxs) ρ =
      fun i => denoteValue nets hf ρ (denoteValue nets hxs ρ i) := by rfl

/-- Denotation of `Value.fold`. -/
@[simp] theorem denoteValue_fold {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ : Ty} {n : ℕ} {f init xs : Value}
    (hf : TypingValue nsig Δ f (.fn τ₁ (.fn τ₂ τ₂)))
    (hinit : TypingValue nsig Δ init τ₂)
    (hxs : TypingValue nsig Δ xs (.vec τ₁ n)) (ρ : EnvVal Δ) :
    denoteValue nets (.fold hf hinit hxs) ρ =
      Fin.foldr n (fun i acc => denoteValue nets hf ρ (denoteValue nets hxs ρ i) acc)
        (denoteValue nets hinit ρ) := by rfl

/-- Denotation of `Value.netApp`. -/
@[simp] theorem denoteValue_netApp {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {nid : NetworkId} {m n : ℕ} {arg : Value} (hsig : nsig nid = some (m, n))
    (harg : TypingValue nsig Δ arg (.vec .real m)) (ρ : EnvVal Δ) :
    denoteValue nets (.netApp hsig harg) ρ =
      nets.eval nid m n hsig (denoteValue nets harg ρ) := by rfl

/-- Denotation of `Value.lam`. -/
@[simp] theorem denoteValue_lam {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Γ : TyCtx}
    {b : Binder} {env : Env} {body : Expr} {τ₂ : Ty} (henv : EnvTyping nsig Δ env Γ)
    (hbody : TypingExpr nsig (Γ ++ [b.ty]) body τ₂) (ρ : EnvVal Δ) :
    denoteValue nets (.lam (b := b) henv hbody) ρ =
      fun x => denoteExpr nets hbody ((denoteEnv nets henv ρ).snoc x) := by rfl

/-- Denotation of `Expr.not`. -/
@[simp] theorem denoteExpr_not {nsig : NetworkSig} (nets : NetworkInterp nsig) {Γ : TyCtx}
    {e : Expr} (h : TypingExpr nsig Γ e .bool) (ρ : EnvVal Γ) :
    denoteExpr nets (.not h) ρ = (¬ denoteExpr nets h ρ) := by rfl

/-- Denotation of `Expr.var`. -/
@[simp] theorem denoteExpr_var {nsig : NetworkSig} (nets : NetworkInterp nsig) {Γ : TyCtx}
    {l : Level} {τ : Ty} (h : Γ[l]? = some τ) (ρ : EnvVal Γ) :
    denoteExpr nets (TypingExpr.var (nsig := nsig) h) ρ = ρ.get h := by rfl

/-- Denotation of `VecTyping.nil`. -/
@[simp] theorem denoteVec_nil {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} (ρ : EnvVal Δ) :
    denoteVec nets (VecTyping.nil (nsig := nsig) (Δ := Δ) (τ := τ)) ρ = Fin.elim0 := by rfl

/-- Denotation of `VecTyping.cons`. -/
@[simp] theorem denoteVec_cons {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} {n : ℕ} {v : Value} {vs : List Value} (hv : TypingValue nsig Δ v τ)
    (hvs : VecTyping nsig Δ τ n vs) (ρ : EnvVal Δ) :
    denoteVec nets (.cons hv hvs) ρ =
      Fin.cons (denoteValue nets hv ρ) (denoteVec nets hvs ρ) := by rfl

/-- Denotation of `SpineTyping.nil`. -/
@[simp] theorem denoteSpine_nil {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ : Ty} (ρ : EnvVal Δ) (f : τ.Denote) :
    denoteSpine nets (SpineTyping.nil (nsig := nsig) (Δ := Δ)) ρ f = f := by rfl

/-- Denotation of `SpineTyping.cons`. -/
@[simp] theorem denoteSpine_cons {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {τ₁ τ₂ τ : Ty} {a : Value} {sp : List Value} (ha : TypingValue nsig Δ a τ₁)
    (hsp : SpineTyping nsig Δ τ₂ sp τ) (ρ : EnvVal Δ) (f : (Ty.fn τ₁ τ₂).Denote) :
    denoteSpine nets (.cons ha hsp) ρ f =
      denoteSpine nets hsp ρ (f (denoteValue nets ha ρ)) := by rfl

/-- Denotation of `EnvTyping.nil`. -/
@[simp] theorem denoteEnv_nil {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    (ρ : EnvVal Δ) :
    denoteEnv nets (EnvTyping.nil (nsig := nsig) (Δ := Δ)) ρ = EnvVal.empty := by rfl

/-- Denotation of `EnvTyping.snoc`. -/
@[simp] theorem denoteEnv_snoc {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ Γ : TyCtx}
    {env : Env} {v : Value} {τ : Ty} (henv : EnvTyping nsig Δ env Γ)
    (hv : TypingValue nsig Δ v τ) (ρ : EnvVal Δ) :
    denoteEnv nets (.snoc henv hv) ρ =
      (denoteEnv nets henv ρ).snoc (denoteValue nets hv ρ) := by rfl

/-- Denotation of `Value.var` with an arbitrary spine. -/
@[simp] theorem denoteValue_var {nsig : NetworkSig} (nets : NetworkInterp nsig) {Δ : TyCtx}
    {l : Level} {τ₀ τ : Ty} {sp : List Value} (hget : Δ[l]? = some τ₀)
    (hsp : SpineTyping nsig Δ τ₀ sp τ) (ρ : EnvVal Δ) :
    denoteValue nets (.var hget hsp) ρ = denoteSpine nets hsp ρ (ρ.get hget) := by rfl

/-- If `ctx.lookupVectorVars v = some elems`, then `(v, elems) ∈ ctx.vectorVars`. -/
theorem Ctx.lookupVectorVars_mem {ctx : Ctx} {v : VectorVar} {elems : List RealVar}
    (h : ctx.lookupVectorVars v = some elems) : (v, elems) ∈ ctx.vectorVars := by
  simp only [Ctx.lookupVectorVars, Option.map_eq_some_iff] at h
  rcases h with ⟨p, hfind, hp2⟩
  have hmem : p ∈ ctx.vectorVars := List.mem_of_find?_eq_some hfind
  have hp1 : p.1 = v := beq_iff_eq.1
    (List.find?_some (p := fun q : VectorVar × List RealVar => q.1 == v) hfind)
  cases p
  dsimp only at hp1 hp2
  subst hp1; subst hp2
  exact hmem

/-- Looking up level `l` via `List.getElem?_eq_getElem hl` equals `ρ l hl`. -/
@[simp] theorem EnvVal.get_eq_apply {Γ : TyCtx} (ρ : EnvVal Γ) {l : ℕ} (hl : l < Γ.length) :
    ρ.get (List.getElem?_eq_getElem hl) = ρ l hl := by
  simp [EnvVal.get]

/-- `Ctx.empty` has empty `boundVars`. -/
@[simp] theorem Ctx.empty_boundVars : Ctx.empty.boundVars = [] := by rfl

/-- `Ctx.empty` has empty `vectorVars`. -/
@[simp] theorem Ctx.empty_vectorVars : Ctx.empty.vectorVars = [] := by rfl

/-- `Ctx.empty` has empty `networkApps`. -/
@[simp] theorem Ctx.empty_networkApps : Ctx.empty.networkApps = [] := by rfl

/-- `addRealVar` preserves `vectorVars`. -/
@[simp] theorem Ctx.addRealVar_vectorVars (ctx : Ctx) :
    (ctx.addRealVar).2.vectorVars = ctx.vectorVars := by rfl

/-- `addRealVar` preserves `networkApps`. -/
@[simp] theorem Ctx.addRealVar_networkApps (ctx : Ctx) :
    (ctx.addRealVar).2.networkApps = ctx.networkApps := by rfl

/-- `addVectorVar` prepends `(base, elems)` to `vectorVars`. -/
@[simp] theorem Ctx.addVectorVar_vectorVars (ctx : Ctx) (n : ℕ) :
    (ctx.addVectorVar n).2.vectorVars =
      (ctx.boundVars.length, (List.range n).map (fun k => ctx.boundVars.length + 1 + k)) ::
        ctx.vectorVars := by rfl

/-- `addVectorVar` returns `ctx.boundVars.length` and appends `[.vec .real n]` plus `n` reals. -/
theorem Ctx.addVectorVar_boundVars (ctx : Ctx) (n : ℕ) :
    (ctx.addVectorVar n).1 = ctx.boundVars.length ∧
    (ctx.addVectorVar n).2.boundVars =
      ctx.boundVars ++ ([Ty.vec Ty.real n] ++ List.replicate n Ty.real) := by exact ⟨rfl, rfl⟩

/-- `addVectorVar` preserves `networkApps`. -/
@[simp] theorem Ctx.addVectorVar_networkApps (ctx : Ctx) (n : ℕ) :
    (ctx.addVectorVar n).2.networkApps = ctx.networkApps := by rfl

/-- `addRealVar` returns level `ctx.boundVars.length` and appends `[.real]`. -/
theorem Ctx.addRealVar_boundVars (ctx : Ctx) :
    (ctx.addRealVar).1 = ctx.boundVars.length ∧
    (ctx.addRealVar).2.boundVars = ctx.boundVars ++ [.real] := by exact ⟨rfl, rfl⟩

end Papers.arxiv_2402_01353
