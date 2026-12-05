module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "A Qualitative Analysis of
   Kernel Extension for Higher Order Proof Checking", arXiv:2412.20973,
   https://arxiv.org/abs/2412.20973. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20973.Kernels
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Standard HOL Semantics, Soundness, Consistency, and Table 1 Counterexample

Standard set-theoretic semantics for polymorphic Higher-Order Logic, proving soundness and
consistency of both the HOL Light and HOLALA kernels ("without the loss of reliability",
`main.tex:1291`), together with a formal semantic counterexample to the literal parenthesization
of HOLALA's `∧` formula in Table 1 (`main.tex:1247`).

## Main definitions

- `StandardModel`, `denoteTyOp`, `denoteType`, `BEnv`, `FEnv`, `evalConst`, `evalTerm`,
  `evalBool`, `Valid`: standard set-theoretic HOL interpretation.

## Main results

- `holalaAndDefLiteral_eq_imp` and `holalaAndDefLiteral_ne_and`: the literal Table 1 formula
  `λ p q. ∀ x. (p → ((q → x) → x))` (`main.tex:1247`) equals implication `p → q` rather than
  conjunction `p ∧ q` (disagreeing at `(⊥, ⊥)`).
- `holLight_sound`, `holala_sound`: both kernels are sound with respect to every `StandardModel`.
- `holLight_consistent`, `holala_consistent`: neither kernel derives `∅ ⊢ ⊥`.
-/

public section

namespace Papers.arxiv_2412_20973

/-- A standard set-theoretic model of polymorphic Higher-Order Logic, interpreting `bool` as
`Bool`, function types `A → B` as full Lean function spaces, and arbitrary user type operators
and constants into nonempty types. -/
structure StandardModel : Type 1 where
  /-- Interpretation of user type operators `p(T₁, ..., Tₙ)`. -/
  tyOpInterp : String → List Type → Type
  /-- Standard HOL nonemptiness requirement on all type carriers. -/
  tyOpNonempty : ∀ (op : String) (args : List Type), Nonempty (tyOpInterp op args)
  /-- Parametric interpretation of user constants at any nonempty semantic type. -/
  userConst : String → ∀ (T : Type), Nonempty T → T

/-- The canonical standard HOL model interpreting all user type operators as `Nat` (nonempty,
infinite) and user constants via `Classical.choice`. -/
noncomputable def StandardModel.canonical : StandardModel where
  tyOpInterp _ _ := Nat
  tyOpNonempty _ _ := ⟨0⟩
  userConst _ _ h := Classical.choice h

/-- Interpretation of a type operator applied to already-denoted argument types. -/
def denoteTyOp (M : StandardModel) : String → List Type → Type
  | "bool", [] => Bool
  | "fun", [T₁, T₂] => T₁ → T₂
  | name, args => M.tyOpInterp name args

/-- Semantic denotation of a `HolType` under a type-variable assignment `τ`. -/
def denoteType (M : StandardModel) (τ : Nat → Type) : HolType → Type
  | .tvar α => τ α
  | .tyOp name args => denoteTyOp M name (args.attach.map fun ⟨a, _⟩ ↦ denoteType M τ a)

@[simp]
theorem denoteType_tvar (M : StandardModel) (τ : Nat → Type) (α : Nat) :
    denoteType M τ (.tvar α) = τ α := by rw [denoteType]

theorem denoteType_tyOp (M : StandardModel) (τ : Nat → Type) (name : String)
    (args : List HolType) :
    denoteType M τ (.tyOp name args) = denoteTyOp M name (args.map (denoteType M τ)) := by
  rw [denoteType]
  congr 1
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    congr 1

@[simp]
theorem denoteType_bool (M : StandardModel) (τ : Nat → Type) :
    denoteType M τ .bool = Bool := by
  rw [denoteType_tyOp]; rfl

@[simp]
theorem denoteType_arr (M : StandardModel) (τ : Nat → Type) (A B : HolType) :
    denoteType M τ (A.arr B) = (denoteType M τ A → denoteType M τ B) := by
  rw [denoteType_tyOp]; rfl

/-- Every HOL type denotes a nonempty Lean type when type variables are assigned nonempty types. -/
theorem denoteType_nonempty (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) : ∀ A : HolType, Nonempty (denoteType M τ A)
  | .tvar α => by rw [denoteType_tvar]; exact hτ α
  | .tyOp name args => by
    rw [denoteType_tyOp]
    match name, args with
    | "bool", [] => exact ⟨true⟩
    | "fun", [A, B] =>
      obtain ⟨b⟩ := denoteType_nonempty M τ hτ B
      exact ⟨fun _ ↦ b⟩
    | name, args =>
      unfold denoteTyOp
      split
      · exact ⟨true⟩
      · rename_i T₁ T₂ hlist
        cases args with
        | nil => simp at hlist
        | cons a as =>
          cases as with
          | nil => simp at hlist
          | cons b bs =>
            cases bs with
            | nil =>
              simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hlist
              obtain ⟨vb⟩ := denoteType_nonempty M τ hτ b
              exact ⟨fun _ ↦ hlist.2 ▸ vb⟩
            | cons _ _ => simp at hlist
      · exact M.tyOpNonempty _ _

/-- Type instantiation commutes with semantic denotation. -/
theorem denoteType_inst (M : StandardModel) (τ : Nat → Type) (θ : Nat → HolType) :
    ∀ A : HolType,
      denoteType M τ (HolType.inst θ A) =
        denoteType M (fun α ↦ denoteType M τ (θ α)) A
  | .tvar α => by simp
  | .tyOp name args => by
    rw [HolType.inst_tyOp, denoteType_tyOp, denoteType_tyOp, List.map_map]
    congr 1
    exact denoteType_inst_list M τ θ args
where
  denoteType_inst_list (M : StandardModel) (τ : Nat → Type) (θ : Nat → HolType) :
      ∀ args : List HolType,
        args.map (denoteType M τ ∘ HolType.inst θ) =
          args.map (denoteType M (fun α ↦ denoteType M τ (θ α)))
    | [] => rfl
    | a :: as => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨denoteType_inst M τ θ a, denoteType_inst_list M τ θ as⟩

/-! ### Clean Cast Wrappers for Function and Boolean Denotations -/

private def toArr {M : StandardModel} {τ : Nat → Type} {A B : HolType}
    (x : denoteType M τ (A.arr B)) : denoteType M τ A → denoteType M τ B :=
  cast (denoteType_arr M τ A B) x

private def ofArr {M : StandardModel} {τ : Nat → Type} {A B : HolType}
    (f : denoteType M τ A → denoteType M τ B) : denoteType M τ (A.arr B) :=
  cast (denoteType_arr M τ A B).symm f

private def toBool {M : StandardModel} {τ : Nat → Type}
    (x : denoteType M τ .bool) : Bool :=
  cast (denoteType_bool M τ) x

private def ofBool {M : StandardModel} {τ : Nat → Type}
    (b : Bool) : denoteType M τ .bool :=
  cast (denoteType_bool M τ).symm b

@[simp] private theorem toArr_ofArr {M : StandardModel} {τ : Nat → Type} {A B : HolType}
    (f : denoteType M τ A → denoteType M τ B) : toArr (ofArr f) = f := by
  simp [toArr, ofArr]

@[simp] private theorem ofArr_toArr {M : StandardModel} {τ : Nat → Type} {A B : HolType}
    (x : denoteType M τ (A.arr B)) : ofArr (toArr x) = x := by
  simp [toArr, ofArr]

@[simp] private theorem toBool_ofBool {M : StandardModel} {τ : Nat → Type} (b : Bool) :
    toBool (ofBool (M := M) (τ := τ) b) = b := by
  simp [toBool, ofBool]

@[simp] private theorem ofBool_toBool {M : StandardModel} {τ : Nat → Type}
    (x : denoteType M τ .bool) : ofBool (toBool x) = x := by
  simp [toBool, ofBool]

private theorem eq_of_toArr_eq {M : StandardModel} {τ : Nat → Type} {A B : HolType}
    {x y : denoteType M τ (A.arr B)} (h : toArr x = toArr y) : x = y := by
  rw [← ofArr_toArr x, ← ofArr_toArr y, h]

private theorem eq_of_toBool_eq {M : StandardModel} {τ : Nat → Type}
    {x y : denoteType M τ .bool} (h : toBool x = toBool y) : x = y := by
  rw [← ofBool_toBool x, ← ofBool_toBool y, h]

private theorem ofBool_heq {M : StandardModel} {τ₁ τ₂ : Nat → Type} (b : Bool) :
    ofBool (M := M) (τ := τ₁) b ≍ ofBool (M := M) (τ := τ₂) b :=
  (cast_heq (denoteType_bool M τ₁).symm b).trans (cast_heq (denoteType_bool M τ₂).symm b).symm

private theorem toBool_eq_of_heq {M : StandardModel} {τ₁ τ₂ : Nat → Type}
    {x : denoteType M τ₁ .bool} {y : denoteType M τ₂ .bool} (h : x ≍ y) :
    toBool x = toBool y :=
  eq_of_heq ((cast_heq (denoteType_bool M τ₁) x).trans
    (h.trans (cast_heq (denoteType_bool M τ₂) y).symm))

private theorem fun_heq_of_pointwise {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂}
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) : f₁ ≍ f₂ := by
  subst hα; subst hβ
  exact heq_of_eq (funext fun x ↦ eq_of_heq (hf x x HEq.rfl))

private theorem app_heq_of_heq {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {x₁ : α₁} {x₂ : α₂}
    (hf : f₁ ≍ f₂) (hx : x₁ ≍ x₂) : f₁ x₁ ≍ f₂ x₂ := by
  subst hα; subst hβ; subst hf; subst hx; rfl

private theorem ofArr_heq {M : StandardModel} {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteType M τ₁ A₁ = denoteType M τ₂ A₂)
    (hB : denoteType M τ₁ B₁ = denoteType M τ₂ B₂)
    {f₁ : denoteType M τ₁ A₁ → denoteType M τ₁ B₁}
    {f₂ : denoteType M τ₂ A₂ → denoteType M τ₂ B₂}
    (hf : ∀ (x₁ : denoteType M τ₁ A₁) (x₂ : denoteType M τ₂ A₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) :
    ofArr f₁ ≍ ofArr f₂ :=
  (cast_heq _ f₁).trans ((fun_heq_of_pointwise hA hB hf).trans (cast_heq _ f₂).symm)

private theorem toArr_app_heq {M : StandardModel} {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteType M τ₁ A₁ = denoteType M τ₂ A₂)
    (hB : denoteType M τ₁ B₁ = denoteType M τ₂ B₂)
    {f₁ : denoteType M τ₁ (A₁.arr B₁)} {f₂ : denoteType M τ₂ (A₂.arr B₂)}
    {x₁ : denoteType M τ₁ A₁} {x₂ : denoteType M τ₂ A₂}
    (hf : f₁ ≍ f₂) (hx : x₁ ≍ x₂) :
    toArr f₁ x₁ ≍ toArr f₂ x₂ :=
  app_heq_of_heq hA hB ((cast_heq _ f₁).trans (hf.trans (cast_heq _ f₂).symm)) hx

/-! ### Environments and Evaluation -/

/-- Bound-variable semantic environment matching a binder-type list `B`. -/
inductive BEnv (M : StandardModel) (τ : Nat → Type) : List HolType → Type 1 where
  /-- Empty bound-variable environment. -/
  | nil : BEnv M τ []
  /-- Push a semantic value of type `denoteType M τ A`. -/
  | cons {A : HolType} {B : List HolType} :
      denoteType M τ A → BEnv M τ B → BEnv M τ (A :: B)

/-- Lookup in a bound-variable semantic environment. -/
def BEnv.get {M : StandardModel} {τ : Nat → Type} :
    ∀ {B : List HolType} {k : Nat} {A : HolType},
      BEnv M τ B → B[k]? = some A → denoteType M τ A
  | [], _, _, .nil, h => by simp at h
  | _ :: _, 0, _, .cons v _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ v
  | _ :: _, k + 1, _, .cons _ β, h => β.get (by simpa using h)

private def BEnv.append {M : StandardModel} {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType}, BEnv M τ B₁ → BEnv M τ B₂ → BEnv M τ (B₁ ++ B₂)
  | [], _, .nil, β₂ => β₂
  | _ :: _, _, .cons v β₁, β₂ => .cons v (β₁.append β₂)

private theorem BEnv.get_append_left {M : StandardModel} {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType} (β₁ : BEnv M τ B₁) (β₂ : BEnv M τ B₂) {k : Nat} {T : HolType}
      (hk : B₁[k]? = some T) (hk' : (B₁ ++ B₂)[k]? = some T),
      (β₁.append β₂).get hk' = β₁.get hk
  | [], _, .nil, _, _, _, hk, _ => by simp at hk
  | _ :: _, _, .cons _ _, _, 0, _, _, _ => rfl
  | _ :: _, _, .cons _ β₁, β₂, k + 1, _, hk, hk' =>
    BEnv.get_append_left β₁ β₂ (by simpa using hk) (by simpa using hk')

private theorem BEnv.get_append_last {M : StandardModel} {τ : Nat → Type}
    {A : HolType} (v : denoteType M τ A) :
    ∀ {B : List HolType} (β : BEnv M τ B) (hk : (B ++ [A])[B.length]? = some A),
      (β.append (.cons v .nil)).get hk = v
  | [], .nil, _ => rfl
  | _ :: _, .cons _ β, hk =>
    BEnv.get_append_last v β (by
      simp only [List.length_cons, List.cons_append, List.getElem?_cons_succ] at hk
      exact hk)

/-- Free-variable semantic valuation. -/
public abbrev FEnv (M : StandardModel) (τ : Nat → Type) : Type :=
  (x : Nat) → (A : HolType) → denoteType M τ A

/-- Update a free-variable valuation at `(x, A)` with value `v`. -/
def fenvUpdate {M : StandardModel} {τ : Nat → Type} (ρ : FEnv M τ)
    (x : Nat) (A : HolType) (v : denoteType M τ A) : FEnv M τ :=
  fun y B ↦
    if y = x then
      if hB : B = A then hB ▸ v else ρ y B
    else ρ y B

@[simp]
theorem fenvUpdate_self {M : StandardModel} {τ : Nat → Type} (ρ : FEnv M τ)
    (x : Nat) (A : HolType) (v : denoteType M τ A) :
    fenvUpdate ρ x A v x A = v := by simp [fenvUpdate]

theorem fenvUpdate_of_ne {M : StandardModel} {τ : Nat → Type} (ρ : FEnv M τ)
    {x y : Nat} {A B : HolType} (v : denoteType M τ A) (h : ¬ (y = x ∧ B = A)) :
    fenvUpdate ρ x A v y B = ρ y B := by
  simp only [fenvUpdate]
  split_ifs with hy hB
  · exact absurd ⟨hy, hB⟩ h
  · rfl
  · rfl

/-- Semantic interpretation of HOL constants in a `StandardModel`. -/
noncomputable def evalConst (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (c : HolConst) (A : HolType) : denoteType M τ A := by
  classical
  exact match c, A with
  | .logic .eq, .tyOp "fun" [T, .tyOp "fun" [T', .tyOp "bool" []]] =>
    ofArr fun x ↦ ofArr fun y ↦ ofBool (if h : T = T' then decide (h ▸ x = y) else false)
  | .logic .imp, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr fun p ↦ ofArr fun q ↦ ofBool ((!toBool p) || toBool q)
  | .logic .forall_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofArr fun P ↦ ofBool (decide (∀ x : denoteType M τ T, toBool (toArr P x) = true))
  | .logic .exists_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofArr fun P ↦ ofBool (decide (∃ x : denoteType M τ T, toBool (toArr P x) = true))
  | .logic .top, .tyOp "bool" [] => ofBool true
  | .logic .bot, .tyOp "bool" [] => ofBool false
  | .logic .and, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr fun p ↦ ofArr fun q ↦ ofBool (toBool p && toBool q)
  | .logic .or, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofArr fun p ↦ ofArr fun q ↦ ofBool (toBool p || toBool q)
  | .logic .not, .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []] =>
    ofArr fun p ↦ ofBool (!(toBool p))
  | .user name, A =>
    M.userConst name (denoteType M τ A) (denoteType_nonempty M τ hτ A)
  | _, A => Classical.choice (denoteType_nonempty M τ hτ A)

/-- Semantic evaluation of a HOL term at requested type `A`. -/
noncomputable def evalTerm (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) :
    ∀ {B : List HolType}, BEnv M τ B → HolTerm → (A : HolType) → denoteType M τ A
  | B, β, .bvar k, A =>
    if hk : B[k]? = some A then β.get hk
    else Classical.choice (denoteType_nonempty M τ hτ A)
  | _, _, .fvar x T, A =>
    if hT : T = A then hT ▸ ρ x T
    else Classical.choice (denoteType_nonempty M τ hτ A)
  | _, _, .const c T, A =>
    if hT : T = A then hT ▸ evalConst M τ hτ c T
    else Classical.choice (denoteType_nonempty M τ hτ A)
  | _, β, .abs D body, A =>
    match A with
    | .tyOp "fun" [D', C] =>
      if hD : D' = D then
        ofArr fun v ↦ evalTerm M τ hτ ρ (.cons (hD ▸ v) β) body C
      else Classical.choice (denoteType_nonempty M τ hτ _)
    | A => Classical.choice (denoteType_nonempty M τ hτ A)
  | B, β, .app fn arg, A =>
    match termType B arg with
    | some D => toArr (evalTerm M τ hτ ρ β fn (D.arr A)) (evalTerm M τ hτ ρ β arg D)
    | none => Classical.choice (denoteType_nonempty M τ hτ A)

/-- Semantic boolean truth value of a closed HOL formula `p : bool`. -/
noncomputable def evalBool (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) (p : HolTerm) : Bool :=
  toBool (evalTerm M τ hτ ρ .nil p .bool)

/-- Semantic validity of a HOL sequent `Γ ⊢ p` across all standard models and valuations. -/
@[expose] def Valid (Γ : Finset HolTerm) (p : HolTerm) : Prop :=
  ∀ (M : StandardModel) (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ),
    (∀ H ∈ Γ, evalBool M τ hτ ρ H = true) → evalBool M τ hτ ρ p = true

private theorem evalTerm_fvar_self (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    (x : Nat) (A : HolType) : evalTerm M τ hτ ρ β (.fvar x A) A = ρ x A := by simp [evalTerm]

private theorem evalTerm_bvar_self (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {k : Nat} {A : HolType} (hk : B[k]? = some A) :
    evalTerm M τ hτ ρ β (.bvar k) A = β.get hk := by simp [evalTerm, hk]

private theorem evalTerm_const_self (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    (c : HolConst) (A : HolType) :
    evalTerm M τ hτ ρ β (.const c A) A = evalConst M τ hτ c A := by simp [evalTerm]

private theorem evalTerm_abs_self (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    (D C : HolType) (body : HolTerm) :
    toArr (evalTerm M τ hτ ρ β (.abs D body) (D.arr C)) =
      fun v ↦ evalTerm M τ hτ ρ (.cons v β) body C := by simp [evalTerm]

private theorem evalTerm_app_self {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {fn arg : HolTerm} {D C : HolType} (harg : HolTerm.HasType sig B arg D) :
    evalTerm M τ hτ ρ β (.app fn arg) C =
      toArr (evalTerm M τ hτ ρ β fn (D.arr C)) (evalTerm M τ hτ ρ β arg D) := by
  simp [evalTerm, termType_eq_some harg]

private theorem evalTerm_eqApp {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {A : HolType} {s t : HolTerm}
    (hs : HolTerm.HasType sig B s A) (ht : HolTerm.HasType sig B t A) :
    toBool (evalTerm M τ hτ ρ β (HolTerm.eqApp A s t) .bool) = true ↔
      evalTerm M τ hτ ρ β s A = evalTerm M τ hτ ρ β t A := by
  classical
  rw [evalTerm_app_self M τ hτ ρ β ht, evalTerm_app_self M τ hτ ρ β hs, evalTerm_const_self]
  simp [evalConst]

private theorem evalBool_eqApp {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {A : HolType} {s t : HolTerm}
    (hs : HolTerm.WellTyped sig s A) (ht : HolTerm.WellTyped sig t A) :
    evalBool M τ hτ ρ (HolTerm.eqApp A s t) = true ↔
      evalTerm M τ hτ ρ .nil s A = evalTerm M τ hτ ρ .nil t A :=
  evalTerm_eqApp M τ hτ ρ .nil hs ht

private theorem evalTerm_impApp {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {p q : HolTerm}
    (hp : HolTerm.HasType sig B p .bool) (hq : HolTerm.HasType sig B q .bool) :
    toBool (evalTerm M τ hτ ρ β (HolTerm.impApp p q) .bool) = true ↔
      (toBool (evalTerm M τ hτ ρ β p .bool) = true →
       toBool (evalTerm M τ hτ ρ β q .bool) = true) := by
  rw [evalTerm_app_self M τ hτ ρ β hq, evalTerm_app_self M τ hτ ρ β hp, evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool]
  cases toBool (evalTerm M τ hτ ρ β p .bool) <;>
    cases toBool (evalTerm M τ hτ ρ β q .bool) <;> decide

private theorem evalBool_impApp {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool) :
    evalBool M τ hτ ρ (HolTerm.impApp p q) = true ↔
      (evalBool M τ hτ ρ p = true → evalBool M τ hτ ρ q = true) :=
  evalTerm_impApp M τ hτ ρ .nil hp hq

private theorem evalTerm_andApp {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {p q : HolTerm}
    (hp : HolTerm.HasType sig B p .bool) (hq : HolTerm.HasType sig B q .bool) :
    toBool (evalTerm M τ hτ ρ β (HolTerm.andApp p q) .bool) = true ↔
      (toBool (evalTerm M τ hτ ρ β p .bool) = true ∧
       toBool (evalTerm M τ hτ ρ β q .bool) = true) := by
  rw [evalTerm_app_self M τ hτ ρ β hq, evalTerm_app_self M τ hτ ρ β hp, evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool]
  cases toBool (evalTerm M τ hτ ρ β p .bool) <;>
    cases toBool (evalTerm M τ hτ ρ β q .bool) <;> decide

private theorem evalTerm_forallAbs {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {A : HolType} {body : HolTerm} (hbody : HolTerm.HasType sig (A :: B) body .bool) :
    toBool (evalTerm M τ hτ ρ β (HolTerm.forallAbs A body) .bool) = true ↔
      ∀ v : denoteType M τ A, toBool (evalTerm M τ hτ ρ (.cons v β) body .bool) = true := by
  classical
  rw [evalTerm_app_self M τ hτ ρ β (.abs hbody), evalTerm_const_self]
  simp [evalConst, evalTerm_abs_self]

private theorem evalTerm_topConst (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B) :
    toBool (evalTerm M τ hτ ρ β HolTerm.topConst .bool) = true := by
  rw [evalTerm_const_self]; simp [evalConst]

private theorem evalTerm_botConst (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B) :
    toBool (evalTerm M τ hτ ρ β HolTerm.botConst .bool) = false := by
  rw [evalTerm_const_self]; simp [evalConst]

/-! ### Semantic Substitution and Type-Instantiation Lemmas -/

private theorem evalTerm_congr_fenv {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) {ρ₁ ρ₂ : FEnv M τ} {B : List HolType} (β : BEnv M τ B)
    {t : HolTerm} {A : HolType} (ht : HolTerm.HasType sig B t A)
    (hcongr : ∀ v ∈ t.fv, ρ₁ v.1 v.2 = ρ₂ v.1 v.2) :
    evalTerm M τ hτ ρ₁ β t A = evalTerm M τ hτ ρ₂ β t A := by
  induction ht with
  | bvar hk => simp [evalTerm, hk]
  | @fvar B x T => simp only [evalTerm_fvar_self]; exact hcongr (x, T) (by simp)
  | const => simp [evalTerm]
  | @abs B D C body _ ih =>
    apply eq_of_toArr_eq; rw [evalTerm_abs_self, evalTerm_abs_self]
    funext v; exact ih (.cons v β) (fun w hw ↦ hcongr w (by simpa using hw))
  | @app B fn arg D C _ harg ihfn iharg =>
    rw [evalTerm_app_self M τ hτ ρ₁ β harg, evalTerm_app_self M τ hτ ρ₂ β harg,
      ihfn β (fun w hw ↦ hcongr w (by simp [hw])),
      iharg β (fun w hw ↦ hcongr w (by simp [hw]))]

private theorem evalTerm_weaken_append {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B₁ B₂ : List HolType}
    (β₁ : BEnv M τ B₁) (β₂ : BEnv M τ B₂) {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig B₁ t C) :
    evalTerm M τ hτ ρ (β₁.append β₂) t C = evalTerm M τ hτ ρ β₁ t C := by
  induction ht with
  | @bvar B k T hk =>
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ B₂)[k]? = some T := by rw [List.getElem?_append_left hlt, hk]
    rw [evalTerm_bvar_self M τ hτ ρ (β₁.append β₂) hk',
      evalTerm_bvar_self M τ hτ ρ β₁ hk, BEnv.get_append_left β₁ β₂ hk hk']
  | fvar => simp [evalTerm]
  | const => simp [evalTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toArr_eq; rw [evalTerm_abs_self, evalTerm_abs_self]
    funext w; exact ih (.cons w β₁)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [evalTerm_app_self M τ hτ ρ (β₁.append β₂) harg.weaken_append,
      evalTerm_app_self M τ hτ ρ β₁ harg, ihfn β₁, iharg β₁]

private theorem evalTerm_weaken_nil {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {B : List HolType} (β : BEnv M τ B)
    {t : HolTerm} {C : HolType} (ht : HolTerm.WellTyped sig t C) :
    evalTerm M τ hτ ρ β t C = evalTerm M τ hτ ρ .nil t C :=
  evalTerm_weaken_append M τ hτ ρ .nil β ht

private theorem evalTerm_closeTerm_aux {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {x : Nat} {A : HolType}
    (v : denoteType M τ A) {B : List HolType} (β : BEnv M τ B) {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig B t C) :
    evalTerm M τ hτ ρ (β.append (.cons v .nil)) (HolTerm.closeTerm B.length x A t) C =
      evalTerm M τ hτ (fenvUpdate ρ x A v) β t C := by
  induction ht with
  | @bvar B k T hk =>
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ [A])[k]? = some T := by rw [List.getElem?_append_left hlt, hk]
    rw [HolTerm.closeTerm_bvar, evalTerm_bvar_self M τ hτ ρ (β.append (.cons v .nil)) hk',
      evalTerm_bvar_self M τ hτ (fenvUpdate ρ x A v) β hk,
      BEnv.get_append_left β (.cons v .nil) hk hk']
  | @fvar B y T =>
    simp only [HolTerm.closeTerm_fvar]
    by_cases h : y = x ∧ T = A
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalTerm_fvar_self, fenvUpdate_self]
      have hk : (B ++ [T])[B.length]? = some T := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [evalTerm_bvar_self M τ hτ ρ (β.append (.cons v .nil)) hk, BEnv.get_append_last v β hk]
    · have hf : (y == x && T == A) = false := by
        cases h₁ : (y == x) <;> cases h₂ : (T == A) <;> simp_all
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, evalTerm_fvar_self, fenvUpdate_of_ne ρ v h]
  | const => simp [evalTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toArr_eq; rw [HolTerm.closeTerm_abs, evalTerm_abs_self, evalTerm_abs_self]
    funext w; exact ih (.cons w β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.closeTerm_app,
      evalTerm_app_self M τ hτ ρ (β.append (.cons v .nil)) harg.closeTerm_aux,
      evalTerm_app_self M τ hτ (fenvUpdate ρ x A v) β harg, ihfn β, iharg β]

private theorem evalTerm_close0 {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {x : Nat} {A C : HolType}
    (v : denoteType M τ A) {t : HolTerm} (ht : HolTerm.WellTyped sig t C) :
    evalTerm M τ hτ ρ (.cons v .nil) (HolTerm.close0 x A t) C =
      evalTerm M τ hτ (fenvUpdate ρ x A v) .nil t C :=
  evalTerm_closeTerm_aux (B := []) M τ hτ ρ v .nil ht

private theorem evalTerm_openTerm_aux {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {A : HolType} {u : HolTerm}
    (hu : HolTerm.WellTyped sig u A) {ctx : List HolType} {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig ctx t C) :
    ∀ {B : List HolType} (β : BEnv M τ B), ctx = B ++ [A] →
      evalTerm M τ hτ ρ β (HolTerm.openTerm B.length u t) C =
        evalTerm M τ hτ ρ (β.append (.cons (evalTerm M τ hτ ρ .nil u A) .nil)) t C := by
  induction ht with
  | @bvar ctx k T hk =>
    intro B β hctx; subst hctx
    simp only [HolTerm.openTerm_bvar]
    by_cases hkeq : k = B.length
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte]
      have hTA : T = A := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hk
        exact (Option.some.inj hk).symm
      subst hTA
      rw [evalTerm_bvar_self M τ hτ ρ _ hk, BEnv.get_append_last _ β hk]
      exact evalTerm_weaken_nil M τ hτ ρ β hu
    · have hlt : k < (B ++ [A]).length := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_append, List.length_singleton] at hlt
      have hklt : k < B.length := by omega
      have hbeq : (k == B.length) = false := beq_false_of_ne hkeq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkB : B[k]? = some T := by rwa [List.getElem?_append_left hklt] at hk
      rw [evalTerm_bvar_self M τ hτ ρ β hkB,
        evalTerm_bvar_self M τ hτ ρ _ hk,
        BEnv.get_append_left β (.cons _ .nil) hkB hk]
  | fvar => intro B β _; simp [evalTerm]
  | const => intro B β _; simp [evalTerm]
  | @abs ctx D E body _ ih =>
    intro B β hctx; subst hctx
    apply eq_of_toArr_eq; rw [HolTerm.openTerm_abs, evalTerm_abs_self, evalTerm_abs_self]
    funext w; exact ih (.cons w β) rfl
  | @app ctx fn arg D E _ harg ihfn iharg =>
    intro B β hctx; subst hctx
    rw [HolTerm.openTerm_app, evalTerm_app_self M τ hτ ρ β (harg.openTerm_aux hu),
      evalTerm_app_self M τ hτ ρ _ harg, ihfn β rfl, iharg β rfl]

private theorem evalTerm_open0 {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {A C : HolType} {u body : HolTerm}
    (hu : HolTerm.WellTyped sig u A) (hbody : HolTerm.HasType sig [A] body C) :
    evalTerm M τ hτ ρ .nil (HolTerm.open0 u body) C =
      evalTerm M τ hτ ρ (.cons (evalTerm M τ hτ ρ .nil u A) .nil) body C :=
  evalTerm_openTerm_aux M τ hτ ρ hu hbody .nil rfl

private theorem evalTerm_subst {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) {σ : Nat → HolType → HolTerm}
    (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A) {B : List HolType} (β : BEnv M τ B)
    {t : HolTerm} {C : HolType} (ht : HolTerm.HasType sig B t C) :
    evalTerm M τ hτ ρ β (HolTerm.subst σ t) C =
      evalTerm M τ hτ (fun x A ↦ evalTerm M τ hτ ρ .nil (σ x A) A) β t C := by
  induction ht with
  | bvar hk => simp [evalTerm, hk]
  | @fvar B x A =>
    rw [HolTerm.subst_fvar, evalTerm_fvar_self]
    exact evalTerm_weaken_nil M τ hτ ρ β (hσ x A)
  | const => simp [evalTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toArr_eq; rw [HolTerm.subst_abs, evalTerm_abs_self, evalTerm_abs_self]
    funext w; exact ih (.cons w β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.subst_app, evalTerm_app_self M τ hτ ρ β (harg.substTerm hσ),
      evalTerm_app_self M τ hτ _ β harg, ihfn β, iharg β]

private def BEnv.mapInst {M : StandardModel} {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType},
      BEnv M τ (B.map (HolType.inst θ)) → BEnv M (fun α ↦ denoteType M τ (θ α)) B
  | [], .nil => .nil
  | A :: _, .cons v β => .cons (cast (denoteType_inst M τ θ A) v) (BEnv.mapInst θ β)

private theorem BEnv.get_mapInst_heq {M : StandardModel} {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType} (β : BEnv M τ (B.map (HolType.inst θ))) {k : Nat} {A : HolType}
      (hk : B[k]? = some A) (hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ A)),
      β.get hk' ≍ (BEnv.mapInst θ β).get hk
  | [], .nil, _, _, hk, _ => by simp at hk
  | A :: _, .cons v _, 0, A', hk, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    exact (cast_heq (denoteType_inst M τ θ A) v).symm
  | _ :: _, .cons _ β, k + 1, _, hk, hk' =>
    BEnv.get_mapInst_heq θ β (by simpa using hk) (by simpa using hk')

private theorem userConst_heq (M : StandardModel) (name : String) {T₁ T₂ : Type}
    (hT : T₁ = T₂) (h₁ : Nonempty T₁) (h₂ : Nonempty T₂) :
    M.userConst name T₁ h₁ ≍ M.userConst name T₂ h₂ := by
  subst hT; rfl

private theorem evalConst_inst_heq {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (θ : Nat → HolType) {c : HolConst} {A : HolType}
    (hc : sig.IsInstance c A) :
    evalConst M τ hτ c (HolType.inst θ A) ≍
      evalConst M (fun α ↦ denoteType M τ (θ α))
        (fun α ↦ denoteType_nonempty M τ hτ (θ α)) c A := by
  classical
  set τ' := fun α ↦ denoteType M τ (θ α)
  set hτ' := fun α ↦ denoteType_nonempty M τ hτ (θ α)
  have hBool : denoteType M τ .bool = denoteType M τ' .bool := by
    rw [denoteType_bool, denoteType_bool]
  have hBB : denoteType M τ (HolType.bool.arr .bool) =
      denoteType M τ' (HolType.bool.arr .bool) := by
    rw [denoteType_arr, denoteType_arr, denoteType_bool, denoteType_bool]
  have hTb : ∀ T : HolType,
      denoteType M τ ((HolType.inst θ T).arr .bool) = denoteType M τ' (T.arr .bool) := fun T ↦ by
    rw [denoteType_arr, denoteType_arr, denoteType_inst, denoteType_bool, denoteType_bool]
  cases c with
  | user name =>
    simp only [evalConst]
    exact userConst_heq M name (denoteType_inst M τ θ A) _ _
  | logic l =>
    cases l with
    | eq =>
      rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst, dite_true]
      refine ofArr_heq (denoteType_inst M τ θ T) (hTb T) fun x₁ x₂ hx ↦ ?_
      refine ofArr_heq (denoteType_inst M τ θ T) hBool fun y₁ y₂ hy ↦ ?_
      have heq : (x₁ = y₁) ↔ (x₂ = y₂) := by
        constructor
        · rintro rfl; exact eq_of_heq (hx.symm.trans hy)
        · rintro rfl; exact eq_of_heq (hx.trans hy.symm)
      simpa [decide_eq_decide.mpr heq] using
        ofBool_heq (M := M) (τ₁ := τ) (τ₂ := τ') (decide (x₂ = y₂))
    | imp =>
      rw [ConstSig.isInstance_imp_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool_eq_of_heq hp, toBool_eq_of_heq hq]
      exact ofBool_heq _
    | and =>
      rw [ConstSig.isInstance_and_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool_eq_of_heq hp, toBool_eq_of_heq hq]
      exact ofBool_heq _
    | or =>
      rw [ConstSig.isInstance_or_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toBool_eq_of_heq hp, toBool_eq_of_heq hq]
      exact ofBool_heq _
    | forall_ =>
      rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq (hTb T) hBool fun P₁ P₂ hP ↦ ?_
      have hiff :
          (∀ x₁ : denoteType M τ (HolType.inst θ T), toBool (toArr P₁ x₁) = true) ↔
          (∀ x₂ : denoteType M τ' T, toBool (toArr P₂ x₂) = true) := by
        constructor
        · intro h x₂
          let x₁ : denoteType M τ (HolType.inst θ T) := cast (denoteType_inst M τ θ T).symm x₂
          have hx : x₁ ≍ x₂ := cast_heq (denoteType_inst M τ θ T).symm x₂
          have happ := toArr_app_heq (denoteType_inst M τ θ T) hBool hP hx
          rw [← toBool_eq_of_heq happ]; exact h x₁
        · intro h x₁
          let x₂ : denoteType M τ' T := cast (denoteType_inst M τ θ T) x₁
          have hx : x₁ ≍ x₂ := (cast_heq (denoteType_inst M τ θ T) x₁).symm
          have happ := toArr_app_heq (denoteType_inst M τ θ T) hBool hP hx
          rw [toBool_eq_of_heq happ]; exact h x₂
      simpa [decide_eq_decide.mpr hiff] using
        ofBool_heq (M := M) (τ₁ := τ) (τ₂ := τ') (decide (∀ x₂, toBool (toArr P₂ x₂) = true))
    | exists_ =>
      rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq (hTb T) hBool fun P₁ P₂ hP ↦ ?_
      have hiff :
          (∃ x₁ : denoteType M τ (HolType.inst θ T), toBool (toArr P₁ x₁) = true) ↔
          (∃ x₂ : denoteType M τ' T, toBool (toArr P₂ x₂) = true) := by
        constructor
        · rintro ⟨x₁, hx₁⟩
          let x₂ : denoteType M τ' T := cast (denoteType_inst M τ θ T) x₁
          have hx : x₁ ≍ x₂ := (cast_heq (denoteType_inst M τ θ T) x₁).symm
          have happ := toArr_app_heq (denoteType_inst M τ θ T) hBool hP hx
          exact ⟨x₂, by rw [← toBool_eq_of_heq happ]; exact hx₁⟩
        · rintro ⟨x₂, hx₂⟩
          let x₁ : denoteType M τ (HolType.inst θ T) := cast (denoteType_inst M τ θ T).symm x₂
          have hx : x₁ ≍ x₂ := cast_heq (denoteType_inst M τ θ T).symm x₂
          have happ := toArr_app_heq (denoteType_inst M τ θ T) hBool hP hx
          exact ⟨x₁, by rw [toBool_eq_of_heq happ]; exact hx₂⟩
      simpa [decide_eq_decide.mpr hiff] using
        ofBool_heq (M := M) (τ₁ := τ) (τ₂ := τ') (decide (∃ x₂, toBool (toArr P₂ x₂) = true))
    | top =>
      rw [ConstSig.isInstance_top_iff.mp hc, HolType.inst_bool]
      simpa [evalConst] using ofBool_heq (M := M) (τ₁ := τ) (τ₂ := τ') true
    | bot =>
      rw [ConstSig.isInstance_bot_iff.mp hc, HolType.inst_bool]
      simpa [evalConst] using ofBool_heq (M := M) (τ₁ := τ) (τ₂ := τ') false
    | not =>
      rw [ConstSig.isInstance_not_iff.mp hc, HolType.inst_arr, HolType.inst_bool]
      simp only [evalConst]
      refine ofArr_heq hBool hBool fun p₁ p₂ hp ↦ ?_
      rw [toBool_eq_of_heq hp]
      exact ofBool_heq _

private theorem evalTerm_instTy_heq {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) (θ : Nat → HolType)
    {B : List HolType} (β : BEnv M τ (B.map (HolType.inst θ)))
    {t : HolTerm} {A : HolType} (ht : HolTerm.HasType sig B t A) :
    evalTerm M τ hτ ρ β (HolTerm.instTy θ t) (HolType.inst θ A) ≍
      evalTerm M (fun α ↦ denoteType M τ (θ α))
        (fun α ↦ denoteType_nonempty M τ hτ (θ α))
        (fun x T ↦ cast (denoteType_inst M τ θ T) (ρ x (HolType.inst θ T)))
        (BEnv.mapInst θ β) t A := by
  set τ' := fun α ↦ denoteType M τ (θ α)
  set hτ' := fun α ↦ denoteType_nonempty M τ hτ (θ α)
  set ρ' : FEnv M τ' := fun x T ↦ cast (denoteType_inst M τ θ T) (ρ x (HolType.inst θ T))
  induction ht with
  | @bvar B k T hk =>
    have hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ T) := by simp [hk]
    rw [HolTerm.instTy_bvar, evalTerm_bvar_self M τ hτ ρ β hk',
      evalTerm_bvar_self M τ' hτ' ρ' (BEnv.mapInst θ β) hk]
    exact BEnv.get_mapInst_heq θ β hk hk'
  | @fvar B x T =>
    rw [HolTerm.instTy_fvar, evalTerm_fvar_self, evalTerm_fvar_self]
    exact (cast_heq (denoteType_inst M τ θ T) (ρ x (HolType.inst θ T))).symm
  | const hc =>
    rw [HolTerm.instTy_const, evalTerm_const_self, evalTerm_const_self]
    exact evalConst_inst_heq M τ hτ θ hc
  | @abs B D E body _ ih =>
    rw [HolTerm.instTy_abs, HolType.inst_arr,
      ← ofArr_toArr (evalTerm M τ hτ ρ β _ _), evalTerm_abs_self,
      ← ofArr_toArr (evalTerm M τ' hτ' ρ' _ _ _), evalTerm_abs_self]
    apply ofArr_heq (denoteType_inst M τ θ D) (denoteType_inst M τ θ E)
    intro v₁ v₂ hv
    have hv' : cast (denoteType_inst M τ θ D) v₁ = v₂ :=
      eq_of_heq ((cast_heq (denoteType_inst M τ θ D) v₁).trans hv)
    simpa [BEnv.mapInst, hv'] using ih (.cons v₁ β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.instTy_app, evalTerm_app_self M τ hτ ρ β (harg.instTy θ),
      evalTerm_app_self M τ' hτ' ρ' (BEnv.mapInst θ β) harg]
    have hfn := ihfn β
    rw [HolType.inst_arr] at hfn
    exact toArr_app_heq (denoteType_inst M τ θ D) (denoteType_inst M τ θ E) hfn (iharg β)

private theorem evalBool_instTy {sig : ConstSig} (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) (θ : Nat → HolType) {p : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) :
    evalBool M τ hτ ρ (HolTerm.instTy θ p) =
      evalBool M (fun α ↦ denoteType M τ (θ α))
        (fun α ↦ denoteType_nonempty M τ hτ (θ α))
        (fun x T ↦ cast (denoteType_inst M τ θ T) (ρ x (HolType.inst θ T))) p := by
  have h := evalTerm_instTy_heq M τ hτ ρ θ .nil hp
  rw [HolType.inst_bool] at h
  exact toBool_eq_of_heq h

/-! ### Shared Soundness Steps for the Ten Primitive Rules -/

private theorem valid_trans {sig : ConstSig} {Γ Δ : Finset HolTerm} {A : HolType}
    {s t u : HolTerm} (hs : HolTerm.WellTyped sig s A) (ht : HolTerm.WellTyped sig t A)
    (hu : HolTerm.WellTyped sig u A)
    (h₁ : Valid Γ (HolTerm.eqApp A s t)) (h₂ : Valid Δ (HolTerm.eqApp A t u)) :
    Valid (Γ ∪ Δ) (HolTerm.eqApp A s u) := by
  intro M τ hτ ρ hΓ
  have e₁ := (evalBool_eqApp M τ hτ ρ hs ht).mp
    (h₁ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
  have e₂ := (evalBool_eqApp M τ hτ ρ ht hu).mp
    (h₂ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
  exact (evalBool_eqApp M τ hτ ρ hs hu).mpr (e₁.trans e₂)

private theorem valid_mkComb {sig : ConstSig} {Γ Δ : Finset HolTerm} {A B : HolType}
    {f g x y : HolTerm} (hf : HolTerm.WellTyped sig f (A.arr B))
    (hg : HolTerm.WellTyped sig g (A.arr B)) (hx : HolTerm.WellTyped sig x A)
    (hy : HolTerm.WellTyped sig y A)
    (h₁ : Valid Γ (HolTerm.eqApp (A.arr B) f g)) (h₂ : Valid Δ (HolTerm.eqApp A x y)) :
    Valid (Γ ∪ Δ) (HolTerm.eqApp B (.app f x) (.app g y)) := by
  intro M τ hτ ρ hΓ
  have e₁ := (evalBool_eqApp M τ hτ ρ hf hg).mp
    (h₁ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
  have e₂ := (evalBool_eqApp M τ hτ ρ hx hy).mp
    (h₂ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
  rw [evalBool_eqApp M τ hτ ρ (.app hf hx) (.app hg hy),
    evalTerm_app_self M τ hτ ρ .nil hx, evalTerm_app_self M τ hτ ρ .nil hy, e₁, e₂]

private theorem valid_abs {sig : ConstSig} {Γ : Finset HolTerm} {x : Nat} {A B : HolType}
    {s t : HolTerm} (hΓwt : ∀ H ∈ Γ, HolTerm.WellTyped sig H .bool)
    (hs : HolTerm.WellTyped sig s B) (ht : HolTerm.WellTyped sig t B)
    (hfresh : (x, A) ∉ HolTerm.fvCtx Γ) (hd : Valid Γ (HolTerm.eqApp B s t)) :
    Valid Γ (HolTerm.eqApp (A.arr B)
      (.abs A (HolTerm.close0 x A s)) (.abs A (HolTerm.close0 x A t))) := by
  intro M τ hτ ρ hΓ
  rw [evalBool_eqApp M τ hτ ρ hs.abs_close0 ht.abs_close0]
  apply eq_of_toArr_eq
  rw [evalTerm_abs_self, evalTerm_abs_self]
  funext v
  have hΓv : ∀ H ∈ Γ, evalBool M τ hτ (fenvUpdate ρ x A v) H = true := by
    intro H hH
    have hnot : (x, A) ∉ H.fv := fun hmem ↦ hfresh (HolTerm.mem_fvCtx.mpr ⟨H, hH, hmem⟩)
    have hcongr : evalTerm M τ hτ (fenvUpdate ρ x A v) .nil H .bool =
        evalTerm M τ hτ ρ .nil H .bool :=
      evalTerm_congr_fenv M τ hτ .nil (hΓwt H hH) fun w hw ↦
        fenvUpdate_of_ne ρ v (by
          rintro ⟨h1, h2⟩
          have hw' : w = (x, A) := Prod.ext h1 h2
          exact hnot (hw' ▸ hw))
    simpa [evalBool, hcongr] using hΓ H hH
  have heq := (evalBool_eqApp M τ hτ (fenvUpdate ρ x A v) hs ht).mp
    (hd M τ hτ (fenvUpdate ρ x A v) hΓv)
  rw [evalTerm_close0 M τ hτ ρ v hs, evalTerm_close0 M τ hτ ρ v ht]
  exact heq

private theorem valid_beta {sig : ConstSig} {x : Nat} {A B : HolType} {body : HolTerm}
    (hbody : HolTerm.WellTyped sig body B) :
    Valid ∅ (HolTerm.eqApp B (.app (.abs A (HolTerm.close0 x A body)) (.fvar x A)) body) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp M τ hτ ρ (.app hbody.abs_close0 .fvar) hbody,
    evalTerm_app_self (sig := sig) M τ hτ ρ .nil .fvar,
    evalTerm_abs_self, evalTerm_fvar_self]
  dsimp only
  rw [evalTerm_close0 M τ hτ ρ (ρ x A) hbody]
  exact evalTerm_congr_fenv M τ hτ .nil hbody fun w _ ↦ by
    by_cases hw : w.1 = x ∧ w.2 = A
    · rcases hw with ⟨h1, h2⟩; rw [h1, h2, fenvUpdate_self]
    · exact fenvUpdate_of_ne ρ (ρ x A) hw

private theorem valid_eqMp {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool)
    (h₁ : Valid Γ (HolTerm.eqApp .bool p q)) (h₂ : Valid Δ p) : Valid (Γ ∪ Δ) q := by
  intro M τ hτ ρ hΓ
  have e₁ := (evalBool_eqApp M τ hτ ρ hp hq).mp
    (h₁ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
  have e₂ := h₂ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH)
  simpa [evalBool, e₁] using e₂

private theorem valid_deductAntisym {sig : ConstSig} {Γ Δ : Finset HolTerm} {p q : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) (hq : HolTerm.WellTyped sig q .bool)
    (h₁ : Valid Γ p) (h₂ : Valid Δ q) :
    Valid (Γ.erase q ∪ Δ.erase p) (HolTerm.eqApp .bool p q) := by
  intro M τ hτ ρ hΓ
  rw [evalBool_eqApp M τ hτ ρ hp hq]
  apply eq_of_toBool_eq
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hpv
    exact h₂ M τ hτ ρ fun H hH ↦ by
      by_cases hHp : H = p
      · subst hHp; exact hpv
      · exact hΓ H (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hHp, hH⟩))
  · intro hqv
    exact h₁ M τ hτ ρ fun H hH ↦ by
      by_cases hHq : H = q
      · subst hHq; exact hqv
      · exact hΓ H (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hHq, hH⟩))

private theorem valid_inst {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (hΓwt : ∀ H ∈ Γ, HolTerm.WellTyped sig H .bool) (hp : HolTerm.WellTyped sig p .bool)
    (σ : Nat → HolType → HolTerm) (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A)
    (hd : Valid Γ p) : Valid (Γ.image (HolTerm.subst σ)) (HolTerm.subst σ p) := by
  intro M τ hτ ρ hΓ
  let ρ' : FEnv M τ := fun x A ↦ evalTerm M τ hτ ρ .nil (σ x A) A
  have hΓ' : ∀ H ∈ Γ, evalBool M τ hτ ρ' H = true := by
    intro H hH
    have hsub := evalTerm_subst M τ hτ ρ hσ .nil (hΓwt H hH)
    simpa [evalBool, ρ', hsub] using hΓ (HolTerm.subst σ H) (Finset.mem_image_of_mem _ hH)
  have hsub := evalTerm_subst M τ hτ ρ hσ .nil hp
  simpa [evalBool, ρ', hsub] using hd M τ hτ ρ' hΓ'

private theorem valid_instType {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (hΓwt : ∀ H ∈ Γ, HolTerm.WellTyped sig H .bool) (hp : HolTerm.WellTyped sig p .bool)
    (θ : Nat → HolType) (hd : Valid Γ p) :
    Valid (Γ.image (HolTerm.instTy θ)) (HolTerm.instTy θ p) := by
  intro M τ hτ ρ hΓ
  let τ' := fun α ↦ denoteType M τ (θ α)
  let hτ' := fun α ↦ denoteType_nonempty M τ hτ (θ α)
  let ρ' : FEnv M τ' := fun x T ↦ cast (denoteType_inst M τ θ T) (ρ x (HolType.inst θ T))
  have hΓ' : ∀ H ∈ Γ, evalBool M τ' hτ' ρ' H = true := by
    intro H hH
    have hmem := hΓ (HolTerm.instTy θ H) (Finset.mem_image_of_mem _ hH)
    rwa [evalBool_instTy M τ hτ ρ θ (hΓwt H hH)] at hmem
  rw [evalBool_instTy M τ hτ ρ θ hp]
  exact hd M τ' hτ' ρ' hΓ'

/-! ### Validity of Table 1 Definitions and Formalization Note Counterexample -/

private theorem valid_holLightTopDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp .bool HolTerm.topConst holLightTopDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_top))
    (holLightTopDef_wellTyped sig)]
  apply eq_of_toBool_eq
  rw [evalTerm_topConst]
  exact ((evalTerm_eqApp (sig := sig) M τ hτ ρ .nil
    (.abs (.bvar rfl) : HolTerm.WellTyped sig (.abs .bool (.bvar 0)) (HolType.bool.arr .bool))
    (.abs (.bvar rfl))).mpr rfl).symm

private theorem valid_holalaTopDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp .bool HolTerm.topConst holalaTopDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_top))
    (holalaTopDef_wellTyped sig)]
  apply eq_of_toBool_eq
  rw [evalTerm_topConst]; symm
  rw [evalTerm_forallAbs (sig := sig) M τ hτ ρ .nil
    (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))]
  intro v
  rw [evalTerm_impApp (sig := sig) M τ hτ ρ (.cons v .nil) (.bvar rfl) (.bvar rfl)]
  exact id

private theorem valid_holLightAndDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
      HolTerm.andConst holLightAndDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_and))
    (holLightAndDef_wellTyped sig)]
  apply eq_of_toArr_eq; funext vp; apply eq_of_toArr_eq; funext vq
  apply eq_of_toBool_eq
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  let fTy := HolType.bool.arr (HolType.bool.arr .bool)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, evalTerm_eqApp (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.abs (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl)) :
      HolTerm.HasType sig [.bool, .bool]
        (.abs fTy (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1))) (fTy.arr .bool))
    (.abs (.app (.app (.bvar rfl) (.const (sig.isInstance_top))) (.const (sig.isInstance_top))))]
  constructor
  · rintro ⟨hp, hq⟩
    apply eq_of_toArr_eq; rw [evalTerm_abs_self, evalTerm_abs_self]; funext vf
    rw [evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.const (sig.isInstance_top)),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.const (sig.isInstance_top)),
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl]
    have hvp : vp =
        evalTerm M τ hτ ρ (.cons vf (.cons vq (.cons vp .nil))) HolTerm.topConst .bool :=
      eq_of_toBool_eq (by rw [hp, evalTerm_topConst])
    have hvq : vq =
        evalTerm M τ hτ ρ (.cons vf (.cons vq (.cons vp .nil))) HolTerm.topConst .bool :=
      eq_of_toBool_eq (by rw [hq, evalTerm_topConst])
    simp only [BEnv.get]
    exact congrArg₂ (fun a b ↦ toArr (toArr vf a) b) hvp hvq
  · intro hfn
    have hfun := congrArg toArr hfn
    rw [evalTerm_abs_self, evalTerm_abs_self] at hfun
    let fstFn : denoteType M τ fTy := ofArr fun a ↦ ofArr fun _ ↦ a
    let sndFn : denoteType M τ fTy := ofArr fun _ ↦ ofArr fun b ↦ b
    have h1 := congrFun hfun fstFn; have h2 := congrFun hfun sndFn
    rw [evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.const (sig.isInstance_top)),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.const (sig.isInstance_top)),
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl] at h1 h2
    simp only [BEnv.get, fstFn, sndFn, toArr_ofArr] at h1 h2
    have h1' := congrArg toBool h1; have h2' := congrArg toBool h2
    rw [evalTerm_topConst] at h1' h2'
    exact ⟨h1', h2'⟩

private theorem eq_binBoolOp_of_iff {M : StandardModel} {τ : Nat → Type}
    {x y : denoteType M τ (HolType.bool.arr (HolType.bool.arr .bool))}
    (h : ∀ vp vq, toBool (toArr (toArr x vp) vq) = true ↔
      toBool (toArr (toArr y vp) vq) = true) : x = y := by
  apply eq_of_toArr_eq; funext vp; apply eq_of_toArr_eq; funext vq
  exact eq_of_toBool_eq (Bool.eq_iff_iff.mpr (h vp vq))

private theorem valid_holalaAndDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
      HolTerm.andConst holalaAndDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_and))
    (holalaAndDef_wellTyped sig)]
  refine eq_binBoolOp_of_iff fun vp vq ↦ ?_
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  rw [Bool.and_eq_true, evalTerm_forallAbs (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.app (.app (.const (sig.isInstance_imp))
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))) (.bvar rfl))]
  constructor
  · rintro ⟨hp, hq⟩ vx
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl)
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl]
    simp only [BEnv.get]; exact fun hpqx ↦ hpqx hp hq
  · intro hall
    have h1 := hall vp; have h2 := hall vq
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl)
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at h1 h2
    simp only [BEnv.get] at h1 h2
    exact ⟨h1 fun hp _ ↦ hp, h2 fun _ hq ↦ hq⟩

/-- **Formalization Note counterexample (`main.tex:1247`, Table 1)**: the literal HOLALA `∧`
formula `λ p q. ∀ x. (p → ((q → x) → x))` evaluates in every standard HOL model to implication
`p → q` rather than conjunction `p ∧ q`. -/
theorem holalaAndDefLiteral_eq_imp (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
      holalaAndDefLiteral HolTerm.impConst) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (holalaAndDefLiteral_wellTyped sig)
    (.const (sig.isInstance_imp))]
  refine eq_binBoolOp_of_iff fun vp vq ↦ ?_
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  rw [evalTerm_forallAbs (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)))]
  constructor
  · intro hall
    have hq := hall vq
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl)
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at hq
    simp only [BEnv.get] at hq
    cases hp : toBool vp <;> cases hqb : toBool vq
    · rfl
    · rfl
    · exact absurd (hq hp (fun h ↦ h)) (by simp [hqb])
    · rfl
  · intro himp vx
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl)
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl]
    simp only [BEnv.get]
    intro hp hqx
    have hq : toBool vq = true := by
      cases hqb : toBool vq
      · simp [hp, hqb] at himp
      · rfl
    exact hqx hq

/-- Concrete counterexample showing `holalaAndDefLiteral` (`main.tex:1247`) disagrees with
conjunction at `(⊥, ⊥)`: `holalaAndDefLiteral ⊥ ⊥` evaluates to `true` while `⊥ ∧ ⊥` evaluates
to `false` in every standard HOL model. -/
theorem holalaAndDefLiteral_ne_and (M : StandardModel) (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : FEnv M τ) :
    evalBool M τ hτ ρ (.app (.app holalaAndDefLiteral HolTerm.botConst) HolTerm.botConst) = true ∧
    evalBool M τ hτ ρ (HolTerm.andApp HolTerm.botConst HolTerm.botConst) = false := by
  let sig : ConstSig := default
  have heq := holalaAndDefLiteral_eq_imp sig M τ hτ ρ (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (holalaAndDefLiteral_wellTyped sig)
    (.const (sig.isInstance_imp))] at heq
  constructor
  · simp only [evalBool]
    rw [evalTerm_app_self (sig := sig) M τ hτ ρ .nil (.const (sig.isInstance_bot)),
      evalTerm_app_self (sig := sig) M τ hτ ρ .nil (.const (sig.isInstance_bot)), heq]
    have himp := evalTerm_impApp (sig := sig) M τ hτ ρ .nil
      (.const (sig.isInstance_bot)) (.const (sig.isInstance_bot))
    rw [evalTerm_app_self (sig := sig) M τ hτ ρ .nil (.const (sig.isInstance_bot)),
      evalTerm_app_self (sig := sig) M τ hτ ρ .nil (.const (sig.isInstance_bot))] at himp
    exact himp.mpr id
  · have hand := evalTerm_andApp (sig := sig) M τ hτ ρ .nil
      (.const (sig.isInstance_bot)) (.const (sig.isInstance_bot))
    rw [evalTerm_botConst] at hand
    cases h : evalBool M τ hτ ρ (HolTerm.andApp HolTerm.botConst HolTerm.botConst)
    · rfl
    · simp only [evalBool] at h
      exact absurd (hand.mp h).1 (by decide)

private theorem valid_holLightImpDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
      HolTerm.impConst holLightImpDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_imp))
    (holLightImpDef_wellTyped sig)]
  refine eq_binBoolOp_of_iff fun vp vq ↦ ?_
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  rw [evalTerm_eqApp (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.app (.app (.const (sig.isInstance_and)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl)]
  have hand := evalTerm_andApp (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.bvar (k := 1) rfl) (.bvar (k := 0) rfl)
  rw [evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl] at hand ⊢
  rw [evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at hand
  simp only [BEnv.get] at hand ⊢
  constructor
  · intro himp
    apply eq_of_toBool_eq; apply Bool.eq_iff_iff.mpr; rw [hand]
    cases hp : toBool vp <;> cases hq : toBool vq <;> simp_all
  · intro heq
    have heq' := congrArg toBool heq
    cases hp : toBool vp <;> cases hq : toBool vq
    · rfl
    · rfl
    · rw [hp] at heq'; have hT := hand.mp heq'; rw [hq] at hT; exact absurd hT.2 (by decide)
    · rfl

private theorem valid_holLightForallDef (sig : ConstSig) (A : HolType) :
    Valid ∅ (HolTerm.eqApp ((A.arr .bool).arr .bool)
      (HolTerm.forallConst A) (holLightForallDef A)) := by
  classical
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_forall A))
    (holLightForallDef_wellTyped sig A)]
  apply eq_of_toArr_eq; funext vP; apply eq_of_toBool_eq
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, evalTerm_eqApp (sig := sig) M τ hτ ρ (.cons vP .nil)
    (.bvar rfl) (.abs (.const (sig.isInstance_top))),
    evalTerm_bvar_self M τ hτ ρ (.cons vP .nil) (k := 0) rfl]
  simp only [BEnv.get]
  constructor
  · intro hall
    apply eq_of_toArr_eq; rw [evalTerm_abs_self]; funext x
    apply eq_of_toBool_eq; rw [hall x, evalTerm_topConst]
  · intro heq x
    have hfun := congrArg (fun f ↦ toBool (toArr f x)) heq
    rw [evalTerm_abs_self] at hfun
    simpa [evalTerm_topConst] using hfun

private theorem valid_holExistsDef (sig : ConstSig) (A : HolType) :
    Valid ∅ (HolTerm.eqApp ((A.arr .bool).arr .bool)
      (HolTerm.existsConst A) (holExistsDef A)) := by
  classical
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_exists A))
    (holExistsDef_wellTyped sig A)]
  apply eq_of_toArr_eq; funext vP; apply eq_of_toBool_eq
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, evalTerm_forallAbs (sig := sig) M τ hτ ρ (.cons vP .nil)
    (.app (.app (.const (sig.isInstance_imp))
      (.app (.const (sig.isInstance_forall A))
        (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
          (.bvar rfl))))) (.bvar rfl))]
  constructor
  · rintro ⟨vx, hvx⟩ vq
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.const (sig.isInstance_forall A))
        (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
          (.bvar rfl)))) (.bvar rfl),
      evalTerm_forallAbs (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)),
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl]
    simp only [BEnv.get]
    intro hall; have hx := hall vx
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _ (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl),
      evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl] at hx
    simp only [BEnv.get] at hx; exact hx hvx
  · intro hall; by_contra hne
    have hfalse := hall (ofBool false)
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.const (sig.isInstance_forall A))
        (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
          (.bvar rfl)))) (.bvar rfl),
      evalTerm_forallAbs (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)),
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at hfalse
    simp only [BEnv.get, toBool_ofBool] at hfalse
    have hprem : ∀ vx : denoteType M τ A,
        toBool (evalTerm M τ hτ ρ (.cons vx (.cons (ofBool false) (.cons vP .nil)))
          (HolTerm.impApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)) .bool) = true := by
      intro vx
      rw [evalTerm_impApp (sig := sig) M τ hτ ρ _ (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl),
        evalTerm_app_self (sig := sig) M τ hτ ρ _ (.bvar rfl),
        evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
        evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl,
        evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl]
      simp only [BEnv.get, toBool_ofBool]
      exact fun hvx ↦ absurd ⟨vx, hvx⟩ hne
    exact absurd (hfalse hprem) (by decide)

private theorem valid_holOrDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
      HolTerm.orConst holOrDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_or)) (holOrDef_wellTyped sig)]
  refine eq_binBoolOp_of_iff fun vp vq ↦ ?_
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  rw [Bool.or_eq_true, evalTerm_forallAbs (sig := sig) M τ hτ ρ (.cons vq (.cons vp .nil))
    (.app (.app (.const (sig.isInstance_imp))
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)))]
  constructor
  · intro hpq vr
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl]
    simp only [BEnv.get]; exact fun hpr hqr ↦ hpq.elim hpr hqr
  · intro hall
    have hf := hall (ofBool false)
    rw [evalTerm_impApp (sig := sig) M τ hτ ρ _
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
      evalTerm_impApp (sig := sig) M τ hτ ρ _ (.bvar rfl) (.bvar rfl),
      evalTerm_bvar_self M τ hτ ρ _ (k := 2) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 1) rfl,
      evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at hf
    simp only [BEnv.get, toBool_ofBool] at hf
    cases hp : toBool vp <;> cases hq : toBool vq
    · exact absurd (hf (by simp [hp]) (by simp [hq])) (by decide)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inl rfl

private theorem valid_holBotDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp .bool HolTerm.botConst holBotDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_bot)) (holBotDef_wellTyped sig)]
  apply eq_of_toBool_eq; rw [evalTerm_botConst]
  apply Bool.eq_iff_iff.mpr
  rw [evalTerm_forallAbs (sig := sig) M τ hτ ρ .nil (.bvar rfl)]
  constructor
  · intro h; exact absurd h (by decide)
  · intro hall
    have hf := hall (ofBool false)
    rw [evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl] at hf
    simp [BEnv.get] at hf

private theorem valid_holNotDef (sig : ConstSig) :
    Valid ∅ (HolTerm.eqApp (HolType.bool.arr .bool) HolTerm.notConst holNotDef) := by
  intro M τ hτ ρ _
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ (.const (sig.isInstance_not)) (holNotDef_wellTyped sig)]
  apply eq_of_toArr_eq; funext vp; apply eq_of_toBool_eq
  rw [evalTerm_const_self]
  simp only [evalConst, toArr_ofArr, toBool_ofBool, evalTerm_abs_self]
  apply Bool.eq_iff_iff.mpr
  rw [evalTerm_impApp (sig := sig) M τ hτ ρ (.cons vp .nil) (.bvar rfl)
    (.const (sig.isInstance_bot)),
    evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl, evalTerm_botConst]
  simp only [BEnv.get]; cases toBool vp <;> decide

private theorem valid_etaAx {sig : ConstSig} {A B : HolType} {f : HolTerm}
    (hf : HolTerm.WellTyped sig f (A.arr B)) :
    Valid ∅ (HolTerm.eqApp (A.arr B) (.abs A (.app f (.bvar 0))) f) := by
  intro M τ hτ ρ _
  have habs : HolTerm.WellTyped sig (.abs A (.app f (.bvar 0))) (A.arr B) :=
    .abs (.app (by simpa using hf.weaken_append (B' := [A])) (.bvar rfl))
  rw [evalBool_eqApp (sig := sig) M τ hτ ρ habs hf]
  apply eq_of_toArr_eq; rw [evalTerm_abs_self]; funext v
  rw [evalTerm_app_self (sig := sig) M τ hτ ρ (.cons v .nil) (.bvar rfl),
    evalTerm_bvar_self M τ hτ ρ _ (k := 0) rfl,
    evalTerm_weaken_nil M τ hτ ρ (.cons v .nil) hf]
  rfl

/-! ### Soundness and Consistency Theorems -/

/-- **Soundness of HOL Light** (`main.tex:1291`): every sequent derivable in the HOL Light kernel
(with or without `ETA_AX`) is semantically valid in every standard HOL model. -/
theorem holLight_sound {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLLightDeriv withEta sig Γ p) : Valid Γ p := by
  induction d with
  | assume _ => exact fun _ _ _ _ hΓ ↦ hΓ _ (Finset.mem_singleton_self _)
  | refl ht => exact fun M τ hτ ρ _ ↦ (evalBool_eqApp (sig := sig) M τ hτ ρ ht ht).mpr rfl
  | trans d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hs, ht⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨_, hu⟩
    exact valid_trans hs ht hu ih₁ ih₂
  | mkComb d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨hx, hy⟩
    exact valid_mkComb hf hg hx hy ih₁ ih₂
  | abs hfresh d ih =>
    rcases wellTyped_eqApp_iff.mp d.wellTyped.2 with ⟨hs, ht⟩
    exact valid_abs d.wellTyped.1 hs ht hfresh ih
  | beta hbody => exact valid_beta hbody
  | eqMp d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
    exact valid_eqMp hp hq ih₁ ih₂
  | deductAntisym d₁ d₂ ih₁ ih₂ =>
    exact valid_deductAntisym d₁.wellTyped.2 d₂.wellTyped.2 ih₁ ih₂
  | inst σ hσ d ih => exact valid_inst d.wellTyped.1 d.wellTyped.2 σ hσ ih
  | instType θ d ih => exact valid_instType d.wellTyped.1 d.wellTyped.2 θ ih
  | defTop => exact valid_holLightTopDef sig
  | defAnd => exact valid_holLightAndDef sig
  | defImp => exact valid_holLightImpDef sig
  | defForall A => exact valid_holLightForallDef sig A
  | defExists A => exact valid_holExistsDef sig A
  | defOr => exact valid_holOrDef sig
  | defBot => exact valid_holBotDef sig
  | defNot => exact valid_holNotDef sig
  | etaAx _ hf => exact valid_etaAx hf

/-- **Soundness of HOLALA** (`main.tex:1291`): every sequent derivable in the extended HOLALA
kernel (all 14 primitive rules, with or without `ETA_AX`) is semantically valid in every standard
HOL model. -/
theorem holala_sound {withEta : Bool} {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLALADeriv withEta sig Γ p) : Valid Γ p := by
  induction d with
  | assume _ => exact fun _ _ _ _ hΓ ↦ hΓ _ (Finset.mem_singleton_self _)
  | refl ht => exact fun M τ hτ ρ _ ↦ (evalBool_eqApp (sig := sig) M τ hτ ρ ht ht).mpr rfl
  | trans d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hs, ht⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨_, hu⟩
    exact valid_trans hs ht hu ih₁ ih₂
  | mkComb d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨hx, hy⟩
    exact valid_mkComb hf hg hx hy ih₁ ih₂
  | abs hfresh d ih =>
    rcases wellTyped_eqApp_iff.mp d.wellTyped.2 with ⟨hs, ht⟩
    exact valid_abs d.wellTyped.1 hs ht hfresh ih
  | beta hbody => exact valid_beta hbody
  | eqMp d₁ d₂ ih₁ ih₂ =>
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
    exact valid_eqMp hp hq ih₁ ih₂
  | deductAntisym d₁ d₂ ih₁ ih₂ =>
    exact valid_deductAntisym d₁.wellTyped.2 d₂.wellTyped.2 ih₁ ih₂
  | inst σ hσ d ih => exact valid_inst d.wellTyped.1 d.wellTyped.2 σ hσ ih
  | instType θ d ih => exact valid_instType d.wellTyped.1 d.wellTyped.2 θ ih
  | mp d₁ d₂ ih₁ ih₂ =>
    intro M τ hτ ρ hΓ
    rcases wellTyped_impApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
    have h1 := (evalBool_impApp M τ hτ ρ hp hq).mp
      (ih₁ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
    exact h1 (ih₂ M τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
  | @disch Γ p q hp d ih =>
    intro M τ hτ ρ hΓ
    rw [evalBool_impApp M τ hτ ρ hp d.wellTyped.2]
    intro hpVal
    exact ih M τ hτ ρ fun H hH ↦ by
      by_cases hHp : H = p
      · subst hHp; exact hpVal
      · exact hΓ H (Finset.mem_erase.mpr ⟨hHp, hH⟩)
  | @gen Γ x A p hfresh d ih =>
    intro M τ hτ ρ hΓ
    simp only [evalBool]
    rw [evalTerm_forallAbs (sig := sig) M τ hτ ρ .nil d.wellTyped.2.close0]
    intro v
    have hΓv : ∀ H ∈ Γ, evalBool M τ hτ (fenvUpdate ρ x A v) H = true := by
      intro H hH
      have hnot : (x, A) ∉ H.fv := fun hmem ↦ hfresh (HolTerm.mem_fvCtx.mpr ⟨H, hH, hmem⟩)
      have hcongr : evalTerm M τ hτ (fenvUpdate ρ x A v) .nil H .bool =
          evalTerm M τ hτ ρ .nil H .bool :=
        evalTerm_congr_fenv M τ hτ .nil (d.wellTyped.1 H hH) fun w hw ↦
          fenvUpdate_of_ne ρ v (by
            rintro ⟨h1, h2⟩
            have hw' : w = (x, A) := Prod.ext h1 h2
            exact hnot (hw' ▸ hw))
      simpa [evalBool, hcongr] using hΓ H hH
    rw [evalTerm_close0 M τ hτ ρ v d.wellTyped.2]
    exact ih M τ hτ (fenvUpdate ρ x A v) hΓv
  | @spec Γ A body u hu d ih =>
    intro M τ hτ ρ hΓ
    have hbody := wellTyped_forallAbs_iff.mp d.wellTyped.2
    have hfa := ih M τ hτ ρ hΓ
    simp only [evalBool] at hfa ⊢
    rw [evalTerm_forallAbs (sig := sig) M τ hτ ρ .nil hbody] at hfa
    rw [evalTerm_open0 M τ hτ ρ hu hbody]
    exact hfa (evalTerm M τ hτ ρ .nil u A)
  | defTop => exact valid_holalaTopDef sig
  | defAnd => exact valid_holalaAndDef sig
  | defExists A => exact valid_holExistsDef sig A
  | defOr => exact valid_holOrDef sig
  | defBot => exact valid_holBotDef sig
  | defNot => exact valid_holNotDef sig
  | etaAx _ hf => exact valid_etaAx hf

/-- Falsity `⊥` is not semantically valid in the empty context. -/
theorem not_valid_empty_bot : ¬ Valid ∅ HolTerm.botConst := by
  intro hv
  let τ : Nat → Type := fun _ ↦ Nat
  have hτ : ∀ α, Nonempty (τ α) := fun _ ↦ ⟨0⟩
  let ρ : FEnv StandardModel.canonical τ :=
    fun _ A ↦ Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  have h := hv StandardModel.canonical τ hτ ρ (fun _ hm ↦ absurd hm (Finset.notMem_empty _))
  simp only [evalBool] at h
  rw [evalTerm_botConst] at h
  exact absurd h (by decide)

/-- Consistency of HOL Light: `∅ ⊢ ⊥` is underivable. -/
theorem holLight_consistent (withEta : Bool) (sig : ConstSig) :
    IsEmpty (HOLLightDeriv withEta sig ∅ HolTerm.botConst) :=
  ⟨fun d ↦ not_valid_empty_bot (holLight_sound d)⟩

/-- Consistency of HOLALA: `∅ ⊢ ⊥` is underivable. -/
theorem holala_consistent (withEta : Bool) (sig : ConstSig) :
    IsEmpty (HOLALADeriv withEta sig ∅ HolTerm.botConst) :=
  ⟨fun d ↦ not_valid_empty_bot (holala_sound d)⟩

/-- `p ∧ p` for a boolean variable `p` is not semantically valid in the empty context. -/
theorem not_valid_empty_and_fvar_self :
    ¬ Valid ∅ (HolTerm.andApp (.fvar 0 .bool) (.fvar 0 .bool)) := by
  intro hv
  let τ : Nat → Type := fun _ ↦ Nat
  have hτ : ∀ α, Nonempty (τ α) := fun _ ↦ ⟨0⟩
  let ρ : FEnv StandardModel.canonical τ :=
    fun _ A ↦ if h : A = .bool then h ▸ ofBool (M := StandardModel.canonical) (τ := τ) false
      else Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  have h := hv StandardModel.canonical τ hτ ρ (fun _ hm ↦ absurd hm (Finset.notMem_empty _))
  have hand := (evalTerm_andApp (sig := default) StandardModel.canonical τ hτ ρ .nil
    .fvar .fvar).mp h
  rw [evalTerm_fvar_self] at hand
  simp [ρ] at hand

/-- `⊥ ∧ ⊥` is not semantically valid in the empty context. -/
theorem not_valid_empty_and_bot_bot :
    ¬ Valid ∅ (HolTerm.andApp HolTerm.botConst HolTerm.botConst) := by
  intro hv
  let τ : Nat → Type := fun _ ↦ Nat
  have hτ : ∀ α, Nonempty (τ α) := fun _ ↦ ⟨0⟩
  let ρ : FEnv StandardModel.canonical τ :=
    fun _ A ↦ Classical.choice (denoteType_nonempty StandardModel.canonical τ hτ A)
  have h := hv StandardModel.canonical τ hτ ρ (fun _ hm ↦ absurd hm (Finset.notMem_empty _))
  have hand := (evalTerm_andApp (sig := default) StandardModel.canonical τ hτ ρ .nil
    (.const (default : ConstSig).isInstance_bot)
    (.const (default : ConstSig).isInstance_bot)).mp h
  rw [evalTerm_botConst] at hand
  exact absurd hand.1 (by decide)

end Papers.arxiv_2412_20973
