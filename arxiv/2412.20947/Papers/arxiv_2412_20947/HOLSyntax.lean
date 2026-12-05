module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "ProofCloud: A Proof Retrieval
   Engine for Verified Proofs in Higher Order Logic", arXiv:2412.20947,
   https://arxiv.org/abs/2412.20947. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Basic

import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Union

/-!
# Polymorphic Higher Order Logic Syntax, Typing, and Substitution

Formalizes the polymorphic Higher Order Logic (Church's simple type theory with polymorphic types,
as implemented in HOL Light and OpenTheory) presented in Section 1 (`main.tex:1124-1137`) of
`arXiv:2412.20947` (*ProofCloud: A Proof Retrieval Engine for Verified Proofs in Higher Order
Logic* by Shuai Wang).

## Main definitions

- `Papers.arxiv_2412_20947.TyOp`, `Papers.arxiv_2412_20947.Ty`: polymorphic HOL types
  `A, B ::= α | p(A_1, ..., A_n)` with built-in boolean (`bool`) and function (`arrow`) operators.
- `Papers.arxiv_2412_20947.ConstName`, `Papers.arxiv_2412_20947.Tm`: HOL terms
  `M, N ::= x | λ x : A. M | M N | c` with polymorphic equality `=` and Hilbert choice.
- `Papers.arxiv_2412_20947.Signature`, `Papers.arxiv_2412_20947.HasType`: signature of
  type operators, constants, constant definitions, and type-operator definitions, with declarative
  HOL typing.
- `Papers.arxiv_2412_20947.Subst`, `Papers.arxiv_2412_20947.Tm.substTy`,
  `Papers.arxiv_2412_20947.Tm.substTm`, `Papers.arxiv_2412_20947.Tm.substSingle`:
  simultaneous type and capture-avoiding term substitutions.

## Main results

- `Papers.arxiv_2412_20947.HasType.unique`: uniqueness of inferred HOL types.
- `Papers.arxiv_2412_20947.HasType.substTy`, `Papers.arxiv_2412_20947.HasType.substTm`,
  `Papers.arxiv_2412_20947.HasType.subst`, and `Papers.arxiv_2412_20947.HasType.substSingle`:
  typing preservation under type, capture-avoiding term, simultaneous, and single-variable
  substitutions.
- `Papers.arxiv_2412_20947.Tm.substSingle_var_self_id`: substituting a variable for itself is
  syntactically the identity.
-/

public section

namespace Papers.arxiv_2412_20947

/-- Type variable identifier (`α, β` in Section 1 of `arXiv:2412.20947`). -/
abbrev TyVar : Type := Nat

/-- Term variable identifier (`x, y` in Section 1 of `arXiv:2412.20947`). -/
abbrev VarId : Type := Nat

/-- Type operators `p` of HOL Light / OpenTheory: built-in `bool` (arity 0), function arrow
`arrow` (arity 2), and custom arity-indexed operators `custom name arity`. -/
inductive TyOp : Type where
  /-- Boolean proposition type operator (arity `0`). -/
  | bool
  /-- Function space type operator (arity `2`). -/
  | arrow
  /-- User-defined type operator with name and arity. -/
  | custom (name : String) (arity : Nat)
  deriving DecidableEq

/-- Arity of a HOL type operator. -/
@[expose] def TyOp.arity : TyOp → Nat
  | .bool => 0
  | .arrow => 2
  | .custom _ n => n

/-- Polymorphic HOL types `A, B ::= α | p(A_1, ..., A_n)` (`main.tex:1132`). -/
inductive Ty : Type where
  /-- Polymorphic type variable `α`. -/
  | var (α : TyVar)
  /-- Application of type operator `op` to argument list `args`. -/
  | app (op : TyOp) (args : List Ty)

/-- Boolean type `bool`. -/
abbrev Ty.bool : Ty := .app .bool []

/-- Function type `A → B`. -/
abbrev Ty.arrow (A B : Ty) : Ty := .app .arrow [A, B]

/-- Type of polymorphic equality `A → A → bool` (`main.tex:1124`). -/
abbrev Ty.eqTy (A : Ty) : Ty := Ty.arrow A (Ty.arrow A Ty.bool)

/-- Type of Hilbert choice `(A → bool) → A` (§3, `main.tex:1182`). -/
abbrev Ty.choiceTy (A : Ty) : Ty := Ty.arrow (Ty.arrow A Ty.bool) A

/-- Structural induction principle for nested HOL types `Ty`. -/
theorem Ty.ind {P : Ty → Prop}
    (hvar : ∀ α, P (.var α))
    (happ : ∀ op args, (∀ A ∈ args, P A) → P (.app op args)) : ∀ A, P A := by
  intro A
  match A with
  | .var α => exact hvar α
  | .app op args =>
    refine happ op args ?_
    intro B hB
    have hlt : sizeOf B < sizeOf (Ty.app op args) := by
      have h1 := List.sizeOf_lt_of_mem hB
      simp only [Ty.app.sizeOf_spec]
      omega
    exact Ty.ind hvar happ B
termination_by A => sizeOf A

mutual
  /-- Boolean structural equality on nested HOL types `Ty`. -/
  def Ty.beq : Ty → Ty → Bool
    | .var α, .var β => α == β
    | .app op₁ args₁, .app op₂ args₂ => op₁ == op₂ && Ty.beqList args₁ args₂
    | _, _ => false

  /-- List helper for `Ty.beq`. -/
  def Ty.beqList : List Ty → List Ty → Bool
    | [], [] => true
    | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
    | _, _ => false
end

/-- Boolean equality `Ty.beq` reflects propositional equality on HOL types. -/
theorem Ty.beq_iff (A B : Ty) : Ty.beq A B = true ↔ A = B := by
  refine Ty.ind (P := fun X => ∀ Y, Ty.beq X Y = true ↔ X = Y) ?_ ?_ A B
  · intro α Y
    cases Y with
    | var β => simp [Ty.beq]
    | app _ _ => simp [Ty.beq]
  · intro op₁ args₁ ih Y
    cases Y with
    | var _ => simp [Ty.beq]
    | app op₂ args₂ =>
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq, Ty.app.injEq]
      have hlist : Ty.beqList args₁ args₂ = true ↔ args₁ = args₂ := by
        induction args₁ generalizing args₂ with
        | nil => cases args₂ <;> simp [Ty.beqList]
        | cons a as ihas =>
          cases args₂ with
          | nil => simp [Ty.beqList]
          | cons b bs =>
            simp only [Ty.beqList, Bool.and_eq_true, List.cons.injEq]
            exact and_congr (ih a (by simp) b) (ihas (fun x hx => ih x (by simp [hx])) bs)
      exact and_congr Iff.rfl hlist

instance instDecidableEqTy : DecidableEq Ty := fun A B =>
  if h : Ty.beq A B = true then isTrue ((Ty.beq_iff A B).mp h)
  else isFalse (fun heq => h ((Ty.beq_iff A B).mpr heq))

mutual
  /-- Well-formedness of a HOL type: every type operator application has the declared arity. -/
  def Ty.wellFormed : Ty → Bool
    | .var _ => true
    | .app op args => (args.length == op.arity) && Ty.wellFormedList args

  /-- Well-formedness helper over argument lists of a type operator. -/
  def Ty.wellFormedList : List Ty → Bool
    | [] => true
    | a :: as => a.wellFormed && Ty.wellFormedList as
end

/-- Proposition stating that a HOL type is arity-well-formed. -/
abbrev Ty.WellFormed (A : Ty) : Prop := A.wellFormed = true

@[simp] theorem Ty.wellFormed_var (α : TyVar) : (Ty.var α).wellFormed = true := by
  rw [Ty.wellFormed]

theorem Ty.wellFormed_bool : Ty.bool.wellFormed = true := by
  simp [Ty.wellFormed, Ty.wellFormedList, TyOp.arity]

theorem Ty.wellFormed_arrow (A B : Ty) :
    (Ty.arrow A B).wellFormed = (A.wellFormed && B.wellFormed) := by
  simp [Ty.wellFormed, Ty.wellFormedList, TyOp.arity]

theorem Ty.wellFormed_eqTy (A : Ty) : (Ty.eqTy A).wellFormed = A.wellFormed := by
  simp [Ty.eqTy, Ty.wellFormed_arrow, Ty.wellFormed_bool]

theorem Ty.wellFormed_choiceTy (A : Ty) : (Ty.choiceTy A).wellFormed = A.wellFormed := by
  simp [Ty.choiceTy, Ty.wellFormed_arrow, Ty.wellFormed_bool]

theorem Ty.wellFormedList_iff (args : List Ty) :
    Ty.wellFormedList args = true ↔ ∀ A ∈ args, A.WellFormed := by
  induction args with
  | nil => simp [Ty.wellFormedList]
  | cons a as ih => simp [Ty.wellFormedList, ih]

theorem Ty.wellFormed_app_iff (op : TyOp) (args : List Ty) :
    (Ty.app op args).WellFormed ↔ args.length = op.arity ∧ ∀ A ∈ args, A.WellFormed := by
  simp only [Ty.WellFormed, Ty.wellFormed, Bool.and_eq_true, beq_iff_eq, Ty.wellFormedList_iff]

mutual
  /-- Simultaneous type-variable substitution `A[θ]` given by an association list `θ`. -/
  def Ty.subst (θ : List (TyVar × Ty)) : Ty → Ty
    | .var α => (θ.lookup α).getD (.var α)
    | .app op args => .app op (Ty.substList θ args)

  /-- List helper for `Ty.subst`. -/
  def Ty.substList (θ : List (TyVar × Ty)) : List Ty → List Ty
    | [] => []
    | a :: as => a.subst θ :: Ty.substList θ as
end

@[simp] theorem Ty.substList_eq_map (θ : List (TyVar × Ty)) (args : List Ty) :
    Ty.substList θ args = args.map (Ty.subst θ) := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [Ty.substList, ih]

@[simp] theorem Ty.subst_var (θ : List (TyVar × Ty)) (α : TyVar) :
    (Ty.var α).subst θ = (θ.lookup α).getD (.var α) := by
  rw [Ty.subst]

@[simp] theorem Ty.subst_app (θ : List (TyVar × Ty)) (op : TyOp) (args : List Ty) :
    (Ty.app op args).subst θ = .app op (args.map (Ty.subst θ)) := by
  simp [Ty.subst]

theorem Ty.subst_bool (θ : List (TyVar × Ty)) : Ty.bool.subst θ = Ty.bool := by
  simp [Ty.bool]

theorem Ty.subst_arrow (θ : List (TyVar × Ty)) (A B : Ty) :
    (Ty.arrow A B).subst θ = Ty.arrow (A.subst θ) (B.subst θ) := by
  simp [Ty.arrow]

theorem Ty.subst_eqTy (θ : List (TyVar × Ty)) (A : Ty) :
    (Ty.eqTy A).subst θ = Ty.eqTy (A.subst θ) := by
  simp [Ty.eqTy]

theorem Ty.subst_choiceTy (θ : List (TyVar × Ty)) (A : Ty) :
    (Ty.choiceTy A).subst θ = Ty.choiceTy (A.subst θ) := by
  simp [Ty.choiceTy]

@[simp] theorem Ty.subst_nil (A : Ty) : A.subst [] = A := by
  refine Ty.ind (P := fun T => T.subst [] = T) ?_ ?_ A
  · intro α
    rw [Ty.subst_var, List.lookup]
    rfl
  · intro op args ih
    rw [Ty.subst_app]
    congr 1
    induction args with
    | nil => rfl
    | cons a as ihas =>
      simp [ih a (by simp), ihas (fun x hx => ih x (by simp [hx]))]

mutual
  /-- Free type variables occurring in a HOL type. -/
  def Ty.ftv : Ty → Finset TyVar
    | .var α => {α}
    | .app _ args => Ty.ftvList args

  /-- List helper for `Ty.ftv`. -/
  def Ty.ftvList : List Ty → Finset TyVar
    | [] => ∅
    | a :: as => a.ftv ∪ Ty.ftvList as
end

/-- Well-formedness of a type substitution list: every target type is well-formed. -/
@[expose] def TySubstWF (θ : List (TyVar × Ty)) : Prop :=
  ∀ p ∈ θ, p.2.WellFormed

private theorem lookup_mem_of_eq_some {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i heq
      have hk : k = hd.1 := beq_iff_eq.mp heq
      have hv : hd.2 = v := Option.some.inj h
      subst hk; subst hv
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem hd (ih h)

/-- Type substitution preserves arity well-formedness. -/
theorem Ty.WellFormed.subst {θ : List (TyVar × Ty)} {A : Ty}
    (hθ : TySubstWF θ) (hA : A.WellFormed) : (A.subst θ).WellFormed := by
  refine Ty.ind (P := fun T => T.WellFormed → (T.subst θ).WellFormed) ?_ ?_ A hA
  · intro α _
    simp only [Ty.subst_var]
    cases hlook : θ.lookup α with
    | none => exact Ty.wellFormed_var α
    | some T =>
      simp only [Option.getD_some]
      exact hθ (α, T) (lookup_mem_of_eq_some hlook)
  · intro op args ih hwf
    rw [Ty.wellFormed_app_iff] at hwf
    rw [Ty.subst_app, Ty.wellFormed_app_iff]
    refine ⟨by simp [hwf.1], ?_⟩
    intro B hB
    rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩
    exact ih C hC (hwf.2 C hC)

/-- HOL term constant names: polymorphic equality `=`, Hilbert choice, and user constants `c`. -/
inductive ConstName : Type where
  /-- Polymorphic equality constant `=` of type `α → α → bool`. -/
  | eq
  /-- Hilbert choice operator `@` of type `(α → bool) → α`. -/
  | choice
  /-- User-defined term constant `c`. -/
  | custom (name : String)
  deriving DecidableEq

/-- Polymorphic HOL terms `M, N ::= x | λ x : A. M | M N | c` (`main.tex:1135`). -/
inductive Tm : Type where
  /-- Term variable `x`. -/
  | var (x : VarId)
  /-- Term constant `c` instantiated at type `ty`. -/
  | const (c : ConstName) (ty : Ty)
  /-- Lambda abstraction `λ x : ty. body`. -/
  | abs (x : VarId) (ty : Ty) (body : Tm)
  /-- Function application `fn arg`. -/
  | app (fn arg : Tm)
  deriving DecidableEq

/-- Polymorphic equality term `s =_A t` (`(= : A → A → bool) s t`). -/
abbrev Tm.eqTm (A : Ty) (s t : Tm) : Tm :=
  .app (.app (.const .eq (Ty.eqTy A)) s) t

/-- Structural size of a HOL term, used for well-founded recursion in capture-avoiding
substitution. -/
@[expose] def Tm.size : Tm → Nat
  | .var _ => 1
  | .const _ _ => 1
  | .abs _ _ body => 1 + body.size
  | .app f a => 1 + f.size + a.size

/-- Free term variables of a HOL term. -/
def Tm.fv : Tm → Finset VarId
  | .var x => {x}
  | .const _ _ => ∅
  | .abs x _ body => body.fv.erase x
  | .app f a => f.fv ∪ a.fv

@[simp] theorem Tm.fv_var (x : VarId) : (Tm.var x).fv = {x} := by rw [Tm.fv]

@[simp] theorem Tm.fv_const (c : ConstName) (A : Ty) : (Tm.const c A).fv = ∅ := by rw [Tm.fv]

@[simp] theorem Tm.fv_abs (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).fv = body.fv.erase x := by rw [Tm.fv]

@[simp] theorem Tm.fv_app (f a : Tm) : (Tm.app f a).fv = f.fv ∪ a.fv := by rw [Tm.fv]

theorem Tm.fv_eqTm (A : Ty) (s t : Tm) : (Tm.eqTm A s t).fv = s.fv ∪ t.fv := by
  simp [Tm.eqTm]

/-- All variable identifiers occurring (free or bound) in a HOL term. -/
def Tm.allVars : Tm → Finset VarId
  | .var x => {x}
  | .const _ _ => ∅
  | .abs x _ body => insert x body.allVars
  | .app f a => f.allVars ∪ a.allVars

@[simp] theorem Tm.allVars_var (x : VarId) : (Tm.var x).allVars = {x} := by rw [Tm.allVars]

@[simp] theorem Tm.allVars_const (c : ConstName) (A : Ty) : (Tm.const c A).allVars = ∅ := by
  rw [Tm.allVars]

@[simp] theorem Tm.allVars_abs (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).allVars = insert x body.allVars := by rw [Tm.allVars]

@[simp] theorem Tm.allVars_app (f a : Tm) : (Tm.app f a).allVars = f.allVars ∪ a.allVars := by
  rw [Tm.allVars]

/-- Upper bound on all variable identifiers occurring in a HOL term. -/
def Tm.maxVar : Tm → Nat
  | .var x => x
  | .const _ _ => 0
  | .abs x _ body => max x body.maxVar
  | .app f a => max f.maxVar a.maxVar

theorem Tm.le_maxVar_of_mem_allVars {t : Tm} {x : VarId} (hx : x ∈ t.allVars) :
    x ≤ t.maxVar := by
  induction t with
  | var y =>
    simp only [Tm.allVars, Finset.mem_singleton] at hx
    subst hx
    simp [Tm.maxVar]
  | const _ _ => simp [Tm.allVars] at hx
  | abs y _ body ih =>
    simp only [Tm.allVars, Finset.mem_insert] at hx
    simp only [Tm.maxVar]
    rcases hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
  | app f a ihf iha =>
    simp only [Tm.allVars, Finset.mem_union] at hx
    simp only [Tm.maxVar]
    rcases hx with h | h
    · exact le_trans (ihf h) (le_max_left _ _)
    · exact le_trans (iha h) (le_max_right _ _)

theorem Tm.fv_subset_allVars (t : Tm) : t.fv ⊆ t.allVars := by
  induction t with
  | var x =>
    simp only [Tm.fv_var, Tm.allVars]
    exact Finset.Subset.rfl
  | const _ _ =>
    simp only [Tm.fv_const, Tm.allVars]
    exact Finset.Subset.rfl
  | abs x _ body ih =>
    intro y hy
    simp only [Tm.fv_abs, Finset.mem_erase] at hy
    simp only [Tm.allVars]
    exact Finset.mem_insert_of_mem (ih hy.2)
  | app f a ihf iha =>
    intro y hy
    simp only [Tm.fv_app, Finset.mem_union] at hy
    simp only [Tm.allVars]
    rcases hy with h | h
    · exact Finset.mem_union_left _ (ihf h)
    · exact Finset.mem_union_right _ (iha h)

theorem Tm.not_mem_allVars_of_gt_maxVar {t : Tm} {x : VarId} (h : t.maxVar < x) :
    x ∉ t.allVars := fun hmem => absurd (Tm.le_maxVar_of_mem_allVars hmem) (not_le_of_gt h)

/-- Whether a HOL term uses the Hilbert choice constant `ConstName.choice` (§3, `main.tex:1182`). -/
def Tm.usesChoice : Tm → Bool
  | .var _ => false
  | .const c _ => c == .choice
  | .abs _ _ body => body.usesChoice
  | .app f a => f.usesChoice || a.usesChoice

@[simp] theorem Tm.usesChoice_var (x : VarId) : (Tm.var x).usesChoice = false := by
  rw [Tm.usesChoice]

@[simp] theorem Tm.usesChoice_const_eq (A : Ty) : (Tm.const .eq A).usesChoice = false := by
  simp [Tm.usesChoice]

@[simp] theorem Tm.usesChoice_const_choice (A : Ty) :
    (Tm.const .choice A).usesChoice = true := by
  simp [Tm.usesChoice]

@[simp] theorem Tm.usesChoice_const_custom (name : String) (A : Ty) :
    (Tm.const (.custom name) A).usesChoice = false := by
  simp [Tm.usesChoice]

@[simp] theorem Tm.usesChoice_abs (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).usesChoice = body.usesChoice := by
  rw [Tm.usesChoice]

@[simp] theorem Tm.usesChoice_app (f a : Tm) :
    (Tm.app f a).usesChoice = (f.usesChoice || a.usesChoice) := by
  rw [Tm.usesChoice]

theorem Tm.usesChoice_eqTm (A : Ty) (s t : Tm) :
    (Tm.eqTm A s t).usesChoice = (s.usesChoice || t.usesChoice) := by
  simp [Tm.eqTm]

/-- Type substitution inside a HOL term (replacing type variables inside constant instances and
binder annotations without altering term variable names). -/
def Tm.substTy (θ : List (TyVar × Ty)) : Tm → Tm
  | .var x => .var x
  | .const c A => .const c (A.subst θ)
  | .abs x A body => .abs x (A.subst θ) (body.substTy θ)
  | .app f a => .app (f.substTy θ) (a.substTy θ)

@[simp] theorem Tm.substTy_var (θ : List (TyVar × Ty)) (x : VarId) :
    (Tm.var x).substTy θ = .var x := by rw [Tm.substTy]

@[simp] theorem Tm.substTy_const (θ : List (TyVar × Ty)) (c : ConstName) (A : Ty) :
    (Tm.const c A).substTy θ = .const c (A.subst θ) := by rw [Tm.substTy]

@[simp] theorem Tm.substTy_abs (θ : List (TyVar × Ty)) (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).substTy θ = .abs x (A.subst θ) (body.substTy θ) := by rw [Tm.substTy]

@[simp] theorem Tm.substTy_app (θ : List (TyVar × Ty)) (f a : Tm) :
    (Tm.app f a).substTy θ = .app (f.substTy θ) (a.substTy θ) := by rw [Tm.substTy]

theorem Tm.substTy_eqTm (θ : List (TyVar × Ty)) (A : Ty) (s t : Tm) :
    (Tm.eqTm A s t).substTy θ = Tm.eqTm (A.subst θ) (s.substTy θ) (t.substTy θ) := by
  simp [Tm.eqTm]

@[simp] theorem Tm.substTy_nil (t : Tm) : t.substTy [] = t := by
  induction t with
  | var _ => simp
  | const _ _ => simp
  | abs _ _ _ ih => simp [ih]
  | app _ _ ihf iha => simp [ihf, iha]

@[simp] theorem Tm.fv_substTy (θ : List (TyVar × Ty)) (t : Tm) :
    (t.substTy θ).fv = t.fv := by
  induction t with
  | var _ => simp
  | const _ _ => simp
  | abs _ _ _ ih => simp [ih]
  | app _ _ ihf iha => simp [ihf, iha]

@[simp] theorem Tm.usesChoice_substTy (θ : List (TyVar × Ty)) (t : Tm) :
    (t.substTy θ).usesChoice = t.usesChoice := by
  induction t with
  | var _ => simp
  | const c _ => cases c <;> simp
  | abs _ _ _ ih => simp [ih]
  | app _ _ ihf iha => simp [ihf, iha]

/-- Rename free occurrences of variable `x` to `y` in a HOL term (used internally with fresh `y`
during capture-avoiding substitution). -/
def Tm.renameVar (x y : VarId) : Tm → Tm
  | .var z => if z == x then .var y else .var z
  | .const c A => .const c A
  | .abs z A body => if z == x then .abs z A body else .abs z A (body.renameVar x y)
  | .app f a => .app (f.renameVar x y) (a.renameVar x y)

@[simp] theorem Tm.renameVar_var (x y z : VarId) :
    (Tm.var z).renameVar x y = if z == x then .var y else .var z := by rw [Tm.renameVar]

@[simp] theorem Tm.renameVar_const (x y : VarId) (c : ConstName) (A : Ty) :
    (Tm.const c A).renameVar x y = .const c A := by rw [Tm.renameVar]

@[simp] theorem Tm.renameVar_abs (x y z : VarId) (A : Ty) (body : Tm) :
    (Tm.abs z A body).renameVar x y =
      if z == x then .abs z A body else .abs z A (body.renameVar x y) := by rw [Tm.renameVar]

@[simp] theorem Tm.renameVar_app (x y : VarId) (f a : Tm) :
    (Tm.app f a).renameVar x y = .app (f.renameVar x y) (a.renameVar x y) := by rw [Tm.renameVar]

@[simp] theorem Tm.size_renameVar (x y : VarId) (t : Tm) :
    (t.renameVar x y).size = t.size := by
  induction t with
  | var z =>
    simp only [Tm.renameVar]
    split <;> rfl
  | const _ _ => rfl
  | abs z A body ih =>
    simp only [Tm.renameVar]
    split <;> simp [Tm.size, ih]
  | app f a ihf iha => simp [Tm.renameVar, Tm.size, ihf, iha]

@[simp] theorem Tm.usesChoice_renameVar (x y : VarId) (t : Tm) :
    (t.renameVar x y).usesChoice = t.usesChoice := by
  induction t with
  | var z =>
    simp only [Tm.renameVar]
    split <;> simp
  | const _ _ => simp [Tm.renameVar]
  | abs z A body ih =>
    simp only [Tm.renameVar]
    split <;> simp [ih]
  | app f a ihf iha => simp [Tm.renameVar, ihf, iha]

theorem Tm.renameVar_eq_of_not_mem_fv {x y : VarId} {t : Tm} (hx : x ∉ t.fv) :
    t.renameVar x y = t := by
  induction t with
  | var z =>
    simp only [Tm.fv_var, Finset.mem_singleton] at hx
    simp [Tm.renameVar, Ne.symm hx]
  | const _ _ => simp [Tm.renameVar]
  | abs z A body ih =>
    simp only [Tm.fv_abs, Finset.mem_erase, not_and_or, not_not] at hx
    simp only [Tm.renameVar]
    by_cases hzx : z = x
    · simp [hzx]
    · simp only [beq_iff_eq, hzx, ↓reduceIte]
      have hxb : x ∉ body.fv := by
        rcases hx with h | h
        · exact absurd h.symm hzx
        · exact h
      rw [ih hxb]
  | app f a ihf iha =>
    simp only [Tm.fv_app, Finset.mem_union, not_or] at hx
    simp [Tm.renameVar, ihf hx.1, iha hx.2]

theorem Tm.mem_fv_renameVar {x y z : VarId} {t : Tm} (hz : z ∈ (t.renameVar x y).fv) :
    (z = y ∧ x ∈ t.fv) ∨ (z ≠ x ∧ z ∈ t.fv) := by
  induction t with
  | var w =>
    simp only [Tm.renameVar] at hz
    by_cases hwx : w = x
    · subst hwx
      simp only [beq_self_eq_true, ↓reduceIte, Tm.fv_var, Finset.mem_singleton] at hz
      exact Or.inl ⟨hz, Finset.mem_singleton_self _⟩
    · simp only [beq_iff_eq, hwx, ↓reduceIte, Tm.fv_var, Finset.mem_singleton] at hz
      subst hz
      exact Or.inr ⟨hwx, Finset.mem_singleton_self _⟩
  | const _ _ => simp [Tm.renameVar] at hz
  | abs w A body ih =>
    simp only [Tm.renameVar] at hz
    by_cases hwx : w = x
    · subst hwx
      simp only [beq_self_eq_true, ↓reduceIte, Tm.fv_abs, Finset.mem_erase] at hz
      exact Or.inr ⟨hz.1, Finset.mem_erase.mpr hz⟩
    · simp only [beq_iff_eq, hwx, ↓reduceIte, Tm.fv_abs, Finset.mem_erase] at hz
      rcases ih hz.2 with ⟨rfl, hxb⟩ | ⟨hzx, hzb⟩
      · exact Or.inl ⟨rfl, Finset.mem_erase.mpr ⟨Ne.symm hwx, hxb⟩⟩
      · exact Or.inr ⟨hzx, Finset.mem_erase.mpr ⟨hz.1, hzb⟩⟩
  | app f a ihf iha =>
    simp only [Tm.renameVar, Tm.fv_app, Finset.mem_union] at hz
    rcases hz with h | h
    · rcases ihf h with ⟨rfl, hxf⟩ | ⟨hzx, hzf⟩
      · exact Or.inl ⟨rfl, Finset.mem_union_left _ hxf⟩
      · exact Or.inr ⟨hzx, Finset.mem_union_left _ hzf⟩
    · rcases iha h with ⟨rfl, hxa⟩ | ⟨hzx, hza⟩
      · exact Or.inl ⟨rfl, Finset.mem_union_right _ hxa⟩
      · exact Or.inr ⟨hzx, Finset.mem_union_right _ hza⟩

/-- Maximum variable identifier occurring across all keys and RHS terms of a term substitution
list. -/
def tmMapMaxVar : List (VarId × Tm) → Nat
  | [] => 0
  | (k, u) :: rest => max k (max u.maxVar (tmMapMaxVar rest))

theorem le_tmMapMaxVar_of_mem {ρ : List (VarId × Tm)} {x : VarId} {u : Tm}
    (h : (x, u) ∈ ρ) : u.maxVar ≤ tmMapMaxVar ρ := by
  induction ρ with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases List.mem_cons.mp h with hhd | htl
    · injection hhd with _ hvu
      subst hvu
      simp only [tmMapMaxVar]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · simp only [tmMapMaxVar]
      exact le_trans (ih htl) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem key_le_tmMapMaxVar_of_mem {ρ : List (VarId × Tm)} {x : VarId} {u : Tm}
    (h : (x, u) ∈ ρ) : x ≤ tmMapMaxVar ρ := by
  induction ρ with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    rcases List.mem_cons.mp h with hhd | htl
    · injection hhd with hkx _
      subst hkx
      simp only [tmMapMaxVar]
      exact le_max_left _ _
    · simp only [tmMapMaxVar]
      exact le_trans (ih htl) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Whether variable `x` is potentially captured by substituting `ρ` inside a term with free
variables `fvs`. -/
def capturedBy (x : VarId) (fvs : Finset VarId) (ρ : List (VarId × Tm)) : Bool :=
  ρ.any fun p => decide (p.1 ∈ fvs) && decide (x ∈ p.2.fv)

/-- Witness lemma for `capturedBy` returning `true`. -/
theorem capturedBy_eq_true_of_mem {x y : VarId} {u : Tm} {fvs : Finset VarId}
    {ρ : List (VarId × Tm)} (hmem : (y, u) ∈ ρ) (hy : y ∈ fvs) (hx : x ∈ u.fv) :
    capturedBy x fvs ρ = true := by
  simp only [capturedBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨(y, u), hmem, hy, hx⟩

/-- Capture-avoiding simultaneous term substitution `t[ρ]` on HOL terms. -/
def Tm.substTm (ρ : List (VarId × Tm)) (t : Tm) : Tm :=
  match t with
  | .var x => (ρ.lookup x).getD (.var x)
  | .const c A => .const c A
  | .app f a => .app (f.substTm ρ) (a.substTm ρ)
  | .abs x A body =>
    let ρ' := ρ.filter (fun p => p.1 != x)
    if capturedBy x (body.fv.erase x) ρ' then
      let x' := 1 + max body.maxVar (tmMapMaxVar ρ')
      .abs x' A ((body.renameVar x x').substTm ρ')
    else
      .abs x A (body.substTm ρ')
termination_by t.size
decreasing_by
  · simp [Tm.size]; omega
  · simp [Tm.size]; omega
  · simp [Tm.size]
  · simp [Tm.size]

@[simp] theorem Tm.substTm_var (ρ : List (VarId × Tm)) (x : VarId) :
    (Tm.var x).substTm ρ = (ρ.lookup x).getD (.var x) := by
  rw [Tm.substTm.eq_def]

@[simp] theorem Tm.substTm_const (ρ : List (VarId × Tm)) (c : ConstName) (A : Ty) :
    (Tm.const c A).substTm ρ = .const c A := by
  rw [Tm.substTm.eq_def]

@[simp] theorem Tm.substTm_app (ρ : List (VarId × Tm)) (f a : Tm) :
    (Tm.app f a).substTm ρ = .app (f.substTm ρ) (a.substTm ρ) := by
  rw [Tm.substTm.eq_def]

theorem Tm.substTm_eqTm (ρ : List (VarId × Tm)) (A : Ty) (s t : Tm) :
    (Tm.eqTm A s t).substTm ρ = Tm.eqTm A (s.substTm ρ) (t.substTm ρ) := by
  simp [Tm.eqTm]

/-- Unfolding equation for `Tm.substTm` on a lambda abstraction. -/
theorem Tm.substTm_abs (ρ : List (VarId × Tm)) (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).substTm ρ =
      let ρ' := ρ.filter (fun p => p.1 != x)
      if capturedBy x (body.fv.erase x) ρ' then
        let x' := 1 + max body.maxVar (tmMapMaxVar ρ')
        .abs x' A ((body.renameVar x x').substTm ρ')
      else
        .abs x A (body.substTm ρ') := by
  rw [Tm.substTm.eq_def]

@[simp] theorem Tm.substTm_nil (t : Tm) : t.substTm [] = t := by
  induction t with
  | var x => simp [List.lookup]
  | const c A => simp
  | app f a ihf iha => simp [ihf, iha]
  | abs x A body ih =>
    rw [Tm.substTm.eq_def]
    simp [capturedBy, ih]

/-- Simultaneous HOL substitution `σ = (θ, ρ)` (type instantiation followed by capture-avoiding
term instantiation), matching OpenTheory's `subst σ` rule (`main.tex:778`). -/
@[ext] structure Subst : Type where
  /-- Type-variable substitution map. -/
  tyMap : List (TyVar × Ty)
  /-- Term-variable substitution map (typed after applying `tyMap`). -/
  tmMap : List (VarId × Tm)
  deriving DecidableEq

/-- Identity substitution leaving all types and terms unchanged. -/
@[expose] def Subst.id : Subst := ⟨[], []⟩

/-- Apply a simultaneous HOL substitution `σ` to a term. -/
@[expose] def Tm.subst (σ : Subst) (t : Tm) : Tm :=
  (t.substTy σ.tyMap).substTm σ.tmMap

/-- Single-variable capture-avoiding substitution `t[u/v]` (used in `betaConv`,
`main.tex:785`). -/
@[expose] def Tm.substSingle (t : Tm) (v : VarId) (u : Tm) : Tm :=
  t.substTm [(v, u)]

@[simp] theorem Tm.subst_id (t : Tm) : t.subst Subst.id = t := by
  simp [Tm.subst, Subst.id]

theorem Tm.subst_eqTm (σ : Subst) (A : Ty) (s t : Tm) :
    (Tm.eqTm A s t).subst σ = Tm.eqTm (A.subst σ.tyMap) (s.subst σ) (t.subst σ) := by
  simp [Tm.subst]

@[simp] theorem Tm.substSingle_var_self (v : VarId) (u : Tm) :
    (Tm.var v).substSingle v u = u := by
  simp [Tm.substSingle, List.lookup]

theorem Tm.substSingle_var_ne {v x : VarId} (h : x ≠ v) (u : Tm) :
    (Tm.var x).substSingle v u = .var x := by
  have hne : (x == v) = false := beq_false_of_ne h
  simp [Tm.substSingle, List.lookup, hne]

@[simp] theorem Tm.substSingle_const (v : VarId) (u : Tm) (c : ConstName) (A : Ty) :
    (Tm.const c A).substSingle v u = .const c A := by
  simp [Tm.substSingle]

@[simp] theorem Tm.substSingle_app (v : VarId) (u f a : Tm) :
    (Tm.app f a).substSingle v u = .app (f.substSingle v u) (a.substSingle v u) := by
  simp [Tm.substSingle]

theorem Tm.substSingle_eqTm (v : VarId) (u : Tm) (A : Ty) (s t : Tm) :
    (Tm.eqTm A s t).substSingle v u = Tm.eqTm A (s.substSingle v u) (t.substSingle v u) := by
  simp [Tm.substSingle]

/-- Substituting a variable for itself is syntactically the identity on every HOL term. -/
theorem Tm.substSingle_var_self_id (v : VarId) (t : Tm) :
    t.substSingle v (.var v) = t := by
  induction t with
  | var x =>
    by_cases h : x = v
    · subst h; simp
    · exact Tm.substSingle_var_ne h (.var v)
  | const c A => simp
  | app f a ihf iha => simp [ihf, iha]
  | abs x A body ih =>
    simp only [Tm.substSingle] at ih ⊢
    rw [Tm.substTm.eq_def]
    by_cases hxv : v = x
    · subst hxv
      simp [capturedBy]
    · have hfilt : List.filter (fun p : VarId × Tm => p.1 != x) [(v, .var v)] = [(v, .var v)] := by
        simp [hxv]
      have hcap : capturedBy x (body.fv.erase x) [(v, .var v)] = false := by
        simp [capturedBy, Ne.symm hxv]
      dsimp only
      rw [hfilt, hcap]
      simp [ih]

/-- Substituting for a variable not free in `t` leaves `t` unchanged. -/
theorem Tm.substSingle_eq_of_not_mem_fv {v : VarId} {u t : Tm} (hv : v ∉ t.fv) :
    t.substSingle v u = t := by
  induction t with
  | var x =>
    simp only [Tm.fv_var, Finset.mem_singleton] at hv
    exact Tm.substSingle_var_ne (Ne.symm hv) u
  | const _ _ => simp
  | app f a ihf iha =>
    simp only [Tm.fv_app, Finset.mem_union, not_or] at hv
    simp [ihf hv.1, iha hv.2]
  | abs x A body ih =>
    simp only [Tm.fv_abs, Finset.mem_erase, not_and_or, not_not] at hv
    simp only [Tm.substSingle] at ih ⊢
    rw [Tm.substTm.eq_def]
    by_cases hxv : v = x
    · subst hxv
      simp [capturedBy]
    · have hvb : v ∉ body.fv := by
        rcases hv with h | h
        · exact absurd h hxv
        · exact h
      have hfilt : List.filter (fun p : VarId × Tm => p.1 != x) [(v, u)] = [(v, u)] := by
        simp [hxv]
      have hcap : capturedBy x (body.fv.erase x) [(v, u)] = false := by
        simp [capturedBy, hvb]
      dsimp only
      rw [hfilt, hcap]
      simp [ih hvb]

/-- Term typing context mapping free term variables to their HOL types. -/
abbrev TyCtx : Type := VarId → Option Ty

/-- Empty term typing context. -/
@[expose] def TyCtx.empty : TyCtx := fun _ => none

/-- Extend a typing context by binding `x` to type `A`. -/
@[expose] def TyCtx.extend (ctx : TyCtx) (x : VarId) (A : Ty) : TyCtx :=
  fun y => if y = x then some A else ctx y

/-- Apply a type substitution `θ` pointwise across a typing context. -/
@[expose] def TyCtx.subst (θ : List (TyVar × Ty)) (ctx : TyCtx) : TyCtx :=
  fun x => (ctx x).map (Ty.subst θ)

/-- Context inclusion: every binding in `ctx₁` also holds in `ctx₂`. -/
@[expose] def TyCtx.Sub (ctx₁ ctx₂ : TyCtx) : Prop :=
  ∀ x A, ctx₁ x = some A → ctx₂ x = some A

@[simp] theorem TyCtx.extend_self (ctx : TyCtx) (x : VarId) (A : Ty) :
    TyCtx.extend ctx x A x = some A := by
  simp [TyCtx.extend]

theorem TyCtx.extend_ne (ctx : TyCtx) {x y : VarId} (A : Ty) (h : y ≠ x) :
    TyCtx.extend ctx x A y = ctx y := by
  simp [TyCtx.extend, h]

theorem TyCtx.sub_refl (ctx : TyCtx) : TyCtx.Sub ctx ctx := fun _ _ h => h

theorem TyCtx.sub_extend {ctx₁ ctx₂ : TyCtx} (h : TyCtx.Sub ctx₁ ctx₂) (x : VarId) (A : Ty) :
    TyCtx.Sub (TyCtx.extend ctx₁ x A) (TyCtx.extend ctx₂ x A) := by
  intro y B hy
  by_cases hyx : y = x
  · subst hyx
    simpa [TyCtx.extend] using hy
  · simp only [TyCtx.extend, hyx, ↓reduceIte] at hy ⊢
    exact h y B hy

theorem TyCtx.subst_extend (θ : List (TyVar × Ty)) (ctx : TyCtx) (x : VarId) (A : Ty) :
    TyCtx.subst θ (TyCtx.extend ctx x A) = TyCtx.extend (TyCtx.subst θ ctx) x (A.subst θ) := by
  funext y
  by_cases hyx : y = x
  · subst hyx; simp [TyCtx.subst, TyCtx.extend]
  · simp [TyCtx.subst, TyCtx.extend, hyx]

/-- Constant definition entry `c = rhs` introduced by `defineConst` (`main.tex:801`). -/
@[ext] structure ConstDef : Type where
  /-- Name of the newly defined constant. -/
  name : String
  /-- Type of the constant and its defining closed term. -/
  ty : Ty
  /-- Closed defining term `t`. -/
  rhs : Tm
  deriving DecidableEq

/-- Type-operator definition entry introduced by `defineTypeOp` (`main.tex:793, 833`). -/
@[ext] structure TypeOpDef : Type where
  /-- Name of the new type operator `n`. -/
  opName : String
  /-- Type parameters `vs` of the new type operator. -/
  tyParams : List TyVar
  /-- Name of the abstraction constant `abs : repTy → opName(vs)`. -/
  absName : String
  /-- Name of the representation constant `rep : opName(vs) → repTy`. -/
  repName : String
  /-- Representing type `R` of the predicate `φ : R → bool`. -/
  repTy : Ty
  /-- Closed predicate term `φ : repTy → bool`. -/
  pred : Tm
  deriving DecidableEq

/-- The newly defined type `opName(vs)` associated with a `TypeOpDef`. -/
abbrev TypeOpDef.newTy (d : TypeOpDef) : Ty :=
  .app (.custom d.opName d.tyParams.length) (d.tyParams.map Ty.var)

/-- Type of the abstraction constant `abs : repTy → newTy`. -/
abbrev TypeOpDef.absTy (d : TypeOpDef) : Ty :=
  Ty.arrow d.repTy d.newTy

/-- Type of the representation constant `rep : newTy → repTy`. -/
abbrev TypeOpDef.repTyFn (d : TypeOpDef) : Ty :=
  Ty.arrow d.newTy d.repTy

/-- A HOL / OpenTheory signature specifying declared custom constants, constant definitions, and
type-operator definitions. -/
@[ext] structure Signature : Type where
  /-- Declared custom constants with their polymorphic type schemes. -/
  consts : List (String × Ty)
  /-- Constant definitions `c = rhs` registered via `defineConst`. -/
  constDefs : List ConstDef
  /-- Type-operator definitions registered via `defineTypeOp`. -/
  typeOpDefs : List TypeOpDef
  deriving DecidableEq

/-- Minimal base HOL signature with no custom constants or definitions (containing only built-in
polymorphic equality `=` and Hilbert choice). -/
@[expose] def Signature.base : Signature := ⟨[], [], []⟩

/-- Check whether `A` is a valid type instance of constant `c` in signature `sig`. -/
@[expose] def Signature.HasConstType (sig : Signature) : ConstName → Ty → Prop
  | .eq, A => ∃ B, B.WellFormed ∧ A = Ty.eqTy B
  | .choice, A => ∃ B, B.WellFormed ∧ A = Ty.choiceTy B
  | .custom name, A =>
      A.WellFormed ∧
      ((∃ S θ, (name, S) ∈ sig.consts ∧ TySubstWF θ ∧ A = S.subst θ) ∨
       (∃ d ∈ sig.constDefs, d.name = name ∧ ∃ θ, TySubstWF θ ∧ A = d.ty.subst θ) ∨
       (∃ d ∈ sig.typeOpDefs,
          (d.absName = name ∧ ∃ θ, TySubstWF θ ∧ A = d.absTy.subst θ) ∨
          (d.repName = name ∧ ∃ θ, TySubstWF θ ∧ A = d.repTyFn.subst θ)))

private theorem Ty.subst_subst_aux (θ₁ θ₂ : List (TyVar × Ty)) (A : Ty) :
    (A.subst θ₁).subst θ₂ =
      A.subst (θ₁.map (fun p => (p.1, p.2.subst θ₂)) ++ θ₂) := by
  refine Ty.ind (P := fun T =>
    (T.subst θ₁).subst θ₂ = T.subst (θ₁.map (fun p => (p.1, p.2.subst θ₂)) ++ θ₂)) ?_ ?_ A
  · intro α
    simp only [Ty.subst_var]
    induction θ₁ with
    | nil => simp [List.lookup]
    | cons hd tl ih =>
      simp only [List.lookup, List.map_cons, List.cons_append]
      split
      · simp
      · exact ih
  · intro op args ih
    simp only [Ty.subst_app, List.map_map, Ty.app.injEq, true_and]
    exact List.map_congr_left (fun x hx => ih x hx)

private theorem tySubstWF_comp {θ₁ θ₂ : List (TyVar × Ty)}
    (h₁ : TySubstWF θ₁) (h₂ : TySubstWF θ₂) :
    TySubstWF (θ₁.map (fun p => (p.1, p.2.subst θ₂)) ++ θ₂) := by
  intro p hp
  rcases List.mem_append.mp hp with hmap | hmem
  · rcases List.mem_map.mp hmap with ⟨q, hq, rfl⟩
    exact (h₁ q hq).subst h₂
  · exact h₂ p hmem

/-- Constant typing is closed under well-formed type substitution. -/
theorem Signature.HasConstType.subst {sig : Signature} {c : ConstName} {A : Ty}
    {θ : List (TyVar × Ty)} (hθ : TySubstWF θ) (hc : sig.HasConstType c A) :
    sig.HasConstType c (A.subst θ) := by
  cases c with
  | eq =>
    rcases hc with ⟨B, hB, rfl⟩
    exact ⟨B.subst θ, hB.subst hθ, by simp⟩
  | choice =>
    rcases hc with ⟨B, hB, rfl⟩
    exact ⟨B.subst θ, hB.subst hθ, by simp⟩
  | custom name =>
    rcases hc with ⟨hAwf, hcases⟩
    refine ⟨hAwf.subst hθ, ?_⟩
    rcases hcases with ⟨S, θ₁, hmem, hθ₁, rfl⟩ | ⟨d, hd, hname, θ₁, hθ₁, rfl⟩ |
        ⟨d, hd, ⟨hname, θ₁, hθ₁, rfl⟩ | ⟨hname, θ₁, hθ₁, rfl⟩⟩
    · left
      exact ⟨S, _, hmem, tySubstWF_comp hθ₁ hθ, Ty.subst_subst_aux θ₁ θ S⟩
    · right; left
      exact ⟨d, hd, hname, _, tySubstWF_comp hθ₁ hθ, Ty.subst_subst_aux θ₁ θ d.ty⟩
    · right; right
      exact ⟨d, hd, Or.inl ⟨hname, _, tySubstWF_comp hθ₁ hθ, Ty.subst_subst_aux θ₁ θ d.absTy⟩⟩
    · right; right
      exact ⟨d, hd, Or.inr ⟨hname, _, tySubstWF_comp hθ₁ hθ, Ty.subst_subst_aux θ₁ θ d.repTyFn⟩⟩

/-- Every valid constant type is arity-well-formed. -/
theorem Signature.HasConstType.wellFormed {sig : Signature} {c : ConstName} {A : Ty}
    (hc : sig.HasConstType c A) : A.WellFormed := by
  cases c with
  | eq =>
    rcases hc with ⟨B, hB, rfl⟩
    exact (Ty.wellFormed_eqTy B).trans hB
  | choice =>
    rcases hc with ⟨B, hB, rfl⟩
    exact (Ty.wellFormed_choiceTy B).trans hB
  | custom _ => exact hc.1

/-- Declarative HOL typing judgment `sig ; ctx ⊢ t : A`. -/
inductive HasType (sig : Signature) : TyCtx → Tm → Ty → Prop where
  /-- Typing rule for variables (`x : A`). -/
  | var {ctx : TyCtx} {x : VarId} {A : Ty} :
      ctx x = some A → A.WellFormed → HasType sig ctx (.var x) A
  /-- Typing rule for constants (`c : A`). -/
  | const {ctx : TyCtx} {c : ConstName} {A : Ty} :
      sig.HasConstType c A → HasType sig ctx (.const c A) A
  /-- Typing rule for lambda abstraction (`λ x : A. body : A → B`). -/
  | abs {ctx : TyCtx} {x : VarId} {A B : Ty} {body : Tm} :
      A.WellFormed → HasType sig (TyCtx.extend ctx x A) body B →
      HasType sig ctx (.abs x A body) (Ty.arrow A B)
  /-- Typing rule for function application (`f a : B`). -/
  | app {ctx : TyCtx} {f a : Tm} {A B : Ty} :
      HasType sig ctx f (Ty.arrow A B) → HasType sig ctx a A → HasType sig ctx (.app f a) B

/-- Every well-typed HOL term has an arity-well-formed type. -/
theorem HasType.wellFormed {sig : Signature} {ctx : TyCtx} {t : Tm} {A : Ty}
    (ht : HasType sig ctx t A) : A.WellFormed := by
  induction ht with
  | var _ hA => exact hA
  | const hc => exact hc.wellFormed
  | abs hA _ ih =>
    rw [Ty.WellFormed, Ty.wellFormed_arrow, hA, ih]
    rfl
  | app _ _ ihf _ =>
    rw [Ty.WellFormed, Ty.wellFormed_arrow, Bool.and_eq_true] at ihf
    exact ihf.2

/-- Uniqueness of types in polymorphic HOL (`HasType` is deterministic). -/
theorem HasType.unique {sig : Signature} {ctx : TyCtx} {t : Tm} {A B : Ty}
    (hA : HasType sig ctx t A) (hB : HasType sig ctx t B) : A = B := by
  induction hA generalizing B with
  | var hx _ =>
    cases hB with
    | var hx' _ => exact Option.some.inj (hx.symm.trans hx')
  | const _ =>
    cases hB with
    | const _ => rfl
  | abs _ _ ih =>
    cases hB with
    | abs _ hb' => rw [ih hb']
  | app _ _ ihf _ =>
    cases hB with
    | app hf' _ =>
      have heq := ihf hf'
      injection heq with _ hargs
      injection hargs with _ htail
      injection htail with hB'

/-- Derived typing rule for polymorphic equality `s =_A t : bool`. -/
theorem HasType.eqTm {sig : Signature} {ctx : TyCtx} {A : Ty} {s t : Tm}
    (hs : HasType sig ctx s A) (ht : HasType sig ctx t A) :
    HasType sig ctx (Tm.eqTm A s t) Ty.bool :=
  .app (.app (.const ⟨A, hs.wellFormed, rfl⟩) hs) ht

/-- Inversion lemma for typing an equality term `s =_A t`. -/
theorem HasType.eqTm_inv {sig : Signature} {ctx : TyCtx} {A B : Ty} {s t : Tm}
    (h : HasType sig ctx (Tm.eqTm A s t) B) :
    B = Ty.bool ∧ HasType sig ctx s A ∧ HasType sig ctx t A := by
  cases h with
  | app hf ht =>
    cases hf with
    | app heq hs =>
      cases heq with
      | const _ => exact ⟨rfl, hs, ht⟩

/-- Typing depends only on the bindings of free variables of the term. -/
theorem HasType.congr_ctx {sig : Signature} {ctx₁ ctx₂ : TyCtx} {t : Tm} {A : Ty}
    (h : HasType sig ctx₁ t A) (hagree : ∀ x ∈ t.fv, ctx₁ x = ctx₂ x) :
    HasType sig ctx₂ t A := by
  induction h generalizing ctx₂ with
  | var hx hA =>
    have hxeq := hagree _ (Finset.mem_singleton_self _)
    exact .var (hxeq.symm.trans hx) hA
  | const hc => exact .const hc
  | @abs _ x _ _ body hA _ ih =>
    refine .abs hA (ih ?_)
    intro y hy
    by_cases hyx : y = x
    · subst hyx; simp [TyCtx.extend]
    · simp only [TyCtx.extend, hyx, ↓reduceIte]
      exact hagree y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | app _ _ ihf iha =>
    exact .app
      (ihf fun x hx => hagree x (Finset.mem_union_left _ hx))
      (iha fun x hx => hagree x (Finset.mem_union_right _ hx))

/-- Context weakening for HOL typing. -/
theorem HasType.weakenCtx {sig : Signature} {ctx₁ ctx₂ : TyCtx} {t : Tm} {A : Ty}
    (h : HasType sig ctx₁ t A) (hsub : TyCtx.Sub ctx₁ ctx₂) : HasType sig ctx₂ t A := by
  induction h generalizing ctx₂ with
  | var hx hA => exact .var (hsub _ _ hx) hA
  | const hc => exact .const hc
  | abs hA _ ih => exact .abs hA (ih (TyCtx.sub_extend hsub _ _))
  | app _ _ ihf iha => exact .app (ihf hsub) (iha hsub)

/-- Renaming a free variable to a fresh identifier preserves typing. -/
theorem HasType.renameVar {sig : Signature} {ctx₁ ctx₂ : TyCtx} {x y : VarId} {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A) (hy : y ∉ t.allVars)
    (hmap : ∀ z ∈ t.fv, ctx₁ z = ctx₂ (if z = x then y else z)) :
    HasType sig ctx₂ (t.renameVar x y) A := by
  induction ht generalizing ctx₂ with
  | @var ctx z B hz hB =>
    have hzeq := hmap z (Finset.mem_singleton_self z)
    simp only [Tm.renameVar]
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte]
      simp only [↓reduceIte] at hzeq
      exact .var (hzeq.symm.trans hz) hB
    · simp only [beq_iff_eq, hzx, ↓reduceIte]
      simp only [hzx, ↓reduceIte] at hzeq
      exact .var (hzeq.symm.trans hz) hB
  | const hc => exact .const hc
  | @abs ctx z B C body hB hbody ih =>
    simp only [Tm.allVars, Finset.mem_insert, not_or] at hy
    simp only [Tm.renameVar]
    by_cases hzx : z = x
    · subst hzx
      simp only [beq_self_eq_true, ↓reduceIte]
      refine .abs hB (hbody.congr_ctx ?_)
      intro w hw
      by_cases hwz : w = z
      · subst hwz; simp [TyCtx.extend]
      · simp only [TyCtx.extend, hwz, ↓reduceIte]
        have hwm := hmap w (Finset.mem_erase.mpr ⟨hwz, hw⟩)
        simpa [hwz] using hwm
    · simp only [beq_iff_eq, hzx, ↓reduceIte]
      refine .abs hB (ih hy.2 ?_)
      intro w hw
      by_cases hwz : w = z
      · subst hwz
        have hwy : w ≠ x := hzx
        simp [TyCtx.extend, hwy]
      · simp only [TyCtx.extend, hwz, ↓reduceIte]
        have hwm := hmap w (Finset.mem_erase.mpr ⟨hwz, hw⟩)
        by_cases hwx : w = x
        · subst hwx
          simp only [↓reduceIte] at hwm ⊢
          have hyz : y ≠ z := hy.1
          simpa [TyCtx.extend, hyz] using hwm
        · simp only [hwx, ↓reduceIte] at hwm ⊢
          simpa [TyCtx.extend, hwz] using hwm
  | app _ _ ihf iha =>
    simp only [Tm.allVars, Finset.mem_union, not_or] at hy
    exact .app
      (ihf hy.1 fun z hz => hmap z (Finset.mem_union_left _ hz))
      (iha hy.2 fun z hz => hmap z (Finset.mem_union_right _ hz))

/-- Typing preservation under simultaneous type substitution. -/
theorem HasType.substTy {sig : Signature} {ctx : TyCtx} {θ : List (TyVar × Ty)} {t : Tm} {A : Ty}
    (hθ : TySubstWF θ) (ht : HasType sig ctx t A) :
    HasType sig (TyCtx.subst θ ctx) (t.substTy θ) (A.subst θ) := by
  induction ht with
  | var hx hA =>
    exact .var (by simp [TyCtx.subst, hx]) (hA.subst hθ)
  | const hc =>
    exact .const (hc.subst hθ)
  | abs hA _ ih =>
    simp only [Tm.substTy_abs, Ty.subst_arrow]
    rw [TyCtx.subst_extend] at ih
    exact .abs (hA.subst hθ) ih
  | app _ _ ihf iha =>
    simp only [Tm.substTy_app]
    simp only [Ty.subst_arrow] at ihf
    exact .app ihf iha

/-- Well-typedness of a term substitution map `ρ` from `ctx₁` into `ctx₂`. -/
@[expose] def TmSubstWT (sig : Signature) (ctx₁ ctx₂ : TyCtx) (ρ : List (VarId × Tm)) : Prop :=
  ∀ x A, ctx₁ x = some A → A.WellFormed →
    HasType sig ctx₂ ((ρ.lookup x).getD (.var x)) A

private theorem lookup_filter_ne (ρ : List (VarId × Tm)) (x y : VarId) (h : y ≠ x) :
    (ρ.filter (fun p => p.1 != x)).lookup y = ρ.lookup y := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      have hne : (y == k) = false := beq_false_of_ne h
      simp [List.lookup, hne, ih]
    · have hbne : (k != x) = true := bne_iff_ne.mpr hkx
      simp only [List.filter_cons, hbne, ↓reduceIte, List.lookup]
      by_cases hyk : y = k
      · subst hyk; simp
      · have hne : (y == k) = false := beq_false_of_ne hyk
        simp [hne, ih]

private theorem lookup_filter_eq (ρ : List (VarId × Tm)) (x : VarId) :
    (ρ.filter (fun p => p.1 != x)).lookup x = none := by
  induction ρ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      simp [ih]
    · have hbne : (k != x) = true := bne_iff_ne.mpr hkx
      have hne : (x == k) = false := beq_false_of_ne (Ne.symm hkx)
      simp [hbne, List.lookup, hne, ih]

/-- Typing preservation under capture-avoiding simultaneous term substitution. -/
theorem HasType.substTm {sig : Signature} {ctx₁ ctx₂ : TyCtx} {ρ : List (VarId × Tm)}
    {t : Tm} {A : Ty}
    (ht : HasType sig ctx₁ t A)
    (hρ : ∀ x ∈ t.fv, ∀ B, ctx₁ x = some B → B.WellFormed →
      HasType sig ctx₂ ((ρ.lookup x).getD (.var x)) B) :
    HasType sig ctx₂ (t.substTm ρ) A := by
  generalize hn : t.size = n
  induction n using Nat.strongRecOn generalizing t ctx₁ ctx₂ ρ A with
  | ind n ih =>
    cases ht with
    | @var _ x _ hx hA =>
      rw [Tm.substTm_var]
      exact hρ x (Finset.mem_singleton_self x) A hx hA
    | const hc =>
      rw [Tm.substTm_const]
      exact .const hc
    | @app _ f a B _ hf ha =>
      rw [Tm.substTm_app]
      have hfsize : f.size < n := by rw [← hn]; simp [Tm.size]; omega
      have hasize : a.size < n := by rw [← hn]; simp [Tm.size]; omega
      exact .app
        (ih f.size hfsize hf (fun x hx => hρ x (Finset.mem_union_left _ hx)) rfl)
        (ih a.size hasize ha (fun x hx => hρ x (Finset.mem_union_right _ hx)) rfl)
    | @abs _ x B C body hB hbody =>
      rw [Tm.substTm.eq_def]
      dsimp only
      set ρ' := ρ.filter (fun p => p.1 != x)
      have hbsize : body.size < n := by rw [← hn]; simp [Tm.size]
      split
      · set x' := 1 + max body.maxVar (tmMapMaxVar ρ')
        have hx'body : x' ∉ body.allVars :=
          Tm.not_mem_allVars_of_gt_maxVar (by omega)
        have hx'gt : tmMapMaxVar ρ' < x' := by omega
        have hbody' : HasType sig (TyCtx.extend ctx₁ x' B) (body.renameVar x x') C := by
          refine hbody.renameVar hx'body ?_
          intro z hz
          by_cases hzx : z = x
          · subst hzx; simp [TyCtx.extend]
          · have hzx' : z ≠ x' := fun heq =>
              hx'body (heq ▸ Tm.fv_subset_allVars body hz)
            simp [TyCtx.extend, hzx, hzx']
        refine .abs hB (ih (body.renameVar x x').size (by rw [Tm.size_renameVar]; exact hbsize)
          hbody' ?_ rfl)
        intro z hz D hD hDwf
        by_cases hzx' : z = x'
        · rw [hzx'] at hD ⊢
          simp only [TyCtx.extend_self, Option.some.injEq] at hD
          subst hD
          have hnone : ρ'.lookup x' = none := by
            cases hlook : ρ'.lookup x' with
            | none => rfl
            | some u =>
              have hmem := lookup_mem_of_eq_some hlook
              have hkle := key_le_tmMapMaxVar_of_mem hmem
              exact absurd hx'gt (Nat.not_lt_of_ge hkle)
          rw [hnone]
          exact .var (TyCtx.extend_self ctx₂ x' B) hB
        · simp only [TyCtx.extend_ne _ _ hzx'] at hD
          rcases Tm.mem_fv_renameVar hz with ⟨heq, _⟩ | ⟨hzx, hzb⟩
          · exact absurd heq hzx'
          have hlook := lookup_filter_ne ρ x z hzx
          rw [hlook]
          have hbase := hρ z (Finset.mem_erase.mpr ⟨hzx, hzb⟩) D hD hDwf
          refine hbase.congr_ctx ?_
          intro w hw
          have hwx' : w ≠ x' := by
            intro heq
            rw [heq] at hw
            cases hlu : ρ.lookup z with
            | none =>
              simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
              exact hzx' hw.symm
            | some u =>
              simp only [hlu, Option.getD_some] at hw
              have hmem : (z, u) ∈ ρ' := by
                rw [← hlook] at hlu
                exact lookup_mem_of_eq_some hlu
              have hle : u.maxVar ≤ tmMapMaxVar ρ' := le_tmMapMaxVar_of_mem hmem
              have hwle : x' ≤ u.maxVar := Tm.le_maxVar_of_mem_allVars (Tm.fv_subset_allVars u hw)
              omega
          simp [TyCtx.extend, hwx']
      · rename_i hnocap
        refine .abs hB (ih body.size hbsize hbody ?_ rfl)
        intro z hz D hD hDwf
        by_cases hzx : z = x
        · subst hzx
          simp only [TyCtx.extend_self, Option.some.injEq] at hD
          subst hD
          rw [lookup_filter_eq]
          exact .var (TyCtx.extend_self ctx₂ z B) hB
        · simp only [TyCtx.extend_ne _ _ hzx] at hD
          have hlook := lookup_filter_ne ρ x z hzx
          rw [hlook]
          have hbase := hρ z (Finset.mem_erase.mpr ⟨hzx, hz⟩) D hD hDwf
          refine hbase.congr_ctx ?_
          intro w hw
          have hwx : w ≠ x := by
            intro heq
            rw [heq] at hw
            cases hlu : ρ.lookup z with
            | none =>
              simp only [hlu, Option.getD_none, Tm.fv_var, Finset.mem_singleton] at hw
              exact hzx hw.symm
            | some u =>
              simp only [hlu, Option.getD_some] at hw
              have hmem : (z, u) ∈ ρ' := by
                rw [← hlook] at hlu
                exact lookup_mem_of_eq_some hlu
              have hcap : capturedBy x (body.fv.erase x) ρ' = true := by
                simp only [capturedBy, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨(z, u), hmem, Finset.mem_erase.mpr ⟨hzx, hz⟩, hw⟩
              exact hnocap hcap
          simp [TyCtx.extend, hwx]

/-- Typing preservation under single-variable substitution `t[u/v]`. -/
theorem HasType.substSingle {sig : Signature} {ctx : TyCtx} {v : VarId} {A B : Ty} {u t : Tm}
    (ht : HasType sig (TyCtx.extend ctx v A) t B) (hu : HasType sig ctx u A) :
    HasType sig ctx (t.substSingle v u) B := by
  refine ht.substTm ?_
  intro x _ C hx hCwf
  by_cases hxv : x = v
  · subst hxv
    simp only [TyCtx.extend_self, Option.some.injEq] at hx
    subst hx
    simpa [List.lookup] using hu
  · simp only [TyCtx.extend_ne _ _ hxv] at hx
    have hne : (x == v) = false := beq_false_of_ne hxv
    simp only [List.lookup, hne, Option.getD_none]
    exact .var hx hCwf

/-- Well-typedness of a simultaneous HOL substitution `σ = (θ, ρ)` from `ctx₁` to `ctx₂`. -/
@[expose] def Subst.WellTyped (sig : Signature) (ctx₁ ctx₂ : TyCtx) (σ : Subst) : Prop :=
  TySubstWF σ.tyMap ∧ TmSubstWT sig (TyCtx.subst σ.tyMap ctx₁) ctx₂ σ.tmMap

/-- Typing preservation under simultaneous HOL substitution `σ`. -/
theorem HasType.subst {sig : Signature} {ctx₁ ctx₂ : TyCtx} {σ : Subst} {t : Tm} {A : Ty}
    (hσ : σ.WellTyped sig ctx₁ ctx₂) (ht : HasType sig ctx₁ t A) :
    HasType sig ctx₂ (t.subst σ) (A.subst σ.tyMap) :=
  (ht.substTy hσ.1).substTm (fun x _ B hx hB => hσ.2 x B hx hB)

/-- If neither `t` nor any term in `ρ` uses Hilbert choice, neither does `t.substTm ρ`. -/
theorem Tm.usesChoice_substTm_eq_false {ρ : List (VarId × Tm)} {t : Tm}
    (ht : t.usesChoice = false) (hρ : ∀ p ∈ ρ, p.2.usesChoice = false) :
    (t.substTm ρ).usesChoice = false := by
  generalize hn : t.size = n
  induction n using Nat.strongRecOn generalizing t ρ with
  | ind n ih =>
    cases t with
    | var x =>
      rw [Tm.substTm_var]
      cases hlook : ρ.lookup x with
      | none => simp
      | some u => exact hρ (x, u) (lookup_mem_of_eq_some hlook)
    | const c A =>
      rw [Tm.substTm_const]
      exact ht
    | app f a =>
      rw [Tm.substTm_app, Tm.usesChoice_app]
      simp only [Tm.usesChoice_app, Bool.or_eq_false_iff] at ht
      have hf := ih f.size (by rw [← hn]; simp [Tm.size]; omega) ht.1 hρ rfl
      have ha := ih a.size (by rw [← hn]; simp [Tm.size]; omega) ht.2 hρ rfl
      simp [hf, ha]
    | abs x A body =>
      rw [Tm.substTm.eq_def]
      dsimp only
      simp only [Tm.usesChoice_abs] at ht
      have hρ' : ∀ p ∈ ρ.filter (fun p => p.1 != x), p.2.usesChoice = false :=
        fun p hp => hρ p (List.mem_of_mem_filter hp)
      have hbsize : body.size < n := by rw [← hn]; simp [Tm.size]
      split
      · rw [Tm.usesChoice_abs]
        exact ih (body.renameVar x _).size (by rw [Tm.size_renameVar]; exact hbsize)
          (by simpa using ht) hρ' rfl
      · rw [Tm.usesChoice_abs]
        exact ih body.size hbsize ht hρ' rfl

/-- Closed term typing predicate (empty term variable context). -/
@[expose] def Tm.hasTypeClosed (sig : Signature) (t : Tm) (A : Ty) : Prop :=
  HasType sig TyCtx.empty t A

/-! ### Semantic projection and characterization API lemmas -/

/-- Arity of the built-in boolean type operator. -/
@[simp] theorem TyOp.arity_bool : TyOp.bool.arity = 0 := rfl

/-- Arity of the built-in function-space type operator. -/
@[simp] theorem TyOp.arity_arrow : TyOp.arrow.arity = 2 := rfl

/-- Arity of a custom type operator. -/
@[simp] theorem TyOp.arity_custom (name : String) (arity : Nat) :
    (TyOp.custom name arity).arity = arity := rfl

/-- Characterization of well-formedness on function types `A → B`. -/
theorem Ty.wellFormed_arrow_iff {A B : Ty} :
    (Ty.arrow A B).WellFormed ↔ A.WellFormed ∧ B.WellFormed := by
  simp [Ty.WellFormed, Ty.wellFormed_arrow]

/-- Structural size of a variable term. -/
@[simp] theorem Tm.size_var (x : VarId) : (Tm.var x).size = 1 := rfl

/-- Structural size of a constant term. -/
@[simp] theorem Tm.size_const (c : ConstName) (A : Ty) : (Tm.const c A).size = 1 := rfl

/-- Structural size of a lambda abstraction. -/
@[simp] theorem Tm.size_abs (x : VarId) (A : Ty) (body : Tm) :
    (Tm.abs x A body).size = 1 + body.size := rfl

/-- Structural size of a function application. -/
@[simp] theorem Tm.size_app (f a : Tm) : (Tm.app f a).size = 1 + f.size + a.size := rfl

/-- Semantic characterization of simultaneous HOL substitution `Tm.subst`. -/
theorem Tm.subst_eq (σ : Subst) (t : Tm) :
    t.subst σ = (t.substTy σ.tyMap).substTm σ.tmMap := rfl

/-- Empty typing context maps every variable to `none`. -/
@[simp] theorem TyCtx.empty_apply (x : VarId) : TyCtx.empty x = none := rfl

/-- Pointwise evaluation of `TyCtx.extend`. -/
theorem TyCtx.extend_apply (ctx : TyCtx) (x y : VarId) (A : Ty) :
    ctx.extend x A y = if y = x then some A else ctx y := rfl

/-- `Signature.base` declares no custom constants. -/
@[simp] theorem Signature.base_consts : Signature.base.consts = [] := rfl

/-- `Signature.base` declares no constant definitions. -/
@[simp] theorem Signature.base_constDefs : Signature.base.constDefs = [] := rfl

/-- `Signature.base` declares no type-operator definitions. -/
@[simp] theorem Signature.base_typeOpDefs : Signature.base.typeOpDefs = [] := rfl

/-- The new type `d.newTy` declared by any `TypeOpDef` is arity-well-formed. -/
theorem TypeOpDef.newTy_wellFormed (d : TypeOpDef) : d.newTy.WellFormed := by
  rw [TypeOpDef.newTy, Ty.wellFormed_app_iff]
  refine ⟨by simp, ?_⟩
  intro A hA
  rcases List.mem_map.mp hA with ⟨α, _, rfl⟩
  exact Ty.wellFormed_var α

/-- The abstraction constant type `d.absTy` is well-formed whenever `d.repTy` is well-formed. -/
theorem TypeOpDef.absTy_wellFormed {d : TypeOpDef} (hR : d.repTy.WellFormed) :
    d.absTy.WellFormed :=
  Ty.wellFormed_arrow_iff.mpr ⟨hR, d.newTy_wellFormed⟩

/-- The representation constant type `d.repTyFn` is well-formed whenever `d.repTy` is
well-formed. -/
theorem TypeOpDef.repTyFn_wellFormed {d : TypeOpDef} (hR : d.repTy.WellFormed) :
    d.repTyFn.WellFormed :=
  Ty.wellFormed_arrow_iff.mpr ⟨d.newTy_wellFormed, hR⟩

/-- Typing inversion for polymorphic equality terms `Tm.eqTm A s t` including `A.WellFormed`. -/
theorem HasType.eqTm_inv_wf {sig : Signature} {ctx : TyCtx} {A B : Ty} {s t : Tm}
    (h : HasType sig ctx (Tm.eqTm A s t) B) :
    B = Ty.bool ∧ A.WellFormed ∧ HasType sig ctx s A ∧ HasType sig ctx t A := by
  rcases h.eqTm_inv with ⟨rfl, hs, ht⟩
  exact ⟨rfl, hs.wellFormed, hs, ht⟩

end Papers.arxiv_2412_20947
