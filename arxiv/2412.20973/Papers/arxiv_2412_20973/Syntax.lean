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

public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.GetD

/-!
# Polymorphic Higher-Order Logic Syntax and Connective Definitions

Formalization of the syntax, typing judgment, locally nameless capture-avoiding substitution,
type instantiation, and axiomatic connective definitions from Section 2 (`main.tex:1130-1150`)
and Table 1 (`tb:logicdefine`, `main.tex:1234-1254`) of Shuai Wang,
*A Qualitative Analysis of Kernel Extension for Higher Order Proof Checking* (`arXiv:2412.20973`).

## Main definitions

- `HolType`: polymorphic simple types `A, B ::= α | p(A₁, ..., Aₙ)` with canonical `bool`, `ind`,
  and function arrow `arr`.
- `Connective`: the nine logical connectives `{=, ⊤, ∧, →, ∀, ⊥, ∨, ∃, ¬}` analyzed in Figure 1
  and Table 1.
- `HolConst` and `ConstSig`: polymorphic constant signatures combining the nine logical constants
  with arbitrary user constants.
- `HolTerm`: locally nameless HOL terms (`bvar`, `fvar`, `const`, `abs`, `app`), with opening
  (`openTerm`), closing (`closeTerm`), free variables (`fvTerm`), simultaneous free-variable
  substitution (`substTerm`), and polymorphic type instantiation (`instTyTerm`).
- `HasType`: well-typedness judgment `sig; B ⊢ M : A`.
- `holLightDef` and `holalaDef`: exact Table 1 axiomatic definitions of derived connectives in
  HOL Light and HOLALA.

## Main results

- `HasType.unique`: uniqueness of HOL types.
- `HasType.open0`, `HasType.close0`, `HasType.substTerm`, `HasType.instTy`: preservation of
  well-typedness under opening, closing, simultaneous term substitution, and type instantiation.
- `holLightDef_wellTyped` and `holalaDef_wellTyped`: every Table 1 connective definition is closed
  and well-typed at its polymorphic scheme type.
-/

public section

namespace Papers.arxiv_2412_20973

/-- Polymorphic types of Higher-Order Logic (Simple Type Theory), corresponding to the grammar
`A, B ::= α | p(A₁, ..., Aₙ)` in Section 2 (`main.tex:1137-1147`). -/
inductive HolType : Type where
  /-- Type variable `α`. -/
  | tvar (id : Nat) : HolType
  /-- Type operator application `p(A₁, ..., Aₙ)`. -/
  | tyOp (name : String) (args : List HolType) : HolType
  deriving Repr

namespace HolType

/-- Computable boolean equality on `HolType`. -/
def beq : HolType → HolType → Bool
  | .tvar i, .tvar j => i == j
  | .tyOp n₁ a₁, .tyOp n₂ a₂ => n₁ == n₂ && beqList a₁ a₂
  | _, _ => false
where
  /-- Computable boolean equality on lists of `HolType`. -/
  beqList : List HolType → List HolType → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false

theorem beq_eq_true : ∀ A B : HolType, beq A B = true ↔ A = B
  | .tvar i, .tvar j => by simp [beq]
  | .tvar _, .tyOp _ _ => by simp [beq]
  | .tyOp _ _, .tvar _ => by simp [beq]
  | .tyOp n₁ a₁, .tyOp n₂ a₂ => by
    simp only [beq, Bool.and_eq_true, beq_iff_eq, tyOp.injEq]
    exact and_congr_right fun _ ↦ beqList_eq_true a₁ a₂
where
  beqList_eq_true : ∀ l₁ l₂ : List HolType, beq.beqList l₁ l₂ = true ↔ l₁ = l₂
    | [], [] => by simp [beq.beqList]
    | [], _ :: _ => by simp [beq.beqList]
    | _ :: _, [] => by simp [beq.beqList]
    | x :: xs, y :: ys => by
      simp only [beq.beqList, Bool.and_eq_true, List.cons.injEq]
      exact and_congr (beq_eq_true x y) (beqList_eq_true xs ys)

instance instDecidableEqHolType : DecidableEq HolType := fun A B ↦
  if h : beq A B = true then
    isTrue ((beq_eq_true A B).mp h)
  else
    isFalse fun heq ↦ h ((beq_eq_true A B).mpr heq)

/-- The boolean type `bool = bool()`. -/
public abbrev bool : HolType := .tyOp "bool" []

/-- The individual type `ind = ind()` (`main.tex:1134`). -/
public abbrev ind : HolType := .tyOp "ind" []

/-- Function type `A → B = fun(A, B)`. -/
public abbrev arr (dom cod : HolType) : HolType := .tyOp "fun" [dom, cod]

/-- Simultaneous type-variable instantiation `A[θ]`. -/
def inst (θ : Nat → HolType) : HolType → HolType
  | .tvar id => θ id
  | .tyOp name args => .tyOp name (args.attach.map fun ⟨a, _⟩ ↦ inst θ a)

@[simp]
theorem inst_tvar (θ : Nat → HolType) (id : Nat) :
    inst θ (.tvar id) = θ id := by
  rw [inst]

@[simp]
theorem inst_tyOp (θ : Nat → HolType) (name : String) (args : List HolType) :
    inst θ (.tyOp name args) = .tyOp name (args.map (inst θ)) := by
  rw [inst]
  simp only [tyOp.injEq, true_and]
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    congr 1

theorem inst_bool (θ : Nat → HolType) : inst θ .bool = .bool := by
  rw [inst_tyOp]; rfl

theorem inst_ind (θ : Nat → HolType) : inst θ .ind = .ind := by
  rw [inst_tyOp]; rfl

theorem inst_arr (θ : Nat → HolType) (A B : HolType) :
    inst θ (A.arr B) = (inst θ A).arr (inst θ B) := by
  rw [inst_tyOp]; rfl

/-- Instantiating with the identity type substitution leaves every type unchanged. -/
@[simp]
theorem inst_id : ∀ A : HolType, inst .tvar A = A
  | .tvar _ => by rw [inst_tvar]
  | .tyOp name args => by
    rw [inst_tyOp]
    simp only [tyOp.injEq, true_and]
    exact inst_id_list args
where
  inst_id_list : ∀ args : List HolType, args.map (inst .tvar) = args
    | [] => rfl
    | a :: as => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨inst_id a, inst_id_list as⟩

/-- Composition of simultaneous type instantiations. -/
theorem inst_comp (θ₁ θ₂ : Nat → HolType) :
    ∀ A : HolType, inst θ₁ (inst θ₂ A) = inst (fun α ↦ inst θ₁ (θ₂ α)) A
  | .tvar _ => by rw [inst_tvar, inst_tvar]
  | .tyOp name args => by
    rw [inst_tyOp, inst_tyOp, inst_tyOp, List.map_map]
    simp only [tyOp.injEq, true_and]
    exact inst_comp_list θ₁ θ₂ args
where
  inst_comp_list (θ₁ θ₂ : Nat → HolType) :
      ∀ args : List HolType,
        args.map (inst θ₁ ∘ inst θ₂) = args.map (inst (fun α ↦ inst θ₁ (θ₂ α)))
    | [] => rfl
    | a :: as => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨inst_comp θ₁ θ₂ a, inst_comp_list θ₁ θ₂ as⟩

end HolType

/-- The nine logical connectives and constants compared in Figure 1 (`fg:logicdependency`,
`main.tex:1165-1230`) and Table 1 (`tb:logicdefine`, `main.tex:1234-1254`). Bi-implication `⇔`
is identified with equality `=` at type `bool → bool → bool` (`main.tex:1243`). -/
inductive Connective : Type where
  /-- Polymorphic equality `=`. -/
  | eq : Connective
  /-- Truth `⊤`. -/
  | top : Connective
  /-- Conjunction `∧`. -/
  | and : Connective
  /-- Implication `→`. -/
  | imp : Connective
  /-- Polymorphic universal quantification `∀`. -/
  | forall_ : Connective
  /-- Falsity `⊥`. -/
  | bot : Connective
  /-- Disjunction `∨`. -/
  | or : Connective
  /-- Polymorphic existential quantification `∃`. -/
  | exists_ : Connective
  /-- Negation `¬`. -/
  | not : Connective
  deriving DecidableEq, Repr

namespace Connective

/-- The list of all nine logical connectives. -/
def allList : List Connective :=
  [.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not]

/-- Polymorphic type scheme of each logical connective (using type variable `0` for `α`). -/
def scheme : Connective → HolType
  | .eq => (HolType.tvar 0).arr ((HolType.tvar 0).arr .bool)
  | .top => .bool
  | .and => HolType.bool.arr (HolType.bool.arr .bool)
  | .imp => HolType.bool.arr (HolType.bool.arr .bool)
  | .forall_ => ((HolType.tvar 0).arr .bool).arr .bool
  | .bot => .bool
  | .or => HolType.bool.arr (HolType.bool.arr .bool)
  | .exists_ => ((HolType.tvar 0).arr .bool).arr .bool
  | .not => HolType.bool.arr .bool

@[simp] theorem scheme_eq : scheme .eq = (HolType.tvar 0).arr ((HolType.tvar 0).arr .bool) := by
  rfl
@[simp] theorem scheme_top : scheme .top = .bool := by rfl
@[simp] theorem scheme_and : scheme .and = HolType.bool.arr (HolType.bool.arr .bool) := by rfl
@[simp] theorem scheme_imp : scheme .imp = HolType.bool.arr (HolType.bool.arr .bool) := by rfl
@[simp] theorem scheme_forall : scheme .forall_ = ((HolType.tvar 0).arr .bool).arr .bool := by rfl
@[simp] theorem scheme_bot : scheme .bot = .bool := by rfl
@[simp] theorem scheme_or : scheme .or = HolType.bool.arr (HolType.bool.arr .bool) := by rfl
@[simp] theorem scheme_exists : scheme .exists_ = ((HolType.tvar 0).arr .bool).arr .bool := by rfl
@[simp] theorem scheme_not : scheme .not = HolType.bool.arr .bool := by rfl

instance instFintypeConnective : Fintype Connective where
  elems := ⟨allList, by decide⟩
  complete := by
    intro c
    cases c <;> decide

@[simp]
theorem card_connective : Fintype.card Connective = 9 := by
  decide

/-- Explicit enumeration of `Finset.univ : Finset Connective`. -/
theorem univ_eq :
    (Finset.univ : Finset Connective) =
      {.eq, .top, .and, .imp, .forall_, .bot, .or, .exists_, .not} := by
  ext c
  cases c <;> simp

end Connective

/-- Term constants in HOL: the nine logical constants plus arbitrary user-defined constants `c`
(`main.tex:1144`). -/
inductive HolConst : Type where
  /-- Built-in or axiomatically defined logical connective. -/
  | logic (c : Connective) : HolConst
  /-- User-defined constant symbol `c`. -/
  | user (name : String) : HolConst
  deriving DecidableEq, Repr

/-- A polymorphic constant signature assigning a type scheme to every user-defined constant name
(while fixing the standard schemes of the nine logical connectives). -/
@[ext]
structure ConstSig : Type where
  /-- Polymorphic type scheme of each user-defined constant. -/
  userScheme : String → HolType

namespace ConstSig

instance instInhabitedConstSig : Inhabited ConstSig := ⟨⟨fun _ ↦ .ind⟩⟩

/-- Polymorphic type scheme of a constant in signature `sig`. -/
def scheme (sig : ConstSig) : HolConst → HolType
  | .logic c => c.scheme
  | .user name => sig.userScheme name

@[simp]
theorem scheme_logic (sig : ConstSig) (c : Connective) :
    sig.scheme (.logic c) = c.scheme := by rfl

@[simp]
theorem scheme_user (sig : ConstSig) (name : String) :
    sig.scheme (.user name) = sig.userScheme name := by rfl

/-- `A` is a valid polymorphic type instance of constant `c` in signature `sig`. -/
@[expose] def IsInstance (sig : ConstSig) (c : HolConst) (A : HolType) : Prop :=
  ∃ θ : Nat → HolType, HolType.inst θ (sig.scheme c) = A

theorem IsInstance.instTy {sig : ConstSig} {c : HolConst} {A : HolType}
    (h : sig.IsInstance c A) (θ : Nat → HolType) :
    sig.IsInstance c (HolType.inst θ A) := by
  rcases h with ⟨θ₀, rfl⟩
  exact ⟨fun α ↦ HolType.inst θ (θ₀ α), (HolType.inst_comp θ θ₀ _).symm⟩

theorem isInstance_eq (sig : ConstSig) (A : HolType) :
    sig.IsInstance (.logic .eq) (A.arr (A.arr .bool)) :=
  ⟨fun _ ↦ A, by simp⟩

theorem isInstance_forall (sig : ConstSig) (A : HolType) :
    sig.IsInstance (.logic .forall_) ((A.arr .bool).arr .bool) :=
  ⟨fun _ ↦ A, by simp⟩

theorem isInstance_exists (sig : ConstSig) (A : HolType) :
    sig.IsInstance (.logic .exists_) ((A.arr .bool).arr .bool) :=
  ⟨fun _ ↦ A, by simp⟩

theorem isInstance_imp (sig : ConstSig) :
    sig.IsInstance (.logic .imp) (HolType.bool.arr (HolType.bool.arr .bool)) :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_top (sig : ConstSig) :
    sig.IsInstance (.logic .top) .bool :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_bot (sig : ConstSig) :
    sig.IsInstance (.logic .bot) .bool :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_and (sig : ConstSig) :
    sig.IsInstance (.logic .and) (HolType.bool.arr (HolType.bool.arr .bool)) :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_or (sig : ConstSig) :
    sig.IsInstance (.logic .or) (HolType.bool.arr (HolType.bool.arr .bool)) :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_not (sig : ConstSig) :
    sig.IsInstance (.logic .not) (HolType.bool.arr .bool) :=
  ⟨HolType.tvar, by simp⟩

theorem isInstance_eq_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .eq) A ↔ ∃ T : HolType, A = T.arr (T.arr .bool) := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ 0, by simp⟩
  · rintro ⟨T, rfl⟩
    exact isInstance_eq sig T

theorem isInstance_forall_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .forall_) A ↔ ∃ T : HolType, A = (T.arr .bool).arr .bool := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ 0, by simp⟩
  · rintro ⟨T, rfl⟩
    exact isInstance_forall sig T

theorem isInstance_exists_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .exists_) A ↔ ∃ T : HolType, A = (T.arr .bool).arr .bool := by
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ 0, by simp⟩
  · rintro ⟨T, rfl⟩
    exact isInstance_exists sig T

theorem isInstance_imp_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .imp) A ↔ A = HolType.bool.arr (HolType.bool.arr .bool) := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_imp sig

theorem isInstance_top_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .top) A ↔ A = .bool := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_top sig

theorem isInstance_bot_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .bot) A ↔ A = .bool := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_bot sig

theorem isInstance_and_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .and) A ↔ A = HolType.bool.arr (HolType.bool.arr .bool) := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_and sig

theorem isInstance_or_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .or) A ↔ A = HolType.bool.arr (HolType.bool.arr .bool) := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_or sig

theorem isInstance_not_iff {sig : ConstSig} {A : HolType} :
    sig.IsInstance (.logic .not) A ↔ A = HolType.bool.arr .bool := by
  constructor
  · rintro ⟨_, rfl⟩; simp
  · rintro rfl; exact isInstance_not sig

end ConstSig

/-- Locally nameless terms of polymorphic Higher-Order Logic, representing the grammar
`M, N ::= x | λ x : A. M | M N | c` from Section 2 (`main.tex:1137-1147`) up to α-equivalence.
Bound variables use de Bruijn indices (`bvar 0` is the innermost binder); free variables are
typed pairs `(id, ty)`. -/
inductive HolTerm : Type where
  /-- Bound variable with de Bruijn index `idx`. -/
  | bvar (idx : Nat) : HolTerm
  /-- Free term variable `x : A`. -/
  | fvar (id : Nat) (ty : HolType) : HolTerm
  /-- Polymorphically instantiated term constant `c : A`. -/
  | const (name : HolConst) (ty : HolType) : HolTerm
  /-- Typed λ-abstraction `λ x : A. M`. -/
  | abs (dom : HolType) (body : HolTerm) : HolTerm
  /-- Term application `M N`. -/
  | app (fn arg : HolTerm) : HolTerm
  deriving DecidableEq, Repr

namespace HolTerm

/-- Equality constant `(=) : A → A → bool`. -/
public abbrev eqConst (A : HolType) : HolTerm :=
  .const (.logic .eq) (A.arr (A.arr .bool))

/-- Equality application `s =_A t`. -/
public abbrev eqApp (A : HolType) (s t : HolTerm) : HolTerm :=
  .app (.app (eqConst A) s) t

/-- Implication constant `(→) : bool → bool → bool`. -/
public abbrev impConst : HolTerm :=
  .const (.logic .imp) (HolType.bool.arr (HolType.bool.arr .bool))

/-- Implication application `p → q`. -/
public abbrev impApp (p q : HolTerm) : HolTerm :=
  .app (.app impConst p) q

/-- Universal quantifier constant `(∀) : (A → bool) → bool`. -/
public abbrev forallConst (A : HolType) : HolTerm :=
  .const (.logic .forall_) ((A.arr .bool).arr .bool)

/-- Universal quantification applied to a predicate `∀ P`. -/
public abbrev forallApp (A : HolType) (P : HolTerm) : HolTerm :=
  .app (forallConst A) P

/-- Universal quantification with binder `∀ x : A. body`. -/
public abbrev forallAbs (A : HolType) (body : HolTerm) : HolTerm :=
  forallApp A (.abs A body)

/-- Truth constant `⊤ : bool`. -/
public abbrev topConst : HolTerm :=
  .const (.logic .top) .bool

/-- Falsity constant `⊥ : bool`. -/
public abbrev botConst : HolTerm :=
  .const (.logic .bot) .bool

/-- Conjunction constant `(∧) : bool → bool → bool`. -/
public abbrev andConst : HolTerm :=
  .const (.logic .and) (HolType.bool.arr (HolType.bool.arr .bool))

/-- Conjunction application `p ∧ q`. -/
public abbrev andApp (p q : HolTerm) : HolTerm :=
  .app (.app andConst p) q

/-- Disjunction constant `(∨) : bool → bool → bool`. -/
public abbrev orConst : HolTerm :=
  .const (.logic .or) (HolType.bool.arr (HolType.bool.arr .bool))

/-- Disjunction application `p ∨ q`. -/
public abbrev orApp (p q : HolTerm) : HolTerm :=
  .app (.app orConst p) q

/-- Negation constant `(¬) : bool → bool`. -/
public abbrev notConst : HolTerm :=
  .const (.logic .not) (HolType.bool.arr .bool)

/-- Negation application `¬ p`. -/
public abbrev notApp (p : HolTerm) : HolTerm :=
  .app notConst p

/-- Existential quantifier constant `(∃) : (A → bool) → bool`. -/
public abbrev existsConst (A : HolType) : HolTerm :=
  .const (.logic .exists_) ((A.arr .bool).arr .bool)

/-- Existential quantification applied to a predicate `∃ P`. -/
public abbrev existsApp (A : HolType) (P : HolTerm) : HolTerm :=
  .app (existsConst A) P

/-- Existential quantification with binder `∃ x : A. body`. -/
public abbrev existsAbs (A : HolType) (body : HolTerm) : HolTerm :=
  existsApp A (.abs A body)

/-- Open bound variable index `k` with term `u`. -/
def openTerm (k : Nat) (u : HolTerm) : HolTerm → HolTerm
  | .bvar j => if j == k then u else .bvar j
  | .fvar x A => .fvar x A
  | .const c A => .const c A
  | .abs A M => .abs A (openTerm (k + 1) u M)
  | .app M N => .app (openTerm k u M) (openTerm k u N)

/-- Open the outermost bound variable `bvar 0` with `u`. -/
public abbrev open0 (u M : HolTerm) : HolTerm := openTerm 0 u M

@[simp] theorem openTerm_bvar (k j : Nat) (u : HolTerm) :
    openTerm k u (.bvar j) = if j == k then u else .bvar j := by rfl
@[simp] theorem openTerm_fvar (k x : Nat) (A : HolType) (u : HolTerm) :
    openTerm k u (.fvar x A) = .fvar x A := by rfl
@[simp] theorem openTerm_const (k : Nat) (c : HolConst) (A : HolType) (u : HolTerm) :
    openTerm k u (.const c A) = .const c A := by rfl
@[simp] theorem openTerm_abs (k : Nat) (A : HolType) (u M : HolTerm) :
    openTerm k u (.abs A M) = .abs A (openTerm (k + 1) u M) := by rfl
@[simp] theorem openTerm_app (k : Nat) (u M N : HolTerm) :
    openTerm k u (.app M N) = .app (openTerm k u M) (openTerm k u N) := by rfl

/-- Close free variable `(x, A)` into bound variable index `k`. -/
def closeTerm (k x : Nat) (A : HolType) : HolTerm → HolTerm
  | .bvar j => .bvar j
  | .fvar y B => if y == x && B == A then .bvar k else .fvar y B
  | .const c B => .const c B
  | .abs B M => .abs B (closeTerm (k + 1) x A M)
  | .app M N => .app (closeTerm k x A M) (closeTerm k x A N)

/-- Close free variable `(x, A)` into the outermost bound variable `bvar 0`. -/
public abbrev close0 (x : Nat) (A : HolType) (M : HolTerm) : HolTerm := closeTerm 0 x A M

@[simp] theorem closeTerm_bvar (k x j : Nat) (A : HolType) :
    closeTerm k x A (.bvar j) = .bvar j := by rfl
@[simp] theorem closeTerm_fvar (k x y : Nat) (A B : HolType) :
    closeTerm k x A (.fvar y B) = if y == x && B == A then .bvar k else .fvar y B := by rfl
@[simp] theorem closeTerm_const (k x : Nat) (A B : HolType) (c : HolConst) :
    closeTerm k x A (.const c B) = .const c B := by rfl
@[simp] theorem closeTerm_abs (k x : Nat) (A B : HolType) (M : HolTerm) :
    closeTerm k x A (.abs B M) = .abs B (closeTerm (k + 1) x A M) := by rfl
@[simp] theorem closeTerm_app (k x : Nat) (A : HolType) (M N : HolTerm) :
    closeTerm k x A (.app M N) = .app (closeTerm k x A M) (closeTerm k x A N) := by rfl

/-- Free variable set `fv(M)` as typed pairs `(id, ty)`. -/
def fv : HolTerm → Finset (Nat × HolType)
  | .bvar _ => ∅
  | .fvar x A => {(x, A)}
  | .const _ _ => ∅
  | .abs _ M => fv M
  | .app M N => fv M ∪ fv N

@[simp] theorem fv_bvar (j : Nat) : fv (.bvar j) = ∅ := by rfl
@[simp] theorem fv_fvar (x : Nat) (A : HolType) : fv (.fvar x A) = {(x, A)} := by rfl
@[simp] theorem fv_const (c : HolConst) (A : HolType) : fv (.const c A) = ∅ := by rfl
@[simp] theorem fv_abs (A : HolType) (M : HolTerm) : fv (.abs A M) = fv M := by rfl
@[simp] theorem fv_app (M N : HolTerm) : fv (.app M N) = fv M ∪ fv N := by rfl

/-- Free variables occurring in a finite hypothesis context `Γ`. -/
def fvCtx (Γ : Finset HolTerm) : Finset (Nat × HolType) :=
  Γ.biUnion fv

@[simp]
theorem mem_fvCtx {Γ : Finset HolTerm} {v : Nat × HolType} :
    v ∈ fvCtx Γ ↔ ∃ H ∈ Γ, v ∈ fv H := by
  simp [fvCtx]

@[simp]
theorem fvCtx_empty : fvCtx ∅ = ∅ := by
  simp [fvCtx]

/-- Pick a fresh variable identifier not occurring at any type in `S`. -/
def freshId (S : Finset (Nat × HolType)) : Nat :=
  (S.image Prod.fst).sup id + 1

theorem freshId_not_mem (S : Finset (Nat × HolType)) (A : HolType) :
    (freshId S, A) ∉ S := by
  intro hmem
  have hle : freshId S ≤ (S.image Prod.fst).sup id :=
    Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.fst hmem)
  simp only [freshId] at hle
  omega

/-- Simultaneous capture-avoiding free-variable substitution `M[σ]`. -/
def subst (σ : Nat → HolType → HolTerm) : HolTerm → HolTerm
  | .bvar j => .bvar j
  | .fvar x A => σ x A
  | .const c A => .const c A
  | .abs A M => .abs A (subst σ M)
  | .app M N => .app (subst σ M) (subst σ N)

@[simp] theorem subst_bvar (σ : Nat → HolType → HolTerm) (j : Nat) :
    subst σ (.bvar j) = .bvar j := by rfl
@[simp] theorem subst_fvar (σ : Nat → HolType → HolTerm) (x : Nat) (A : HolType) :
    subst σ (.fvar x A) = σ x A := by rfl
@[simp] theorem subst_const (σ : Nat → HolType → HolTerm) (c : HolConst) (A : HolType) :
    subst σ (.const c A) = .const c A := by rfl
@[simp] theorem subst_abs (σ : Nat → HolType → HolTerm) (A : HolType) (M : HolTerm) :
    subst σ (.abs A M) = .abs A (subst σ M) := by rfl
@[simp] theorem subst_app (σ : Nat → HolType → HolTerm) (M N : HolTerm) :
    subst σ (.app M N) = .app (subst σ M) (subst σ N) := by rfl

/-- Single free-variable substitution environment `[x : A ↦ u]`. -/
def singleSubst (x : Nat) (A : HolType) (u : HolTerm) : Nat → HolType → HolTerm :=
  fun y B ↦ if y == x && B == A then u else .fvar y B

@[simp]
theorem singleSubst_self (x : Nat) (A : HolType) (u : HolTerm) :
    singleSubst x A u x A = u := by
  simp [singleSubst]

theorem singleSubst_of_ne {x y : Nat} {A B : HolType} (u : HolTerm)
    (h : ¬ (y = x ∧ B = A)) : singleSubst x A u y B = .fvar y B := by
  simp only [singleSubst]
  have hf : (y == x && B == A) = false := by
    cases h₁ : (y == x) <;> cases h₂ : (B == A) <;> simp_all
  rw [hf]; rfl

instance instHasSubstitutionHolTerm :
    Cslib.HasSubstitution HolTerm (Nat × HolType) HolTerm where
  subst M v u := subst (singleSubst v.1 v.2 u) M

/-- Simultaneous type-variable instantiation `M[θ]` on terms. -/
def instTy (θ : Nat → HolType) : HolTerm → HolTerm
  | .bvar j => .bvar j
  | .fvar x A => .fvar x (HolType.inst θ A)
  | .const c A => .const c (HolType.inst θ A)
  | .abs A M => .abs (HolType.inst θ A) (instTy θ M)
  | .app M N => .app (instTy θ M) (instTy θ N)

@[simp] theorem instTy_bvar (θ : Nat → HolType) (j : Nat) :
    instTy θ (.bvar j) = .bvar j := by rfl
@[simp] theorem instTy_fvar (θ : Nat → HolType) (x : Nat) (A : HolType) :
    instTy θ (.fvar x A) = .fvar x (HolType.inst θ A) := by rfl
@[simp] theorem instTy_const (θ : Nat → HolType) (c : HolConst) (A : HolType) :
    instTy θ (.const c A) = .const c (HolType.inst θ A) := by rfl
@[simp] theorem instTy_abs (θ : Nat → HolType) (A : HolType) (M : HolTerm) :
    instTy θ (.abs A M) = .abs (HolType.inst θ A) (instTy θ M) := by rfl
@[simp] theorem instTy_app (θ : Nat → HolType) (M N : HolTerm) :
    instTy θ (.app M N) = .app (instTy θ M) (instTy θ N) := by rfl

/-- Logical connectives occurring syntactically as `.const (.logic c) _` inside a term `M`. -/
def connectives : HolTerm → Finset Connective
  | .bvar _ => ∅
  | .fvar _ _ => ∅
  | .const (.logic c) _ => {c}
  | .const (.user _) _ => ∅
  | .abs _ M => connectives M
  | .app M N => connectives M ∪ connectives N

@[simp] theorem connectives_bvar (j : Nat) : connectives (.bvar j) = ∅ := by rfl
@[simp] theorem connectives_fvar (x : Nat) (A : HolType) : connectives (.fvar x A) = ∅ := by rfl
@[simp] theorem connectives_const_logic (c : Connective) (A : HolType) :
    connectives (.const (.logic c) A) = {c} := by rfl
@[simp] theorem connectives_const_user (s : String) (A : HolType) :
    connectives (.const (.user s) A) = ∅ := by rfl
@[simp] theorem connectives_abs (A : HolType) (M : HolTerm) :
    connectives (.abs A M) = connectives M := by rfl
@[simp] theorem connectives_app (M N : HolTerm) :
    connectives (.app M N) = connectives M ∪ connectives N := by rfl

/-- Well-typedness judgment `sig; B ⊢ M : A` for locally nameless HOL terms, where `B` lists the
types of enclosing λ-binders (`B[0]` is the innermost binder). -/
inductive HasType (sig : ConstSig) : List HolType → HolTerm → HolType → Prop where
  | bvar {B : List HolType} {k : Nat} {A : HolType} :
      B[k]? = some A → HasType sig B (.bvar k) A
  | fvar {B : List HolType} {x : Nat} {A : HolType} :
      HasType sig B (.fvar x A) A
  | const {B : List HolType} {c : HolConst} {A : HolType} :
      sig.IsInstance c A → HasType sig B (.const c A) A
  | abs {B : List HolType} {A C : HolType} {M : HolTerm} :
      HasType sig (A :: B) M C → HasType sig B (.abs A M) (A.arr C)
  | app {B : List HolType} {M N : HolTerm} {A C : HolType} :
      HasType sig B M (A.arr C) → HasType sig B N A → HasType sig B (.app M N) C

/-- Locally closed well-typedness `sig ⊢ M : A`. -/
public abbrev WellTyped (sig : ConstSig) (M : HolTerm) (A : HolType) : Prop :=
  HasType sig [] M A

/-- Every term has at most one type in a given bound-variable context. -/
theorem HasType.unique {sig : ConstSig} {B : List HolType} {M : HolTerm} {A₁ A₂ : HolType}
    (h₁ : HasType sig B M A₁) (h₂ : HasType sig B M A₂) : A₁ = A₂ := by
  induction h₁ generalizing A₂ with
  | bvar hk =>
    cases h₂ with
    | bvar hk' => rw [hk] at hk'; exact Option.some.inj hk'
  | fvar =>
    cases h₂; rfl
  | const =>
    cases h₂; rfl
  | abs _ ih =>
    cases h₂ with
    | abs hM₂ => rw [ih hM₂]
  | app _ _ ihM _ =>
    cases h₂ with
    | app hM₂ _ =>
      have hArr := ihM hM₂
      cases hArr
      rfl

/-- Weakening a typing derivation by appending extra outer binder types. -/
theorem HasType.weaken_append {sig : ConstSig} {B B' : List HolType} {M : HolTerm} {C : HolType}
    (h : HasType sig B M C) : HasType sig (B ++ B') M C := by
  induction h with
  | bvar hk =>
    apply HasType.bvar
    have hlt : _ < _ := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.getElem?_append_left hlt, hk]
  | fvar => exact .fvar
  | const hc => exact .const hc
  | abs _ ih => exact .abs ih
  | app _ _ ihM ihN => exact .app ihM ihN

/-- Opening an outer binder at depth `B.length` preserves well-typedness. -/
theorem HasType.openTerm_aux {sig : ConstSig} {B : List HolType} {A C : HolType} {M u : HolTerm}
    (hM : HasType sig (B ++ [A]) M C) (hu : WellTyped sig u A) :
    HasType sig B (openTerm B.length u M) C := by
  generalize hctx : B ++ [A] = ctx at hM
  induction hM generalizing B with
  | @bvar ctx k T hk =>
    subst hctx
    simp only [openTerm_bvar]
    by_cases hkeq : k = B.length
    · subst hkeq
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      simpa using hu.weaken_append (B' := B)
    · have hlt : k < (B ++ [A]).length := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_append, List.length_singleton] at hlt
      have hklt : k < B.length := by omega
      have hbeq : (k == B.length) = false := beq_false_of_ne hkeq
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply HasType.bvar
      rwa [List.getElem?_append_left hklt] at hk
  | fvar => exact .fvar
  | const hc => exact .const hc
  | @abs ctx D E body hbody ih =>
    subst hctx
    exact .abs (ih (B := D :: B) rfl)
  | app _ _ ihM ihN =>
    subst hctx
    exact .app (ihM rfl) (ihN rfl)

/-- Opening the outermost binder `bvar 0` of a well-typed abstraction body preserves typing. -/
theorem HasType.open0 {sig : ConstSig} {A C : HolType} {M u : HolTerm}
    (hM : HasType sig [A] M C) (hu : WellTyped sig u A) :
    WellTyped sig (HolTerm.open0 u M) C :=
  HasType.openTerm_aux (B := []) hM hu

/-- Closing a free variable `(x, A)` at depth `B.length` preserves well-typedness. -/
theorem HasType.closeTerm_aux {sig : ConstSig} {B : List HolType} {x : Nat} {A C : HolType}
    {M : HolTerm} (hM : HasType sig B M C) :
    HasType sig (B ++ [A]) (closeTerm B.length x A M) C := by
  induction hM with
  | @bvar B k T hk =>
    apply HasType.bvar
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    rw [List.getElem?_append_left hlt, hk]
  | @fvar B y T =>
    simp only [closeTerm_fvar]
    by_cases h : y = x ∧ T = A
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
      apply HasType.bvar
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
      rfl
    · have hfalse : (y == x && T == A) = false := by
        cases h₁ : (y == x) <;> cases h₂ : (T == A) <;> simp_all
      rw [hfalse]
      exact .fvar
  | const hc => exact .const hc
  | @abs B D E body _ ih =>
    exact .abs (by simpa [List.cons_append] using ih)
  | app _ _ ihM ihN =>
    exact .app ihM ihN

/-- Closing a free variable `(x, A)` in a closed term yields a well-typed abstraction body. -/
theorem HasType.close0 {sig : ConstSig} {x : Nat} {A C : HolType} {M : HolTerm}
    (hM : WellTyped sig M C) : HasType sig [A] (HolTerm.close0 x A M) C :=
  HasType.closeTerm_aux (B := []) hM

/-- Closing then wrapping in `abs A` produces a function term of type `A → C`. -/
theorem HasType.abs_close0 {sig : ConstSig} {x : Nat} {A C : HolType} {M : HolTerm}
    (hM : WellTyped sig M C) : WellTyped sig (.abs A (HolTerm.close0 x A M)) (A.arr C) :=
  .abs hM.close0

/-- Simultaneous free-variable substitution preserves well-typedness. -/
theorem HasType.substTerm {sig : ConstSig} {B : List HolType} {M : HolTerm} {C : HolType}
    {σ : Nat → HolType → HolTerm} (hM : HasType sig B M C)
    (hσ : ∀ x A, WellTyped sig (σ x A) A) :
    HasType sig B (subst σ M) C := by
  induction hM with
  | bvar hk => exact .bvar hk
  | @fvar B x A => simpa using (hσ x A).weaken_append (B' := B)
  | const hc => exact .const hc
  | abs _ ih => exact .abs ih
  | app _ _ ihM ihN => exact .app ihM ihN

/-- Single-variable substitution preserves well-typedness. -/
theorem HasType.singleSubst {sig : ConstSig} {B : List HolType} {M u : HolTerm}
    {x : Nat} {A C : HolType} (hM : HasType sig B M C) (hu : WellTyped sig u A) :
    HasType sig B (subst (HolTerm.singleSubst x A u) M) C := by
  apply hM.substTerm
  intro y T
  by_cases h : y = x ∧ T = A
  · rcases h with ⟨rfl, rfl⟩
    simpa using hu
  · rw [singleSubst_of_ne u h]
    exact .fvar

/-- Simultaneous type-variable instantiation preserves well-typedness. -/
theorem HasType.instTy {sig : ConstSig} {B : List HolType} {M : HolTerm} {C : HolType}
    (θ : Nat → HolType) (hM : HasType sig B M C) :
    HasType sig (B.map (HolType.inst θ)) (HolTerm.instTy θ M) (HolType.inst θ C) := by
  induction hM with
  | bvar hk =>
    apply HasType.bvar
    simp [hk]
  | fvar => exact .fvar
  | const hc => exact .const (hc.instTy θ)
  | abs _ ih =>
    rw [HolType.inst_arr]
    exact .abs ih
  | app _ _ ihM ihN =>
    rw [HolType.inst_arr] at ihM
    exact .app ihM ihN

/-- Closed well-typedness is preserved by type instantiation. -/
theorem WellTyped.instTy {sig : ConstSig} {M : HolTerm} {C : HolType}
    (θ : Nat → HolType) (hM : WellTyped sig M C) :
    WellTyped sig (HolTerm.instTy θ M) (HolType.inst θ C) :=
  HasType.instTy θ hM

/-- Bound-variable upper bound for well-typed terms. -/
theorem HasType.bvar_lt {sig : ConstSig} {B : List HolType} {M : HolTerm} {C : HolType}
    (hM : HasType sig B M C) : ∀ {k : Nat} {u : HolTerm}, B.length ≤ k → openTerm k u M = M := by
  induction hM with
  | @bvar B j T hj =>
    intro k u hle
    have hlt : j < B.length := (List.getElem?_eq_some_iff.mp hj).1
    have hne : (j == k) = false := beq_false_of_ne (by omega)
    simp [hne]
  | fvar => intro _ _ _; rfl
  | const => intro _ _ _; rfl
  | abs _ ih =>
    intro k u hle
    simp only [openTerm_abs, abs.injEq, true_and]
    exact ih (by simp; omega)
  | app _ _ ihM ihN =>
    intro k u hle
    simp only [openTerm_app, ihM hle, ihN hle]

/-- Opening a closed term does nothing. -/
theorem WellTyped.openTerm_eq {sig : ConstSig} {M u : HolTerm} {C : HolType}
    (hM : WellTyped sig M C) (k : Nat) : openTerm k u M = M :=
  hM.bvar_lt (Nat.zero_le k)

/-- Opening after closing recovers single-variable substitution on well-typed terms. -/
theorem openTerm_closeTerm_aux {sig : ConstSig} {B : List HolType} {M u : HolTerm}
    {x : Nat} {A C : HolType} (hM : HasType sig B M C) :
    openTerm B.length u (closeTerm B.length x A M) = subst (singleSubst x A u) M := by
  induction hM with
  | @bvar B j T hj =>
    have hlt : j < B.length := (List.getElem?_eq_some_iff.mp hj).1
    have hne : (j == B.length) = false := beq_false_of_ne (by omega)
    simp [hne]
  | @fvar B y T =>
    simp only [closeTerm_fvar, subst_fvar, singleSubst]
    cases (y == x && T == A) <;> simp
  | const => rfl
  | abs _ ih =>
    simp only [closeTerm_abs, openTerm_abs, subst_abs, abs.injEq, true_and]
    simpa using ih
  | app _ _ ihM ihN =>
    simp only [closeTerm_app, openTerm_app, subst_app, ihM, ihN]

/-- `open0 u (close0 x A M) = M[(x, A) := u]` for every closed well-typed term `M`. -/
theorem open0_close0 {sig : ConstSig} {M u : HolTerm} {x : Nat} {A C : HolType}
    (hM : WellTyped sig M C) :
    open0 u (close0 x A M) = subst (singleSubst x A u) M :=
  openTerm_closeTerm_aux (B := []) hM

/-- Substitution agreeing with the identity on all free variables leaves a term unchanged. -/
theorem subst_eq_self {σ : Nat → HolType → HolTerm} :
    ∀ {M : HolTerm}, (∀ v ∈ fv M, σ v.1 v.2 = .fvar v.1 v.2) → subst σ M = M
  | .bvar _, _ => rfl
  | .fvar x A, h => h (x, A) (by simp)
  | .const _ _, _ => rfl
  | .abs _ M, h => by
    simp only [subst_abs, abs.injEq, true_and]
    exact subst_eq_self (fun v hv ↦ h v (by simpa using hv))
  | .app M N, h => by
    simp only [subst_app]
    rw [subst_eq_self (fun v hv ↦ h v (by simp [hv])),
        subst_eq_self (fun v hv ↦ h v (by simp [hv]))]

/-- Closing a variable removes it from `fv`. -/
theorem not_mem_fv_closeTerm (k x : Nat) (A : HolType) :
    ∀ M : HolTerm, (x, A) ∉ fv (closeTerm k x A M)
  | .bvar _ => by simp
  | .fvar y B => by
    simp only [closeTerm_fvar]
    by_cases h : y = x ∧ B = A
    · rcases h with ⟨rfl, rfl⟩; simp
    · have hf : (y == x && B == A) = false := by
        cases h₁ : (y == x) <;> cases h₂ : (B == A) <;> simp_all
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, fv_fvar, Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact h ⟨rfl, rfl⟩
  | .const _ _ => by simp
  | .abs _ M => not_mem_fv_closeTerm (k + 1) x A M
  | .app M N => by
    simp [not_mem_fv_closeTerm k x A M, not_mem_fv_closeTerm k x A N]

/-- Opening with `fvar x A` after closing `(x, A)` is the identity on well-typed terms. -/
theorem open0_close0_self {sig : ConstSig} {M : HolTerm} {x : Nat} {A C : HolType}
    (hM : WellTyped sig M C) :
    open0 (.fvar x A) (close0 x A M) = M := by
  rw [open0_close0 hM]
  apply subst_eq_self
  intro v _
  by_cases h : v.1 = x ∧ v.2 = A
  · rcases h with ⟨h1, h2⟩
    have hv : v = (x, A) := Prod.ext h1 h2
    rw [hv, singleSubst_self]
  · exact singleSubst_of_ne (.fvar x A) h

/-- Closing `(x, A)` after opening with a fresh `fvar x A` is the identity. -/
theorem closeTerm_openTerm_fresh (k x : Nat) (A : HolType) :
    ∀ {M : HolTerm}, (x, A) ∉ fv M → closeTerm k x A (openTerm k (.fvar x A) M) = M
  | .bvar j, _ => by
    simp only [openTerm_bvar]
    by_cases h : j = k
    · subst h; simp
    · have hf : (j == k) = false := beq_false_of_ne h
      rw [hf]; rfl
  | .fvar y B, h => by
    simp only [fv_fvar, Finset.mem_singleton, Prod.mk.injEq, not_and] at h
    simp only [openTerm_fvar, closeTerm_fvar]
    have hf : (y == x && B == A) = false := by
      cases h₁ : (y == x) <;> cases h₂ : (B == A) <;> simp_all
    rw [hf]; rfl
  | .const _ _, _ => rfl
  | .abs _ M, h => by
    simp only [openTerm_abs, closeTerm_abs, abs.injEq, true_and]
    exact closeTerm_openTerm_fresh (k + 1) x A h
  | .app M N, h => by
    simp only [fv_app, Finset.mem_union, not_or] at h
    simp only [openTerm_app, closeTerm_app,
      closeTerm_openTerm_fresh k x A h.1, closeTerm_openTerm_fresh k x A h.2]

/-- Single substitution on a variable not free in `M` is the identity. -/
theorem singleSubst_of_not_mem_fv {x : Nat} {A : HolType} {u M : HolTerm}
    (h : (x, A) ∉ fv M) :
    subst (singleSubst x A u) M = M := by
  apply subst_eq_self
  intro v hv
  have hne : ¬ (v.1 = x ∧ v.2 = A) := by
    rintro ⟨h1, h2⟩
    apply h
    have hv' : v = (x, A) := Prod.ext h1 h2
    rwa [← hv']
  exact singleSubst_of_ne u hne

/-- Simultaneous substitution commutes with `openTerm` when substituted terms are closed. -/
theorem subst_openTerm {sig : ConstSig} {σ : Nat → HolType → HolTerm}
    (hσ : ∀ x A, WellTyped sig (σ x A) A) (k : Nat) (u : HolTerm) :
    ∀ M : HolTerm, subst σ (openTerm k u M) = openTerm k (subst σ u) (subst σ M)
  | .bvar j => by
    simp only [openTerm_bvar, subst_bvar]
    cases (j == k) <;> rfl
  | .fvar x A => by
    simp only [openTerm_fvar, subst_fvar]
    exact ((hσ x A).openTerm_eq k).symm
  | .const _ _ => rfl
  | .abs _ M => by
    simp only [openTerm_abs, subst_abs, abs.injEq, true_and]
    exact subst_openTerm hσ (k + 1) u M
  | .app M N => by
    simp only [openTerm_app, subst_app,
      subst_openTerm hσ k u M, subst_openTerm hσ k u N]

/-- Substituting a fresh variable `x` after opening with `fvar x A` equals opening directly. -/
theorem singleSubst_open0 {sig : ConstSig} {x : Nat} {A : HolType} {u M : HolTerm}
    (hu : WellTyped sig u A) (hfresh : (x, A) ∉ fv M) :
    subst (singleSubst x A u) (open0 (.fvar x A) M) = open0 u M := by
  have hσ : ∀ y B, WellTyped sig (singleSubst x A u y B) B := by
    intro y B
    by_cases h : y = x ∧ B = A
    · rcases h with ⟨rfl, rfl⟩; simpa using hu
    · rw [singleSubst_of_ne u h]; exact .fvar
  rw [subst_openTerm hσ 0 (.fvar x A) M]
  rw [singleSubst_of_not_mem_fv hfresh]
  simp [singleSubst]

/-- Type instantiation commutes unconditionally with `openTerm`. -/
theorem instTy_openTerm (θ : Nat → HolType) (k : Nat) (u : HolTerm) :
    ∀ M : HolTerm, instTy θ (openTerm k u M) = openTerm k (instTy θ u) (instTy θ M)
  | .bvar j => by
    simp only [openTerm_bvar, instTy_bvar]
    cases (j == k) <;> rfl
  | .fvar _ _ => rfl
  | .const _ _ => rfl
  | .abs _ M => by
    simp only [openTerm_abs, instTy_abs, abs.injEq, true_and]
    exact instTy_openTerm θ (k + 1) u M
  | .app M N => by
    simp only [openTerm_app, instTy_app,
      instTy_openTerm θ k u M, instTy_openTerm θ k u N]

/-- Closing a free variable `(x, A)` removes it from `fv` while preserving all other variables. -/
theorem fv_closeTerm_subset (k x : Nat) (A : HolType) :
    ∀ M : HolTerm, fv (closeTerm k x A M) ⊆ fv M
  | .bvar _ => Finset.Subset.refl _
  | .fvar y B => by
    simp only [closeTerm_fvar]
    cases (y == x && B == A) <;> simp
  | .const _ _ => Finset.Subset.refl _
  | .abs _ M => fv_closeTerm_subset (k + 1) x A M
  | .app M N =>
    Finset.union_subset_union (fv_closeTerm_subset k x A M) (fv_closeTerm_subset k x A N)

/-- `fv (openTerm k u M) ⊆ fv u ∪ fv M`. -/
theorem fv_openTerm_subset (k : Nat) (u : HolTerm) :
    ∀ M : HolTerm, fv (openTerm k u M) ⊆ fv u ∪ fv M
  | .bvar j => by
    simp only [openTerm_bvar]
    cases (j == k) <;> simp
  | .fvar _ _ => by simp
  | .const _ _ => by simp
  | .abs _ M => fv_openTerm_subset (k + 1) u M
  | .app M N => by
    intro v hv
    simp only [openTerm_app, fv_app, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · have := fv_openTerm_subset k u M hv
      simp only [Finset.mem_union] at this
      tauto
    · have := fv_openTerm_subset k u N hv
      simp only [Finset.mem_union] at this
      tauto

end HolTerm

/-! ### Table 1 (`tb:logicdefine`, `main.tex:1234-1254`): Connective Definitions -/

/-- HOL Light definition of `⊤`: `(λ p : bool. p) = (λ p : bool. p)` (`main.tex:1245`). -/
public abbrev holLightTopDef : HolTerm :=
  HolTerm.eqApp (HolType.bool.arr .bool) (.abs .bool (.bvar 0)) (.abs .bool (.bvar 0))

/-- HOLALA definition of `⊤`: `∀ x : bool. (x → x)` (`main.tex:1245`). -/
public abbrev holalaTopDef : HolTerm :=
  HolTerm.forallAbs .bool (HolTerm.impApp (.bvar 0) (.bvar 0))

/-- HOL Light definition of `∧`: `λ p q. (λ f. f p q) = (λ f. f ⊤ ⊤)` (`main.tex:1247`). -/
public abbrev holLightAndDef : HolTerm :=
  let fTy := HolType.bool.arr (HolType.bool.arr .bool)
  .abs .bool (.abs .bool
    (HolTerm.eqApp (fTy.arr .bool)
      (.abs fTy (.app (.app (.bvar 0) (.bvar 2)) (.bvar 1)))
      (.abs fTy (.app (.app (.bvar 0) HolTerm.topConst) HolTerm.topConst))))

/-- Literal Table 1 (`main.tex:1247`) HOLALA formula for `∧`:
`λ p q. ∀ x. (p → ((q → x) → x))`. As proved in `Semantics.lean` (`holalaAndDefLiteral_eq_imp`),
this parenthesization is equivalent to implication `p → q` rather than conjunction `p ∧ q`. -/
public abbrev holalaAndDefLiteral : HolTerm :=
  .abs .bool (.abs .bool
    (HolTerm.forallAbs .bool
      (HolTerm.impApp (.bvar 2)
        (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))))

/-- Repaired HOLALA definition of `∧` (Table 1, `main.tex:1247`):
`λ p q. ∀ x. ((p → (q → x)) → x)`, the standard impredicative encoding of conjunction. -/
public abbrev holalaAndDef : HolTerm :=
  .abs .bool (.abs .bool
    (HolTerm.forallAbs .bool
      (HolTerm.impApp
        (HolTerm.impApp (.bvar 2) (HolTerm.impApp (.bvar 1) (.bvar 0)))
        (.bvar 0))))

/-- HOL Light definition of `→`: `λ p q. (p ∧ q) = p` (`main.tex:1241`). -/
public abbrev holLightImpDef : HolTerm :=
  .abs .bool (.abs .bool
    (HolTerm.eqApp .bool (HolTerm.andApp (.bvar 1) (.bvar 0)) (.bvar 1)))

/-- HOL Light definition of `∀_A`: `λ p : A → bool. (p = λ x : A. ⊤)` (`main.tex:1242`). -/
public abbrev holLightForallDef (A : HolType) : HolTerm :=
  .abs (A.arr .bool)
    (HolTerm.eqApp (A.arr .bool) (.bvar 0) (.abs A HolTerm.topConst))

/-- Shared definition of `∃_A`: `λ p. ∀ q. (∀ x. p x → q) → q` (`main.tex:1244`). -/
public abbrev holExistsDef (A : HolType) : HolTerm :=
  .abs (A.arr .bool)
    (HolTerm.forallAbs .bool
      (HolTerm.impApp
        (HolTerm.forallAbs A (HolTerm.impApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)))
        (.bvar 0)))

/-- Shared definition of `∨`: `λ p q. ∀ r. (p → r) → ((q → r) → r)` (`main.tex:1248`). -/
public abbrev holOrDef : HolTerm :=
  .abs .bool (.abs .bool
    (HolTerm.forallAbs .bool
      (HolTerm.impApp
        (HolTerm.impApp (.bvar 2) (.bvar 0))
        (HolTerm.impApp (HolTerm.impApp (.bvar 1) (.bvar 0)) (.bvar 0)))))

/-- Shared definition of `⊥`: `∀ p : bool. p` (`main.tex:1246`). -/
public abbrev holBotDef : HolTerm :=
  HolTerm.forallAbs .bool (.bvar 0)

/-- Shared definition of `¬`: `λ p. p → ⊥` (`main.tex:1249`). -/
public abbrev holNotDef : HolTerm :=
  .abs .bool (HolTerm.impApp (.bvar 0) HolTerm.botConst)

/-- Table 1 (`tb:logicdefine`) HOL Light defining term (`none` for primitive `=`). -/
def holLightDef : Connective → Option HolTerm
  | .eq => none
  | .top => some holLightTopDef
  | .and => some holLightAndDef
  | .imp => some holLightImpDef
  | .forall_ => some (holLightForallDef (.tvar 0))
  | .bot => some holBotDef
  | .or => some holOrDef
  | .exists_ => some (holExistsDef (.tvar 0))
  | .not => some holNotDef

/-- Table 1 (`tb:logicdefine`) HOLALA defining term (`none` for primitives `=`, `→`, `∀`). -/
def holalaDef : Connective → Option HolTerm
  | .eq => none
  | .imp => none
  | .forall_ => none
  | .top => some holalaTopDef
  | .and => some holalaAndDef
  | .bot => some holBotDef
  | .or => some holOrDef
  | .exists_ => some (holExistsDef (.tvar 0))
  | .not => some holNotDef

@[simp] theorem holLightDef_eq : holLightDef .eq = none := by rfl
@[simp] theorem holLightDef_top : holLightDef .top = some holLightTopDef := by rfl
@[simp] theorem holLightDef_and : holLightDef .and = some holLightAndDef := by rfl
@[simp] theorem holLightDef_imp : holLightDef .imp = some holLightImpDef := by rfl
@[simp] theorem holLightDef_forall : holLightDef .forall_ = some (holLightForallDef (.tvar 0)) := by
  rfl
@[simp] theorem holLightDef_bot : holLightDef .bot = some holBotDef := by rfl
@[simp] theorem holLightDef_or : holLightDef .or = some holOrDef := by rfl
@[simp] theorem holLightDef_exists : holLightDef .exists_ = some (holExistsDef (.tvar 0)) := by rfl
@[simp] theorem holLightDef_not : holLightDef .not = some holNotDef := by rfl

@[simp] theorem holalaDef_eq : holalaDef .eq = none := by rfl
@[simp] theorem holalaDef_imp : holalaDef .imp = none := by rfl
@[simp] theorem holalaDef_forall : holalaDef .forall_ = none := by rfl
@[simp] theorem holalaDef_top : holalaDef .top = some holalaTopDef := by rfl
@[simp] theorem holalaDef_and : holalaDef .and = some holalaAndDef := by rfl
@[simp] theorem holalaDef_bot : holalaDef .bot = some holBotDef := by rfl
@[simp] theorem holalaDef_or : holalaDef .or = some holOrDef := by rfl
@[simp] theorem holalaDef_exists : holalaDef .exists_ = some (holExistsDef (.tvar 0)) := by rfl
@[simp] theorem holalaDef_not : holalaDef .not = some holNotDef := by rfl

theorem holLightTopDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holLightTopDef .bool :=
  .app (.app (.const (sig.isInstance_eq _)) (.abs (.bvar rfl))) (.abs (.bvar rfl))

theorem holalaTopDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holalaTopDef .bool :=
  .app (.const (sig.isInstance_forall .bool))
    (.abs (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))

theorem holLightAndDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holLightAndDef (HolType.bool.arr (HolType.bool.arr .bool)) :=
  .abs (.abs (.app (.app (.const (sig.isInstance_eq _))
    (.abs (.app (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl))))
    (.abs (.app (.app (.bvar rfl) (.const (sig.isInstance_top))) (.const (sig.isInstance_top))))))

theorem holalaAndDefLiteral_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holalaAndDefLiteral (HolType.bool.arr (HolType.bool.arr .bool)) :=
  .abs (.abs (.app (.const (sig.isInstance_forall .bool))
    (.abs (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))
        (.bvar rfl))))))

theorem holalaAndDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holalaAndDef (HolType.bool.arr (HolType.bool.arr .bool)) :=
  .abs (.abs (.app (.const (sig.isInstance_forall .bool))
    (.abs (.app (.app (.const (sig.isInstance_imp))
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))))
      (.bvar rfl)))))

theorem holalaAndDefLiteral_connectives_eq :
    holalaAndDefLiteral.connectives = holalaAndDef.connectives := by
  simp [holalaAndDefLiteral, holalaAndDef]

theorem holLightImpDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holLightImpDef (HolType.bool.arr (HolType.bool.arr .bool)) :=
  .abs (.abs (.app (.app (.const (sig.isInstance_eq .bool))
    (.app (.app (.const (sig.isInstance_and)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)))

theorem holLightForallDef_wellTyped (sig : ConstSig) (A : HolType) :
    HolTerm.WellTyped sig (holLightForallDef A) ((A.arr .bool).arr .bool) :=
  .abs (.app (.app (.const (sig.isInstance_eq (A.arr .bool))) (.bvar rfl))
    (.abs (.const (sig.isInstance_top))))

theorem holExistsDef_wellTyped (sig : ConstSig) (A : HolType) :
    HolTerm.WellTyped sig (holExistsDef A) ((A.arr .bool).arr .bool) :=
  .abs (.app (.const (sig.isInstance_forall .bool))
    (.abs (.app (.app (.const (sig.isInstance_imp))
      (.app (.const (sig.isInstance_forall A))
        (.abs (.app (.app (.const (sig.isInstance_imp))
          (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)))))
      (.bvar rfl))))

theorem holOrDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holOrDef (HolType.bool.arr (HolType.bool.arr .bool)) :=
  .abs (.abs (.app (.const (sig.isInstance_forall .bool))
    (.abs (.app (.app (.const (sig.isInstance_imp))
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))
      (.app (.app (.const (sig.isInstance_imp))
        (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))
        (.bvar rfl))))))

theorem holBotDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holBotDef .bool :=
  .app (.const (sig.isInstance_forall .bool)) (.abs (.bvar rfl))

theorem holNotDef_wellTyped (sig : ConstSig) :
    HolTerm.WellTyped sig holNotDef (HolType.bool.arr .bool) :=
  .abs (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.const (sig.isInstance_bot)))

/-- Every derived HOL Light connective definition in Table 1 (`tb:logicdefine`) is closed and
well-typed at its polymorphic scheme type. -/
theorem holLightDef_wellTyped (sig : ConstSig) {c : Connective} {M : HolTerm}
    (h : holLightDef c = some M) : HolTerm.WellTyped sig M c.scheme := by
  cases c <;> simp only [holLightDef, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact holLightTopDef_wellTyped sig
  · subst h; exact holLightAndDef_wellTyped sig
  · subst h; exact holLightImpDef_wellTyped sig
  · subst h; exact holLightForallDef_wellTyped sig (.tvar 0)
  · subst h; exact holBotDef_wellTyped sig
  · subst h; exact holOrDef_wellTyped sig
  · subst h; exact holExistsDef_wellTyped sig (.tvar 0)
  · subst h; exact holNotDef_wellTyped sig

/-- Every derived HOLALA connective definition in Table 1 (`tb:logicdefine`) is closed and
well-typed at its polymorphic scheme type. -/
theorem holalaDef_wellTyped (sig : ConstSig) {c : Connective} {M : HolTerm}
    (h : holalaDef c = some M) : HolTerm.WellTyped sig M c.scheme := by
  cases c <;> simp only [holalaDef, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact holalaTopDef_wellTyped sig
  · subst h; exact holalaAndDef_wellTyped sig
  · subst h; exact holBotDef_wellTyped sig
  · subst h; exact holOrDef_wellTyped sig
  · subst h; exact holExistsDef_wellTyped sig (.tvar 0)
  · subst h; exact holNotDef_wellTyped sig

end Papers.arxiv_2412_20973
