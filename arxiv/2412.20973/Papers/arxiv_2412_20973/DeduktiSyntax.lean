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

public import Papers.arxiv_2412_20973.Syntax
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union

/-!
# Holide/Dedukti Syntax, Term Translation, and $\lambda\Pi$-Calculus Modulo Typing

Deep embedding of the Holide/Dedukti term language, type/term translations `transType` and
`transTerm`, left inverses `decodeType` and `decodeTerm`, and $\lambda\Pi$-calculus Modulo typing
judgment `DkHasType` modulo the Cousineau–Dowek rewrite rule
`term (arr α β) ↪ term α → term β` (`main.tex:1340-1356`).

## Main definitions

- `DkTerm`: Dedukti terms and type expressions including `imp` (`main.tex:1353`) and `forall`
  (`main.tex:1354`).
- `transType`, `transTerm`, `decodeType`, `decodeTerm`: Holide embedding and left inverses.
- `DkClassifier`, `DkConv`, `DkHasType`: $\lambda\Pi$-calculus Modulo classifiers, rewrite
  conversion, and typing judgment.

## Main results

- `transTerm_imp`, `transTerm_forall`, `transTerm_forallApp`, `transTerm_impApp`: exact
  Section 4.1 term translation equations (`main.tex:1344-1347`).
- `transType_injective` and `transTerm_injective`: injectivity of the Holide embedding.
- `transTerm_hasType`: typing preservation of Holide term translation.
- `dkHasType_typeSort_reflect` and `dkHasType_term_reflect`: reflection of well-typed Dedukti
  terms back to HOL terms.
-/

public section

namespace Papers.arxiv_2412_20973

/-! ### Deep-Embedded Dedukti Terms (`main.tex:1343-1356`) -/

/-- Terms and type expressions of the Holide/Dedukti ($\lambda\Pi$-calculus Modulo) embedding of
HOL (`main.tex:1343-1356`). HOL types are embedded as Dedukti terms of sort `type`, while HOL terms
are embedded as Dedukti terms of type `term |A|`. -/
inductive DkTerm : Type where
  /-- Type variable `α : type`. -/
  | tvar (id : Nat) : DkTerm
  /-- Boolean type constant `bool : type`. -/
  | bool : DkTerm
  /-- Function type constructor `arr : type → type → type`. -/
  | arr (dom cod : DkTerm) : DkTerm
  /-- User type operator `p(A₁, ..., Aₙ) : type`. -/
  | tyOp (name : String) (args : List DkTerm) : DkTerm
  /-- Bound term variable (de Bruijn index). -/
  | bvar (idx : Nat) : DkTerm
  /-- Free term variable `x : term A`. -/
  | fvar (id : Nat) (ty : DkTerm) : DkTerm
  /-- Implication constant `imp : term bool → term bool → term bool` (`main.tex:1353`). -/
  | imp : DkTerm
  /-- Polymorphic universal quantifier `forall : Π α : type. term (arr α bool) → term bool`
  (`main.tex:1354`). -/
  | forall_ : DkTerm
  /-- Polymorphic equality `eq : Π α : type. term α → term α → term bool`. -/
  | eq_ : DkTerm
  /-- Polymorphic existential quantifier `exists : Π α : type. term (arr α bool) → term bool`. -/
  | exists_ : DkTerm
  /-- Truth constant `top : term bool`. -/
  | top : DkTerm
  /-- Falsity constant `bot : term bool`. -/
  | bot : DkTerm
  /-- Conjunction constant `and : term bool → term bool → term bool`. -/
  | and_ : DkTerm
  /-- Disjunction constant `or : term bool → term bool → term bool`. -/
  | or_ : DkTerm
  /-- Negation constant `not : term bool → term bool`. -/
  | not_ : DkTerm
  /-- Polymorphic or user-defined constant `c : term A`. -/
  | const (name : HolConst) (ty : DkTerm) : DkTerm
  /-- Dedukti λ-abstraction `λ x : term A. M`. -/
  | lam (dom : DkTerm) (body : DkTerm) : DkTerm
  /-- Dedukti application `M N`. -/
  | app (fn arg : DkTerm) : DkTerm
  deriving Repr

namespace DkTerm

/-- Computable boolean equality on `DkTerm`. -/
def beq : DkTerm → DkTerm → Bool
  | .tvar i, .tvar j => i == j
  | .bool, .bool => true
  | .arr a₁ b₁, .arr a₂ b₂ => beq a₁ a₂ && beq b₁ b₂
  | .tyOp n₁ a₁, .tyOp n₂ a₂ => n₁ == n₂ && beqList a₁ a₂
  | .bvar i, .bvar j => i == j
  | .fvar x₁ a₁, .fvar x₂ a₂ => x₁ == x₂ && beq a₁ a₂
  | .imp, .imp => true
  | .forall_, .forall_ => true
  | .eq_, .eq_ => true
  | .exists_, .exists_ => true
  | .top, .top => true
  | .bot, .bot => true
  | .and_, .and_ => true
  | .or_, .or_ => true
  | .not_, .not_ => true
  | .const c₁ a₁, .const c₂ a₂ => decide (c₁ = c₂) && beq a₁ a₂
  | .lam a₁ b₁, .lam a₂ b₂ => beq a₁ a₂ && beq b₁ b₂
  | .app f₁ x₁, .app f₂ x₂ => beq f₁ f₂ && beq x₁ x₂
  | _, _ => false
where
  /-- Computable boolean equality on lists of `DkTerm`. -/
  beqList : List DkTerm → List DkTerm → Bool
    | [], [] => true
    | x :: xs, y :: ys => beq x y && beqList xs ys
    | _, _ => false

theorem beq_eq_true (s t : DkTerm) : beq s t = true ↔ s = t := by
  cases s with
  | arr a₁ b₁ =>
    cases t with
    | arr a₂ b₂ =>
      simp only [beq, Bool.and_eq_true, arr.injEq]
      exact and_congr (beq_eq_true a₁ a₂) (beq_eq_true b₁ b₂)
    | _ => simp [beq]
  | tyOp n₁ a₁ =>
    cases t with
    | tyOp n₂ a₂ =>
      simp only [beq, Bool.and_eq_true, beq_iff_eq, tyOp.injEq]
      exact and_congr_right fun _ ↦ beqList_eq_true a₁ a₂
    | _ => simp [beq]
  | fvar x₁ a₁ =>
    cases t with
    | fvar x₂ a₂ =>
      simp only [beq, Bool.and_eq_true, beq_iff_eq, fvar.injEq]
      exact and_congr_right fun _ ↦ beq_eq_true a₁ a₂
    | _ => simp [beq]
  | const c₁ a₁ =>
    cases t with
    | const c₂ a₂ =>
      simp only [beq, Bool.and_eq_true, decide_eq_true_eq, const.injEq]
      exact and_congr_right fun _ ↦ beq_eq_true a₁ a₂
    | _ => simp [beq]
  | lam a₁ b₁ =>
    cases t with
    | lam a₂ b₂ =>
      simp only [beq, Bool.and_eq_true, lam.injEq]
      exact and_congr (beq_eq_true a₁ a₂) (beq_eq_true b₁ b₂)
    | _ => simp [beq]
  | app f₁ x₁ =>
    cases t with
    | app f₂ x₂ =>
      simp only [beq, Bool.and_eq_true, app.injEq]
      exact and_congr (beq_eq_true f₁ f₂) (beq_eq_true x₁ x₂)
    | _ => simp [beq]
  | _ => cases t <;> simp [beq]
where
  beqList_eq_true (l₁ l₂ : List DkTerm) : beq.beqList l₁ l₂ = true ↔ l₁ = l₂ := by
    cases l₁ with
    | nil => cases l₂ <;> simp [beq.beqList]
    | cons x xs =>
      cases l₂ with
      | nil => simp [beq.beqList]
      | cons y ys =>
        simp only [beq.beqList, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (beq_eq_true x y) (beqList_eq_true xs ys)

instance instDecidableEqDkTerm : DecidableEq DkTerm := fun s t ↦
  if h : beq s t = true then isTrue ((beq_eq_true s t).mp h)
  else isFalse fun heq ↦ h ((beq_eq_true s t).mpr heq)

/-- Open bound variable `k` with Dedukti term `u`. -/
def openTerm (k : Nat) (u : DkTerm) : DkTerm → DkTerm
  | .bvar j => if j == k then u else .bvar j
  | .lam A M => .lam A (openTerm (k + 1) u M)
  | .app M N => .app (openTerm k u M) (openTerm k u N)
  | t => t

/-- Open outermost bound variable `0` with `u`. -/
public abbrev open0 (u M : DkTerm) : DkTerm := openTerm 0 u M

/-- Close free variable `(x, A)` into bound variable `k`. -/
def closeTerm (k x : Nat) (A : DkTerm) : DkTerm → DkTerm
  | .fvar y B => if y == x && B == A then .bvar k else .fvar y B
  | .lam B M => .lam B (closeTerm (k + 1) x A M)
  | .app M N => .app (closeTerm k x A M) (closeTerm k x A N)
  | t => t

/-- Close free variable `(x, A)` into bound variable `0`. -/
public abbrev close0 (x : Nat) (A M : DkTerm) : DkTerm := closeTerm 0 x A M

/-- Free term variables `(x, A)` occurring in a Dedukti term. -/
def fv : DkTerm → Finset (Nat × DkTerm)
  | .fvar x A => {(x, A)}
  | .lam _ M => fv M
  | .app M N => fv M ∪ fv N
  | _ => ∅

/-- Free term variables occurring in a Dedukti hypothesis context. -/
def fvCtx (Γ : Finset DkTerm) : Finset (Nat × DkTerm) :=
  Γ.biUnion fv

/-- Simultaneous free-variable substitution on Dedukti terms. -/
def subst (σ : Nat → DkTerm → DkTerm) : DkTerm → DkTerm
  | .fvar x A => σ x A
  | .lam A M => .lam A (subst σ M)
  | .app M N => .app (subst σ M) (subst σ N)
  | t => t

/-- Simultaneous type-variable instantiation on Dedukti terms and type expressions. -/
def instTy (θ : Nat → DkTerm) : DkTerm → DkTerm
  | .tvar α => θ α
  | .bool => .bool
  | .arr A B => .arr (instTy θ A) (instTy θ B)
  | .tyOp name args => .tyOp name (args.attach.map fun ⟨a, _⟩ ↦ instTy θ a)
  | .bvar k => .bvar k
  | .fvar x A => .fvar x (instTy θ A)
  | .const c A => .const c (instTy θ A)
  | .lam A M => .lam (instTy θ A) (instTy θ M)
  | .app M N => .app (instTy θ M) (instTy θ N)
  | t => t

theorem instTy_tyOp (θ : Nat → DkTerm) (name : String) (args : List DkTerm) :
    instTy θ (.tyOp name args) = .tyOp name (args.map (instTy θ)) := by
  rw [instTy]
  congr 1
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.cons.injEq,
      true_and]
    exact ih

/-- Dedukti equality application `eq A s t`. -/
public abbrev eqApp (A s t : DkTerm) : DkTerm := .app (.app (.app .eq_ A) s) t

/-- Dedukti implication application `imp p q` (`main.tex:1347`). -/
public abbrev impApp (p q : DkTerm) : DkTerm := .app (.app .imp p) q

/-- Dedukti universal quantification `forall A (λ x : A. body)` (`main.tex:1346`). -/
public abbrev forallAbs (A body : DkTerm) : DkTerm := .app (.app .forall_ A) (.lam A body)

@[simp] theorem openTerm_bvar (k j : Nat) (u : DkTerm) :
    openTerm k u (.bvar j) = if j == k then u else .bvar j := by rfl
@[simp] theorem openTerm_lam (k : Nat) (u A M : DkTerm) :
    openTerm k u (.lam A M) = .lam A (openTerm (k + 1) u M) := by rfl
@[simp] theorem openTerm_app (k : Nat) (u M N : DkTerm) :
    openTerm k u (.app M N) = .app (openTerm k u M) (openTerm k u N) := by rfl

@[simp] theorem subst_fvar (σ : Nat → DkTerm → DkTerm) (x : Nat) (A : DkTerm) :
    subst σ (.fvar x A) = σ x A := by rfl
@[simp] theorem subst_lam (σ : Nat → DkTerm → DkTerm) (A M : DkTerm) :
    subst σ (.lam A M) = .lam A (subst σ M) := by rfl
@[simp] theorem subst_app (σ : Nat → DkTerm → DkTerm) (M N : DkTerm) :
    subst σ (.app M N) = .app (subst σ M) (subst σ N) := by rfl

end DkTerm

/-! ### Holide Term & Type Translation and Left Inverses (`main.tex:1344-1347`) -/

/-- Translate a HOL type operator head and already-translated argument types into `DkTerm`. -/
def transTyOp : String → List DkTerm → DkTerm
  | "bool", [] => .bool
  | "fun", [A, B] => .arr A B
  | name, args => .tyOp name args

/-- Holide translation `|A|` of a HOL type into a Dedukti term of sort `type`
(`main.tex:1344-1355`). -/
def transType : HolType → DkTerm
  | .tvar i => .tvar i
  | .tyOp name args => transTyOp name (args.attach.map fun ⟨a, _⟩ ↦ transType a)

theorem transType_tyOp (name : String) (args : List HolType) :
    transType (.tyOp name args) = transTyOp name (args.map transType) := by
  rw [transType]
  congr 1
  induction args with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def, List.cons.injEq,
      true_and]
    exact ih

@[simp] theorem transType_tvar (i : Nat) : transType (.tvar i) = .tvar i := by rw [transType]
@[simp] theorem transType_bool : transType .bool = .bool := by rw [transType_tyOp]; rfl
@[simp] theorem transType_arr (A B : HolType) :
    transType (A.arr B) = .arr (transType A) (transType B) := by rw [transType_tyOp]; rfl

/-- Left inverse decoding a Dedukti type expression back into `HolType`. -/
def decodeType : DkTerm → Option HolType
  | .tvar i => some (.tvar i)
  | .bool => some .bool
  | .arr A B => do some ((← decodeType A).arr (← decodeType B))
  | .tyOp name args => do some (.tyOp name (← decodeTypeList args))
  | _ => none
where
  /-- Decode a list of Dedukti type expressions. -/
  decodeTypeList : List DkTerm → Option (List HolType)
    | [] => some []
    | a :: as => do some ((← decodeType a) :: (← decodeTypeList as))

private theorem decodeType_transTyOp (name : String) (args : List HolType)
    (hlist : decodeType.decodeTypeList (args.map transType) = some args) :
    decodeType (transTyOp name (args.map transType)) = some (.tyOp name args) := by
  unfold transTyOp
  split
  · rename_i h1
    cases args with
    | nil => simp [decodeType]
    | cons _ _ => simp at h1
  · rename_i A₁ B₁ h1
    cases args with
    | nil => simp at h1
    | cons a as =>
      cases as with
      | nil => simp at h1
      | cons b bs =>
        cases bs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h1
          rcases h1 with ⟨rfl, rfl⟩
          simp only [List.map_cons, List.map_nil, decodeType.decodeTypeList] at hlist
          cases hA : decodeType (transType a) with
          | none => simp [hA] at hlist
          | some A' =>
            cases hB : decodeType (transType b) with
            | none => simp [hA, hB] at hlist
            | some B' =>
              have hEq : A' = a ∧ B' = b := by simpa [hA, hB] using hlist
              rcases hEq with ⟨rfl, rfl⟩
              simp [decodeType, hA, hB]
        | cons _ _ => simp at h1
  · simp [decodeType, hlist]

/-- `decodeType` is a left inverse of `transType`. -/
@[simp]
theorem decodeType_transType : ∀ A : HolType, decodeType (transType A) = some A
  | .tvar _ => by simp [decodeType]
  | .tyOp name args => by
    rw [transType_tyOp]
    exact decodeType_transTyOp name args (decodeTypeList_transType args)
where
  decodeTypeList_transType :
      ∀ args : List HolType, decodeType.decodeTypeList (args.map transType) = some args
    | [] => rfl
    | a :: as => by
      simp [decodeType.decodeTypeList, decodeType_transType a, decodeTypeList_transType as]

/-- `transType` is injective on all `HolType`s. -/
theorem transType_injective : Function.Injective transType := fun A B h ↦ by
  have h' := congrArg decodeType h
  simpa using h'

/-- If `arr |A₀| B = |Arr₀|`, then `Arr₀ = A₀ → B₀` and `B = |B₀|` for some `B₀`. -/
theorem transType_eq_arr_iff {Arr₀ A₀ : HolType} {B : DkTerm}
    (h : DkTerm.arr (transType A₀) B = transType Arr₀) :
    ∃ B₀ : HolType, Arr₀ = A₀.arr B₀ ∧ B = transType B₀ := by
  have hd := congrArg decodeType h
  cases hdec : decodeType B with
  | none => simp [decodeType, hdec] at hd
  | some B₀ =>
    have hArrEq : Arr₀ = A₀.arr B₀ := by
      simp [decodeType, hdec] at hd
      exact hd.symm
    subst hArrEq
    rw [transType_arr] at h
    exact ⟨B₀, rfl, (DkTerm.arr.inj h).2⟩

/-- Translate a HOL constant `(c, A)` into its Dedukti representation (`main.tex:1344-1347`). -/
def transConst : HolConst → HolType → DkTerm
  | .logic .imp, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] => .imp
  | .logic .forall_, .tyOp "fun" [.tyOp "fun" [A, .tyOp "bool" []], .tyOp "bool" []] =>
      .app .forall_ (transType A)
  | .logic .eq, .tyOp "fun" [A, .tyOp "fun" [B, .tyOp "bool" []]] =>
      if A = B then .app .eq_ (transType A)
      else .const (.logic .eq) (transType (A.arr (B.arr .bool)))
  | .logic .exists_, .tyOp "fun" [.tyOp "fun" [A, .tyOp "bool" []], .tyOp "bool" []] =>
      .app .exists_ (transType A)
  | .logic .top, .tyOp "bool" [] => .top
  | .logic .bot, .tyOp "bool" [] => .bot
  | .logic .and, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] => .and_
  | .logic .or, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [],
      .tyOp "bool" []]] => .or_
  | .logic .not, .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []] => .not_
  | c, A => .const c (transType A)

/-- Holide translation `|M|` of a HOL term into a Dedukti term (`main.tex:1344-1347`). -/
def transTerm : HolTerm → DkTerm
  | .bvar k => .bvar k
  | .fvar x A => .fvar x (transType A)
  | .const c A => transConst c A
  | .abs A M => .lam (transType A) (transTerm M)
  | .app M N => .app (transTerm M) (transTerm N)

/-- Exact Section 4.1 equation `|→| = imp` (`main.tex:1344`). -/
@[simp]
theorem transTerm_imp : transTerm HolTerm.impConst = .imp := by rfl

/-- Exact Section 4.1 equation `|∀_A| = forall |A|` (`main.tex:1345`). -/
@[simp]
theorem transTerm_forall (A : HolType) :
    transTerm (HolTerm.forallConst A) = .app .forall_ (transType A) := by rfl

/-- Exact Section 4.1 equation `|∀ (M : A)| = forall |A| |M|` (`main.tex:1346`). -/
theorem transTerm_forallApp (A : HolType) (M : HolTerm) :
    transTerm (HolTerm.forallApp A M) = .app (.app .forall_ (transType A)) (transTerm M) := by rfl

/-- Exact Section 4.1 equation `|M → N| = imp |M| |N|` (`main.tex:1347`). -/
theorem transTerm_impApp (M N : HolTerm) :
    transTerm (HolTerm.impApp M N) = DkTerm.impApp (transTerm M) (transTerm N) := by rfl

@[simp]
theorem transTerm_eqConst (A : HolType) :
    transTerm (HolTerm.eqConst A) = .app .eq_ (transType A) := by
  simp [transTerm, transConst]

theorem transTerm_eqApp (A : HolType) (s t : HolTerm) :
    transTerm (HolTerm.eqApp A s t) = DkTerm.eqApp (transType A) (transTerm s) (transTerm t) := by
  simp [transTerm, transConst]

theorem transTerm_forallAbs (A : HolType) (body : HolTerm) :
    transTerm (HolTerm.forallAbs A body) = DkTerm.forallAbs (transType A) (transTerm body) := by
  rfl

@[simp]
theorem transTerm_existsConst (A : HolType) :
    transTerm (HolTerm.existsConst A) = .app .exists_ (transType A) := by rfl

@[simp] theorem transTerm_top : transTerm HolTerm.topConst = .top := by rfl
@[simp] theorem transTerm_bot : transTerm HolTerm.botConst = .bot := by rfl
@[simp] theorem transTerm_and : transTerm HolTerm.andConst = .and_ := by rfl
@[simp] theorem transTerm_or : transTerm HolTerm.orConst = .or_ := by rfl
@[simp] theorem transTerm_not : transTerm HolTerm.notConst = .not_ := by rfl
@[simp] theorem transTerm_bvar (k : Nat) : transTerm (.bvar k) = .bvar k := by rfl
@[simp] theorem transTerm_fvar (x : Nat) (A : HolType) :
    transTerm (.fvar x A) = .fvar x (transType A) := by rfl
@[simp] theorem transTerm_abs (A : HolType) (M : HolTerm) :
    transTerm (.abs A M) = .lam (transType A) (transTerm M) := by rfl
@[simp] theorem transTerm_app (M N : HolTerm) :
    transTerm (.app M N) = .app (transTerm M) (transTerm N) := by rfl

/-- Left inverse decoding a Dedukti term back into `HolTerm`. -/
def decodeTerm : DkTerm → Option HolTerm
  | .bvar k => some (.bvar k)
  | .fvar x A => do some (.fvar x (← decodeType A))
  | .imp => some HolTerm.impConst
  | .top => some HolTerm.topConst
  | .bot => some HolTerm.botConst
  | .and_ => some HolTerm.andConst
  | .or_ => some HolTerm.orConst
  | .not_ => some HolTerm.notConst
  | .app .forall_ A => do some (HolTerm.forallConst (← decodeType A))
  | .app .eq_ A => do some (HolTerm.eqConst (← decodeType A))
  | .app .exists_ A => do some (HolTerm.existsConst (← decodeType A))
  | .const c A => do some (.const c (← decodeType A))
  | .lam A M => do some (.abs (← decodeType A) (← decodeTerm M))
  | .app M N => do some (.app (← decodeTerm M) (← decodeTerm N))
  | _ => none

private theorem transConst_ne_polyHead (c : HolConst) (A : HolType) :
    transConst c A ≠ .forall_ ∧ transConst c A ≠ .eq_ ∧ transConst c A ≠ .exists_ := by
  unfold transConst
  split
  all_goals try split
  all_goals simp

private theorem transTerm_ne_polyHead (M : HolTerm) :
    transTerm M ≠ .forall_ ∧ transTerm M ≠ .eq_ ∧ transTerm M ≠ .exists_ := by
  cases M with
  | const c A => exact transConst_ne_polyHead c A
  | _ => simp [transTerm]

private theorem decodeTerm_transConst (c : HolConst) (A : HolType) :
    decodeTerm (transConst c A) = some (.const c A) := by
  unfold transConst
  split
  all_goals try split
  all_goals
    first
    | (simp only [decodeTerm, decodeType_transType]; rfl)
    | simp [decodeTerm, *]

/-- `decodeTerm` is a left inverse of `transTerm` on all HOL terms. -/
@[simp]
theorem decodeTerm_transTerm : ∀ M : HolTerm, decodeTerm (transTerm M) = some M
  | .bvar _ => rfl
  | .fvar _ _ => by simp [transTerm, decodeTerm]
  | .const c A => decodeTerm_transConst c A
  | .abs A M => by simp [transTerm, decodeTerm, decodeTerm_transTerm M]
  | .app M N => by
    have ⟨h1, h2, h3⟩ := transTerm_ne_polyHead M
    have ihM := decodeTerm_transTerm M
    have ihN := decodeTerm_transTerm N
    cases hM : transTerm M <;> simp_all [decodeTerm]

/-- `transTerm` is injective on all `HolTerm`s. -/
theorem transTerm_injective : Function.Injective transTerm := fun M N h ↦ by
  have h' := congrArg decodeTerm h
  simpa using h'

/-! ### Commutation of `transTerm` with Syntactic Operations -/

private theorem openTerm_transType (k : Nat) (u : DkTerm) (A : HolType) :
    DkTerm.openTerm k u (transType A) = transType A := by
  cases A with
  | tvar _ => simp [DkTerm.openTerm]
  | tyOp name args =>
    rw [transType_tyOp]
    unfold transTyOp; split <;> rfl

private theorem openTerm_transConst (k : Nat) (u : DkTerm) (c : HolConst) (A : HolType) :
    DkTerm.openTerm k u (transConst c A) = transConst c A := by
  unfold transConst
  split
  all_goals try split
  all_goals first | rfl | (simp only [DkTerm.openTerm]; congr 1; exact openTerm_transType _ _ _)

theorem transTerm_openTerm (k : Nat) (u : HolTerm) :
    ∀ M : HolTerm, transTerm (HolTerm.openTerm k u M) =
      DkTerm.openTerm k (transTerm u) (transTerm M)
  | .bvar j => by
    simp only [HolTerm.openTerm_bvar, transTerm_bvar, DkTerm.openTerm]
    split <;> rfl
  | .fvar _ _ => by simp [DkTerm.openTerm]
  | .const c A => by simp [transTerm, openTerm_transConst]
  | .abs A M => by simp [transTerm_openTerm (k + 1) u M]
  | .app M N => by simp [transTerm_openTerm k u M, transTerm_openTerm k u N]

theorem transTerm_open0 (u M : HolTerm) :
    transTerm (HolTerm.open0 u M) = DkTerm.open0 (transTerm u) (transTerm M) :=
  transTerm_openTerm 0 u M

private theorem closeTerm_transType (k x : Nat) (A : DkTerm) (B : HolType) :
    DkTerm.closeTerm k x A (transType B) = transType B := by
  cases B with
  | tvar _ => simp [DkTerm.closeTerm]
  | tyOp name args =>
    rw [transType_tyOp]
    unfold transTyOp; split <;> rfl

private theorem closeTerm_transConst (k x : Nat) (A : DkTerm) (c : HolConst) (B : HolType) :
    DkTerm.closeTerm k x A (transConst c B) = transConst c B := by
  unfold transConst
  split
  all_goals try split
  all_goals first | rfl | (simp only [DkTerm.closeTerm]; congr 1; exact closeTerm_transType _ _ _ _)

theorem transTerm_closeTerm (k x : Nat) (A : HolType) :
    ∀ M : HolTerm, transTerm (HolTerm.closeTerm k x A M) =
      DkTerm.closeTerm k x (transType A) (transTerm M)
  | .bvar _ => by simp [DkTerm.closeTerm]
  | .fvar y B => by
    simp only [HolTerm.closeTerm_fvar, transTerm_fvar, DkTerm.closeTerm]
    by_cases hx : y = x
    · by_cases hB : B = A
      · subst hx; subst hB; simp
      · have hTB : transType B ≠ transType A := fun h ↦ hB (transType_injective h)
        simp [hx, hB, hTB]
    · simp [hx]
  | .const c B => by simp [transTerm, closeTerm_transConst]
  | .abs B M => by simp [transTerm_closeTerm (k + 1) x A M, DkTerm.closeTerm]
  | .app M N => by simp [transTerm_closeTerm k x A M, transTerm_closeTerm k x A N, DkTerm.closeTerm]

theorem transTerm_close0 (x : Nat) (A : HolType) (M : HolTerm) :
    transTerm (HolTerm.close0 x A M) = DkTerm.close0 x (transType A) (transTerm M) :=
  transTerm_closeTerm 0 x A M

private theorem dkFv_transType (A : HolType) : DkTerm.fv (transType A) = ∅ := by
  cases A with
  | tvar _ => simp [DkTerm.fv]
  | tyOp name args => rw [transType_tyOp]; unfold transTyOp; split <;> rfl

private theorem dkFv_transConst (c : HolConst) (A : HolType) :
    DkTerm.fv (transConst c A) = ∅ := by
  unfold transConst
  split
  all_goals try split
  all_goals simp [DkTerm.fv, dkFv_transType]

theorem dkFv_transTerm :
    ∀ M : HolTerm, DkTerm.fv (transTerm M) = M.fv.image (fun p ↦ (p.1, transType p.2))
  | .bvar _ => by simp [DkTerm.fv]
  | .fvar x A => by simp [DkTerm.fv]
  | .const c A => by simp [transTerm, dkFv_transConst]
  | .abs A M => by simp [DkTerm.fv, dkFv_transTerm M]
  | .app M N => by simp [DkTerm.fv, dkFv_transTerm M, dkFv_transTerm N, Finset.image_union]

theorem mem_dkFvCtx_image_transTerm (Γ : Finset HolTerm) (x : Nat) (A : HolType) :
    (x, transType A) ∈ DkTerm.fvCtx (Γ.image transTerm) ↔ (x, A) ∈ HolTerm.fvCtx Γ := by
  simp only [DkTerm.fvCtx, Finset.mem_biUnion, Finset.mem_image, HolTerm.mem_fvCtx]
  constructor
  · rintro ⟨_, ⟨M, hM, rfl⟩, hv⟩
    rw [dkFv_transTerm, Finset.mem_image] at hv
    rcases hv with ⟨⟨y, B⟩, hyB, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, hBA⟩
    exact ⟨M, hM, transType_injective hBA ▸ hyB⟩
  · rintro ⟨M, hM, hv⟩
    refine ⟨transTerm M, ⟨M, hM, rfl⟩, ?_⟩
    rw [dkFv_transTerm, Finset.mem_image]
    exact ⟨(x, A), hv, rfl⟩

private theorem dkSubst_transType (σ : Nat → DkTerm → DkTerm) (A : HolType) :
    DkTerm.subst σ (transType A) = transType A := by
  cases A with
  | tvar _ => simp [DkTerm.subst]
  | tyOp name args => rw [transType_tyOp]; unfold transTyOp; split <;> rfl

theorem dkSubst_transConst (σ : Nat → DkTerm → DkTerm) (c : HolConst) (A : HolType) :
    DkTerm.subst σ (transConst c A) = transConst c A := by
  unfold transConst
  split
  all_goals try split
  all_goals simp [DkTerm.subst, dkSubst_transType]

/-- Lift a HOL free-variable substitution `σ` to Dedukti terms. -/
def liftSubst (σ : Nat → HolType → HolTerm) : Nat → DkTerm → DkTerm :=
  fun x A ↦ match decodeType A with
    | some A₀ => transTerm (σ x A₀)
    | none => .fvar x A

@[simp]
theorem liftSubst_transType (σ : Nat → HolType → HolTerm) (x : Nat) (A : HolType) :
    liftSubst σ x (transType A) = transTerm (σ x A) := by
  simp [liftSubst]

theorem transTerm_subst (σ : Nat → HolType → HolTerm) :
    ∀ M : HolTerm, transTerm (HolTerm.subst σ M) = DkTerm.subst (liftSubst σ) (transTerm M)
  | .bvar _ => by simp [DkTerm.subst]
  | .fvar x A => by simp [liftSubst]
  | .const c A => by simp [transTerm, dkSubst_transConst]
  | .abs A M => by simp [transTerm_subst σ M]
  | .app M N => by simp [transTerm_subst σ M, transTerm_subst σ N]

/-- Any Dedukti substitution agreeing with `σ₀` on translated types commutes with `transTerm`. -/
theorem dkSubst_transTerm_eq {σ : Nat → DkTerm → DkTerm} {σ₀ : Nat → HolType → HolTerm}
    (hσ : ∀ (x : Nat) (A₀ : HolType), σ x (transType A₀) = transTerm (σ₀ x A₀)) :
    ∀ M : HolTerm, DkTerm.subst σ (transTerm M) = transTerm (HolTerm.subst σ₀ M)
  | .bvar _ => by simp [DkTerm.subst]
  | .fvar x A => by simp [hσ]
  | .const c A => by simp [transTerm, dkSubst_transConst]
  | .abs A M => by simp [dkSubst_transTerm_eq hσ M]
  | .app M N => by simp [dkSubst_transTerm_eq hσ M, dkSubst_transTerm_eq hσ N]

private theorem instTy_transTyOp (θ : Nat → DkTerm) (name : String) (args : List DkTerm) :
    DkTerm.instTy θ (transTyOp name args) = transTyOp name (args.map (DkTerm.instTy θ)) := by
  unfold transTyOp
  split
  · simp [DkTerm.instTy]
  · simp [DkTerm.instTy]
  · rename_i h1 h2
    rw [DkTerm.instTy_tyOp]
    have hnb : ¬(name = "bool" ∧ args.map (DkTerm.instTy θ) = []) := by
      rintro ⟨rfl, hm⟩
      exact h1 rfl (List.map_eq_nil_iff.mp hm)
    have hnf : ¬(name = "fun" ∧ ∃ A B, args.map (DkTerm.instTy θ) = [A, B]) := by
      rintro ⟨rfl, A, B, hm⟩
      cases args with
      | nil => simp at hm
      | cons a as =>
        cases as with
        | nil => simp at hm
        | cons b bs =>
          cases bs with
          | nil => exact h2 a b rfl rfl
          | cons _ _ => simp at hm
    split
    · rename_i hm; exfalso; exact hnb ⟨rfl, hm⟩
    · rename_i A B hm; exfalso; exact hnf ⟨rfl, A, B, hm⟩
    · rfl

theorem transType_inst (θ : Nat → HolType) :
    ∀ A : HolType, transType (HolType.inst θ A) =
      DkTerm.instTy (fun α ↦ transType (θ α)) (transType A)
  | .tvar _ => by simp [DkTerm.instTy]
  | .tyOp name args => by
    rw [HolType.inst_tyOp, transType_tyOp, transType_tyOp, instTy_transTyOp, List.map_map,
      List.map_map]
    congr 1
    exact transType_inst_list θ args
where
  transType_inst_list (θ : Nat → HolType) :
      ∀ args : List HolType,
        args.map (transType ∘ HolType.inst θ) =
          args.map (DkTerm.instTy (fun α ↦ transType (θ α)) ∘ transType)
    | [] => rfl
    | a :: as => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨transType_inst θ a, transType_inst_list θ as⟩

theorem transTerm_instTy {sig : ConstSig} (θ : Nat → HolType) :
    ∀ {B : List HolType} {M : HolTerm} {A : HolType},
      HolTerm.HasType sig B M A →
      transTerm (HolTerm.instTy θ M) = DkTerm.instTy (fun α ↦ transType (θ α)) (transTerm M)
  | _, _, _, .bvar _ => by simp [DkTerm.instTy]
  | _, _, _, .fvar => by simp [DkTerm.instTy, transType_inst]
  | _, .const c A, _, .const hc => by
    rw [HolTerm.instTy_const]
    cases c with
    | user s => simp [transTerm, transConst, DkTerm.instTy, transType_inst]
    | logic k =>
      cases k with
      | eq =>
        rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
        simp [DkTerm.instTy, transType_inst]
      | forall_ =>
        rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
        simp [DkTerm.instTy, transType_inst]
      | exists_ =>
        rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
        simp [DkTerm.instTy, transType_inst]
      | imp => rw [ConstSig.isInstance_imp_iff.mp hc]; simp [DkTerm.instTy]
      | top => rw [ConstSig.isInstance_top_iff.mp hc]; simp [DkTerm.instTy]
      | bot => rw [ConstSig.isInstance_bot_iff.mp hc]; simp [DkTerm.instTy]
      | and => rw [ConstSig.isInstance_and_iff.mp hc]; simp [DkTerm.instTy]
      | or => rw [ConstSig.isInstance_or_iff.mp hc]; simp [DkTerm.instTy]
      | not => rw [ConstSig.isInstance_not_iff.mp hc]; simp [DkTerm.instTy]
  | _, _, _, .abs hM => by
    simp [HolTerm.instTy_abs, DkTerm.instTy, transType_inst, transTerm_instTy θ hM]
  | _, _, _, .app hM hN => by
    simp [HolTerm.instTy_app, DkTerm.instTy, transTerm_instTy θ hM, transTerm_instTy θ hN]

/-! ### Dedukti $\lambda\Pi$-Calculus Modulo Typing (`main.tex:1343-1356`) -/

/-- Classifiers (Dedukti types) for HOL types and terms in the Holide embedding
(`main.tex:1353-1355`): `type`, `term A`, function arrows `T₁ → T₂`, and dependent products
`Π α : type. F α`. -/
inductive DkClassifier : Type where
  /-- The sort `type` of embedded HOL types. -/
  | typeSort : DkClassifier
  /-- The decoding `term A` of an embedded HOL type `A : type`. -/
  | term (A : DkTerm) : DkClassifier
  /-- Non-dependent Dedukti function space `T₁ → T₂`. -/
  | arr (dom cod : DkClassifier) : DkClassifier
  /-- Dependent product over HOL types `Π α : type. F α`. -/
  | piType (body : DkTerm → DkClassifier) : DkClassifier

/-- Holide conversion relation on Dedukti classifiers generated by the Cousineau–Dowek rewrite rule
`term (arr α β) ↪ term α → term β` (`main.tex:1341-1355`). -/
inductive DkConv : DkClassifier → DkClassifier → Prop where
  /-- The Holide rewrite rule `term (arr A B) ≡ term A → term B`. -/
  | arrRewrite (A B : DkTerm) : DkConv (.term (.arr A B)) (.arr (.term A) (.term B))
  /-- Reflexivity. -/
  | refl (T : DkClassifier) : DkConv T T
  /-- Symmetry. -/
  | symm {T₁ T₂ : DkClassifier} : DkConv T₁ T₂ → DkConv T₂ T₁
  /-- Transitivity. -/
  | trans {T₁ T₂ T₃ : DkClassifier} : DkConv T₁ T₂ → DkConv T₂ T₃ → DkConv T₁ T₃
  /-- Congruence under `arr`. -/
  | arrCongr {A₁ A₂ B₁ B₂ : DkClassifier} :
      DkConv A₁ A₂ → DkConv B₁ B₂ → DkConv (.arr A₁ B₁) (.arr A₂ B₂)

/-- Normalizing classifier projection collapsing `term A → term B` back to `arr A B`. -/
def DkClassifier.toTerm? : DkClassifier → Option DkTerm
  | .term A => some A
  | .arr T₁ T₂ => do some (.arr (← T₁.toTerm?) (← T₂.toTerm?))
  | .typeSort => none
  | .piType _ => none

theorem DkConv.toTerm?_eq {T₁ T₂ : DkClassifier} (h : DkConv T₁ T₂) :
    T₁.toTerm? = T₂.toTerm? := by
  induction h with
  | arrRewrite _ _ => rfl
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | arrCongr _ _ ih₁ ih₂ => simp [DkClassifier.toTerm?, ih₁, ih₂]

theorem DkConv.typeSort_iff {T₁ T₂ : DkClassifier} (h : DkConv T₁ T₂) :
    T₁ = .typeSort ↔ T₂ = .typeSort := by
  induction h with
  | arrRewrite _ _ => simp
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | arrCongr _ _ _ _ => simp

theorem DkConv.piType_iff {T₁ T₂ : DkClassifier} (h : DkConv T₁ T₂) (F : DkTerm → DkClassifier) :
    T₁ = .piType F ↔ T₂ = .piType F := by
  induction h with
  | arrRewrite _ _ => simp
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | arrCongr _ _ _ _ => simp

/-- Holide $\lambda\Pi$-calculus Modulo typing judgment `sig; B ⊢_dk t : T`, featuring the exact
Section 4.1 declarations `imp : term bool → term bool → term bool` (`main.tex:1353`) and
`forall : Π α : type. term (arr α bool) → term bool` (`main.tex:1354`) modulo `DkConv`. -/
inductive DkHasType (sig : ConstSig) : List DkTerm → DkTerm → DkClassifier → Prop where
  /-- Type variable `α : type`. -/
  | tvar {B : List DkTerm} (i : Nat) : DkHasType sig B (.tvar i) .typeSort
  /-- Boolean type `bool : type`. -/
  | bool {B : List DkTerm} : DkHasType sig B .bool .typeSort
  /-- Function type `arr A B : type`. -/
  | arr {B : List DkTerm} {A C : DkTerm} :
      DkHasType sig B A .typeSort → DkHasType sig B C .typeSort →
      DkHasType sig B (.arr A C) .typeSort
  /-- User type operator `p(A₁, ..., Aₙ) : type` (excluding `bool()` and binary `fun`). -/
  | tyOp {B : List DkTerm} {name : String} {args : List DkTerm}
      (hnotBool : name ≠ "bool" ∨ args ≠ [])
      (hnotFun : name ≠ "fun" ∨ args.length ≠ 2)
      (hargs : ∀ a ∈ args, DkHasType sig B a .typeSort) :
      DkHasType sig B (.tyOp name args) .typeSort
  /-- Bound term variable `bvar k : term A`. -/
  | bvar {B : List DkTerm} {k : Nat} {A : DkTerm} (hk : B[k]? = some A) :
      DkHasType sig B (.bvar k) (.term A)
  /-- Free term variable `x : term A`. -/
  | fvar {B : List DkTerm} (x : Nat) {A : DkTerm} :
      DkHasType sig B A .typeSort → DkHasType sig B (.fvar x A) (.term A)
  /-- `imp : term bool → term bool → term bool` (`main.tex:1353`). -/
  | imp {B : List DkTerm} :
      DkHasType sig B .imp (.arr (.term .bool) (.arr (.term .bool) (.term .bool)))
  /-- `forall : Π α : type. term (arr α bool) → term bool` (`main.tex:1354`). -/
  | forall_ {B : List DkTerm} :
      DkHasType sig B .forall_ (.piType fun α ↦ .arr (.term (.arr α .bool)) (.term .bool))
  /-- `eq : Π α : type. term α → term α → term bool`. -/
  | eq_ {B : List DkTerm} :
      DkHasType sig B .eq_ (.piType fun α ↦ .arr (.term α) (.arr (.term α) (.term .bool)))
  /-- `exists : Π α : type. term (arr α bool) → term bool`. -/
  | exists_ {B : List DkTerm} :
      DkHasType sig B .exists_ (.piType fun α ↦ .arr (.term (.arr α .bool)) (.term .bool))
  /-- `top : term bool`. -/
  | top {B : List DkTerm} : DkHasType sig B .top (.term .bool)
  /-- `bot : term bool`. -/
  | bot {B : List DkTerm} : DkHasType sig B .bot (.term .bool)
  /-- `and : term bool → term bool → term bool`. -/
  | and_ {B : List DkTerm} :
      DkHasType sig B .and_ (.arr (.term .bool) (.arr (.term .bool) (.term .bool)))
  /-- `or : term bool → term bool → term bool`. -/
  | or_ {B : List DkTerm} :
      DkHasType sig B .or_ (.arr (.term .bool) (.arr (.term .bool) (.term .bool)))
  /-- `not : term bool → term bool`. -/
  | not_ {B : List DkTerm} :
      DkHasType sig B .not_ (.arr (.term .bool) (.term .bool))
  /-- User constant instance `c : term |A|`. -/
  | userConst {B : List DkTerm} {name : String} {A : HolType}
      (h : sig.IsInstance (.user name) A) :
      DkHasType sig B (.const (.user name) (transType A)) (.term (transType A))
  /-- λ-abstraction `λ x : term A. M : term A → term C`. -/
  | lam {B : List DkTerm} {A body C : DkTerm} :
      DkHasType sig B A .typeSort → DkHasType sig (A :: B) body (.term C) →
      DkHasType sig B (.lam A body) (.arr (.term A) (.term C))
  /-- Non-dependent application `M N`. -/
  | app {B : List DkTerm} {M N : DkTerm} {T₁ T₂ : DkClassifier} :
      DkHasType sig B M (.arr T₁ T₂) → DkHasType sig B N T₁ →
      DkHasType sig B (.app M N) T₂
  /-- Dependent type application `M A` for `M : Π α : type. F α`. -/
  | appType {B : List DkTerm} {M A : DkTerm} {F : DkTerm → DkClassifier} :
      DkHasType sig B M (.piType F) → DkHasType sig B A .typeSort →
      DkHasType sig B (.app M A) (F A)
  /-- Conversion modulo the Holide rewrite rule `term (arr α β) ↪ term α → term β`. -/
  | conv {B : List DkTerm} {M : DkTerm} {T₁ T₂ : DkClassifier} :
      DkHasType sig B M T₁ → DkConv T₁ T₂ → DkHasType sig B M T₂

private theorem transTyOp_hasType {sig : ConstSig} {B : List DkTerm} {name : String}
    {args : List DkTerm} (hargs : ∀ a ∈ args, DkHasType sig B a .typeSort) :
    DkHasType sig B (transTyOp name args) .typeSort := by
  unfold transTyOp
  split
  · exact .bool
  · rename_i A C
    exact .arr (hargs A (by simp)) (hargs C (by simp))
  · rename_i h1 h2
    refine .tyOp ?_ ?_ hargs
    · by_cases hn : name = "bool"
      · exact Or.inr (fun he ↦ h1 hn he)
      · exact Or.inl hn
    · by_cases hn : name = "fun"
      · refine Or.inr (fun hlen ↦ ?_)
        cases args with
        | nil => simp at hlen
        | cons a as =>
          cases as with
          | nil => simp at hlen
          | cons b bs =>
            cases bs with
            | nil => exact h2 a b hn rfl
            | cons _ _ => simp at hlen
      · exact Or.inl hn

/-- Every translated HOL type has Dedukti sort `type`. -/
theorem transType_hasType {sig : ConstSig} {B : List DkTerm} :
    ∀ A : HolType, DkHasType sig B (transType A) .typeSort
  | .tvar i => by rw [transType_tvar]; exact .tvar i
  | .tyOp name args => by
    rw [transType_tyOp]
    refine transTyOp_hasType ?_
    intro a ha
    rcases List.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
    have : sizeOf a₀ < sizeOf (HolType.tyOp name args) := by
      have hlt := List.sizeOf_lt_of_mem ha₀
      simp only [HolType.tyOp.sizeOf_spec]
      omega
    exact transType_hasType a₀

/-- **Term Typing Preservation (`main.tex:1344-1356`)**: Every well-typed HOL term `M : A`
translates to a well-typed Dedukti term `|M| : term |A|` in the Holide $\lambda\Pi$-calculus
Modulo signature using `imp`, `forall`, and `term (arr α β) ↪ term α → term β`. -/
theorem transTerm_hasType {sig : ConstSig} {B : List HolType} {M : HolTerm} {A : HolType}
    (h : HolTerm.HasType sig B M A) :
    DkHasType sig (B.map transType) (transTerm M) (.term (transType A)) := by
  induction h with
  | bvar hk => exact .bvar (by simp [hk])
  | fvar => exact .fvar _ (transType_hasType _)
  | const hc =>
    rename_i c A
    cases c with
    | user s =>
      simp only [transTerm, transConst]
      exact DkHasType.userConst hc
    | logic k =>
      cases k with
      | imp =>
        rw [ConstSig.isInstance_imp_iff.mp hc]
        simp only [transType_arr, transType_bool]
        exact .conv .imp (.symm (.trans (.arrRewrite _ _)
          (.arrCongr (.refl _) (.arrRewrite _ _))))
      | forall_ =>
        rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
        simp only [transType_arr, transType_bool]
        exact .conv (.appType .forall_ (transType_hasType T)) (.symm (.arrRewrite _ _))
      | eq =>
        rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
        simp only [transTerm_eqConst, transType_arr, transType_bool]
        exact .conv (.appType .eq_ (transType_hasType T))
          (.symm (.trans (.arrRewrite _ _) (.arrCongr (.refl _) (.arrRewrite _ _))))
      | exists_ =>
        rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
        simp only [transType_arr, transType_bool]
        exact .conv (.appType .exists_ (transType_hasType T)) (.symm (.arrRewrite _ _))
      | top => rw [ConstSig.isInstance_top_iff.mp hc, transType_bool]; exact .top
      | bot => rw [ConstSig.isInstance_bot_iff.mp hc, transType_bool]; exact .bot
      | and =>
        rw [ConstSig.isInstance_and_iff.mp hc]
        simp only [transType_arr, transType_bool]
        exact .conv .and_ (.symm (.trans (.arrRewrite _ _)
          (.arrCongr (.refl _) (.arrRewrite _ _))))
      | or =>
        rw [ConstSig.isInstance_or_iff.mp hc]
        simp only [transType_arr, transType_bool]
        exact .conv .or_ (.symm (.trans (.arrRewrite _ _)
          (.arrCongr (.refl _) (.arrRewrite _ _))))
      | not =>
        rw [ConstSig.isInstance_not_iff.mp hc]
        simp only [transType_arr, transType_bool]
        exact .conv .not_ (.symm (.arrRewrite _ _))
  | abs _ ih =>
    simp only [transType_arr]
    exact .conv (.lam (transType_hasType _) ih) (.symm (.arrRewrite _ _))
  | app _ _ ihM ihN =>
    rw [transType_arr] at ihM
    exact .app (.conv ihM (.arrRewrite _ _)) ihN

private def DkReflectInv (sig : ConstSig) (B : List HolType) (t : DkTerm)
    (T : DkClassifier) : Prop :=
  (T = .typeSort ∧ ∃ A₀ : HolType, t = transType A₀) ∨
  (∃ A₀ : HolType, ∃ M₀ : HolTerm,
    T.toTerm? = some (transType A₀) ∧ t = transTerm M₀ ∧ HolTerm.HasType sig B M₀ A₀) ∨
  (t = .forall_ ∧ T = .piType fun α ↦ .arr (.term (.arr α .bool)) (.term .bool)) ∨
  (t = .eq_ ∧ T = .piType fun α ↦ .arr (.term α) (.arr (.term α) (.term .bool))) ∨
  (t = .exists_ ∧ T = .piType fun α ↦ .arr (.term (.arr α .bool)) (.term .bool))

private theorem reflectInv_typeSort_list {sig : ConstSig} {B : List HolType} :
    ∀ l : List DkTerm, (∀ a ∈ l, DkReflectInv sig B a .typeSort) →
      ∃ l₀ : List HolType, l = l₀.map transType
  | [], _ => ⟨[], rfl⟩
  | a :: as, h => by
    rcases h a (List.mem_cons_self ..) with
      ⟨_, A₀, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · rcases reflectInv_typeSort_list as (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) with
        ⟨as₀, rfl⟩
      exact ⟨A₀ :: as₀, rfl⟩
    all_goals simp [DkClassifier.toTerm?] at h1

private theorem dkHasType_reflect_aux {sig : ConstSig} :
    ∀ {B_dk : List DkTerm} {t : DkTerm} {T : DkClassifier},
      DkHasType sig B_dk t T →
      ∀ B : List HolType, B_dk = B.map transType → DkReflectInv sig B t T := by
  intro B_dk t T h
  induction h with
  | tvar i => intro B _; exact Or.inl ⟨rfl, .tvar i, by simp⟩
  | bool => intro B _; exact Or.inl ⟨rfl, .bool, by simp⟩
  | arr _ _ ih₁ ih₂ =>
    intro B hB
    rcases ih₁ B hB with ⟨_, A₁, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · rcases ih₂ B hB with ⟨_, A₂, rfl⟩ | ⟨_, _, h2, _, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · exact Or.inl ⟨rfl, A₁.arr A₂, by simp⟩
      all_goals simp [DkClassifier.toTerm?] at h2
    all_goals simp [DkClassifier.toTerm?] at h1
  | @tyOp B_dk name args hnb hnf _ ih =>
    intro B hB
    rcases reflectInv_typeSort_list args (fun a ha ↦ ih a ha B hB) with ⟨args₀, rfl⟩
    refine Or.inl ⟨rfl, .tyOp name args₀, ?_⟩
    rw [transType_tyOp]
    unfold transTyOp
    split
    · rename_i hm; exfalso; rcases hnb with h | h
      · exact h rfl
      · exact h hm
    · rename_i A₁ B₁ hm; exfalso; rcases hnf with h | h
      · exact h rfl
      · exact h (by simp [hm])
    · rfl
  | bvar hk =>
    intro B hB
    subst hB
    rw [List.getElem?_map, Option.map_eq_some_iff] at hk
    rcases hk with ⟨A₀, hk₀, rfl⟩
    exact Or.inr (Or.inl ⟨A₀, .bvar _, rfl, rfl, .bvar hk₀⟩)
  | fvar x _ ih =>
    intro B hB
    rcases ih B hB with ⟨_, A₀, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · exact Or.inr (Or.inl ⟨A₀, .fvar x A₀, rfl, rfl, .fvar⟩)
    all_goals simp [DkClassifier.toTerm?] at h1
  | imp =>
    intro B _
    exact Or.inr (Or.inl ⟨HolType.bool.arr (HolType.bool.arr .bool), HolTerm.impConst,
      by simp [DkClassifier.toTerm?], rfl, .const sig.isInstance_imp⟩)
  | forall_ => intro B _; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | eq_ => intro B _; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | exists_ => intro B _; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  | top =>
    intro B _
    exact Or.inr (Or.inl ⟨.bool, HolTerm.topConst, by simp [DkClassifier.toTerm?], rfl,
      .const sig.isInstance_top⟩)
  | bot =>
    intro B _
    exact Or.inr (Or.inl ⟨.bool, HolTerm.botConst, by simp [DkClassifier.toTerm?], rfl,
      .const sig.isInstance_bot⟩)
  | and_ =>
    intro B _
    exact Or.inr (Or.inl ⟨HolType.bool.arr (HolType.bool.arr .bool), HolTerm.andConst,
      by simp [DkClassifier.toTerm?], rfl, .const sig.isInstance_and⟩)
  | or_ =>
    intro B _
    exact Or.inr (Or.inl ⟨HolType.bool.arr (HolType.bool.arr .bool), HolTerm.orConst,
      by simp [DkClassifier.toTerm?], rfl, .const sig.isInstance_or⟩)
  | not_ =>
    intro B _
    exact Or.inr (Or.inl ⟨HolType.bool.arr .bool, HolTerm.notConst,
      by simp [DkClassifier.toTerm?], rfl, .const sig.isInstance_not⟩)
  | userConst hc =>
    intro B _
    exact Or.inr (Or.inl ⟨_, .const (.user _) _, rfl, by simp [transTerm, transConst], .const hc⟩)
  | lam _ _ ihA ihBody =>
    intro B hB
    rcases ihA B hB with ⟨_, A₀, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · rcases ihBody (A₀ :: B) (by simp [hB]) with
          ⟨h2, _⟩ | ⟨C₀, body₀, hC, rfl, hbody⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · simp at h2
      · simp only [DkClassifier.toTerm?, Option.some.injEq] at hC
        exact Or.inr (Or.inl ⟨A₀.arr C₀, .abs A₀ body₀, by simp [DkClassifier.toTerm?, hC],
          rfl, .abs hbody⟩)
      all_goals simp at h2
    all_goals simp [DkClassifier.toTerm?] at h1
  | @app B_dk M N T₁ T₂ _ _ ihM ihN =>
    intro B hB
    rcases ihM B hB with ⟨h1, _⟩ | ⟨Arr₀, M₀, hArr, rfl, hM⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · simp at h1
    · rcases ihN B hB with ⟨h2, _⟩ | ⟨D₀, N₀, hD, rfl, hN⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
      · simp [DkClassifier.toTerm?, h2] at hArr
      · simp only [DkClassifier.toTerm?, hD] at hArr
        cases hT2 : T₂.toTerm? with
        | none => simp [hT2] at hArr
        | some C_dk =>
          have hArr' : (transType D₀).arr C_dk = transType Arr₀ := by simpa [hT2] using hArr
          cases hdec : decodeType C_dk with
          | none =>
            have hd := congrArg decodeType hArr'
            simp [decodeType, hdec] at hd
          | some C₀ =>
            have hArrEq : Arr₀ = D₀.arr C₀ := by
              have hd := congrArg decodeType hArr'
              simp [decodeType, hdec] at hd
              exact hd.symm
            subst hArrEq
            rw [transType_arr] at hArr'
            have hCeq : C_dk = transType C₀ := (DkTerm.arr.inj hArr').2
            exact Or.inr (Or.inl ⟨C₀, .app M₀ N₀, by rw [hT2, hCeq], rfl, .app hM hN⟩)
      all_goals simp [DkClassifier.toTerm?, h2] at hArr
    all_goals simp at h1
  | appType _ _ ihM ihA =>
    intro B hB
    rcases ihA B hB with ⟨_, A₀, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
    · rcases ihM B hB with ⟨h2, _⟩ | ⟨_, _, h2, _, _⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · simp at h2
      · simp [DkClassifier.toTerm?] at h2
      · injection h2 with hF; rw [hF]
        exact Or.inr (Or.inl ⟨(A₀.arr .bool).arr .bool, HolTerm.forallConst A₀,
          by simp [DkClassifier.toTerm?], rfl, .const (sig.isInstance_forall A₀)⟩)
      · injection h2 with hF; rw [hF]
        exact Or.inr (Or.inl ⟨A₀.arr (A₀.arr .bool), HolTerm.eqConst A₀,
          by simp [DkClassifier.toTerm?], by simp, .const (sig.isInstance_eq A₀)⟩)
      · injection h2 with hF; rw [hF]
        exact Or.inr (Or.inl ⟨(A₀.arr .bool).arr .bool, HolTerm.existsConst A₀,
          by simp [DkClassifier.toTerm?], rfl, .const (sig.isInstance_exists A₀)⟩)
    all_goals simp [DkClassifier.toTerm?] at h1
  | conv _ hconv ih =>
    intro B hB
    rcases ih B hB with ⟨h1, A₀, rfl⟩ | ⟨A₀, M₀, h1, rfl, hM⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
    · exact Or.inl ⟨hconv.typeSort_iff.mp h1, A₀, rfl⟩
    · exact Or.inr (Or.inl ⟨A₀, M₀, hconv.toTerm?_eq.symm.trans h1, rfl, hM⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, (hconv.piType_iff _).mp h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (hconv.piType_iff _).mp h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (hconv.piType_iff _).mp h1⟩)))

/-- Reflection of Dedukti type expressions back to `HolType`. -/
theorem dkHasType_typeSort_reflect {sig : ConstSig} {B : List HolType} {A : DkTerm}
    (h : DkHasType sig (B.map transType) A .typeSort) :
    ∃ A₀ : HolType, A = transType A₀ := by
  rcases dkHasType_reflect_aux h B rfl with
    ⟨_, A₀, rfl⟩ | ⟨_, _, h1, _, _⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
  · exact ⟨A₀, rfl⟩
  all_goals simp [DkClassifier.toTerm?] at h1

/-- Reflection of Dedukti terms of type `term |A|` back to well-typed HOL terms. -/
theorem dkHasType_term_reflect {sig : ConstSig} {B : List HolType} {t : DkTerm} {A : HolType}
    (h : DkHasType sig (B.map transType) t (.term (transType A))) :
    ∃ M : HolTerm, t = transTerm M ∧ HolTerm.HasType sig B M A := by
  rcases dkHasType_reflect_aux h B rfl with
    ⟨h1, _⟩ | ⟨A₀, M₀, h1, rfl, hM⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
  · simp at h1
  · simp only [DkClassifier.toTerm?, Option.some.injEq] at h1
    rcases transType_injective h1 with rfl
    exact ⟨M₀, rfl, hM⟩
  all_goals simp at h1

/-! ### Inversion Lemmas for Translated Application Forms -/

theorem transTerm_eq_eqApp_iff {M : HolTerm} {A s t : DkTerm} :
    transTerm M = DkTerm.eqApp A s t →
    ∃ A₀ s₀ t₀, A = transType A₀ ∧ s = transTerm s₀ ∧ t = transTerm t₀ ∧
      M = HolTerm.eqApp A₀ s₀ t₀ := by
  intro h
  cases M with
  | app M₁ t₀ =>
    cases M₁ with
    | app M₂ s₀ =>
      simp only [transTerm_app, DkTerm.eqApp, DkTerm.app.injEq] at h
      rcases h with ⟨⟨h2, rfl⟩, rfl⟩
      have hdec := congrArg decodeTerm h2
      simp only [decodeTerm_transTerm, decodeTerm] at hdec
      cases hA : decodeType A with
      | none => simp [hA] at hdec
      | some A₀ =>
        have hM₂ : M₂ = HolTerm.eqConst A₀ := by simpa [hA] using hdec
        subst hM₂
        simp only [transTerm_eqConst, DkTerm.app.injEq, true_and] at h2
        exact ⟨A₀, s₀, t₀, h2.symm, rfl, rfl, rfl⟩
    | const c T =>
      simp only [transTerm_app, DkTerm.eqApp, DkTerm.app.injEq] at h
      have h1 := h.1
      unfold transTerm transConst at h1
      split at h1
      all_goals try split at h1
      all_goals simp at h1
    | _ => simp [transTerm, DkTerm.eqApp] at h
  | const c T =>
    unfold transTerm transConst at h
    split at h
    all_goals try split at h
    all_goals simp [DkTerm.eqApp] at h
  | _ => simp [transTerm, DkTerm.eqApp] at h

theorem transTerm_eq_impApp_iff {M : HolTerm} {p q : DkTerm} :
    transTerm M = DkTerm.impApp p q →
    ∃ p₀ q₀, p = transTerm p₀ ∧ q = transTerm q₀ ∧ M = HolTerm.impApp p₀ q₀ := by
  intro h
  cases M with
  | app M₁ q₀ =>
    cases M₁ with
    | app M₂ p₀ =>
      simp only [transTerm_app, DkTerm.impApp, DkTerm.app.injEq] at h
      rcases h with ⟨⟨h2, rfl⟩, rfl⟩
      have hdec := congrArg decodeTerm h2
      simp only [decodeTerm_transTerm, decodeTerm, Option.some.injEq] at hdec
      exact ⟨p₀, q₀, rfl, rfl, by subst hdec; rfl⟩
    | const c T =>
      simp only [transTerm_app, DkTerm.impApp, DkTerm.app.injEq] at h
      have h1 := h.1
      unfold transTerm transConst at h1
      split at h1
      all_goals try split at h1
      all_goals simp at h1
    | _ => simp [transTerm, DkTerm.impApp] at h
  | const c T =>
    unfold transTerm transConst at h
    split at h
    all_goals try split at h
    all_goals simp [DkTerm.impApp] at h
  | _ => simp [transTerm, DkTerm.impApp] at h

theorem transTerm_eq_forallAbs_iff {M : HolTerm} {A body : DkTerm} :
    transTerm M = DkTerm.forallAbs A body →
    ∃ A₀ body₀, A = transType A₀ ∧ body = transTerm body₀ ∧
      M = HolTerm.forallAbs A₀ body₀ := by
  intro h
  cases M with
  | app M₁ M₂ =>
    simp only [transTerm_app, DkTerm.forallAbs, DkTerm.app.injEq] at h
    rcases h with ⟨h1, h2⟩
    have hdec1 := congrArg decodeTerm h1
    simp only [decodeTerm_transTerm, decodeTerm] at hdec1
    cases hA : decodeType A with
    | none => simp [hA] at hdec1
    | some A₀ =>
      have hM₁ : M₁ = HolTerm.forallConst A₀ := by simpa [hA] using hdec1
      subst hM₁
      simp only [transTerm_forall, DkTerm.app.injEq, true_and] at h1
      subst h1
      cases M₂ with
      | abs B body₀ =>
        simp only [transTerm_abs, DkTerm.lam.injEq] at h2
        rcases h2 with ⟨hBA, rfl⟩
        rcases transType_injective hBA with rfl
        exact ⟨B, body₀, rfl, rfl, rfl⟩
      | const c T =>
        unfold transTerm transConst at h2
        split at h2
        all_goals try split at h2
        all_goals simp at h2
      | _ => simp [transTerm] at h2
  | const c T =>
    unfold transTerm transConst at h
    split at h
    all_goals try split at h
    all_goals simp [DkTerm.forallAbs] at h
  | _ => simp [transTerm, DkTerm.forallAbs] at h

end Papers.arxiv_2412_20973
