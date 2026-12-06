module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Zhang, David M. Cerna, Cezary
   Kaliszyk, "Learning Rules Explaining Interactive Theorem Proving Tactic Prediction",
   arXiv:2411.01188, https://arxiv.org/abs/2411.01188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.TypeTheory.PureTypeSystem.Conversion
public import PaperLib.Computability.TypeTheory.PureTypeSystem.Typing

/-!
# Coq Calculus of Inductive Constructions (CIC) Kernel

This module formalizes a Calculus of Inductive Constructions (CIC) kernel on top of
`PaperLib.Computability.TypeTheory.PureTypeSystem` (`Term`, `PTSSpec`, `Derivable`, `CompatConv`)
for the Coq automation tactics and proof states in Zhang–Cerna–Kaliszyk, *Learning Rules Explaining
Interactive Theorem Proving Tactic Prediction* (`arXiv:2411.01188`).

## Main definitions

- `CoqSort`, `coqPTS`: Coq's CIC sort hierarchy `Prop : Type 0 : Type 1 : …` with impredicative
  `Prop` and predicative universes `Type i`.
- `CoqConst`, `CoqTerm`, `CoqEnv`, `coqSig`: core Coq logical types, constructors, and eliminators
  (`False`, `False_ind`, `False_rect`, `True`, `I`, `True_ind`, `True_rect`, `and`, `conj`,
  `and_ind`, `or`, `or_introl`, `or_intror`, `or_ind`, `eq`, `eq_refl`, `eq_ind`, `eq_rect`),
  $\delta$-definable logical connectives (`not`, `iff`), inductive datatypes (`bool`, `nat` and
  their constructors/eliminators), and user declarations (`userInd`, `userCtor`, `userConst`).
- `DeltaDef`, `IotaStep`, `CICStep`, `CICRed`, `BetaIotaConv`, `CICConv`: $\delta$-unfolding,
  $\iota$-eliminator reduction, $\beta\iota$-convertibility (without $\delta$-unfolding), and full
  $\beta\delta\iota$-convertibility (`CompatConv (CICStep true env)`).

## Main results

- `cicConv_shift`, `cicConv_subst`, `betaIotaConv_shift`: closure of convertibility under
  de Bruijn shifting and substitution, enabling `Derivable.weaken_insert` and
  `Derivable.subst_zero`.
- `coreConst_wellSorted`, `CICValidCtx.coreConst`: every core CIC constant's type is well-sorted
  in `coqPTS`.
-/

public section

namespace Papers.arxiv_2411_01188

open PaperLib.Computability.TypeTheory.PureTypeSystem

/-! ### CIC Sorts & PTS Specification -/

/-- Coq's Calculus of Inductive Constructions (CIC) sort universe: impredicative `Prop` and the
predicative hierarchy `Type i` (`i : ℕ`). -/
inductive CoqSort : Type where
  /-- Impredicative sort of propositions (`Prop`). -/
  | prop : CoqSort
  /-- Predicative type universe (`Type i`). -/
  | type (level : ℕ) : CoqSort
  deriving DecidableEq, Repr

/-- PTS specification for Coq's CIC sort system (`Prop : Type 0`, `Type i : Type (i + 1)`,
impredicative `Prop`, predicative `Type`). -/
@[expose]
def coqPTS : PTSSpec CoqSort :=
  ( fun s₁ s₂ ↦
      match s₁, s₂ with
      | .prop, .type 0 => True
      | .type i, .type j => j = i + 1
      | _, _ => False,
    fun s₁ s₂ s₃ ↦
      match s₁, s₂ with
      | _, .prop => s₃ = .prop
      | .prop, .type j => s₃ = .type j
      | .type i, .type j => s₃ = .type (max i j) )

theorem coqPTS_axioms_prop : coqPTS.axioms .prop (.type 0) := trivial
theorem coqPTS_axioms_type (i : ℕ) : coqPTS.axioms (.type i) (.type (i + 1)) := rfl
theorem coqPTS_rules_prop (s : CoqSort) : coqPTS.rules s .prop .prop := by cases s <;> rfl
theorem coqPTS_rules_prop_type (j : ℕ) : coqPTS.rules .prop (.type j) (.type j) := rfl
theorem coqPTS_rules_type (i j : ℕ) :
    coqPTS.rules (.type i) (.type j) (.type (max i j)) := rfl

/-! ### Core Coq Constants, Constructors, Eliminators & User Environment -/

/-- Constants in our Coq CIC signature, covering the core logical connectives, constructors, and
eliminators, $\delta$-defined connectives (`not`, `iff`), inductive datatypes (`bool`, `nat`),
and user-declared symbols (`main.tex:136, 180-191, 200, 502-509`). -/
inductive CoqConst : Type where
  /-- Propositional falsehood (`False : Prop`). -/
  | logicFalse
  /-- Singleton eliminator `False_rect : Π (P : Type 0), False → P`. -/
  | falseRect
  /-- Propositional eliminator `False_ind : Π (P : Prop), False → P`. -/
  | falseInd
  /-- Propositional truth (`True : Prop`). -/
  | logicTrue
  /-- Canonical proof `I : True`. -/
  | trueI
  /-- Singleton eliminator `True_rect : Π (P : Type 0), P → True → P`. -/
  | trueRect
  /-- Propositional eliminator `True_ind : Π (P : Prop), P → True → P`. -/
  | trueInd
  /-- Conjunction `and : Prop → Prop → Prop`. -/
  | and
  /-- Conjunction constructor `conj : Π (A B : Prop), A → B → and A B`. -/
  | conj
  /-- Conjunction eliminator `and_ind : Π (A B P : Prop), (A → B → P) → and A B → P`. -/
  | andInd
  /-- Disjunction `or : Prop → Prop → Prop`. -/
  | or
  /-- Left disjunction constructor `or_introl : Π (A B : Prop), A → or A B`. -/
  | orIntrol
  /-- Right disjunction constructor `or_intror : Π (A B : Prop), B → or A B`. -/
  | orIntror
  /-- Disjunction eliminator
  `or_ind : Π (A B P : Prop), (A → P) → (B → P) → or A B → P`. -/
  | orInd
  /-- Leibniz equality `eq : Π (A : Type 0), A → A → Prop`. -/
  | eq
  /-- Reflexivity constructor `eq_refl : Π (A : Type 0) (x : A), eq A x x`. -/
  | eqRefl
  /-- Type-level equality eliminator
  `eq_rect : Π (A : Type 0) (x : A) (P : A → Type 0), P x → Π (y : A), eq A x y → P y`. -/
  | eqRect
  /-- Prop-level equality eliminator
  `eq_ind : Π (A : Type 0) (x : A) (P : A → Prop), P x → Π (y : A), eq A x y → P y`. -/
  | eqInd
  /-- Negation `not : Prop → Prop` ($\delta$-unfolds to `λ A : Prop, A → False`). -/
  | not
  /-- Biconditional `iff : Prop → Prop → Prop`
  ($\delta$-unfolds to `λ A B : Prop, and (A → B) (B → A)`). -/
  | iff
  /-- Boolean inductive type `bool : Type 0`. -/
  | bool
  /-- Boolean `true : bool`. -/
  | boolTrue
  /-- Boolean `false : bool`. -/
  | boolFalse
  /-- Boolean eliminator
  `bool_rect : Π (P : bool → Type 0), P true → P false → Π (b : bool), P b`. -/
  | boolRect
  /-- Natural numbers inductive type `nat : Type 0`. -/
  | nat
  /-- Zero constructor `O : nat`. -/
  | natO
  /-- Successor constructor `S : nat → nat`. -/
  | natS
  /-- Natural number eliminator
  `nat_rect : Π (P : nat → Type 0), P O → (Π (n : nat), P n → P (S n)) → Π (n : nat), P n`. -/
  | natRect
  /-- User-declared inductive type constant. -/
  | userInd (name : String)
  /-- User-declared inductive constructor constant. -/
  | userCtor (name : String)
  /-- User-declared constant / axiom / definition. -/
  | userConst (name : String)
  deriving DecidableEq, Repr

/-- CIC terms over `CoqSort` and `CoqConst`. -/
abbrev CoqTerm : Type := Term CoqSort CoqConst

/-! #### Term Constructors -/

/-- `False`. -/
@[expose] def mkFalse : CoqTerm := .const .logicFalse
/-- `True`. -/
@[expose] def mkTrue : CoqTerm := .const .logicTrue
/-- `I`. -/
@[expose] def mkTrueI : CoqTerm := .const .trueI
/-- `and p q`. -/
@[expose] def mkAnd (p q : CoqTerm) : CoqTerm := .app (.app (.const .and) p) q
/-- `conj A B a b`. -/
@[expose] def mkConj (A B a b : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.const .conj) A) B) a) b
/-- `and_ind A B P f h`. -/
@[expose] def mkAndInd (A B P f h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.app (.const .andInd) A) B) P) f) h
/-- `or p q`. -/
@[expose] def mkOr (p q : CoqTerm) : CoqTerm := .app (.app (.const .or) p) q
/-- `or_introl A B a`. -/
@[expose] def mkOrIntrol (A B a : CoqTerm) : CoqTerm :=
  .app (.app (.app (.const .orIntrol) A) B) a
/-- `or_intror A B b`. -/
@[expose] def mkOrIntror (A B b : CoqTerm) : CoqTerm :=
  .app (.app (.app (.const .orIntror) A) B) b
/-- `or_ind A B P f g h`. -/
@[expose] def mkOrInd (A B P f g h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.app (.app (.const .orInd) A) B) P) f) g) h
/-- `eq A x y`. -/
@[expose] def mkEq (A x y : CoqTerm) : CoqTerm := .app (.app (.app (.const .eq) A) x) y
/-- `eq_refl A x`. -/
@[expose] def mkEqRefl (A x : CoqTerm) : CoqTerm := .app (.app (.const .eqRefl) A) x
/-- `eq_ind A x P p y h`. -/
@[expose] def mkEqInd (A x P p y h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.app (.app (.const .eqInd) A) x) P) p) y) h
/-- `eq_rect A x P p y h`. -/
@[expose] def mkEqRect (A x P p y h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.app (.app (.const .eqRect) A) x) P) p) y) h
/-- `not p`. -/
@[expose] def mkNot (p : CoqTerm) : CoqTerm := .app (.const .not) p
/-- `iff p q`. -/
@[expose] def mkIff (p q : CoqTerm) : CoqTerm := .app (.app (.const .iff) p) q
/-- `False_ind P h`. -/
@[expose] def mkFalseInd (P h : CoqTerm) : CoqTerm := .app (.app (.const .falseInd) P) h
/-- `False_rect P h`. -/
@[expose] def mkFalseRect (P h : CoqTerm) : CoqTerm := .app (.app (.const .falseRect) P) h
/-- `True_ind P p h`. -/
@[expose] def mkTrueInd (P p h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.const .trueInd) P) p) h
/-- `True_rect P p h`. -/
@[expose] def mkTrueRect (P p h : CoqTerm) : CoqTerm :=
  .app (.app (.app (.const .trueRect) P) p) h
/-- `bool_rect P t f b`. -/
@[expose] def mkBoolRect (P t f b : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.const .boolRect) P) t) f) b
/-- `nat_rect P z s n`. -/
@[expose] def mkNatRect (P z s n : CoqTerm) : CoqTerm :=
  .app (.app (.app (.app (.const .natRect) P) z) s) n

/-- Closed $\delta$-body of `not`: `λ (A : Prop), A → False`. -/
@[expose]
def notBody : CoqTerm :=
  .lam (.sort .prop) (Term.arrow (.var 0) mkFalse)

/-- Closed $\delta$-body of `iff`: `λ (A B : Prop), (A → B) ∧ (B → A)`. -/
@[expose]
def iffBody : CoqTerm :=
  .lam (.sort .prop)
    (.lam (.sort .prop) (mkAnd (Term.arrow (.var 1) (.var 0)) (Term.arrow (.var 0) (.var 1))))

theorem closedAt_notBody : ClosedAt 0 notBody := by
  simp only [notBody, Term.arrow, mkFalse, shift_const, ClosedAt]
  decide

theorem closedAt_iffBody : ClosedAt 0 iffBody := by
  simp only [iffBody, mkAnd, Term.arrow, shift_var, Nat.not_lt_zero, ↓reduceIte,
    ClosedAt, true_and]
  decide

/-! #### Global Signature & Environment -/

/-- A Coq global environment supplying optional types for user inductive types, constructors, and
constants, plus optional closed $\delta$-definitions for `userConst`s. -/
structure CoqEnv : Type where
  /-- Types of user-declared inductive types (`userInd`). -/
  userIndType : String → Option CoqTerm
  /-- Types of user-declared constructors (`userCtor`). -/
  userCtorType : String → Option CoqTerm
  /-- Types of user-declared constants (`userConst`). -/
  userConstType : String → Option CoqTerm
  /-- Closed $\delta$-unfolding bodies for user-declared `Definition`s (`userConst`). -/
  userConstDef : String → Option CoqTerm
  /-- Every user $\delta$-definition body is closed. -/
  userConstDef_closed : ∀ s body, userConstDef s = some body → ClosedAt 0 body

/-- Empty user environment containing only the core CIC constants. -/
@[expose]
def emptyCoqEnv : CoqEnv where
  userIndType := fun _ ↦ none
  userCtorType := fun _ ↦ none
  userConstType := fun _ ↦ none
  userConstDef := fun _ ↦ none
  userConstDef_closed := fun _ _ h ↦ by cases h

/-- Typing signature for core CIC constants. -/
@[expose]
def coreConstType : CoqConst → Option CoqTerm
  | .logicFalse => some (.sort .prop)
  | .falseRect => some (.pi (.sort (.type 0)) (.pi mkFalse (.var 1)))
  | .falseInd => some (.pi (.sort .prop) (.pi mkFalse (.var 1)))
  | .logicTrue => some (.sort .prop)
  | .trueI => some mkTrue
  | .trueRect => some (.pi (.sort (.type 0)) (.pi (.var 0) (.pi mkTrue (.var 2))))
  | .trueInd => some (.pi (.sort .prop) (.pi (.var 0) (.pi mkTrue (.var 2))))
  | .and => some (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop)))
  | .conj =>
    some (.pi (.sort .prop) (.pi (.sort .prop)
      (.pi (.var 1) (.pi (.var 1) (mkAnd (.var 3) (.var 2))))))
  | .andInd =>
    some (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.sort .prop)
      (.pi (Term.arrow (.var 2) (Term.arrow (.var 1) (.var 0)))
        (.pi (mkAnd (.var 3) (.var 2)) (.var 2))))))
  | .or => some (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop)))
  | .orIntrol =>
    some (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.var 1) (mkOr (.var 2) (.var 1)))))
  | .orIntror =>
    some (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.var 0) (mkOr (.var 2) (.var 1)))))
  | .orInd =>
    some (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.sort .prop)
      (.pi (Term.arrow (.var 2) (.var 0))
        (.pi (Term.arrow (.var 2) (.var 1))
          (.pi (mkOr (.var 4) (.var 3)) (.var 3)))))))
  | .eq =>
    some (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop))))
  | .eqRefl =>
    some (.pi (.sort (.type 0)) (.pi (.var 0) (mkEq (.var 1) (.var 0) (.var 0))))
  | .eqRect =>
    some (.pi (.sort (.type 0)) (.pi (.var 0)
      (.pi (Term.arrow (.var 1) (.sort (.type 0)))
        (.pi (.app (.var 0) (.var 1))
          (.pi (.var 3)
            (.pi (mkEq (.var 4) (.var 3) (.var 0)) (.app (.var 3) (.var 1))))))))
  | .eqInd =>
    some (.pi (.sort (.type 0)) (.pi (.var 0)
      (.pi (Term.arrow (.var 1) (.sort .prop))
        (.pi (.app (.var 0) (.var 1))
          (.pi (.var 3)
            (.pi (mkEq (.var 4) (.var 3) (.var 0)) (.app (.var 3) (.var 1))))))))
  | .not => some (Term.arrow (.sort .prop) (.sort .prop))
  | .iff => some (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop)))
  | .bool => some (.sort (.type 0))
  | .boolTrue => some (.const .bool)
  | .boolFalse => some (.const .bool)
  | .boolRect =>
    some (.pi (Term.arrow (.const .bool) (.sort (.type 0)))
      (.pi (.app (.var 0) (.const .boolTrue))
        (.pi (.app (.var 1) (.const .boolFalse))
          (.pi (.const .bool) (.app (.var 3) (.var 0))))))
  | .nat => some (.sort (.type 0))
  | .natO => some (.const .nat)
  | .natS => some (Term.arrow (.const .nat) (.const .nat))
  | .natRect =>
    some (.pi (Term.arrow (.const .nat) (.sort (.type 0)))
      (.pi (.app (.var 0) (.const .natO))
        (.pi (.pi (.const .nat) (Term.arrow (.app (.var 2) (.var 0))
                (.app (.var 2) (.app (.const .natS) (.var 0)))))
          (.pi (.const .nat) (.app (.var 3) (.var 0))))))
  | .userInd _ | .userCtor _ | .userConst _ => none

/-- Combined PTS constant typing signature `coqSig env c T` combining core CIC constants and
user declarations from `env`. -/
@[expose]
def coqSig (env : CoqEnv) (c : CoqConst) (T : CoqTerm) : Prop :=
  match c with
  | .userInd s => env.userIndType s = some T
  | .userCtor s => env.userCtorType s = some T
  | .userConst s => env.userConstType s = some T
  | _ => coreConstType c = some T

/-! ### $\delta$-Unfolding, $\iota$-Reduction & $\beta(\delta)\iota$-Conversion -/

/-- $\delta$-unfolding relation: unfolds `not`, `iff`, and user `Definition`s in `env`. -/
inductive DeltaDef (env : CoqEnv) : CoqConst → CoqTerm → Prop where
  /-- Unfold `not` to `λ (A : Prop), A → False`. -/
  | not : DeltaDef env .not notBody
  /-- Unfold `iff` to `λ (A B : Prop), (A → B) ∧ (B → A)`. -/
  | iff : DeltaDef env .iff iffBody
  /-- Unfold a user-declared `Definition` from `env`. -/
  | user {s : String} {body : CoqTerm} :
      env.userConstDef s = some body → DeltaDef env (.userConst s) body

/-- Every $\delta$-unfolding body is closed (`ClosedAt 0`). -/
theorem DeltaDef.closedAt {env : CoqEnv} {c : CoqConst} {body : CoqTerm}
    (h : DeltaDef env c body) : ClosedAt 0 body := by
  cases h with
  | not => exact closedAt_notBody
  | iff => exact closedAt_iffBody
  | user hu => exact env.userConstDef_closed _ _ hu

/-- One-step $\iota$-reduction for CIC eliminators (`bool_rect`, `nat_rect`, `True_ind`,
`True_rect`, `and_ind`, `or_ind`, `eq_ind`, `eq_rect`). -/
inductive IotaStep : CoqTerm → CoqTerm → Prop where
  | boolRectTrue (P t f : CoqTerm) :
      IotaStep (mkBoolRect P t f (.const .boolTrue)) t
  | boolRectFalse (P t f : CoqTerm) :
      IotaStep (mkBoolRect P t f (.const .boolFalse)) f
  | natRectO (P z s : CoqTerm) :
      IotaStep (mkNatRect P z s (.const .natO)) z
  | natRectS (P z s n : CoqTerm) :
      IotaStep (mkNatRect P z s (.app (.const .natS) n))
        (.app (.app s n) (mkNatRect P z s n))
  | trueInd (P p : CoqTerm) :
      IotaStep (mkTrueInd P p mkTrueI) p
  | trueRect (P p : CoqTerm) :
      IotaStep (mkTrueRect P p mkTrueI) p
  | andInd (A B P f A' B' a b : CoqTerm) :
      IotaStep (mkAndInd A B P f (mkConj A' B' a b)) (.app (.app f a) b)
  | orIndL (A B P f g A' B' a : CoqTerm) :
      IotaStep (mkOrInd A B P f g (mkOrIntrol A' B' a)) (.app f a)
  | orIndR (A B P f g A' B' b : CoqTerm) :
      IotaStep (mkOrInd A B P f g (mkOrIntror A' B' b)) (.app g b)
  | eqInd (A x P p y A' x' : CoqTerm) :
      IotaStep (mkEqInd A x P p y (mkEqRefl A' x')) p
  | eqRect (A x P p y A' x' : CoqTerm) :
      IotaStep (mkEqRect A x P p y (mkEqRefl A' x')) p

/-- Auxiliary CIC reduction step (`ι`, plus `δ` when `allowDelta = true`). -/
inductive CICStep (allowDelta : Bool) (env : CoqEnv) : CoqTerm → CoqTerm → Prop where
  /-- An $\iota$-reduction on an inductive eliminator. -/
  | iota {M N : CoqTerm} : IotaStep M N → CICStep allowDelta env M N
  /-- A $\delta$-unfolding step (when `allowDelta = true`). -/
  | delta {c : CoqConst} {body : CoqTerm} :
      allowDelta = true → DeltaDef env c body → CICStep allowDelta env (.const c) body

/-- One-step $\beta(\delta)\iota$-reduction relation (`BetaStep` together with the congruence
closure of `CICStep`). -/
@[expose]
def CICRed (allowDelta : Bool) (env : CoqEnv) (M N : CoqTerm) : Prop :=
  BetaStep M N ∨ CompatClosure (CICStep allowDelta env) M N

/-- $\beta\iota$-convertibility (suppressing all $\delta$-unfolding of defined constants such as
`iff`, `not`, and user definitions): used for structural matching steps in `trivial` and `auto`. -/
@[expose]
def BetaIotaConv (M N : CoqTerm) : Prop :=
  CompatConv (CICStep false emptyCoqEnv) M N

/-- Full CIC $\beta\delta\iota$-convertibility relative to `env`. -/
@[expose]
def CICConv (env : CoqEnv) (M N : CoqTerm) : Prop :=
  CompatConv (CICStep true env) M N

/-- Every `BetaConv` is a `BetaIotaConv`. -/
theorem BetaIotaConv.of_betaConv {M N : CoqTerm} (h : BetaConv M N) : BetaIotaConv M N :=
  CompatConv.of_betaConv h

/-- Every `BetaIotaConv` is a `CICConv env`. -/
theorem CICConv.of_betaIotaConv (env : CoqEnv) {M N : CoqTerm} (h : BetaIotaConv M N) :
    CICConv env M N := by
  change CompatConv (CICStep true env) M N
  refine Relation.EqvGen.mono (fun a b hab ↦ ?_) M N h
  rcases hab with hb | hc
  · exact Or.inl hb
  · refine Or.inr ?_
    induction hc with
    | step hs =>
      cases hs with
      | iota hi => exact .step (.iota hi)
      | delta hd _ => cases hd
    | appLeft _ ih => exact .appLeft ih
    | appRight _ ih => exact .appRight ih
    | lamDom _ ih => exact .lamDom ih
    | lamBody _ ih => exact .lamBody ih
    | piDom _ ih => exact .piDom ih
    | piBody _ ih => exact .piBody ih

/-- Shifting preserves `IotaStep`. -/
theorem IotaStep.shift (d c : ℕ) {M N : CoqTerm} (h : IotaStep M N) :
    IotaStep (shift d c M) (shift d c N) := by
  cases h <;>
    simp only [mkBoolRect, mkNatRect, mkTrueInd, mkTrueRect, mkTrueI, mkAndInd, mkConj, mkOrInd,
      mkOrIntrol, mkOrIntror, mkEqInd, mkEqRect, mkEqRefl, shift_app, shift_const] <;>
    constructor

/-- Substitution preserves `IotaStep`. -/
theorem IotaStep.subst (k : ℕ) (U : CoqTerm) {M N : CoqTerm} (h : IotaStep M N) :
    IotaStep (subst k U M) (subst k U N) := by
  cases h <;>
    simp only [mkBoolRect, mkNatRect, mkTrueInd, mkTrueRect, mkTrueI, mkAndInd, mkConj, mkOrInd,
      mkOrIntrol, mkOrIntror, mkEqInd, mkEqRect, mkEqRefl, subst_app, subst_const] <;>
    constructor

/-- Shifting preserves `CICStep`. -/
theorem CICStep.shift {allowDelta : Bool} {env : CoqEnv} (d c : ℕ) {M N : CoqTerm}
    (h : CICStep allowDelta env M N) :
    CICStep allowDelta env (shift d c M) (shift d c N) := by
  cases h with
  | iota hi => exact .iota (hi.shift d c)
  | delta ha hd =>
    rw [shift_const, (hd.closedAt.mono (Nat.zero_le c)).shift_eq d]
    exact .delta ha hd

/-- Substitution preserves `CICStep`. -/
theorem CICStep.subst {allowDelta : Bool} {env : CoqEnv} (k : ℕ) (U : CoqTerm) {M N : CoqTerm}
    (h : CICStep allowDelta env M N) :
    CICStep allowDelta env (subst k U M) (subst k U N) := by
  cases h with
  | iota hi => exact .iota (hi.subst k U)
  | delta ha hd =>
    rw [subst_const, (hd.closedAt.mono (Nat.zero_le k)).subst_eq U]
    exact .delta ha hd

/-- Shifting preserves `CICConv env`. -/
theorem cicConv_shift {env : CoqEnv} {M N : CoqTerm} (d c : ℕ) (h : CICConv env M N) :
    CICConv env (shift d c M) (shift d c N) :=
  CompatConv.shift (fun d' c' hr ↦ hr.shift d' c') d c h

/-- Substitution preserves `CICConv env`. -/
theorem cicConv_subst {env : CoqEnv} {M₁ M₂ U₁ U₂ : CoqTerm} (k : ℕ)
    (hM : CICConv env M₁ M₂) (hU : CICConv env U₁ U₂) :
    CICConv env (subst k U₁ M₁) (subst k U₂ M₂) :=
  CompatConv.subst (fun d' c' hr ↦ hr.shift d' c') (fun k' U' hr ↦ hr.subst k' U') k hM hU

/-- `CICConv env` is preserved by single-argument substitution. -/
theorem cicConv_subst_left {env : CoqEnv} {M₁ M₂ : CoqTerm} (k : ℕ) (U : CoqTerm)
    (hM : CICConv env M₁ M₂) : CICConv env (subst k U M₁) (subst k U M₂) :=
  cicConv_subst k hM (CompatConv.refl _ U)

/-- `BetaIotaConv` is closed under shifting. -/
theorem betaIotaConv_shift {M N : CoqTerm} (d c : ℕ) (h : BetaIotaConv M N) :
    BetaIotaConv (shift d c M) (shift d c N) :=
  CompatConv.shift (fun d' c' hr ↦ hr.shift d' c') d c h

@[simp]
theorem shift_mkEq (d c : ℕ) (A x y : CoqTerm) :
    shift d c (mkEq A x y) = mkEq (shift d c A) (shift d c x) (shift d c y) := by
  simp [mkEq]

@[simp]
theorem shift_mkAnd (d c : ℕ) (A B : CoqTerm) :
    shift d c (mkAnd A B) = mkAnd (shift d c A) (shift d c B) := by
  simp [mkAnd]

@[simp]
theorem shift_mkOr (d c : ℕ) (A B : CoqTerm) :
    shift d c (mkOr A B) = mkOr (shift d c A) (shift d c B) := by
  simp [mkOr]

@[simp]
theorem shift_mkIff (d c : ℕ) (A B : CoqTerm) :
    shift d c (mkIff A B) = mkIff (shift d c A) (shift d c B) := by
  simp [mkIff]

@[simp]
theorem shift_mkFalse (d c : ℕ) : shift d c mkFalse = mkFalse := rfl

@[simp]
theorem shift_mkTrue (d c : ℕ) : shift d c mkTrue = mkTrue := rfl

@[simp]
theorem shift_mkBoolRect (d c : ℕ) (P t f b : CoqTerm) :
    shift d c (mkBoolRect P t f b) =
      mkBoolRect (shift d c P) (shift d c t) (shift d c f) (shift d c b) := by
  simp [mkBoolRect]

@[simp]
theorem shift_mkNatRect (d c : ℕ) (P z s n : CoqTerm) :
    shift d c (mkNatRect P z s n) =
      mkNatRect (shift d c P) (shift d c z) (shift d c s) (shift d c n) := by
  simp [mkNatRect]

@[simp]
theorem subst_mkNatRect (k : ℕ) (U P z s n : CoqTerm) :
    subst k U (mkNatRect P z s n) =
      mkNatRect (subst k U P) (subst k U z) (subst k U s) (subst k U n) := by
  simp [mkNatRect]

/-- Reflexivity helper for `BetaIotaConv`. -/
theorem BetaIotaConv.refl' (M : CoqTerm) : BetaIotaConv M M := CompatConv.refl _ M

/-- Reflexivity helper for `CICConv`. -/
theorem CICConv.refl' (env : CoqEnv) (M : CoqTerm) : CICConv env M M :=
  CompatConv.refl (CICStep true env) M

/-- Convertibility of `mkIff A B` to `(A → B) ∧ (B → A)` via $\delta\beta$-reduction. -/
theorem cicConv_iff_mkAnd (env : CoqEnv) (A B : CoqTerm) :
    CICConv env (mkIff A B) (mkAnd (Term.arrow A B) (Term.arrow B A)) := by
  have h1 : CICConv env (mkIff A B) (.app (.app iffBody A) B) :=
    CompatConv.appLeft (CompatConv.appLeft (CompatConv.of_rel (.delta rfl .iff)))
  have h2 : CICConv env (.app (.app iffBody A) B)
      (.app (.lam (.sort .prop)
        (mkAnd (Term.arrow (shift 1 0 A) (.var 0)) (Term.arrow (.var 0) (shift 1 0 A)))) B) :=
    CompatConv.appLeft (by
      simpa [iffBody, mkAnd] using CompatConv.beta (CICStep true env) (.sort .prop)
        (.lam (.sort .prop) (mkAnd (Term.arrow (.var 1) (.var 0)) (Term.arrow (.var 0) (.var 1))))
        A)
  have h3 : CICConv env
      (.app (.lam (.sort .prop)
        (mkAnd (Term.arrow (shift 1 0 A) (.var 0)) (Term.arrow (.var 0) (shift 1 0 A)))) B)
      (mkAnd (Term.arrow A B) (Term.arrow B A)) := by
    simpa [CICConv, mkAnd, subst_shift_cancel] using
      CompatConv.beta (CICStep true env) (.sort .prop)
        (mkAnd (Term.arrow (shift 1 0 A) (.var 0)) (Term.arrow (.var 0) (shift 1 0 A))) B
  exact h1.trans (h2.trans h3)

/-- Convertibility of `mkNot A` to `A → False` via $\delta\beta$-reduction. -/
theorem cicConv_not_eq (env : CoqEnv) (A : CoqTerm) :
    CICConv env (mkNot A) (Term.arrow A mkFalse) := by
  have h1 : CICConv env (mkNot A) (.app notBody A) :=
    CompatConv.appLeft (CompatConv.of_rel (.delta rfl .not))
  have h2 : CICConv env (.app notBody A) (Term.arrow A mkFalse) := by
    simpa [CICConv, notBody, mkFalse] using
      CompatConv.beta (CICStep true env) (.sort .prop) (Term.arrow (.var 0) mkFalse) A
  exact h1.trans h2

/-- $\beta$-reduction of `(λ (_ : A), #0) N` to `N`. -/
theorem cicConv_beta_id (env : CoqEnv) (A N : CoqTerm) :
    CICConv env (.app (.lam A (.var 0)) N) N := by
  simpa [CICConv] using CompatConv.beta (CICStep true env) A (.var 0) N

/-- $\iota$-reduction of `bool_rect P t f true` to `t`. -/
theorem cicConv_boolRect_true (env : CoqEnv) (P t f : CoqTerm) :
    CICConv env (mkBoolRect P t f (.const .boolTrue)) t :=
  CompatConv.of_rel (CICStep.iota (allowDelta := true) (env := env) (.boolRectTrue P t f))

/-! ### Core Constant Well-Sortedness in `coqPTS` -/

/-- Shorthand for CIC derivability `Derivable coqPTS (coqSig env) (CICConv env) Γ M A`. -/
abbrev CICDerivable (env : CoqEnv) (Γ : List CoqTerm) (M A : CoqTerm) : Prop :=
  Derivable coqPTS (coqSig env) (CICConv env) Γ M A

/-- Shorthand for valid CIC context `ValidCtx coqPTS (coqSig env) (CICConv env) Γ`. -/
abbrev CICValidCtx (env : CoqEnv) (Γ : List CoqTerm) : Prop :=
  ValidCtx coqPTS (coqSig env) (CICConv env) Γ

/-- Every core CIC constant's declared type is well-sorted in `coqPTS`. -/
theorem coreConst_wellSorted (env : CoqEnv) {c : CoqConst} {T : CoqTerm}
    (hnc : ∀ s, c ≠ .userInd s ∧ c ≠ .userCtor s ∧ c ≠ .userConst s)
    (hcore : coreConstType c = some T) :
    ∃ s : CoqSort, CICDerivable env [] T (.sort s) := by
  have hProp0 : CICDerivable env [] (.sort .prop) (.sort (.type 0)) :=
    .sort coqPTS_axioms_prop
  have hType01 : CICDerivable env [] (.sort (.type 0)) (.sort (.type 1)) :=
    .sort (coqPTS_axioms_type 0)
  have hPropProp :
      CICDerivable env [] (Term.arrow (.sort .prop) (.sort .prop)) (.sort (.type 0)) :=
    .arrow_pi (coqPTS_rules_type 0 0) hProp0 hProp0
  have hPropPropProp : CICDerivable env []
      (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) (.sort (.type 0)) :=
    .arrow_pi (coqPTS_rules_type 0 0) hProp0 hPropProp
  have hBool0 : CICDerivable env [] (.const .bool) (.sort (.type 0)) :=
    .const (A := .sort (CoqSort.type 0)) (s := CoqSort.type 1) rfl hType01
  have hNat0 : CICDerivable env [] (.const .nat) (.sort (.type 0)) :=
    .const (A := .sort (CoqSort.type 0)) (s := CoqSort.type 1) rfl hType01
  cases c with
  | logicFalse =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hProp0⟩
  | falseRect =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    refine ⟨.type 1, .pi (coqPTS_rules_type 1 0) hType01 ?_⟩
    have hF1 : CICDerivable env [.sort (.type 0)] mkFalse (.sort .prop) := by
      simpa [mkFalse, shift] using
        Derivable.weak (.const (c := .logicFalse) (A := .sort .prop)
          (s := CoqSort.type 0) rfl hProp0) hType01
    have hP1 : CICDerivable env [mkFalse, .sort (.type 0)] (.var 1) (.sort (.type 0)) := by
      have hv0 := Derivable.var hType01
      simpa [shift] using Derivable.weak hv0 hF1
    exact .pi (coqPTS_rules_prop_type 0) hF1 hP1
  | falseInd =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    refine ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0 ?_⟩
    have hF1 : CICDerivable env [.sort .prop] mkFalse (.sort .prop) := by
      simpa [mkFalse, shift] using
        Derivable.weak (.const (c := .logicFalse) (A := .sort .prop)
          (s := CoqSort.type 0) rfl hProp0) hProp0
    have hP1 : CICDerivable env [mkFalse, .sort .prop] (.var 1) (.sort .prop) := by
      have hv0 := Derivable.var hProp0
      simpa [shift] using Derivable.weak hv0 hF1
    exact .pi (coqPTS_rules_prop .prop) hF1 hP1
  | logicTrue =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hProp0⟩
  | trueI =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.prop, .const (c := .logicTrue) (A := .sort .prop) (s := CoqSort.type 0) rfl hProp0⟩
  | trueRect =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    refine ⟨.type 1, .pi (coqPTS_rules_type 1 0) hType01 ?_⟩
    have hv0 : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
      simpa [shift] using Derivable.var hType01
    refine .pi (coqPTS_rules_type 0 0) hv0 ?_
    have hT2 : CICDerivable env [.var 0, .sort (.type 0)] mkTrue (.sort .prop) := by
      simpa [mkTrue, shift] using
        Derivable.weak (Derivable.weak (.const (c := .logicTrue) (A := .sort .prop)
          (s := CoqSort.type 0) rfl hProp0) hType01) hv0
    have hv2 : CICDerivable env [mkTrue, .var 0, .sort (.type 0)] (.var 2) (.sort (.type 0)) := by
      have hv1 : CICDerivable env [.var 0, .sort (.type 0)] (.var 1) (.sort (.type 0)) := by
        simpa [shift] using Derivable.weak (Derivable.var hType01) hv0
      simpa [shift] using Derivable.weak hv1 hT2
    exact .pi (coqPTS_rules_prop_type 0) hT2 hv2
  | trueInd =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    refine ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0 ?_⟩
    have hv0 : CICDerivable env [.sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp0
    refine .pi (coqPTS_rules_prop .prop) hv0 ?_
    have hT2 : CICDerivable env [.var 0, .sort .prop] mkTrue (.sort .prop) := by
      simpa [mkTrue, shift] using
        Derivable.weak (Derivable.weak (.const (c := .logicTrue) (A := .sort .prop)
          (s := CoqSort.type 0) rfl hProp0) hProp0) hv0
    have hv2 : CICDerivable env [mkTrue, .var 0, .sort .prop] (.var 2) (.sort .prop) := by
      have hv1 : CICDerivable env [.var 0, .sort .prop] (.var 1) (.sort .prop) := by
        simpa [shift] using Derivable.weak (Derivable.var hProp0) hv0
      simpa [shift] using Derivable.weak hv1 hT2
    exact .pi (coqPTS_rules_prop .prop) hT2 hv2
  | and =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hPropPropProp⟩
  | conj =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hProp1 : CICDerivable env [.sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hProp0
    have hA : CICDerivable env [.sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp0
    have hB : CICDerivable env [.sort .prop, .sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp1
    have hA1 : CICDerivable env [.sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak hA hProp1
    have hB2 : CICDerivable env [.var 1, .sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak hB hA1
    have handc : CICDerivable env [.sort .prop, .sort .prop] (.const .and)
        (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (.const (c := .and) (A := _) (s := CoqSort.type 0) rfl
          hPropPropProp) hProp0) hProp1
    have handAB : CICDerivable env [.sort .prop, .sort .prop] (mkAnd (.var 1) (.var 0))
        (.sort .prop) :=
      .arrow_app (.arrow_app handc hA1) hB
    have handAB' : CICDerivable env [.var 1, .var 1, .sort .prop, .sort .prop]
        (mkAnd (.var 3) (.var 2)) (.sort .prop) := by
      simpa [mkAnd, shift] using Derivable.weak (Derivable.weak handAB hA1) hB2
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0
      (.pi (coqPTS_rules_prop (.type 0)) hProp1
        (.pi (coqPTS_rules_prop .prop) hA1 (.pi (coqPTS_rules_prop .prop) hB2 handAB')))⟩
  | andInd =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hProp1 : CICDerivable env [.sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hProp0
    have hProp2 : CICDerivable env [.sort .prop, .sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp1 hProp1
    have hP : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp2
    have hB : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.var hProp1) hProp2
    have hA : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 2) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.weak (Derivable.var hProp0) hProp1) hProp2
    have hf : CICDerivable env [.sort .prop, .sort .prop, .sort .prop]
        (Term.arrow (.var 2) (Term.arrow (.var 1) (.var 0))) (.sort .prop) :=
      .arrow_pi (coqPTS_rules_prop .prop) hA (.arrow_pi (coqPTS_rules_prop .prop) hB hP)
    have handc : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.const .and)
        (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (Derivable.weak
          (.const (c := .and) (A := _) (s := CoqSort.type 0) rfl hPropPropProp) hProp0) hProp1)
          hProp2
    have handAB : CICDerivable env [.sort .prop, .sort .prop, .sort .prop]
        (mkAnd (.var 2) (.var 1)) (.sort .prop) :=
      .arrow_app (.arrow_app handc hA) hB
    have handAB1 : CICDerivable env
        [Term.arrow (.var 2) (Term.arrow (.var 1) (.var 0)),
          .sort .prop, .sort .prop, .sort .prop]
        (mkAnd (.var 3) (.var 2)) (.sort .prop) := by
      simpa [mkAnd, shift] using Derivable.weak handAB hf
    have hP2 : CICDerivable env
        [mkAnd (.var 3) (.var 2), Term.arrow (.var 2) (Term.arrow (.var 1) (.var 0)),
          .sort .prop, .sort .prop, .sort .prop]
        (.var 2) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.weak hP hf) handAB1
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0
      (.pi (coqPTS_rules_prop (.type 0)) hProp1
        (.pi (coqPTS_rules_prop (.type 0)) hProp2
          (.pi (coqPTS_rules_prop .prop) hf (.pi (coqPTS_rules_prop .prop) handAB1 hP2))))⟩
  | or =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hPropPropProp⟩
  | orIntrol =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hProp1 : CICDerivable env [.sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hProp0
    have hA : CICDerivable env [.sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp0
    have hB : CICDerivable env [.sort .prop, .sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp1
    have hA1 : CICDerivable env [.sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak hA hProp1
    have horc : CICDerivable env [.sort .prop, .sort .prop] (.const .or)
        (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (.const (c := .or) (A := _) (s := CoqSort.type 0) rfl
          hPropPropProp) hProp0) hProp1
    have horAB : CICDerivable env [.sort .prop, .sort .prop]
        (mkOr (.var 1) (.var 0)) (.sort .prop) :=
      .arrow_app (.arrow_app horc hA1) hB
    have horAB1 : CICDerivable env [.var 1, .sort .prop, .sort .prop]
        (mkOr (.var 2) (.var 1)) (.sort .prop) := by
      simpa [mkOr, shift] using Derivable.weak horAB hA1
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0
      (.pi (coqPTS_rules_prop (.type 0)) hProp1 (.pi (coqPTS_rules_prop .prop) hA1 horAB1))⟩
  | orIntror =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hProp1 : CICDerivable env [.sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hProp0
    have hA : CICDerivable env [.sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp0
    have hB : CICDerivable env [.sort .prop, .sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp1
    have hA1 : CICDerivable env [.sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak hA hProp1
    have horc : CICDerivable env [.sort .prop, .sort .prop] (.const .or)
        (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (.const (c := .or) (A := _) (s := CoqSort.type 0) rfl
          hPropPropProp) hProp0) hProp1
    have horAB : CICDerivable env [.sort .prop, .sort .prop]
        (mkOr (.var 1) (.var 0)) (.sort .prop) :=
      .arrow_app (.arrow_app horc hA1) hB
    have horAB1 : CICDerivable env [.var 0, .sort .prop, .sort .prop]
        (mkOr (.var 2) (.var 1)) (.sort .prop) := by
      simpa [mkOr, shift] using Derivable.weak horAB hB
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0
      (.pi (coqPTS_rules_prop (.type 0)) hProp1 (.pi (coqPTS_rules_prop .prop) hB horAB1))⟩
  | orInd =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hProp1 : CICDerivable env [.sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hProp0
    have hProp2 : CICDerivable env [.sort .prop, .sort .prop] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp1 hProp1
    have hP : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 0) (.sort .prop) := by
      simpa [shift] using Derivable.var hProp2
    have hB : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 1) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.var hProp1) hProp2
    have hA : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.var 2) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.weak (Derivable.var hProp0) hProp1) hProp2
    have hf : CICDerivable env [.sort .prop, .sort .prop, .sort .prop]
        (Term.arrow (.var 2) (.var 0)) (.sort .prop) :=
      .arrow_pi (coqPTS_rules_prop .prop) hA hP
    have hg : CICDerivable env
        [Term.arrow (.var 2) (.var 0), .sort .prop, .sort .prop, .sort .prop]
        (Term.arrow (.var 2) (.var 1)) (.sort .prop) := by
      have hB1 := Derivable.weak hB hf
      have hP1 := Derivable.weak hP hf
      simpa [shift] using Derivable.arrow_pi (coqPTS_rules_prop .prop) hB1 hP1
    have horc : CICDerivable env [.sort .prop, .sort .prop, .sort .prop] (.const .or)
        (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (Derivable.weak
          (.const (c := .or) (A := _) (s := CoqSort.type 0) rfl hPropPropProp) hProp0) hProp1)
          hProp2
    have horAB : CICDerivable env [.sort .prop, .sort .prop, .sort .prop]
        (mkOr (.var 2) (.var 1)) (.sort .prop) := .arrow_app (.arrow_app horc hA) hB
    have horAB2 : CICDerivable env
        [Term.arrow (.var 2) (.var 1), Term.arrow (.var 2) (.var 0),
          .sort .prop, .sort .prop, .sort .prop]
        (mkOr (.var 4) (.var 3)) (.sort .prop) := by
      simpa [mkOr, shift] using Derivable.weak (Derivable.weak horAB hf) hg
    have hP3 : CICDerivable env
        [mkOr (.var 4) (.var 3), Term.arrow (.var 2) (.var 1), Term.arrow (.var 2) (.var 0),
          .sort .prop, .sort .prop, .sort .prop]
        (.var 3) (.sort .prop) := by
      simpa [shift] using Derivable.weak (Derivable.weak (Derivable.weak hP hf) hg) horAB2
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 0)) hProp0
      (.pi (coqPTS_rules_prop (.type 0)) hProp1
        (.pi (coqPTS_rules_prop (.type 0)) hProp2
          (.pi (coqPTS_rules_prop .prop) hf
            (.pi (coqPTS_rules_prop .prop) hg (.pi (coqPTS_rules_prop .prop) horAB2 hP3)))))⟩
  | eq =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
      simpa [shift] using Derivable.var hType01
    have hProp1 : CICDerivable env [.sort (.type 0)] (.sort .prop) (.sort (.type 0)) :=
      .weak hProp0 hType01
    exact ⟨.type 1, .pi (coqPTS_rules_type 1 0) hType01
      (.arrow_pi (coqPTS_rules_type 0 0) hA (.arrow_pi (coqPTS_rules_type 0 0) hA hProp1))⟩
  | eqRefl =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hEqT : CICDerivable env []
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop))))
        (.sort (.type 1)) := by
      have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
        simpa [shift] using Derivable.var hType01
      have hProp1 : CICDerivable env [.sort (.type 0)] (.sort .prop) (.sort (.type 0)) :=
        .weak hProp0 hType01
      exact .pi (coqPTS_rules_type 1 0) hType01
        (.arrow_pi (coqPTS_rules_type 0 0) hA (.arrow_pi (coqPTS_rules_type 0 0) hA hProp1))
    have hv0 : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
      simpa [shift] using Derivable.var hType01
    have hA1 : CICDerivable env [.var 0, .sort (.type 0)] (.var 1) (.sort (.type 0)) := by
      simpa [shift] using Derivable.weak hv0 hv0
    have hx0 : CICDerivable env [.var 0, .sort (.type 0)] (.var 0) (.var 1) := by
      simpa [shift] using Derivable.var hv0
    have heqc : CICDerivable env [.var 0, .sort (.type 0)] (.const .eq)
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop)))) := by
      simpa [Term.arrow, shift] using
        Derivable.weak (Derivable.weak (.const (c := .eq) (A := _) (s := CoqSort.type 1) rfl hEqT)
          hType01) hv0
    have heqA : CICDerivable env [.var 0, .sort (.type 0)] (.app (.const .eq) (.var 1))
        (Term.arrow (.var 1) (Term.arrow (.var 1) (.sort .prop))) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqc hA1
    have heqAx : CICDerivable env [.var 0, .sort (.type 0)]
        (.app (.app (.const .eq) (.var 1)) (.var 0)) (Term.arrow (.var 1) (.sort .prop)) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqA hx0
    have heqAxx : CICDerivable env [.var 0, .sort (.type 0)]
        (mkEq (.var 1) (.var 0) (.var 0)) (.sort .prop) := by
      simpa [mkEq, subst, shift] using Derivable.app heqAx hx0
    exact ⟨.prop,
      .pi (coqPTS_rules_prop (.type 1)) hType01 (.pi (coqPTS_rules_prop (.type 0)) hv0 heqAxx)⟩
  | eqRect =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hEqT : CICDerivable env []
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop))))
        (.sort (.type 1)) := by
      have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
        simpa [shift] using Derivable.var hType01
      have hProp1 : CICDerivable env [.sort (.type 0)] (.sort .prop) (.sort (.type 0)) :=
        .weak hProp0 hType01
      exact .pi (coqPTS_rules_type 1 0) hType01
        (.arrow_pi (coqPTS_rules_type 0 0) hA (.arrow_pi (coqPTS_rules_type 0 0) hA hProp1))
    have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
      simpa [shift] using Derivable.var hType01
    have hA₁ : CICDerivable env [.var 0, .sort (.type 0)] (.var 1) (.sort (.type 0)) := by
      simpa [shift] using Derivable.weak hA hA
    have hx₁ : CICDerivable env [.var 0, .sort (.type 0)] (.var 0) (.var 1) := by
      simpa [shift] using Derivable.var hA
    have hT0₁ : CICDerivable env [.var 0, .sort (.type 0)] (.sort (.type 0)) (.sort (.type 1)) :=
      .weak (.weak hType01 hType01) hA
    have hP_ty : CICDerivable env [.var 0, .sort (.type 0)]
        (Term.arrow (.var 1) (.sort (.type 0))) (.sort (.type 1)) :=
      .arrow_pi (coqPTS_rules_type 0 1) hA₁ hT0₁
    let Γ₂ : List CoqTerm :=
      [Term.arrow (.var 1) (.sort (.type 0)), .var 0, .sort (.type 0)]
    have hP₂ : CICDerivable env Γ₂ (.var 0) (Term.arrow (.var 2) (.sort (.type 0))) := by
      simpa [Γ₂, Term.arrow, shift] using Derivable.var hP_ty
    have hx₂ : CICDerivable env Γ₂ (.var 1) (.var 2) := by
      simpa [Γ₂, shift] using Derivable.weak hx₁ hP_ty
    have hPx₂ : CICDerivable env Γ₂ (.app (.var 0) (.var 1)) (.sort (.type 0)) :=
      .arrow_app hP₂ hx₂
    let Γ₃ := [Term.app (.var 0) (.var 1)] ++ Γ₂
    have hA₃ : CICDerivable env Γ₃ (.var 3) (.sort (.type 0)) := by
      have hA₂ : CICDerivable env Γ₂ (.var 2) (.sort (.type 0)) := by
        simpa [Γ₂, shift] using Derivable.weak hA₁ hP_ty
      simpa [Γ₃, Γ₂, shift] using Derivable.weak hA₂ hPx₂
    let Γ₄ := [Term.var 3] ++ Γ₃
    have hy₄ : CICDerivable env Γ₄ (.var 0) (.var 4) := by
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.var hA₃
    have hA₄ : CICDerivable env Γ₄ (.var 4) (.sort (.type 0)) := by
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hA₃ hA₃
    have hx₄ : CICDerivable env Γ₄ (.var 3) (.var 4) := by
      have hx₃ : CICDerivable env Γ₃ (.var 2) (.var 3) := by
        simpa [Γ₃, Γ₂, shift] using Derivable.weak hx₂ hPx₂
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hx₃ hA₃
    have heqc₄ : CICDerivable env Γ₄ (.const .eq)
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop)))) := by
      have hvc : CICValidCtx env Γ₄ := hy₄.validCtx
      simpa [Term.arrow, shift] using
        hvc.const (c := .eq) (A := _) (s := CoqSort.type 1) rfl hEqT
    have heqA₄ : CICDerivable env Γ₄ (.app (.const .eq) (.var 4))
        (Term.arrow (.var 4) (Term.arrow (.var 4) (.sort .prop))) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqc₄ hA₄
    have heqAx₄ : CICDerivable env Γ₄ (.app (.app (.const .eq) (.var 4)) (.var 3))
        (Term.arrow (.var 4) (.sort .prop)) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqA₄ hx₄
    have heqAxy₄ : CICDerivable env Γ₄ (mkEq (.var 4) (.var 3) (.var 0)) (.sort .prop) := by
      simpa [mkEq, subst, shift] using Derivable.app heqAx₄ hy₄
    let Γ₅ := [mkEq (.var 4) (.var 3) (.var 0)] ++ Γ₄
    have hP₅ : CICDerivable env Γ₅ (.var 3) (Term.arrow (.var 5) (.sort (.type 0))) := by
      have hP₃ : CICDerivable env Γ₃ (.var 1) (Term.arrow (.var 3) (.sort (.type 0))) := by
        simpa [Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₂ hPx₂
      have hP₄ : CICDerivable env Γ₄ (.var 2) (Term.arrow (.var 4) (.sort (.type 0))) := by
        simpa [Γ₄, Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₃ hA₃
      simpa [Γ₅, Γ₄, Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₄ heqAxy₄
    have hy₅ : CICDerivable env Γ₅ (.var 1) (.var 5) := by
      simpa [Γ₅, Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hy₄ heqAxy₄
    have hPy₅ : CICDerivable env Γ₅ (.app (.var 3) (.var 1)) (.sort (.type 0)) :=
      .arrow_app hP₅ hy₅
    exact ⟨.type 1, .pi (coqPTS_rules_type 1 1) hType01
      (.pi (coqPTS_rules_type 0 1) hA
        (.pi (coqPTS_rules_type 1 0) hP_ty
          (.pi (coqPTS_rules_type 0 0) hPx₂
            (.pi (coqPTS_rules_type 0 0) hA₃
              (.pi (coqPTS_rules_prop_type 0) heqAxy₄ hPy₅)))))⟩
  | eqInd =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hEqT : CICDerivable env []
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop))))
        (.sort (.type 1)) := by
      have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
        simpa [shift] using Derivable.var hType01
      have hProp1 : CICDerivable env [.sort (.type 0)] (.sort .prop) (.sort (.type 0)) :=
        .weak hProp0 hType01
      exact .pi (coqPTS_rules_type 1 0) hType01
        (.arrow_pi (coqPTS_rules_type 0 0) hA (.arrow_pi (coqPTS_rules_type 0 0) hA hProp1))
    have hA : CICDerivable env [.sort (.type 0)] (.var 0) (.sort (.type 0)) := by
      simpa [shift] using Derivable.var hType01
    have hA₁ : CICDerivable env [.var 0, .sort (.type 0)] (.var 1) (.sort (.type 0)) := by
      simpa [shift] using Derivable.weak hA hA
    have hx₁ : CICDerivable env [.var 0, .sort (.type 0)] (.var 0) (.var 1) := by
      simpa [shift] using Derivable.var hA
    have hProp₁ : CICDerivable env [.var 0, .sort (.type 0)] (.sort .prop) (.sort (.type 0)) :=
      .weak (.weak hProp0 hType01) hA
    have hP_ty : CICDerivable env [.var 0, .sort (.type 0)]
        (Term.arrow (.var 1) (.sort .prop)) (.sort (.type 0)) :=
      .arrow_pi (coqPTS_rules_type 0 0) hA₁ hProp₁
    let Γ₂ : List CoqTerm :=
      [Term.arrow (.var 1) (Term.sort CoqSort.prop), .var 0, .sort (CoqSort.type 0)]
    have hP₂ : CICDerivable env Γ₂ (.var 0) (Term.arrow (.var 2) (.sort .prop)) := by
      simpa [Γ₂, Term.arrow, shift] using Derivable.var hP_ty
    have hx₂ : CICDerivable env Γ₂ (.var 1) (.var 2) := by
      simpa [Γ₂, shift] using Derivable.weak hx₁ hP_ty
    have hPx₂ : CICDerivable env Γ₂ (.app (.var 0) (.var 1)) (.sort .prop) :=
      .arrow_app hP₂ hx₂
    let Γ₃ := [Term.app (.var 0) (.var 1)] ++ Γ₂
    have hA₃ : CICDerivable env Γ₃ (.var 3) (.sort (.type 0)) := by
      have hA₂ : CICDerivable env Γ₂ (.var 2) (.sort (.type 0)) := by
        simpa [Γ₂, shift] using Derivable.weak hA₁ hP_ty
      simpa [Γ₃, Γ₂, shift] using Derivable.weak hA₂ hPx₂
    let Γ₄ := [Term.var 3] ++ Γ₃
    have hy₄ : CICDerivable env Γ₄ (.var 0) (.var 4) := by
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.var hA₃
    have hA₄ : CICDerivable env Γ₄ (.var 4) (.sort (.type 0)) := by
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hA₃ hA₃
    have hx₄ : CICDerivable env Γ₄ (.var 3) (.var 4) := by
      have hx₃ : CICDerivable env Γ₃ (.var 2) (.var 3) := by
        simpa [Γ₃, Γ₂, shift] using Derivable.weak hx₂ hPx₂
      simpa [Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hx₃ hA₃
    have heqc₄ : CICDerivable env Γ₄ (.const .eq)
        (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop)))) := by
      have hvc : CICValidCtx env Γ₄ := hy₄.validCtx
      simpa [Term.arrow, shift] using
        hvc.const (c := .eq) (A := _) (s := CoqSort.type 1) rfl hEqT
    have heqA₄ : CICDerivable env Γ₄ (.app (.const .eq) (.var 4))
        (Term.arrow (.var 4) (Term.arrow (.var 4) (.sort .prop))) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqc₄ hA₄
    have heqAx₄ : CICDerivable env Γ₄ (.app (.app (.const .eq) (.var 4)) (.var 3))
        (Term.arrow (.var 4) (.sort .prop)) := by
      simpa [Term.arrow, subst, shift] using Derivable.app heqA₄ hx₄
    have heqAxy₄ : CICDerivable env Γ₄ (mkEq (.var 4) (.var 3) (.var 0)) (.sort .prop) := by
      simpa [mkEq, subst, shift] using Derivable.app heqAx₄ hy₄
    let Γ₅ := [mkEq (.var 4) (.var 3) (.var 0)] ++ Γ₄
    have hP₅ : CICDerivable env Γ₅ (.var 3) (Term.arrow (.var 5) (.sort .prop)) := by
      have hP₃ : CICDerivable env Γ₃ (.var 1) (Term.arrow (.var 3) (.sort .prop)) := by
        simpa [Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₂ hPx₂
      have hP₄ : CICDerivable env Γ₄ (.var 2) (Term.arrow (.var 4) (.sort .prop)) := by
        simpa [Γ₄, Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₃ hA₃
      simpa [Γ₅, Γ₄, Γ₃, Γ₂, Term.arrow, shift] using Derivable.weak hP₄ heqAxy₄
    have hy₅ : CICDerivable env Γ₅ (.var 1) (.var 5) := by
      simpa [Γ₅, Γ₄, Γ₃, Γ₂, shift] using Derivable.weak hy₄ heqAxy₄
    have hPy₅ : CICDerivable env Γ₅ (.app (.var 3) (.var 1)) (.sort .prop) :=
      .arrow_app hP₅ hy₅
    exact ⟨.prop, .pi (coqPTS_rules_prop (.type 1)) hType01
      (.pi (coqPTS_rules_prop (.type 0)) hA
        (.pi (coqPTS_rules_prop (.type 0)) hP_ty
          (.pi (coqPTS_rules_prop .prop) hPx₂
            (.pi (coqPTS_rules_prop (.type 0)) hA₃
              (.pi (coqPTS_rules_prop .prop) heqAxy₄ hPy₅)))))⟩
  | not =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hPropProp⟩
  | iff =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hPropPropProp⟩
  | bool =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 1, hType01⟩
  | boolTrue =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hBool0⟩
  | boolFalse =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hBool0⟩
  | boolRect =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hP_ty :
        CICDerivable env [] (Term.arrow (.const .bool) (.sort (.type 0))) (.sort (.type 1)) :=
      .arrow_pi (coqPTS_rules_type 0 1) hBool0 hType01
    let Γ₁ := [Term.arrow (.const CoqConst.bool) (.sort (CoqSort.type 0))]
    have hP₁ : CICDerivable env Γ₁ (.var 0) (Term.arrow (.const .bool) (.sort (.type 0))) := by
      simpa [Γ₁, Term.arrow, shift] using Derivable.var hP_ty
    have ht₁ : CICDerivable env Γ₁ (.const .boolTrue) (.const .bool) := by
      simpa [shift] using
        Derivable.weak (.const (c := .boolTrue) (A := _) (s := CoqSort.type 0) rfl hBool0) hP_ty
    have hf₁ : CICDerivable env Γ₁ (.const .boolFalse) (.const .bool) := by
      simpa [shift] using
        Derivable.weak (.const (c := .boolFalse) (A := _) (s := CoqSort.type 0) rfl hBool0) hP_ty
    have hPt₁ : CICDerivable env Γ₁ (.app (.var 0) (.const .boolTrue)) (.sort (.type 0)) :=
      .arrow_app hP₁ ht₁
    let Γ₂ := [Term.app (.var 0) (.const .boolTrue)] ++ Γ₁
    have hPf₂ : CICDerivable env Γ₂ (.app (.var 1) (.const .boolFalse)) (.sort (.type 0)) := by
      have hP₂ :
          CICDerivable env Γ₂ (.var 1) (Term.arrow (.const .bool) (.sort (.type 0))) := by
        simpa [Γ₂, Γ₁, Term.arrow, shift] using Derivable.weak hP₁ hPt₁
      have hf₂ : CICDerivable env Γ₂ (.const .boolFalse) (.const .bool) := by
        simpa [Γ₂, Γ₁, shift] using Derivable.weak hf₁ hPt₁
      exact .arrow_app hP₂ hf₂
    let Γ₃ := [Term.app (.var 1) (.const .boolFalse)] ++ Γ₂
    have hb₃ : CICDerivable env Γ₃ (.const .bool) (.sort (.type 0)) := by
      simpa [Γ₃, Γ₂, Γ₁, shift] using Derivable.weak (.weak (.weak hBool0 hP_ty) hPt₁) hPf₂
    let Γ₄ := [Term.const CoqConst.bool] ++ Γ₃
    have hPb₄ : CICDerivable env Γ₄ (.app (.var 3) (.var 0)) (.sort (.type 0)) := by
      have hP₄ :
          CICDerivable env Γ₄ (.var 3) (Term.arrow (.const .bool) (.sort (.type 0))) := by
        simpa [Γ₄, Γ₃, Γ₂, Γ₁, Term.arrow, shift] using
          Derivable.weak (Derivable.weak (Derivable.weak hP₁ hPt₁) hPf₂) hb₃
      have hv₄ : CICDerivable env Γ₄ (.var 0) (.const .bool) := by
        simpa [Γ₄, Γ₃, Γ₂, Γ₁, shift] using Derivable.var hb₃
      exact .arrow_app hP₄ hv₄
    exact ⟨.type 1, .pi (coqPTS_rules_type 1 0) hP_ty
      (.pi (coqPTS_rules_type 0 0) hPt₁
        (.pi (coqPTS_rules_type 0 0) hPf₂ (.pi (coqPTS_rules_type 0 0) hb₃ hPb₄)))⟩
  | nat =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 1, hType01⟩
  | natO =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, hNat0⟩
  | natS =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    exact ⟨.type 0, .arrow_pi (coqPTS_rules_type 0 0) hNat0 hNat0⟩
  | natRect =>
    simp only [coreConstType, Option.some.injEq] at hcore; subst hcore
    have hP_ty :
        CICDerivable env [] (Term.arrow (.const .nat) (.sort (.type 0))) (.sort (.type 1)) :=
      .arrow_pi (coqPTS_rules_type 0 1) hNat0 hType01
    let Γ₁ := [Term.arrow (.const CoqConst.nat) (.sort (CoqSort.type 0))]
    have hP₁ : CICDerivable env Γ₁ (.var 0) (Term.arrow (.const .nat) (.sort (.type 0))) := by
      simpa [Γ₁, Term.arrow, shift] using Derivable.var hP_ty
    have hO₁ : CICDerivable env Γ₁ (.const .natO) (.const .nat) := by
      simpa [shift] using
        Derivable.weak (.const (c := .natO) (A := _) (s := CoqSort.type 0) rfl hNat0) hP_ty
    have hPO₁ : CICDerivable env Γ₁ (.app (.var 0) (.const .natO)) (.sort (.type 0)) :=
      .arrow_app hP₁ hO₁
    let Γ₂ := [Term.app (.var 0) (.const .natO)] ++ Γ₁
    have hNat₂ : CICDerivable env Γ₂ (.const .nat) (.sort (.type 0)) := by
      simpa [Γ₂, Γ₁, shift] using Derivable.weak (.weak hNat0 hP_ty) hPO₁
    let Γ₂n := [Term.const CoqConst.nat] ++ Γ₂
    have hP₂n :
        CICDerivable env Γ₂n (.var 2) (Term.arrow (.const .nat) (.sort (.type 0))) := by
      simpa [Γ₂n, Γ₂, Γ₁, Term.arrow, shift] using
        Derivable.weak (Derivable.weak hP₁ hPO₁) hNat₂
    have hn₂n : CICDerivable env Γ₂n (.var 0) (.const .nat) := by
      simpa [Γ₂n, Γ₂, Γ₁, shift] using Derivable.var hNat₂
    have hPn₂n : CICDerivable env Γ₂n (.app (.var 2) (.var 0)) (.sort (.type 0)) :=
      .arrow_app hP₂n hn₂n
    have hS₂n :
        CICDerivable env Γ₂n (.const .natS) (Term.arrow (.const .nat) (.const .nat)) := by
      have hvc : CICValidCtx env Γ₂n := hPn₂n.validCtx
      simpa [Term.arrow, shift] using
        hvc.const (c := .natS) (A := _) (s := CoqSort.type 0) rfl
          (.arrow_pi (coqPTS_rules_type 0 0) hNat0 hNat0)
    have hPSn₂n : CICDerivable env Γ₂n (.app (.var 2) (.app (.const .natS) (.var 0)))
        (.sort (.type 0)) :=
      .arrow_app hP₂n (.arrow_app hS₂n hn₂n)
    have hStep₂ : CICDerivable env Γ₂
        (.pi (.const .nat) (Term.arrow (.app (.var 2) (.var 0))
          (.app (.var 2) (.app (.const .natS) (.var 0))))) (.sort (.type 0)) :=
      .pi (coqPTS_rules_type 0 0) hNat₂ (.arrow_pi (coqPTS_rules_type 0 0) hPn₂n hPSn₂n)
    let Γ₃ := [.pi (.const CoqConst.nat) (Term.arrow (.app (.var 2) (.var 0))
      (.app (.var 2) (.app (.const .natS) (.var 0))))] ++ Γ₂
    have hNat₃ : CICDerivable env Γ₃ (.const .nat) (.sort (.type 0)) := by
      simpa [Γ₃, Γ₂, Γ₁, shift] using Derivable.weak hNat₂ hStep₂
    let Γ₄ := [Term.const CoqConst.nat] ++ Γ₃
    have hPn₄ : CICDerivable env Γ₄ (.app (.var 3) (.var 0)) (.sort (.type 0)) := by
      have hP₄ :
          CICDerivable env Γ₄ (.var 3) (Term.arrow (.const .nat) (.sort (.type 0))) := by
        simpa [Γ₄, Γ₃, Γ₂, Γ₁, Term.arrow, shift] using
          Derivable.weak (Derivable.weak (Derivable.weak hP₁ hPO₁) hStep₂) hNat₃
      have hn₄ : CICDerivable env Γ₄ (.var 0) (.const .nat) := by
        simpa [Γ₄, Γ₃, Γ₂, Γ₁, shift] using Derivable.var hNat₃
      exact .arrow_app hP₄ hn₄
    exact ⟨.type 1, .pi (coqPTS_rules_type 1 0) hP_ty
      (.pi (coqPTS_rules_type 0 0) hPO₁
        (.pi (coqPTS_rules_type 0 0) hStep₂ (.pi (coqPTS_rules_type 0 0) hNat₃ hPn₄)))⟩
  | userInd s => exact False.elim ((hnc s).1 rfl)
  | userCtor s => exact False.elim ((hnc s).2.1 rfl)
  | userConst s => exact False.elim ((hnc s).2.2 rfl)

/-- Helper to derive any core CIC constant in a valid context `Γ`. -/
theorem CICValidCtx.coreConst {env : CoqEnv} {Γ : List CoqTerm} (hΓ : CICValidCtx env Γ)
    {c : CoqConst} {T : CoqTerm}
    (hnc : ∀ s, c ≠ .userInd s ∧ c ≠ .userCtor s ∧ c ≠ .userConst s)
    (hcore : coreConstType c = some T) :
    CICDerivable env Γ (.const c) (shift Γ.length 0 T) := by
  have hsig : coqSig env c T := by
    cases c <;> simp only [coqSig] at *
    all_goals try exact hcore
    · exact False.elim ((hnc _).1 rfl)
    · exact False.elim ((hnc _).2.1 rfl)
    · exact False.elim ((hnc _).2.2 rfl)
  rcases coreConst_wellSorted env hnc hcore with ⟨s, hs⟩
  exact hΓ.const hsig hs

/-! ### Derived Context Lookup & Eliminator Typing Rules -/

/-- Derive the typing judgement for a de Bruijn variable `i` in a valid CIC context `Γ`. -/
theorem CICValidCtx.var_idx {env : CoqEnv} :
    ∀ {Γ : List CoqTerm} {i : ℕ} {A : CoqTerm},
      CICValidCtx env Γ → Γ[i]? = some A →
      CICDerivable env Γ (.var i) (shift (i + 1) 0 A)
  | [], _, _, _, h => by cases h
  | B :: Γ, 0, A, hvc, h => by
    cases hvc with
    | cons _ hB =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact Derivable.var hB
  | B :: Γ, i + 1, A, hvc, h => by
    cases hvc with
    | cons hΓ hB =>
      simp only [List.getElem?_cons_succ] at h
      have ih := CICValidCtx.var_idx hΓ h
      have hwk := Derivable.weak ih hB
      rwa [shift_shift_add (Nat.zero_le _) (Nat.zero_le _)] at hwk

/-- Any constant with `coreConstType c = some T` is not a user declaration. -/
theorem CoqConst.ne_user_of_coreConstType {c : CoqConst} {T : CoqTerm}
    (h : coreConstType c = some T) (s : String) :
    c ≠ .userInd s ∧ c ≠ .userCtor s ∧ c ≠ .userConst s := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; simp [coreConstType] at h
  · rintro rfl; simp [coreConstType] at h
  · rintro rfl; simp [coreConstType] at h

/-- Derive any core CIC constant in a valid context `Γ` from `coreConstType c = some T`. -/
theorem CICValidCtx.coreConst' {env : CoqEnv} {Γ : List CoqTerm} (hΓ : CICValidCtx env Γ)
    {c : CoqConst} {T : CoqTerm} (hcore : coreConstType c = some T) :
    CICDerivable env Γ (.const c) (shift Γ.length 0 T) :=
  CICValidCtx.coreConst hΓ (CoqConst.ne_user_of_coreConstType hcore) hcore

private theorem subst_shift_0_le {d k : ℕ} (hkd : k < d) (U M : CoqTerm) :
    subst k U (shift d 0 M) = shift (d - 1) 0 M :=
  subst_shift_cancel (Nat.zero_le _) (by simpa using hkd) U M

/-- Derived typing rule for `I : True`. -/
theorem derivable_mkTrueI {env : CoqEnv} {Γ : List CoqTerm} (hvc : CICValidCtx env Γ) :
    CICDerivable env Γ mkTrueI mkTrue := by
  have h := CICValidCtx.coreConst' hvc (c := .trueI) (T := mkTrue) rfl
  simpa [mkTrueI, mkTrue] using h

/-- Derived typing rule for `conj A B a b : and A B`. -/
theorem derivable_mkConj {env : CoqEnv} {Γ : List CoqTerm} {A B a b : CoqTerm}
    (hA : CICDerivable env Γ A (.sort .prop)) (hB : CICDerivable env Γ B (.sort .prop))
    (ha : CICDerivable env Γ a A) (hb : CICDerivable env Γ b B) :
    CICDerivable env Γ (mkConj A B a b) (mkAnd A B) := by
  have hc : CICDerivable env Γ (.const .conj)
      (.pi (.sort .prop) (.pi (.sort .prop)
        (.pi (.var 1) (.pi (.var 1) (mkAnd (.var 3) (.var 2)))))) := by
    simpa [mkAnd] using CICValidCtx.coreConst' hA.validCtx (c := .conj) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .conj) A)
      (.pi (.sort .prop) (.pi (shift 1 0 A) (.pi (.var 1) (mkAnd (shift 3 0 A) (.var 2))))) := by
    simpa [mkAnd] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .conj) A) B)
      (.pi A (.pi (shift 1 0 B) (mkAnd (shift 2 0 A) (shift 2 0 B)))) := by
    simpa [mkAnd, subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h1 hB
  have h3 : CICDerivable env Γ (.app (.app (.app (.const .conj) A) B) a)
      (.pi B (mkAnd (shift 1 0 A) (shift 1 0 B))) := by
    simpa [mkAnd, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h2 ha
  simpa [mkConj, mkAnd] using Derivable.app h3 hb

/-- Derived typing rule for `or_introl A B a : or A B`. -/
theorem derivable_mkOrIntrol {env : CoqEnv} {Γ : List CoqTerm} {A B a : CoqTerm}
    (hA : CICDerivable env Γ A (.sort .prop)) (hB : CICDerivable env Γ B (.sort .prop))
    (ha : CICDerivable env Γ a A) :
    CICDerivable env Γ (mkOrIntrol A B a) (mkOr A B) := by
  have hc : CICDerivable env Γ (.const .orIntrol)
      (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.var 1) (mkOr (.var 2) (.var 1))))) := by
    simpa [mkOr] using CICValidCtx.coreConst' hA.validCtx (c := .orIntrol) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .orIntrol) A)
      (.pi (.sort .prop) (.pi (shift 1 0 A) (mkOr (shift 2 0 A) (.var 1)))) := by
    simpa [mkOr] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .orIntrol) A) B)
      (.pi A (mkOr (shift 1 0 A) (shift 1 0 B))) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h1 hB
  simpa [mkOrIntrol, mkOr] using Derivable.app h2 ha

/-- Derived typing rule for `or_intror A B b : or A B`. -/
theorem derivable_mkOrIntror {env : CoqEnv} {Γ : List CoqTerm} {A B b : CoqTerm}
    (hA : CICDerivable env Γ A (.sort .prop)) (hB : CICDerivable env Γ B (.sort .prop))
    (hb : CICDerivable env Γ b B) :
    CICDerivable env Γ (mkOrIntror A B b) (mkOr A B) := by
  have hc : CICDerivable env Γ (.const .orIntror)
      (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.var 0) (mkOr (.var 2) (.var 1))))) := by
    simpa [mkOr] using CICValidCtx.coreConst' hA.validCtx (c := .orIntror) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .orIntror) A)
      (.pi (.sort .prop) (.pi (.var 0) (mkOr (shift 2 0 A) (.var 1)))) := by
    simpa [mkOr] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .orIntror) A) B)
      (.pi B (mkOr (shift 1 0 A) (shift 1 0 B))) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h1 hB
  simpa [mkOrIntror, mkOr] using Derivable.app h2 hb

/-- Derived typing rule for `eq_refl A x : eq A x x`. -/
theorem derivable_mkEqRefl {env : CoqEnv} {Γ : List CoqTerm} {A x : CoqTerm}
    (hA : CICDerivable env Γ A (.sort (.type 0))) (hx : CICDerivable env Γ x A) :
    CICDerivable env Γ (mkEqRefl A x) (mkEq A x x) := by
  have hc : CICDerivable env Γ (.const .eqRefl)
      (.pi (.sort (.type 0)) (.pi (.var 0) (mkEq (.var 1) (.var 0) (.var 0)))) := by
    simpa [mkEq] using CICValidCtx.coreConst' hA.validCtx (c := .eqRefl) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .eqRefl) A)
      (.pi A (mkEq (shift 1 0 A) (.var 0) (.var 0))) := by
    simpa [mkEq] using Derivable.app hc hA
  simpa [mkEqRefl, mkEq] using Derivable.app h1 hx

/-- Derived typing rule for `False_ind P h : P`. -/
theorem derivable_mkFalseInd {env : CoqEnv} {Γ : List CoqTerm} {P h : CoqTerm}
    (hP : CICDerivable env Γ P (.sort .prop)) (hh : CICDerivable env Γ h mkFalse) :
    CICDerivable env Γ (mkFalseInd P h) P := by
  have hc : CICDerivable env Γ (.const .falseInd)
      (.pi (.sort .prop) (.pi mkFalse (.var 1))) := by
    simpa [mkFalse] using CICValidCtx.coreConst' hP.validCtx (c := .falseInd) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .falseInd) P) (.pi mkFalse (shift 1 0 P)) := by
    simpa [mkFalse] using Derivable.app hc hP
  simpa [mkFalseInd] using Derivable.app h1 hh

/-- Derived typing rule for `False_rect P h : P`. -/
theorem derivable_mkFalseRect {env : CoqEnv} {Γ : List CoqTerm} {P h : CoqTerm}
    (hP : CICDerivable env Γ P (.sort (.type 0))) (hh : CICDerivable env Γ h mkFalse) :
    CICDerivable env Γ (mkFalseRect P h) P := by
  have hc : CICDerivable env Γ (.const .falseRect)
      (.pi (.sort (.type 0)) (.pi mkFalse (.var 1))) := by
    simpa [mkFalse] using CICValidCtx.coreConst' hP.validCtx (c := .falseRect) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .falseRect) P) (.pi mkFalse (shift 1 0 P)) := by
    simpa [mkFalse] using Derivable.app hc hP
  simpa [mkFalseRect] using Derivable.app h1 hh

/-- Derived typing rule for `and_ind A B P f h : P`. -/
theorem derivable_mkAndInd {env : CoqEnv} {Γ : List CoqTerm} {A B P f h : CoqTerm}
    (hA : CICDerivable env Γ A (.sort .prop)) (hB : CICDerivable env Γ B (.sort .prop))
    (hP : CICDerivable env Γ P (.sort .prop))
    (hf : CICDerivable env Γ f (A.arrow (B.arrow P)))
    (hh : CICDerivable env Γ h (mkAnd A B)) :
    CICDerivable env Γ (mkAndInd A B P f h) P := by
  have hc : CICDerivable env Γ (.const .andInd)
      (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.sort .prop)
        (.pi (Term.arrow (.var 2) (Term.arrow (.var 1) (.var 0)))
          (.pi (mkAnd (.var 3) (.var 2)) (.var 2)))))) := by
    simpa [mkAnd] using CICValidCtx.coreConst' hA.validCtx (c := .andInd) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .andInd) A)
      (.pi (.sort .prop) (.pi (.sort .prop)
        (.pi (Term.arrow (shift 2 0 A) (Term.arrow (.var 1) (.var 0)))
          (.pi (mkAnd (shift 3 0 A) (.var 2)) (.var 2))))) := by
    simpa [mkAnd] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .andInd) A) B)
      (.pi (.sort .prop)
        (.pi (Term.arrow (shift 1 0 A) (Term.arrow (shift 1 0 B) (.var 0)))
          (.pi (mkAnd (shift 2 0 A) (shift 2 0 B)) (.var 2)))) := by
    simpa [mkAnd, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h1 hB
  have h3 : CICDerivable env Γ (.app (.app (.app (.const .andInd) A) B) P)
      (.pi (Term.arrow A (Term.arrow B P))
        (.pi (mkAnd (shift 1 0 A) (shift 1 0 B)) (shift 2 0 P))) := by
    simpa [mkAnd, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h2 hP
  have h4 : CICDerivable env Γ (.app (.app (.app (.app (.const .andInd) A) B) P) f)
      (.pi (mkAnd A B) (shift 1 0 P)) := by
    simpa [mkAnd, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h3 hf
  simpa [mkAndInd] using Derivable.app h4 hh

/-- Derived typing rule for `or_ind A B P f g h : P`. -/
theorem derivable_mkOrInd {env : CoqEnv} {Γ : List CoqTerm} {A B P f g h : CoqTerm}
    (hA : CICDerivable env Γ A (.sort .prop)) (hB : CICDerivable env Γ B (.sort .prop))
    (hP : CICDerivable env Γ P (.sort .prop))
    (hf : CICDerivable env Γ f (A.arrow P)) (hg : CICDerivable env Γ g (B.arrow P))
    (hh : CICDerivable env Γ h (mkOr A B)) :
    CICDerivable env Γ (mkOrInd A B P f g h) P := by
  have hc : CICDerivable env Γ (.const .orInd)
      (.pi (.sort .prop) (.pi (.sort .prop) (.pi (.sort .prop)
        (.pi (Term.arrow (.var 2) (.var 0))
          (.pi (Term.arrow (.var 2) (.var 1))
            (.pi (mkOr (.var 4) (.var 3)) (.var 3))))))) := by
    simpa [mkOr] using CICValidCtx.coreConst' hA.validCtx (c := .orInd) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .orInd) A)
      (.pi (.sort .prop) (.pi (.sort .prop)
        (.pi (Term.arrow (shift 2 0 A) (.var 0))
          (.pi (Term.arrow (.var 2) (.var 1))
            (.pi (mkOr (shift 4 0 A) (.var 3)) (.var 3)))))) := by
    simpa [mkOr] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .orInd) A) B)
      (.pi (.sort .prop)
        (.pi (Term.arrow (shift 1 0 A) (.var 0))
          (.pi (Term.arrow (shift 2 0 B) (.var 1))
            (.pi (mkOr (shift 3 0 A) (shift 3 0 B)) (.var 3))))) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 3 < 4)] using Derivable.app h1 hB
  have h3 : CICDerivable env Γ (.app (.app (.app (.const .orInd) A) B) P)
      (.pi (Term.arrow A P)
        (.pi (Term.arrow (shift 1 0 B) (shift 1 0 P))
          (.pi (mkOr (shift 2 0 A) (shift 2 0 B)) (shift 3 0 P)))) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h2 hP
  have h4 : CICDerivable env Γ (.app (.app (.app (.app (.const .orInd) A) B) P) f)
      (.pi (Term.arrow B P) (.pi (mkOr (shift 1 0 A) (shift 1 0 B)) (shift 2 0 P))) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h3 hf
  have h5 : CICDerivable env Γ
      (.app (.app (.app (.app (.app (.const .orInd) A) B) P) f) g)
      (.pi (mkOr A B) (shift 1 0 P)) := by
    simpa [mkOr, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h4 hg
  simpa [mkOrInd] using Derivable.app h5 hh

/-- Derived typing rule for `eq_ind A x P px y h : app P y`. -/
theorem derivable_mkEqInd {env : CoqEnv} {Γ : List CoqTerm} {A x P px y h : CoqTerm}
    (hA : CICDerivable env Γ A (.sort (.type 0))) (hx : CICDerivable env Γ x A)
    (hP : CICDerivable env Γ P (A.arrow (.sort .prop))) (hpx : CICDerivable env Γ px (.app P x))
    (hy : CICDerivable env Γ y A) (hh : CICDerivable env Γ h (mkEq A x y)) :
    CICDerivable env Γ (mkEqInd A x P px y h) (.app P y) := by
  have hc : CICDerivable env Γ (.const .eqInd)
      (.pi (.sort (.type 0)) (.pi (.var 0)
        (.pi (Term.arrow (.var 1) (.sort .prop))
          (.pi (.app (.var 0) (.var 1))
            (.pi (.var 3)
              (.pi (mkEq (.var 4) (.var 3) (.var 0)) (.app (.var 3) (.var 1)))))))) := by
    simpa [mkEq] using CICValidCtx.coreConst' hA.validCtx (c := .eqInd) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .eqInd) A)
      (.pi A
        (.pi (Term.arrow (shift 1 0 A) (.sort .prop))
          (.pi (.app (.var 0) (.var 1))
            (.pi (shift 3 0 A)
              (.pi (mkEq (shift 4 0 A) (.var 3) (.var 0)) (.app (.var 3) (.var 1))))))) := by
    simpa [mkEq] using Derivable.app hc hA
  have h2 : CICDerivable env Γ (.app (.app (.const .eqInd) A) x)
      (.pi (Term.arrow A (.sort .prop))
        (.pi (.app (.var 0) (shift 1 0 x))
          (.pi (shift 2 0 A)
            (.pi (mkEq (shift 3 0 A) (shift 3 0 x) (.var 0)) (.app (.var 3) (.var 1)))))) := by
    simpa [mkEq, subst_shift_0_le (by decide : 2 < 3),
      subst_shift_0_le (by decide : 3 < 4)] using Derivable.app h1 hx
  have h3 : CICDerivable env Γ (.app (.app (.app (.const .eqInd) A) x) P)
      (.pi (.app P x)
        (.pi (shift 1 0 A)
          (.pi (mkEq (shift 2 0 A) (shift 2 0 x) (.var 0))
            (.app (shift 3 0 P) (.var 1))))) := by
    simpa [mkEq, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h2 hP
  have h4 : CICDerivable env Γ (.app (.app (.app (.app (.const .eqInd) A) x) P) px)
      (.pi A (.pi (mkEq (shift 1 0 A) (shift 1 0 x) (.var 0))
        (.app (shift 2 0 P) (.var 1)))) := by
    simpa [mkEq, subst_shift_0_le (by decide : 1 < 2),
      subst_shift_0_le (by decide : 2 < 3)] using Derivable.app h3 hpx
  have h5 : CICDerivable env Γ
      (.app (.app (.app (.app (.app (.const .eqInd) A) x) P) px) y)
      (.pi (mkEq A x y) (.app (shift 1 0 P) (shift 1 0 y))) := by
    simpa [mkEq, subst_shift_0_le (by decide : 1 < 2)] using Derivable.app h4 hy
  simpa [mkEqInd] using Derivable.app h5 hh

/-- Derived typing rule for `eq A x y : Prop`. -/
theorem derivable_mkEq {env : CoqEnv} {Γ : List CoqTerm} {A x y : CoqTerm}
    (hA : CICDerivable env Γ A (.sort (.type 0)))
    (hx : CICDerivable env Γ x A) (hy : CICDerivable env Γ y A) :
    CICDerivable env Γ (mkEq A x y) (.sort .prop) := by
  have hc : CICDerivable env Γ (.const .eq)
      (.pi (.sort (.type 0)) (Term.arrow (.var 0) (Term.arrow (.var 0) (.sort .prop)))) := by
    simpa using CICValidCtx.coreConst' hA.validCtx (c := .eq) (T := _) rfl
  have h1 : CICDerivable env Γ (.app (.const .eq) A)
      (Term.arrow A (Term.arrow A (.sort .prop))) := by
    simpa using Derivable.app hc hA
  exact .arrow_app (.arrow_app h1 hx) hy

/-- Derived typing rule for `and p q : Prop`. -/
theorem derivable_mkAnd {env : CoqEnv} {Γ : List CoqTerm} {p q : CoqTerm}
    (hp : CICDerivable env Γ p (.sort .prop)) (hq : CICDerivable env Γ q (.sort .prop)) :
    CICDerivable env Γ (mkAnd p q) (.sort .prop) := by
  have hc : CICDerivable env Γ (.const .and)
      (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
    simpa using CICValidCtx.coreConst' hp.validCtx (c := .and) (T := _) rfl
  exact .arrow_app (.arrow_app hc hp) hq

/-- Derived typing rule for `or p q : Prop`. -/
theorem derivable_mkOr {env : CoqEnv} {Γ : List CoqTerm} {p q : CoqTerm}
    (hp : CICDerivable env Γ p (.sort .prop)) (hq : CICDerivable env Γ q (.sort .prop)) :
    CICDerivable env Γ (mkOr p q) (.sort .prop) := by
  have hc : CICDerivable env Γ (.const .or)
      (Term.arrow (.sort .prop) (Term.arrow (.sort .prop) (.sort .prop))) := by
    simpa using CICValidCtx.coreConst' hp.validCtx (c := .or) (T := _) rfl
  exact .arrow_app (.arrow_app hc hp) hq

/-- Derived typing rule for `True : Prop`. -/
theorem derivable_mkTrue {env : CoqEnv} {Γ : List CoqTerm} (hvc : CICValidCtx env Γ) :
    CICDerivable env Γ mkTrue (.sort .prop) := by
  have hc := CICValidCtx.coreConst' hvc (c := .logicTrue) (T := .sort .prop) rfl
  simpa [mkTrue] using hc

/-- Derived typing rule for `False : Prop`. -/
theorem derivable_mkFalse {env : CoqEnv} {Γ : List CoqTerm} (hvc : CICValidCtx env Γ) :
    CICDerivable env Γ mkFalse (.sort .prop) := by
  have hc := CICValidCtx.coreConst' hvc (c := .logicFalse) (T := .sort .prop) rfl
  simpa [mkFalse] using hc

end Papers.arxiv_2411_01188
