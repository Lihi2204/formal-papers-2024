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
# Non-Extensional Tagged-Function Model and Necessity of Extensionality in HOLALA

Section 3 (`main.tex:1329`) notes that in HOLALA, recovering the original HOL Light definitions
of `→` and `∀` as theorems takes place *after the introduction of the axiom of extensionality*.
This module constructs a concrete non-extensional (intensional) model in which function spaces
`A → B` are interpreted as tagged pairs `(Denote A → Denote B) × Bool`: every λ-abstraction
carries tag `false`, whereas the primitive constants `=`, `→`, and `∀` carry tag `true`, while
application ignores the tag.

All 14 primitive HOLALA inference rules and all 6 HOLALA connective definitions hold in this model,
yet neither `⊢ (→) = λ p q. (p ∧ q) = p` nor `⊢ (∀_A) = λ p. (p = λ x. ⊤)` is valid. Hence
functional extensionality (`ETA_AX`) is strictly necessary for recovering HOL Light's original
definitions inside HOLALA.

## Main definitions

- `denoteIntType`, `evalIntConst`, `evalIntTerm`, `evalIntBool`, `ValidInt`: tagged-function
  intensional HOL semantics.

## Main results

- `holala_noEta_sound_intensional`: every derivation in `HOLALADeriv false sig Γ p` is valid in
  the intensional tagged-function model.
- `holala_noEta_cannot_recover_defImp`: without `ETA_AX`, HOLALA cannot prove
  `⊢ (→) = holLightImpDef`.
- `holala_noEta_cannot_recover_defForall`: without `ETA_AX`, HOLALA cannot prove
  `⊢ (∀_A) = holLightForallDef A`.
-/

public section

namespace Papers.arxiv_2412_20973

/-- Intensional type-operator denotation interpreting function types `A → B` as tagged pairs
`(T₁ → T₂) × Bool`. -/
def denoteIntTyOp : String → List Type → Type
  | "bool", [] => Bool
  | "fun", [T₁, T₂] => (T₁ → T₂) × Bool
  | _, _ => PUnit

/-- Intensional semantic denotation of a `HolType`. -/
def denoteIntType (τ : Nat → Type) : HolType → Type
  | .tvar α => τ α
  | .tyOp name args => denoteIntTyOp name (args.attach.map fun ⟨a, _⟩ ↦ denoteIntType τ a)

@[simp]
theorem denoteIntType_tvar (τ : Nat → Type) (α : Nat) :
    denoteIntType τ (.tvar α) = τ α := by rw [denoteIntType]

theorem denoteIntType_tyOp (τ : Nat → Type) (name : String) (args : List HolType) :
    denoteIntType τ (.tyOp name args) = denoteIntTyOp name (args.map (denoteIntType τ)) := by
  rw [denoteIntType]; congr 1
  induction args with
  | nil => rfl
  | cons a as _ =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    congr 1

@[simp]
theorem denoteIntType_bool (τ : Nat → Type) : denoteIntType τ .bool = Bool := by
  rw [denoteIntType_tyOp]; rfl

@[simp]
theorem denoteIntType_arr (τ : Nat → Type) (A B : HolType) :
    denoteIntType τ (A.arr B) = ((denoteIntType τ A → denoteIntType τ B) × Bool) := by
  rw [denoteIntType_tyOp]; rfl

/-- Every type denotes a nonempty carrier in the intensional model. -/
theorem denoteIntType_nonempty (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) :
    ∀ A : HolType, Nonempty (denoteIntType τ A)
  | .tvar α => by rw [denoteIntType_tvar]; exact hτ α
  | .tyOp name args => by
    rw [denoteIntType_tyOp]
    match name, args with
    | "bool", [] => exact ⟨true⟩
    | "fun", [A, B] =>
      obtain ⟨b⟩ := denoteIntType_nonempty τ hτ B
      exact ⟨(fun _ ↦ b, false)⟩
    | name, args =>
      unfold denoteIntTyOp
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
              obtain ⟨vb⟩ := denoteIntType_nonempty τ hτ b
              exact ⟨(fun _ ↦ hlist.2 ▸ vb, false)⟩
            | cons _ _ => simp at hlist
      · exact ⟨PUnit.unit⟩

theorem denoteIntType_inst (τ : Nat → Type) (θ : Nat → HolType) :
    ∀ A : HolType,
      denoteIntType τ (HolType.inst θ A) = denoteIntType (fun α ↦ denoteIntType τ (θ α)) A
  | .tvar _ => by simp
  | .tyOp name args => by
    rw [HolType.inst_tyOp, denoteIntType_tyOp, denoteIntType_tyOp, List.map_map]
    congr 1
    exact denoteIntType_inst_list τ θ args
where
  denoteIntType_inst_list (τ : Nat → Type) (θ : Nat → HolType) :
      ∀ args : List HolType,
        args.map (denoteIntType τ ∘ HolType.inst θ) =
          args.map (denoteIntType (fun α ↦ denoteIntType τ (θ α)))
    | [] => rfl
    | a :: as => by
      simp only [List.map_cons, Function.comp_apply, List.cons.injEq]
      exact ⟨denoteIntType_inst τ θ a, denoteIntType_inst_list τ θ as⟩

private def toIArr {τ : Nat → Type} {A B : HolType} (x : denoteIntType τ (A.arr B)) :
    (denoteIntType τ A → denoteIntType τ B) × Bool :=
  cast (denoteIntType_arr τ A B) x

private def ofIArr {τ : Nat → Type} {A B : HolType}
    (f : denoteIntType τ A → denoteIntType τ B) (tag : Bool) : denoteIntType τ (A.arr B) :=
  cast (denoteIntType_arr τ A B).symm (f, tag)

private def toIBool {τ : Nat → Type} (x : denoteIntType τ .bool) : Bool :=
  cast (denoteIntType_bool τ) x

private def ofIBool {τ : Nat → Type} (b : Bool) : denoteIntType τ .bool :=
  cast (denoteIntType_bool τ).symm b

@[simp] private theorem toIArr_ofIArr {τ : Nat → Type} {A B : HolType}
    (f : denoteIntType τ A → denoteIntType τ B) (tag : Bool) :
    toIArr (ofIArr f tag) = (f, tag) := by simp [toIArr, ofIArr]

@[simp] private theorem ofIArr_toIArr {τ : Nat → Type} {A B : HolType}
    (x : denoteIntType τ (A.arr B)) : ofIArr (toIArr x).1 (toIArr x).2 = x := by
  simp [toIArr, ofIArr]

@[simp] private theorem toIBool_ofIBool {τ : Nat → Type} (b : Bool) :
    toIBool (ofIBool (τ := τ) b) = b := by simp [toIBool, ofIBool]

@[simp] private theorem ofIBool_toIBool {τ : Nat → Type} (x : denoteIntType τ .bool) :
    ofIBool (toIBool x) = x := by simp [toIBool, ofIBool]

private theorem eq_of_toIArr_eq {τ : Nat → Type} {A B : HolType}
    {x y : denoteIntType τ (A.arr B)} (h1 : (toIArr x).1 = (toIArr y).1)
    (h2 : (toIArr x).2 = (toIArr y).2) : x = y := by
  rw [← ofIArr_toIArr x, ← ofIArr_toIArr y, h1, h2]

private theorem eq_of_toIBool_eq {τ : Nat → Type} {x y : denoteIntType τ .bool}
    (h : toIBool x = toIBool y) : x = y := by
  rw [← ofIBool_toIBool x, ← ofIBool_toIBool y, h]

private theorem ofIBool_heq {τ₁ τ₂ : Nat → Type} (b : Bool) :
    ofIBool (τ := τ₁) b ≍ ofIBool (τ := τ₂) b :=
  (cast_heq (denoteIntType_bool τ₁).symm b).trans (cast_heq (denoteIntType_bool τ₂).symm b).symm

private theorem toIBool_eq_of_heq {τ₁ τ₂ : Nat → Type}
    {x : denoteIntType τ₁ .bool} {y : denoteIntType τ₂ .bool} (h : x ≍ y) :
    toIBool x = toIBool y :=
  eq_of_heq ((cast_heq (denoteIntType_bool τ₁) x).trans
    (h.trans (cast_heq (denoteIntType_bool τ₂) y).symm))

private theorem pairFun_heq {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {t₁ t₂ : Bool}
    (hf : ∀ (x₁ : α₁) (x₂ : α₂), x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) (ht : t₁ = t₂) :
    (f₁, t₁) ≍ (f₂, t₂) := by
  subst hα; subst hβ; subst ht
  exact heq_of_eq (Prod.ext (funext fun x ↦ eq_of_heq (hf x x HEq.rfl)) rfl)

private theorem pairApp_heq {α₁ α₂ β₁ β₂ : Type} (hα : α₁ = α₂) (hβ : β₁ = β₂)
    {p₁ : (α₁ → β₁) × Bool} {p₂ : (α₂ → β₂) × Bool} {x₁ : α₁} {x₂ : α₂}
    (hp : p₁ ≍ p₂) (hx : x₁ ≍ x₂) : p₁.1 x₁ ≍ p₂.1 x₂ := by
  subst hα; subst hβ; subst hp; subst hx; rfl

private theorem ofIArr_heq {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteIntType τ₁ A₁ = denoteIntType τ₂ A₂)
    (hB : denoteIntType τ₁ B₁ = denoteIntType τ₂ B₂)
    {f₁ : denoteIntType τ₁ A₁ → denoteIntType τ₁ B₁}
    {f₂ : denoteIntType τ₂ A₂ → denoteIntType τ₂ B₂} {tag : Bool}
    (hf : ∀ (x₁ : denoteIntType τ₁ A₁) (x₂ : denoteIntType τ₂ A₂),
      x₁ ≍ x₂ → f₁ x₁ ≍ f₂ x₂) :
    ofIArr f₁ tag ≍ ofIArr f₂ tag :=
  (cast_heq _ (f₁, tag)).trans ((pairFun_heq hA hB hf rfl).trans (cast_heq _ (f₂, tag)).symm)

private theorem toIArr_app_heq {τ₁ τ₂ : Nat → Type} {A₁ A₂ B₁ B₂ : HolType}
    (hA : denoteIntType τ₁ A₁ = denoteIntType τ₂ A₂)
    (hB : denoteIntType τ₁ B₁ = denoteIntType τ₂ B₂)
    {p₁ : denoteIntType τ₁ (A₁.arr B₁)} {p₂ : denoteIntType τ₂ (A₂.arr B₂)}
    {x₁ : denoteIntType τ₁ A₁} {x₂ : denoteIntType τ₂ A₂}
    (hp : p₁ ≍ p₂) (hx : x₁ ≍ x₂) :
    (toIArr p₁).1 x₁ ≍ (toIArr p₂).1 x₂ :=
  pairApp_heq hA hB ((cast_heq _ p₁).trans (hp.trans (cast_heq _ p₂).symm)) hx

private theorem choice_heq {T₁ T₂ : Type} (hT : T₁ = T₂) (h₁ : Nonempty T₁) (h₂ : Nonempty T₂) :
    Classical.choice h₁ ≍ Classical.choice h₂ := by
  subst hT; rfl

/-- Bound-variable environment for the intensional model. -/
inductive IntBEnv (τ : Nat → Type) : List HolType → Type 1 where
  /-- Empty environment. -/
  | nil : IntBEnv τ []
  /-- Push a value. -/
  | cons {A : HolType} {B : List HolType} : denoteIntType τ A → IntBEnv τ B → IntBEnv τ (A :: B)

private def IntBEnv.get {τ : Nat → Type} :
    ∀ {B : List HolType} {k : Nat} {A : HolType},
      IntBEnv τ B → B[k]? = some A → denoteIntType τ A
  | [], _, _, .nil, h => by simp at h
  | _ :: _, 0, _, .cons v _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ v
  | _ :: _, k + 1, _, .cons _ β, h => β.get (by simpa using h)

private def IntBEnv.append {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType}, IntBEnv τ B₁ → IntBEnv τ B₂ → IntBEnv τ (B₁ ++ B₂)
  | [], _, .nil, β₂ => β₂
  | _ :: _, _, .cons v β₁, β₂ => .cons v (β₁.append β₂)

private theorem IntBEnv.get_append_left {τ : Nat → Type} :
    ∀ {B₁ B₂ : List HolType} (β₁ : IntBEnv τ B₁) (β₂ : IntBEnv τ B₂) {k : Nat} {T : HolType}
      (hk : B₁[k]? = some T) (hk' : (B₁ ++ B₂)[k]? = some T),
      (β₁.append β₂).get hk' = β₁.get hk
  | [], _, .nil, _, _, _, hk, _ => by simp at hk
  | _ :: _, _, .cons _ _, _, 0, _, _, _ => rfl
  | _ :: _, _, .cons _ β₁, β₂, k + 1, _, hk, hk' =>
    IntBEnv.get_append_left β₁ β₂ (by simpa using hk) (by simpa using hk')

private theorem IntBEnv.get_append_last {τ : Nat → Type} {A : HolType} (v : denoteIntType τ A) :
    ∀ {B : List HolType} (β : IntBEnv τ B) (hk : (B ++ [A])[B.length]? = some A),
      (β.append (.cons v .nil)).get hk = v
  | [], .nil, _ => rfl
  | _ :: _, .cons _ β, hk =>
    IntBEnv.get_append_last v β (by
      simp only [List.length_cons, List.cons_append, List.getElem?_cons_succ] at hk
      exact hk)

/-- Free-variable valuation for the intensional model. -/
public abbrev IntFEnv (τ : Nat → Type) : Type :=
  (x : Nat) → (A : HolType) → denoteIntType τ A

private def intFEnvUpdate {τ : Nat → Type} (ρ : IntFEnv τ)
    (x : Nat) (A : HolType) (v : denoteIntType τ A) : IntFEnv τ :=
  fun y B ↦
    if y = x then
      if hB : B = A then hB ▸ v else ρ y B
    else ρ y B

@[simp]
private theorem intFEnvUpdate_self {τ : Nat → Type} (ρ : IntFEnv τ)
    (x : Nat) (A : HolType) (v : denoteIntType τ A) : intFEnvUpdate ρ x A v x A = v := by
  simp [intFEnvUpdate]

private theorem intFEnvUpdate_of_ne {τ : Nat → Type} (ρ : IntFEnv τ)
    {x y : Nat} {A B : HolType} (v : denoteIntType τ A) (h : ¬ (y = x ∧ B = A)) :
    intFEnvUpdate ρ x A v y B = ρ y B := by
  simp only [intFEnvUpdate]
  split_ifs with hy hB
  · exact absurd ⟨hy, hB⟩ h
  · rfl
  · rfl

/-- Intensional constant interpretation: primitives `=`, `→`, `∀` carry tag `true`, while
derived λ-defined connectives `∧`, `∨`, `¬`, `∃` carry tag `false` matching their λ-definitions. -/
noncomputable def evalIntConst (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (c : HolConst) (A : HolType) : denoteIntType τ A := by
  classical
  exact match c, A with
  | .logic .eq, .tyOp "fun" [T, .tyOp "fun" [T', .tyOp "bool" []]] =>
    ofIArr (fun x ↦ ofIArr (fun y ↦ ofIBool (if h : T = T' then decide (h ▸ x = y) else false))
      true) true
  | .logic .imp, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofIArr (fun p ↦ ofIArr (fun q ↦ ofIBool ((!toIBool p) || toIBool q)) true) true
  | .logic .forall_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofIArr (fun P ↦ ofIBool (decide (∀ x : denoteIntType τ T, toIBool ((toIArr P).1 x) = true)))
      true
  | .logic .exists_, .tyOp "fun" [.tyOp "fun" [T, .tyOp "bool" []], .tyOp "bool" []] =>
    ofIArr (fun P ↦ ofIBool (decide (∃ x : denoteIntType τ T, toIBool ((toIArr P).1 x) = true)))
      false
  | .logic .top, .tyOp "bool" [] => ofIBool true
  | .logic .bot, .tyOp "bool" [] => ofIBool false
  | .logic .and, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofIArr (fun p ↦ ofIArr (fun q ↦ ofIBool (toIBool p && toIBool q)) false) false
  | .logic .or, .tyOp "fun" [.tyOp "bool" [], .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []]] =>
    ofIArr (fun p ↦ ofIArr (fun q ↦ ofIBool (toIBool p || toIBool q)) false) false
  | .logic .not, .tyOp "fun" [.tyOp "bool" [], .tyOp "bool" []] =>
    ofIArr (fun p ↦ ofIBool (!(toIBool p))) false
  | _, A => Classical.choice (denoteIntType_nonempty τ hτ A)

/-- Intensional term evaluation: every `abs` produces a function tagged `false`, while `app`
extracts `.1` ignoring the tag. -/
noncomputable def evalIntTerm (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) :
    ∀ {B : List HolType}, IntBEnv τ B → HolTerm → (A : HolType) → denoteIntType τ A
  | B, β, .bvar k, A =>
    if hk : B[k]? = some A then β.get hk
    else Classical.choice (denoteIntType_nonempty τ hτ A)
  | _, _, .fvar x T, A =>
    if hT : T = A then hT ▸ ρ x T
    else Classical.choice (denoteIntType_nonempty τ hτ A)
  | _, _, .const c T, A =>
    if hT : T = A then hT ▸ evalIntConst τ hτ c T
    else Classical.choice (denoteIntType_nonempty τ hτ A)
  | _, β, .abs D body, A =>
    match A with
    | .tyOp "fun" [D', C] =>
      if hD : D' = D then
        ofIArr (fun v ↦ evalIntTerm τ hτ ρ (.cons (hD ▸ v) β) body C) false
      else Classical.choice (denoteIntType_nonempty τ hτ _)
    | A => Classical.choice (denoteIntType_nonempty τ hτ A)
  | B, β, .app fn arg, A =>
    match termType B arg with
    | some D => (toIArr (evalIntTerm τ hτ ρ β fn (D.arr A))).1 (evalIntTerm τ hτ ρ β arg D)
    | none => Classical.choice (denoteIntType_nonempty τ hτ A)

/-- Boolean truth value of a closed formula in the intensional model. -/
noncomputable def evalIntBool (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ)
    (p : HolTerm) : Bool :=
  toIBool (evalIntTerm τ hτ ρ .nil p .bool)

/-- Validity of a sequent in the intensional tagged-function model. -/
def ValidInt (Γ : Finset HolTerm) (p : HolTerm) : Prop :=
  ∀ (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ),
    (∀ H ∈ Γ, evalIntBool τ hτ ρ H = true) → evalIntBool τ hτ ρ p = true

private theorem evalIntTerm_fvar (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ)
    {B : List HolType} (β : IntBEnv τ B) (x : Nat) (A : HolType) :
    evalIntTerm τ hτ ρ β (.fvar x A) A = ρ x A := by simp [evalIntTerm]

private theorem evalIntTerm_bvar (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ)
    {B : List HolType} (β : IntBEnv τ B) {k : Nat} {A : HolType} (hk : B[k]? = some A) :
    evalIntTerm τ hτ ρ β (.bvar k) A = β.get hk := by simp [evalIntTerm, hk]

private theorem evalIntTerm_const (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ)
    {B : List HolType} (β : IntBEnv τ B) (c : HolConst) (A : HolType) :
    evalIntTerm τ hτ ρ β (.const c A) A = evalIntConst τ hτ c A := by simp [evalIntTerm]

private theorem evalIntTerm_abs (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ)
    {B : List HolType} (β : IntBEnv τ B) (D C : HolType) (body : HolTerm) :
    toIArr (evalIntTerm τ hτ ρ β (.abs D body) (D.arr C)) =
      (fun v ↦ evalIntTerm τ hτ ρ (.cons v β) body C, false) := by simp [evalIntTerm]

private theorem evalIntTerm_app {sig : ConstSig} (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : IntFEnv τ) {B : List HolType} (β : IntBEnv τ B) {fn arg : HolTerm} {D C : HolType}
    (harg : HolTerm.HasType sig B arg D) :
    evalIntTerm τ hτ ρ β (.app fn arg) C =
      (toIArr (evalIntTerm τ hτ ρ β fn (D.arr C))).1 (evalIntTerm τ hτ ρ β arg D) := by
  simp [evalIntTerm, termType_eq_some harg]

private theorem evalIntTerm_eqApp {sig : ConstSig} (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : IntFEnv τ) {B : List HolType} (β : IntBEnv τ B) {A : HolType} {s t : HolTerm}
    (hs : HolTerm.HasType sig B s A) (ht : HolTerm.HasType sig B t A) :
    toIBool (evalIntTerm τ hτ ρ β (HolTerm.eqApp A s t) .bool) = true ↔
      evalIntTerm τ hτ ρ β s A = evalIntTerm τ hτ ρ β t A := by
  classical
  rw [evalIntTerm_app τ hτ ρ β ht, evalIntTerm_app τ hτ ρ β hs, evalIntTerm_const]
  simp [evalIntConst]

private theorem evalIntTerm_impApp {sig : ConstSig} (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : IntFEnv τ) {B : List HolType} (β : IntBEnv τ B) {p q : HolTerm}
    (hp : HolTerm.HasType sig B p .bool) (hq : HolTerm.HasType sig B q .bool) :
    toIBool (evalIntTerm τ hτ ρ β (HolTerm.impApp p q) .bool) = true ↔
      (toIBool (evalIntTerm τ hτ ρ β p .bool) = true →
       toIBool (evalIntTerm τ hτ ρ β q .bool) = true) := by
  rw [evalIntTerm_app τ hτ ρ β hq, evalIntTerm_app τ hτ ρ β hp, evalIntTerm_const]
  simp only [evalIntConst, toIArr_ofIArr, toIBool_ofIBool]
  cases toIBool (evalIntTerm τ hτ ρ β p .bool) <;>
    cases toIBool (evalIntTerm τ hτ ρ β q .bool) <;> decide

private theorem evalIntTerm_forallAbs {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {B : List HolType} (β : IntBEnv τ B)
    {A : HolType} {body : HolTerm} (hbody : HolTerm.HasType sig (A :: B) body .bool) :
    toIBool (evalIntTerm τ hτ ρ β (HolTerm.forallAbs A body) .bool) = true ↔
      ∀ v : denoteIntType τ A, toIBool (evalIntTerm τ hτ ρ (.cons v β) body .bool) = true := by
  classical
  rw [evalIntTerm_app τ hτ ρ β (.abs hbody), evalIntTerm_const]
  simp [evalIntConst, evalIntTerm_abs]

private theorem evalIntTerm_congr_fenv {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) {ρ₁ ρ₂ : IntFEnv τ} {B : List HolType} (β : IntBEnv τ B)
    {t : HolTerm} {A : HolType} (ht : HolTerm.HasType sig B t A)
    (hcongr : ∀ v ∈ t.fv, ρ₁ v.1 v.2 = ρ₂ v.1 v.2) :
    evalIntTerm τ hτ ρ₁ β t A = evalIntTerm τ hτ ρ₂ β t A := by
  induction ht with
  | bvar hk => simp [evalIntTerm, hk]
  | @fvar B x T => simp only [evalIntTerm_fvar]; exact hcongr (x, T) (by simp)
  | const => simp [evalIntTerm]
  | @abs B D C body _ ih =>
    apply eq_of_toIArr_eq <;> rw [evalIntTerm_abs, evalIntTerm_abs]
    funext v; exact ih (.cons v β) (fun w hw ↦ hcongr w (by simpa using hw))
  | @app B fn arg D C _ harg ihfn iharg =>
    rw [evalIntTerm_app τ hτ ρ₁ β harg, evalIntTerm_app τ hτ ρ₂ β harg,
      ihfn β (fun w hw ↦ hcongr w (by simp [hw])),
      iharg β (fun w hw ↦ hcongr w (by simp [hw]))]

private theorem evalIntTerm_weaken_append {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {B₁ B₂ : List HolType}
    (β₁ : IntBEnv τ B₁) (β₂ : IntBEnv τ B₂) {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig B₁ t C) :
    evalIntTerm τ hτ ρ (β₁.append β₂) t C = evalIntTerm τ hτ ρ β₁ t C := by
  induction ht with
  | @bvar B k T hk =>
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ B₂)[k]? = some T := by rw [List.getElem?_append_left hlt, hk]
    rw [evalIntTerm_bvar τ hτ ρ (β₁.append β₂) hk', evalIntTerm_bvar τ hτ ρ β₁ hk,
      IntBEnv.get_append_left β₁ β₂ hk hk']
  | fvar => simp [evalIntTerm]
  | const => simp [evalIntTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toIArr_eq <;> rw [evalIntTerm_abs, evalIntTerm_abs]
    funext w; exact ih (.cons w β₁)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [evalIntTerm_app τ hτ ρ (β₁.append β₂) harg.weaken_append,
      evalIntTerm_app τ hτ ρ β₁ harg, ihfn β₁, iharg β₁]

private theorem evalIntTerm_closeTerm_aux {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {x : Nat} {A : HolType}
    (v : denoteIntType τ A) {B : List HolType} (β : IntBEnv τ B) {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig B t C) :
    evalIntTerm τ hτ ρ (β.append (.cons v .nil)) (HolTerm.closeTerm B.length x A t) C =
      evalIntTerm τ hτ (intFEnvUpdate ρ x A v) β t C := by
  induction ht with
  | @bvar B k T hk =>
    have hlt : k < B.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk' : (B ++ [A])[k]? = some T := by rw [List.getElem?_append_left hlt, hk]
    rw [HolTerm.closeTerm_bvar, evalIntTerm_bvar τ hτ ρ (β.append (.cons v .nil)) hk',
      evalIntTerm_bvar τ hτ (intFEnvUpdate ρ x A v) β hk,
      IntBEnv.get_append_left β (.cons v .nil) hk hk']
  | @fvar B y T =>
    simp only [HolTerm.closeTerm_fvar]
    by_cases h : y = x ∧ T = A
    · rcases h with ⟨rfl, rfl⟩
      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, evalIntTerm_fvar, intFEnvUpdate_self]
      have hk : (B ++ [T])[B.length]? = some T := by
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
      rw [evalIntTerm_bvar τ hτ ρ (β.append (.cons v .nil)) hk, IntBEnv.get_append_last v β hk]
    · have hf : (y == x && T == A) = false := by
        cases h₁ : (y == x) <;> cases h₂ : (T == A) <;> simp_all
      rw [hf]
      simp only [Bool.false_eq_true, ↓reduceIte, evalIntTerm_fvar, intFEnvUpdate_of_ne ρ v h]
  | const => simp [evalIntTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toIArr_eq <;> rw [HolTerm.closeTerm_abs, evalIntTerm_abs, evalIntTerm_abs]
    funext w; exact ih (.cons w β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.closeTerm_app,
      evalIntTerm_app τ hτ ρ (β.append (.cons v .nil)) harg.closeTerm_aux,
      evalIntTerm_app τ hτ (intFEnvUpdate ρ x A v) β harg, ihfn β, iharg β]

private theorem evalIntTerm_close0 {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {x : Nat} {A C : HolType}
    (v : denoteIntType τ A) {t : HolTerm} (ht : HolTerm.WellTyped sig t C) :
    evalIntTerm τ hτ ρ (.cons v .nil) (HolTerm.close0 x A t) C =
      evalIntTerm τ hτ (intFEnvUpdate ρ x A v) .nil t C :=
  evalIntTerm_closeTerm_aux (B := []) τ hτ ρ v .nil ht

private theorem evalIntTerm_openTerm_aux {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {A : HolType} {u : HolTerm}
    (hu : HolTerm.WellTyped sig u A) {ctx : List HolType} {t : HolTerm} {C : HolType}
    (ht : HolTerm.HasType sig ctx t C) :
    ∀ {B : List HolType} (β : IntBEnv τ B), ctx = B ++ [A] →
      evalIntTerm τ hτ ρ β (HolTerm.openTerm B.length u t) C =
        evalIntTerm τ hτ ρ (β.append (.cons (evalIntTerm τ hτ ρ .nil u A) .nil)) t C := by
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
      rw [evalIntTerm_bvar τ hτ ρ _ hk, IntBEnv.get_append_last _ β hk]
      exact evalIntTerm_weaken_append τ hτ ρ .nil β hu
    · have hlt : k < (B ++ [A]).length := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_append, List.length_singleton] at hlt
      have hklt : k < B.length := by omega
      have hbeq : (k == B.length) = false := beq_false_of_ne hkeq
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hkB : B[k]? = some T := by rwa [List.getElem?_append_left hklt] at hk
      rw [evalIntTerm_bvar τ hτ ρ β hkB, evalIntTerm_bvar τ hτ ρ _ hk,
        IntBEnv.get_append_left β (.cons _ .nil) hkB hk]
  | fvar => intro B β _; simp [evalIntTerm]
  | const => intro B β _; simp [evalIntTerm]
  | @abs ctx D E body _ ih =>
    intro B β hctx; subst hctx
    apply eq_of_toIArr_eq <;> rw [HolTerm.openTerm_abs, evalIntTerm_abs, evalIntTerm_abs]
    funext w; exact ih (.cons w β) rfl
  | @app ctx fn arg D E _ harg ihfn iharg =>
    intro B β hctx; subst hctx
    rw [HolTerm.openTerm_app, evalIntTerm_app τ hτ ρ β (harg.openTerm_aux hu),
      evalIntTerm_app τ hτ ρ _ harg, ihfn β rfl, iharg β rfl]

private theorem evalIntTerm_open0 {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) {A C : HolType} {u body : HolTerm}
    (hu : HolTerm.WellTyped sig u A) (hbody : HolTerm.HasType sig [A] body C) :
    evalIntTerm τ hτ ρ .nil (HolTerm.open0 u body) C =
      evalIntTerm τ hτ ρ (.cons (evalIntTerm τ hτ ρ .nil u A) .nil) body C :=
  evalIntTerm_openTerm_aux τ hτ ρ hu hbody .nil rfl

private theorem evalIntTerm_subst {sig : ConstSig} (τ : Nat → Type) (hτ : ∀ α, Nonempty (τ α))
    (ρ : IntFEnv τ) {σ : Nat → HolType → HolTerm}
    (hσ : ∀ x A, HolTerm.WellTyped sig (σ x A) A) {B : List HolType} (β : IntBEnv τ B)
    {t : HolTerm} {C : HolType} (ht : HolTerm.HasType sig B t C) :
    evalIntTerm τ hτ ρ β (HolTerm.subst σ t) C =
      evalIntTerm τ hτ (fun x A ↦ evalIntTerm τ hτ ρ .nil (σ x A) A) β t C := by
  induction ht with
  | bvar hk => simp [evalIntTerm, hk]
  | @fvar B x A =>
    rw [HolTerm.subst_fvar, evalIntTerm_fvar]
    exact evalIntTerm_weaken_append τ hτ ρ .nil β (hσ x A)
  | const => simp [evalIntTerm]
  | @abs B D E body _ ih =>
    apply eq_of_toIArr_eq <;> rw [HolTerm.subst_abs, evalIntTerm_abs, evalIntTerm_abs]
    funext w; exact ih (.cons w β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.subst_app, evalIntTerm_app τ hτ ρ β (harg.substTerm hσ),
      evalIntTerm_app τ hτ _ β harg, ihfn β, iharg β]

private def IntBEnv.mapInst {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType},
      IntBEnv τ (B.map (HolType.inst θ)) → IntBEnv (fun α ↦ denoteIntType τ (θ α)) B
  | [], .nil => .nil
  | A :: _, .cons v β => .cons (cast (denoteIntType_inst τ θ A) v) (IntBEnv.mapInst θ β)

private theorem IntBEnv.get_mapInst_heq {τ : Nat → Type} (θ : Nat → HolType) :
    ∀ {B : List HolType} (β : IntBEnv τ (B.map (HolType.inst θ))) {k : Nat} {A : HolType}
      (hk : B[k]? = some A) (hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ A)),
      β.get hk' ≍ (IntBEnv.mapInst θ β).get hk
  | [], .nil, _, _, hk, _ => by simp at hk
  | A :: _, .cons v _, 0, A', hk, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact (cast_heq (denoteIntType_inst τ θ A) v).symm
  | _ :: _, .cons _ β, k + 1, _, hk, hk' =>
    IntBEnv.get_mapInst_heq θ β (by simpa using hk) (by simpa using hk')

private theorem evalIntConst_inst_heq {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (θ : Nat → HolType) {c : HolConst} {A : HolType}
    (hc : sig.IsInstance c A) :
    evalIntConst τ hτ c (HolType.inst θ A) ≍
      evalIntConst (fun α ↦ denoteIntType τ (θ α))
        (fun α ↦ denoteIntType_nonempty τ hτ (θ α)) c A := by
  classical
  set τ' := fun α ↦ denoteIntType τ (θ α)
  set hτ' := fun α ↦ denoteIntType_nonempty τ hτ (θ α)
  have hBool : denoteIntType τ .bool = denoteIntType τ' .bool := by
    rw [denoteIntType_bool, denoteIntType_bool]
  have hBB : denoteIntType τ (HolType.bool.arr .bool) =
      denoteIntType τ' (HolType.bool.arr .bool) := by
    rw [denoteIntType_arr, denoteIntType_arr, denoteIntType_bool, denoteIntType_bool]
  have hTb : ∀ T : HolType,
      denoteIntType τ ((HolType.inst θ T).arr .bool) = denoteIntType τ' (T.arr .bool) := fun T ↦ by
    rw [denoteIntType_arr, denoteIntType_arr, denoteIntType_inst, denoteIntType_bool,
      denoteIntType_bool]
  cases c with
  | user _ =>
    simp only [evalIntConst]
    exact choice_heq (denoteIntType_inst τ θ A) _ _
  | logic l =>
    cases l with
    | eq =>
      rcases ConstSig.isInstance_eq_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst, dite_true]
      refine ofIArr_heq (denoteIntType_inst τ θ T) (hTb T) fun x₁ x₂ hx ↦ ?_
      refine ofIArr_heq (denoteIntType_inst τ θ T) hBool fun y₁ y₂ hy ↦ ?_
      have heq : (x₁ = y₁) ↔ (x₂ = y₂) := by
        constructor
        · rintro rfl; exact eq_of_heq (hx.symm.trans hy)
        · rintro rfl; exact eq_of_heq (hx.trans hy.symm)
      simpa [decide_eq_decide.mpr heq] using
        ofIBool_heq (τ₁ := τ) (τ₂ := τ') (decide (x₂ = y₂))
    | imp =>
      rw [ConstSig.isInstance_imp_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofIArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toIBool_eq_of_heq hp, toIBool_eq_of_heq hq]; exact ofIBool_heq _
    | and =>
      rw [ConstSig.isInstance_and_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofIArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toIBool_eq_of_heq hp, toIBool_eq_of_heq hq]; exact ofIBool_heq _
    | or =>
      rw [ConstSig.isInstance_or_iff.mp hc, HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq hBool hBB fun p₁ p₂ hp ↦ ?_
      refine ofIArr_heq hBool hBool fun q₁ q₂ hq ↦ ?_
      rw [toIBool_eq_of_heq hp, toIBool_eq_of_heq hq]; exact ofIBool_heq _
    | forall_ =>
      rcases ConstSig.isInstance_forall_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq (hTb T) hBool fun P₁ P₂ hP ↦ ?_
      have hiff :
          (∀ x₁ : denoteIntType τ (HolType.inst θ T), toIBool ((toIArr P₁).1 x₁) = true) ↔
          (∀ x₂ : denoteIntType τ' T, toIBool ((toIArr P₂).1 x₂) = true) := by
        constructor
        · intro h x₂
          let x₁ := cast (denoteIntType_inst τ θ T).symm x₂
          have happ := toIArr_app_heq (denoteIntType_inst τ θ T) hBool hP
            (cast_heq (denoteIntType_inst τ θ T).symm x₂)
          rw [← toIBool_eq_of_heq happ]; exact h x₁
        · intro h x₁
          let x₂ := cast (denoteIntType_inst τ θ T) x₁
          have happ := toIArr_app_heq (denoteIntType_inst τ θ T) hBool hP
            (cast_heq (denoteIntType_inst τ θ T) x₁).symm
          rw [toIBool_eq_of_heq happ]; exact h x₂
      simpa [decide_eq_decide.mpr hiff] using
        ofIBool_heq (τ₁ := τ) (τ₂ := τ') (decide (∀ x₂, toIBool ((toIArr P₂).1 x₂) = true))
    | exists_ =>
      rcases ConstSig.isInstance_exists_iff.mp hc with ⟨T, rfl⟩
      rw [HolType.inst_arr, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq (hTb T) hBool fun P₁ P₂ hP ↦ ?_
      have hiff :
          (∃ x₁ : denoteIntType τ (HolType.inst θ T), toIBool ((toIArr P₁).1 x₁) = true) ↔
          (∃ x₂ : denoteIntType τ' T, toIBool ((toIArr P₂).1 x₂) = true) := by
        constructor
        · rintro ⟨x₁, hx₁⟩
          let x₂ := cast (denoteIntType_inst τ θ T) x₁
          have happ := toIArr_app_heq (denoteIntType_inst τ θ T) hBool hP
            (cast_heq (denoteIntType_inst τ θ T) x₁).symm
          exact ⟨x₂, by rw [← toIBool_eq_of_heq happ]; exact hx₁⟩
        · rintro ⟨x₂, hx₂⟩
          let x₁ := cast (denoteIntType_inst τ θ T).symm x₂
          have happ := toIArr_app_heq (denoteIntType_inst τ θ T) hBool hP
            (cast_heq (denoteIntType_inst τ θ T).symm x₂)
          exact ⟨x₁, by rw [toIBool_eq_of_heq happ]; exact hx₂⟩
      simpa [decide_eq_decide.mpr hiff] using
        ofIBool_heq (τ₁ := τ) (τ₂ := τ') (decide (∃ x₂, toIBool ((toIArr P₂).1 x₂) = true))
    | top =>
      rw [ConstSig.isInstance_top_iff.mp hc, HolType.inst_bool]
      simpa [evalIntConst] using ofIBool_heq (τ₁ := τ) (τ₂ := τ') true
    | bot =>
      rw [ConstSig.isInstance_bot_iff.mp hc, HolType.inst_bool]
      simpa [evalIntConst] using ofIBool_heq (τ₁ := τ) (τ₂ := τ') false
    | not =>
      rw [ConstSig.isInstance_not_iff.mp hc, HolType.inst_arr, HolType.inst_bool]
      simp only [evalIntConst]
      refine ofIArr_heq hBool hBool fun p₁ p₂ hp ↦ ?_
      rw [toIBool_eq_of_heq hp]; exact ofIBool_heq _

private theorem evalIntTerm_instTy_heq {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) (θ : Nat → HolType)
    {B : List HolType} (β : IntBEnv τ (B.map (HolType.inst θ)))
    {t : HolTerm} {A : HolType} (ht : HolTerm.HasType sig B t A) :
    evalIntTerm τ hτ ρ β (HolTerm.instTy θ t) (HolType.inst θ A) ≍
      evalIntTerm (fun α ↦ denoteIntType τ (θ α))
        (fun α ↦ denoteIntType_nonempty τ hτ (θ α))
        (fun x T ↦ cast (denoteIntType_inst τ θ T) (ρ x (HolType.inst θ T)))
        (IntBEnv.mapInst θ β) t A := by
  set τ' := fun α ↦ denoteIntType τ (θ α)
  set hτ' := fun α ↦ denoteIntType_nonempty τ hτ (θ α)
  set ρ' : IntFEnv τ' := fun x T ↦ cast (denoteIntType_inst τ θ T) (ρ x (HolType.inst θ T))
  induction ht with
  | @bvar B k T hk =>
    have hk' : (B.map (HolType.inst θ))[k]? = some (HolType.inst θ T) := by simp [hk]
    rw [HolTerm.instTy_bvar, evalIntTerm_bvar τ hτ ρ β hk',
      evalIntTerm_bvar τ' hτ' ρ' (IntBEnv.mapInst θ β) hk]
    exact IntBEnv.get_mapInst_heq θ β hk hk'
  | @fvar B x T =>
    rw [HolTerm.instTy_fvar, evalIntTerm_fvar, evalIntTerm_fvar]
    exact (cast_heq (denoteIntType_inst τ θ T) (ρ x (HolType.inst θ T))).symm
  | const hc =>
    rw [HolTerm.instTy_const, evalIntTerm_const, evalIntTerm_const]
    exact evalIntConst_inst_heq τ hτ θ hc
  | @abs B D E body _ ih =>
    rw [HolTerm.instTy_abs, HolType.inst_arr,
      ← ofIArr_toIArr (evalIntTerm τ hτ ρ β _ _), evalIntTerm_abs,
      ← ofIArr_toIArr (evalIntTerm τ' hτ' ρ' _ _ _), evalIntTerm_abs]
    apply ofIArr_heq (denoteIntType_inst τ θ D) (denoteIntType_inst τ θ E)
    intro v₁ v₂ hv
    have hv' : cast (denoteIntType_inst τ θ D) v₁ = v₂ :=
      eq_of_heq ((cast_heq (denoteIntType_inst τ θ D) v₁).trans hv)
    simpa [IntBEnv.mapInst, hv'] using ih (.cons v₁ β)
  | @app B fn arg D E _ harg ihfn iharg =>
    rw [HolTerm.instTy_app, evalIntTerm_app τ hτ ρ β (harg.instTy θ),
      evalIntTerm_app τ' hτ' ρ' (IntBEnv.mapInst θ β) harg]
    have hfn := ihfn β
    rw [HolType.inst_arr] at hfn
    exact toIArr_app_heq (denoteIntType_inst τ θ D) (denoteIntType_inst τ θ E) hfn (iharg β)

private theorem evalIntBool_instTy {sig : ConstSig} (τ : Nat → Type)
    (hτ : ∀ α, Nonempty (τ α)) (ρ : IntFEnv τ) (θ : Nat → HolType) {p : HolTerm}
    (hp : HolTerm.WellTyped sig p .bool) :
    evalIntBool τ hτ ρ (HolTerm.instTy θ p) =
      evalIntBool (fun α ↦ denoteIntType τ (θ α))
        (fun α ↦ denoteIntType_nonempty τ hτ (θ α))
        (fun x T ↦ cast (denoteIntType_inst τ θ T) (ρ x (HolType.inst θ T))) p := by
  have h := evalIntTerm_instTy_heq τ hτ ρ θ .nil hp
  rw [HolType.inst_bool] at h
  exact toIBool_eq_of_heq h

/-- **Intensional Soundness of HOLALA without `ETA_AX`**: every derivation in
`HOLALADeriv false sig Γ p` is valid in the tagged-function intensional model. -/
theorem holala_noEta_sound_intensional {sig : ConstSig} {Γ : Finset HolTerm} {p : HolTerm}
    (d : HOLALADeriv false sig Γ p) : ValidInt Γ p := by
  induction d with
  | assume _ => exact fun _ _ _ hΓ ↦ hΓ _ (Finset.mem_singleton_self _)
  | refl ht =>
    exact fun τ hτ ρ _ ↦ (evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil ht ht).mpr rfl
  | trans d₁ d₂ ih₁ ih₂ =>
    intro τ hτ ρ hΓ
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hs, ht⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨_, hu⟩
    have e₁ := (evalIntTerm_eqApp τ hτ ρ .nil hs ht).mp
      (ih₁ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
    have e₂ := (evalIntTerm_eqApp τ hτ ρ .nil ht hu).mp
      (ih₂ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
    exact (evalIntTerm_eqApp τ hτ ρ .nil hs hu).mpr (e₁.trans e₂)
  | mkComb d₁ d₂ ih₁ ih₂ =>
    intro τ hτ ρ hΓ
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hf, hg⟩
    rcases wellTyped_eqApp_iff.mp d₂.wellTyped.2 with ⟨hx, hy⟩
    have e₁ := (evalIntTerm_eqApp τ hτ ρ .nil hf hg).mp
      (ih₁ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
    have e₂ := (evalIntTerm_eqApp τ hτ ρ .nil hx hy).mp
      (ih₂ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
    rw [evalIntBool, evalIntTerm_eqApp τ hτ ρ .nil (.app hf hx) (.app hg hy),
      evalIntTerm_app τ hτ ρ .nil hx, evalIntTerm_app τ hτ ρ .nil hy, e₁, e₂]
  | @abs Γ x A B s t hfresh d ih =>
    intro τ hτ ρ hΓ
    rcases wellTyped_eqApp_iff.mp d.wellTyped.2 with ⟨hs, ht⟩
    rw [evalIntBool, evalIntTerm_eqApp τ hτ ρ .nil hs.abs_close0 ht.abs_close0]
    apply eq_of_toIArr_eq <;> rw [evalIntTerm_abs, evalIntTerm_abs]
    funext v
    have hΓv : ∀ H ∈ Γ, evalIntBool τ hτ (intFEnvUpdate ρ x A v) H = true := by
      intro H hH
      have hnot : (x, A) ∉ H.fv := fun hmem ↦ hfresh (HolTerm.mem_fvCtx.mpr ⟨H, hH, hmem⟩)
      have hcongr : evalIntTerm τ hτ (intFEnvUpdate ρ x A v) .nil H .bool =
          evalIntTerm τ hτ ρ .nil H .bool :=
        evalIntTerm_congr_fenv τ hτ .nil (d.wellTyped.1 H hH) fun w hw ↦
          intFEnvUpdate_of_ne ρ v (by
            rintro ⟨h1, h2⟩; have hw' : w = (x, A) := Prod.ext h1 h2; exact hnot (hw' ▸ hw))
      simpa [evalIntBool, hcongr] using hΓ H hH
    have heq := (evalIntTerm_eqApp τ hτ (intFEnvUpdate ρ x A v) .nil hs ht).mp
      (ih τ hτ (intFEnvUpdate ρ x A v) hΓv)
    dsimp only
    rw [evalIntTerm_close0 τ hτ ρ v hs, evalIntTerm_close0 τ hτ ρ v ht]
    exact heq
  | @beta x A B body hbody =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp τ hτ ρ .nil (.app hbody.abs_close0 .fvar) hbody,
      evalIntTerm_app (sig := sig) τ hτ ρ .nil .fvar, evalIntTerm_abs, evalIntTerm_fvar]
    dsimp only
    rw [evalIntTerm_close0 τ hτ ρ (ρ x A) hbody]
    exact evalIntTerm_congr_fenv τ hτ .nil hbody fun w _ ↦ by
      by_cases hw : w.1 = x ∧ w.2 = A
      · rcases hw with ⟨h1, h2⟩; rw [h1, h2, intFEnvUpdate_self]
      · exact intFEnvUpdate_of_ne ρ (ρ x A) hw
  | eqMp d₁ d₂ ih₁ ih₂ =>
    intro τ hτ ρ hΓ
    rcases wellTyped_eqApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
    have e₁ := (evalIntTerm_eqApp τ hτ ρ .nil hp hq).mp
      (ih₁ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
    have e₂ := ih₂ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH)
    simpa [evalIntBool, e₁] using e₂
  | @deductAntisym Γ Δ p q d₁ d₂ ih₁ ih₂ =>
    intro τ hτ ρ hΓ
    rw [evalIntBool, evalIntTerm_eqApp τ hτ ρ .nil d₁.wellTyped.2 d₂.wellTyped.2]
    apply eq_of_toIBool_eq; apply Bool.eq_iff_iff.mpr
    constructor
    · intro hpv
      exact ih₂ τ hτ ρ fun H hH ↦ by
        by_cases hHp : H = p
        · subst hHp; exact hpv
        · exact hΓ H (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hHp, hH⟩))
    · intro hqv
      exact ih₁ τ hτ ρ fun H hH ↦ by
        by_cases hHq : H = q
        · subst hHq; exact hqv
        · exact hΓ H (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hHq, hH⟩))
  | @inst Γ p σ hσ d ih =>
    intro τ hτ ρ hΓ
    let ρ' : IntFEnv τ := fun x A ↦ evalIntTerm τ hτ ρ .nil (σ x A) A
    have hΓ' : ∀ H ∈ Γ, evalIntBool τ hτ ρ' H = true := by
      intro H hH
      have hsub := evalIntTerm_subst τ hτ ρ hσ .nil (d.wellTyped.1 H hH)
      simpa [evalIntBool, ρ', hsub] using hΓ (HolTerm.subst σ H) (Finset.mem_image_of_mem _ hH)
    have hsub := evalIntTerm_subst τ hτ ρ hσ .nil d.wellTyped.2
    simpa [evalIntBool, ρ', hsub] using ih τ hτ ρ' hΓ'
  | @instType Γ p θ d ih =>
    intro τ hτ ρ hΓ
    let τ' := fun α ↦ denoteIntType τ (θ α)
    let hτ' := fun α ↦ denoteIntType_nonempty τ hτ (θ α)
    let ρ' : IntFEnv τ' := fun x T ↦ cast (denoteIntType_inst τ θ T) (ρ x (HolType.inst θ T))
    have hΓ' : ∀ H ∈ Γ, evalIntBool τ' hτ' ρ' H = true := by
      intro H hH
      have hmem := hΓ (HolTerm.instTy θ H) (Finset.mem_image_of_mem _ hH)
      rwa [evalIntBool_instTy τ hτ ρ θ (d.wellTyped.1 H hH)] at hmem
    rw [evalIntBool_instTy τ hτ ρ θ d.wellTyped.2]
    exact ih τ' hτ' ρ' hΓ'
  | mp d₁ d₂ ih₁ ih₂ =>
    intro τ hτ ρ hΓ
    rcases wellTyped_impApp_iff.mp d₁.wellTyped.2 with ⟨hp, hq⟩
    have h1 := (evalIntTerm_impApp τ hτ ρ .nil hp hq).mp
      (ih₁ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_left _ hH))
    exact h1 (ih₂ τ hτ ρ fun H hH ↦ hΓ H (Finset.mem_union_right _ hH))
  | @disch Γ p q hp d ih =>
    intro τ hτ ρ hΓ
    rw [evalIntBool, evalIntTerm_impApp τ hτ ρ .nil hp d.wellTyped.2]
    intro hpVal
    exact ih τ hτ ρ fun H hH ↦ by
      by_cases hHp : H = p
      · subst hHp; exact hpVal
      · exact hΓ H (Finset.mem_erase.mpr ⟨hHp, hH⟩)
  | @gen Γ x A p hfresh d ih =>
    intro τ hτ ρ hΓ
    rw [evalIntBool, evalIntTerm_forallAbs (sig := sig) τ hτ ρ .nil d.wellTyped.2.close0]
    intro v
    have hΓv : ∀ H ∈ Γ, evalIntBool τ hτ (intFEnvUpdate ρ x A v) H = true := by
      intro H hH
      have hnot : (x, A) ∉ H.fv := fun hmem ↦ hfresh (HolTerm.mem_fvCtx.mpr ⟨H, hH, hmem⟩)
      have hcongr : evalIntTerm τ hτ (intFEnvUpdate ρ x A v) .nil H .bool =
          evalIntTerm τ hτ ρ .nil H .bool :=
        evalIntTerm_congr_fenv τ hτ .nil (d.wellTyped.1 H hH) fun w hw ↦
          intFEnvUpdate_of_ne ρ v (by
            rintro ⟨h1, h2⟩; have hw' : w = (x, A) := Prod.ext h1 h2; exact hnot (hw' ▸ hw))
      simpa [evalIntBool, hcongr] using hΓ H hH
    rw [evalIntTerm_close0 τ hτ ρ v d.wellTyped.2]
    exact ih τ hτ (intFEnvUpdate ρ x A v) hΓv
  | @spec Γ A body u hu d ih =>
    intro τ hτ ρ hΓ
    have hbody := wellTyped_forallAbs_iff.mp d.wellTyped.2
    have hfa := ih τ hτ ρ hΓ
    simp only [evalIntBool] at hfa ⊢
    rw [evalIntTerm_forallAbs (sig := sig) τ hτ ρ .nil hbody] at hfa
    rw [evalIntTerm_open0 τ hτ ρ hu hbody]
    exact hfa (evalIntTerm τ hτ ρ .nil u A)
  | defTop =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_top))
      (holalaTopDef_wellTyped sig)]
    apply eq_of_toIBool_eq
    rw [evalIntTerm_const]; simp only [evalIntConst, toIBool_ofIBool]; symm
    rw [evalIntTerm_forallAbs (sig := sig) τ hτ ρ .nil
      (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))]
    intro v; rw [evalIntTerm_impApp (sig := sig) τ hτ ρ (.cons v .nil) (.bvar rfl) (.bvar rfl)]
    exact id
  | defAnd =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_and))
      (holalaAndDef_wellTyped sig)]
    apply eq_of_toIArr_eq
    · rw [evalIntTerm_const]; simp only [evalIntConst, toIArr_ofIArr, evalIntTerm_abs]
      funext vp
      apply eq_of_toIArr_eq
      · simp only [toIArr_ofIArr, evalIntTerm_abs]; funext vq
        apply eq_of_toIBool_eq; simp only [toIBool_ofIBool]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, evalIntTerm_forallAbs (sig := sig) τ hτ ρ (.cons vq (.cons vp .nil))
          (.app (.app (.const (sig.isInstance_imp))
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))) (.bvar rfl))]
        constructor
        · rintro ⟨hp, hq⟩ vx
          rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl)
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl]
          simp only [IntBEnv.get]; exact fun hpqx ↦ hpqx hp hq
        · intro hall
          have h1 := hall vp; have h2 := hall vq
          rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl)
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl] at h1 h2
          simp only [IntBEnv.get] at h1 h2
          exact ⟨h1 fun hp _ ↦ hp, h2 fun _ hq ↦ hq⟩
      · simp [toIArr_ofIArr, evalIntTerm_abs]
    · rw [evalIntTerm_const]; simp [evalIntConst, evalIntTerm_abs]
  | defExists A =>
    classical
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_exists A))
      (holExistsDef_wellTyped sig A)]
    apply eq_of_toIArr_eq
    · rw [evalIntTerm_const]
      simp only [evalIntConst, toIArr_ofIArr, evalIntTerm_abs]
      funext vP; apply eq_of_toIBool_eq; simp only [toIBool_ofIBool]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, evalIntTerm_forallAbs (sig := sig) τ hτ ρ (.cons vP .nil)
        (.app (.app (.const (sig.isInstance_imp))
          (.app (.const (sig.isInstance_forall A))
            (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
              (.bvar rfl))))) (.bvar rfl))]
      constructor
      · rintro ⟨vx, hvx⟩ vq
        rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
          (.app (.const (sig.isInstance_forall A))
            (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
              (.bvar rfl)))) (.bvar rfl),
          evalIntTerm_forallAbs (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)),
          evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl]
        simp only [IntBEnv.get]; intro hall; have hx := hall vx
        rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl),
          evalIntTerm_app (sig := sig) τ hτ ρ _ (.bvar rfl),
          evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
          evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl,
          evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl] at hx
        simp only [IntBEnv.get] at hx; exact hx hvx
      · intro hall; by_contra hne
        have hfalse := hall (ofIBool false)
        rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
          (.app (.const (sig.isInstance_forall A))
            (.abs (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl)))
              (.bvar rfl)))) (.bvar rfl),
          evalIntTerm_forallAbs (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.app (.bvar rfl) (.bvar rfl))) (.bvar rfl)),
          evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl] at hfalse
        simp only [IntBEnv.get, toIBool_ofIBool] at hfalse
        have hprem : ∀ vx : denoteIntType τ A,
            toIBool (evalIntTerm τ hτ ρ (.cons vx (.cons (ofIBool false) (.cons vP .nil)))
              (HolTerm.impApp (.app (.bvar 2) (.bvar 0)) (.bvar 1)) .bool) = true := by
          intro vx
          rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.app (.bvar rfl) (.bvar rfl)) (.bvar rfl),
            evalIntTerm_app (sig := sig) τ hτ ρ _ (.bvar rfl),
            evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl]
          simp only [IntBEnv.get, toIBool_ofIBool]
          exact fun hvx ↦ absurd ⟨vx, hvx⟩ hne
        exact absurd (hfalse hprem) (by decide)
    · rw [evalIntTerm_const]; simp [evalIntConst, evalIntTerm_abs]
  | defOr =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_or))
      (holOrDef_wellTyped sig)]
    apply eq_of_toIArr_eq
    · rw [evalIntTerm_const]; simp only [evalIntConst, toIArr_ofIArr, evalIntTerm_abs]
      funext vp
      apply eq_of_toIArr_eq
      · simp only [toIArr_ofIArr, evalIntTerm_abs]; funext vq
        apply eq_of_toIBool_eq; simp only [toIBool_ofIBool]
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, evalIntTerm_forallAbs (sig := sig) τ hτ ρ (.cons vq (.cons vp .nil))
          (.app (.app (.const (sig.isInstance_imp))
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)))
            (.app (.app (.const (sig.isInstance_imp))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)))]
        constructor
        · intro hpq vr
          rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))
            (.app (.app (.const (sig.isInstance_imp))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl]
          simp only [IntBEnv.get]; exact fun hpr hqr ↦ hpq.elim hpr hqr
        · intro hall
          have hf := hall (ofIBool false)
          rw [evalIntTerm_impApp (sig := sig) τ hτ ρ _
            (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))
            (.app (.app (.const (sig.isInstance_imp))
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl))) (.bvar rfl)),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _
              (.app (.app (.const (sig.isInstance_imp)) (.bvar rfl)) (.bvar rfl)) (.bvar rfl),
            evalIntTerm_impApp (sig := sig) τ hτ ρ _ (.bvar rfl) (.bvar rfl),
            evalIntTerm_bvar τ hτ ρ _ (k := 2) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 1) rfl,
            evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl] at hf
          simp only [IntBEnv.get, toIBool_ofIBool] at hf
          cases hp : toIBool vp <;> cases hq : toIBool vq
          · exact absurd (hf (by simp [hp]) (by simp [hq])) (by decide)
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
      · simp [toIArr_ofIArr, evalIntTerm_abs]
    · rw [evalIntTerm_const]; simp [evalIntConst, evalIntTerm_abs]
  | defBot =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_bot))
      (holBotDef_wellTyped sig)]
    apply eq_of_toIBool_eq; rw [evalIntTerm_const]; simp only [evalIntConst, toIBool_ofIBool]
    apply Bool.eq_iff_iff.mpr
    rw [evalIntTerm_forallAbs (sig := sig) τ hτ ρ .nil (.bvar rfl)]
    constructor
    · intro h; exact absurd h (by decide)
    · intro hall
      have hf := hall (ofIBool false)
      rw [evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl] at hf
      simp [IntBEnv.get] at hf
  | defNot =>
    intro τ hτ ρ _
    rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_not))
      (holNotDef_wellTyped sig)]
    apply eq_of_toIArr_eq
    · rw [evalIntTerm_const]; simp only [evalIntConst, toIArr_ofIArr, evalIntTerm_abs]
      funext vp; apply eq_of_toIBool_eq; simp only [toIBool_ofIBool]
      apply Bool.eq_iff_iff.mpr
      rw [evalIntTerm_impApp (sig := sig) τ hτ ρ (.cons vp .nil) (.bvar rfl)
        (.const (sig.isInstance_bot)),
        evalIntTerm_bvar τ hτ ρ _ (k := 0) rfl, evalIntTerm_const]
      simp only [IntBEnv.get, evalIntConst, toIBool_ofIBool]
      cases toIBool vp <;> decide
    · rw [evalIntTerm_const]; simp [evalIntConst, evalIntTerm_abs]
  | etaAx hEta _ => cases hEta

/-- **Necessity of extensionality for recovering `→` (`main.tex:1329`)**: without `ETA_AX`,
HOLALA cannot prove HOL Light's original definition `⊢ (→) = λ p q. (p ∧ q) = p`. -/
theorem holala_noEta_cannot_recover_defImp (sig : ConstSig) :
    IsEmpty (HOLALADeriv false sig ∅
      (HolTerm.eqApp (HolType.bool.arr (HolType.bool.arr .bool))
        HolTerm.impConst holLightImpDef)) := by
  refine ⟨fun d ↦ ?_⟩
  let τ : Nat → Type := fun _ ↦ PUnit
  have hτ : ∀ α, Nonempty (τ α) := fun _ ↦ ⟨PUnit.unit⟩
  let ρ : IntFEnv τ := fun _ A ↦ Classical.choice (denoteIntType_nonempty τ hτ A)
  have hv := holala_noEta_sound_intensional d τ hτ ρ
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_imp))
    (holLightImpDef_wellTyped sig)] at hv
  have htag := congrArg (fun x ↦ (toIArr x).2) hv
  rw [evalIntTerm_const] at htag
  simp [evalIntConst, evalIntTerm_abs] at htag

/-- **Necessity of extensionality for recovering `∀` (`main.tex:1329`)**: without `ETA_AX`,
HOLALA cannot prove HOL Light's original definition `⊢ (∀_A) = λ p. (p = λ x. ⊤)`. -/
theorem holala_noEta_cannot_recover_defForall (sig : ConstSig) (A : HolType) :
    IsEmpty (HOLALADeriv false sig ∅
      (HolTerm.eqApp ((A.arr .bool).arr .bool)
        (HolTerm.forallConst A) (holLightForallDef A))) := by
  refine ⟨fun d ↦ ?_⟩
  let τ : Nat → Type := fun _ ↦ PUnit
  have hτ : ∀ α, Nonempty (τ α) := fun _ ↦ ⟨PUnit.unit⟩
  let ρ : IntFEnv τ := fun _ T ↦ Classical.choice (denoteIntType_nonempty τ hτ T)
  have hv := holala_noEta_sound_intensional d τ hτ ρ
    (fun _ h ↦ absurd h (Finset.notMem_empty _))
  rw [evalIntBool, evalIntTerm_eqApp (sig := sig) τ hτ ρ .nil (.const (sig.isInstance_forall A))
    (holLightForallDef_wellTyped sig A)] at hv
  have htag := congrArg (fun x ↦ (toIArr x).2) hv
  rw [evalIntTerm_const] at htag
  simp [evalIntConst, evalIntTerm_abs] at htag

end Papers.arxiv_2412_20973
